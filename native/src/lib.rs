//! C interface of the native core, used by src/kenzo-9/native.lisp.
//!
//! All the data are arrays of i64.  Generators are coded in prefix form:
//!   0 space dimension index | 1 n (dgop generator exponent)*n
//!   2 dgop1 generator1 dgop2 generator2 | 3 degree1 generator1 degree2 generator2
//!   4 n (degree generator)*n
//! Every function returns a negative number in case of error; KZ_ERROR gives
//! the message.

mod core;
mod dgop;
mod store;
mod towers;
pub mod smith;

use crate::core::*;
use crate::store::*;
use crate::towers::*;
use std::sync::mpsc::{channel, Receiver, Sender};
use std::panic::{catch_unwind, AssertUnwindSafe};

pub struct Handle {
    core: Core,
    worker: Option<Worker>,
    out: Vec<i64>,
    error: String,
    /// set by an error: the tables may be incoherent
    broken: bool,
}

/// Deep recursions are normal here; the memory is only reserved.
pub(crate) const STACK: usize = 1 << 30;

type Job = Box<dyn FnOnce() -> i64 + Send>;

/// A thread with a large stack, which waits for the evaluations.
struct Worker {
    jobs: Sender<Job>,
    results: Receiver<std::thread::Result<i64>>,
}

impl Worker {
    fn new() -> Self {
        let (jobs, r) = channel::<Job>();
        let (s, results) = channel();
        std::thread::Builder::new().stack_size(STACK)
            .spawn(move || {
                for job in r {
                    if s.send(catch_unwind(AssertUnwindSafe(job))).is_err() {
                        break;
                    }
                }
            })
            .expect("cannot start the evaluation thread");
        Worker { jobs, results }
    }
    fn run<'a>(&self, job: impl FnOnce() -> i64 + Send + 'a) -> std::thread::Result<i64> {
        let job: Box<dyn FnOnce() -> i64 + Send + 'a> = Box::new(job);
        // the job is finished, and dropped, before the end of this function
        let job: Job = unsafe { std::mem::transmute(job) };
        self.jobs.send(job).expect("no evaluation thread");
        self.results.recv().expect("no evaluation thread")
    }
}

struct Reader<'a>(&'a [i64], usize);

impl Reader<'_> {
    fn next(&mut self) -> i64 {
        self.1 += 1;
        self.0[self.1 - 1]
    }
    fn u(&mut self) -> u32 {
        u32::try_from(self.next()).expect("bad number")
    }
    fn gen(&mut self, k: &mut Core) -> Gen {
        match self.next() {
            0 => {
                let w = [self.u(), self.u(), self.u()];
                k.gens.base(w)
            }
            1 => {
                let n = self.u();
                let mut w = Vec::new();
                for _ in 0..n {
                    let d = self.u();
                    let g = self.gen(k);
                    w.extend([pack(d, self.next() as i32), g]);
                }
                k.gens.intern(LOOP, &w)
            }
            t @ (2 | 3) => {
                let w = [self.u(), self.gen(k), self.u(), self.gen(k)];
                k.gens.intern(t as u32, &w)
            }
            4 => {
                let n = self.u();
                let mut w = Vec::new();
                for _ in 0..n {
                    let d = self.u();
                    w.extend([d, self.gen(k)]);
                }
                k.gens.intern(ALLP, &w)
            }
            5 => {
                let n = self.u();
                let w: Vec<u32> = (0..n)
                    .map(|_| i32::try_from(self.next()).expect("coefficient overflow") as u32)
                    .collect();
                k.gens.intern(ZBAR, &w)
            }
            6 => {
                let n = self.u();
                let mut w = Vec::new();
                for _ in 0..n {
                    let d = self.u();
                    w.extend([d, self.gen(k)]);
                }
                k.gens.intern(GBAR, &w)
            }
            7 => {
                let mut w = vec![self.u()];
                if w[0] == 0 {
                    for _ in 0..self.u() {
                        let d = self.u();
                        w.extend([d, self.gen(k)]);
                    }
                } else {
                    w.push(self.gen(k));
                }
                k.gens.intern(TAGGED, &w)
            }
            t => panic!("bad generator tag {t}"),
        }
    }
    fn cmb(&mut self, k: &mut Core) -> Vec<Term> {
        let n = self.u();
        let mut v = Vec::new();
        for _ in 0..n {
            let c = i32::try_from(self.next()).expect("coefficient overflow");
            v.push(Term { g: self.gen(k), c });
        }
        normalize(&mut v);
        v
    }
}

fn write_gen(k: &Core, g: Gen, out: &mut Vec<i64>) {
    let (kind, w) = k.gens.words(g);
    out.push(kind as i64);
    match kind {
        BASE => out.extend(w.iter().map(|&x| x as i64)),
        LOOP => {
            out.push(w.len() as i64 / 2);
            for p in w.chunks_exact(2) {
                let (d, e) = unpack(p[0]);
                out.push(d as i64);
                write_gen(k, p[1], out);
                out.push(e as i64);
            }
        }
        ZBAR => {
            out.push(w.len() as i64);
            out.extend(w.iter().map(|&x| x as i32 as i64));
        }
        TAGGED if w[0] != 0 => {
            out.push(w[0] as i64);
            write_gen(k, w[1], out);
        }
        _ => {
            let w = if kind == TAGGED { out.push(0); &w[1..] } else { w };
            if kind == ALLP || kind == GBAR || kind == TAGGED {
                out.push(w.len() as i64 / 2);
            }
            for p in w.chunks_exact(2) {
                out.push(p[0] as i64);
                write_gen(k, p[1], out);
            }
        }
    }
}

fn guarded(h: *mut Handle, f: impl FnOnce(&mut Handle) -> i64 + Send) -> i64 {
    let h = unsafe { &mut *h };
    if h.broken {
        return -1;
    }
    let r = catch_unwind(AssertUnwindSafe(|| {
        let h = &mut *h;
        f(h)
    }));
    match r {
        Ok(n) => n,
        Err(e) => {
            h.broken = true;
            h.error = e.downcast_ref::<String>().cloned()
                .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "unknown error".into());
            -1
        }
    }
}

unsafe fn args<'a>(p: *const i64, n: i64) -> &'a [i64] {
    if n == 0 { &[] } else { std::slice::from_raw_parts(p, n as usize) }
}

#[no_mangle]
pub extern "C" fn kz_new() -> *mut Handle {
    if std::env::var_os("KENZO_NATIVE_DEBUG").is_none() { std::panic::set_hook(Box::new(|_| {})); } // errors are reported to Lisp
    Box::into_raw(Box::new(Handle {
        core: Core::new(), worker: None, out: Vec::new(), error: String::new(), broken: false,
    }))
}

/// # Safety
/// `h` comes from `kz_new` and is not used afterwards.
#[no_mangle]
pub unsafe extern "C" fn kz_free(h: *mut Handle) {
    drop(Box::from_raw(h));
    crate::store::trim_memory();
}

/// The number of threads; 0 = chosen from the number of processors.
/// # Safety
/// `h` comes from `kz_new`.
#[no_mangle]
pub unsafe extern "C" fn kz_threads(h: *mut Handle, n: i64) -> i64 {
    let n = default_threads(n);
    (*h).core.threads = n;
    n as i64
}

fn default_threads(n: i64) -> usize {
    if n > 0 {
        n as usize
    } else {
        // half of them are usually the second thread of the same core
        std::thread::available_parallelism().map_or(1, |n| n.get().div_ceil(2)).min(16)
    }
}

/// Rank and elementary divisors of an integer matrix, see smith.rs.
/// Input: numbers of rows and of columns, then for each row its number of terms
/// and its terms (column, value), the columns increasing, from 1.
/// Output: the rank; the number of primes, and for each prime p, p, the number
/// of exponents of p in the elementary divisors which are not null, and these
/// exponents in increasing order; the number of the first pivots +-1, their
/// rows (from 1), the same number and their columns.
/// Returns the length of the output, -1 if the library cannot compute it, and
/// -2 - (length needed) if `cap` is too small.
/// # Safety
/// `p` points to `n` integers and `out` to `cap` integers.
#[no_mangle]
pub unsafe extern "C" fn kz_smith(p: *const i64, n: i64, threads: i64, out: *mut i64, cap: i64) -> i64 {
    let a = args(p, n);
    let r = catch_unwind(AssertUnwindSafe(|| {
        let (nrows, ncols) = (a[0] as usize, a[1] as usize);
        let mut k = 2;
        let mut rows = Vec::with_capacity(nrows);
        for _ in 0..nrows {
            let len = a[k] as usize;
            rows.push((0..len).map(|j| (a[k + 1 + 2 * j] as u32, a[k + 2 + 2 * j])).collect::<Vec<_>>());
            k += 1 + 2 * len;
        }
        smith::smith(ncols, &rows, default_threads(threads))
    }));
    let Ok(Ok(s)) = r else { return -1 };
    let mut v = vec![s.rank as i64, s.primes.len() as i64];
    for (p, e) in &s.primes {
        v.push(*p as i64);
        v.push(e.len() as i64);
        v.extend(e.iter().map(|&x| x as i64));
    }
    v.push(s.unit_rows.len() as i64);
    v.extend(s.unit_rows.iter().map(|&x| x as i64 + 1));
    v.push(s.unit_cols.len() as i64);
    v.extend(s.unit_cols.iter().map(|&x| x as i64));
    if v.len() as i64 > cap {
        return -2 - v.len() as i64;
    }
    std::ptr::copy_nonoverlapping(v.as_ptr(), out, v.len());
    v.len() as i64
}

/// Adds a space: 0 (a leaf, followed by its tables) | 1 base | 2 a b | 3 base loop-space.
/// Tables: number of dimensions, then for each dimension the number of simplices,
/// for each simplex its faces (dgop generator) and its boundary (a combination).
/// # Safety
/// `p` points to `n` integers.
#[no_mangle]
pub unsafe extern "C" fn kz_space(h: *mut Handle, p: *const i64, n: i64) -> i64 {
    let a = args(p, n);
    guarded(h, move |h| {
        let k = &mut h.core;
        let mut r = Reader(a, 0);
        let s = match r.next() {
            0 => {
                let (mut faces, mut bndr) = (Vec::new(), Vec::new());
                for dmns in 0..r.u() {
                    let (mut f, mut b) = (Vec::new(), Vec::new());
                    for _ in 0..r.u() {
                        let m = if dmns == 0 { 0 } else { dmns + 1 };
                        f.push((0..m).map(|_| (r.u(), r.gen(k))).collect());
                        b.push(r.cmb(k));
                    }
                    faces.push(f);
                    bndr.push(b);
                }
                Space::Leaf { faces, bndr }
            }
            1 => Space::Loop(r.u() as Sp),
            2 => Space::Crts(r.u() as Sp, r.u() as Sp),
            3 => Space::Twisted(r.u() as Sp, r.u() as Sp),
            t => Space::Tower(TSpace::read(t, || r.next())),
        };
        k.add_space(s) as i64
    })
}

/// Adds a morphism: whether its results are stored, operation code, arguments.
/// # Safety
/// `p` points to `n` integers.
#[no_mangle]
pub unsafe extern "C" fn kz_mrph(h: *mut Handle, p: *const i64, n: i64) -> i64 {
    let a = args(p, n);
    guarded(h, move |h| {
        let k = &mut h.core;
        let mut r = Reader(a, 0);
        let store = r.next() != 0;
        let m = |r: &mut Reader| r.u() as usize;
        let code = r.next();
        let op = match code {
            0 => Op::Zero,
            1 => Op::Idnt,
            2 => {
                let n = r.u();
                Op::Sum((0..n).map(|_| (r.next() as i32, r.u() as Mr)).collect())
            }
            3 => Op::Cmps(m(&mut r), m(&mut r)),
            4 => Op::Sigma(m(&mut r), m(&mut r)),
            5 => Op::Bndr(m(&mut r)),
            6 => Op::Diagonal(m(&mut r)),
            7 => Op::Aw(m(&mut r), m(&mut r)),
            8 => Op::Eml,
            9 => Op::EzHmtp(m(&mut r)),
            10 => Op::DtauD(m(&mut r), m(&mut r)),
            11 => Op::Contraction(m(&mut r), r.gen(k)),
            12 => Op::TnsrDffr(m(&mut r), m(&mut r)),
            13 => Op::Tnsr(m(&mut r), m(&mut r), r.next() != 0),
            14 => Op::CobarVrtcDffr(m(&mut r)),
            15 => Op::CobarHrznDffr(m(&mut r)),
            16 => Op::CobarMrph(m(&mut r)),
            17 => Op::CobarHmtp(m(&mut r), m(&mut r)),
            18 => Op::LsHatLeftPrtr(m(&mut r)),
            19 => Op::LsLeftF,
            20 => Op::LsLeftG(r.gen(k)),
            21 => Op::LsLeftH,
            22 => Op::LsRightF,
            23 => Op::LsRightG(r.gen(k)),
            24 => {
                let d = r.u();
                let v = r.cmb(k);
                let known = v.iter().map(|t| (t.g, t.c));
                // the generators where the class is null come after
                let zeros: Vec<Gen> = (0..r.u()).map(|_| r.gen(k)).collect();
                let all = known.chain(zeros.into_iter().map(|g| (g, 0))).collect();
                Op::Tower(TOp::Class(d, std::sync::Arc::new(all)))
            }
            25 => Op::Tower(TOp::FibrationDtauD(m(&mut r))),
            26 => Op::Tower(TOp::CsF(m(&mut r), m(&mut r), m(&mut r))),
            27 => Op::Tower(TOp::CsG(m(&mut r), m(&mut r), m(&mut r))),
            28 => Op::Tower(TOp::CsH(m(&mut r), m(&mut r))),
            29 => Op::Tower(TOp::BarVrtcDffr(m(&mut r))),
            30 => Op::Tower(TOp::BarHrznDffr(m(&mut r))),
            31 => Op::Tower(TOp::BarMrph(m(&mut r))),
            32 => Op::Tower(TOp::BarHmtp(m(&mut r), m(&mut r))),
            33 => Op::Tower(TOp::BarAprd),
            34 => Op::Tower(TOp::CircleAprd),
            35 => Op::Tower(TOp::GroupProduct(m(&mut r))),
            36 => Op::Tower(TOp::Kz1F),
            37 => Op::Tower(TOp::Kz1G),
            38 => Op::Tower(TOp::Kz1H),
            40 => Op::Tower(TOp::PeriodicDffr(r.u())),
            41 => Op::Tower(TOp::ZmF(r.u())),
            42 => Op::Tower(TOp::ZmG(r.u())),
            43 => Op::Tower(TOp::ZmH(r.u())),
            39 => {
                let d = r.next() as i32;
                let n = r.u();
                let l = (0..n).map(|_| (r.u(), r.u(), r.next() as i32, r.u() as Mr)).collect();
                Op::Tower(TOp::Blocks(std::sync::Arc::new(l), d))
            }
            t => panic!("bad morphism code {t}"),
        };
        k.add_node(op, store) as i64
    })
}

/// The image by morphism `m` of a combination of degree `deg`, coded as
/// number of terms, (coefficient generator)*.  Returns the length of the
/// result, coded in the same way; `kz_out` gives its address.
/// # Safety
/// `p` points to `n` integers.
#[no_mangle]
pub unsafe extern "C" fn kz_eval(h: *mut Handle, m: i64, deg: i64, p: *const i64, n: i64) -> i64 {
    let a = args(p, n);
    guarded(h, move |h| {
        let worker = h.worker.take().unwrap_or_else(Worker::new);
        let r = worker.run(|| {
            let k = &mut h.core;
            let v = Reader(a, 0).cmb(k);
            let mut w = if k.bounded() {
                k.cmb_bounded(m as Mr, deg as u32, v, 1)
            } else {
                let mut w = Vec::new();
                k.cmb(m as Mr, deg as u32, &v, 1, &mut w);
                w
            };
            normalize(&mut w);
            h.out.clear();
            h.out.push(w.len() as i64);
            for t in &w {
                h.out.push(t.c as i64);
                write_gen(k, t.g, &mut h.out);
            }
            h.out.len() as i64
        });
        h.worker = Some(worker);
        r.unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

/// Bounds the memory of the core inside a computation of `kz_eval`: when it
/// exceeds `limit` bytes (0 = no bound), checked after every `every`
/// generators of the top of the graph, the core is compacted as by
/// `kz_compact`, `min_ratio` in hundredths, `keep` in bytes; see
/// `Core::cmb_bounded`.  For the towers only.  -> 0.
/// # Safety
/// `h` comes from `kz_new`.
#[no_mangle]
pub unsafe extern "C" fn kz_bound(h: *mut Handle, limit: i64, min_ratio: i64, keep: i64, every: i64) -> i64 {
    (*h).core.set_bound(limit.max(0) as usize, min_ratio.max(0) as f64 / 100.0, keep.max(0) as usize,
                        every.max(1) as u64);
    0
}

/// -> the number of compactions inside the computations, see `kz_bound`.
/// # Safety
/// `h` comes from `kz_new`.
#[no_mangle]
pub unsafe extern "C" fn kz_compactions(h: *mut Handle) -> i64 {
    (*h).core.inner_compactions as i64
}

/// Keeps the results asked for again most often and forgets the rest, see
/// `Core::compact`: min_ratio is given in hundredths, max_bytes in bytes.
/// -> the number of kept results, or -1.
/// # Safety
/// `h` comes from `kz_new`.
#[no_mangle]
pub unsafe extern "C" fn kz_compact(h: *mut Handle, min_ratio: i64, max_bytes: i64) -> i64 {
    guarded(h, move |h| {
        let worker = h.worker.take().unwrap_or_else(Worker::new);
        let r = worker.run(|| h.core.compact(min_ratio as f64 / 100.0, max_bytes.max(0) as usize) as i64);
        h.worker = Some(worker);
        r.unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

/// # Safety
/// `h` comes from `kz_new`.
#[no_mangle]
pub unsafe extern "C" fn kz_out(h: *mut Handle) -> *const i64 {
    (*h).out.as_ptr()
}

/// Copies at most `n` bytes of the error message; returns its length.
/// # Safety
/// `p` points to `n` bytes.
#[no_mangle]
pub unsafe extern "C" fn kz_error(h: *mut Handle, p: *mut u8, n: i64) -> i64 {
    let s = (*h).error.as_bytes();
    let n = s.len().min(n as usize);
    std::ptr::copy_nonoverlapping(s.as_ptr(), p, n);
    n as i64
}

/// Stored results, generators, bytes.
/// # Safety
/// `p` points to 3 integers.
#[no_mangle]
pub unsafe extern "C" fn kz_statistics(h: *mut Handle, p: *mut i64) -> i64 {
    for (i, x) in (*h).core.statistics().into_iter().enumerate() {
        *p.add(i) = x as i64;
    }
    if std::env::var_os("KENZO_NATIVE_DEBUG").is_some() {
        eprint!("{}", (*h).core.per_node());
    }
    (*h).core.node_count() as i64
}
