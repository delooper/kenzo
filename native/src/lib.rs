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

use crate::core::*;
use crate::store::*;
use std::panic::{catch_unwind, AssertUnwindSafe};

pub struct Handle {
    core: Core,
    out: Vec<i64>,
    error: String,
    /// set by an error: the tables may be incoherent
    broken: bool,
}

/// Deep recursions are normal here; the memory is only reserved.
const STACK: usize = 1 << 30;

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
                k.gens.intern(BASE, &w)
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
        _ => {
            if kind == ALLP {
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
    std::panic::set_hook(Box::new(|_| {})); // errors are reported to Lisp
    Box::into_raw(Box::new(Handle {
        core: Core::new(), out: Vec::new(), error: String::new(), broken: false,
    }))
}

/// # Safety
/// `h` comes from `kz_new` and is not used afterwards.
#[no_mangle]
pub unsafe extern "C" fn kz_free(h: *mut Handle) {
    drop(Box::from_raw(h));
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
            t => panic!("bad space tag {t}"),
        };
        k.spaces.push(s);
        k.spaces.len() as i64 - 1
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
        std::thread::scope(|s| {
            std::thread::Builder::new().stack_size(STACK)
                .spawn_scoped(s, || {
                    let k = &mut h.core;
                    let v = Reader(a, 0).cmb(k);
                    let mut w = Vec::new();
                    k.cmb(m as Mr, deg as u32, &v, 1, &mut w);
                    normalize(&mut w);
                    h.out.clear();
                    h.out.push(w.len() as i64);
                    for t in &w {
                        h.out.push(t.c as i64);
                        write_gen(k, t.g, &mut h.out);
                    }
                    h.out.len() as i64
                })
                .expect("cannot start the evaluation thread")
                .join()
                .unwrap_or_else(|e| std::panic::resume_unwind(e))
        })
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
