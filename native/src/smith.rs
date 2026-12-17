//! Rank and elementary divisors of an integer matrix (the boundary matrices of
//! HOMOLOGY), exactly.  Used by `kz_smith`; see `BNDR-DIVISORS` in
//! src/kenzo-9/homology-groups.lisp for the Lisp version, used when this one
//! cannot finish.
//!
//! 1. Gaussian elimination by rows over Z[1/P], where P is a set of primes,
//!    empty at the beginning.  A pivot must be a unit of Z[1/P] (+-1 times a
//!    product of primes of P); when there is none, the primes of the smallest
//!    entry, in absolute value after the primes of P are taken away, are added
//!    to P.  A row is replaced by a.row - b.row' with a a unit of Z[1/P], and
//!    then divided by the part of its content made of primes of P.  Since Q
//!    contains Z[1/P], this gives the rank r exactly, and since every pivot is a
//!    unit of Z[1/P], the Smith form over Z[1/P] is the identity of rank r: the
//!    elementary divisors are products of primes of P.
//! 2. For each prime p of P, the exponents of p in the elementary divisors are
//!    those of the Smith form over Z/p^k (pivot of smallest valuation), as long
//!    as the number of non-null terms of this form is r: then they are all
//!    below k.  The matrix used is the one left by the elimination when the
//!    first pivot which is not +-1 is needed: the pivots +-1 before give a
//!    unimodular block, and the Smith form of the whole matrix is the identity
//!    of this size plus the Smith form of the rest.
//!
//! The rows and the columns of the pivots +-1 of this first phase are given too:
//! see the comment before BNDR-DIVISORS.  The integers are i64, then i128; if
//! they are not enough, or if a prime cannot be found, the result is an error,
//! never a wrong value.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub type Row<T> = Vec<(u32, T)>;

pub trait Int: Copy + Eq + Ord + Send + Sync + std::fmt::Debug {
    fn from_i64(x: i64) -> Option<Self>;
    fn add(self, o: Self) -> Option<Self>;
    fn mul(self, o: Self) -> Option<Self>;
    fn neg(self) -> Self;
    fn abs_u(self) -> u128;
    /// self / d, when d divides self
    fn div_exact(self, d: u128) -> Self;
    /// self mod q, in [0, q)
    fn modq(self, q: u64) -> u64;
    fn is_zero(self) -> bool;
}

// MIN is excluded: its absolute value would not be representable
macro_rules! int {
    ($t:ty) => {
        impl Int for $t {
            fn from_i64(x: i64) -> Option<Self> {
                Some(x as $t).filter(|r| *r != <$t>::MIN)
            }
            fn add(self, o: Self) -> Option<Self> {
                self.checked_add(o).filter(|r| *r != <$t>::MIN)
            }
            fn mul(self, o: Self) -> Option<Self> {
                self.checked_mul(o).filter(|r| *r != <$t>::MIN)
            }
            fn neg(self) -> Self {
                -self
            }
            fn abs_u(self) -> u128 {
                self.unsigned_abs() as u128
            }
            fn div_exact(self, d: u128) -> Self {
                self / (d as $t)
            }
            fn modq(self, q: u64) -> u64 {
                (self as i128).rem_euclid(q as i128) as u64
            }
            fn is_zero(self) -> bool {
                self == 0
            }
        }
    };
}
int!(i64);
int!(i128);

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Smith {
    pub rank: usize,
    /// for each prime, the non-null exponents in the elementary divisors
    pub primes: Vec<(u64, Vec<u32>)>,
    /// rows and columns of the pivots +-1 of the first phase
    pub unit_rows: Vec<u32>,
    pub unit_cols: Vec<u32>,
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// the part of x prime to the primes of P
fn coprime_part(x: u128, primes: &[u64]) -> u128 {
    if primes.is_empty() {
        return x;
    }
    if let Ok(mut y) = u64::try_from(x) {
        for &p in primes {
            while y % p == 0 {
                y /= p;
            }
        }
        return y as u128;
    }
    let mut x = x;
    for &p in primes {
        let p = p as u128;
        while x % p == 0 {
            x /= p;
        }
    }
    x
}

/// the key of a row in the heap: its smallest absolute value prime to P
fn row_key<T: Int>(r: &Row<T>, primes: &[u64]) -> Option<u128> {
    let mut min: Option<u128> = None;
    for t in r {
        let v = coprime_part(t.1.abs_u(), primes);
        if min.is_none_or(|m| v < m) {
            min = Some(v);
            if v == 1 {
                break;
            }
        }
    }
    min
}

/// the prime factors of x, if they can be found by trial division
fn factor(mut x: u128) -> Option<Vec<u64>> {
    let mut rslt = Vec::new();
    let mut d: u128 = 2;
    while d * d <= x {
        if d > 1 << 21 {
            return None;
        }
        if x % d == 0 {
            rslt.push(d as u64);
            while x % d == 0 {
                x /= d;
            }
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if x > 1 {
        // a prime, since there is no factor below its square root
        if x >= 1 << 62 {
            return None;
        }
        rslt.push(x as u64);
    }
    Some(rslt)
}

const OVERFLOW: &str = "the integers are too large";

/// f on each item, with threads if the work is large enough
fn par_map<I: Sync, O: Send>(items: &[I], threads: usize, work: usize,
                             f: impl Fn(&I) -> O + Sync) -> Vec<O> {
    if threads <= 1 || work < 1 << 15 || items.len() < threads {
        return items.iter().map(&f).collect();
    }
    let f = &f;
    std::thread::scope(|s| {
        let handles: Vec<_> = items.chunks(items.len().div_ceil(threads))
            .map(|chunk| s.spawn(move || chunk.iter().map(f).collect::<Vec<_>>()))
            .collect();
        handles.into_iter().flat_map(|h| h.join().unwrap()).collect()
    })
}

/// a row, with the columns which appear in it and those which disappear, and
/// its key in the heap
type Combined<T> = (Row<T>, Vec<u32>, Vec<u32>, Option<u128>);

/// a.rk + b.ri, divided by the part of its content made of primes of P
fn combine<T: Int>(ri: &Row<T>, rk: &Row<T>, a: T, b: T, primes: &[u64])
                   -> Result<Combined<T>, &'static str> {
    let mut out: Row<T> = Vec::with_capacity(ri.len() + rk.len());
    let (mut added, mut removed) = (Vec::new(), Vec::new());
    let (mut s, mut t) = (0, 0);
    while s < ri.len() || t < rk.len() {
        let ci = if s < ri.len() { ri[s].0 } else { u32::MAX };
        let ck = if t < rk.len() { rk[t].0 } else { u32::MAX };
        if ck < ci {
            out.push((ck, rk[t].1.mul(a).ok_or(OVERFLOW)?));
            t += 1;
        } else if ci < ck {
            out.push((ci, ri[s].1.mul(b).ok_or(OVERFLOW)?));
            added.push(ci);
            s += 1;
        } else {
            let v = rk[t].1.mul(a).ok_or(OVERFLOW)?
                .add(ri[s].1.mul(b).ok_or(OVERFLOW)?).ok_or(OVERFLOW)?;
            if v.is_zero() {
                removed.push(ci);
            } else {
                out.push((ci, v));
            }
            s += 1;
            t += 1;
        }
    }
    if !primes.is_empty() && !out.is_empty() {
        let content = out.iter().fold(0, |g, t| gcd(g, t.1.abs_u()));
        let d = content / coprime_part(content, primes);
        if d > 1 {
            for t in &mut out {
                t.1 = t.1.div_exact(d);
            }
        }
    }
    let key = row_key(&out, primes);
    Ok((out, added, removed, key))
}

struct Exact<T> {
    rows: Vec<Row<T>>,
    ver: Vec<u32>,
    /// column -> rows where it may appear
    cols: Vec<Vec<u32>>,
    /// column -> number of non-null terms
    cnt: Vec<u32>,
    /// (smallest absolute value prime to P, length, row, version)
    heap: BinaryHeap<Reverse<(u128, u32, u32, u32)>>,
    primes: Vec<u64>,
}

impl<T: Int> Exact<T> {
    fn term(&self, i: u32, c: u32) -> Option<T> {
        let r = &self.rows[i as usize];
        r.binary_search_by_key(&c, |t| t.0).ok().map(|k| r[k].1)
    }
    fn schedule(&mut self, i: u32) {
        let r = &self.rows[i as usize];
        if let Some(m) = row_key(r, &self.primes) {
            self.heap.push(Reverse((m, r.len() as u32, i, self.ver[i as usize])));
        }
    }
    fn reschedule_all(&mut self) {
        self.heap.clear();
        for i in 0..self.rows.len() as u32 {
            self.schedule(i);
        }
    }
    /// a pivot (row, column, smallest value prime to P): among the rows of
    /// smallest such value, the term of smallest Markowitz cost
    fn choose(&mut self) -> Option<(u32, u32, u128)> {
        let mut cand = Vec::new();
        let mut best: Option<(u64, u32, u32)> = None;
        let mut min = 0;
        loop {
            if cand.len() >= 32 || best.is_some_and(|b| b.0 == 0) {
                break;
            }
            match self.heap.peek() {
                None => break,
                Some(Reverse(t)) if !cand.is_empty() && t.0 > min => break,
                _ => {}
            }
            let Reverse(t) = self.heap.pop().unwrap();
            let (m, len, i, v) = t;
            if v != self.ver[i as usize] {
                continue;
            }
            cand.push(t);
            min = m;
            for &(c, x) in &self.rows[i as usize] {
                if coprime_part(x.abs_u(), &self.primes) == m {
                    let cost = (len as u64 - 1) * (self.cnt[c as usize] as u64 - 1);
                    if best.is_none_or(|b| cost < b.0) {
                        best = Some((cost, i, c));
                    }
                }
            }
        }
        let best = best?;
        for t in cand {
            if t.2 != best.1 {
                self.heap.push(Reverse(t));
            }
        }
        Some((best.1, best.2, min))
    }
    /// takes the row i away, after having taken its column c away from the
    /// other rows
    fn pivot(&mut self, i: u32, c: u32, threads: usize) -> Result<(), &'static str> {
        let ri = std::mem::take(&mut self.rows[i as usize]);
        self.ver[i as usize] += 1;
        for &(c2, _) in &ri {
            self.cnt[c2 as usize] -= 1;
        }
        let x = ri[ri.binary_search_by_key(&c, |t| t.0).unwrap()].1;
        let mut col = std::mem::take(&mut self.cols[c as usize]);
        col.sort_unstable();
        col.dedup();
        let targets: Vec<(u32, T)> = col.into_iter()
            .filter_map(|k| self.term(k, c).map(|y| (k, y))).collect();
        let (rows, primes, ri) = (&self.rows, &self.primes, &ri);
        let results = par_map(&targets, threads, targets.len() * ri.len(), |&(k, y)| {
            let g = gcd(x.abs_u(), y.abs_u());
            combine(ri, &rows[k as usize], x.div_exact(g), y.div_exact(g).neg(), primes)
        });
        for (&(k, _), r) in targets.iter().zip(results) {
            let (row, added, removed, key) = r?;
            for c2 in added {
                self.cols[c2 as usize].push(k);
                self.cnt[c2 as usize] += 1;
            }
            for c2 in removed {
                self.cnt[c2 as usize] -= 1;
            }
            self.ver[k as usize] += 1;
            if let Some(m) = key {
                self.heap.push(Reverse((m, row.len() as u32, k, self.ver[k as usize])));
            }
            self.rows[k as usize] = row;
        }
        Ok(())
    }
}

/// The elimination over Z[1/P]: rank, primes, rows and columns of the first
/// pivots +-1, and the rows left after them.
#[allow(clippy::type_complexity)]
fn exact<T: Int>(ncols: usize, input: &[Row<i64>], threads: usize)
                 -> Result<(usize, Vec<u64>, Vec<u32>, Vec<u32>, Vec<Row<T>>), &'static str> {
    let mut e = Exact::<T> {
        rows: Vec::with_capacity(input.len()),
        ver: vec![0; input.len()],
        cols: vec![Vec::new(); ncols + 1],
        cnt: vec![0; ncols + 1],
        heap: BinaryHeap::new(),
        primes: Vec::new(),
    };
    for (i, r) in input.iter().enumerate() {
        let mut row = Vec::with_capacity(r.len());
        for &(c, x) in r {
            if x != 0 {
                row.push((c, T::from_i64(x).ok_or(OVERFLOW)?));
                e.cols[c as usize].push(i as u32);
                e.cnt[c as usize] += 1;
            }
        }
        e.rows.push(row);
    }
    e.reschedule_all();
    let (mut rank, mut unit_rows, mut unit_cols) = (0, Vec::new(), Vec::new());
    let mut core: Option<Vec<Row<T>>> = None;
    while let Some((i, c, m)) = e.choose() {
        if core.is_none() && e.term(i, c).unwrap().abs_u() != 1 {
            core = Some(e.rows.iter().filter(|r| !r.is_empty()).cloned().collect());
        }
        if m != 1 {
            // no pivot is a unit of Z[1/P]
            e.primes.extend(factor(m).ok_or("a prime factor cannot be found")?);
            e.reschedule_all();
            continue;
        }
        if core.is_none() {
            unit_rows.push(i);
            unit_cols.push(c);
        }
        rank += 1;
        e.pivot(i, c, threads)?;
    }
    Ok((rank, e.primes, unit_rows, unit_cols, core.unwrap_or_default()))
}

fn inverse(a: u64, q: u64) -> u64 {
    let (mut r0, mut r1, mut s0, mut s1) = (q as i128, a as i128, 0i128, 1i128);
    while r1 != 0 {
        let k = r0 / r1;
        (r0, r1) = (r1, r0 - k * r1);
        (s0, s1) = (s1, s0 - k * s1);
    }
    s0.rem_euclid(q as i128) as u64
}

/// The exponents of p in the Smith form of the matrix over Z/p^k, k as large
/// as possible with p^k below 2^62: the non-null ones, and the number of
/// pivots.
fn local<T: Int>(p: u64, rows: &[Row<T>], ncols: usize, threads: usize) -> (Vec<u32>, usize) {
    let mut q = p;
    while q <= (1 << 62) / p {
        q *= p;
    }
    let val = |mut x: u64| {
        let mut v = 0;
        while x % p == 0 {
            x /= p;
            v += 1;
        }
        v
    };
    let mulmod = |a: u64, b: u64| ((a as u128 * b as u128) % q as u128) as u64;
    let mut rows: Vec<Row<u64>> = rows.iter().map(|r| {
        r.iter().map(|&(c, x)| (c, x.modq(q))).filter(|t| t.1 != 0).collect()
    }).collect();
    let mut cols = vec![Vec::new(); ncols + 1];
    let mut cnt = vec![0u32; ncols + 1];
    for (i, r) in rows.iter().enumerate() {
        for t in r {
            cols[t.0 as usize].push(i as u32);
            cnt[t.0 as usize] += 1;
        }
    }
    let mut ver = vec![0u32; rows.len()];
    let mut heap = BinaryHeap::new();
    let key = |r: &Row<u64>| r.iter().map(|t| val(t.1)).min();
    for (i, r) in rows.iter().enumerate() {
        if let Some(m) = key(r) {
            heap.push(Reverse((m, r.len(), i as u32, 0u32)));
        }
    }
    let (mut exponents, mut pivots) = (Vec::new(), 0);
    while let Some(Reverse((m, _, i, v))) = heap.pop() {
        if v != ver[i as usize] {
            continue;
        }
        // the smallest valuation is m: a term of valuation m, in the column of
        // fewest terms
        let ri = std::mem::take(&mut rows[i as usize]);
        ver[i as usize] += 1;
        let &(c, x) = ri.iter().filter(|t| val(t.1) == m).min_by_key(|t| cnt[t.0 as usize]).unwrap();
        pivots += 1;
        if m > 0 {
            exponents.push(m);
        }
        for t in &ri {
            cnt[t.0 as usize] -= 1;
        }
        let pm = p.pow(m);
        let u = inverse(x / pm, q);
        let mut col = std::mem::take(&mut cols[c as usize]);
        col.sort_unstable();
        col.dedup();
        let targets: Vec<(u32, u64)> = col.into_iter().filter_map(|b| {
            let r = &rows[b as usize];
            r.binary_search_by_key(&c, |t| t.0).ok().map(|z| (b, r[z].1))
        }).collect();
        let (rows_ref, ri) = (&rows, &ri);
        let results = par_map(&targets, threads, targets.len() * ri.len(), |&(b, y)| {
            // y + lambda x = 0 mod q, since y is a multiple of p^m
            let lambda = (q - mulmod(y / pm, u)) % q;
            let rb = &rows_ref[b as usize];
            let mut out = Vec::with_capacity(rb.len() + ri.len());
            let (mut added, mut removed) = (Vec::new(), Vec::new());
            let mut j = 0;
            for &(cx, rx) in ri {
                while j < rb.len() && rb[j].0 < cx {
                    out.push(rb[j]);
                    j += 1;
                }
                let pr = mulmod(lambda, rx);
                if j < rb.len() && rb[j].0 == cx {
                    let w = (rb[j].1 + pr) % q;
                    if w != 0 {
                        out.push((cx, w));
                    } else {
                        removed.push(cx);
                    }
                    j += 1;
                } else if pr != 0 {
                    out.push((cx, pr));
                    added.push(cx);
                }
            }
            out.extend_from_slice(&rb[j..]);
            (out, added, removed)
        });
        for (&(b, _), (out, added, removed)) in targets.iter().zip(results) {
            for c2 in added {
                cols[c2 as usize].push(b);
                cnt[c2 as usize] += 1;
            }
            for c2 in removed {
                cnt[c2 as usize] -= 1;
            }
            ver[b as usize] += 1;
            if let Some(m2) = key(&out) {
                heap.push(Reverse((m2, out.len(), b, ver[b as usize])));
            }
            rows[b as usize] = out;
        }
    }
    (exponents, pivots)
}

fn smith_with<T: Int>(ncols: usize, rows: &[Row<i64>], threads: usize) -> Result<Smith, &'static str> {
    let (rank, primes, unit_rows, unit_cols, core) = exact::<T>(ncols, rows, threads)?;
    let needed = rank - unit_rows.len();
    let core = &core;
    let inner = (threads / primes.len().max(1)).max(1);
    let locals: Vec<(u64, Vec<u32>, usize)> = par_map(&primes, threads.min(primes.len()), usize::MAX, |&p| {
        let (e, n) = local(p, core, ncols, inner);
        (p, e, n)
    });
    let mut rslt = Smith { rank, primes: Vec::new(), unit_rows, unit_cols };
    for (p, mut e, n) in locals {
        if n != needed {
            return Err("an exponent is too large");
        }
        e.sort_unstable();
        if !e.is_empty() {
            rslt.primes.push((p, e));
        }
    }
    Ok(rslt)
}

/// rows: the non-null terms (column, value) of each row, the columns increasing
/// and at most ncols
pub fn smith(ncols: usize, rows: &[Row<i64>], threads: usize) -> Result<Smith, &'static str> {
    smith_with::<i64>(ncols, rows, threads)
        .or_else(|_| smith_with::<i128>(ncols, rows, threads))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn divisors(s: &Smith) -> Vec<u128> {
        let n = s.primes.iter().map(|t| t.1.len()).max().unwrap_or(0);
        (0..n).map(|j| {
            s.primes.iter().map(|(p, e)| {
                let k = j as isize - (n - e.len()) as isize;
                if k < 0 { 1 } else { (*p as u128).pow(e[k as usize]) }
            }).product()
        }).collect()
    }

    fn dense(m: &[&[i64]]) -> Vec<Row<i64>> {
        m.iter().map(|r| r.iter().enumerate().filter(|t| *t.1 != 0)
                     .map(|(c, &x)| (c as u32 + 1, x)).collect()).collect()
    }

    #[test]
    fn small() {
        let m = dense(&[&[2, 4, 4], &[-6, 6, 12], &[10, -4, -16]]);
        let s = smith(3, &m, 1).unwrap();
        assert_eq!((s.rank, divisors(&s)), (3, vec![2, 6, 12]));
        let m = dense(&[&[1, 2], &[3, 4], &[5, 6]]);
        let s = smith(2, &m, 1).unwrap();
        assert_eq!((s.rank, divisors(&s)), (2, vec![2]));
        let m = dense(&[&[2], &[1]]);
        assert_eq!(divisors(&smith(1, &m, 1).unwrap()), Vec::<u128>::new());
        let m = dense(&[&[6, 0], &[0, 35]]);
        let s = smith(2, &m, 2).unwrap();
        assert_eq!((s.rank, divisors(&s)), (2, vec![210]));
        let m = dense(&[&[4, 0, 0], &[0, 6, 0], &[0, 0, 0]]);
        let s = smith(3, &m, 1).unwrap();
        assert_eq!((s.rank, divisors(&s)), (2, vec![2, 12]));
    }

    /// against a slow and simple Smith form, on random matrices
    #[test]
    fn random() {
        fn slow(mut a: Vec<Vec<i128>>) -> (usize, Vec<u128>) {
            let (n, m) = (a.len(), a[0].len());
            let mut d = Vec::new();
            for t in 0..n.min(m) {
                // the smallest non-null term of the rest at (t, t)
                let Some((i, j)) = (t..n).flat_map(|i| (t..m).map(move |j| (i, j)))
                    .filter(|&(i, j)| a[i][j] != 0).min_by_key(|&(i, j)| a[i][j].abs()) else { break };
                a.swap(t, i);
                for r in a.iter_mut() { r.swap(t, j); }
                loop {
                    let mut done = true;
                    for i in t + 1..n {
                        let q = a[i][t].div_euclid(a[t][t]);
                        for j in t..m { a[i][j] -= q * a[t][j]; }
                        if a[i][t] != 0 { done = false; }
                    }
                    for j in t + 1..m {
                        let q = a[t][j].div_euclid(a[t][t]);
                        for i in t..n { a[i][j] -= q * a[i][t]; }
                        if a[t][j] != 0 { done = false; }
                    }
                    // a term not divisible by the pivot is brought to its row
                    if done {
                        if let Some((i, j)) = (t + 1..n).flat_map(|i| (t + 1..m).map(move |j| (i, j)))
                            .find(|&(i, j)| a[i][j] % a[t][t] != 0) {
                            for k in t..m { a[t][k] += a[i][k]; }
                            let _ = j;
                            done = false;
                        }
                    }
                    if done { break; }
                    let Some((i, j)) = (t..n).flat_map(|i| (t..m).map(move |j| (i, j)))
                        .filter(|&(i, j)| a[i][j] != 0 && (i == t || j == t))
                        .min_by_key(|&(i, j)| a[i][j].abs()) else { break };
                    a.swap(t, i);
                    for r in a.iter_mut() { r.swap(t, j); }
                }
                d.push(a[t][t].unsigned_abs());
            }
            (d.len(), d.into_iter().filter(|&x| x != 1).collect())
        }
        let mut seed: u64 = 12345;
        let mut rnd = |k: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % k
        };
        for case in 0..3000 {
            let (n, m) = (1 + rnd(7) as usize, 1 + rnd(7) as usize);
            let a: Vec<Vec<i128>> = (0..n).map(|_| (0..m).map(|_| {
                if rnd(3) == 0 { 0 } else {
                    let x = [1, 2, 3, 4, 6, 8, 9, 12][rnd(8) as usize] as i128;
                    if rnd(2) == 0 { x } else { -x }
                }
            }).collect()).collect();
            let rows: Vec<Row<i64>> = a.iter().map(|r| r.iter().enumerate().filter(|t| *t.1 != 0)
                .map(|(c, &x)| (c as u32 + 1, x as i64)).collect()).collect();
            let s = smith(m, &rows, 1 + case % 2).unwrap();
            assert_eq!((s.rank, divisors(&s)), slow(a.clone()), "{a:?}");
        }
    }
}
