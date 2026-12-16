//! Classifying spaces, the bar construction and Whitehead towers: the spaces
//! and morphisms met in the effective homology of the K(pi,n) and of fibration
//! total spaces.  The comments name the Lisp functions which are reproduced.

use crate::core::*;
use crate::dgop::*;
use crate::store::*;
use std::collections::HashMap;
use std::sync::Arc;

// Payloads of the generators, see store.rs:
pub const ZBAR: u32 = 5; //    the entries of a simplex of K(Z,1), as i32
pub const GBAR: u32 = 6; //    (dgop, generator)*
pub const TAGGED: u32 = 7; //  0 (degree, generator)* for ABAR | 1, 2, 3 generator for BICN

/// Pseudo spaces of the generators of the algebra CIRCLE and of Z-CHCM.
pub const CIRCLE: u32 = 1_000_000;
pub const Z_CHCM: u32 = 1_000_001;

type Absm = (u32, Gen);

/// A hash function for small keys: multiplication, then exchange of the halves.
#[derive(Default)]
pub struct Mix(u64);
impl std::hash::Hasher for Mix {
    fn write(&mut self, _: &[u8]) {
        unreachable!("only integers are hashed")
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64)
    }
    fn write_u64(&mut self, x: u64) {
        let y = x as u128 * 0x9E37_79B9_7F4A_7C15;
        self.0 = (y >> 64) as u64 ^ y as u64
    }
    fn finish(&self) -> u64 {
        self.0
    }
}
pub type Table<K, V> = HashMap<K, V, std::hash::BuildHasherDefault<Mix>>;

pub enum TSpace {
    /// K-Z-1
    Kz1,
    /// R-PROJ-SPACE, the simplicial group K-Z2-1
    Rp,
    /// CLASSIFYING-SPACE of a simplicial group
    Classifying(Sp),
    /// FIBRATION-TOTAL: base, fibre, twisting operator
    Fibration(Sp, Sp, Twist),
}

#[derive(Clone, Copy, Debug)]
pub enum Twist {
    Hopf(i32),
    /// Z-WHITEHEAD or Z2-WHITEHEAD (if the flag is set): degree, class
    Whitehead(bool, u32, Mr),
}

#[derive(Clone, Debug)]
pub enum TOp {
    /// CHML-CLSS, by its values on the generators of one degree
    Class(u32, Arc<Table<Gen, i32>>),
    FibrationDtauD(Sp),
    /// CHCM-VF-REDUCTION-F, -G, -H for CS-VF: classifying space, differential, -H
    CsF(Sp, Mr, Mr),
    CsG(Sp, Mr, Mr),
    CsH(Sp, Mr),
    BarVrtcDffr(Mr),
    /// the argument is the algebra product
    BarHrznDffr(Mr),
    BarMrph(Mr),
    BarHmtp(Mr, Mr),
    BarAprd,
    CircleAprd,
    GroupProduct(Sp),
    Kz1F,
    Kz1G,
    Kz1H,
    /// block matrix between bicones: (source part, target part, sign, morphism)*,
    /// 1, 2, 3 = B, C, D, or 0 if this side is not a bicone; degree
    Blocks(Arc<Vec<(u32, u32, i32, Mr)>>, i32),
}

#[derive(Clone, Copy, PartialEq)]
enum Status {
    Source,
    Target,
    Critical,
}

fn sign(n: u32) -> i32 {
    if n & 1 == 0 { 1 } else { -1 }
}
fn length(x: u32) -> u32 {
    32 - x.leading_zeros()
}
/// NDGNR
fn ndgnr(d: u32, (e, g): Absm) -> Absm {
    (mul(d, e), g)
}
fn pairs(w: &[u32]) -> impl DoubleEndedIterator<Item = Absm> + '_ {
    w.chunks_exact(2).map(|p| (p[0], p[1]))
}

impl TSpace {
    /// code of the space (from 4), arguments
    pub fn read(code: i64, mut next: impl FnMut() -> i64) -> TSpace {
        match code {
            4 => TSpace::Kz1,
            5 => TSpace::Rp,
            6 => TSpace::Classifying(next() as Sp),
            7 => {
                let (base, fibre) = (next() as Sp, next() as Sp);
                let twist = match next() {
                    0 => Twist::Hopf(i32::try_from(next()).expect("coefficient overflow")),
                    k => Twist::Whitehead(k == 2, next() as u32, next() as Mr),
                };
                TSpace::Fibration(base, fibre, twist)
            }
            t => panic!("bad space tag {t}"),
        }
    }
}

impl TOp {
    pub fn degree(&self) -> i32 {
        match self {
            TOp::Class(n, _) => -(*n as i32),
            TOp::FibrationDtauD(_) | TOp::BarVrtcDffr(_) | TOp::BarHrznDffr(_) => -1,
            TOp::CsH(..) | TOp::BarHmtp(..) | TOp::Kz1H => 1,
            TOp::Blocks(_, d) => *d,
            _ => 0,
        }
    }
}

impl Core {
    fn tspace(&self, sp: Sp) -> &TSpace {
        match &self.gr.spaces[sp] {
            Space::Tower(t) => t,
            _ => panic!("a simplicial group is expected"),
        }
    }

    fn classified(&self, sp: Sp) -> Sp {
        match self.tspace(sp) {
            TSpace::Classifying(g) => *g,
            _ => panic!("a classifying space is expected"),
        }
    }

    /// the base point of a simplicial group
    fn identity(&mut self, sp: Sp) -> Gen {
        match self.tspace(sp) {
            TSpace::Kz1 => self.gens.intern(ZBAR, &[]),
            TSpace::Rp => self.gens.base([sp as u32, 0, 0]),
            TSpace::Classifying(_) => self.gens.intern(GBAR, &[]),
            TSpace::Fibration(..) => panic!("a simplicial group is expected"),
        }
    }

    fn gbar(&mut self, l: &[Absm]) -> Gen {
        let w: Vec<u32> = l.iter().flat_map(|&(d, g)| [d, g]).collect();
        self.gens.intern(GBAR, &w)
    }

    /// NORMALIZE-GBAR; `l` has one element for each dimension, from the highest
    fn normalize_gbar(&mut self, l: &[Absm]) -> Absm {
        let n = l.len();
        let mut kept: Vec<Absm> = Vec::with_capacity(n);
        let (mut all, mut rd) = (u32::MAX, 0);
        for (p, &(d, g)) in l.iter().enumerate() {
            if all == 0 {
                kept.extend_from_slice(&l[p..]);
                break;
            }
            let i = (n - 1 - p) as u32;
            if d == mask(i) && all >> i & 1 == 1 {
                rd |= 1 << i;
                for a in &mut kept {
                    a.0 = remove_bit(a.0, i);
                }
            } else {
                kept.push((d, g));
            }
            all &= d;
        }
        (rd, self.gbar(&kept))
    }

    /// UNNORMALIZE-GBAR, without the dimension
    fn unnormalize_gbar(&mut self, (d, g): Absm, idnt: Gen) -> Vec<Absm> {
        let w = self.gens.get(GBAR, g);
        let n = w.len() as u32 / 2 + d.count_ones();
        let mut r = Vec::with_capacity(n as usize);
        let (mut it, mut d3) = (pairs(w).rev(), 0);
        for i in 0..n {
            if d >> i & 1 == 1 {
                r.push((mask(i), idnt));
                d3 |= 1 << i;
            } else {
                r.push(ndgnr(d3, it.next().expect("bad gbar")));
            }
        }
        r.reverse();
        r
    }

    /// A-GRML4: the product of two abstract simplices of a simplicial group
    fn product2(&mut self, sp: Sp, dmns: u32, (d1, g1): Absm, (d2, g2): Absm) -> Absm {
        let (d, d1, d2) = common(d1, d2);
        let n = dmns - d.count_ones();
        let r = match *self.tspace(sp) {
            TSpace::Kz1 => {
                // K-Z-1-GRML
                let mut w1 = self.gens.get(ZBAR, g1).iter().map(|&x| x as i32);
                let mut w2 = self.gens.get(ZBAR, g2).iter().map(|&x| x as i32);
                let (mut rd, mut w) = (0, Vec::with_capacity(n as usize));
                for i in 0..n {
                    let a = if d1 >> i & 1 == 0 { w1.next().unwrap() } else { 0 };
                    let b = if d2 >> i & 1 == 0 { w2.next().unwrap() } else { 0 };
                    match a.checked_add(b).expect("coefficient overflow") {
                        0 => rd |= 1 << i,
                        x => w.push(x as u32),
                    }
                }
                (rd, self.gens.intern(ZBAR, &w))
            }
            TSpace::Rp => {
                // K-Z2-1-GRML-INTR
                let rd = mask(n) ^ d1 ^ d2;
                (rd, self.gens.base([sp as u32, n - rd.count_ones(), 0]))
            }
            TSpace::Classifying(g) => {
                // CLASSIFYING-SPACE-GRML-SINTR
                let idnt = self.identity(g);
                let l1 = self.unnormalize_gbar((d1, g1), idnt);
                let l2 = self.unnormalize_gbar((d2, g2), idnt);
                let mut l = Vec::with_capacity(l1.len());
                for (p, (&a, &b)) in l1.iter().zip(&l2).enumerate() {
                    l.push(self.product2(g, n - 1 - p as u32, a, b));
                }
                self.normalize_gbar(&l)
            }
            TSpace::Fibration(..) => panic!("a simplicial group is expected"),
        };
        ndgnr(d, r)
    }

    pub fn tower_face(&mut self, sp: Sp, i: u32, dmns: u32, g: Gen) -> Absm {
        if let TSpace::Kz1 | TSpace::Rp = self.tspace(sp) {
            return self.new_face(sp, i, dmns, g);
        }
        let key = (sp as u64) << 37 | (i as u64) << 32 | g as u64;
        if let Some(&r) = self.faces.get(&key) {
            return r;
        }
        let r = self.new_face(sp, i, dmns, g);
        self.faces.insert(key, r);
        r
    }

    fn new_face(&mut self, sp: Sp, i: u32, dmns: u32, g: Gen) -> Absm {
        match *self.tspace(sp) {
            TSpace::Kz1 => {
                // K-Z-1-FACE
                let w = self.gens.get(ZBAR, g);
                let n = w.len();
                if i == 0 {
                    (0, self.gens.intern(ZBAR, &w[1..]))
                } else if i == dmns {
                    (0, self.gens.intern(ZBAR, &w[..n - 1]))
                } else {
                    let i = i as usize;
                    let k = (w[i - 1] as i32).checked_add(w[i] as i32).expect("coefficient overflow");
                    let mut v = w[..i - 1].to_vec();
                    if k != 0 {
                        v.push(k as u32);
                    }
                    v.extend_from_slice(&w[i + 1..]);
                    (if k == 0 { 1 << (i - 1) } else { 0 }, self.gens.intern(ZBAR, &v))
                }
            }
            TSpace::Rp => {
                if i == 0 || i == dmns {
                    (0, self.gens.base([sp as u32, dmns - 1, 0]))
                } else {
                    (1 << (i - 1), self.gens.base([sp as u32, dmns - 2, 0]))
                }
            }
            TSpace::Classifying(gr) => {
                // CLASSIFYING-SPACE-FACE
                let l: Vec<Absm> = pairs(self.gens.get(GBAR, g)).collect();
                if i == dmns {
                    return self.normalize_gbar(&l[1..]);
                }
                let p = (dmns - 1 - i) as usize; // the element of dimension i
                let mut r = Vec::with_capacity(l.len());
                for (q, &a) in l[..p].iter().enumerate() {
                    r.push(self.aface(gr, i, dmns - 1 - q as u32, a));
                }
                if i > 0 {
                    let f = self.aface(gr, i, i, l[p]);
                    r.push(self.product2(gr, i - 1, l[p + 1], f));
                    r.extend_from_slice(&l[p + 2..]);
                }
                self.normalize_gbar(&r)
            }
            TSpace::Fibration(base, fibre, ..) => {
                // FIBRATION-TOTAL-FACE
                let w = self.gens.get(CRPR, g);
                let (x, y) = ((w[0], w[1]), (w[2], w[3]));
                let f1 = self.aface(base, i, dmns, x);
                let mut f2 = self.aface(fibre, i, dmns, y);
                if i == dmns {
                    let t = self.twisting(sp, dmns, x);
                    f2 = self.product2(fibre, dmns - 1, t, f2);
                }
                self.crpr(f1, f2)
            }
        }
    }

    /// TW-A-SINTR3: the twisting operator of a fibration total space
    fn twisting(&mut self, sp: Sp, dmns: u32, (d, g): Absm) -> Absm {
        let &TSpace::Fibration(base, fibre, twist) = self.tspace(sp) else {
            panic!("a fibration is expected")
        };
        if d >> (dmns - 1) & 1 == 1 {
            return (mask(dmns - 1), self.identity(fibre));
        }
        let key = (sp as u64) << 32 | g as u64;
        if let Some(&t) = self.twists.get(&key) {
            return ndgnr(d, t);
        }
        let n = dmns - d.count_ones();
        let t = match twist {
            Twist::Hopf(0) => (1, self.identity(fibre)),
            Twist::Hopf(k) => (0, self.gens.intern(ZBAR, &[k as u32])),
            Twist::Whitehead(_, k, _) if n < k => (mask(n - 1), self.identity(fibre)),
            Twist::Whitehead(z2, k, class) => {
                let c = self.cocycle(sp, base, k, n, g, class);
                // the chain of the groups K(pi,j), j < k
                let mut groups = vec![fibre];
                while let TSpace::Classifying(h) = *self.tspace(groups[groups.len() - 1]) {
                    groups.push(h);
                }
                groups.reverse();
                self.cocycle_head(&groups, z2, k, n, c)
            }
        };
        self.twists.insert(key, t);
        ndgnr(d, t)
    }

    /// GMSM-COCYCLE: the values of a cohomology class on the faces of dimension
    /// `small` of a simplex, the first vertex being always kept.
    fn cocycle(&mut self, total: Sp, sp: Sp, small: u32, high: u32, g: Gen, class: Mr) -> Vec<(u32, i64)> {
        assert!(high < 24, "dimension too large");
        let full = mask(high);
        let mut faces = vec![(0, 0); full as usize + 1];
        faces[full as usize] = (0, g);
        for n in (small..high).rev() {
            for k in (0..full).filter(|k| k.count_ones() == n) {
                let i = k.trailing_ones();
                let j = if i == length(k) { i + 1 } else { i };
                faces[k as usize] = self.aface(sp, n + 1 - j, n + 1, faces[(k | 1 << i) as usize]);
            }
        }
        let mut r = Vec::new();
        for k in (0..=full).filter(|k| k.count_ones() == small) {
            let (d, f) = faces[k as usize];
            let c = if d == 0 { self.class_value(total, class, small, f) } else { 0 };
            r.push((k, c));
        }
        r
    }

    /// The value of the cohomology class of a fibration on a simplex
    fn class_value(&mut self, total: Sp, class: Mr, deg: u32, g: Gen) -> i64 {
        let key = (total as u64) << 32 | g as u64;
        if let Some(&c) = self.classes.get(&key) {
            return c;
        }
        let v = self.image(class, deg, g, 1);
        let c = v.iter().map(|t| t.c as i64).sum();
        self.give(v);
        self.classes.insert(key, c);
        c
    }

    /// Z-FUNDAMENTAL-GMSM, Z2-FUNDAMENTAL-GMSM
    fn fundamental(&mut self, groups: &[Sp], dmns: u32, value: i32) -> Gen {
        if dmns == 1 {
            return match *self.tspace(groups[0]) {
                TSpace::Rp => self.gens.base([groups[0] as u32, 1, 0]),
                _ => self.gens.intern(ZBAR, &[value as u32]),
            };
        }
        let mut l = vec![(0, self.fundamental(groups, dmns - 1, value))];
        let idnt = self.identity(groups[dmns as usize - 2]);
        l.extend((0..dmns - 1).rev().map(|k| (mask(k), idnt)));
        self.gbar(&l)
    }

    /// Z-COCYCLE-GBAR, Z2-COCYCLE-GBAR
    fn cocycle_gbar(&mut self, groups: &[Sp], z2: bool, n: u32, dmns: u32, mut c: Vec<(u32, i64)>) -> Absm {
        if z2 {
            c.iter_mut().for_each(|x| x.1 &= 1);
        }
        let value = |x: i64| i32::try_from(x).expect("coefficient overflow");
        if n == 1 {
            let (mut d, mut w) = (0, Vec::new());
            for (i, &(_, x)) in c.iter().rev().enumerate() {
                if x == 0 { d |= 1 << i } else { w.push(value(x) as u32) }
            }
            return if z2 {
                (d, self.gens.base([groups[0] as u32, w.len() as u32, 0]))
            } else {
                (d, self.gens.intern(ZBAR, &w))
            };
        }
        if n == dmns {
            return match value(c[0].1) {
                0 => (mask(dmns), self.gens.intern(GBAR, &[])),
                x => (0, self.fundamental(groups, dmns, x)),
            };
        }
        let (c1, c2) = split(c, z2);
        let head = self.cocycle_gbar(groups, z2, n - 1, dmns - 1, c2);
        let tail = self.cocycle_gbar(groups, z2, n, dmns - 1, c1);
        let idnt = self.identity(groups[n as usize - 2]);
        let mut l = vec![head];
        l.extend(self.unnormalize_gbar(tail, idnt));
        self.normalize_gbar(&l)
    }

    /// Z-COCYCLE-GBAR-HEAD, Z2-COCYCLE-GBAR-HEAD
    fn cocycle_head(&mut self, groups: &[Sp], z2: bool, n: u32, dmns: u32, mut c: Vec<(u32, i64)>) -> Absm {
        assert!(n > 1);
        if z2 {
            c.iter_mut().for_each(|x| x.1 &= 1);
        }
        if n == dmns {
            return match i32::try_from(c[0].1).expect("coefficient overflow") {
                0 => (mask(dmns - 1), self.identity(groups[n as usize - 2])),
                x => (0, self.fundamental(groups, dmns - 1, x)),
            };
        }
        let (_, c2) = split(c, z2);
        self.cocycle_gbar(groups, z2, n - 1, dmns - 1, c2)
    }

    // -------------------------------------------------------- vector fields

    /// EZ-VF: status, degeneracies of the other simplex, incidence number
    fn ez_vf(&self, n: u32, d1: u32, d2: u32) -> (Status, u32, u32, i32) {
        let diag = length(mask(n) & !(d1 | d2));
        let bend = length(d1 & (d2 >> 1));
        if diag < bend {
            let (m0, m, m1) = (mask(bend - 1), mask(bend), mask(bend + 1));
            (Status::Target, (d1 & !m) >> 1 | d1 & m0, (d2 & !m1) >> 1 | d2 & m, sign(bend))
        } else if bend < diag {
            let m = mask(diag - 1);
            (Status::Source, (d1 & !m) << 1 | 1 << (diag - 1) | d1 & m,
             (d2 & !m) << 1 | 1 << diag | d2 & m, sign(diag))
        } else {
            (Status::Critical, 0, 0, 0)
        }
    }

    /// CS-VF: status, other simplex, incidence number
    fn cs_vf(&mut self, gr: Sp, n: u32, g: Gen) -> (Status, Gen, i32) {
        if n == 0 {
            return (Status::Critical, 0, 0);
        }
        assert!(n > 1, "this group is not reduced");
        let l: Vec<Absm> = pairs(self.gens.get(GBAR, g)).collect();
        let (df, gf) = l[0];
        let (dr, gr2) = self.normalize_gbar(&l[1..]);
        let idnt = self.identity(gr);
        let (s, d1, d2, inc) = self.ez_vf(n - 1, dr, df);
        let (s, first, rest, inc) = if s != Status::Critical {
            (s, (d2, gf), (d1, gr2), inc)
        } else {
            let (s, v, inc) = self.cs_vf(gr, n - 1 - dr.count_ones(), gr2);
            match s {
                Status::Critical => return (s, 0, 0),
                Status::Source => (s, (df << 1 | 1, gf), (dr << 1, v), inc),
                Status::Target => (s, (df >> 1, gf), (dr >> 1, v), inc),
            }
        };
        let mut l = vec![first];
        l.extend(self.unnormalize_gbar(rest, idnt));
        (s, self.gbar(&l), inc)
    }

    /// G-CS-ISOF-GNRT
    fn isof(&mut self, g: Gen) -> Gen {
        let w = self.gens.get(GBAR, g);
        let n = w.len() as u32 / 2;
        let mut l: Vec<(u32, Gen)> = Vec::new();
        for (p, (d, g)) in pairs(w).enumerate() {
            if d == mask(n - 1 - p as u32) && !l.is_empty() {
                l.last_mut().unwrap().0 += 1;
            } else {
                l.push((1, g));
            }
        }
        let mut v = vec![0];
        v.extend(l.iter().rev().flat_map(|&(d, g)| [d, g]));
        self.gens.intern(TAGGED, &v)
    }

    /// G-CS-ISOG-GNRT
    fn isog(&mut self, gr: Sp, g: Gen) -> Gen {
        let idnt = self.identity(gr);
        let mut l = Vec::new();
        let mut n = 0;
        for (d, g) in pairs(self.abar(g)) {
            l.extend((n..n + d - 1).map(|k| (mask(k), idnt)));
            l.push((mask(n), g));
            n += d;
        }
        l.reverse();
        self.gbar(&l)
    }

    fn abar(&self, g: Gen) -> &'static [u32] {
        let w = self.gens.get(TAGGED, g);
        assert!(w[0] == 0, "an abar is expected");
        &w[1..]
    }

    fn intern_abar(&mut self, parts: &[&[u32]]) -> Gen {
        let mut v = vec![0];
        parts.iter().for_each(|p| v.extend_from_slice(p));
        self.gens.intern(TAGGED, &v)
    }

    // ----------------------------------------------------------- morphisms

    /// Adds to `out` the image of `g`, multiplied by `c`.
    pub fn tower(&mut self, m: Mr, op: &TOp, deg: u32, g: Gen, c: i32, out: &mut Vec<Term>) {
        match *op {
            TOp::Class(n, ref values) => {
                if deg == n {
                    let x = *values.get(&g).expect("unknown generator in a cohomology class");
                    let g = self.gens.base([Z_CHCM, 0, 0]);
                    out.push(Term { g, c: mul_c(c, x) });
                }
            }
            TOp::FibrationDtauD(sp) => {
                if deg == 0 {
                    return;
                }
                let &TSpace::Fibration(base, fibre, ..) = self.tspace(sp) else { panic!() };
                let w = self.gens.get(CRPR, g);
                let (x, y) = ((w[0], w[1]), (w[2], w[3]));
                let t = self.twisting(sp, deg, x);
                if t.0 == mask(deg - 1) {
                    return;
                }
                let f1 = self.aface(base, deg, deg, x);
                let f2 = self.aface(fibre, deg, deg, y);
                let t2 = self.product2(fibre, deg - 1, t, f2);
                let s = mul_c(c, sign(deg));
                for (f2, s) in [(t2, s), (f2, mul_c(s, -1))] {
                    if f1.0 & f2.0 == 0 {
                        let g = self.gens.intern(CRPR, &[f1.0, f1.1, f2.0, f2.1]);
                        out.push(Term { g, c: s });
                    }
                }
            }
            TOp::CsH(sp, dffr) => {
                let gr = self.classified(sp);
                let (s, x, inc) = self.cs_vf(gr, deg, g);
                if s != Status::Source {
                    return;
                }
                let s = mul_c(c, inc);
                out.push(Term { g: x, c: s });
                let v = self.image(dffr, deg + 1, x, 1);
                for t in &v {
                    if t.g != g && self.cs_vf(gr, deg, t.g).0 == Status::Source {
                        self.gen(m, deg, t.g, mul_c(mul_c(s, t.c), -1), out);
                    }
                }
                self.give(v);
            }
            TOp::CsF(sp, dffr, h) => {
                let gr = self.classified(sp);
                match self.cs_vf(gr, deg, g).0 {
                    Status::Critical => {
                        let g = self.isof(g);
                        out.push(Term { g, c });
                    }
                    Status::Source => {
                        let v = self.image(h, deg, g, c);
                        let mut w = self.take();
                        self.cmb(dffr, deg + 1, &v, -1, &mut w);
                        normalize(&mut w);
                        for t in &w {
                            if self.cs_vf(gr, deg, t.g).0 == Status::Critical {
                                let g = self.isof(t.g);
                                out.push(Term { g, c: t.c });
                            }
                        }
                        self.give(v);
                        self.give(w);
                    }
                    Status::Target => {}
                }
            }
            TOp::CsG(sp, dffr, h) => {
                let gr = self.classified(sp);
                let x = self.isog(gr, g);
                out.push(Term { g: x, c });
                if deg > 0 {
                    // H is zero on the generators which are not sources
                    let v = self.image(dffr, deg, x, c);
                    self.cmb(h, deg - 1, &v, -1, out);
                    self.give(v);
                }
            }
            TOp::BarVrtcDffr(dffr) => {
                let l = self.abar(g);
                let mut s = c;
                for j in (0..l.len()).step_by(2) {
                    let v = self.image(dffr, l[j] - 1, l[j + 1], s);
                    for t in &v {
                        let g = self.intern_abar(&[&l[..j], &[l[j] - 1, t.g], &l[j + 2..]]);
                        out.push(Term { g, c: t.c });
                    }
                    self.give(v);
                    s = mul_c(s, sign(l[j]));
                }
            }
            TOp::BarHrznDffr(aprd) => {
                let l = self.abar(g);
                let mut s = c;
                for j in (2..l.len()).step_by(2) {
                    s = mul_c(s, sign(l[j - 2]));
                    let (d1, d2) = (l[j - 2] - 1, l[j] - 1);
                    let x = self.gens.intern(TNPR, &[d1, l[j - 1], d2, l[j + 1]]);
                    let v = self.image(aprd, d1 + d2, x, s);
                    for t in &v {
                        let g = self.intern_abar(&[&l[..j - 2], &[d1 + d2 + 1, t.g], &l[j + 2..]]);
                        out.push(Term { g, c: t.c });
                    }
                    self.give(v);
                }
            }
            TOp::BarMrph(f) => {
                let l = self.abar(g);
                let mut vs = Vec::with_capacity(l.len() / 2);
                for (d, x) in pairs(l) {
                    let v = self.image(f, d - 1, x, 1);
                    if v.is_empty() {
                        return;
                    }
                    vs.push((d, v));
                }
                self.bar_product(&vs, &mut vec![0], &[], c, out);
            }
            TOp::BarHmtp(h, gf) => {
                // the sum of the gf x ... x gf x h x 1 x ... x 1
                let l = self.abar(g);
                let mut vs: Vec<(u32, Vec<Term>)> = Vec::new();
                let mut s = c;
                for j in (0..l.len()).step_by(2) {
                    let (d, x) = (l[j], l[j + 1]);
                    let v = self.image(h, d - 1, x, 1);
                    if !v.is_empty() {
                        vs.push((d + 1, v));
                        self.bar_product(&vs, &mut vec![0], &l[j + 2..], s, out);
                        vs.pop();
                    }
                    if j + 2 < l.len() {
                        let v = self.image(gf, d - 1, x, 1);
                        if v.is_empty() {
                            break;
                        }
                        vs.push((d, v));
                        s = mul_c(s, sign(d));
                    }
                }
            }
            TOp::BarAprd => {
                let w = self.gens.get(TNPR, g);
                let (l1, l2) = (self.abar(w[1]), self.abar(w[3]));
                self.shuffles(w[0], l1, l2, &mut vec![0], c, out);
            }
            TOp::CircleAprd => {
                let w = self.gens.get(TNPR, g);
                if w[0] + w[2] < 2 {
                    let g = self.gens.base([CIRCLE, w[0] + w[2], 0]);
                    out.push(Term { g, c });
                }
            }
            TOp::GroupProduct(sp) => {
                let w = self.gens.get(CRPR, g);
                let (d, g) = self.product2(sp, deg, (w[0], w[1]), (w[2], w[3]));
                if d == 0 {
                    out.push(Term { g, c });
                }
            }
            TOp::Kz1F => {
                if deg < 2 {
                    let x = if deg == 0 { 1 } else { self.gens.get(ZBAR, g)[0] as i32 };
                    let g = self.gens.base([CIRCLE, deg, 0]);
                    out.push(Term { g, c: mul_c(c, x) });
                }
            }
            TOp::Kz1G => {
                let g = self.gens.intern(ZBAR, if deg == 0 { &[] } else { &[1] });
                out.push(Term { g, c });
            }
            TOp::Kz1H => {
                let w = self.gens.get(ZBAR, g);
                if deg == 0 {
                    return;
                }
                let k = w[0] as i32;
                assert!(k.unsigned_abs() < 1 << 24, "coefficient too large");
                let (range, s) = if k > 0 { (1..k, mul_c(c, -1)) } else { (k..0, c) };
                let mut v = vec![1, 0];
                v.extend_from_slice(&w[1..]);
                for i in range {
                    v[1] = i as u32;
                    let g = self.gens.intern(ZBAR, &v);
                    out.push(Term { g, c: s });
                }
            }
            TOp::Blocks(ref l, _) => {
                let (part, x, d) = if l[0].0 == 0 {
                    (0, g, deg)
                } else {
                    let w = self.gens.get(TAGGED, g);
                    (w[0], w[1], if w[0] == 2 { deg + 1 } else { deg })
                };
                for &(from, to, s, f) in l.iter().filter(|b| b.0 == part) {
                    debug_assert!(from == part);
                    let v = self.image(f, d, x, mul_c(c, s));
                    for t in &v {
                        let g = if to == 0 { t.g } else { self.gens.intern(TAGGED, &[to, t.g]) };
                        out.push(Term { g, c: t.c });
                    }
                    self.give(v);
                }
            }
        }
    }

    fn bar_product(&mut self, vs: &[(u32, Vec<Term>)], w: &mut Vec<u32>, tail: &[u32], c: i32, out: &mut Vec<Term>) {
        let Some(((d, v), rest)) = vs.split_first() else {
            let n = w.len();
            w.extend_from_slice(tail);
            let g = self.gens.intern(TAGGED, w);
            w.truncate(n);
            out.push(Term { g, c });
            return;
        };
        for t in v {
            w.extend([*d, t.g]);
            self.bar_product(rest, w, tail, mul_c(c, t.c), out);
            w.truncate(w.len() - 2);
        }
    }

    /// BAR-APRD-IMPL; n1 is the degree of l1
    fn shuffles(&mut self, n1: u32, l1: &[u32], l2: &[u32], w: &mut Vec<u32>, c: i32, out: &mut Vec<Term>) {
        if l1.is_empty() || l2.is_empty() {
            let n = w.len();
            w.extend_from_slice(l1);
            w.extend_from_slice(l2);
            let g = self.gens.intern(TAGGED, w);
            w.truncate(n);
            out.push(Term { g, c });
            return;
        }
        w.extend_from_slice(&l1[..2]);
        self.shuffles(n1 - l1[0], &l1[2..], l2, w, c, out);
        w.truncate(w.len() - 2);
        w.extend_from_slice(&l2[..2]);
        self.shuffles(n1, l1, &l2[2..], w, mul_c(c, sign(l2[0] * n1)), out);
        w.truncate(w.len() - 2);
    }
}

/// The common beginning of the functions *-COCYCLE-GBAR*: the cocycles on the
/// simplices of odd (second) and even numbers, the first one corrected.
fn split(c: Vec<(u32, i64)>, z2: bool) -> (Vec<(u32, i64)>, Vec<(u32, i64)>) {
    let half = |b: u32| c.iter().filter(move |x| x.0 & 1 == b).map(|x| (x.0 >> 1, x.1)).collect::<Vec<_>>();
    let (c1, mut c2) = (half(0), half(1));
    for x in c2.iter_mut().filter(|x| x.0 & 1 == 0) {
        let y = c1.iter().find(|y| y.0 == x.0 + 1).expect("bad cocycle").1;
        x.1 = x.1.checked_sub(y).expect("coefficient overflow");
        if z2 {
            x.1 &= 1;
        }
    }
    (c1, c2)
}
