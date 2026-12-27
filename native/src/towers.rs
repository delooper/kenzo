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
/// Pseudo space of the generators of the periodic complexes ZM-PERIODIC.
pub const PERIODIC: u32 = 1_000_002;

type Absm = (u32, Gen);

/// A hash function for small keys: multiplication, then exchange of the halves.
#[derive(Default)]
pub struct Mix(u64);
impl std::hash::Hasher for Mix {
    fn write(&mut self, l: &[u8]) {
        for x in l.chunks(8) {
            let mut b = [0; 8];
            b[..x.len()].copy_from_slice(x);
            self.write_u64(u64::from_le_bytes(b));
        }
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(x as u64)
    }
    fn write_u64(&mut self, x: u64) {
        let y = (x ^ self.0.rotate_left(23)) as u128 * 0x9E37_79B9_7F4A_7C15;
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
    /// K-G-1 of a cyclic group Z/m (k-g-n.lisp): the simplices are those of
    /// K-Z-1, with entries in 1..m-1
    Kzm1(u32),
    /// CLASSIFYING-SPACE of a simplicial group
    Classifying(Sp),
    /// FIBRATION-TOTAL: base, fibre, twisting operator
    Fibration(Sp, Sp, Twist),
}

#[derive(Clone, Copy, Debug)]
pub enum Twist {
    Hopf(i32),
    /// Z-WHITEHEAD, Z2-WHITEHEAD or ZM-WHITEHEAD: the modulus (0 for Z),
    /// degree, class
    Whitehead(u32, u32, Mr),
    /// The base is the classifying space of the fibre
    Universal,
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
    /// m, total space, t: for the perturbation m(b * f) of a twisted Eilenberg-Zilber
    /// reduction, see `brown`; t is the twisting cochain, a Cochain
    Linear(Mr, Sp, Mr),
    /// fibre, modulus, n, t: the twisting cochain, on a simplex given by the values of
    /// the cocycle (of degree n) as by `Core::class_simplex`; t is the same one on the
    /// products of a simplex of the classifying space by 1
    Cochain(Sp, u32, u32, Mr),
    Kz1F,
    Kz1G,
    Kz1H,
    /// ZM-PERIODIC, ZM1-RDCT-F, -G, -H (k-g-n.lisp), for Z/m
    PeriodicDffr(u32),
    ZmF(u32),
    ZmG(u32),
    ZmH(u32),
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
/// x modulo the modulus of a Whitehead fibration (0 for Z)
fn reduce(x: i64, modulus: u32) -> i64 {
    if modulus == 0 { x } else { x.rem_euclid(modulus as i64) }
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
            8 => TSpace::Kzm1(next() as u32),
            7 => {
                let (base, fibre) = (next() as Sp, next() as Sp);
                let twist = match next() {
                    0 => Twist::Hopf(i32::try_from(next()).expect("coefficient overflow")),
                    1 => Twist::Whitehead(0, next() as u32, next() as Mr),
                    2 => Twist::Whitehead(2, next() as u32, next() as Mr),
                    3 => Twist::Whitehead(next() as u32, next() as u32, next() as Mr),
                    k => panic!("bad twist tag {k}"),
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
            TOp::CsH(..) | TOp::BarHmtp(..) | TOp::Kz1H | TOp::ZmH(_) => 1,
            TOp::Linear(..) | TOp::Cochain(..) | TOp::PeriodicDffr(_) => -1,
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
            TSpace::Kz1 | TSpace::Kzm1(_) => self.gens.intern(ZBAR, &[]),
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
            TSpace::Kz1 | TSpace::Kzm1(_) => {
                // K-Z-1-GRML, K-G-1-GRML
                let m = if let TSpace::Kzm1(m) = *self.tspace(sp) { m as i32 } else { 0 };
                let mut w1 = self.gens.get(ZBAR, g1).iter().map(|&x| x as i32);
                let mut w2 = self.gens.get(ZBAR, g2).iter().map(|&x| x as i32);
                let (mut rd, mut w) = (0, Vec::with_capacity(n as usize));
                for i in 0..n {
                    let a = if d1 >> i & 1 == 0 { w1.next().unwrap() } else { 0 };
                    let b = if d2 >> i & 1 == 0 { w2.next().unwrap() } else { 0 };
                    let x = a.checked_add(b).expect("coefficient overflow");
                    match if m == 0 { x } else { x % m } {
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
        if let TSpace::Kz1 | TSpace::Kzm1(_) | TSpace::Rp = self.tspace(sp) {
            return self.new_face(sp, i, dmns, g);
        }
        let key = (sp as u64) << 37 | (i as u64) << 32 | g as u64;
        if let Some(&r) = self.faces.get(&key) {
            return r;
        }
        let r = self.new_face(sp, i, dmns, g);
        crate::core::room(&mut self.faces, self.memo_limit);
        self.faces.insert(key, r);
        r
    }

    fn new_face(&mut self, sp: Sp, i: u32, dmns: u32, g: Gen) -> Absm {
        match *self.tspace(sp) {
            TSpace::Kz1 | TSpace::Kzm1(_) => {
                // K-Z-1-FACE, K-G-1-FACE
                let m = if let TSpace::Kzm1(m) = *self.tspace(sp) { m as i32 } else { 0 };
                let w = self.gens.get(ZBAR, g);
                let n = w.len();
                if i == 0 {
                    (0, self.gens.intern(ZBAR, &w[1..]))
                } else if i == dmns {
                    (0, self.gens.intern(ZBAR, &w[..n - 1]))
                } else {
                    let i = i as usize;
                    let k = (w[i - 1] as i32).checked_add(w[i] as i32).expect("coefficient overflow");
                    let k = if m == 0 { k } else { k % m };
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

    /// the chain of the groups K(pi,j) up to this one
    fn groups(&self, fibre: Sp) -> Vec<Sp> {
        let mut groups = vec![fibre];
        while let TSpace::Classifying(h) = *self.tspace(groups[groups.len() - 1]) {
            groups.push(h);
        }
        groups.reverse();
        groups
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
            // the first element; see `face` for this convention
            Twist::Universal => pairs(self.gens.get(GBAR, g)).next().expect("bad gbar"),
            Twist::Hopf(0) => (1, self.identity(fibre)),
            Twist::Hopf(k) => (0, self.gens.intern(ZBAR, &[k as u32])),
            Twist::Whitehead(_, k, _) if n < k => (mask(n - 1), self.identity(fibre)),
            Twist::Whitehead(modulus, k, class) => {
                let c = self.cocycle(sp, base, k, n, g, class);
                let groups = self.groups(fibre);
                self.cocycle_head(&groups, modulus, k, n, c)
            }
        };
        crate::core::room(&mut self.twists, self.memo_limit);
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
            // (for Kzm1 the value is already reduced, and not 0)
        }
        let mut l = vec![(0, self.fundamental(groups, dmns - 1, value))];
        let idnt = self.identity(groups[dmns as usize - 2]);
        l.extend((0..dmns - 1).rev().map(|k| (mask(k), idnt)));
        self.gbar(&l)
    }

    /// Z-COCYCLE-GBAR, Z2-COCYCLE-GBAR, ZM-COCYCLE-GBAR
    fn cocycle_gbar(&mut self, groups: &[Sp], modulus: u32, n: u32, dmns: u32, mut c: Vec<(u32, i64)>) -> Absm {
        c.iter_mut().for_each(|x| x.1 = reduce(x.1, modulus));
        let value = |x: i64| i32::try_from(x).expect("coefficient overflow");
        if n == 1 {
            let (mut d, mut w) = (0, Vec::new());
            for (i, &(_, x)) in c.iter().rev().enumerate() {
                if x == 0 { d |= 1 << i } else { w.push(value(x) as u32) }
            }
            return if let TSpace::Rp = self.tspace(groups[0]) {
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
        let (c1, c2) = split(c, modulus);
        let head = self.cocycle_gbar(groups, modulus, n - 1, dmns - 1, c2);
        let tail = self.cocycle_gbar(groups, modulus, n, dmns - 1, c1);
        let idnt = self.identity(groups[n as usize - 2]);
        let mut l = vec![head];
        l.extend(self.unnormalize_gbar(tail, idnt));
        self.normalize_gbar(&l)
    }

    /// Z-COCYCLE-GBAR-HEAD, Z2-COCYCLE-GBAR-HEAD, ZM-COCYCLE-GBAR-HEAD
    fn cocycle_head(&mut self, groups: &[Sp], modulus: u32, n: u32, dmns: u32, mut c: Vec<(u32, i64)>) -> Absm {
        assert!(n > 1);
        c.iter_mut().for_each(|x| x.1 = reduce(x.1, modulus));
        if n == dmns {
            return match i32::try_from(c[0].1).expect("coefficient overflow") {
                0 => (mask(dmns - 1), self.identity(groups[n as usize - 2])),
                x => (0, self.fundamental(groups, dmns - 1, x)),
            };
        }
        let (_, c2) = split(c, modulus);
        self.cocycle_gbar(groups, modulus, n - 1, dmns - 1, c2)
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
            TOp::Linear(f, total, uni) => {
                let &TSpace::Fibration(_, fibre, _) = self.tspace(total) else { panic!() };
                let w = self.gens.get(TNPR, g);
                let (p, b, q, y) = (w[0], w[1], w[2], w[3]);
                let mut v = self.take();
                self.brown(f, total, uni, p, b, c, &mut v);
                if self.check {
                    let one = self.identity(fibre);
                    let x = self.gens.intern(TNPR, &[p, b, 0, one]);
                    let u = self.image(f, p, x, c);
                    let mut w = v.clone();
                    normalize(&mut w);
                    assert!(u == w, "wrong twisting cochain, degree {p}");
                }
                if q == 0 {
                    out.extend_from_slice(&v);
                    return self.give(v);
                }
                for t in &v {
                    let w = self.gens.get(TNPR, t.g);
                    let (r, b, s, z) = (w[0], w[1], w[2], w[3]);
                    if s == 0 {
                        let g = self.gens.intern(TNPR, &[r, b, q, y]);
                        out.push(Term { g, c: t.c });
                        continue;
                    }
                    let mut u = self.take();
                    self.group_product(fibre, (s, z), (q, y), t.c, &mut u);
                    normalize(&mut u);
                    for t in &u {
                        let g = self.gens.intern(TNPR, &[r, b, s + q, t.g]);
                        out.push(Term { g, c: t.c });
                    }
                    self.give(u);
                }
                self.give(v);
            }
            TOp::Cochain(fibre, modulus, k, f) => {
                let w = self.gens.get(ZBAR, g);
                let (sgn, c) = (c, first_cocycle(w, k, deg, modulus));
                let groups = self.groups(fibre);
                let (d, y) = self.cocycle_gbar(&groups, modulus, k, deg, c);
                if d == 0 {
                    let one = self.identity(fibre);
                    let x = self.gens.intern(TNPR, &[deg, y, 0, one]);
                    self.gen(f, deg, x, sgn, out);
                }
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
            TOp::PeriodicDffr(m) => {
                if deg > 0 && deg % 2 == 0 {
                    let g = self.gens.base([PERIODIC, deg - 1, 0]);
                    out.push(Term { g, c: mul_c(c, m as i32) });
                }
            }
            TOp::ZmF(m) => {
                let x = zm_f_value(m, self.gens.get(ZBAR, g));
                if x != 0 {
                    let g = self.gens.base([PERIODIC, deg, 0]);
                    out.push(Term { g, c: mul_c(c, x as i32) });
                }
            }
            TOp::ZmG(m) => {
                for w in zm_g_bars(m, deg) {
                    let g = self.gens.intern(ZBAR, &w);
                    out.push(Term { g, c });
                }
            }
            TOp::ZmH(m) => {
                let v = self.zm_h_tilde(m, g);
                for &(_, x, k) in v.iter() {
                    out.push(Term { g: x, c: mul_c(c, k) });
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

    /// The perturbation m of a twisted Eilenberg-Zilber reduction, on b * 1.
    ///
    /// In general m(b * f) = m(b * 1) f: the group acts on the right of the total
    /// space, all the Eilenberg-Zilber operators are compatible with this action.
    /// And m(b * 1) is the sum of the +- b' * t(b''), for the front faces b' and the back
    /// faces b'' of b, where t is the twisting cochain (Brown, Shih): t(x) is the
    /// part of m(x * 1) above the vertex.  By naturality t(x) depends only on the
    /// map to the classifying space, i.e. on the values of the cocycle.
    fn brown(&mut self, m: Mr, total: Sp, uni: Mr, n: u32, b: Gen, c: i32, out: &mut Vec<Term>) {
        let &TSpace::Fibration(base, fibre, twist) = self.tspace(total) else { panic!() };
        let one = self.identity(fibre);
        let Twist::Whitehead(_, k, _) = twist else {
            let x = self.gens.intern(TNPR, &[n, b, 0, one]);
            return self.gen(m, n, x, c, out);
        };
        if n < k {
            return; // the twisting operator is trivial
        }
        // the front faces, when they are needed: they use the twisting operators of
        // the stages below
        let mut front = (n, (0, b));
        let mut terms = Vec::new();
        let mut back = (0, b);
        for j in 0..=n - k {
            if j > 0 {
                back = self.aface(base, 0, n - j + 1, back);
            }
            if back.0 == 0 {
                let t = self.cochain(uni, total, n - j, back.1);
                if !t.is_empty() {
                    terms.push((j, t));
                }
            }
        }
        for (j, t) in terms.into_iter().rev() {
            while front.0 > j {
                front = (front.0 - 1, self.aface(base, front.0, front.0, front.1));
            }
            if front.1.0 == 0 {
                let c = mul_c(c, sign(j)); // t has degree -1
                for t in t.iter() {
                    let g = self.gens.intern(TNPR, &[j, front.1.1, n - j - 1, t.g]);
                    out.push(Term { g, c: mul_c(c, t.c) });
                }
            }
        }
    }

    /// The number of the class of a simplex x of degree n >= k: 0 for the trivial
    /// class, and the same number for two simplices if and only if the cohomology
    /// class of the fibration has the same values on their faces.  The last vertex is
    /// kept in the faces used here, so that there is no twisting operator.
    fn class_number(&mut self, total: Sp, n: u32, x: Gen) -> u32 {
        let key = (total as u64) << 32 | x as u64;
        if let Some(&r) = self.numbers.get(&key) {
            return r;
        }
        let &TSpace::Fibration(base, fibre, Twist::Whitehead(modulus, k, class)) = self.tspace(total) else {
            panic!("a Whitehead fibration is expected")
        };
        let mut w = [0u32; 64];
        (w[0], w[1]) = (fibre as u32, n);
        let (mut zero, mut len) = (true, 2);
        if n == k {
            let c = self.class_value(total, class, n, x);
            let c = reduce(c, modulus);
            w[2] = i32::try_from(c).expect("coefficient overflow") as u32;
            (zero, len) = (c == 0, 3);
        } else {
            // k other vertices: one of the k + 1 first ones is not there
            for i in 0..=k {
                let (d, y) = self.aface(base, i, n, (0, x));
                let m = n - 1 - d.count_ones();
                let c = if m < k { 0 } else { self.class_number(total, m, y) };
                (w[len], w[len + 1]) = if c == 0 { (0, 0) } else { (d, c) };
                zero &= c == 0;
                len += 2;
            }
        }
        let r = if zero {
            0
        } else {
            match self.class_numbers.get(&w[..len]) {
                Some(&r) => r,
                None => {
                    let key: Arc<[u32]> = w[..len].into();
                    self.class_faces.push(key.clone());
                    let r = self.class_faces.len() as u32;
                    self.class_numbers.insert(key, r);
                    r
                }
            }
        };
        self.numbers.insert(key, r);
        r
    }

    /// The twisting cochain of `brown` on a simplex x of degree n.
    fn cochain(&mut self, uni: Mr, total: Sp, n: u32, x: Gen) -> Arc<Vec<Term>> {
        let class = self.class_number(total, n, x);
        if class == 0 {
            return Arc::new(Vec::new());
        }
        if let Some(r) = self.cochains.get(&class) {
            return r.clone();
        }
        let &TSpace::Fibration(_, _, Twist::Whitehead(_, k, _)) = self.tspace(total) else { panic!() };
        let y = self.class_simplex(n, class, k);
        let mut v = self.take();
        self.region(uni, n, y, &mut v);
        let r = Arc::new(v.clone());
        self.give(v);
        self.cochains.insert(class, r.clone());
        r
    }

    /// The values of the cocycle for a class of degree n, as a generator: those for
    /// the faces with the last vertex, in decreasing order of the sets of the other
    /// vertices.
    fn class_simplex(&mut self, n: u32, class: u32, k: u32) -> Gen {
        let w = class_values(&self.class_faces, n, class, k);
        self.gens.intern(ZBAR, &w)
    }

    /// Computes in advance, with several threads, the values of the twisting cochain
    /// needed for the combination `v`.
    pub(crate) fn prepare_cochains(&mut self, total: Sp, uni: Mr, v: &[Term]) {
        let &TSpace::Fibration(base, _, Twist::Whitehead(_, k, _)) = self.tspace(total) else { return };
        let mut seen: Table<u32, ()> = Default::default();
        let mut todo: std::collections::BTreeMap<u32, Vec<u32>> = Default::default();
        let mut found: Table<u32, ()> = Default::default();
        for t in v {
            let w = self.gens.get(TNPR, t.g);
            let (n, b) = (w[0], w[1]);
            if n < k || seen.insert(b, ()).is_some() {
                continue;
            }
            let mut back = (0, b);
            for j in 0..=n - k {
                if j > 0 {
                    back = self.aface(base, 0, n - j + 1, back);
                }
                if back.0 != 0 {
                    continue;
                }
                let class = self.class_number(total, n - j, back.1);
                if class != 0 && !self.cochains.contains_key(&class) && found.insert(class, ()).is_none() {
                    todo.entry(n - j).or_default().push(class);
                }
            }
        }
        for (n, l) in todo {
            if l.len() << n < 1 << 17 {
                continue; // too small for the threads
            }
            let v: Vec<Term> = {
                let (faces, size) = (&self.class_faces, l.len().div_ceil(self.threads));
                let values: Vec<_> = std::thread::scope(|s| {
                    let handles: Vec<_> = l.chunks(size).map(|l| {
                        s.spawn(move || l.iter().map(|&c| class_values(faces, n, c, k)).collect::<Vec<_>>())
                    }).collect();
                    handles.into_iter().flat_map(|h| h.join().expect("a thread has failed")).collect()
                });
                values.iter().map(|w| Term { g: self.gens.intern(ZBAR, w), c: 1 }).collect()
            };
            self.parallel(uni, n, &v, |k, j, w, r| {
                let mut x: Vec<Term> = r.iter().map(|t| Term { g: k.gens.copy(w, t.g), c: t.c }).collect();
                normalize(&mut x);
                k.cochains.insert(l[j], Arc::new(x));
            });
        }
    }

    /// The product of two simplices (degree, simplex) as chains of a simplicial
    /// group: the sum of the products of their degeneracies, for all the shuffles
    fn group_product(&mut self, sp: Sp, (p, x): (u32, Gen), (q, y): (u32, Gen), c: i32,
                     out: &mut Vec<Term>) {
        let full = mask(p + q);
        let mut d1 = mask(q); // all the operators with q bits
        loop {
            let d2 = full ^ d1;
            let (d, g) = self.product2(sp, p + q, (d1, x), (d2, y));
            if d == 0 {
                out.push(Term { g, c: mul_c(c, shuffle_sign(d2)) });
            }
            if d1 == 0 {
                break;
            }
            let low = d1 & d1.wrapping_neg();
            let r = d1 + low;
            d1 = (((r ^ d1) >> 2) / low) | r;
            if d1 > full {
                break;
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

impl Core {
    /// ZM1-RDCT-H before the tensor product with Z: h~ in the bar resolution of
    /// Z/m, on the basis element [w] (a simplex of K-G-1), as a list of (group
    /// element, simplex, coefficient).  h~(x) = s(x - g~f~(x) - h~(dx)) with
    /// s(t[w]) = [t|w], h~ extended Z/m-linearly; see k-g-n.lisp.
    fn zm_h_tilde(&mut self, m: u32, g: Gen) -> Arc<Vec<(u32, Gen, i32)>> {
        if let Some(r) = self.zm_h.get(&(m, g)) {
            return r.clone();
        }
        let w: Vec<u32> = self.gens.get(ZBAR, g).to_vec();
        let n = w.len();
        let mut z: HashMap<(u32, Gen), i64> = HashMap::new();
        fn add(z: &mut HashMap<(u32, Gen), i64>, key: (u32, Gen), c: i64) {
            if c == 0 {
                return;
            }
            let e = z.entry(key).or_insert(0);
            *e += c;
            if *e == 0 {
                z.remove(&key);
            }
        }
        if n > 0 {
            add(&mut z, (0, g), 1);
            let count = zm_f_value(m, &w);
            if count != 0 {
                let bars = zm_g_bars(m, n as u32);
                let gbars: Vec<Gen> = bars.iter().map(|b| self.gens.intern(ZBAR, b)).collect();
                for t in 0..if n % 2 == 0 { 1 } else { count } {
                    for &b in &gbars {
                        add(&mut z, (t, b), -1);
                    }
                }
            }
            // - h~(dx): the faces, with the group element of the first one
            let mut faces: Vec<(u32, i64, Vec<u32>)> = vec![(w[0], 1, w[1..].to_vec())];
            for i in 1..n {
                let k = (w[i - 1] + w[i]) % m;
                if k != 0 {
                    let mut v = w[..i - 1].to_vec();
                    v.push(k);
                    v.extend_from_slice(&w[i + 1..]);
                    faces.push((0, if i % 2 == 1 { -1 } else { 1 }, v));
                }
            }
            faces.push((0, if n % 2 == 1 { -1 } else { 1 }, w[..n - 1].to_vec()));
            for (t, c, v) in faces {
                let f = self.gens.intern(ZBAR, &v);
                let r = self.zm_h_tilde(m, f);
                for &(t2, x, c2) in r.iter() {
                    add(&mut z, ((t + t2) % m, x), -c * c2 as i64);
                }
            }
        }
        let mut r = Vec::new();
        for ((t, x), c) in z {
            if t != 0 {
                let mut v = vec![t];
                v.extend_from_slice(self.gens.get(ZBAR, x));
                let x = self.gens.intern(ZBAR, &v);
                r.push((0, x, i32::try_from(c).expect("coefficient overflow")));
            }
        }
        r.sort_unstable();
        let r = Arc::new(r);
        crate::core::room(&mut self.zm_h, self.memo_limit);
        self.zm_h.insert((m, g), r.clone());
        r
    }
}

/// ZM-F-VALUE: f~ on [w] is the sum of the T^t, t < value, times EM for an odd
/// length; f[w] = value EM.
fn zm_f_value(m: u32, w: &[u32]) -> u32 {
    let carry = |a: u32, b: u32| a + b >= m;
    if w.len() % 2 == 0 {
        if w.chunks_exact(2).all(|p| carry(p[0], p[1])) { 1 } else { 0 }
    } else if w[1..].chunks_exact(2).all(|p| carry(p[0], p[1])) {
        w[0]
    } else {
        0
    }
}

/// ZM-G-BARS: the simplices of g(EM_n), each with the coefficient 1
fn zm_g_bars(m: u32, n: u32) -> Vec<Vec<u32>> {
    let mut r: Vec<Vec<u32>> = vec![Vec::new()];
    for _ in 0..n / 2 {
        r = r.into_iter().flat_map(|tail| (1..m).map(move |i| {
            let mut v = vec![i, 1];
            v.extend_from_slice(&tail);
            v
        })).collect();
    }
    if n % 2 == 1 {
        r.iter_mut().for_each(|v| v.insert(0, 1));
    }
    r
}

/// See `Core::class_simplex`.
fn class_values(faces: &[Arc<[u32]>], n: u32, class: u32, k: u32) -> Vec<u32> {
    assert!(n < 24, "dimension too large");
    (0..=mask(n)).rev().filter(|s| s.count_ones() == k).map(|mut s| {
        let (mut n, mut c) = (n, class);
        loop {
            if c == 0 {
                return 0;
            }
            let key = &faces[c as usize - 1];
            if n == k {
                return key[2];
            }
            // the face without the first missing vertex
            let i = s.trailing_ones();
            let d = key[2 + 2 * i as usize];
            c = key[3 + 2 * i as usize];
            n -= 1;
            s = s & mask(i) | s >> 1 & !mask(i) | 1 << n;
            if d != 0 {
                let (mut t, mut rest) = (0, s);
                while rest != 0 {
                    let v = rest.trailing_zeros();
                    let v = 1 << (v - (d & mask(v)).count_ones());
                    if t & v != 0 {
                        return 0; // two vertices with the same image
                    }
                    t |= v;
                    rest &= rest - 1;
                }
                s = t;
                n -= d.count_ones();
            }
            s &= !(1 << n);
        }
    }).collect()
}

/// The values of a cocycle as `Core::cocycle` gives them, from the ones given by
/// `Core::class_simplex`.
fn first_cocycle(values: &[u32], small: u32, high: u32, modulus: u32) -> Vec<(u32, i64)> {
    let full = mask(high);
    let mut last = vec![0i64; full as usize + 1]; // by the other vertices
    for (k, &x) in (0..=full).rev().filter(|k| k.count_ones() == small).zip(values) {
        last[k as usize] = x as i32 as i64;
    }
    (0..=full).filter(|k| k.count_ones() == small).map(|k| {
        // its vertices: high - length(k), then the high - p for the bits p
        let vs = ((k | 1 << length(k)) << (31 - high)).reverse_bits();
        if k & 1 == 1 {
            return (k, last[(vs & full) as usize]);
        }
        let (mut x, mut s, mut rest) = (0i64, sign(small) as i64, vs);
        while rest != 0 {
            x += s * last[(vs & !(rest & rest.wrapping_neg())) as usize];
            rest &= rest - 1;
            s = -s;
        }
        (k, reduce(x, modulus))
    }).collect()
}

/// The common beginning of the functions *-COCYCLE-GBAR*: the cocycles on the
/// simplices of odd (second) and even numbers, the first one corrected.
fn split(c: Vec<(u32, i64)>, modulus: u32) -> (Vec<(u32, i64)>, Vec<(u32, i64)>) {
    let half = |b: u32| c.iter().filter(move |x| x.0 & 1 == b).map(|x| (x.0 >> 1, x.1)).collect::<Vec<_>>();
    let (c1, mut c2) = (half(0), half(1));
    for x in c2.iter_mut().filter(|x| x.0 & 1 == 0) {
        // in increasing order of the numbers
        let y = c1[c1.binary_search_by_key(&(x.0 + 1), |y| y.0).expect("bad cocycle")].1;
        x.1 = reduce(x.1.checked_sub(y).expect("coefficient overflow"), modulus);
    }
    (c1, c2)
}
