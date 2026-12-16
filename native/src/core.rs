//! The evaluator.  Spaces and morphisms are nodes of a graph, described by the
//! Lisp side (native.lisp) from the ORGN slots; the comments name the Lisp
//! functions which are reproduced.

use crate::dgop::*;
use crate::store::*;

pub type Sp = usize;
pub type Mr = usize;
type Absm = (u32, Gen); // degeneracy, generator

pub enum Space {
    /// A space given by tables: [dimension][index] -> faces, boundary.
    Leaf { faces: Vec<Vec<Vec<Absm>>>, bndr: Vec<Vec<Vec<Term>>> },
    Loop(Sp),
    Crts(Sp, Sp),
    /// TWISTED-CRTS-PRDC: base, loop space of the base
    Twisted(Sp, Sp),
}

#[derive(Debug)]
pub enum Op {
    Zero,
    Idnt,
    Sum(Vec<(i32, Mr)>),
    Cmps(Mr, Mr),
    /// BPL-*-SIGMA: homotopy, perturbation
    Sigma(Mr, Mr),
    /// boundary of a simplicial set
    Bndr(Sp),
    Diagonal(Sp),
    Aw(Sp, Sp),
    Eml,
    /// CHCM-VF-REDUCTION-H of a cartesian product, for EZ-VF: space, differential
    EzHmtp(Mr),
    DtauD(Sp, Sp),
    /// CRTS-CONTRACTION: base, base point
    Contraction(Sp, Gen),
    TnsrDffr(Mr, Mr),
    /// the flag tells whether the degree of the second morphism is odd
    Tnsr(Mr, Mr, bool),
    CobarVrtcDffr(Mr),
    /// the argument is the coproduct
    CobarHrznDffr(Mr),
    CobarMrph(Mr),
    CobarHmtp(Mr, Mr),
    LsHatLeftPrtr(Mr),
    LsLeftF,
    LsLeftG(Gen),
    LsLeftH,
    LsRightF,
    LsRightG(Gen),
}

pub struct Node {
    op: Op,
    store: bool,
}

pub struct Core {
    pub gens: Gens,
    pub spaces: Vec<Space>,
    nodes: Vec<Node>,
    caches: Vec<Cache>,
    results: Results,
    vecs: Vec<Vec<Term>>,
    words: Vec<Vec<u32>>,
    null_loop: Gen,
    null_allp: Gen,
}

#[inline(always)]
fn sign(n: u32) -> i32 {
    if n & 1 == 0 { 1 } else { -1 }
}

const EXPN_SHIFT: u32 = 22;
const DGOP_MASK: u32 = (1 << EXPN_SHIFT) - 1;

/// An "abstract power" of a loop: degeneracy, simplex, exponent.
#[derive(Clone, Copy)]
struct Apowr {
    d: u32,
    g: Gen,
    e: i32,
}

#[inline(always)]
pub fn pack(d: u32, e: i32) -> u32 {
    assert!(d <= DGOP_MASK && (-512..512).contains(&e) && e != 0, "loop too large");
    d | (e as u32) << EXPN_SHIFT
}

#[inline(always)]
pub fn unpack(w: u32) -> (u32, i32) {
    (w & DGOP_MASK, w as i32 >> EXPN_SHIFT)
}

#[inline(always)]
fn apowrs(w: &'static [u32]) -> impl DoubleEndedIterator<Item = Apowr> {
    w.chunks_exact(2).map(|p| {
        let (d, e) = unpack(p[0]);
        Apowr { d, g: p[1], e }
    })
}

/// APOWR-NILOOP: multiplies the loop `w` by a power, on the right.
#[inline(always)]
fn times(w: &mut Vec<u32>, a: Apowr) {
    let n = w.len();
    if n > 0 {
        let (d, e) = unpack(w[n - 2]);
        if d == a.d && w[n - 1] == a.g {
            w.truncate(n - 2);
            if e + a.e != 0 {
                w.extend([pack(d, e + a.e), a.g]);
            }
            return;
        }
    }
    w.extend([pack(a.d, a.e), a.g]);
}

impl Core {
    pub fn new() -> Self {
        let mut gens = Gens::new();
        let null_loop = gens.intern(LOOP, &[]);
        let null_allp = gens.intern(ALLP, &[]);
        Core {
            gens, null_loop, null_allp,
            spaces: Vec::new(), nodes: Vec::new(), caches: Vec::new(),
            results: Results::new(), vecs: Vec::new(), words: Vec::new(),
        }
    }

    pub fn add_node(&mut self, op: Op, store: bool) -> Mr {
        self.nodes.push(Node { op, store });
        self.caches.push(Cache::new());
        self.nodes.len() - 1
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// results, generators, bytes
    pub fn statistics(&self) -> [u64; 3] {
        [
            self.caches.iter().map(|c| c.len() as u64).sum(),
            self.gens.len() as u64,
            (self.caches.iter().map(|c| c.bytes()).sum::<usize>()
                + self.results.bytes() + self.gens.bytes()) as u64,
        ]
    }

    /// results stored for each node
    pub fn per_node(&self) -> String {
        self.nodes.iter().zip(&self.caches).enumerate()
            .filter(|(_, (_, c))| c.len() > 0)
            .map(|(i, (n, c))| format!("{i} {:?} {}\n", n.op, c.len())).collect()
    }

    // ---------------------------------------------------------------- faces

    /// A-FACE4
    #[inline]
    fn aface(&mut self, sp: Sp, i: u32, dmns: u32, (d, g): Absm) -> Absm {
        match face(i, d) {
            (d2, None) => (d2, g),
            (d2, Some(i2)) => {
                let (d3, g3) = self.face(sp, i2, dmns - d.count_ones(), g);
                (mul(d2, d3), g3)
            }
        }
    }

    pub fn face(&mut self, sp: Sp, i: u32, dmns: u32, g: Gen) -> Absm {
        match self.spaces[sp] {
            Space::Leaf { ref faces, .. } => {
                let w = self.gens.get(BASE, g);
                faces[w[1] as usize][w[2] as usize][i as usize]
            }
            Space::Loop(base) => self.loop_face(base, i, dmns, g),
            Space::Crts(a, b) => {
                let w = self.gens.get(CRPR, g);
                let f1 = self.aface(a, i, dmns, (w[0], w[1]));
                let f2 = self.aface(b, i, dmns, (w[2], w[3]));
                self.crpr(f1, f2)
            }
            Space::Twisted(base, lp) => {
                let w = self.gens.get(CRPR, g);
                let x = (w[0], w[1]);
                let f1 = self.aface(base, i, dmns, x);
                let mut f2 = self.aface(lp, i, dmns, (w[2], w[3]));
                if i == dmns {
                    f2 = self.twist(dmns, x, f2);
                }
                self.crpr(f1, f2)
            }
        }
    }

    /// 2ABSM-ACRPR
    #[inline]
    fn crpr(&mut self, (d1, g1): Absm, (d2, g2): Absm) -> Absm {
        let (d, d1, d2) = common(d1, d2);
        (d, self.gens.intern(CRPR, &[d1, g1, d2, g2]))
    }

    fn take_words(&mut self) -> Vec<u32> {
        let mut w = self.words.pop().unwrap_or_default();
        w.clear();
        w
    }

    /// NORMALIZE-LOOP
    fn normalize_loop(&mut self, dmns: u32, w: &mut [u32]) -> Absm {
        if w.is_empty() {
            return (mask(dmns), self.null_loop);
        }
        let d = w.chunks_exact(2).fold(DGOP_MASK, |d, p| d & p[0]);
        if d != 0 {
            for p in w.chunks_exact_mut(2) {
                let (d1, e) = unpack(p[0]);
                p[0] = pack(div(d1, d), e);
            }
        }
        (d, self.gens.intern(LOOP, w))
    }

    /// LOOP-SPACE-FACE, with APOWR-FACE4 and APOWR-LASTFACE4
    fn loop_face(&mut self, base: Sp, i: u32, dmns: u32, g: Gen) -> Absm {
        let mut w = self.take_words();
        let last = 1u32 << (dmns - 1);
        for a in apowrs(self.gens.get(LOOP, g)) {
            let (d1, g1) = self.aface(base, i, dmns + 1, (a.d, a.g));
            if i < dmns {
                if d1 & last == 0 {
                    times(&mut w, Apowr { d: d1, g: g1, e: a.e });
                }
                continue;
            }
            let (d2, g2) = self.aface(base, dmns + 1, dmns + 1, (a.d, a.g));
            match (d1 & last != 0, d2 & last != 0) {
                (true, true) => {}
                (true, false) => times(&mut w, Apowr { d: d2, g: g2, e: -a.e }),
                (false, true) => times(&mut w, Apowr { d: d1, g: g1, e: a.e }),
                (false, false) => {
                    if (d1, g1) == (d2, g2) {
                        continue;
                    }
                    for _ in 0..a.e.abs() {
                        if a.e > 0 {
                            times(&mut w, Apowr { d: d2, g: g2, e: -1 });
                            times(&mut w, Apowr { d: d1, g: g1, e: 1 });
                        } else {
                            times(&mut w, Apowr { d: d1, g: g1, e: -1 });
                            times(&mut w, Apowr { d: d2, g: g2, e: 1 });
                        }
                    }
                }
            }
        }
        let r = self.normalize_loop(dmns - 1, &mut w);
        self.words.push(w);
        r
    }

    /// ABSM-LOOPABSM: multiplies a loop on the left by a simplex of the base
    fn twist(&mut self, dmns: u32, (d1, g1): Absm, lp: Absm) -> Absm {
        if d1 >> (dmns - 1) & 1 == 1 {
            return lp;
        }
        let (d2, l2) = lp;
        let l = self.gens.get(LOOP, l2);
        if l.is_empty() {
            return (d1, self.gens.intern(LOOP, &[pack(0, 1), g1]));
        }
        let (d22, e2) = unpack(l[0]);
        let mut w = self.take_words();
        let r = if d1 == mul(d2, d22) && g1 == l[1] {
            if e2 == -1 {
                if l.len() == 2 {
                    (mask(dmns - 1), self.null_loop)
                } else {
                    w.extend_from_slice(&l[2..]);
                    let (d, g) = self.normalize_loop(dmns - 1, &mut w);
                    (mul(d2, d), g)
                }
            } else {
                w.extend_from_slice(l);
                w[0] = pack(d22, e2 + 1);
                (d2, self.gens.intern(LOOP, &w))
            }
        } else {
            let (d, d1, d2) = common(d1, d2);
            w.extend([pack(d1, 1), g1]);
            for a in apowrs(l) {
                w.extend([pack(mul(d2, a.d), a.e), a.g]);
            }
            (d, self.gens.intern(LOOP, &w))
        };
        self.words.push(w);
        r
    }

    // ----------------------------------------------------------- evaluation

    fn take(&mut self) -> Vec<Term> {
        let mut v = self.vecs.pop().unwrap_or_default();
        v.clear();
        v
    }
    fn give(&mut self, v: Vec<Term>) {
        if v.capacity() < 1 << 16 && self.vecs.len() < 4096 {
            self.vecs.push(v);
        }
    }

    /// `c` times the image of `g`, normalized
    fn image(&mut self, m: Mr, deg: u32, g: Gen, c: i32) -> Vec<Term> {
        let mut v = self.take();
        self.gen(m, deg, g, c, &mut v);
        normalize(&mut v);
        v
    }

    /// Adds to `out` the image of the combination `v`, multiplied by `c`.
    pub fn cmb(&mut self, m: Mr, deg: u32, v: &[Term], c: i32, out: &mut Vec<Term>) {
        match self.nodes[m].op {
            Op::Zero => {}
            Op::Idnt => out.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) })),
            Op::Cmps(f, h) if !self.nodes[m].store => {
                let mut w = self.take();
                self.cmb(h, deg, v, 1, &mut w);
                normalize(&mut w);
                if !w.is_empty() {
                    let d = self.target_degree(h, deg);
                    self.cmb(f, d, &w, c, out);
                }
                self.give(w);
            }
            Op::Sum(ref l) if !self.nodes[m].store => {
                for (s, f) in l.clone() {
                    self.cmb(f, deg, v, mul_c(s, c), out);
                }
            }
            _ => {
                let mut limit = 1 << 20;
                for t in v {
                    self.gen(m, deg, t.g, mul_c(t.c, c), out);
                    if out.len() > limit {
                        normalize(out);
                        limit = (2 * out.len()).max(1 << 20);
                    }
                }
            }
        }
    }

    /// Adds to `out` the image of the generator `g`, multiplied by `c`.
    fn gen(&mut self, m: Mr, deg: u32, g: Gen, c: i32, out: &mut Vec<Term>) {
        if !self.nodes[m].store {
            return self.compute(m, deg, g, c, out);
        }
        match self.caches[m].get(g, &self.results) {
            Some(Found::One(t)) => out.push(Term { g: t.g, c: mul_c(t.c, c) }),
            Some(Found::Many(v)) => {
                out.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) }))
            }
            None => {
                let mut v = self.take();
                self.compute(m, deg, g, 1, &mut v);
                normalize(&mut v);
                self.caches[m].put(g, &v, &mut self.results);
                out.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) }));
                self.give(v);
            }
        }
    }

    fn target_degree(&self, m: Mr, deg: u32) -> u32 {
        (deg as i32 + self.degree(m)) as u32
    }

    fn degree(&self, m: Mr) -> i32 {
        match self.nodes[m].op {
            Op::Cmps(f, h) => self.degree(f) + self.degree(h),
            Op::Sum(ref l) => l.iter().map(|&(_, f)| self.degree(f)).next().unwrap_or(0),
            Op::Bndr(_) | Op::DtauD(..) | Op::TnsrDffr(..) | Op::CobarVrtcDffr(_)
            | Op::CobarHrznDffr(_) | Op::LsHatLeftPrtr(_) => -1,
            Op::EzHmtp(_) | Op::Contraction(..) | Op::CobarHmtp(..) | Op::LsLeftH => 1,
            Op::Tnsr(f, h, _) => self.degree(f) + self.degree(h),
            _ => 0, // the degree of a zero morphism does not matter
        }
    }

    fn compute(&mut self, m: Mr, deg: u32, g: Gen, c: i32, out: &mut Vec<Term>) {
        match self.nodes[m].op {
            Op::Zero => {}
            Op::Idnt => out.push(Term { g, c }),
            Op::Sum(ref l) => {
                for (s, f) in l.clone() {
                    self.gen(f, deg, g, mul_c(s, c), out);
                }
            }
            Op::Cmps(f, h) => {
                let v = self.image(h, deg, g, 1);
                if !v.is_empty() {
                    let d = self.target_degree(h, deg);
                    self.cmb(f, d, &v, c, out);
                }
                self.give(v);
            }
            Op::Sigma(h, p) => {
                // the sum of the (- h p)^i
                let mut v = self.take();
                v.push(Term { g, c });
                while !v.is_empty() {
                    out.extend_from_slice(&v);
                    let mut w = self.take();
                    self.cmb(p, deg, &v, -1, &mut w);
                    normalize(&mut w);
                    v.clear();
                    if !w.is_empty() {
                        self.cmb(h, deg - 1, &w, 1, &mut v);
                        normalize(&mut v);
                    }
                    self.give(w);
                }
                self.give(v);
            }
            Op::Bndr(sp) => self.boundary(sp, deg, g, c, out),
            Op::Diagonal(sp) => self.aw(sp, sp, deg, (0, g), (0, g), c, out),
            Op::Aw(a, b) => {
                let w = self.gens.get(CRPR, g);
                self.aw(a, b, deg, (w[0], w[1]), (w[2], w[3]), c, out)
            }
            Op::Eml => {
                let w = self.gens.get(TNPR, g);
                let (p, g1, q, g2) = (w[0], w[1], w[2], w[3]);
                let full = mask(p + q);
                // all the dgop1 with q bits
                let mut d1 = mask(q);
                loop {
                    let d2 = full ^ d1;
                    let x = self.gens.intern(CRPR, &[d1, g1, d2, g2]);
                    out.push(Term { g: x, c: c * shuffle_sign(d2) });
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
            Op::EzHmtp(dffr) => self.ez_homotopy(m, dffr, deg, g, c, out),
            Op::DtauD(base, lp) => {
                let w = self.gens.get(CRPR, g);
                if deg == 0 || w[0] >> (deg - 1) & 1 == 1 {
                    return;
                }
                let x = (w[0], w[1]);
                let f1 = self.aface(base, deg, deg, x);
                let f2 = self.aface(lp, deg, deg, (w[2], w[3]));
                let t2 = self.twist(deg, x, f2);
                let s = c * sign(deg);
                for (f2, s) in [(t2, s), (f2, -s)] {
                    if f1.0 & f2.0 == 0 {
                        let g = self.gens.intern(CRPR, &[f1.0, f1.1, f2.0, f2.1]);
                        out.push(Term { g, c: s });
                    }
                }
            }
            Op::Contraction(base, bspn) => {
                let w = self.gens.get(CRPR, g);
                self.hh(base, bspn, deg, (w[0], w[1]), (w[2], w[3]), c, out)
            }
            Op::TnsrDffr(d1, d2) => {
                let w = self.gens.get(TNPR, g);
                if w[0] > 0 {
                    let v = self.image(d1, w[0], w[1], c);
                    for t in &v {
                        let g = self.gens.intern(TNPR, &[w[0] - 1, t.g, w[2], w[3]]);
                        out.push(Term { g, c: t.c });
                    }
                    self.give(v);
                }
                if w[2] > 0 {
                    let v = self.image(d2, w[2], w[3], c * sign(w[0]));
                    for t in &v {
                        let g = self.gens.intern(TNPR, &[w[0], w[1], w[2] - 1, t.g]);
                        out.push(Term { g, c: t.c });
                    }
                    self.give(v);
                }
            }
            Op::Tnsr(f1, f2, odd) => {
                let w = self.gens.get(TNPR, g);
                let v1 = self.image(f1, w[0], w[1], c);
                if !v1.is_empty() {
                    let v2 = self.image(f2, w[2], w[3], if odd { sign(w[0]) } else { 1 });
                    let (e1, e2) = (self.target_degree(f1, w[0]), self.target_degree(f2, w[2]));
                    for t1 in &v1 {
                        for t2 in &v2 {
                            let g = self.gens.intern(TNPR, &[e1, t1.g, e2, t2.g]);
                            out.push(Term { g, c: mul_c(t1.c, t2.c) });
                        }
                    }
                    self.give(v2);
                }
                self.give(v1);
            }
            Op::CobarVrtcDffr(dffr) => {
                let l = self.gens.get(ALLP, g);
                let n = l.len() as u32 / 2;
                let mut s = c;
                let mut w = self.take_words();
                w.extend_from_slice(l);
                for j in 0..n as usize {
                    let (d, x) = (l[2 * j], l[2 * j + 1]);
                    let v = self.image(dffr, d + 1, x, s * -sign(n - 1 - j as u32));
                    for t in &v {
                        w[2 * j] = d.checked_sub(1).expect("cobar of a non 1-reduced coalgebra");
                        w[2 * j + 1] = t.g;
                        let g = self.gens.intern(ALLP, &w);
                        out.push(Term { g, c: t.c });
                    }
                    w[2 * j] = d;
                    w[2 * j + 1] = x;
                    self.give(v);
                    s *= sign(d);
                }
                self.words.push(w);
            }
            Op::CobarHrznDffr(cprd) => {
                let l = self.gens.get(ALLP, g);
                let n = l.len() as u32 / 2;
                let mut w = self.take_words();
                for j in 0..n as usize {
                    let v = self.image(cprd, l[2 * j] + 1, l[2 * j + 1], c * -sign(n - 1 - j as u32));
                    for t in &v {
                        let p = self.gens.get(TNPR, t.g);
                        if p[0] == 0 || p[2] == 0 {
                            continue; // the reduced coproduct
                        }
                        w.clear();
                        w.extend_from_slice(&l[..2 * j]);
                        w.extend([p[0] - 1, p[1], p[2] - 1, p[3]]);
                        w.extend_from_slice(&l[2 * j + 2..]);
                        let g = self.gens.intern(ALLP, &w);
                        out.push(Term { g, c: t.c });
                    }
                    self.give(v);
                }
                self.words.push(w);
            }
            Op::CobarMrph(f) => {
                let l = self.gens.get(ALLP, g);
                let mut vs = Vec::with_capacity(l.len() / 2);
                for p in l.chunks_exact(2) {
                    let v = self.image(f, p[0] + 1, p[1], 1);
                    if v.is_empty() {
                        break;
                    }
                    vs.push((p[0], v));
                }
                if 2 * vs.len() == l.len() {
                    let mut w = self.take_words();
                    self.product(&vs, &mut w, c, out);
                    self.words.push(w);
                }
                for (_, v) in vs {
                    self.give(v);
                }
            }
            Op::CobarHmtp(h, gf) => self.cobar_homotopy(h, gf, g, c, out),
            Op::LsHatLeftPrtr(cprd) => {
                let w = self.gens.get(TNPR, g);
                let w2 = self.gens.get(TNPR, w[3]);
                let l = self.gens.get(ALLP, w[1]);
                let v = self.image(cprd, w2[0], w2[1], c);
                for t in &v {
                    let p = self.gens.get(TNPR, t.g);
                    if p[0] == 0 {
                        continue;
                    }
                    let a = self.allp(l, &[p[0] - 1, p[1]]);
                    let b = self.gens.intern(TNPR, &[p[2], p[3], w2[2], w2[3]]);
                    let g = self.gens.intern(TNPR, &[w[0] + p[0] - 1, a, p[2] + w2[2], b]);
                    out.push(Term { g, c: t.c });
                }
                self.give(v);
            }
            Op::LsLeftF => {
                let w = self.gens.get(TNPR, g);
                if w[0] == 0 {
                    let w2 = self.gens.get(TNPR, w[3]);
                    if w2[0] == 0 {
                        out.push(Term { g: w2[3], c });
                    }
                }
            }
            Op::LsLeftG(bspn) => {
                let x = self.gens.intern(TNPR, &[0, bspn, deg, g]);
                let g = self.gens.intern(TNPR, &[0, self.null_allp, deg, x]);
                out.push(Term { g, c });
            }
            Op::LsLeftH => {
                let w = self.gens.get(TNPR, g);
                if w[0] == 0 {
                    return;
                }
                let w2 = self.gens.get(TNPR, w[3]);
                if w2[0] == 0 {
                    let l = self.gens.get(ALLP, w[1]);
                    let (l, last) = l.split_at(l.len() - 2);
                    let a = self.gens.intern(ALLP, l);
                    let b = self.gens.intern(TNPR, &[last[0] + 1, last[1], w2[2], w2[3]]);
                    let g = self.gens.intern(TNPR, &[w[0] - last[0], a, w[2] + last[0] + 1, b]);
                    out.push(Term { g, c });
                }
            }
            Op::LsRightF => {
                let w = self.gens.get(TNPR, g);
                if w[2] == 0 {
                    out.push(Term { g: w[1], c });
                }
            }
            Op::LsRightG(bspn) => {
                let x = self.gens.intern(TNPR, &[0, bspn, 0, self.null_loop]);
                let g = self.gens.intern(TNPR, &[deg, g, 0, x]);
                out.push(Term { g, c });
            }
        }
    }

    fn allp(&mut self, l: &[u32], r: &[u32]) -> Gen {
        let mut w = self.take_words();
        w.extend_from_slice(l);
        w.extend_from_slice(r);
        let g = self.gens.intern(ALLP, &w);
        self.words.push(w);
        g
    }

    fn boundary(&mut self, sp: Sp, deg: u32, g: Gen, c: i32, out: &mut Vec<Term>) {
        if deg == 0 {
            return;
        }
        if let Space::Leaf { ref bndr, .. } = self.spaces[sp] {
            let w = self.gens.get(BASE, g);
            for t in &bndr[w[1] as usize][w[2] as usize] {
                out.push(Term { g: t.g, c: mul_c(t.c, c) });
            }
            return;
        }
        for i in 0..=deg {
            let (d, f) = self.face(sp, i, deg, g);
            if d == 0 {
                out.push(Term { g: f, c: c * sign(i) });
            }
        }
    }

    /// INTR-AW and INTR-DIAGONAL: front face of `x` times back face of `y`
    fn aw(&mut self, a: Sp, b: Sp, n: u32, x: Absm, y: Absm, c: i32, out: &mut Vec<Term>) {
        let mut back = [(0, 0); 33];
        back[n as usize] = y;
        for k in (0..n).rev() {
            back[k as usize] = self.aface(b, 0, k + 1, back[k as usize + 1]);
        }
        let mut front = x;
        for k in (0..=n).rev() {
            let (d, g2) = back[(n - k) as usize];
            if front.0 == 0 && d == 0 {
                let g = self.gens.intern(TNPR, &[k, front.1, n - k, g2]);
                out.push(Term { g, c });
            }
            if k > 0 {
                front = self.aface(a, k, k, front);
            }
        }
    }

    /// CHCM-VF-REDUCTION-H for the vector field EZ-VF
    fn ez_homotopy(&mut self, m: Mr, dffr: Mr, deg: u32, g: Gen, c: i32, out: &mut Vec<Term>) {
        let Some((diag, _)) = self.ez_source(deg, g) else { return };
        let w = self.gens.get(CRPR, g);
        let low = mask(diag - 1);
        let x = self.gens.intern(CRPR, &[
            (w[0] & !low) << 1 | 1 << (diag - 1) | w[0] & low, w[1],
            (w[2] & !low) << 1 | 1 << diag | w[2] & low, w[3],
        ]);
        let s = c * sign(diag);
        out.push(Term { g: x, c: s });
        let v = self.image(dffr, deg + 1, x, 1);
        for t in &v {
            if t.g != g && self.ez_source(deg, t.g).is_some() {
                self.gen(m, deg, t.g, mul_c(-s, t.c), out);
            }
        }
        self.give(v);
    }

    /// EZ-VF: last diagonal and last bend, if the generator is a source
    #[inline]
    fn ez_source(&self, deg: u32, g: Gen) -> Option<(u32, u32)> {
        let w = self.gens.get(CRPR, g);
        let len = |x: u32| 32 - x.leading_zeros();
        let diag = len(mask(deg) & !(w[0] | w[2]));
        let bend = len(w[0] & (w[2] >> 1));
        (bend < diag).then_some((diag, bend))
    }

    /// The products of one term from each combination
    fn product(&mut self, vs: &[(u32, Vec<Term>)], w: &mut Vec<u32>, c: i32, out: &mut Vec<Term>) {
        let Some(((d, v), rest)) = vs.split_first() else {
            let g = self.gens.intern(ALLP, w);
            out.push(Term { g, c });
            return;
        };
        for t in v {
            w.extend([*d, t.g]);
            self.product(rest, w, mul_c(c, t.c), out);
            w.truncate(w.len() - 2);
        }
    }

    /// HMTP-VRTC-COBAR-INTR: sum of the 1 x ... x 1 x h x gf x ... x gf
    fn cobar_homotopy(&mut self, h: Mr, gf: Mr, g: Gen, c: i32, out: &mut Vec<Term>) {
        let l = self.gens.get(ALLP, g);
        let n = l.len() / 2;
        let total: u32 = l.chunks_exact(2).map(|p| p[0]).sum();
        // T iff the sign is -1, as in the Lisp code
        let mut negative = total & 1 == 1;
        let mut tails: Vec<(u32, Vec<Term>)> = Vec::with_capacity(n); // from the last one
        let mut w = self.take_words();
        for j in (0..n).rev() {
            let (d, x) = (l[2 * j], l[2 * j + 1]);
            if d & 1 == 0 {
                negative = !negative;
            }
            let v = self.image(h, d + 1, x, if negative { -c } else { c });
            if !v.is_empty() {
                let mut vs = vec![(d + 1, v)];
                vs.extend(tails.iter().rev().cloned());
                w.clear();
                w.extend_from_slice(&l[..2 * j]);
                self.product(&vs, &mut w, 1, out);
            }
            if j > 0 {
                let v = self.image(gf, d + 1, x, 1);
                if v.is_empty() {
                    break;
                }
                tails.push((d, v));
            }
        }
        self.words.push(w);
    }

    // ------------------------------------------------ CRTS-CONTRACTION-INTR

    fn is_bspn(&self, bspn: Gen, dmns: u32, (d, g): Absm) -> bool {
        d == mask(dmns) && g == bspn
    }

    fn hh(&mut self, base: Sp, bspn: Gen, n: u32, x: Absm, l: Absm, c: i32, out: &mut Vec<Term>) {
        if l.0 == 0 {
            self.h_hat(base, bspn, n, l.1, c, out);
        }
        if !self.is_bspn(bspn, n, x) {
            self.h_tilde(base, bspn, n, (mul1(n, x.0), x.1), l, c, out);
        }
    }

    fn h_tilde(&mut self, base: Sp, bspn: Gen, n: u32, x: Absm, l: Absm, c: i32, out: &mut Vec<Term>) {
        if self.is_bspn(bspn, n + 1, x) {
            return;
        }
        let (mut del, mut d, mut s) = (x, 0, c * -sign(n));
        for i in (0..=n).rev() {
            let d1 = mul(d, del.0);
            let d2 = mul1(i, l.0);
            if d1 & d2 == 0 {
                let g = self.gens.intern(CRPR, &[d1, del.1, d2, l.1]);
                out.push(Term { g, c: s });
            }
            if i > 0 {
                del = self.aface(base, i, i + 1, del);
                d += 1 << i;
                s = -s;
            }
        }
    }

    fn h_hat(&mut self, base: Sp, bspn: Gen, n: u32, l: Gen, c: i32, out: &mut Vec<Term>) {
        // POP-FIRST-ABSM
        let w = self.gens.get(LOOP, l);
        if w.is_empty() {
            return;
        }
        let (d, e) = unpack(w[0]);
        let y = (d, w[1]);
        let mut r = self.take_words();
        let rest = if e.abs() > 1 {
            r.extend_from_slice(w);
            r[0] = pack(d, e - e.signum());
            (0, self.gens.intern(LOOP, &r))
        } else {
            r.extend_from_slice(&w[2..]);
            self.normalize_loop(n, &mut r)
        };
        self.words.push(r);
        let next = self.aface(base, n + 1, n + 1, y);
        if e > 0 {
            self.h_tilde(base, bspn, n, y, rest, c, out);
            self.h_tilde(base, bspn, n, (mul1(n, next.0), next.1), (0, l), -c, out);
            if rest.0 == 0 {
                self.h_hat(base, bspn, n, rest.1, c, out);
            }
        } else {
            self.h_tilde(base, bspn, n, y, (0, l), -c, out);
            if next.0 & rest.0 == 0 {
                self.hh(base, bspn, n, next, rest, c, out);
            }
        }
    }
}

