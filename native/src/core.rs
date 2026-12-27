//! The evaluator.  Spaces and morphisms are nodes of a graph, described by the
//! Lisp side (native.lisp) from the ORGN slots; the comments name the Lisp
//! functions which are reproduced.

use crate::dgop::*;
use crate::store::*;
use crate::towers::{CIRCLE, PERIODIC, TAGGED, TOp, TSpace, Twist};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::Arc;

/// Before an insertion into a table of results which are computed again at will
/// (the faces, the twisting operators, the coproducts, `zm_h`): if it is full and
/// its growth would allocate more than `limit` bytes, it is emptied instead.  A
/// hash table grows to twice its buckets while the old ones are still there: in
/// the stage of pi_9(S^3), the faces grew to 9 GB, and their next growth would
/// have taken 18 GB more at once, past the cap of the run.
pub(crate) fn room<K, V, H>(m: &mut HashMap<K, V, H>, limit: usize) {
    if limit < usize::MAX && m.capacity() > 0 && m.len() >= m.capacity() {
        let buckets = (m.capacity() * 8 / 7 + 1).next_power_of_two();
        if 2 * buckets * (std::mem::size_of::<(K, V)>() + 1) > limit {
            m.clear();
        }
    }
}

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
    Tower(crate::towers::TSpace),
}

#[derive(Debug, Clone)]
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
    // The next ones are not morphisms of Kenzo, but the result of the
    // simplifications made by `Core::composition` and `Core::sigma_node`.
    /// The reduced coproduct of the space, as a word of two letters
    Split(Sp),
    /// Aw, then the projection of x * y on y if the degree of x is 0
    AwProj,
    /// f: LsLeftF o (1 * f') where f is f' followed by that projection
    LsProj(Mr),
    /// f: LsLeftH o (1 * f'), for the same f; whether the degree of f is odd
    LsHProj(Mr, bool),
    /// the sum of the (- f)^i
    Geometric(Mr),
    /// h, p, start: the sum of the (- p h)^i o start
    SigmaLeft(Mr, Mr, Mr),
    /// f, q: CobarHrznDffr o CobarMrph(f) where q is the reduced coproduct of f
    CobarHrznMrph(Mr, Mr),
    // The next ones use that the perturbed projection of the cobar of a
    // reduction is multiplicative, and that the differential of the small cobar is
    // a derivation.  For the usual signs, a word must be multiplied by (-1)^s, where
    // s is the sum of the products: degree of a letter, number of the next ones.
    /// f, h: on a letter c, [f c] and the reduced coproduct of h c (two letters)
    LetterBoth(Mr, Mr),
    /// the perturbed projection on a letter; the argument is LetterBoth
    LetterProj(Mr),
    /// the same on a word; the argument is LetterProj
    WordProj(Mr),
    /// LetterProj, the reduced coproduct q of g, f, g: the perturbation on a letter
    LetterDffr(Mr, Mr, Mr, Mr),
    /// the same on a word; the argument is LetterDffr
    WordDffr(Mr),
    Tower(crate::towers::TOp),
}

pub struct Node {
    op: Op,
    store: bool,
    /// Whether the generators of the source and of the target are those of a
    /// cartesian product; None if it is not known.
    source: Option<bool>,
    target: Option<bool>,
    /// A morphism between other complexes, which goes through a cartesian
    /// product: see `Core::region`.
    region: bool,
    /// Whether the computation of this morphism needs a region.
    deep: bool,
}

#[derive(Default)]
pub struct Graph {
    pub(crate) spaces: Vec<Space>,
    nodes: Vec<Node>,
    /// Whether something of towers.rs is used: the regions are then those of
    /// `about_fibre` and of the twisting cochains only.
    towers: bool,
}

pub struct Core {
    /// the known faces in the spaces of towers.rs
    pub(crate) faces: crate::towers::Table<u64, Absm>,
    /// the known values of the twisting operators and of the cohomology classes
    pub(crate) twists: crate::towers::Table<u64, Absm>,
    pub(crate) classes: crate::towers::Table<u64, i64>,
    /// `class_number`: for (total space, simplex); the classes already met
    pub(crate) numbers: crate::towers::Table<u64, u32>,
    pub(crate) class_numbers: crate::towers::Table<Arc<[u32]>, u32>,
    pub(crate) class_faces: Vec<Arc<[u32]>>,
    /// the known values of the twisting cochains, by the number of the class
    pub(crate) cochains: crate::towers::Table<u32, Arc<Vec<Term>>>,
    pub gens: Gens,
    pub(crate) gr: Arc<Graph>,
    /// The workspaces for the regions; none inside a workspace.
    works: Vec<Core>,
    /// The results of a workspace used by a thread
    export: Gens,
    is_work: bool,
    /// Whether the twisting cochains are compared with the direct computation
    /// (environment variable KENZO_NATIVE_CHECK)
    pub(crate) check: bool,
    /// Whether the storing of results stops for the morphisms whose results
    /// are seldom asked for again, see `stored` (environment variable
    /// KENZO_NATIVE_STORE_ALL = no), and the first window of the decisions,
    /// 2^16 stored results (KENZO_NATIVE_STORE_WINDOW = another power of 2,
    /// for the tests); the storing stops when fewer than one result in `ratio`
    /// is asked for again (KENZO_NATIVE_STORE_RATIO, default 4); each stop
    /// is written on the standard error if KENZO_NATIVE_STORE_LOG is set.
    adaptive: bool,
    window: u64,
    ratio: u64,
    store_log: bool,
    /// The bound on the memory of the core inside a computation (`kz_bound`,
    /// 0 = none), see `cmb_bounded`: above `bound` bytes, checked after every
    /// `bound_every` generators, the core is compacted, `compact(bound_ratio,
    /// bound_keep)`.
    bound: usize,
    bound_keep: usize,
    bound_ratio: f64,
    bound_every: u64,
    ticks: u64,
    other_cache: usize,
    /// After a compaction inside a computation: the next one when the memory
    /// exceeds this too, half the bound above what was kept.
    bound_floor: usize,
    /// For KENZO_NATIVE_BOUND_VERBOSE: when the memory was last reported.
    bound_report: Option<std::time::Instant>,
    /// The generators prepared at a time by `bterms` (KENZO_NATIVE_BOUND_CHUNK, 4096).
    bound_chunk: usize,
    /// The inner images of the compositions being computed by `cmb_bounded`:
    /// (root, outer morphism, its degree, coefficient, root of its image).  See
    /// `flush_check`.
    flushable: Vec<(usize, Mr, u32, i32, usize)>,
    /// Their size in terms before they are given to the outer morphism, 0 for
    /// never (KENZO_NATIVE_FLUSH_TERMS, or the bound divided by 256).
    flush_terms: usize,
    /// The inner images so given.
    pub flushes: u64,
    /// For a compaction inside a computation: the memory the class tables may
    /// bring what is kept to, or they are left out (usize::MAX: no limit).
    class_limit: usize,
    /// The compactions which so left them out.
    pub class_drops: u64,
    /// The memory a table of results computed again at will may grow to, see
    /// `room` (an eighth of the bound; usize::MAX: no limit).
    pub(crate) memo_limit: usize,
    /// The combinations of the computation in progress of `cmb_bounded`, which
    /// a compaction translates.
    roots: Vec<Vec<Term>>,
    /// For each of `roots`: the morphism, the degree and what the combination
    /// is, for the reports of the compactions (KENZO_NATIVE_BOUND_VERBOSE: 1,
    /// the largest combinations; 2, all of them).
    root_tags: Vec<(Mr, u32, &'static str)>,
    bound_verbose: u32,
    /// What the last compaction kept, step by step: (step, generators, bytes).
    compact_steps: Vec<(&'static str, usize, usize)>,
    /// The compactions made inside a computation.
    pub inner_compactions: u64,
    /// The number of threads, and whether the regions needed by the current
    /// computation are already done.
    pub threads: usize,
    ready: bool,
    /// (LsLeftF o m, m)
    projections: Vec<(Mr, Mr)>,
    /// (f, h, LetterProj for these ones)
    letters: Vec<(Mr, Mr, Mr)>,
    /// see `letter_coproduct`
    coproducts: HashMap<(Mr, Gen), Option<Arc<Tensor>>>,
    caches: Vec<Cache>,
    results: Results,
    vecs: Vec<Vec<Term>>,
    words: Vec<Vec<u32>>,
    null_loop: Gen,
    null_allp: Gen,
    /// ZM1-RDCT-H in the bar resolution: (m, simplex) -> (group element, simplex, coefficient)*
    pub(crate) zm_h: HashMap<(u32, Gen), Arc<Vec<(u32, Gen, i32)>>>,
}

#[inline(always)]
fn sign(n: u32) -> i32 {
    if n & 1 == 0 { 1 } else { -1 }
}

/// Number of generators of a workspace which is still in the processor caches.
const SMALL: usize = 5000;
/// The same for the towers: here the computations have much more in common.
const LARGE: usize = 1 << 18;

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

/// A combination of tensor products of two generators
type Tensor = Vec<((Gen, Gen), i32)>;

impl Core {
    pub fn new() -> Self {
        let mut gens = Gens::new();
        let null_loop = gens.intern(LOOP, &[]);
        let null_allp = gens.intern(ALLP, &[]);
        Core {
            faces: Default::default(), twists: Default::default(), classes: Default::default(),
            numbers: Default::default(), class_numbers: Default::default(), class_faces: Vec::new(), cochains: Default::default(),
            gens, null_loop, null_allp, zm_h: HashMap::new(),
            gr: Arc::new(Graph::default()), works: Vec::new(), export: Gens::new(), is_work: false, check: std::env::var_os("KENZO_NATIVE_CHECK").is_some(),
            adaptive: std::env::var_os("KENZO_NATIVE_STORE_ALL").is_none(),
            window: 1 << std::env::var("KENZO_NATIVE_STORE_WINDOW").ok()
                .and_then(|s| s.parse::<u32>().ok()).unwrap_or(16).min(40),
            ratio: std::env::var("KENZO_NATIVE_STORE_RATIO").ok()
                .and_then(|s| s.parse::<u64>().ok()).unwrap_or(4).max(1),
            store_log: std::env::var_os("KENZO_NATIVE_STORE_LOG").is_some(),
            bound: 0, bound_keep: 0, bound_ratio: 0.0, bound_every: 256, ticks: 0, other_cache: 0, bound_floor: 0,
            bound_report: None,
            bound_chunk: std::env::var("KENZO_NATIVE_BOUND_CHUNK").ok().and_then(|s| s.parse().ok())
                .filter(|&n: &usize| n > 0).unwrap_or(1 << 12),
            flushable: Vec::new(), flush_terms: 0, flushes: 0, class_limit: usize::MAX, class_drops: 0,
            memo_limit: usize::MAX,
            roots: Vec::new(), root_tags: Vec::new(), compact_steps: Vec::new(),
            bound_verbose: std::env::var("KENZO_NATIVE_BOUND_VERBOSE").ok().and_then(|s| s.parse().ok()).unwrap_or(0),
            inner_compactions: 0,
            threads: 1, ready: false, projections: Vec::new(), letters: Vec::new(), coproducts: HashMap::new(),
            caches: Vec::new(),
            results: Results::new(), vecs: Vec::new(), words: Vec::new(),
        }
    }

    fn graph(&mut self) -> &mut Graph {
        self.works.clear(); // they share it
        Arc::get_mut(&mut self.gr).expect("the graph is in use")
    }

    fn with_towers(&mut self) {
        assert!(!self.gr.nodes.iter().any(|n| n.deep), "towers and loop spaces together");
        for d in 0..2 {
            self.gens.base([CIRCLE, d, 0]); // also for the workspaces
        }
        for d in 0..64 {
            self.gens.base([PERIODIC, d, 0]);
        }
        self.graph().towers = true;
    }

    pub fn add_space(&mut self, s: Space) -> Sp {
        if let Space::Tower(_) = s {
            self.with_towers();
        }
        let projective = matches!(s, Space::Tower(TSpace::Rp));
        let g = self.graph();
        g.spaces.push(s);
        let n = g.spaces.len() - 1;
        if projective {
            // the workspaces cannot have new simplices of this kind
            for d in 0..32 {
                self.gens.base([n as u32, d, 0]);
            }
        }
        n
    }

    pub fn add_node(&mut self, op: Op, store: bool) -> Mr {
        match op {
            Op::Tower(_) => {
                self.with_towers();
                self.push_node(op, store)
            }
            Op::Contraction(_, g) if (2..BASES).contains(&g) => {
                panic!("this base point has another number in the workspaces")
            }
            Op::Cmps(f, h) => self.composition(f, h, store),
            Op::Sigma(h, p) => self.sigma_node(h, p, store),
            _ => self.push_node(op, store),
        }
    }

    /// f o h.  The loops coming from the twisted product are very numerous:
    /// whenever only their projection or their coproduct is needed, it is
    /// computed inside the regions.
    fn composition(&mut self, f: Mr, h: Mr, store: bool) -> Mr {
        let op = |m: Mr| self.gr.nodes[m].op.clone();
        if let Op::LsLeftF = op(f) {
            return self.project(h, None, store);
        }
        // p o (sum of the (- h p)^i) o Cobar(f) = (sum of the (- p h)^i) o (p o Cobar(f))
        if let (Op::CobarHrznDffr(cprd), Op::Cmps(sigma, mrph)) = (op(f), op(h)) {
            if let (Op::Diagonal(sp), Op::Sigma(h2, p), Op::CobarMrph(g)) =
                (op(cprd), op(sigma), op(mrph))
            {
                if p == f {
                    let split = self.push_node(Op::Split(sp), false);
                    let q = self.split(split, g);
                    let start = self.push_node(Op::CobarHrznMrph(g, q), false);
                    return self.push_node(Op::SigmaLeft(h2, p, start), store);
                }
            }
        }
        // the perturbation of a fibration: Aw o DtauD o (sum of the (- h DtauD)^i) o Eml
        if let (Op::Aw(..), Op::Cmps(d, x)) = (op(f), op(h)) {
            if let (Op::Tower(TOp::FibrationDtauD(total)), Op::Cmps(sigma, eml)) = (op(d), op(x)) {
                if let (Op::Sigma(h2, d2), Op::Eml) = (op(sigma), op(eml)) {
                    if d2 == d && matches!(op(h2), Op::EzHmtp(_)) {
                        let m = self.push_node(Op::Cmps(f, h), true);
                        let t = self.universal_cochain(total).unwrap_or(m); // unused for the other ones
                        return self.push_node(Op::Tower(TOp::Linear(m, total, t)), false);
                    }
                }
            }
        }
        if let Op::CobarMrph(f) = op(f) {
            let parts = |h2: Mr, p: Mr| match (op(h2), op(p)) {
                (Op::CobarHmtp(h, _), Op::CobarHrznDffr(cprd)) => match op(cprd) {
                    Op::Diagonal(sp) => Some((h, sp)),
                    _ => None,
                },
                _ => None,
            };
            match op(h) {
                Op::SigmaLeft(h2, p, start) => {
                    if let (Some((h, sp)), Op::CobarHrznMrph(g, q)) = (parts(h2, p), op(start)) {
                        let l = self.letter_projection(f, h, sp);
                        let d = self.push_node(Op::LetterDffr(l, q, f, g), true);
                        return self.push_node(Op::WordDffr(d), store);
                    }
                }
                // f o (1 - p o (sum of the (- h p)^i) o h)
                Op::Sum(l) if l.len() == 2 && l[0].0 == 1 && l[1].0 == -1
                    && matches!(op(l[0].1), Op::Idnt) =>
                {
                    if let Op::Cmps(p, x) = op(l[1].1) {
                        if let Op::Cmps(sigma, h2) = op(x) {
                            if let (Op::Sigma(h3, p3), Some((h, sp))) = (op(sigma), parts(h2, p)) {
                                if (h3, p3) == (h2, p) {
                                    let l = self.letter_projection(f, h, sp);
                                    return self.push_node(Op::WordProj(l), store);
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        self.push_node(Op::Cmps(f, h), store)
    }

    fn letter_projection(&mut self, f: Mr, h: Mr, sp: Sp) -> Mr {
        if let Some(x) = self.letters.iter().find(|x| (x.0, x.1) == (f, h)) {
            return x.2;
        }
        let split = self.push_node(Op::Split(sp), false);
        let q = self.split(split, h);
        let both = self.push_node(Op::LetterBoth(f, q), true);
        let l = self.push_node(Op::LetterProj(both), true);
        self.letters.push((f, h, l));
        l
    }

    /// Whether there is no cobar inside `m`: its evaluation does not use results
    /// which are worth keeping, and is done in one workspace.
    fn simple(&self, m: Mr) -> bool {
        match self.gr.nodes[m].op {
            Op::Sum(ref l) => l.iter().all(|&(_, f)| self.simple(f)),
            Op::Cmps(f, h) | Op::Sigma(f, h) | Op::Tnsr(f, h, _) | Op::TnsrDffr(f, h) => {
                self.simple(f) && self.simple(h)
            }
            Op::LsProj(f) | Op::LsHProj(f, _) | Op::Geometric(f) => self.simple(f),
            Op::CobarVrtcDffr(_) | Op::CobarHrznDffr(_) | Op::CobarMrph(_) | Op::CobarHmtp(..)
            | Op::CobarHrznMrph(..) | Op::SigmaLeft(..) | Op::LetterBoth(..) | Op::LetterProj(_)
            | Op::WordProj(_) | Op::LetterDffr(..) | Op::WordDffr(_) | Op::Tower(_) => false,
            _ => true,
        }
    }

    /// Split o m
    fn split(&mut self, split: Mr, m: Mr) -> Mr {
        let found = self.projections.iter().find(|x| x.0 == m).map(|x| x.1);
        match (found, &self.gr.nodes[m].op) {
            (Some(x), _) => self.project(x, Some(split), true),
            (None, Op::Sum(l)) => {
                let l = l.clone().into_iter().map(|(s, f)| (s, self.split(split, f))).collect();
                self.push_node(Op::Sum(l), false)
            }
            (None, &Op::Cmps(f, h)) => {
                let f = self.split(split, f);
                self.push_node(Op::Cmps(f, h), true)
            }
            _ => self.push_node(Op::Cmps(split, m), true),
        }
    }

    /// LsLeftF o m, followed by `then`.
    fn project(&mut self, m: Mr, then: Option<Mr>, store: bool) -> Mr {
        let r = match self.gr.nodes[m].op.clone() {
            Op::Zero => self.push_node(Op::Zero, false),
            Op::Sum(l) => {
                let l = l.into_iter().map(|(s, f)| (s, self.project(f, then, false))).collect();
                self.push_node(Op::Sum(l), store)
            }
            Op::Cmps(f, h) => {
                let f = self.project(f, then, false);
                self.push_node(Op::Cmps(f, h), store)
            }
            Op::Tnsr(a, b, _) if matches!(self.gr.nodes[a].op, Op::Idnt) => match self.project_region(b, then) {
                Some(f) => self.push_node(Op::LsProj(f), false),
                None => self.project_end(m, then, store),
            },
            _ => self.project_end(m, then, store),
        };
        if then.is_none() {
            self.projections.push((r, m));
        }
        r
    }

    fn project_end(&mut self, m: Mr, then: Option<Mr>, store: bool) -> Mr {
        let mut f = self.push_node(Op::LsLeftF, false);
        if let Some(x) = then {
            f = self.push_node(Op::Cmps(x, f), false);
        }
        if let Op::Idnt = self.gr.nodes[m].op {
            return f;
        }
        self.push_node(Op::Cmps(f, m), store)
    }

    /// For m = Aw o h: the terms of m whose first factor has the degree 0.
    fn project_region(&mut self, m: Mr, then: Option<Mr>) -> Option<Mr> {
        let Op::Cmps(f, h) = self.gr.nodes[m].op else { return None };
        if !self.gr.nodes[m].region || !matches!(self.gr.nodes[f].op, Op::Aw(..)) {
            return None;
        }
        let mut f = self.push_node(Op::AwProj, false);
        if let Some(x) = then {
            f = self.push_node(Op::Cmps(x, f), false);
        }
        Some(self.push_node(Op::Cmps(f, h), true))
    }

    fn sigma_node(&mut self, h: Mr, p: Mr, store: bool) -> Mr {
        if let (Op::LsLeftH, &Op::Tnsr(a, b, odd)) = (&self.gr.nodes[h].op, &self.gr.nodes[p].op) {
            if let Op::Idnt = self.gr.nodes[a].op {
                if let Some(f) = self.project_region(b, None) {
                    let f = self.push_node(Op::LsHProj(f, odd), false);
                    return self.push_node(Op::Geometric(f), store);
                }
            }
        }
        self.push_node(Op::Sigma(h, p), store)
    }

    /// Whether this morphism uses the reduction of a classifying space; None if
    /// something else than a simplicial group is used.
    fn about_fibre(&self, m: Mr) -> Option<bool> {
        let all = |l: &[Mr]| l.iter().try_fold(false, |x, &f| Some(x | self.about_fibre(f)?));
        match self.gr.nodes[m].op {
            Op::Zero | Op::Idnt | Op::Eml => Some(false),
            Op::Bndr(sp) => match self.gr.spaces[sp] {
                Space::Tower(TSpace::Fibration(..)) => None,
                Space::Tower(_) => Some(false),
                _ => None,
            },
            Op::Sum(ref l) => l.iter().try_fold(false, |x, &(_, f)| Some(x | self.about_fibre(f)?)),
            Op::Cmps(f, h) | Op::Sigma(f, h) | Op::Tnsr(f, h, _) => all(&[f, h]),
            Op::Tower(ref t) => match *t {
                TOp::CsF(_, d, h) | TOp::CsG(_, d, h) => all(&[d, h]).map(|_| true),
                TOp::CsH(_, d) => all(&[d]).map(|_| true),
                TOp::BarVrtcDffr(f) | TOp::BarHrznDffr(f) | TOp::BarMrph(f) => all(&[f]),
                TOp::BarHmtp(f, h) => all(&[f, h]),
                TOp::BarAprd | TOp::CircleAprd | TOp::GroupProduct(_) | TOp::Kz1F | TOp::Kz1G
                | TOp::Kz1H | TOp::PeriodicDffr(_) | TOp::ZmF(_) | TOp::ZmG(_) | TOp::ZmH(_) => Some(false),
                _ => None,
            },
            _ => None,
        }
    }

    /// As `prepare`, for the fibrations.
    fn prepare_towers(&mut self, m: Mr, deg: u32, v: &[Term]) {
        match self.gr.nodes[m].op {
            Op::Sum(ref l) => {
                for (_, f) in l.clone() {
                    self.prepare_towers(f, deg, v);
                }
            }
            Op::Tower(TOp::Linear(_, total, t)) => self.prepare_cochains(total, t, v),
            Op::Tnsr(a, b, _) if self.gr.nodes[b].region => {
                let mut todo: BTreeMap<u32, Vec<Gen>> = BTreeMap::new();
                for t in v {
                    if self.gr.nodes[m].store && self.caches[m].get(t.g, &self.results).is_some() {
                        continue;
                    }
                    let w = self.gens.get(TNPR, t.g);
                    let x = self.image(a, w[0], w[1], 1);
                    if !x.is_empty() && self.caches[b].get(w[3], &self.results).is_none() {
                        todo.entry(w[2]).or_default().push(w[3]);
                    }
                    self.give(x);
                }
                for (d, mut gs) in todo {
                    gs.sort_unstable();
                    gs.dedup();
                    if gs.len() << d < 1 << 17 {
                        continue; // too small for the threads
                    }
                    let v: Vec<Term> = gs.iter().map(|&g| Term { g, c: 1 }).collect();
                    self.parallel(b, d, &v, |k, j, w, r| {
                        let mut x: Vec<Term> =
                            r.iter().map(|t| Term { g: k.gens.copy(w, t.g), c: t.c }).collect();
                        normalize(&mut x);
                        k.caches[b].put(v[j].g, &x, &mut k.results);
                    });
                }
            }
            _ => {}
        }
    }

    /// The twisting cochain of the universal fibration, for the fibre of this one.
    fn universal_cochain(&mut self, total: Sp) -> Option<Mr> {
        let &Space::Tower(TSpace::Fibration(_, fibre, Twist::Whitehead(modulus, k, _))) = &self.gr.spaces[total] else {
            return None;
        };
        let base = self.add_space(Space::Tower(TSpace::Classifying(fibre)));
        let product = self.add_space(Space::Crts(base, fibre));
        let total = self.add_space(Space::Tower(TSpace::Fibration(base, fibre, Twist::Universal)));
        let b = self.push_node(Op::Bndr(product), true);
        let h = self.push_node(Op::EzHmtp(b), true);
        let d = self.push_node(Op::Tower(TOp::FibrationDtauD(total)), true);
        let s = self.push_node(Op::Sigma(h, d), false);
        let e = self.push_node(Op::Eml, false);
        let x = self.push_node(Op::Cmps(s, e), false);
        let x = self.push_node(Op::Cmps(d, x), false);
        let p = self.push_node(Op::AwProj, false);
        let x = self.push_node(Op::Cmps(p, x), false);
        Some(self.push_node(Op::Tower(TOp::Cochain(fibre, modulus, k, x)), false))
    }

    fn push_node(&mut self, op: Op, store: bool) -> Mr {
        let n = self.gr.nodes.len();
        let simple = matches!(op, Op::LetterBoth(f, h) if self.simple(f) && self.simple(h));
        let g = self.graph();
        let product = |sp: Sp| Some(matches!(g.spaces[sp], Space::Crts(..) | Space::Twisted(..)));
        let (source, target) = match op {
            Op::Zero | Op::Idnt => (None, None),
            Op::Bndr(sp) => (product(sp), product(sp)),
            Op::Aw(..) | Op::AwProj => (Some(true), Some(false)),
            Op::Eml => (Some(false), Some(true)),
            Op::EzHmtp(_) | Op::DtauD(..) | Op::Contraction(..) => (Some(true), Some(true)),
            Op::Sigma(h, p) => {
                let x = g.nodes[h].source.or(g.nodes[p].source);
                (x, x)
            }
            Op::Cmps(f, h) => {
                let (f, h) = (&g.nodes[f], &g.nodes[h]);
                (h.source.or(h.target).or(f.source), f.target.or(f.source).or(h.target))
            }
            Op::Sum(ref l) => (
                l.iter().find_map(|&(_, f)| g.nodes[f].source),
                l.iter().find_map(|&(_, f)| g.nodes[f].target),
            ),
            _ => (Some(false), Some(false)),
        };
        let region = !g.towers && match op {
            Op::Cmps(f, h) if source == Some(false) && target == Some(false) =>
                g.nodes[h].target == Some(true) || g.nodes[f].source == Some(true),
            Op::LetterBoth(..) => simple,
            _ => false,
        };
        let deep = region || match op {
            Op::Sum(ref l) => l.iter().any(|&(_, f)| g.nodes[f].deep),
            Op::Cmps(f, h) | Op::Sigma(f, h) | Op::Tnsr(f, h, _) | Op::TnsrDffr(f, h)
            | Op::CobarHmtp(f, h) | Op::LetterBoth(f, h) | Op::LetterDffr(f, h, ..) =>
                g.nodes[f].deep || g.nodes[h].deep,
            Op::CobarHrznMrph(f, h) | Op::SigmaLeft(f, _, h) => g.nodes[f].deep || g.nodes[h].deep,
            Op::CobarMrph(f) | Op::CobarVrtcDffr(f) | Op::LsProj(f) | Op::LsHProj(f, _)
            | Op::Geometric(f) | Op::LetterProj(f) | Op::WordProj(f) | Op::WordDffr(f) =>
                g.nodes[f].deep,
            _ => false,
        };
        // cheap, or applied to large combinations without repetitions
        let fibre = match op {
            Op::Tnsr(_, b, _) if g.towers => Some(b),
            _ => None,
        };
        let light = matches!(op, Op::DtauD(..) | Op::Sigma(..) | Op::Geometric(_) | Op::CobarHrznDffr(_));
        let store = region || store && !light;
        g.nodes.push(Node { op, store, source, target, region, deep });
        self.caches.push(Cache::new());
        // the part of the homology of a fibration which is about the fibre only
        if let Some(b) = fibre {
            if self.about_fibre(b) == Some(true) {
                let g = self.graph();
                g.nodes[b].store = true;
                g.nodes[b].region = true;
            }
        }
        n
    }

    fn workspace(&self) -> Core {
        let mut c = Core::new();
        c.is_work = true;
        c.gr = self.gr.clone();
        c.caches = self.gr.nodes.iter().map(|_| Cache::new()).collect();
        c.reset(&self.gens);
        c
    }

    fn limit(&self) -> usize {
        match (self.gr.towers, self.threads) {
            (false, _) => SMALL,
            (true, 1) => 16 * LARGE,
            (true, _) => LARGE,
        }
    }

    fn reset(&mut self, model: &Gens) {
        self.gens.reset(model);
        self.gens.intern(LOOP, &[]);
        self.gens.intern(ALLP, &[]);
        self.caches.iter_mut().for_each(|c| c.reset());
        self.results.reset();
        self.faces.clear();
        self.twists.clear();
    }

    /// The computations inside a cartesian product need many generators, of no
    /// use afterwards: they are done in a workspace, emptied when it is too
    /// large for the caches of the processor.
    pub(crate) fn region(&mut self, m: Mr, deg: u32, g: Gen, out: &mut Vec<Term>) {
        let mut w = self.works.pop().unwrap_or_else(|| self.workspace());
        let limit = self.limit();
        if w.gens.len() > limit {
            w.reset(&self.gens);
        }
        w.gens.update_bases(&self.gens);
        let x = w.gens.copy(&self.gens, g);
        let mut v = w.take();
        w.compute(m, deg, x, 1, &mut v);
        normalize(&mut v);
        out.extend(v.iter().map(|t| Term { g: self.gens.copy(&w.gens, t.g), c: t.c }));
        w.give(v);
        self.works.push(w);
    }

    /// Computes the images by `m` of the generators of `v`, with several
    /// threads, each one in its workspace.  `receive` is called in the present
    /// thread: it gets the number in `v`, the workspace and the image there,
    /// multiplied by the coefficient; in any order.
    pub(crate) fn parallel(&mut self, m: Mr, deg: u32, v: &[Term],
                mut receive: impl FnMut(&mut Core, usize, &Gens, &[Term])) {
        let next = AtomicUsize::new(0);
        let limit = self.limit();
        let chunk = (v.len() / (32 * self.threads)).clamp(1, 256);
        let mut works = std::mem::take(&mut self.works);
        while works.len() < self.threads {
            works.push(self.workspace());
        }
        while next.load(Relaxed) < v.len() {
            let gens = &self.gens;
            let results = std::thread::scope(|s| {
                let handles: Vec<_> = works.iter_mut().take(self.threads).map(|w| {
                    let next = &next;
                    std::thread::Builder::new().stack_size(crate::STACK).spawn_scoped(s, move || {
                        w.reset(gens);
                        w.export.reset(gens);
                        let (mut ends, mut terms) = (Vec::new(), Vec::new());
                        while w.export.len() < 1 << 20 {
                            let i = next.fetch_add(chunk, Relaxed);
                            if i >= v.len() {
                                break;
                            }
                            for j in i..(i + chunk).min(v.len()) {
                                let x = w.gens.copy(gens, v[j].g);
                                let mut r = w.take();
                                w.compute(m, deg, x, v[j].c, &mut r);
                                normalize(&mut r);
                                for t in &r {
                                    terms.push(Term { g: w.export.copy(&w.gens, t.g), c: t.c });
                                }
                                w.give(r);
                                ends.push((j, terms.len()));
                                if w.gens.len() > limit {
                                    w.reset(gens);
                                }
                            }
                        }
                        (ends, terms)
                    }).expect("cannot start a thread")
                }).collect();
                let joined: Vec<_> = handles.into_iter().map(|h| h.join()).collect();
                joined.into_iter().map(|r| r.unwrap_or_else(|e| std::panic::resume_unwind(e)))
                    .collect::<Vec<_>>()
            });
            for (w, (ends, terms)) in works.iter().zip(results) {
                let mut start = 0;
                for (j, end) in ends {
                    receive(self, j, &w.export, &terms[start..end]);
                    start = end;
                }
            }
        }
        self.works = works;
    }

    /// Does in advance, with several threads, the computations in the regions
    /// which are needed for the images by `m` of the generators `gs`.
    fn prepare(&mut self, m: Mr, deg: u32, mut gs: Vec<Gen>) {
        if !self.gr.nodes[m].deep {
            return;
        }
        gs.sort_unstable();
        gs.dedup();
        if self.gr.nodes[m].store {
            gs.retain(|&g| self.caches[m].get(g, &self.results).is_none());
        }
        if gs.is_empty() {
            return;
        }
        if self.gr.nodes[m].region {
            // the work grows exponentially with the degree
            if gs.len() > 1 && gs.len() << deg.min(20) >= 1 << 14 {
                let v: Vec<Term> = gs.iter().map(|&g| Term { g, c: 1 }).collect();
                self.parallel(m, deg, &v, |k, j, w, r| {
                    let mut x: Vec<Term> =
                        r.iter().map(|t| Term { g: k.gens.copy(w, t.g), c: t.c }).collect();
                    normalize(&mut x);
                    k.caches[m].put(v[j].g, &x, &mut k.results);
                });
            }
            return;
        }
        // the generators of the factors
        let mut parts: [BTreeMap<u32, Vec<Gen>>; 2] = Default::default();
        let mut add = |i: usize, d: u32, g: Gen| parts[i].entry(d).or_default().push(g);
        let (a, b) = match self.gr.nodes[m].op {
            Op::Sum(ref l) => {
                for (_, f) in l.clone() {
                    self.prepare(f, deg, gs.clone());
                }
                return;
            }
            Op::LetterBoth(f, h) => {
                self.prepare(f, deg, gs.clone());
                self.prepare(h, deg, gs);
                return;
            }
            Op::LetterProj(_) => return self.prepare_letters(m, BTreeMap::from([(deg, gs)])),
            Op::LetterDffr(l, q, ..) => {
                gs.retain(|&g| self.easy_column(m, g).is_none());
                self.prepare(q, deg, gs.clone());
                let pairs = self.support(q, deg, &gs);
                let letters = self.letters_of(&pairs);
                return self.prepare_letters(l, letters);
            }
            Op::WordProj(l) => {
                let letters = self.letters_of(&gs);
                return self.prepare_letters(l, letters);
            }
            Op::WordDffr(l) => {
                for (d, v) in self.letters_of(&gs) {
                    self.prepare(l, d, v);
                }
                return;
            }
            Op::Cmps(f, h) => {
                self.prepare(h, deg, gs.clone());
                if self.gr.nodes[f].deep {
                    let x = self.support(h, deg, &gs);
                    self.prepare(f, self.target_degree(h, deg), x);
                }
                return;
            }
            Op::Sigma(h, p) => {
                while !gs.is_empty() {
                    self.prepare(p, deg, gs.clone());
                    let x = self.support(p, deg, &gs);
                    self.prepare(h, deg - 1, x.clone());
                    gs = self.support(h, deg - 1, &x);
                }
                return;
            }
            Op::Geometric(f) => {
                while !gs.is_empty() {
                    self.prepare(f, deg, gs.clone());
                    gs = self.support(f, deg, &gs);
                }
                return;
            }
            Op::SigmaLeft(h, p, start) => {
                self.prepare(start, deg, gs.clone());
                gs = self.support(start, deg, &gs);
                while !gs.is_empty() {
                    self.prepare(h, deg - 1, gs.clone());
                    let x = self.support(h, deg - 1, &gs);
                    gs = self.support(p, deg, &x);
                }
                return;
            }
            Op::LsProj(f) | Op::LsHProj(f, _) => {
                let zero = matches!(self.gr.nodes[m].op, Op::LsProj(_));
                for &g in &gs {
                    let w = self.gens.get(TNPR, g);
                    if (w[0] == 0) == zero {
                        add(0, w[2], w[3]);
                    }
                }
                (f, f)
            }
            Op::CobarHrznMrph(f, q) => {
                for &g in &gs {
                    let l = self.gens.get(ALLP, g);
                    for p in l.chunks_exact(2) {
                        add(1, p[0] + 1, p[1]);
                        if l.len() > 2 {
                            add(0, p[0] + 1, p[1]);
                        }
                    }
                }
                (f, q)
            }
            Op::Tnsr(a, b, _) | Op::TnsrDffr(a, b) => {
                for &g in &gs {
                    let w = self.gens.get(TNPR, g);
                    add(0, w[0], w[1]);
                    add(1, w[2], w[3]);
                }
                (a, b)
            }
            Op::CobarMrph(a) | Op::CobarVrtcDffr(a) => {
                for &g in &gs {
                    self.gens.get(ALLP, g).chunks_exact(2).for_each(|p| add(0, p[0] + 1, p[1]));
                }
                (a, a)
            }
            Op::CobarHmtp(a, b) => {
                for &g in &gs {
                    let l = self.gens.get(ALLP, g);
                    for (i, p) in l.chunks_exact(2).enumerate() {
                        add(0, p[0] + 1, p[1]);
                        if i > 0 {
                            add(1, p[0] + 1, p[1]);
                        }
                    }
                }
                (a, b)
            }
            _ => return,
        };
        for (f, part) in [a, b].into_iter().zip(parts) {
            for (d, l) in part {
                self.prepare(f, d, l);
            }
        }
    }

    /// The letters of words, according to the degree before the desuspension
    fn letters_of(&self, words: &[Gen]) -> BTreeMap<u32, Vec<Gen>> {
        let mut r: BTreeMap<u32, Vec<Gen>> = BTreeMap::new();
        for &g in words {
            for p in self.gens.get(ALLP, g).chunks_exact(2) {
                r.entry(p[0] + 1).or_default().push(p[1]);
            }
        }
        r
    }

    /// Prepares everything for the images by `m`, a LetterProj, of these letters.
    fn prepare_letters(&mut self, m: Mr, mut letters: BTreeMap<u32, Vec<Gen>>) {
        let Op::LetterProj(both) = self.gr.nodes[m].op else { panic!("LetterProj is expected") };
        let mut seen: crate::towers::Table<u32, ()> = Default::default();
        // the greatest degree at first: the next letters are usually smaller
        while let Some((deg, mut gs)) = letters.pop_last() {
            gs.retain(|&g| self.caches[m].get(g, &self.results).is_none()
                && seen.insert(g, ()).is_none());
            if gs.is_empty() {
                continue;
            }
            self.prepare(both, deg, gs.clone());
            for g in gs {
                let v = self.image(both, deg, g, 1);
                for t in &v {
                    let w = self.gens.get(ALLP, t.g);
                    if w.len() == 4 {
                        for p in w.chunks_exact(2) {
                            letters.entry(p[0] + 1).or_default().push(p[1]);
                        }
                    }
                }
                self.give(v);
            }
        }
    }

    /// The perturbation `m`, a LetterDffr, on the letter `x`, when the coproduct
    /// of g x is (g * g) of something.
    ///
    /// Let x be the word s1 ... sn: g is multiplicative, g x is the product of the
    /// g si, and the coproduct of the loop space is multiplicative too.  Hence, if
    /// the coproduct of each g si is (g * g)(ti), the one of g x is (g * g)(t) where
    /// t is the product of the ti.  The result is F(g y1) F(g y2) for the terms
    /// y1 * y2 of t, where F is the perturbed projection, and F(g y) = y, because of
    /// F o H = 0.  The numerous simplices of g x are not needed.
    fn easy_column(&mut self, m: Mr, x: Gen) -> Option<Vec<Term>> {
        let (ALLP, w) = self.gens.words(x) else { return None };
        // products of the signed words (-1)^eta(w) w, which are multiplicative
        let mut sum: Tensor = vec![((self.null_allp, self.null_allp), 1)];
        for p in w.chunks_exact(2) {
            let letter = self.letter_coproduct(m, p[0], p[1])?;
            let mut next: HashMap<(Gen, Gen), i32> = HashMap::new();
            for &((a1, a2), c) in &sum {
                let odd = self.word_degree(a2);
                for &((b1, b2), e) in letter.iter() {
                    let s = sign(odd * self.word_degree(b1));
                    let key = (self.concatenation(a1, b1), self.concatenation(a2, b2));
                    let z = next.entry(key).or_insert(0);
                    *z += mul_c(s * c, e);
                }
            }
            sum = next.into_iter().filter(|x| x.1 != 0).collect();
        }
        let s = sign(self.eta(x));
        let mut v = self.take();
        for ((a, b), c) in sum {
            if a != self.null_allp && b != self.null_allp {
                let (d1, d2) = (self.word_degree(a) - 1, self.word_degree(b) - 1);
                let g = self.gens.intern(ALLP, &[d1, a, d2, b]);
                v.push(Term { g, c: -s * sign(self.eta(a) + self.eta(b)) * c });
            }
        }
        normalize(&mut v);
        Some(v)
    }

    /// For the word s of one letter: the coproduct t of s, for the signed words,
    /// if the coproduct of g s is (g * g)(t); this is verified.
    fn letter_coproduct(&mut self, m: Mr, d: u32, x: Gen) -> Option<Arc<Tensor>> {
        let s = self.gens.intern(ALLP, &[d, x]);
        if let Some(r) = self.coproducts.get(&(m, s)) {
            return r.clone();
        }
        let Op::LetterDffr(_, q, f, g) = self.gr.nodes[m].op else { panic!("LetterDffr is expected") };
        self.prepare_if(q, d, vec![s]);
        let pairs = self.image(q, d, s, 1);
        let mut t: HashMap<(Gen, Gen), i32> = HashMap::new();
        for p in &pairs {
            let w = self.gens.get(ALLP, p.g);
            let v1 = self.image(f, w[0] + 1, w[1], p.c);
            if !v1.is_empty() {
                let v2 = self.image(f, w[2] + 1, w[3], 1);
                for a in &v1 {
                    for b in &v2 {
                        let z = t.entry((a.g, b.g)).or_insert(0);
                        *z += mul_c(a.c, b.c);
                    }
                }
                self.give(v2);
            }
            self.give(v1);
        }
        let mut words: BTreeMap<u32, Vec<Gen>> = BTreeMap::new();
        for &(a, b) in t.keys() {
            words.entry(self.word_degree(a)).or_default().push(a);
            words.entry(self.word_degree(b)).or_default().push(b);
        }
        for (d, l) in words {
            self.prepare_if(g, d, l);
        }
        let mut v = self.take();
        for (&(a, b), &c) in &t {
            let (d1, d2) = (self.word_degree(a), self.word_degree(b));
            let v1 = self.image(g, d1, a, c);
            let v2 = self.image(g, d2, b, 1);
            for a in &v1 {
                for b in &v2 {
                    let g = self.gens.intern(ALLP, &[d1 - 1, a.g, d2 - 1, b.g]);
                    v.push(Term { g, c: mul_c(a.c, b.c) });
                }
            }
            self.give(v1);
            self.give(v2);
        }
        normalize(&mut v);
        let r = if v == pairs {
            let mut t: Tensor = t.into_iter().filter(|x| x.1 != 0)
                .map(|((a, b), c)| ((a, b), c * sign(self.eta(a) + self.eta(b)))).collect();
            t.push(((s, self.null_allp), 1));
            t.push(((self.null_allp, s), 1));
            Some(Arc::new(t))
        } else {
            None
        };
        self.give(v);
        self.give(pairs);
        room(&mut self.coproducts, self.memo_limit);
        self.coproducts.insert((m, s), r.clone());
        r
    }

    fn prepare_if(&mut self, m: Mr, deg: u32, gs: Vec<Gen>) {
        if self.threads > 1 && !self.is_work {
            self.prepare(m, deg, gs);
        }
    }

    fn word_degree(&self, w: Gen) -> u32 {
        self.gens.get(ALLP, w).chunks_exact(2).map(|p| p[0]).sum()
    }

    /// The sum of the products: degree of a letter, number of the next ones
    fn eta(&self, w: Gen) -> u32 {
        self.gens.get(ALLP, w).chunks_exact(2).rev().enumerate().map(|(i, p)| i as u32 * p[0]).sum()
    }

    fn concatenation(&mut self, a: Gen, b: Gen) -> Gen {
        let (wa, wb) = (self.gens.get(ALLP, a), self.gens.get(ALLP, b));
        self.allp(wa, wb)
    }

    /// Adds to `out` the product of the images by `m`, a LetterProj, of two letters.
    fn two_letters(&mut self, m: Mr, pair: &[u32], c: i32, out: &mut Vec<Term>) {
        let (d1, d2) = (pair[0], pair[2]);
        // often, the letter of small degree is enough to know that this is null
        let (u, v);
        if d1 <= d2 {
            u = self.image(m, d1 + 1, pair[1], c);
            v = if u.is_empty() { self.take() } else { self.image(m, d2 + 1, pair[3], 1) };
        } else {
            v = self.image(m, d2 + 1, pair[3], 1);
            u = if v.is_empty() { self.take() } else { self.image(m, d1 + 1, pair[1], c) };
        }
        for b in &v {
            let wb = self.gens.get(ALLP, b.g);
            let s = sign(d1 * (1 + wb.len() as u32 / 2));
            for a in &u {
                let wa = self.gens.get(ALLP, a.g);
                let g = self.allp(wa, wb);
                out.push(Term { g, c: mul_c(s * a.c, b.c) });
            }
        }
        self.give(v);
        self.give(u);
    }

    /// Adds to `out` the product of the word `w` and of the elements of `vs`.
    fn word_product(&mut self, vs: &[(u32, Vec<Term>)], w: &mut Vec<u32>, odd: u32, c: i32,
                    out: &mut Vec<Term>) {
        // odd = sum of the degrees of the previous letters
        let Some(((d, v), rest)) = vs.split_first() else {
            let g = self.gens.intern(ALLP, w);
            out.push(Term { g, c });
            return;
        };
        for t in v {
            let n = w.len();
            let x = self.gens.get(ALLP, t.g);
            w.extend_from_slice(x);
            let s = sign(odd * (1 + x.len() as u32 / 2));
            self.word_product(rest, w, (odd + d) & 1, mul_c(s * c, t.c), out);
            w.truncate(n);
        }
    }

    /// The generators of the images by `m`.
    fn support(&mut self, m: Mr, deg: u32, gs: &[Gen]) -> Vec<Gen> {
        let mut r = Vec::new();
        for &g in gs {
            let v = self.image(m, deg, g, 1);
            r.extend(v.iter().map(|t| t.g));
            self.give(v);
        }
        r.sort_unstable();
        r.dedup();
        r
    }

    pub fn node_count(&self) -> usize {
        self.gr.nodes.len()
    }

    /// Keeps the stored results of the morphisms whose results were asked for
    /// again most often, with the generators they need, and forgets everything
    /// else: a core which starts again empty must compute again the results that
    /// all the boundaries share (in the stage of pi_9(S^3), two morphisms out of
    /// some hundreds got 80% of the requests), and one boundary may then need more
    /// memory than the limit.  The morphisms whose results were asked for again
    /// `min_ratio` times each at least, on average, are kept, the best first,
    /// until the new tables use `max_bytes` (the last one may be kept in part).
    /// The generators get new numbers; those of the graph are translated.
    /// -> the number of kept results.
    pub fn compact(&mut self, min_ratio: f64, max_bytes: usize) -> usize {
        // the tables of generators of the old store, which are not kept
        self.works.clear();
        self.faces = Default::default();
        self.twists = Default::default();
        // the values of the classes of the towers on simplices, their class numbers
        // and twisting cochains: their computations go through the reductions of the
        // stages below, so they are kept, unless they use more than half of max_bytes
        let class_bytes = {
            fn hm<K, V, H>(m: &HashMap<K, V, H>) -> usize {
                m.capacity() * (std::mem::size_of::<(K, V)>() + 1)
            }
            hm(&self.classes) + hm(&self.numbers) + hm(&self.cochains)
                + std::mem::size_of::<Term>() * self.cochains.values().map(|v| v.len()).sum::<usize>()
        };
        if class_bytes > max_bytes / 2 {
            self.classes = Default::default();
            self.numbers = Default::default();
            self.class_numbers = Default::default();
            self.class_faces = Vec::new();
            self.cochains = Default::default();
        }
        let old_classes = std::mem::take(&mut self.classes);
        let old_numbers = std::mem::take(&mut self.numbers);
        let old_cochains = std::mem::take(&mut self.cochains);
        self.coproducts = HashMap::new();
        self.zm_h = HashMap::new();
        self.export = Gens::new();
        // the morphisms kept, the best first
        let ratio = |c: &Cache| c.total_hits as f64 / c.len().max(1) as f64;
        let mut order: Vec<usize> = (0..self.caches.len())
            .filter(|&m| self.caches[m].len() > 0 && ratio(&self.caches[m]) >= min_ratio)
            .collect();
        order.sort_by(|&a, &b| ratio(&self.caches[b]).total_cmp(&ratio(&self.caches[a])));
        // The generators kept are marked first: those of the graph, of the
        // computation in progress, of the class tables and of the results kept;
        // then they are copied in their order into a new store, and the old one
        // gives back its memory as the copy goes, see `Gens::copy_live`.
        let old = std::mem::replace(&mut self.gens, Gens::new());
        let old_results = std::mem::replace(&mut self.results, Results::new());
        let old_caches = std::mem::take(&mut self.caches);
        assert!(old.len() >= 2 && old.words(0).0 == LOOP && old.words(0).1.is_empty()
                && old.words(1).0 == ALLP && old.words(1).1.is_empty(), "the first generators of a store");
        let mut live = Live::new(old.len());
        live.mark(&old, 0);
        live.mark(&old, 1);
        for node in self.gr.nodes.iter() {
            match node.op {
                Op::Tower(TOp::Class(_, ref values)) => {
                    for &x in values.keys() {
                        live.mark(&old, x);
                    }
                }
                Op::Contraction(_, x) | Op::LsLeftG(x) | Op::LsRightG(x) => live.mark(&old, x),
                _ => {}
            }
        }
        for space in self.gr.spaces.iter() {
            if let Space::Leaf { faces, bndr } = space {
                for f in faces.iter().flatten().flatten() {
                    live.mark(&old, f.1);
                }
                for b in bndr.iter().flatten() {
                    for t in b.iter() {
                        live.mark(&old, t.g);
                    }
                }
            }
        }
        let mut steps = vec![("the graph", live.gens, live.bytes())];
        // the combinations of a computation in progress, see `cmb_bounded`
        for root in self.roots.iter() {
            for t in root.iter() {
                live.mark(&old, t.g);
            }
        }
        steps.push(("the combinations in progress", live.gens, live.bytes()));
        // the tables of the classes, see above; the generator is the low half of the keys
        const LOW: u64 = 0xffff_ffff;
        let before_classes = (self.class_limit < usize::MAX).then(|| live.clone());
        for &k in old_classes.keys().chain(old_numbers.keys()) {
            live.mark(&old, (k & LOW) as Gen);
        }
        for v in old_cochains.values() {
            for t in v.iter() {
                live.mark(&old, t.g);
            }
        }
        // Inside a computation, they are left out if what is kept with them would
        // exceed `class_limit`, the bound: in the stage of pi_9(S^3), the generators
        // they alone kept grew by 4.7 GB in 28 min, and each compaction kept more.
        // Not before: to compute them again is long (twice the time of column 91 of
        // pi_8(S^3) for one time at a bound of 3 GB).
        let roots_bytes = self.roots_bytes();
        let (old_classes, old_numbers, old_cochains) = match before_classes {
            Some(before) if live.bytes() + roots_bytes > self.class_limit => {
                live = before;
                self.class_numbers = Default::default();
                self.class_faces = Vec::new();
                self.class_drops += 1;
                (Default::default(), Default::default(), Default::default())
            }
            _ => (old_classes, old_numbers, old_cochains),
        };
        steps.push(("the class tables", live.gens, live.bytes()));
        // the results kept, the best first, as long as max_bytes allows
        let mut keep: Vec<(usize, usize)> = Vec::new();
        let mut results_bytes = 0;
        'nodes: for m in order {
            let mut n = 0;
            for (x, found) in old_caches[m].entries(&old_results) {
                if n % 1024 == 0 && live.bytes() + results_bytes > max_bytes {
                    keep.push((m, n));
                    break 'nodes;
                }
                live.mark(&old, x);
                // a slot of the cache, which is at most 2/3 full
                results_bytes += 2 * std::mem::size_of::<Term>() * 2;
                match found {
                    Found::One(t) => live.mark(&old, t.g),
                    Found::Many(w) => {
                        results_bytes += std::mem::size_of::<Term>() * w.len();
                        for t in w {
                            live.mark(&old, t.g);
                        }
                    }
                }
                n += 1;
            }
            keep.push((m, n));
        }
        steps.push(("the results", live.gens, live.bytes() + results_bytes));
        // the copy, and the new numbers everywhere
        live.finish();
        self.gens.update_bases(&old);
        self.null_loop = self.gens.intern(LOOP, &[]);
        self.null_allp = self.gens.intern(ALLP, &[]);
        self.gens.copy_live(old, &live);
        let g = Arc::get_mut(&mut self.gr).expect("the graph is in use");
        for node in g.nodes.iter_mut() {
            let op = match node.op {
                Op::Tower(TOp::Class(n, ref values)) => {
                    let t: crate::towers::Table<Gen, i32> =
                        values.iter().map(|(&x, &c)| (live.get(x), c)).collect();
                    Some(Op::Tower(TOp::Class(n, Arc::new(t))))
                }
                Op::Contraction(sp, x) => Some(Op::Contraction(sp, live.get(x))),
                Op::LsLeftG(x) => Some(Op::LsLeftG(live.get(x))),
                Op::LsRightG(x) => Some(Op::LsRightG(live.get(x))),
                _ => None,
            };
            if let Some(op) = op {
                node.op = op;
            }
        }
        for space in g.spaces.iter_mut() {
            if let Space::Leaf { faces, bndr } = space {
                for f in faces.iter_mut().flatten().flatten() {
                    f.1 = live.get(f.1);
                }
                for b in bndr.iter_mut().flatten() {
                    for t in b.iter_mut() {
                        t.g = live.get(t.g);
                    }
                    normalize(b);
                }
            }
        }
        for root in self.roots.iter_mut() {
            for t in root.iter_mut() {
                t.g = live.get(t.g);
            }
        }
        for (k, c) in old_classes {
            self.classes.insert(k & !LOW | live.get((k & LOW) as Gen) as u64, c);
        }
        for (k, n) in old_numbers {
            self.numbers.insert(k & !LOW | live.get((k & LOW) as Gen) as u64, n);
        }
        for (class, v) in old_cochains {
            let mut w: Vec<Term> = v.iter().map(|t| Term { g: live.get(t.g), c: t.c }).collect();
            normalize(&mut w);
            self.cochains.insert(class, Arc::new(w));
        }
        // the kept results
        let mut caches: Vec<Cache> = old_caches.iter().map(|c| {
            let mut new = Cache::new();
            new.off = c.off;
            new
        }).collect();
        let mut v: Vec<Term> = Vec::new();
        let mut kept = 0;
        for (m, n) in keep {
            let (c, new) = (&old_caches[m], &mut caches[m]);
            for (x, found) in c.entries(&old_results).take(n) {
                v.clear();
                match found {
                    Found::One(t) => v.push(Term { g: live.get(t.g), c: t.c }),
                    Found::Many(w) => v.extend(w.iter().map(|t| Term { g: live.get(t.g), c: t.c })),
                }
                normalize(&mut v);
                new.put(live.get(x), &v, &mut self.results);
                kept += 1;
            }
            (new.hits, new.misses, new.total_hits) = (c.hits, c.misses, c.total_hits);
        }
        self.caches = caches;
        self.compact_steps = steps;
        drop((old_results, old_caches));
        crate::store::trim_memory();
        kept
    }

    /// results, generators, bytes of these, bytes of everything
    pub fn statistics(&self) -> [u64; 4] {
        let bytes = self.caches.iter().map(|c| c.bytes()).sum::<usize>()
            + self.results.bytes() + self.gens.bytes();
        [
            self.caches.iter().map(|c| c.len() as u64).sum(),
            self.gens.len() as u64,
            bytes as u64,
            (bytes + self.other_bytes()) as u64,
        ]
    }

    /// The memory of the tables other than the caches, the results and the
    /// generators, about.
    fn other_bytes(&self) -> usize {
        fn hm<K, V, H>(m: &HashMap<K, V, H>) -> usize {
            m.capacity() * (std::mem::size_of::<(K, V)>() + 1)
        }
        hm(&self.faces) + hm(&self.twists) + hm(&self.classes) + hm(&self.numbers)
            + hm(&self.class_numbers) + 4 * self.class_numbers.keys().map(|k| k.len()).sum::<usize>()
            + 4 * self.class_faces.iter().map(|k| k.len()).sum::<usize>()
            + hm(&self.cochains)
            + std::mem::size_of::<Term>() * self.cochains.values().map(|v| v.len()).sum::<usize>()
            + hm(&self.coproducts)
            + 12 * self.coproducts.values().map(|v| v.as_ref().map_or(0, |t| t.len())).sum::<usize>()
            + hm(&self.zm_h) + 12 * self.zm_h.values().map(|v| v.len()).sum::<usize>()
            + self.works.iter().map(|w| w.gens.bytes() + w.export.bytes()
                + w.caches.iter().map(|c| c.bytes()).sum::<usize>() + w.results.bytes()
                + w.other_bytes()).sum::<usize>()
            + self.vecs.iter().map(|v| v.capacity() * 8).sum::<usize>()
            + self.words.iter().map(|v| v.capacity() * 4).sum::<usize>()
    }

    /// results stored for each node
    pub fn per_node(&self) -> String {
        let n = self.coproducts.values().filter(|x| x.is_some()).count();
        eprintln!("letters with a multiplicative coproduct: {n} of {}", self.coproducts.len());
        self.gr.nodes.iter().zip(&self.caches).enumerate()
            .filter(|(_, (_, c))| c.len() > 0 || std::env::var_os("KENZO_NATIVE_GRAPH").is_some())
            .map(|(i, (n, c))| format!("{i} {:?}{} {}\n", n.op, if n.region { " region" } else { "" }, c.len()))
.collect()
    }

    // ---------------------------------------------------------------- faces

    /// A-FACE4
    #[inline]
    pub(crate) fn aface(&mut self, sp: Sp, i: u32, dmns: u32, (d, g): Absm) -> Absm {
        match face(i, d) {
            (d2, None) => (d2, g),
            (d2, Some(i2)) => {
                let (d3, g3) = self.face(sp, i2, dmns - d.count_ones(), g);
                (mul(d2, d3), g3)
            }
        }
    }

    pub fn face(&mut self, sp: Sp, i: u32, dmns: u32, g: Gen) -> Absm {
        match self.gr.spaces[sp] {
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
            Space::Tower(_) => self.tower_face(sp, i, dmns, g),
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
    pub(crate) fn crpr(&mut self, (d1, g1): Absm, (d2, g2): Absm) -> Absm {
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

    pub(crate) fn take(&mut self) -> Vec<Term> {
        let mut v = self.vecs.pop().unwrap_or_default();
        v.clear();
        v
    }
    pub(crate) fn give(&mut self, v: Vec<Term>) {
        if v.capacity() < 1 << 16 && self.vecs.len() < 4096 {
            self.vecs.push(v);
        }
    }

    /// `c` times the image of `g`, normalized
    pub(crate) fn image(&mut self, m: Mr, deg: u32, g: Gen, c: i32) -> Vec<Term> {
        let mut v = self.take();
        self.gen(m, deg, g, c, &mut v);
        normalize(&mut v);
        v
    }

    /// Adds to `out` the image of the combination `v`, multiplied by `c`.
    pub fn cmb(&mut self, m: Mr, deg: u32, v: &[Term], c: i32, out: &mut Vec<Term>) {
        if self.threads > 1 && !self.is_work && !self.gr.towers {
            let word = matches!(self.gr.nodes[m].op, Op::WordDffr(_));
            if !self.ready && self.gr.nodes[m].deep && (v.len() > 1 || word) && !self.composed(m) {
                self.ready = true;
                self.prepare(m, deg, v.iter().map(|t| t.g).collect());
                self.cmb_serial(m, deg, v, c, out);
                self.ready = false;
                return;
            }
            if v.len() > 5000 && matches!(self.gr.nodes[m].op, Op::CobarHrznDffr(_)) {
                return self.parallel(m, deg, v, |k, _, w, r| {
                    out.extend(r.iter().map(|t| Term { g: k.gens.copy(w, t.g), c: mul_c(t.c, c) }))
                });
            }
        }
        if self.threads > 1 && !self.is_work && self.gr.towers && v.len() > 1 {
            self.prepare_towers(m, deg, v);
        }
        self.cmb_serial(m, deg, v, c, out)
    }

    /// For these ones, CMB calls itself with the whole combinations.
    fn composed(&self, m: Mr) -> bool {
        !self.gr.nodes[m].store
            && matches!(self.gr.nodes[m].op, Op::Cmps(..) | Op::Sum(_) | Op::Sigma(..)
                | Op::Geometric(_) | Op::SigmaLeft(..))
    }

    /// Adds to `out` the image of the combination `v`, multiplied by `c`.
    fn cmb_serial(&mut self, m: Mr, deg: u32, v: &[Term], c: i32, out: &mut Vec<Term>) {
        match self.gr.nodes[m].op {
            Op::Zero => {}
            Op::Idnt => out.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) })),
            Op::Cmps(f, h) if !self.gr.nodes[m].store => {
                let mut w = self.take();
                self.cmb(h, deg, v, 1, &mut w);
                normalize(&mut w);
                if !w.is_empty() {
                    let d = self.target_degree(h, deg);
                    self.cmb(f, d, &w, c, out);
                }
                self.give(w);
            }
            Op::Sum(ref l) if !self.gr.nodes[m].store => {
                for (s, f) in l.clone() {
                    self.cmb(f, deg, v, mul_c(s, c), out);
                }
            }
            Op::Geometric(f) if !self.gr.nodes[m].store => {
                let mut w = self.take();
                w.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) }));
                self.geometric(f, deg, w, out);
            }
            Op::SigmaLeft(h, p, start) if !self.gr.nodes[m].store => {
                let mut w = self.take();
                self.cmb(start, deg, v, c, &mut w);
                self.sigma_left(h, p, deg, w, out);
            }
            Op::Sigma(h, p) if !self.gr.nodes[m].store => {
                let mut w = self.take();
                w.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) }));
                self.sigma(h, p, deg, w, out);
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
    pub(crate) fn gen(&mut self, m: Mr, deg: u32, g: Gen, c: i32, out: &mut Vec<Term>) {
        if !self.gr.nodes[m].store {
            return self.compute(m, deg, g, c, out);
        }
        if !self.caches[m].off {
            match self.caches[m].get(g, &self.results) {
                Some(Found::One(t)) => {
                    self.caches[m].hits += 1;
                    self.caches[m].total_hits += 1;
                    return out.push(Term { g: t.g, c: mul_c(t.c, c) });
                }
                Some(Found::Many(v)) => {
                    self.caches[m].hits += 1;
                    self.caches[m].total_hits += 1;
                    return out.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) }));
                }
                None => {}
            }
        }
        let mut v = self.take();
        if self.gr.nodes[m].region && !self.is_work {
            self.region(m, deg, g, &mut v);
        } else {
            self.compute(m, deg, g, 1, &mut v);
        }
        normalize(&mut v);
        if !self.caches[m].off {
            self.caches[m].put(g, &v, &mut self.results);
            self.stored(m);
        }
        out.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) }));
        self.give(v);
    }

    /// See `kz_bound`.
    pub fn set_bound(&mut self, limit: usize, min_ratio: f64, keep: usize, every: u64) {
        self.bound = limit;
        self.bound_ratio = min_ratio;
        self.bound_keep = keep;
        self.bound_every = every.max(1);
        self.bound_floor = 0;
        self.flush_terms = std::env::var("KENZO_NATIVE_FLUSH_TERMS").ok().and_then(|s| s.parse().ok())
            .unwrap_or(limit / 256);
        self.memo_limit = if limit > 0 { limit / 8 } else { usize::MAX };
    }

    /// Whether `cmb_bounded` is used for the computations asked for by Lisp.
    pub fn bounded(&self) -> bool {
        self.bound > 0 && self.gr.towers && !self.is_work
    }

    /// The image of `v` by `m`, multiplied by `c`, as `cmb`, in bounded memory.
    /// A boundary of a Whitehead tower is a deep composition: the morphisms
    /// built by the perturbation lemma apply the series of perturbations to
    /// combinations of millions of generators, one generator at a time.  The
    /// sums, the compositions and the series of the top of the graph are
    /// evaluated here, with their combinations in `self.roots` (and the
    /// generator whose result is being computed, which is the key of its cache),
    /// so that the computation holds no generator anywhere else between two
    /// generators given to `gen`: there the core is compacted when its memory
    /// exceeds `self.bound`, and the generators get new numbers, those of
    /// `self.roots` too.  The other morphisms are computed by `gen` as usual.
    pub fn cmb_bounded(&mut self, m: Mr, deg: u32, v: Vec<Term>, c: i32) -> Vec<Term> {
        let base = self.roots.len();
        let vin = self.push_root(v, (m, deg, "input"));
        let out = self.new_root((m, deg, "output"));
        self.bcmb(m, deg, vin, c, out);
        let r = std::mem::take(&mut self.roots[out]);
        self.roots.truncate(base);
        self.root_tags.truncate(base);
        r
    }

    fn push_root(&mut self, v: Vec<Term>, tag: (Mr, u32, &'static str)) -> usize {
        self.roots.push(v);
        self.root_tags.push(tag);
        self.roots.len() - 1
    }

    fn new_root(&mut self, tag: (Mr, u32, &'static str)) -> usize {
        let v = self.take();
        self.push_root(v, tag)
    }

    fn pop_root(&mut self, k: usize) {
        assert_eq!(k + 1, self.roots.len(), "the combinations of cmb_bounded");
        let v = self.roots.pop().unwrap();
        self.root_tags.pop();
        self.give(v);
    }

    /// roots[dst] += c roots[src]
    fn add_root(&mut self, dst: usize, src: usize, c: i32) {
        assert_ne!(dst, src);
        let (a, b) = if dst < src {
            let (x, y) = self.roots.split_at_mut(src);
            (&mut x[dst], &y[0])
        } else {
            let (x, y) = self.roots.split_at_mut(dst);
            (&mut y[0], &x[src])
        };
        a.extend(b.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) }));
    }

    /// The morphisms which `cmb_bounded` evaluates itself on the generators:
    /// those which apply other morphisms, but for the tower operations other
    /// than the blocks.  Each stage of a tower is a tensor product, and its
    /// differential is the sum of the tensor product of the differentials and
    /// of a perturbation: the long computations are deep inside.
    fn composite(&self, m: Mr) -> bool {
        !self.gr.nodes[m].region
            && matches!(self.gr.nodes[m].op, Op::Cmps(..) | Op::Sum(_) | Op::Sigma(..)
                | Op::Geometric(_) | Op::SigmaLeft(..) | Op::TnsrDffr(..) | Op::Tnsr(..)
                | Op::Tower(TOp::Blocks(..)))
    }

    /// roots[out] += c m(roots[vin]), see `cmb_serial`.
    fn bcmb(&mut self, m: Mr, deg: u32, vin: usize, c: i32, out: usize) {
        if self.gr.nodes[m].store || !self.composed(m) || self.gr.nodes[m].region {
            return self.bterms(m, deg, vin, c, out);
        }
        match self.gr.nodes[m].op {
            Op::Sum(ref l) => {
                for (s, f) in l.clone() {
                    self.bcmb(f, deg, vin, mul_c(s, c), out);
                }
            }
            Op::Cmps(f, h) => {
                let w = self.new_root((h, deg, "inner image of a composition"));
                let d = self.target_degree(h, deg);
                self.flushable.push((w, f, d, c, out));
                self.bcmb(h, deg, vin, 1, w);
                self.flushable.pop();
                normalize(&mut self.roots[w]);
                if !self.roots[w].is_empty() {
                    self.bcmb(f, d, w, c, out);
                }
                self.pop_root(w);
            }
            Op::Sigma(h, p) => {
                let v = self.new_root((m, deg, "series"));
                self.add_root(v, vin, c);
                self.bsigma(h, p, deg, v, out);
                self.pop_root(v);
            }
            Op::Geometric(f) => {
                let v = self.new_root((m, deg, "series"));
                self.add_root(v, vin, c);
                self.bgeometric(f, deg, v, out);
                self.pop_root(v);
            }
            Op::SigmaLeft(h, p, start) => {
                let w = self.new_root((m, deg, "series"));
                self.bcmb(start, deg, vin, c, w);
                self.bsigma_left(h, p, deg, w, out);
                self.pop_root(w);
            }
            _ => unreachable!(),
        }
    }

    /// roots[out] += c m(roots[vin]), one generator at a time.  What
    /// `prepare_towers` computes in advance is done for a few thousand
    /// generators at a time, just before them: on a whole combination of
    /// millions of generators it would run long, and make many generators,
    /// without a compaction.
    fn bterms(&mut self, m: Mr, deg: u32, vin: usize, c: i32, out: usize) {
        let chunk = self.bound_chunk;
        let prepare = self.threads > 1 && self.roots[vin].len() > 1;
        let mut prepared = 0;
        let (mut i, mut limit) = (0, 1 << 20);
        while i < self.roots[vin].len() {
            if prepare && i == prepared {
                prepared = (i + chunk).min(self.roots[vin].len());
                let v = self.roots[vin][i..prepared].to_vec();
                self.prepare_towers(m, deg, &v);
            }
            let t = self.roots[vin][i];
            self.bgen(m, deg, t.g, mul_c(t.c, c), out);
            i += 1;
            if self.roots[out].len() > limit {
                normalize(&mut self.roots[out]);
                limit = (2 * self.roots[out].len()).max(1 << 20);
            }
            self.safe_point();
            self.flush_check();
        }
    }

    /// Between two generators of `bterms`.  The inner image of a composition
    /// f o h being computed, which a whole combination of millions of terms may
    /// make huge (in the stage of pi_9(S^3), the image of 60M terms by a tensor
    /// product in the perturbation of a series: more than 16 GB), is given to
    /// f at once if it has more than `flush_terms` terms, even when normalized
    /// to half of them, and cleared: the image of the composition is the same,
    /// as f is linear.  The deepest first, for its image goes to the one above.
    /// While one is given to f, it and those below it are left out, so that
    /// only an inner image being made, and not read, is given.
    fn flush_check(&mut self) {
        if self.flush_terms == 0 {
            return;
        }
        let mut k = self.flushable.len();
        while k > 0 {
            k -= 1;
            let (w, f, d, c, out) = self.flushable[k];
            if self.roots[w].len() <= self.flush_terms {
                continue;
            }
            normalize(&mut self.roots[w]);
            if self.roots[w].len() <= self.flush_terms / 2 {
                continue;
            }
            let start = std::time::Instant::now();
            let n = self.roots[w].len();
            let hidden = self.flushable.split_off(k);
            self.bcmb(f, d, w, c, out);
            self.roots[w].clear();
            assert_eq!(self.flushable.len(), k, "the inner images of cmb_bounded");
            self.flushable.extend(hidden);
            self.flushes += 1;
            if self.bound_verbose > 1 || (self.bound_verbose > 0 && self.bound >= 1 << 30) {
                let (m, dg, _) = self.root_tags[w];
                eprintln!(";; The native core gave {} terms of an inner image (of morphism {} in degree {}) \
                           to morphism {} at once, in {:.0} s: {} so far.",
                          n, m, dg, f, start.elapsed().as_secs_f64(), self.flushes);
            }
        }
    }

    /// roots[out] += c m(g), see `gen`.
    fn bgen(&mut self, m: Mr, deg: u32, g: Gen, c: i32, out: usize) {
        if !self.composite(m) {
            let mut o = std::mem::take(&mut self.roots[out]);
            self.gen(m, deg, g, c, &mut o);
            self.roots[out] = o;
            return;
        }
        if self.gr.nodes[m].store && !self.caches[m].off {
            match self.caches[m].get(g, &self.results) {
                Some(Found::One(t)) => {
                    self.caches[m].hits += 1;
                    self.caches[m].total_hits += 1;
                    return self.roots[out].push(Term { g: t.g, c: mul_c(t.c, c) });
                }
                Some(Found::Many(v)) => {
                    self.caches[m].hits += 1;
                    self.caches[m].total_hits += 1;
                    return self.roots[out].extend(v.iter().map(|t| Term { g: t.g, c: mul_c(t.c, c) }));
                }
                None => {}
            }
        }
        // g in a combination, for it may get a new number
        let key = self.new_root((m, deg, "generator"));
        self.roots[key].push(Term { g, c: 1 });
        let r = self.new_root((m, deg, "image of the generator"));
        self.bcompute(m, deg, key, r);
        normalize(&mut self.roots[r]);
        if self.gr.nodes[m].store && !self.caches[m].off {
            let g = self.roots[key][0].g;
            let v = std::mem::take(&mut self.roots[r]);
            self.caches[m].put(g, &v, &mut self.results);
            self.stored(m);
            self.roots[r] = v;
        }
        self.add_root(out, r, c);
        self.pop_root(r);
        self.pop_root(key);
    }

    /// roots[r] += m(roots[key][0].g), for a composite m, see `compute`.
    fn bcompute(&mut self, m: Mr, deg: u32, key: usize, r: usize) {
        match self.gr.nodes[m].op {
            Op::Sum(ref l) => {
                for (s, f) in l.clone() {
                    let g = self.roots[key][0].g;
                    self.bgen(f, deg, g, s, r);
                }
            }
            Op::Cmps(f, h) => {
                let v = self.new_root((h, deg, "inner image of a composition"));
                let g = self.roots[key][0].g;
                let d = self.target_degree(h, deg);
                self.flushable.push((v, f, d, 1, r));
                self.bgen(h, deg, g, 1, v);
                self.flushable.pop();
                normalize(&mut self.roots[v]);
                if !self.roots[v].is_empty() {
                    self.bcmb(f, d, v, 1, r);
                }
                self.pop_root(v);
            }
            Op::Sigma(h, p) => {
                let v = self.new_root((m, deg, "series"));
                let g = self.roots[key][0].g;
                self.roots[v].push(Term { g, c: 1 });
                self.bsigma(h, p, deg, v, r);
                self.pop_root(v);
            }
            Op::Geometric(f) => {
                let v = self.new_root((m, deg, "series"));
                let g = self.roots[key][0].g;
                self.roots[v].push(Term { g, c: 1 });
                self.bgeometric(f, deg, v, r);
                self.pop_root(v);
            }
            Op::SigmaLeft(h, p, start) => {
                let v = self.new_root((m, deg, "series"));
                let g = self.roots[key][0].g;
                self.bgen(start, deg, g, 1, v);
                self.bsigma_left(h, p, deg, v, r);
                self.pop_root(v);
            }
            Op::TnsrDffr(d1, d2) => {
                let w = self.gens.get(TNPR, self.roots[key][0].g);
                let (p, a, q) = (w[0], w[1], w[2]);
                if p > 0 {
                    let v = self.new_root((d1, p, "first factor"));
                    self.bgen(d1, p, a, 1, v);
                    normalize(&mut self.roots[v]);
                    let b = self.gens.get(TNPR, self.roots[key][0].g)[3];
                    for i in 0..self.roots[v].len() {
                        let t = self.roots[v][i];
                        let g = self.gens.intern(TNPR, &[p - 1, t.g, q, b]);
                        self.roots[r].push(Term { g, c: t.c });
                    }
                    self.pop_root(v);
                }
                if q > 0 {
                    let b = self.gens.get(TNPR, self.roots[key][0].g)[3];
                    let v = self.new_root((d2, q, "second factor"));
                    self.bgen(d2, q, b, sign(p), v);
                    normalize(&mut self.roots[v]);
                    let a = self.gens.get(TNPR, self.roots[key][0].g)[1];
                    for i in 0..self.roots[v].len() {
                        let t = self.roots[v][i];
                        let g = self.gens.intern(TNPR, &[p, a, q - 1, t.g]);
                        self.roots[r].push(Term { g, c: t.c });
                    }
                    self.pop_root(v);
                }
            }
            Op::Tnsr(f1, f2, odd) => {
                let w = self.gens.get(TNPR, self.roots[key][0].g);
                let (p, a, q) = (w[0], w[1], w[2]);
                let v1 = self.new_root((f1, p, "first factor"));
                self.bgen(f1, p, a, 1, v1);
                normalize(&mut self.roots[v1]);
                if !self.roots[v1].is_empty() {
                    let b = self.gens.get(TNPR, self.roots[key][0].g)[3];
                    let v2 = self.new_root((f2, q, "second factor"));
                    self.bgen(f2, q, b, if odd { sign(p) } else { 1 }, v2);
                    normalize(&mut self.roots[v2]);
                    let (e1, e2) = (self.target_degree(f1, p), self.target_degree(f2, q));
                    for i in 0..self.roots[v1].len() {
                        let t1 = self.roots[v1][i];
                        for j in 0..self.roots[v2].len() {
                            let t2 = self.roots[v2][j];
                            let g = self.gens.intern(TNPR, &[e1, t1.g, e2, t2.g]);
                            self.roots[r].push(Term { g, c: mul_c(t1.c, t2.c) });
                        }
                    }
                    self.pop_root(v2);
                }
                self.pop_root(v1);
            }
            Op::Tower(TOp::Blocks(ref l, _)) => {
                let l = l.clone();
                let part = if l[0].0 == 0 { 0 } else { self.gens.get(TAGGED, self.roots[key][0].g)[0] };
                for &(from, to, s, f) in l.iter().filter(|b| b.0 == part) {
                    debug_assert!(from == part);
                    let g = self.roots[key][0].g;
                    let (x, d) = if part == 0 {
                        (g, deg)
                    } else {
                        let w = self.gens.get(TAGGED, g);
                        (w[1], if w[0] == 2 { deg + 1 } else { deg })
                    };
                    let v = self.new_root((f, d, "block"));
                    self.bgen(f, d, x, s, v);
                    normalize(&mut self.roots[v]);
                    for i in 0..self.roots[v].len() {
                        let t = self.roots[v][i];
                        let g = if to == 0 { t.g } else { self.gens.intern(TAGGED, &[to, t.g]) };
                        self.roots[r].push(Term { g, c: t.c });
                    }
                    self.pop_root(v);
                }
            }
            _ => unreachable!(),
        }
    }

    /// roots[out] += the sum of the (- h p)^i applied to roots[v], which is used up, see `sigma`.
    fn bsigma(&mut self, h: Mr, p: Mr, deg: u32, v: usize, out: usize) {
        normalize(&mut self.roots[v]);
        while !self.roots[v].is_empty() {
            self.add_root(out, v, 1);
            let w = self.new_root((p, deg, "perturbation of the series"));
            self.bcmb(p, deg, v, -1, w);
            normalize(&mut self.roots[w]);
            self.roots[v].clear();
            if !self.roots[w].is_empty() {
                self.bcmb(h, deg - 1, w, 1, v);
                normalize(&mut self.roots[v]);
            }
            self.pop_root(w);
        }
    }

    /// roots[out] += the sum of the (- f)^i applied to roots[v], which is used up, see `geometric`.
    fn bgeometric(&mut self, f: Mr, deg: u32, v: usize, out: usize) {
        normalize(&mut self.roots[v]);
        while !self.roots[v].is_empty() {
            self.add_root(out, v, 1);
            let w = self.new_root((f, deg, "next term of the series"));
            self.bcmb(f, deg, v, -1, w);
            normalize(&mut self.roots[w]);
            self.roots.swap(v, w);
            self.pop_root(w);
        }
    }

    /// roots[out] += the sum of the (- p h)^i applied to roots[w], of degree deg - 1,
    /// which is used up, see `sigma_left`.
    fn bsigma_left(&mut self, h: Mr, p: Mr, deg: u32, w: usize, out: usize) {
        normalize(&mut self.roots[w]);
        while !self.roots[w].is_empty() {
            self.add_root(out, w, 1);
            let v = self.new_root((h, deg - 1, "homotopy of the series"));
            self.bcmb(h, deg - 1, w, -1, v);
            normalize(&mut self.roots[v]);
            self.roots[w].clear();
            if !self.roots[v].is_empty() {
                self.bcmb(p, deg, v, 1, w);
                normalize(&mut self.roots[w]);
            }
            self.pop_root(v);
        }
    }

    /// Between two generators of `cmb_bounded`: the core is compacted if its
    /// memory exceeds the bound.  The tables other than the caches, the results
    /// and the generators are measured once in 64 checks.
    fn safe_point(&mut self) {
        self.ticks += 1;
        if self.bound == 0 || self.ticks % self.bound_every != 0 {
            return;
        }
        if self.ticks % (64 * self.bound_every) == 0 {
            self.other_cache = self.other_bytes();
        }
        // the combinations in progress too: in the stage of pi_9(S^3) they held three copies of
        // 60M terms, and more before a normalization, and were most of the memory not counted
        let parts = [self.gens.bytes(), self.results.bytes(),
                     self.caches.iter().map(|c| c.bytes()).sum::<usize>(), self.other_cache, self.roots_bytes()];
        let bytes: usize = parts.iter().sum();
        // The next growth of the index of the store, once near, against a hard limit only, 3/2 of
        // the bound: a compaction does not make it smaller if the generators kept fill the index
        // as much (in the stage of pi_9(S^3), 402M generators kept in an index of 2^30 slots, whose
        // growth took 8 GB: counted with the rest, it made the compactions follow each other).
        // After a compaction it is 0, see `Gens::reserve_index`.
        let reserve = self.gens.growth_reserve();
        if self.bound_verbose > 0
            && self.bound_report.is_none_or(|t| t.elapsed() >= std::time::Duration::from_secs(600)) {
            self.bound_report = Some(std::time::Instant::now());
            const GB: f64 = (1u64 << 30) as f64;
            eprintln!(";; The native core uses {:.1} GB inside a boundary (generators {:.1}, results {:.1}, \
                       caches {:.1}, tables {:.1}, combinations in progress {:.1} GB: {} terms), \
                       {:.1} GB more for the growth of the index; rss {:.1} GB; \
                       {} inner images given at once, class tables left out {} times.",
                      bytes as f64 / GB, parts[0] as f64 / GB, parts[1] as f64 / GB, parts[2] as f64 / GB,
                      parts[3] as f64 / GB, parts[4] as f64 / GB,
                      self.roots.iter().map(|r| r.len()).sum::<usize>(), reserve as f64 / GB,
                      crate::store::rss() as f64 / GB,
                      self.flushes, self.class_drops);
            self.report_largest();
        }
        if bytes <= self.bound.max(self.bound_floor) && (reserve == 0 || bytes + reserve <= self.bound + self.bound / 2) {
            return;
        }
        let start = std::time::Instant::now();
        self.class_limit = self.bound;
        let kept = self.compact(self.bound_ratio, self.bound_keep);
        self.class_limit = usize::MAX;
        self.other_cache = self.other_bytes();
        self.inner_compactions += 1;
        // the next compaction half the bound above what was kept, but at 5/4 of the bound at
        // most (a compaction needs a quarter more for a while), unless that is too close
        // with the tables: without them, the floor could be under the memory right after the
        // compaction, and the next check compacted again (in the stage of pi_9(S^3), with 2.3 GB of
        // class tables, compactions of 270 s followed each other every 256 generators)
        let after = self.statistics()[3] as usize + self.roots_bytes() + self.other_cache;
        self.bound_floor = (after + self.bound / 2).min((after + self.bound / 8).max(self.bound + self.bound / 4));
        if self.bound >= 1 << 30 {
            let live: usize = self.roots.iter().map(|r| r.len()).sum();
            eprintln!(";; The native core used {:.1} GB inside a boundary: compacted to {:.1} GB, \
                       {} results kept, {} terms in progress, {} class values kept, in {:.0} s.",
                      bytes as f64 / (1u64 << 30) as f64, after as f64 / (1u64 << 30) as f64,
                      kept, live, self.classes.len(), start.elapsed().as_secs_f64());
        }
        if self.bound_verbose > 0 {
            self.report_roots();
        }
    }

    /// The memory of the combinations in progress of `cmb_bounded`.
    fn roots_bytes(&self) -> usize {
        self.roots.iter().map(|r| r.capacity()).sum::<usize>() * std::mem::size_of::<Term>()
    }

    /// The report of KENZO_NATIVE_BOUND_VERBOSE after a compaction: what each
    /// step kept, and the largest combinations in progress.
    fn report_roots(&self) {
        self.report_steps();
        self.report_largest();
    }

    fn report_steps(&self) {
        const GB: f64 = (1u64 << 30) as f64;
        let mut prev = (0, 0);
        let steps: Vec<String> = self.compact_steps.iter().map(|&(s, n, b)| {
            let r = format!("{} +{:.2} GB, +{} generators", s, (b - prev.1.min(b)) as f64 / GB, n - prev.0.min(n));
            prev = (n, b);
            r
        }).collect();
        eprintln!(";;   kept: {}; cochains {} terms.", steps.join("; "),
                  self.cochains.values().map(|v| v.len()).sum::<usize>());
    }

    /// The largest combinations in progress, with what they are for.
    fn report_largest(&self) {
        let name = |m: Mr| -> &'static str {
            match self.gr.nodes[m].op {
                Op::Sum(_) => "sum", Op::Cmps(..) => "composition", Op::Sigma(..) => "sigma",
                Op::Geometric(_) => "geometric", Op::SigmaLeft(..) => "sigma-left",
                Op::TnsrDffr(..) => "tensor differential", Op::Tnsr(..) => "tensor product",
                Op::Tower(TOp::Blocks(..)) => "blocks", Op::Tower(_) => "tower", Op::Zero => "zero",
                Op::Idnt => "identity", _ => "other",
            }
        };
        let line = |i: usize| {
            let (m, d, what) = self.root_tags[i];
            format!("#{} {} terms, {} of {} {} in degree {}", i, self.roots[i].len(), what, name(m), m, d)
        };
        let mut order: Vec<usize> = (0..self.roots.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(self.roots[i].len()));
        eprintln!(";;   {} combinations; the largest: {}.", self.roots.len(),
                  order.iter().take(6).map(|&i| line(i)).collect::<Vec<_>>().join("; "));
        if self.bound_verbose > 1 {
            for i in 0..self.roots.len() {
                eprintln!(";;     {}", line(i));
            }
        }
    }

    /// After a result of `m` is stored by `gen`.  In the main core of the
    /// towers, the storing stops for a morphism whose results are seldom asked
    /// for again, as those of a term of a sum whose results are stored: in the
    /// stage of pi_9(S^3), they were most of the memory.  The decision is made
    /// on windows of 2^16, 2^17... stored results; the regions, which are
    /// expensive and prepared by several threads, are not concerned.
    fn stored(&mut self, m: Mr) {
        if self.is_work || !self.adaptive || !self.gr.towers || self.gr.nodes[m].region {
            return;
        }
        let (first, ratio) = (self.window, self.ratio);
        let c = &mut self.caches[m];
        c.misses += 1;
        if c.misses >= first && c.misses.is_power_of_two() {
            // the stored results of this window: all of them for the first one,
            // the last half of them afterwards
            let window = if c.misses == first { c.misses } else { c.misses / 2 };
            if ratio * c.hits < window {
                if self.store_log {
                    eprintln!("@store stop node {m} {:?}: {} asked again of {window} stored, {} in all",
                              self.gr.nodes[m].op, c.hits, c.misses);
                }
                c.stop();
            } else {
                c.hits = 0;
            }
        }
    }

    /// Adds to `out` the sum of the (- h p)^i, applied to the normalized `v`.
    fn sigma(&mut self, h: Mr, p: Mr, deg: u32, mut v: Vec<Term>, out: &mut Vec<Term>) {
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

    /// Adds to `out` the sum of the (- f)^i, applied to the normalized `v`.
    fn geometric(&mut self, f: Mr, deg: u32, mut v: Vec<Term>, out: &mut Vec<Term>) {
        while !v.is_empty() {
            out.extend_from_slice(&v);
            let mut w = self.take();
            self.cmb(f, deg, &v, -1, &mut w);
            normalize(&mut w);
            self.give(std::mem::replace(&mut v, w));
        }
        self.give(v);
    }

    /// Adds to `out` the sum of the (- p h)^i, applied to `w`, of degree deg - 1.
    fn sigma_left(&mut self, h: Mr, p: Mr, deg: u32, mut w: Vec<Term>, out: &mut Vec<Term>) {
        normalize(&mut w);
        while !w.is_empty() {
            out.extend_from_slice(&w);
            let mut v = self.take();
            self.cmb(h, deg - 1, &w, -1, &mut v);
            normalize(&mut v);
            w.clear();
            if !v.is_empty() {
                self.cmb(p, deg, &v, 1, &mut w);
                normalize(&mut w);
            }
            self.give(v);
        }
        self.give(w);
    }

    fn target_degree(&self, m: Mr, deg: u32) -> u32 {
        (deg as i32 + self.degree(m)) as u32
    }

    fn degree(&self, m: Mr) -> i32 {
        match self.gr.nodes[m].op {
            Op::Tower(ref t) => t.degree(),
            Op::Cmps(f, h) => self.degree(f) + self.degree(h),
            Op::Sum(ref l) => l.iter().map(|&(_, f)| self.degree(f)).next().unwrap_or(0),
            Op::Bndr(_) | Op::DtauD(..) | Op::TnsrDffr(..) | Op::CobarVrtcDffr(_)
            | Op::CobarHrznDffr(_) | Op::LsHatLeftPrtr(_) => -1,
            Op::EzHmtp(_) | Op::Contraction(..) | Op::CobarHmtp(..) | Op::LsLeftH => 1,
            Op::Tnsr(f, h, _) => self.degree(f) + self.degree(h),
            Op::CobarHrznMrph(..) | Op::SigmaLeft(..) | Op::WordDffr(_) | Op::LetterProj(_) => -1,
            Op::LetterDffr(..) => -2,
            Op::LsProj(f) => self.degree(f),
            Op::LsHProj(f, _) => self.degree(f) + 1,
            _ => 0, // the degree of a zero morphism does not matter
        }
    }

    fn compute(&mut self, m: Mr, deg: u32, g: Gen, c: i32, out: &mut Vec<Term>) {
        match self.gr.nodes[m].op {
            Op::Tower(ref t) => {
                let t = t.clone();
                self.tower(m, &t, deg, g, c, out)
            }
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
                let mut v = self.take();
                v.push(Term { g, c });
                self.sigma(h, p, deg, v, out);
            }
            Op::Geometric(f) => {
                let mut v = self.take();
                v.push(Term { g, c });
                self.geometric(f, deg, v, out);
            }
            Op::SigmaLeft(h, p, start) => {
                let v = self.image(start, deg, g, c);
                self.sigma_left(h, p, deg, v, out);
            }
            Op::Split(sp) => {
                let mut v = self.take_words();
                self.reduced_diagonal(sp, deg, g, &mut v);
                for p in v.chunks_exact(4) {
                    let g = self.gens.intern(ALLP, p);
                    out.push(Term { g, c });
                }
                self.words.push(v);
            }
            Op::AwProj => {
                let w = self.gens.get(CRPR, g);
                if w[2] == 0 {
                    out.push(Term { g: w[3], c });
                }
            }
            Op::LsProj(f) => {
                let w = self.gens.get(TNPR, g);
                if w[0] == 0 {
                    self.gen(f, w[2], w[3], c, out);
                }
            }
            Op::LsHProj(f, odd) => {
                let w = self.gens.get(TNPR, g);
                if w[0] == 0 {
                    return;
                }
                let v = self.image(f, w[2], w[3], if odd { c * sign(w[0]) } else { c });
                if !v.is_empty() {
                    let q = self.target_degree(f, w[2]);
                    let l = self.gens.get(ALLP, w[1]);
                    let (l, last) = l.split_at(l.len() - 2);
                    let a = self.gens.intern(ALLP, l);
                    for t in &v {
                        let b = self.gens.intern(TNPR, &[last[0] + 1, last[1], q, t.g]);
                        let g = self.gens.intern(TNPR, &[w[0] - last[0], a, q + last[0] + 1, b]);
                        out.push(Term { g, c: t.c });
                    }
                }
                self.give(v);
            }
            Op::CobarHrznMrph(f, q) => {
                let l = self.gens.get(ALLP, g);
                let n = l.len() / 2;
                let letters: Vec<(u32, u32)> = l.chunks_exact(2).map(|p| (p[0], p[1])).collect();
                for j in 0..n {
                    let (d, x) = letters[j];
                    let pairs = self.image(q, d + 1, x, c * -sign((n - 1 - j) as u32));
                    let mut images = Vec::with_capacity(n);
                    if !pairs.is_empty() {
                        for (i, &(d, x)) in letters.iter().enumerate() {
                            if i != j {
                                images.push((d, self.image(f, d + 1, x, 1)));
                            }
                        }
                    }
                    for t in &pairs {
                        let pair = self.gens.get(ALLP, t.g);
                        let mut w = self.take_words();
                        self.product_with(&images, j, pair, &mut w, t.c, out);
                        self.words.push(w);
                    }
                    images.into_iter().for_each(|(_, v)| self.give(v));
                    self.give(pairs);
                }
            }
            Op::LetterBoth(f, h) => {
                let v = self.image(f, deg, g, c);
                for t in &v {
                    let g = self.gens.intern(ALLP, &[deg - 1, t.g]);
                    out.push(Term { g, c: t.c });
                }
                self.give(v);
                self.gen(h, deg, g, c, out);
            }
            Op::LetterProj(both) => {
                let v = self.image(both, deg, g, c);
                for t in &v {
                    let w = self.gens.get(ALLP, t.g);
                    if w.len() == 2 {
                        out.push(*t);
                    } else {
                        // the homotopy of the cobar is - h on a letter
                        self.two_letters(m, w, -t.c, out);
                    }
                }
                self.give(v);
            }
            Op::WordProj(l) => {
                let w = self.gens.get(ALLP, g);
                let mut vs = Vec::with_capacity(w.len() / 2);
                for p in w.chunks_exact(2) {
                    let v = self.image(l, p[0] + 1, p[1], 1);
                    if v.is_empty() {
                        break;
                    }
                    vs.push((p[0], v));
                }
                if 2 * vs.len() == w.len() {
                    let mut x = self.take_words();
                    self.word_product(&vs, &mut x, 0, c, out);
                    self.words.push(x);
                }
                vs.into_iter().for_each(|(_, v)| self.give(v));
            }
            Op::LetterDffr(l, q, ..) => {
                if let Some(v) = self.easy_column(m, g) {
                    out.extend(v.iter().map(|t| Term { g: t.g, c: mul_c(c, t.c) }));
                    return;
                }
                let v = self.image(q, deg, g, -c);
                for t in &v {
                    let pair = self.gens.get(ALLP, t.g);
                    self.two_letters(l, pair, t.c, out);
                }
                self.give(v);
            }
            Op::WordDffr(l) => {
                let w = self.gens.get(ALLP, g);
                let n = w.len() / 2;
                let mut before = 0; // sum of the degrees
                let mut x = self.take_words();
                for j in 0..n {
                    let v = self.image(l, w[2 * j] + 1, w[2 * j + 1], c);
                    for t in &v {
                        let y = self.gens.get(ALLP, t.g);
                        x.clear();
                        x.extend_from_slice(&w[..2 * j]);
                        x.extend_from_slice(y);
                        x.extend_from_slice(&w[2 * j + 2..]);
                        let g = self.gens.intern(ALLP, &x);
                        let s = sign(y.len() as u32 / 2 * before + (n - 1 - j) as u32);
                        out.push(Term { g, c: s * t.c });
                    }
                    self.give(v);
                    before += w[2 * j];
                }
                self.words.push(x);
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
                if let Op::Diagonal(sp) = self.gr.nodes[cprd].op {
                    // without constructing the tensor products
                    let mut v = self.take_words();
                    for j in 0..n as usize {
                        let s = c * -sign(n - 1 - j as u32);
                        v.clear();
                        self.reduced_diagonal(sp, l[2 * j] + 1, l[2 * j + 1], &mut v);
                        for p in v.chunks_exact(4) {
                            w.clear();
                            w.extend_from_slice(&l[..2 * j]);
                            w.extend_from_slice(p);
                            w.extend_from_slice(&l[2 * j + 2..]);
                            let g = self.gens.intern(ALLP, &w);
                            out.push(Term { g, c: s });
                        }
                    }
                    self.words.push(v);
                    self.words.push(w);
                    return;
                }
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
        if let Space::Leaf { ref bndr, .. } = self.gr.spaces[sp] {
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

    /// The terms of the coproduct with positive degrees, coded as
    /// degree1 - 1, generator1, degree2 - 1, generator2.
    fn reduced_diagonal(&mut self, sp: Sp, n: u32, g: Gen, out: &mut Vec<u32>) {
        let mut back = [(0, 0); 33];
        back[n as usize] = (0, g);
        let mut some = false;
        for k in (1..n).rev() {
            back[k as usize] = self.aface(sp, 0, k + 1, back[k as usize + 1]);
            some |= back[k as usize].0 == 0;
        }
        if !some {
            return;
        }
        let mut front = (0, g);
        for k in (1..n).rev() {
            front = self.aface(sp, k + 1, k + 1, front);
            let (d, g2) = back[(n - k) as usize];
            if front.0 == 0 && d == 0 {
                out.extend([k - 1, front.1, n - k - 1, g2]);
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

    /// The same, with two given letters at the place `at`
    fn product_with(&mut self, vs: &[(u32, Vec<Term>)], at: usize, pair: &[u32],
                    w: &mut Vec<u32>, c: i32, out: &mut Vec<Term>) {
        if w.len() == 2 * at {
            w.extend_from_slice(pair);
            self.product(&vs[at..], w, c, out);
            w.truncate(2 * at);
            return;
        }
        let (d, v) = &vs[w.len() / 2];
        for t in v {
            w.extend([*d, t.g]);
            self.product_with(vs, at, pair, w, mul_c(c, t.c), out);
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

