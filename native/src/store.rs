//! Interned generators and packed combinations.
//!
//! Every generator is a number; two generators are equal iff their numbers are.
//! Payloads are sequences of u32 in chunks which never move.

use std::mem::ManuallyDrop;

/// A table filled with `T::default()`.  Large ones ask for huge pages: nearly
/// all the time goes in memory accesses, and this saves about 20% of it.
fn table<T: Clone + Default>(n: usize) -> Vec<T> {
    let mut v: Vec<T> = Vec::with_capacity(n);
    #[cfg(target_os = "linux")]
    {
        extern "C" {
            fn madvise(at: *mut u8, length: usize, advice: i32) -> i32;
        }
        const HUGE: usize = 1 << 21;
        const MADV_HUGEPAGE: i32 = 14;
        let start = (v.as_mut_ptr() as usize).next_multiple_of(HUGE);
        let end = (v.as_mut_ptr() as usize + n * std::mem::size_of::<T>()) / HUGE * HUGE;
        if start < end {
            // only an advice: the result does not matter
            unsafe { madvise(start as *mut u8, end - start, MADV_HUGEPAGE) };
        }
    }
    v.resize(n, T::default());
    v
}

const CHUNK_BITS: u32 = 20;
const CHUNK: usize = 1 << CHUNK_BITS;

/// Append-only storage whose slices stay valid as long as the arena lives.
pub struct Arena<T: Copy + Default> {
    chunks: Vec<ManuallyDrop<Box<[T]>>>,
    /// the chunks in use, the last one up to pos
    used: usize,
    pos: usize,
    /// the chunks given back by `free_before`, the first ones, and those
    /// which are empty now
    freed: usize,
    empty: usize,
}

impl<T: Copy + Default> Arena<T> {
    pub fn new() -> Self {
        Arena { chunks: Vec::new(), used: 0, pos: CHUNK, freed: 0, empty: 0 }
    }
    /// `s` must be shorter than a chunk.
    pub fn push(&mut self, s: &[T]) -> u32 {
        assert!(s.len() <= CHUNK);
        if self.pos + s.len() > CHUNK {
            assert!(self.used < 1 << (32 - CHUNK_BITS), "arena full");
            if self.used == self.chunks.len() {
                self.chunks.push(ManuallyDrop::new(table(CHUNK).into_boxed_slice()));
            } else if self.chunks[self.used].is_empty() {
                self.chunks[self.used] = ManuallyDrop::new(table(CHUNK).into_boxed_slice());
                self.empty -= 1;
            }
            self.used += 1;
            self.pos = 0;
        }
        let c = self.used - 1;
        self.chunks[c][self.pos..self.pos + s.len()].copy_from_slice(s);
        let r = (c as u32) << CHUNK_BITS | self.pos as u32;
        self.pos += s.len();
        r
    }
    /// Forgets the contents and keeps the memory.
    pub fn reset(&mut self) {
        self.used = 0;
        self.pos = CHUNK;
    }
    /// The 'static lifetime means "until the arena is dropped or reset": chunks
    /// are neither moved nor modified after being written.
    #[inline(always)]
    pub fn get(&self, at: u32, len: usize) -> &'static [T] {
        let c = &self.chunks[(at >> CHUNK_BITS) as usize];
        let i = at as usize & (CHUNK - 1);
        debug_assert!(i + len <= CHUNK);
        unsafe { std::slice::from_raw_parts(c.as_ptr().add(i), len) }
    }
    pub fn bytes(&self) -> usize {
        (self.chunks.len() - self.empty) * CHUNK * std::mem::size_of::<T>()
    }
    /// Gives back the memory of the chunks before the one of `at`, which are
    /// not read anymore: see `Gens::copy_live`.
    pub fn free_before(&mut self, at: u32) {
        let c = (at >> CHUNK_BITS) as usize;
        while self.freed < c {
            let k = self.freed;
            if !self.chunks[k].is_empty() {
                unsafe { ManuallyDrop::drop(&mut self.chunks[k]) };
                self.chunks[k] = ManuallyDrop::new(Vec::new().into_boxed_slice());
                self.empty += 1;
            }
            self.freed += 1;
        }
    }
}

impl<T: Copy + Default> Drop for Arena<T> {
    fn drop(&mut self) {
        for c in &mut self.chunks {
            unsafe { ManuallyDrop::drop(c) }
        }
    }
}

// Payloads: header = kind | (number of words << 3), then
pub const BASE: u32 = 0; //  space, dimension, index
pub const LOOP: u32 = 1; //  (dgop | exponent << 22, generator)*
pub const CRPR: u32 = 2; //  dgop1, generator1, dgop2, generator2
pub const TNPR: u32 = 3; //  degree1, generator1, degree2, generator2
pub const ALLP: u32 = 4; //  (degree, generator)*

pub type Gen = u32;

/// The generators in the words of a generator of this kind are the words of
/// odd index, with two exceptions: here is the first one, see `Gens::copy`.
#[inline(always)]
pub fn first_gen(kind: u32, w: &[u32]) -> usize {
    match kind {
        crate::towers::ZBAR => w.len(),
        crate::towers::TAGGED if w[0] == 0 => 2,
        _ => 1,
    }
}

#[inline(always)]
fn hash(kind: u32, w: &[u32]) -> u32 {
    let mut h = kind as u64 ^ 0x9E37_79B9_7F4A_7C15;
    for &x in w {
        h = (h ^ x as u64).wrapping_mul(0xFF51_AFD7_ED55_8CCD);
        h ^= h >> 32;
    }
    h as u32
}

/// The numbers of the simplices of the leaves start here.  They are given in the
/// order of creation and are the same in a store and in its workspaces.
pub const BASES: u32 = 1 << 31;

pub struct Gens {
    bases: Vec<Box<[u32; 3]>>,
    base_index: crate::towers::Table<[u32; 3], u32>,
    data: Arena<u32>,
    at: Vec<u32>,
    hashes: Vec<u32>,
    index: Vec<u32>, // 1 + number, 0 = free
}

impl Gens {
    pub fn new() -> Self {
        Gens { bases: Vec::new(), base_index: Default::default(), data: Arena::new(), at: Vec::new(), hashes: Vec::new(), index: vec![0; 1024] }
    }
    pub fn len(&self) -> usize {
        self.at.len()
    }
    pub fn bytes(&self) -> usize {
        self.data.bytes() + 4 * (self.at.capacity() + self.hashes.capacity() + self.index.len())
    }
    /// The memory the next growth of the index will take while the old one is
    /// still there, once it is near (the index is more than 3/8 full; it grows at
    /// half), else 0: a bound on the memory must count it before it comes.
    pub fn growth_reserve(&self) -> usize {
        if 8 * self.at.len() > 3 * self.index.len() { 8 * self.index.len() } else { 0 }
    }
    /// An index for n generators at least, made at once, and at most 3/8 full, so
    /// that its next growth is not near (see `growth_reserve`).
    fn reserve_index(&mut self, n: usize) {
        let mut size = (2 * n + 2).next_power_of_two().max(1024);
        if 8 * n > 3 * size {
            size *= 2;
        }
        if size > self.index.len() {
            let mask = size - 1;
            let mut index = table::<u32>(size);
            for (g, &h) in self.hashes.iter().enumerate() {
                let mut i = h as usize & mask;
                while index[i] != 0 {
                    i = (i + 1) & mask;
                }
                index[i] = g as u32 + 1;
            }
            self.index = index;
        }
        self.at.reserve(n.saturating_sub(self.at.len()));
        self.hashes.reserve(n.saturating_sub(self.hashes.len()));
    }
    #[inline(always)]
    pub fn words(&self, g: Gen) -> (u32, &'static [u32]) {
        if g >= BASES {
            let w: &[u32; 3] = &self.bases[(g - BASES) as usize];
            return (BASE, unsafe { std::slice::from_raw_parts(w.as_ptr(), 3) });
        }
        let at = self.at[g as usize];
        let h = self.data.get(at, 1)[0];
        (h & 7, &self.data.get(at, 1 + (h >> 3) as usize)[1..])
    }
    #[inline(always)]
    pub fn get(&self, kind: u32, g: Gen) -> &'static [u32] {
        let (k, w) = self.words(g);
        assert!(k == kind, "generator of kind {k} where kind {kind} is expected");
        w
    }
    /// Only for a simplex of a leaf.
    pub fn base(&mut self, w: [u32; 3]) -> Gen {
        *self.base_index.entry(w).or_insert_with(|| {
            self.bases.push(Box::new(w));
            BASES + self.bases.len() as u32 - 1
        })
    }
    /// Adds the simplices of the leaves that `model` has got in the meantime.
    #[inline(always)]
    pub fn update_bases(&mut self, model: &Gens) {
        if self.bases.len() < model.bases.len() {
            for b in &model.bases[self.bases.len()..] {
                self.base(**b);
            }
        }
        assert!(self.bases.len() == model.bases.len(), "a workspace has its own simplices");
    }
    /// Forgets everything but the simplices of the leaves, which become those of
    /// `model`; keeps the memory.
    pub fn reset(&mut self, model: &Gens) {
        self.update_bases(model);
        self.data.reset();
        self.at.clear();
        self.hashes.clear();
        self.index.fill(0);
    }
    /// The generator `g` of `from`, in this store.
    pub fn copy(&mut self, from: &Gens, g: Gen) -> Gen {
        if g >= BASES {
            return g;
        }
        let (kind, w) = from.words(g);
        let mut buf = [0u32; 64];
        let mut long = Vec::new();
        let v = if w.len() <= 64 { &mut buf[..w.len()] } else { long.resize(w.len(), 0); &mut long[..] };
        v.copy_from_slice(w);
        for x in v.iter_mut().skip(first_gen(kind, w)).step_by(2) {
            *x = self.copy(from, *x);
        }
        self.intern(kind, v)
    }
    /// The generators of `old` which `live` keeps, copied into this new store
    /// in their order, so that they get the numbers `live.get` gives (the parts
    /// of a generator come before it).  The memory of `old` is given back as the
    /// copy goes: the new store and the old one do not take twice the memory.
    pub fn copy_live(&mut self, mut old: Gens, live: &Live) {
        old.index = Vec::new();
        old.hashes = Vec::new();
        // the index made once: growing it by doubling would take three times its memory
        self.reserve_index(live.gens);
        let mut buf: Vec<u32> = Vec::with_capacity(64);
        for g in 0..old.len() as Gen {
            if !live.has(g) {
                continue;
            }
            old.data.free_before(old.at[g as usize]);
            let (kind, w) = old.words(g);
            buf.clear();
            buf.extend_from_slice(w);
            for x in buf.iter_mut().skip(first_gen(kind, w)).step_by(2) {
                *x = live.get(*x);
            }
            let n = self.intern(kind, &buf);
            assert_eq!(n, live.get(g), "the generators kept keep their order");
        }
    }
    pub fn intern(&mut self, kind: u32, w: &[u32]) -> Gen {
        debug_assert!(kind != BASE);
        let h = hash(kind, w);
        let mask = self.index.len() - 1;
        let mut i = h as usize & mask;
        loop {
            let g = self.index[i];
            if g == 0 {
                break;
            }
            if self.hashes[g as usize - 1] == h && self.words(g - 1) == (kind, w) {
                return g - 1;
            }
            i = (i + 1) & mask;
        }
        let g = self.at.len() as u32;
        assert!(g < BASES, "too many generators");
        let mut buf = [0u32; 64];
        let at = if w.len() < 64 {
            buf[0] = kind | (w.len() as u32) << 3;
            buf[1..=w.len()].copy_from_slice(w);
            self.data.push(&buf[..=w.len()])
        } else {
            let mut v = vec![kind | (w.len() as u32) << 3];
            v.extend_from_slice(w);
            self.data.push(&v)
        };
        self.at.push(at);
        self.hashes.push(h);
        self.index[i] = g + 1;
        if 2 * self.at.len() > self.index.len() {
            let mask = 2 * self.index.len() - 1;
            let mut index = table::<u32>(mask + 1);
            for (g, &h) in self.hashes.iter().enumerate() {
                let mut i = h as usize & mask;
                while index[i] != 0 {
                    i = (i + 1) & mask;
                }
                index[i] = g as u32 + 1;
            }
            self.index = index;
        }
        g
    }
}

/// The generators of a store which a compaction keeps, see `Core::compact`: a
/// bit for each.  After `finish`, a generator kept gets as new number the
/// number of those kept before it, which `Gens::copy_live` gives it.
#[derive(Clone)]
pub struct Live {
    bits: Vec<u64>,
    before: Vec<u32>,
    /// the generators marked and their words, for `bytes`
    pub gens: usize,
    words: usize,
}

impl Live {
    pub fn new(n: usize) -> Self {
        Live { bits: vec![0; n.div_ceil(64)], before: Vec::new(), gens: 0, words: 0 }
    }
    #[inline(always)]
    pub fn has(&self, g: Gen) -> bool {
        self.bits[g as usize >> 6] >> (g & 63) & 1 == 1
    }
    /// Marks g and its parts.
    pub fn mark(&mut self, gens: &Gens, g: Gen) {
        if g >= BASES || self.has(g) {
            return;
        }
        self.bits[g as usize >> 6] |= 1 << (g & 63);
        let (kind, w) = gens.words(g);
        self.gens += 1;
        self.words += 1 + w.len();
        for &x in w.iter().skip(first_gen(kind, w)).step_by(2) {
            self.mark(gens, x);
        }
    }
    /// The memory the generators marked take in a store, about: their words,
    /// and their places in `at`, `hashes` and `index`, which grow by doubling.
    pub fn bytes(&self) -> usize {
        4 * self.words + 16 * self.gens.next_power_of_two()
    }
    pub fn finish(&mut self) {
        let mut n = 0u32;
        self.before = self.bits.iter().map(|&b| {
            let r = n;
            n += b.count_ones();
            r
        }).collect();
    }
    /// The new number of a generator kept.
    #[inline(always)]
    pub fn get(&self, g: Gen) -> Gen {
        if g >= BASES {
            return g;
        }
        assert!(self.has(g), "a generator which is not kept");
        let i = g as usize >> 6;
        self.before[i] + (self.bits[i] & ((1u64 << (g & 63)) - 1)).count_ones()
    }
}

/// The resident memory of the process, in bytes (0 if unknown).
pub fn rss() -> usize {
    std::fs::read_to_string("/proc/self/statm").ok()
        .and_then(|s| s.split_whitespace().nth(1).and_then(|x| x.parse::<usize>().ok()))
        .map_or(0, |pages| pages * 4096)
}

/// Gives back to the system the memory freed in the meantime: the allocator keeps
/// it otherwise, and the process seems to use it still.
pub fn trim_memory() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    unsafe {
        extern "C" {
            fn malloc_trim(pad: usize) -> i32;
        }
        malloc_trim(0);
    }
}

/// A term: coefficient times generator.
#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Term {
    pub g: Gen,
    pub c: i32,
}

/// Coefficient arithmetic never wraps: an overflow aborts the computation.
#[inline(always)]
pub fn mul_c(a: i32, b: i32) -> i32 {
    a.checked_mul(b).expect("coefficient overflow")
}

/// Sorts by generator number, merges equal generators, drops zeros.
pub fn normalize(v: &mut Vec<Term>) {
    if v.len() < 2 {
        if v.len() == 1 && v[0].c == 0 {
            v.clear();
        }
        return;
    }
    if !v.windows(2).all(|w| w[0].g < w[1].g) {
        v.sort_unstable_by_key(|t| t.g);
    }
    let (mut r, mut w) = (0, 0);
    while r < v.len() {
        let g = v[r].g;
        let mut c = v[r].c as i64;
        r += 1;
        while r < v.len() && v[r].g == g {
            c += v[r].c as i64;
            r += 1;
        }
        if c != 0 {
            v[w] = Term { g, c: i32::try_from(c).expect("coefficient overflow") };
            w += 1;
        }
    }
    v.truncate(w);
}

/// The stored results of one morphism: generator -> combination.
/// Zeros and single terms are stored in the slot itself.
pub struct Cache {
    slots: Vec<Slot>,
    count: usize,
    /// See `Core::stored`: the results asked for again and the results stored
    /// since the last decision, and whether the storing has been stopped.
    pub hits: u64,
    pub misses: u64,
    pub off: bool,
    /// The results asked for again since the creation: see `Core::compact`.
    pub total_hits: u64,
}

#[derive(Clone, Copy, Default)]
struct Slot {
    key: u32, // 1 + generator, 0 = free
    a: u32,   // generator of a single term | address of the terms
    b: u32,   // 0 = zero | odd: coefficient * 2 + 1 | even: number of terms * 2
}

pub enum Found {
    One(Term),
    Many(&'static [Term]),
}

#[inline(always)]
fn spread(g: u32) -> usize {
    (g.wrapping_mul(0x9E37_79B1) >> 7) as usize ^ g as usize
}

impl Cache {
    pub fn new() -> Self {
        Cache { slots: vec![Slot::default(); 16], count: 0, hits: 0, misses: 0, off: false, total_hits: 0 }
    }
    pub fn len(&self) -> usize {
        self.count
    }
    pub fn reset(&mut self) {
        if self.count > 0 {
            self.slots.fill(Slot::default());
            self.count = 0;
        }
        (self.hits, self.misses, self.off, self.total_hits) = (0, 0, false, 0);
    }
    /// The stored results, as `get` gives them.
    pub fn entries<'a>(&'a self, r: &'a Results) -> impl Iterator<Item = (Gen, Found)> + 'a {
        self.slots.iter().filter(|s| s.key != 0).map(move |s| {
            (s.key - 1, if s.b & 1 == 1 {
                Found::One(Term { g: s.a, c: s.b as i32 >> 1 })
            } else if s.b == 0 {
                Found::Many(&[])
            } else {
                Found::Many(r.get(s.a, s.b >> 1))
            })
        })
    }
    /// Stores nothing more, and gives back the memory of the slots; the
    /// results already in `Results` stay there.
    pub fn stop(&mut self) {
        self.slots = vec![Slot::default(); 16];
        self.count = 0;
        self.off = true;
    }
    pub fn bytes(&self) -> usize {
        self.slots.len() * std::mem::size_of::<Slot>()
    }
    #[inline(always)]
    pub fn get(&self, g: Gen, r: &Results) -> Option<Found> {
        let mask = self.slots.len() - 1;
        let mut i = spread(g) & mask;
        loop {
            let s = self.slots[i];
            if s.key == g + 1 {
                return Some(if s.b & 1 == 1 {
                    Found::One(Term { g: s.a, c: s.b as i32 >> 1 })
                } else if s.b == 0 {
                    Found::Many(&[])
                } else {
                    Found::Many(r.get(s.a, s.b >> 1))
                });
            }
            if s.key == 0 {
                return None;
            }
            i = (i + 1) & mask;
        }
    }
    pub fn put(&mut self, g: Gen, v: &[Term], r: &mut Results) {
        if self.off {
            return;
        }
        if 3 * (self.count + 1) > 2 * self.slots.len() {
            let old = std::mem::take(&mut self.slots);
            self.slots = table(2 * old.len());
            for s in old {
                if s.key != 0 {
                    self.insert(s);
                }
            }
        }
        let (a, b) = match v {
            [] => (0, 0),
            [t] if t.c.unsigned_abs() < 1 << 29 => (t.g, (t.c << 1 | 1) as u32),
            _ => (r.put(v), (v.len() as u32) << 1),
        };
        if self.insert(Slot { key: g + 1, a, b }) {
            self.count += 1;
        }
    }
    fn insert(&mut self, s: Slot) -> bool {
        let mask = self.slots.len() - 1;
        let mut i = spread(s.key - 1) & mask;
        while self.slots[i].key != 0 {
            if self.slots[i].key == s.key {
                return false; // stored meanwhile by a recursive call
            }
            i = (i + 1) & mask;
        }
        self.slots[i] = s;
        true
    }
}

/// The terms of the stored results with at least two terms.
pub struct Results {
    arena: Arena<Term>,
    long: Vec<Box<[Term]>>,
}

impl Results {
    pub fn new() -> Self {
        Results { arena: Arena::new(), long: Vec::new() }
    }
    pub fn reset(&mut self) {
        self.arena.reset();
        self.long.clear();
    }
    fn put(&mut self, v: &[Term]) -> u32 {
        if v.len() < 1 << 16 {
            self.arena.push(v)
        } else {
            self.long.push(v.into());
            self.long.len() as u32 - 1
        }
    }
    #[inline(always)]
    fn get(&self, at: u32, len: u32) -> &'static [Term] {
        if len < 1 << 16 {
            self.arena.get(at, len as usize)
        } else {
            let s = &self.long[at as usize];
            unsafe { std::slice::from_raw_parts(s.as_ptr(), s.len()) }
        }
    }
    pub fn bytes(&self) -> usize {
        self.arena.bytes() + self.long.iter().map(|b| 8 * b.len()).sum::<usize>()
    }
}
