# Native core for Kenzo 9

An optional library, written in Rust without dependencies, which evaluates the
morphisms met in the effective homology of (iterated) loop spaces, of the K(Z,n),
K(Z/2,n) and K(Z/m,n) (k-g-n.lisp), and of the Whitehead towers (homotopy
groups), with stages killing Z, Z/2 or Z/m. Kenzo still
constructs all the spaces, reductions and equivalences in Lisp; when a boundary
matrix is computed, `src/kenzo-9/native.lisp` follows the `orgn` slots, builds
the same graph of morphisms here, and asks for the columns.

Build, then load Kenzo as usual:

    cd native && cargo build --release

If the library is absent, if the Lisp is not a 64-bit SBCL, or if some
constructor is unknown to the library, everything is computed in Lisp.

In the package `CAT-9`:

* `*native*`: `:auto` (default), `nil` (always Lisp), `t` (always the library,
  and an error if it cannot be used);
* `*native-threshold*`: with `:auto`, the matrices of a chain complex are computed
  in Lisp until this number of results (1000) has been needed, and only then by
  the library, whose start would cost more than the whole of a small computation;
* `*native-threads*`: the number of threads, `nil` (default) = half of the number
  of logical processors, 16 at most. Only large computations use them;
* `*native-smith-threshold*`: the boundary matrices with fewer terms (2000) are
  reduced in Lisp, the others by the library (`src/smith.rs`);
* `*native-smith-check*`: reduce these matrices in Lisp too, and signal an error
  if the results differ (slow);
* `*native-verbose*`: tell what is used, and why the library cannot be;
* `*native-memory*`: the memory, in bytes, that the cores of all the chain complexes
  may use together, `:auto` (default) = 40% of the physical memory (Linux), `nil` =
  no limit. It is checked between two boundaries, twice a second at most
  (`*native-memory-interval*`): when it is exceeded, the cores used least recently
  are released, then the current one is compacted (`*native-compact*`);
* `*native-compact*`, `(r s)`, default `(2 1/3)`: the compacted core keeps the
  stored results of the morphisms whose results were asked for again r times each
  at least, on average, the best first, with the generators they need, until they
  use the fraction s of `*native-memory*`, and forgets everything else
  (`kz_compact`, `Core::compact`: the generators kept are marked first, then
  copied in their order into a new store while the old one gives back its memory
  chunk by chunk (`Live`, `Gens::copy_live`), so that a compaction takes about no
  memory beyond what the core already uses; the generators get new numbers, and
  the generators in the graph are translated). The values of the classes of the
  towers on simplices, their class numbers and twisting cochains are kept too,
  translated, unless they use more than half of what is kept: computing them
  again would go through the reductions of the stages below. If the kept part still uses more than
  half of `*native-memory*`, or if `*native-compact*` is `nil`, the core starts
  again empty. A core which starts again empty must compute again what all the
  boundaries share: about 1.7 times the work on the boundaries which follow it in
  the stage of pi_9(S^3);
* `*native-bound*`: the memory, in bytes, that the core of a Whitehead tower may
  use inside one boundary, `nil` (default) = no bound, `t` = `*native-memory*`.
  Above it the core is compacted there, as between two boundaries with
  `*native-compact*`, and the boundary goes on: the next compaction comes when the
  memory exceeds the bound again, and half the bound above what was kept, but at
  5/4 of the bound at most (a compaction needs about a quarter more memory for a
  while), unless what was kept is within an eighth of the bound of it. The memory
  counted is that of the generators, results, caches and tables, and of the
  combinations in progress. A compaction inside a boundary leaves out the class
  tables if what it keeps would otherwise exceed the bound: in the stage of
  pi_9(S^3) the generators they alone kept grew by 4.7 GB in 28 minutes (only
  then: they are long to compute again). A hash table grows to twice its
  buckets while the old ones are still there: the tables of results computed
  again at will (faces, twists, coproducts, `zm_h`) are emptied instead of
  growing past an eighth of the bound (`room`; in the stage of pi_9(S^3) the
  faces reached 9 GB, and their next growth took the run past its cap), the
  next growth of the index of the store is counted once it is near
  (`Gens::growth_reserve`), and a compaction makes the new index at once, at its
  size (`Gens::reserve_index`). It is
  checked every `*native-bound-interval*` generators (256). What `prepare_towers`
  computes in advance (class numbers, cochains, fibre parts) is done for 4096
  generators at a time (`KENZO_NATIVE_BOUND_CHUNK`), just before them: on a whole
  combination of millions of generators it ran long without a compaction. How: with a bound,
  `kz_eval` calls `Core::cmb_bounded`, which evaluates the sums, compositions,
  series (`Sigma`, `Geometric`, `SigmaLeft`), tensor products, tensor
  differentials and blocks of the tower itself, generator by generator, with
  every combination it is working on in `Core::roots`; the other morphisms are
  computed by `gen` as usual. Between two generators the computation holds no
  generator anywhere else, so `compact` can give new numbers to the generators:
  it translates those of `roots` too. The inner image of a composition f o h
  that a combination of millions of terms makes huge is given to f in parts:
  when it has more than `KENZO_NATIVE_FLUSH_TERMS` terms (the bound divided by
  256), even after a normalization to half of them, between two generators, it
  is given to f and cleared (`Core::flush_check`; f is linear, so the image is
  the same). `(native-compactions core)` counts the compactions inside
  (`kz_compactions`). With `KENZO_NATIVE_BOUND_VERBOSE=1`, each of them also
  tells what it kept (the graph, the combinations in progress, the class
  tables, the results) and which combinations in progress are the largest, with
  their morphisms (with `=2`, all of them); every 10 minutes the core tells the
  memory it counts, part by part, with the resident memory of the process, and
  each inner image given in parts is told;
* `(native-release)`: give back the memory of the library, and the boundaries kept
  by `MAP-BNDR`. `(cat-init)` does it.

The columns of the last four boundary matrices computed by `MAP-BNDR` are kept in
Lisp (`*bndr-memo*`, `*bndr-memo-length*`): `CHML-CLSS` needs again the matrices
that `HOMOLOGY` has just computed, and they need not be computed again when the
core has been released meanwhile.

Limits: coefficients of 32 bits during the evaluation of the columns and
exponents of loops below 512; beyond, the computation goes back to Lisp, never
to a wrong result. The results stored by the library are outside the Lisp heap,
and limited by `*native-memory*` only between two boundaries: one boundary which
needs more than the memory of the machine still kills the Lisp process, unless
`*native-bound*` is set (towers only), and then only if what it is working on at
one time does not fit.

Elementary divisors (`src/smith.rs`, used by `BNDR-DIVISORS`): exact, without
large integers. First a Gaussian elimination over Z[1/P], where P is a set of
primes which grows when no pivot is a unit: it gives the rank, and proves that
every elementary divisor is a product of primes of P. Then, for each prime p of
P, the exponents of p come from an elimination over Z/p^k, k as large as possible
below 2^62; the rank found before proves that k is large enough. Integers of 64,
then 128 bits; beyond, or if a prime factor cannot be found by trial division,
the matrix is reduced in Lisp.

How it works:

* Generators are numbered (`src/store.rs`). What is computed inside a cartesian
  product (a "region") needs very many of them, of no use afterwards: this is
  done in a workspace, a small separate store which is emptied regularly. Each
  thread has its own one.
* Only the results which are expensive to find again are stored.
* Some compositions are replaced by equal ones, when the graph is built
  (`Core::composition`, `Core::sigma_node`): when only a projection or the
  coproduct of an element of a twisted product is needed, this is computed inside
  the region, and the element itself is never built.
* The small complex of a loop space is a cobar construction (words), and its
  differential is a derivation: only its values on the letters are needed
  (`LetterDffr`, `WordDffr`). They come from the coproduct: if x lifts to a product
  of letters whose coproducts are known, its coproduct is the product of those
  (`letter_coproduct`, checked when it is used), and no large simplex is ever
  built. Otherwise the perturbed projection, which is multiplicative, is computed
  by recursion on the letters (`LetterProj`, `WordProj`).
* `src/towers.rs`: classifying spaces, bar construction, fibrations.
  The perturbation of a fibration is the cap product with a twisting cochain
  (`Core::brown`). The value of this cochain on a simplex depends only on its map to
  K(pi,n): these maps are numbered (`class_number`), and each value is computed once,
  over the classifying space, in a workspace (`Cochain`). The reductions of the
  fibres are computed in the workspaces too. With the environment variable
  `KENZO_NATIVE_CHECK` all the perturbations are also computed directly and compared
  (slow). The tables of faces and of twisting operators are not limited; they are
  counted in the fourth number of `kz_statistics` (`:memory` of
  `NATIVE-STATISTICS`), with everything else.
  In the main core of the towers, the storing of the results of a morphism stops
  when fewer than one in four of them are asked for again, on windows of 2^16,
  2^17... stored results (`Core::stored`): in the stage of pi_9(S^3), the terms of
  the stored sums had no result asked for twice. The regions are not concerned.
  `KENZO_NATIVE_STORE_ALL` (any value) stores everything as before;
  `KENZO_NATIVE_STORE_RATIO` = r stops when fewer than one result in r is asked for
  again (default 4); `KENZO_NATIVE_STORE_LOG` writes each stop on the standard error;
  `KENZO_NATIVE_STORE_WINDOW` = k makes the first window 2^k, for the tests.
  On pi_8(S^3), side by side: 9.9 GB and 668 s with the rule, 13.0 GB and 574 s
  without: it trades time for memory.

Adding a constructor: a new `Op` in `src/core.rs`, its code in `src/lib.rs`, and
a line in `NATIVE-MRPH-CODE`.
