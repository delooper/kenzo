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
* `(native-release)`: give back the memory of the library. `(cat-init)` does it.

Limits: coefficients of 32 bits during the evaluation of the columns and
exponents of loops below 512; beyond, the computation goes back to Lisp, never
to a wrong result. The results stored by the library are outside the Lisp heap:
if they exhaust the memory of the machine, the Lisp process is killed with them.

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
  (slow). The tables of faces and of twisting operators are not limited, nor counted
  in `kz_statistics`.

Adding a constructor: a new `Op` in `src/core.rs`, its code in `src/lib.rs`, and
a line in `NATIVE-MRPH-CODE`.
