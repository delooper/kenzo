# Native core for Kenzo 9

An optional library, written in Rust without dependencies, which evaluates the
morphisms met in the effective homology of (iterated) loop spaces. Kenzo still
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
* `*native-verbose*`: tell what is used, and why the library cannot be;
* `(native-release)`: give back the memory of the library. `(cat-init)` does it.

Limits: coefficients of 32 bits during the evaluation of the columns and
exponents of loops below 512; beyond, the computation goes back to Lisp, never
to a wrong result. The results stored by the library are outside the Lisp heap:
if they exhaust the memory of the machine, the Lisp process is killed with them.

Adding a constructor: a new `Op` in `src/core.rs`, its code in `src/lib.rs`, and
a line in `NATIVE-MRPH-CODE`.
