# Claims Ledger — Pillar 2 (`02_Torus_Reducibility_LRAT`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Status:** *Not peer reviewed.* Preprint + machine-checked formalization (`v1.0.0`, 2026-12-14).
- **Global Benchmark Matrix Rows Addressed:** M28, M33

## A. Machine-Checked Lean 4.35.0 Kernel Theorems (Zero Mathlib)

- `isMidpointReducible_iff_peels_empty_3`: exact equivalence between core-free reducibility and `m^3`-round parallel midpoint peeling on `(Z/mZ)^3`.
- `reducible_F3_3_le_9` & `cap9Witness_exact`: pure affine-plane double-counting proof of `M((Z/3Z)^3) = 9` (zero SAT, zero `bv_decide`).
- `c9_cube_shatter_222`: unconditional Lean proof that `NoLine27 ∧ NoPlane76 -> M((Z/9Z)^3) <= 222`.
- `torus_v3_shatter_74_243`: unconditional all-multiples coset lift `NoLine27 ∧ NoPlane76 -> 243 * |S| <= 74 * (9m)^3` for all `m >= 1`.
- `strict_shatter_vs_ciracioglu`: pure-kernel (0 axioms) exact separation `74/243 < 25/81`.
- `c5_2_witnesses_and_noncollinear_core`: explicit size-10 maximal reducible set and size-9 non-collinear midpoint core in `C_5^2` (`[propext, Quot.sound]`).

## B. Independent Exact Computational Certificates and Oracle Checks

- `verify_c3_c9_c9_7orbits.cpp`: C++20 orbit-compressed bitset exhaustor using the 486-element fibre-fixing automorphism group H and all six 2106x2106 line-compatibility bitsets; checks all 7 orbits (251,666,838 K4 tuples in 41.70s on 24 threads) and certifies 0 reducible extensions of size >= 76 (`NoPlane76`).
- `audit_c3_c9_c9.cpp`: independent zero-symmetry, zero-bitset raw mod-9 C++20 auditor confirming 200/200 naive peeling equivalence and Orbit 0 `pass_both = 0` (133s).
- `scripts/oracle_verify.py` (`audit_artifacts/oracle_report.json`): independent Python verification of F_3^3 9-cap / 4-point plane statistics, `c5_2_core9` inclusion-minimality (all 9 eight-point subsets peel to empty, max_collinear = 3), and SHA-256 verification of C++20 sources (6/6 PASS).

## C. Explicit Non-Claims (Open Problems)

- **Erdos Problem #142 remains OPEN.** Nothing in this package claims an asymptotic formula for integer `r_k(N)`.
- No external peer review, journal acceptance, or unissued DOI is claimed.
