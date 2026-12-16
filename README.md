# 3D Midpoint-Reducible Torus Density Bounds: Unconditional `NoLine27` (`M(C_3^2 × C_9) ≤ 26`) and Conditional `M((ℤ/9ℤ)^3) ≤ 222` / `v_3 ≤ 74/243`

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes](https://github.com/0thernes) · **Email:** `0_0@0thernes.art`
- **Release Version:** `v1.1.1` (Zenodo DOI [`10.5281/zenodo.25242519`](https://doi.org/10.5281/zenodo.25242519) · SWHID `swh:1:snp:6cb8d07429444f10fff940b3bfcae6dac6f88834`) · **Status:** *Not peer reviewed*
- **License:** **Apache-2.0** (`LICENSE` governs the entire repository snapshot, including code, documentation, and included manuscript files).

## Scope & Selected Palomar Targets (`comparator.json`, 6 declarations)

All six selected theorem **proofs** in `Solution.lean` (and all supporting modules under `TorusReducible/`) compile with zero Mathlib, zero `sorry`, zero `native_decide`, zero `bv_decide`, and axioms strictly `<= [propext, Classical.choice, Quot.sound]`. Palomar's `lake comparator` checks `Solution.lean` against the zero-import statement signatures in `Challenge.lean`, which intentionally contain `by sorry` placeholders solely in the 6 target theorem statements. They establish the hereditary distinct-endpoint midpoint-reducibility property on finite 3D discrete tori `(ℤ/mℤ)^3` (every nonempty subset `B ⊆ S` contains a point `y ∈ B` that is the midpoint of no pair of distinct endpoints `x ≠ z` in `B` satisfying `x + z ≡ 2y (mod m)`):

1. `isMidpointReducible_iff_peels_empty_3`: Exact equivalence between hereditary core-free reducibility and complete iterative peeling on `(ℤ/mℤ)^3`.
2. `reducible_F3_3_le_9`: Pure-kernel affine-plane double-counting proof of `M((ℤ/3ℤ)^3) ≤ 9` (zero `bv_decide`).
3. `cap9Witness_exact`: Explicit exactness witness `M((ℤ/3ℤ)^3) = 9`.
4. `noLine27_unconditional`: **Unconditional pure-kernel Lean 4.35.0 proof of `NoLine27` (`M(C_3^2 × C_9) ≤ 26`)** via `AGL(3,3)` uniqueness of 9-caps, the 9-cap Sumset Dichotomy, stabilizer collapse to two carry vectors, and verified cross-fibre core certificates (`TorusReducible/NoLine27.lean`, zero C++, zero SAT, zero `bv_decide`).
5. `c9_cube_shatter_222`: **Conditional upper bound** `NoPlane76 → M((ℤ/9ℤ)^3) ≤ 222` (using the unconditional Lean proof of `NoLine27`).
6. `torus_v3_shatter_74_243`: **Conditional all-multiples 3D torus density bound** `NoPlane76 → ∀ m ≥ 1, 243 * |S| ≤ 74 * (9m)^3` (`v_3 ≤ 74/243 ≈ 0.304527` on `(ℤ/(9m)ℤ)^3`).

*(Auxiliary project-level declarations `strict_shatter_vs_ciracioglu` and `c5_2_witnesses_and_noncollinear_core` remain in `TorusReducible/` outside `comparator.json`.)*

## Trust Boundary & Numerical Comparison

- **Exact Lean vs. External Trust Boundary:** Targets 1–4 (`isMidpointReducible_iff_peels_empty_3`, `reducible_F3_3_le_9`, `cap9Witness_exact`, and `noLine27_unconditional`) are **100% unconditional in Lean 4.35.0**. Targets 5–6 (`M((ℤ/9ℤ)^3) ≤ 222` and `v_3 ≤ 74/243`) are proved in Lean **conditionally on the single remaining finite local hypothesis `NoPlane76`** (`M(C_3 × C_9^2) ≤ 75`). That finite hypothesis is independently certified outside the Lean kernel by two separate C++20 programs (`verify_c3_c9_c9_7orbits.cpp`: `251,666,838` `K_4` tuples across all 7 orbits → `0` hits in `30.7s`; `audit_c3_c9_c9.cpp`: zero-symmetry brute-force audit + 200/200 naive equivalence check, `EXIT 0`).
- **Numerical Comparison:** Numerically, `74/243 ≈ 0.304527` improves on the `1/3` (`81/243`) F_3^3 baseline by `7/243` and is strictly smaller than `25/81 = 75/243 ≈ 0.308642` by `1/243`. Any comparison to `25/81` is stated here strictly as a numerical comparison of the conditional bound `74/243` (under `NoPlane76`).

## Verification Summary (Palomar CI vs. Local Self-Assessment)

- **Palomar Registry Mechanical Verification:** Prior submission `lgk2pxngbagk` (`PalomarSubmission` run `49481527162`, `2m 12s`, `lake comparator` `1m 23s`) passed mechanical verification using Lean `4.35.0`, `con-ron`, and `NanoDa`.
- **Local Self-Assessment:** Freshly verified locally with `lake build`, `lake env lean VerifyAxioms.lean` (all selected targets strictly within `[propext, Classical.choice, Quot.sound]`), local checker modes (`leanchecker --fresh`, `leanchecker-paranoid --fresh`), three external kernel implementations (`con-leche --verified`, `con-ron --verified`, `nanoda_bin`; bundled `lean4lean` N/A on Lean `4.35.0` `module` `.olean` files), and fresh re-execution of both C++20 `NoPlane76` verifiers.

## Honest Boundary Notice

- **Erdős Problem #142 remains OPEN.** This repository is an unrefereed research formalization produced with disclosed AI assistance under human direction. See `CLAIMS.md` and `LIMITATIONS.md`.
