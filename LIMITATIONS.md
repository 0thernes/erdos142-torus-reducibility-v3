# Verification boundaries

In version **2.0.0**, `noLine27_unconditional`, `noPlane76_unconditional`, `c9_cube_shatter_222_unconditional`, and `torus_v3_shatter_74_243_unconditional` in [Solution.lean](Solution.lean) are **unconditional pure-kernel Lean 4.36.0 theorems** with zero external mathematical premises, zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, and zero `bv_decide`. Their axioms are audited strictly within `[propext, Classical.choice, Quot.sound]`, and both `TorusReducible` and `Solution` are independently replayed via `lake env leanchecker --fresh`.

## Explicit scope and non-claims

1. **Trusted computing base:** Formal verification depends on the soundness of Lean 4.36.0's kernel and `leanchecker --fresh`, together with faithful reading of the definitions in [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean). Every finite computational certificate (`decide +kernel`) is checked directly by Lean's kernel rather than an external oracle.
2. **Legacy declarations and historical C++ artifacts:** The legacy conditional wrappers `c9_cube_shatter_222` and `torus_v3_shatter_74_243` are retained byte-exact for v1.x compatibility. The C++ programs (`verify_c3_c9_c9_7orbits.cpp`, `audit_c3_c9_c9.cpp`) and older reports under `audit_artifacts/` are archived historical cross-checks and are no longer premises of any theorem.
3. **Erdős Problem #142 remains open:** Proving $M((\mathbb{Z}/9\mathbb{Z})^3) \le 222$ and $v_3 \le 74/243 < 25/81$ improves the 3D midpoint-reducible torus density upper bound relevant to Elsholtz--Roth geometric-notched constructions. It does not solve Erdős Problem #142 or supply an asymptotic equivalent for integer progression-free sets $r_k(N)$.
4. **No external peer review implied:** No CI check, registry entry, or archive snapshot establishes formal peer review or mathematical priority.

## Authorship and assistance

Alexander Stephen Donahue directed this research, mathematical problem selection, proof architecture, verification standards, and manuscript review. Large language models assisted with combinatorial proof engineering, Lean 4 formalization, code generation, testing, and typesetting. All claims and code remain subject to independent human review.
