# Claims and ways to check them

The following names refer to the namespace `TorusReducible.Palomar` in [Solution.lean](Solution.lean) (release `2.0.0`). This is unrefereed work by Alexander Stephen Donahue.

| Declaration | Premise status | What would contradict the stated conclusion |
|---|---|---|
| `isMidpointReducible_iff_peels_empty_3` | Unconditional | A modular grid and set for which the hereditary and peeling predicates disagree |
| `reducible_F3_3_le_9` | Unconditional | A reducible set of at least ten points in $C_3^3$ |
| `cap9Witness_exact` | Unconditional | A count different from nine, or a nonempty midpoint core in the specified witness |
| `noLine27_unconditional` | Unconditional | A reducible set of at least 27 points in $C_3 \times C_3 \times C_9$ |
| `noPlane76_unconditional` | **Unconditional (new in v2.0.0)** | A reducible set of at least 76 points in $C_3 \times C_9 \times C_9$ with nine points in each of the four canonical fibres over $(0,0),(0,1),(1,0),(1,1) \in \mathbb{F}_3^2$ |
| `c9_cube_shatter_222_unconditional` | **Unconditional (new in v2.0.0)** | Any reducible 223-point set in $(\mathbb{Z}/9\mathbb{Z})^3$ |
| `torus_v3_shatter_74_243_unconditional` | **Unconditional (new in v2.0.0)** | Any integer $m \ge 1$ and reducible subset $S \subseteq (\mathbb{Z}/(9m)\mathbb{Z})^3$ with $243 |S| > 74(9m)^3$ |
| `c9_cube_shatter_222` | Legacy conditional wrapper (`hNo76 : NoPlane76`) | Preserved byte-exact for backward compatibility with v1.x |
| `torus_v3_shatter_74_243` | Legacy conditional wrapper (`hNo76 : NoPlane76`) | Preserved byte-exact for backward compatibility with v1.x |

The auxiliary declarations `strict_shatter_vs_ciracioglu` (zero axioms) and `c5_2_witnesses_and_noncollinear_core` cover the exact numerical comparison $74/243 < 25/81$ and explicit examples in $C_5^2$. Their statements sit outside the nine comparator targets in [comparator.json](comparator.json) and are audited alongside them by [VerifyAxioms.lean](VerifyAxioms.lean) and [scripts/audit_claims.py](scripts/audit_claims.py).

## Complete discharge of `NoPlane76` in v2.0.0

In v1.x, `NoPlane76` was an explicit premise of the global bounds supported externally by [verify_c3_c9_c9_7orbits.cpp](verify_c3_c9_c9_7orbits.cpp) and [audit_c3_c9_c9.cpp](audit_c3_c9_c9.cpp). In v2.0.0, `TorusReducible/Plane76/SixClosure.lean` proves `Blocks.SixCoverage` and `noPlane76_unconditional : NoPlane76` completely inside the zero-Mathlib Lean 4.36.0 kernel (zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, verified with `lake env leanchecker --fresh`). The historical C++ search programs remain in the repository solely as independent cross-checks.
