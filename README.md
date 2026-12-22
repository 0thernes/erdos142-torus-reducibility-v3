# Midpoint-reducible sets in three dimensions

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · [Apache 2.0](LICENSE) · Unrefereed research

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Claims](CLAIMS.md) · [Reproduction](REPLICATION.md) · [Limitations](LIMITATIONS.md) · [Release history](https://github.com/0thernes/erdos142-torus-reducibility-v3/releases)

**Version 2.0.0 proves `NoLine27`, `NoPlane76`, `M((ℤ/9ℤ)³) ≤ 222`, and `v₃ ≤ 74/243 < 25/81` unconditionally inside the pure zero-Mathlib Lean 4.36.0 kernel.** Zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero C++ or SAT solver dependencies, and axioms strictly within `[propext, Classical.choice, Quot.sound]`, independently replayed with `lake env leanchecker --fresh`. Erdős problem [#142](https://www.erdosproblems.com/142) remains open in this work.

## Exact scope

Write $C_n$ for the integers modulo $n$. A subset $S$ of a finite abelian group $G$ is midpoint-reducible if every nonempty subset $K \subseteq S$ contains a point $y \in K$ that is not the midpoint of two distinct points $x, z \in K$ ($x + z = 2y$, $x \neq z$). Write $M(G)$ for the maximum size of a midpoint-reducible subset of $G$, and $v_d := \inf_{m \ge 1} M((\mathbb{Z}/m\mathbb{Z})^d)/m^d$.

| Result | Domain | Evidence (v2.0.0) |
|---|---|---|
| Complete peeling is equivalent to hereditary reducibility | All 3D modular grids $(\mathbb{Z}/m\mathbb{Z})^3$ | Pure Lean 4.36.0 (`Solution.lean`) |
| Exact cap-set maximum $M(C_3^3) = 9$ with explicit witness | $C_3^3$ | Pure Lean 4.36.0 (`F3Geometry.lean`) |
| `noLine27_unconditional`: $M(C_3 \times C_3 \times C_9) \le 26$ | All reducible sets on 81 points | Pure Lean 4.36.0 (`NoLine27.lean`) |
| `noPlane76_unconditional`: `NoPlane76` (size $\le 75$ under four 9-cap corner fibres) | All eligible reducible sets on $C_3 \times C_9 \times C_9$ (243 points) | Pure Lean 4.36.0 (`Plane76/SixClosure.lean`, zero external premises) |
| `c9_cube_shatter_222_unconditional`: $M(C_9^3) \le 222$ | All reducible sets on $C_9^3$ (729 points) | Pure Lean 4.36.0 (unconditional) |
| `torus_v3_shatter_74_243_unconditional`: $243 \cdot |S| \le 74(9m)^3$ ($v_3 \le 74/243$) | All $(\mathbb{Z}/(9m)\mathbb{Z})^3$ for every integer $m \ge 1$ | Pure Lean 4.36.0 (unconditional) |

The ratio $74/243 \approx 0.30452675$ strictly improves the $25/81 = 75/243 \approx 0.30864198$ benchmark by exactly $1/243 = 3/729$ (`strict_shatter_vs_ciracioglu`, axiom-free). All eight declarations from v1.1.3 (including the legacy conditional wrappers `c9_cube_shatter_222` and `torus_v3_shatter_74_243`) are preserved byte-exact alongside the three new unconditional headline theorems (`noPlane76_unconditional`, `c9_cube_shatter_222_unconditional`, `torus_v3_shatter_74_243_unconditional`) in [Solution.lean](Solution.lean).

## Architecture of the pure-kernel `NoPlane76` proof

`TorusReducible/Plane76/` closes `Blocks.SixCoverage` and hence `NoPlane76` completely inside Lean's kernel via five verified stages:

1. **Normalization and 6,732 blocked cross cores (`Base`–`SixLines`):** Reduces any 76-point counterexample with four canonical 9-cap corner fibres to a normalized 243-point board `B` satisfying `Blocks.ListedSix B`, and verifies a nonempty 243-point midpoint core inside every one of the 6,732 listed cross configurations in `Blocks.board`.
2. **Complete 8-cap enumeration (`Cap8Data`, `Cap8Orbit0..2`, `Cap8Bridge`):** Proves `eight_caps_complete`, classifying all 63,180 eight-point caps in $\mathbb{F}_3^3$ as the union of three explicit $\mathrm{AGL}(3,3)$ orbits.
3. **63,180-bit GMP SIMD line peeling (`LineCore`, `LineSimd`, `LineShards/Shard00..23`, `LineTransport`):** Evaluates cross-fibre midpoint peeling across all 24 `(9-cap, 9-cap)` pair orbits simultaneously across all 63,180 eight-caps via GMP arbitrary-precision bit-vector arithmetic inside `decide +kernel`, extracting the exact surviving 8-cap lists for every orbit.
4. **Full $78 \times 78$ pair-orbit and diagonal transport (`OrbitData`, `JoinData`, `DiagShards/D00..D10`):** Bridges every canonical 9-cap pair across all six lines of `ListedSix` (two horizontal, two vertical, two diagonal) to its normalized orbit and certifies all 32,616 diagonal entries across 11 balanced shards.
5. **SWAR 64-bit block-broadcast join and 243-point board equivalence (`JoinClosure`, `SixClosure`):** Evaluates all 420,138 candidate diagonal pairs sharing one of the 1,647 common 8-cap centers via SWAR 64-bit block-broadcast multiplication (`bcast64`), proves an exact 1-to-1 bit-sliced match between all 6,732 survivors and `Blocks.board`, and concludes `sixCoverage_proved : Blocks.SixCoverage`, `noPlane76_unconditional`, `c9_cube_shatter_222_unconditional`, and `torus_v3_shatter_74_243_unconditional`.

## Reproduce the proof checks

Use the [pinned Lean toolchain](lean-toolchain) (`leanprover/lean4:v4.36.0`), Python 3.11 or newer, and Git. Run from the repository root:

~~~sh
lake build
python -I -B scripts/check_inventory.py
python -I -B scripts/test_claims.py
python -I -B scripts/oracle_verify.py
python -I -B scripts/audit_claims.py
lake env leanchecker --fresh TorusReducible
lake env leanchecker --fresh Solution
~~~

The [comparator selection](comparator.json) selects nine declarations from the eleven specifications in [Challenge.lean](Challenge.lean) (which contains intentional `sorry` stubs and is excluded from the proof build). Two additional theorems are audited as auxiliary results. The historical C++ programs (`verify_c3_c9_c9_7orbits.cpp`, `audit_c3_c9_c9.cpp`) remain archived as independent computational cross-checks and are no longer premises of any theorem.

## Citation and history

This is release **2.0.0**. Earlier conditional snapshots (such as [v1.1.2](https://github.com/0thernes/erdos142-torus-reducibility-v3/releases/tag/v1.1.2)) remain preserved in the release history. See [CHANGELOG.md](CHANGELOG.md), [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), and [LIMITATIONS.md](LIMITATIONS.md) for verification boundaries and AI-assistance disclosure.
