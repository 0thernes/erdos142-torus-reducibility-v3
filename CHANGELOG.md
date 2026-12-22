# Changes

## 2.0.0 · 22 December 2026

- **Discharged `NoPlane76` unconditionally inside the pure zero-Mathlib Lean 4.36.0 kernel** (`TorusReducible/Plane76/SixClosure.lean`, zero `sorry`, zero `admit`, zero `native_decide`, zero `bv_decide`, zero C++ or SAT dependencies, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- Added 61 pure-kernel `TorusReducible/Plane76/` modules covering:
  - 243-point normalization and 6,732 blocked cross midpoint cores (`Base`, `Catalogue`, `CatalogueSound`, `Codec`, `Forms`, `FormData`, `FormChecks`, `FormBridge`, `Normalize`, `NormalizedCatalogue`, `Blocks`, `Cross`, `SixLines`);
  - complete 3-orbit enumeration of all 63,180 eight-point caps in $\mathbb{F}_3^3$ (`Cap8Data`, `Cap8BasisData`, `Cap8Orbit0..2`, `Cap8Bridge`);
  - 63,180-bit GMP SIMD kernel peeling across all 24 `(9-cap, 9-cap)` pair orbits (`LineCore`, `LineSimd`, `LineShards/Shard00..23`, `LineTransport`);
  - full $78 \times 78$ pair-orbit and diagonal transport tables across 11 balanced diagonal shards (`OrbitData`, `JoinData`, `DiagShards/D00..D10`);
  - SWAR 64-bit block-broadcast multiplication join across all 420,138 candidate diagonal pairs and exact 243-point bit-sliced bijection onto `Blocks.board` (`JoinClosure`, `SixClosure`).
- Added three new unconditional Palomar headline theorems in `Challenge.lean` and `Solution.lean` (`noPlane76_unconditional`, `c9_cube_shatter_222_unconditional`, `torus_v3_shatter_74_243_unconditional`) while retaining all 8 prior declarations byte-exact (9 selected + 2 auxiliary = 11 audited theorems).
- Upgraded toolchain to Lean `v4.36.0`, updated `comparator.json`, `VerifyAxioms.lean`, `scripts/audit_claims.py`, `scripts/test_claims.py`, `paper/main.tex`, `paper/main.pdf`, and `CHECKSUMS.sha256`.

## 1.1.3-dev · 20 December 2026

- Corrected the domain of the local plane premise and distinguished it from the unconditional line theorem.
- Separated the seven-orbit computation from the single-orbit audit.
- Added checks for six selected and two auxiliary declarations, wrapped axiom reports and a paired Lean control.

## Earlier releases

See the [release history](https://github.com/0thernes/erdos142-torus-reducibility-v3/releases) for previous versions and their original assets.
