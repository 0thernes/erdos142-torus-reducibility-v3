# Midpoint-reducible sets in three dimensions

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID](https://orcid.org/0009-0006-8168-9648) · [Apache 2.0](LICENSE) · Unrefereed research

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Claims](CLAIMS.md) · [Reproduction](REPLICATION.md) · [Limitations](LIMITATIONS.md) · [Release history](https://github.com/0thernes/erdos142-torus-reducibility-v3/releases)

**Lean proves the line bound of 26 unconditionally.** The cube bound of 222 and the density bound of 74/243 depend on one finite premise in Lean. The companion computation tests that premise. Erdős problem [#142](https://www.erdosproblems.com/142) remains open in this work.

## Exact scope

Write Cₙ for the integers modulo n. A set is midpoint-reducible if every nonempty subset contains a point which is not the midpoint of two distinct points in that subset. Write M(G) for the maximum size on a finite group G.

| Result | Domain | Evidence |
|---|---|---|
| Complete peeling is equivalent to hereditary reducibility | Three-dimensional modular grids | Lean |
| Maximum 9 with an explicit witness | C₃³ | Lean |
| `NoLine27` gives M(C₃ × C₃ × C₉) ≤ 26 | All reducible sets on 81 points | [Lean proof](TorusReducible/NoLine27.lean) |
| `NoPlane76` gives size ≤ 75 | Reducible sets on C₃ × C₉ × C₉ **with the four specified fibres of size nine** | [Seven-orbit search](verify_c3_c9_c9_7orbits.cpp) and [partial independent audit](audit_c3_c9_c9.cpp) |
| M(C₉³) ≤ 222 | C₉³ | Lean assuming `NoPlane76` |
| 243 times the size is at most 74(9m)³ | $(\mathbb Z/(9m)\mathbb Z)^3$ for positive m | Lean assuming `NoPlane76` |

The four residues of the last two coordinates modulo three are (0,0), (0,1), (1,0), (1,1). The local size bound of 75 has this premise. See the [actual definitions and theorems](Solution.lean). The ratio 74/243 is smaller than 25/81 by exactly 1/243. This comparison gives no claim of priority.

## Reproduce the proof checks

Use the [pinned Lean toolchain](lean-toolchain), Python 3.11 or newer and Git. Run from the repository root.

~~~sh
lake build
python -I -B scripts/test_claims.py
python -I -B scripts/audit_claims.py
lake env leanchecker --fresh TorusReducible
lake env leanchecker --fresh Solution
~~~

The [comparator selection](comparator.json) contains six declarations. Two additional theorems are audited locally. The [statement file](Challenge.lean) contains eight intentional placeholders and is separate from the proof modules. The [fidelity review](STATEMENT_FIDELITY.md) describes what the scripts compare and what would falsify a check.

## What remains in Lean

The [independent study](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ac42fb1721d1c834c589015028378a1b15fb5640/lab/torus_plane76) reproduces the obstruction with two enumeration modes sharing code. Its [six-line route](https://github.com/0thernes/erdos-142-frontier-dossier/tree/ac42fb1721d1c834c589015028378a1b15fb5640/lab/torus_plane76/cross) checks a nonempty midpoint core in every one of 6,732 listed crosses. It still requires `SixCoverage`, the inclusion of every eligible normalized configuration in that list in the sense specified by [the Lean statement](https://github.com/0thernes/erdos-142-frontier-dossier/blob/ac42fb1721d1c834c589015028378a1b15fb5640/lab/torus_plane76/cross/SixLines.lean). This is a route to discharging `NoPlane76`.

## Citation and history

This is development version **1.1.3-dev**. The [v1.1.2 snapshot](https://github.com/0thernes/erdos142-torus-reducibility-v3/releases/tag/v1.1.2) is a separate release. Cite the full Git revision for development results. [Changes](CHANGELOG.md) distinguish the working edition from earlier verification reports. See [AI assistance and scope](LIMITATIONS.md).
