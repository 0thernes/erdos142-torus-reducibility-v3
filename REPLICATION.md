# Replication guide

Use Git, Python 3.11 or later, and Elan with Lean **4.36.0** (`lean-toolchain`). Install the pinned toolchain before working offline. Run from the repository root. For an independent run, start from a fresh checkout and record the commit returned by the first command.

~~~sh
git rev-parse HEAD
python -I -B scripts/check_inventory.py
python -I -B scripts/test_claims.py
python -I -B scripts/oracle_verify.py
lake build
python -I -B scripts/audit_claims.py
lake env leanchecker --fresh TorusReducible
lake env leanchecker --fresh Solution
~~~

The [inventory](CHECKSUMS.sha256) covers every tracked file other than itself. Compare its commit with a trusted publication before relying on the hashes. The Python oracle (`scripts/oracle_verify.py`) independently enumerates all 2,106 nine-point caps, checks the plane counts and off-cap degrees, tests explicit $C_5^2$ examples, and checks 27 sample lifts, writing `.lake/audit/oracle_report.json`.

The [audit](scripts/audit_claims.py) runs [VerifyAxioms.lean](VerifyAxioms.lean) on all eleven declarations (9 selected + 2 auxiliary), enforces axioms strictly within `[propext, Classical.choice, Quot.sound]` (zero axioms for `strict_shatter_vs_ciracioglu`), verifies byte-exact signature alignment with [Challenge.lean](Challenge.lean), and runs positive/negative Lean controls. The optional `--saved-output audit_artifacts/verify_axioms_output.txt` flag parses the saved transcript only without invoking Lean.

## Historical C++ cross-checks (optional; no longer premises)

In v2.0.0, `NoPlane76` is proved unconditionally inside the pure Lean 4.36.0 kernel. The earlier C++20 programs remain available as optional independent computational cross-checks:

~~~sh
set -eu
g++ -O3 -std=c++20 -pthread verify_c3_c9_c9_7orbits.cpp -o seven
g++ -O3 -std=c++20 audit_c3_c9_c9.cpp -o raw
./seven > seven.log
./raw > raw.log
~~~

## Paper

From the `paper/` directory run `tectonic --keep-intermediates --keep-logs main.tex` with the TeX bundle available and check `main.log` for zero warnings and zero unresolved references. `paper/main.pdf` and `paper/arxiv_submission.tar.gz` correspond to `paper/main.tex` at release `2.0.0`. No journal acceptance or external peer review is implied.
