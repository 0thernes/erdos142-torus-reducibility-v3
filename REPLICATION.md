# Replication guide

Use Git, Python 3.11 or later, and Elan with Lean 4.35.0. Install the pinned toolchain before working offline. Run from the repository root. For an independent run, start from a fresh checkout and record the commit returned by the first command.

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

The [inventory](CHECKSUMS.sha256) covers tracked files other than itself. Compare its commit with a trusted publication before relying on the hashes. A digest cannot authenticate the author. The Python oracle enumerates all 2,106 nine-point caps, checks the plane counts and off-cap degrees, tests explicit C₅² examples and checks 27 sample lifts. It compares two source hashes without running either C++ program. The new report goes to .lake/audit/oracle_report.json. The older reports under audit_artifacts are historical.

The [audit](scripts/audit_claims.py) checks eight Lean reports and runs a positive and negative control. The optional argument --saved-output audit_artifacts/verify_axioms_output.txt parses old output only. This option skips Lean compilation and the controls.

## Optional extended verification

Run python -B scripts/verify_six_kernels.py with the additional executables leanchecker-paranoid, leanexport, con-leche, con-ron and nanoda_bin on the Lake environment path. Missing required tools or nonzero exits leave an incomplete report at .lake/audit/extended.json. The optional lean4lean result is recorded separately. A failure due to an incompatible header cannot be counted as a pass.

## External computation

Use a C++20 compiler with threading support. Capture complete output and inspect the individual orbit counters. Run these commands from a shell that stops on failure.

~~~sh
set -eu
g++ -O3 -std=c++20 -pthread verify_c3_c9_c9_7orbits.cpp -o seven
g++ -O3 -std=c++20 audit_c3_c9_c9.cpp -o raw
./seven > seven.log
./raw > raw.log
~~~

The seven orbit rows should sum to 251,666,838 K4 tuples with zero FULL76. The raw auditor checks 200 comparisons and orbit zero with 2,916 five-fibre hits, 729 passing each separate side, zero passing both. The programs print counts. A zero exit by itself does not establish these values. This computation is separate from the Lean proof and default workflow.

## Paper

From the paper directory run **tectonic --keep-intermediates --keep-logs main.tex** with the necessary TeX bundle available. Read the log for unresolved references. The working PDF corresponds to main.tex. The arxiv_submission.tar.gz file preserves an older submission package and should not be used as the working source. No acceptance or publication by a journal is implied.
