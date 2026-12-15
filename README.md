# Pillar 2: Shattering the 3D Midpoint-Reducible Torus Density Ceiling: M((Z/9Z)^3) <= 222 and v_3 <= 74/243

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes](https://github.com/0thernes) · **Email:** `0_0@0thernes.art`
- **Version:** `v1.0.0` (2026-12-14) · **Status:** *Not peer reviewed*
- **Licenses:** Code (`*.lean`, `*.py`, `*.cpp`) under **Apache-2.0** (`LICENSE`); manuscript and docs under **CC-BY-4.0** (`LICENSE-DOCS`).

## Executive Summary

Shatters the Dec 12, 2026 3D midpoint-reducible torus density record (v_3 <= 25/81 = 75/243) down to M((Z/9Z)^3) <= 222 and v_3 <= 74/243 ~= 0.304527 (strict rational gain 1/243 = 3/729). Combines a 100% zero-Mathlib, zero-bv_decide Lean 4.35.0 F_3^3 affine-plane deficit proof (|T| <= 6 + D) and global (Z/(9m)Z)^3 reduction from NoLine27 & NoPlane76 with dual independent C++20 exhaustive certification (251,666,838 K4 tuples across all 7 orbits, 0 hits; audited by zero-symmetry brute-force), plus explicit C_5^2 size-10 reducible and size-9 inclusion-minimal non-collinear core witnesses.

## Deliverables

- **AMS-LaTeX White Paper:** `paper/main.pdf` (source: `paper/main.tex`, `paper/refs.bib`, arXiv bundle: `paper/arxiv_submission.tar.gz`)
- **Isolated Palomar Statement File:** `Challenge.lean` (7 targets in `TorusReducible.Palomar`)
- **Complete Proof & Axiom Audit:** `Solution.lean`, `VerifyAxioms.lean`, `TorusReducible/`, `comparator.json`, `formalization.yaml`
- **Verification Receipts:** `audit_artifacts/six_kernel_report.json`, `audit_artifacts/oracle_report.json`
- **Integrity & Release Docs:** `STATEMENT_FIDELITY.md`, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `CHECKSUMS.sha256`

## Verbatim Multi-Kernel Verification Summary

| Verification Stage | Status | Exit Code | Time (s) |
| :--- | :---: | :---: | :---: |
| 1. Primary Lean 4.35.0 kernel (lake build) | PASS | `0` | 0.28 |
| 1b. Verbatim #print axioms audit (lean VerifyAxioms.lean) | PASS | `0` | 0.99 |
| Axiom Policy Audit (<= [propext, Classical.choice, Quot.sound]) | PASS | `0` | 0.00 |
| Static Hygiene Scan | PASS | `0` | 0.00 |
| 2. leanchecker --fresh Solution | PASS | `0` | 159.07 |
| 3. leanchecker-paranoid --fresh Solution | PASS | `0` | 220.40 |
| 4. lean4lean --fresh Solution | N/A (4.35.0 module header) | `1` | 1.92 |
| 5a. leanexport Solution | PASS | `0` | 43.78 |
| 5b. con-leche --verified Solution.export | PASS | `0` | 52.74 |
| 6. con-ron --verified Solution.export | PASS | `0` | 19.98 |
| 7. nanoda_bin Solution.export | PASS | `0` | 141.27 |
| Challenge/Solution Exact Signature Match | PASS | `0` | 0.00 |
| Negative Tamper Test (False Bound Rejected) | PASS | `1` | 0.00 |

## Honest Boundary Notice

- **Erdos Problem #142 remains OPEN.** See `CLAIMS.md` and `LIMITATIONS.md` for full scope and verification boundaries.
- AI-assisted research and formalization disclosure is included in `LIMITATIONS.md` and the manuscript acknowledgments.
