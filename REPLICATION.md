# Offline Replication Guide — Pillar 2 (`02_Torus_Reducibility_LRAT`)

All formal proofs and papers build 100% offline with zero Mathlib download required.

## Prerequisites

- Lean `4.35.0` toolchain (`lean`, `lake`, `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`)
- Python 3.11+ (stdlib only)
- Tectonic (`tectonic.exe`) or standard TeX Live / AMS-LaTeX for compiling `paper/main.tex`

## Step-by-Step Verification

### 1. Build Lean 4.35.0 Library and Audit Axioms

```powershell
lake build
lean VerifyAxioms.lean
```

Expected: `0` errors, `0` warnings; every target in `VerifyAxioms.lean` depends strictly
on a subset of `[propext, Classical.choice, Quot.sound]`.

### 2. Full Multi-Kernel Audit, Signature Check, and Live Negative Tamper Test

```powershell
python -u scripts/verify_six_kernels.py
```

Writes `audit_artifacts/six_kernel_report.json`. Note that bundled `lean4lean` reports
`incompatible header` on Lean 4.35.0 `module` `.olean` files (`N/A`); all five other
independent kernels (`lean`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`,
`con-ron --verified`, `nanoda_bin`) must exit `0`.

### 3. Independent Exact Python Oracle

```powershell
python -u scripts/oracle_verify.py
```

Writes `audit_artifacts/oracle_report.json`.

### 4. Dual Independent C++20 Exhaustive Certificates (`NoLine27` & `NoPlane76`)

```powershell
# Orbit-compressed 7-orbit bitset exhaustor (251,666,838 K4 tuples, ~42s on 24 threads)
g++ -O3 -std=c++20 -pthread verify_c3_c9_c9_7orbits.cpp -o verify_c3_c9_c9_7orbits.exe
./verify_c3_c9_c9_7orbits.exe

# Independent zero-symmetry brute-force raw mod-9 auditor (~133s)
g++ -O3 -std=c++20 audit_c3_c9_c9.cpp -o audit_c3_c9_c9.exe
./audit_c3_c9_c9.exe
```

### Recompile AMS-LaTeX White Paper

```powershell
cd paper
tectonic --keep-intermediates --keep-logs main.tex
```

### Verify Cryptographic Checksums

```powershell
Get-Content CHECKSUMS.sha256 | ForEach-Object {
  $h, $f = $_ -split '  ', 2
  $actual = (Get-FileHash -Algorithm SHA256 -LiteralPath $f).Hash.ToLower()
  if ($actual -ne $h) { throw "MISMATCH: $f" }
}
```
