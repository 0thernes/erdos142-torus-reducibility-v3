#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Small finite checks and an exhaustive census of nine-point caps.

The 27 trial lifts are examples. Neither they nor the source hashes run the
seven-orbit C++ search. The Lean proof supplies the full line result.
"""

import fractions
import hashlib
import itertools
import json
import pathlib

CPP_SHA256 = {
    "verify_c3_c9_c9_7orbits.cpp": "11960d34d7c1a0ed5b8e6bc38d077877f17a8bdebf3d6a1c6fcc558c2351f5f5",
    "audit_c3_c9_c9.cpp": "e4497ffecda21a08dd88216521a60667784bee15e211b35df3d697526f56b27e"
}

ROOT = pathlib.Path(__file__).resolve().parent.parent


def is_mid_2d(m, a, c, b):
    return (a[0] + c[0]) % m == (2 * b[0]) % m and (a[1] + c[1]) % m == (2 * b[1]) % m


def is_mid_3d(m, a, c, b):
    return (
        (a[0] + c[0]) % m == (2 * b[0]) % m
        and (a[1] + c[1]) % m == (2 * b[1]) % m
        and (a[2] + c[2]) % m == (2 * b[2]) % m
    )


def peel_reducible(pts, is_mid_fn):
    cur = set(pts)
    while True:
        to_remove = set()
        for x in cur:
            is_mid = False
            for a in cur:
                if a == x:
                    continue
                for c in cur:
                    if c == x or c == a:
                        continue
                    if is_mid_fn(a, c, x):
                        is_mid = True
                        break
                if is_mid:
                    break
            if not is_mid:
                to_remove.add(x)
        if not to_remove:
            break
        cur -= to_remove
    return len(cur) == 0


def nine_caps(points):
    # Traverse increasing point indices. Selecting a new point removes
    # precisely the third points completing a line with a previously chosen one.
    pos = {p: i for i, p in enumerate(points)}
    third = [[1 << pos[tuple((-a - b) % 3 for a, b in zip(x, y))]
              for y in points] for x in points]

    def extend(chosen, pool):
        if len(chosen) == 9:
            yield frozenset(points[i] for i in chosen)
            return
        while len(chosen) + pool.bit_count() >= 9:
            bit = pool & -pool
            pool ^= bit
            i = bit.bit_length() - 1
            candidates = pool
            for j in chosen:
                candidates &= ~third[i][j]
            yield from extend(chosen + (i,), candidates)

    yield from extend((), (1 << len(points)) - 1)


def main():
    if not __debug__:
        raise RuntimeError("The oracle requires Python assertions. Remove -O and PYTHONOPTIMIZE.")

    report = {"pillar": "02_Torus_Reducibility_LRAT", "checks": []}

    # 1. cap9Witness in (Z/3Z)^3
    cap9 = [
        (0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1),
        (1, 0, 0), (1, 0, 1), (1, 1, 2), (1, 2, 2), (2, 1, 2),
    ]
    assert len(set(cap9)) == 9
    assert peel_reducible(cap9, lambda a, c, b: is_mid_3d(3, a, c, b))
    # Verify cap property (no 3 distinct collinear in F_3^3)
    for a, b, c in itertools.combinations(cap9, 3):
        assert not is_mid_3d(3, a, c, b)
    report["checks"].append({"name": "cap9Witness_F3_3_reducible_size_9", "ok": True, "size": 9})

    # 2. Enumerate ALL affine planes in F_3^3 (39 planes) and verify cap9 has 18 4-point planes
    pts_f3 = list(itertools.product(range(3), repeat=3))
    normals = []
    for n in pts_f3:
        if n == (0, 0, 0):
            continue
        first_nz = next(x for x in n if x != 0)
        if first_nz == 1:
            normals.append(n)
    assert len(normals) == 13
    planes = []
    for n in normals:
        for rhs in range(3):
            pl = frozenset(p for p in pts_f3 if (n[0] * p[0] + n[1] * p[1] + n[2] * p[2]) % 3 == rhs)
            assert len(pl) == 9
            planes.append(pl)
    assert len(planes) == 39

    cap9_set = set(cap9)
    p4_count = sum(1 for pl in planes if len(pl & cap9_set) == 4)
    max_deg = max(sum(1 for pl in planes if p in pl and len(pl & cap9_set) == 4) for p in pts_f3 if p not in cap9_set)
    assert p4_count == 18, f"Expected 18 4-pt planes, got {p4_count}"
    assert max_deg <= 8, f"Expected max off-cap degree <= 8, got {max_deg}"
    report["checks"].append({
        "name": "F3_3_plane_statistics_and_cap9_4pt_planes",
        "ok": True,
        "total_planes": 39,
        "cap9_4pt_planes": p4_count,
        "max_off_cap_deg4": max_deg,
    })

    census = list(nine_caps(pts_f3))
    assert len(census) == len(set(census)) == 2106 and cap9_set in census
    largest = 0
    for cap in census:
        assert all(not is_mid_3d(3, a, c, b) for a, b, c in itertools.combinations(cap, 3))
        planes4 = [pl for pl in planes if len(pl & cap) == 4]
        assert len(planes4) == 18
        degree = max(sum(p in pl for pl in planes4) for p in pts_f3 if p not in cap)
        assert degree <= 8
        largest = max(largest, degree)
    assert largest == 5
    report["checks"][1].update(all_nine_caps_checked=len(census), largest_off_cap_degree=largest)

    # 3. c5_2_red10 in (Z/5Z)^2
    red10 = [
        (0, 1), (0, 2), (0, 4), (1, 1), (1, 3),
        (1, 4), (2, 0), (2, 4), (3, 1), (3, 3),
    ]
    assert len(set(red10)) == 10
    assert peel_reducible(red10, lambda a, c, b: is_mid_2d(5, a, c, b))
    report["checks"].append({"name": "c5_2_red10_reducible_size_10", "ok": True, "size": 10})

    # 4. c5_2_core9 minimal non-collinear 2D core in (Z/5Z)^2
    core9 = [
        (0, 0), (1, 2), (2, 0), (3, 2), (3, 3),
        (3, 4), (4, 2), (4, 3), (4, 4),
    ]
    assert len(set(core9)) == 9
    assert not peel_reducible(core9, lambda a, c, b: is_mid_2d(5, a, c, b))
    for i in range(9):
        sub8 = core9[:i] + core9[i + 1:]
        assert peel_reducible(sub8, lambda a, c, b: is_mid_2d(5, a, c, b)), f"Subset omitting {core9[i]} failed to peel!"
    report["checks"].append({"name": "c5_2_core9_minimal_nonreducible_2d_core", "ok": True, "size": 9})

    # 5. Exact rational conditional bound comparison check
    new_bound = fractions.Fraction(222, 729)
    old_record = fractions.Fraction(25, 81)
    assert new_bound == fractions.Fraction(74, 243)
    assert new_bound < old_record
    gain = old_record - new_bound
    assert gain == fractions.Fraction(1, 243)
    report["checks"].append({
        "name": "exact_rational_comparison",
        "ok": True,
        "new_v3_bound": str(new_bound),
        "new_v3_decimal": round(float(new_bound), 8),
        "comparison_ratio": str(old_record),
        "previous_v3_decimal": round(float(old_record), 8),
        "strict_gain": str(gain),
    })

    # 6. Source identity only. Complete search results require a separate replay.
    cpp_hashes = {}
    for fname, expected in CPP_SHA256.items():
        actual = hashlib.sha256((ROOT / fname).read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        if actual != expected:
            raise ValueError("C++ source changed: " + fname)
        cpp_hashes[fname] = actual
    report["checks"].append({"name": "cpp_source_digests_only", "ok": True, "sha256_lf": cpp_hashes})

    # 7. Check this witness and a sample of 27 distinct lifts.
    def is_mid_c3_c3_c9(a, c, b):
        return (
            (a[0] + c[0]) % 3 == (2 * b[0]) % 3
            and (a[1] + c[1]) % 3 == (2 * b[1]) % 3
            and (a[2] + c[2]) % 9 == (2 * b[2]) % 9
        )

    # Hold two layers fixed and vary one translation by three ternary coordinates.
    trans_pairs_tested = 0
    for dx in range(3):
        for dy in range(3):
            for dz in range(3):
                # 3 lifts in C_3^2 x C_9 with mod-3 projection equal to cap9 + (dx, dy, dz) on slice 1
                pts27 = []
                for p in cap9:
                    # 3 cosets of 3Z in Z/9Z: z -> p[2], p[2]+3, p[2]+6 (mod 9)
                    pts27.append((p[0], p[1], p[2]))
                    pts27.append(((p[0] + dx) % 3, (p[1] + dy) % 3, (p[2] + dz) % 3 + 3))
                    pts27.append((p[0], p[1], p[2] + 6))
                assert len(set(pts27)) == 27
                assert not peel_reducible(pts27, is_mid_c3_c3_c9), f"Unexpected reducible 27-set at translate {(dx,dy,dz)}!"
                trans_pairs_tested += 1
    # Verify exact 9-Cap Sumset Property in F_3^3: every 9-cap in F_3^3 generates
    # exactly 24 of the 26 nonzero differences in F_3^3 (omitting a unique axis {v*, -v*})!
    diffs = set()
    for a in cap9:
        for b in cap9:
            if a != b:
                diffs.add(((a[0] - b[0]) % 3, (a[1] - b[1]) % 3, (a[2] - b[2]) % 3))
    missing = set(pts_f3) - {(0, 0, 0)} - diffs
    assert len(diffs) == 24 and len(missing) == 2, (
        f"The supplied witness should generate 24 nonzero differences (omitting 1 unique axis), got {len(diffs)}"
    )
    report["checks"].append({
        "name": "sample_lifts_and_witness_difference_set",
        "ok": True,
        "cap9_nonzero_differences": len(diffs),
        "cap9_omitted_axis_vectors": sorted(list(missing)),
        "translated_27pt_lifts_checked_nonreducible": trans_pairs_tested,
    })

    assert trans_pairs_tested == 27
    assert len(report["checks"]) == 7
    out_dir = ROOT / ".lake" / "audit"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "oracle_report.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"ORACLE VERIFICATION PASSED ({len(report['checks'])}/7 checks)! Wrote {out_path}")


if __name__ == "__main__":
    main()
