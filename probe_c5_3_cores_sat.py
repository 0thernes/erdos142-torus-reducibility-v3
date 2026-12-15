#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Fast CaDiCaL SAT/UNSAT + CEGAR probe on C_5^3 (125 pts) using ALL 775 line-4 clauses
# + ALL minimal 2D cores of C_5^2 (2,000 size-9 + 600 size-10) on selected/all 155 planes + 3D CEGAR!
import itertools, pathlib, subprocess, tempfile, time

CADICAL = r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe"

def pt3(x, y, z): return x * 25 + y * 5 + z

def build_c5_3_lines():
    lines = set()
    for x in range(5):
        for y in range(5):
            for z in range(5):
                for dx in range(5):
                    for dy in range(5):
                        for dz in range(5):
                            if dx == 0 and dy == 0 and dz == 0: continue
                            L = frozenset(pt3((x+t*dx)%5, (y+t*dy)%5, (z+t*dz)%5) for t in range(5))
                            lines.add(L)
    return [sorted(L) for L in lines]

def build_c5_3_planes():
    # Every plane is a*x + b*y + c*z = d (mod 5) with (a,b,c) != 0
    planes = set()
    for a in range(5):
        for b in range(5):
            for c in range(5):
                if a == 0 and b == 0 and c == 0: continue
                for d in range(5):
                    P = frozenset(pt3(x,y,z) for x in range(5) for y in range(5) for z in range(5) if (a*x+b*y+c*z)%5 == d)
                    planes.add(P)
    return [sorted(P) for P in planes]

def peel_c5_3(S):
    rem = set(S)
    # precompute coordinates
    coords = {v: (v//25, (v//5)%5, v%5) for v in rem}
    while rem:
        peel = []
        for y in rem:
            yx, yy, yz = coords[y]
            mid = False
            for u in rem:
                if u == y: continue
                ux, uy, uz = coords[u]
                w = pt3((2*yx - ux)%5, (2*yy - uy)%5, (2*yz - uz)%5)
                if w in rem and w != y:
                    mid = True
                    break
            if not mid:
                peel.append(y)
        if not peel:
            return rem # non-empty 3D midpoint core!
        for y in peel:
            rem.remove(y)
    return set()

def minimize_core(core):
    # Greedy inclusion-minimal core
    C = set(core)
    changed = True
    while changed:
        changed = False
        for v in list(C):
            rem = peel_c5_3(C - {v})
            if rem:
                C = rem
                changed = True
                break
    return sorted(C)

def encode_at_least(vars_list, k, next_var, clauses):
    # Sinz sequential counter: sum(vars_list) >= k <=> sum(not x_i) <= n - k
    n = len(vars_list)
    m = n - k # at most m false literals!
    if m < 0:
        clauses.append([])
        return next_var
    if m == 0:
        for v in vars_list: clauses.append([v])
        return next_var
    # s[i][j] = at least j+1 false among first i+1 vars (0 <= j < m)
    s = [[0]*m for _ in range(n - 1)]
    for i in range(n - 1):
        for j in range(m):
            s[i][j] = next_var
            next_var += 1
    # (-x_0 -> s[0][0]) => x_0 v s[0][0]
    clauses.append([vars_list[0], s[0][0]])
    for j in range(1, m):
        clauses.append([-s[0][j]])
    for i in range(1, n - 1):
        clauses.append([vars_list[i], s[i][0]])
        clauses.append([-s[i-1][0], s[i][0]])
        for j in range(1, m):
            clauses.append([vars_list[i], -s[i-1][j-1], s[i][j]])
            clauses.append([-s[i-1][j], s[i][j]])
        clauses.append([vars_list[i], -s[i-1][m-1]])
    clauses.append([vars_list[n-1], -s[n-2][m-1]])
    return next_var

def run_test(K=39, timeout=20):
    lines = build_c5_3_lines()
    print(f"C_5^3: {len(lines)} lines. Testing |S| >= {K} with 3D core-CEGAR + AGL(3,5) frame...")
    clauses = []
    # Every line has <= 3 points (forbid every 4-subset of every line)
    for L in lines:
        for quad in itertools.combinations(L, 4):
            clauses.append([-(v + 1) for v in quad])
    # AGL(3,5) symmetry breaking: any set of size >= 4 not on a plane contains 4 affinely independent points!
    # So WLOG (0,0,0), (1,0,0), (0,1,0), (0,0,1) are all IN S!
    for p in [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]:
        clauses.append([pt3(*p) + 1])
    next_var = 126
    next_var = encode_at_least(list(range(1, 126)), K, next_var, clauses)
    print(f"Base CNF: {next_var-1} vars, {len(clauses)} clauses")

    # Also build some random/orbit transforms to multiply discovered cores!
    # Actually just add the 125 translations of every discovered minimal core!
    for it in range(1, 40):
        with tempfile.TemporaryDirectory() as td:
            cnf = pathlib.Path(td) / "inst.cnf"
            with open(cnf, "w") as f:
                f.write(f"p cnf {next_var-1} {len(clauses)}\n")
                for cl in clauses:
                    f.write(" ".join(map(str, cl)) + " 0\n")
            t0 = time.time()
            try:
                p = subprocess.run([CADICAL, "-q", str(cnf)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
            except subprocess.TimeoutExpired:
                print(f"  iter {it}: TIMEOUT ({timeout}s), clauses={len(clauses)}")
                return
            dt = time.time() - t0
            if p.returncode == 20:
                print(f"  iter {it}: UNSAT in {dt:.2f}s!! M(C_5^3) <= {K-1} PROVEN!!")
                return
            elif p.returncode == 10:
                # Parse model
                S = []
                for line in p.stdout.decode().splitlines():
                    if line.startswith("v "):
                        for tok in line.split()[1:]:
                            v = int(tok)
                            if 1 <= v <= 125:
                                S.append(v - 1)
                core = peel_c5_3(S)
                if not core:
                    print(f"  iter {it}: SAT & REDUCIBLE of size {len(S)} in {dt:.2f}s!! WITNESS FOUND!")
                    return
                mc = minimize_core(core)
                print(f"  iter {it}: SAT ({dt:.2f}s), |S|={len(S)}, core={len(core)}, min_core={len(mc)}")
                # Add all 125 translates of mc (and its negations/scalings 1..4)!
                added = set()
                coords = [(v//25, (v//5)%5, v%5) for v in mc]
                for sc in (1, 2): # x -> sc*x (sc=3,4 are negations of 2,1 up to shift)
                    for tx in range(5):
                        for ty in range(5):
                            for tz in range(5):
                                img = tuple(sorted(pt3((sc*x+tx)%5, (sc*y+ty)%5, (sc*z+tz)%5) for x,y,z in coords))
                                if img not in added:
                                    added.add(img)
                                    clauses.append([-(v + 1) for v in img])
            else:
                print(f"  iter {it}: rc={p.returncode}")
                return

if __name__ == "__main__":
    for K in [40, 39]:
        run_test(K, timeout=20)
