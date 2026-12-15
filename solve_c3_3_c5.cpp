// SPDX-License-Identifier: Apache-2.0
// Exhaustive 3D Torus Solver on C_3^3 x C_5 = C_3 x C_3 x C_15 (135 pts = 5 fibres of C_3^3)!
// Target: shatter Ciracioglu's world record v_3 <= 25/81 = 0.308642 (e.g. M <= 41 => 41/135 = 0.303704)!
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <unordered_set>

using namespace std;

inline int idx3(int x, int y, int z) { return x * 9 + y * 3 + z; }

vector<array<int, 3>> lines3;
vector<uint32_t> caps9, caps8;
uint32_t partner3[27][27];
vector<array<int, 27>> agl3_stab; // stabilizer of caps9[0] in AGL(3,3)

void init_c3_3() {
    unordered_set<uint32_t> seen;
    for (int u = 0; u < 27; u++) {
        int ux=u/9, uy=(u/3)%3, uz=u%3;
        for (int v = u+1; v < 27; v++) {
            int vx=v/9, vy=(v/3)%3, vz=v%3;
            int w = idx3((6-ux-vx)%3, (6-uy-vy)%3, (6-uz-vz)%3);
            if (v < w) {
                uint32_t m = (1u<<u)|(1u<<v)|(1u<<w);
                if (seen.insert(m).second) lines3.push_back({u,v,w});
            }
        }
    }
    int pt_lines[27][13], pt_lcnt[27]={0};
    for (int i=0;i<(int)lines3.size();i++) for (int p:lines3[i]) pt_lines[p][pt_lcnt[p]++]=i;
    int locc[120]={0};
    auto dfs = [&](auto& self, int v, uint32_t cur, int sz) -> void {
        if (sz + (27-v) < 8) return;
        if (v == 27) {
            if (sz == 9) caps9.push_back(cur);
            else if (sz == 8) caps8.push_back(cur);
            return;
        }
        bool ok = true;
        for (int k=0;k<13;k++) if (locc[pt_lines[v][k]] >= 2) { ok=false; break; }
        if (ok) {
            for (int k=0;k<13;k++) locc[pt_lines[v][k]]++;
            self(self, v+1, cur|(1u<<v), sz+1);
            for (int k=0;k<13;k++) locc[pt_lines[v][k]]--;
        }
        self(self, v+1, cur, sz);
    };
    dfs(dfs, 0, 0u, 0);

    for (int py = 0; py < 27; py++) {
        int yx=py/9, yy=(py/3)%3, yz=py%3;
        for (int pa = 0; pa < 27; pa++) {
            int ax=pa/9, ay=(pa/3)%3, az=pa%3;
            partner3[py][pa] = (1u << idx3((2*yx-ax+3)%3, (2*yy-ay+3)%3, (2*yz-az+3)%3));
        }
    }
}

// Compute exact AGL(3,3) orbit count of caps9 AND stabilizer of caps9[0]!
int compute_agl3_orbits_and_stab(uint32_t m0) {
    // Generate all 11,232 elements of GL(3,3)
    vector<array<int, 9>> gl3;
    for (int a00=0;a00<3;a00++) for (int a01=0;a01<3;a01++) for (int a02=0;a02<3;a02++)
    for (int a10=0;a10<3;a10++) for (int a11=0;a11<3;a11++) for (int a12=0;a12<3;a12++)
    for (int a20=0;a20<3;a20++) for (int a21=0;a21<3;a21++) for (int a22=0;a22<3;a22++) {
        int det = a00*(a11*a22-a12*a21) - a01*(a10*a22-a12*a20) + a02*(a10*a21-a11*a20);
        if ((det % 3 + 3) % 3 != 0) gl3.push_back({a00,a01,a02,a10,a11,a12,a20,a21,a22});
    }
    cout << "|GL(3,3)| = " << gl3.size() << "\n" << flush;
    unordered_set<uint32_t> orbit;
    for (const auto& M : gl3) {
        for (int tx=0;tx<3;tx++) for (int ty=0;ty<3;ty++) for (int tz=0;tz<3;tz++) {
            uint32_t nm = 0, tmp = m0;
            while (tmp) {
                int p = __builtin_ctz(tmp); tmp &= tmp - 1;
                int x=p/9, y=(p/3)%3, z=p%3;
                int nx = (M[0]*x + M[1]*y + M[2]*z + tx) % 3;
                int ny = (M[3]*x + M[4]*y + M[5]*z + ty) % 3;
                int nz = (M[6]*x + M[7]*y + M[8]*z + tz) % 3;
                nm |= (1u << idx3(nx, ny, nz));
            }
            orbit.insert(nm);
            if (nm == m0) {
                array<int, 27> perm;
                for (int x=0;x<3;x++) for (int y=0;y<3;y++) for (int z=0;z<3;z++) {
                    int nx = (M[0]*x + M[1]*y + M[2]*z + tx) % 3;
                    int ny = (M[3]*x + M[4]*y + M[5]*z + ty) % 3;
                    int nz = (M[6]*x + M[7]*y + M[8]*z + tz) % 3;
                    perm[idx3(x,y,z)] = idx3(nx,ny,nz);
                }
                agl3_stab.push_back(perm);
            }
        }
    }
    cout << "Orbit size of caps9[0] under AGL(3,3): " << orbit.size()
         << " (out of " << caps9.size() << "), |Stab(m0)| = " << agl3_stab.size() << "\n" << flush;
    return (int)orbit.size();
}

// Fast exact peeling on 4 fibres {0, 1, 2, 3} of C_3^3 x C_5 (pairs: 0:(2,3), 1:(0,2), 2:(1,3), 3:(0,1))!
// Precompute `covered(ma, mb)` bitmask = set of py in C_3^3 that have (pa in ma, pb in mb) with pa+pb = 2*py!
// Wait: in F_3^3, 2*py = -py (mod 3), so pa + pb = 2*py <=> py = -(pa + pb) = 2*(pa + pb) (mod 3)!!
// Let's precompute `mid3[pa][pb] = 2*(pa+pb) mod 3` (27x27 table of 0..26)!!
uint8_t mid3[27][27];
uint32_t mid_mask_row[27][27]; // or just compute `cov(ma, mb)` in a tight bit loop!

// Even faster: precompute for each `pa` and `m` (too big for 2^27), OR notice `ma` has <= 9 bits!
// For `ma` of popcount 9 and `mb` of popcount 9, `cov(ma, mb)` takes 81 operations -> or split 27 bits into 3x9-bit chunks!
// 3 x 9-bit lookup tables! `mid_chunk[pa][chunk_id][9-bit-mask]` = 27-bit mask of midpoints!!
// THEN `cov(ma, mb)` IS JUST `<= 9` LOOP ITERATIONS * 3 TABLE LOOKUPS = 27 CYCLES!!
uint32_t mid_chunk[27][3][512];

void init_mid_chunks() {
    for (int pa = 0; pa < 27; pa++) {
        int ax=pa/9, ay=(pa/3)%3, az=pa%3;
        for (int pb = 0; pb < 27; pb++) {
            int bx=pb/9, by=(pb/3)%3, bz=pb%3;
            mid3[pa][pb] = (uint8_t)idx3((2*(ax+bx))%3, (2*(ay+by))%3, (2*(az+bz))%3);
        }
        for (int c = 0; c < 3; c++) {
            for (int mask = 0; mask < 512; mask++) {
                uint32_t out = 0;
                for (int b = 0; b < 9; b++) {
                    if ((mask >> b) & 1) out |= (1u << mid3[pa][c * 9 + b]);
                }
                mid_chunk[pa][c][mask] = out;
            }
        }
    }
}

inline uint32_t cov3(uint32_t ma, uint32_t mb) {
    if (!ma || !mb) return 0u;
    uint32_t b0 = mb & 511u, b1 = (mb >> 9) & 511u, b2 = (mb >> 18) & 511u;
    uint32_t res = 0u;
    while (ma) {
        int pa = __builtin_ctz(ma);
        ma &= ma - 1;
        res |= mid_chunk[pa][0][b0] | mid_chunk[pa][1][b1] | mid_chunk[pa][2][b2];
    }
    return res;
}

// Ultra-fast exact reducibility on 4 fibres {0, 1, 2, 3} of C_3^3 x C_5!
inline bool is_red_4f(uint32_t m0, uint32_t m1, uint32_t m2, uint32_t m3) {
    // 0: cov(m2, m3), 1: cov(m0, m2), 2: cov(m1, m3), 3: cov(m0, m1)
    while (m0 | m1 | m2 | m3) {
        uint32_t n0 = m0 & cov3(m2, m3);
        uint32_t n1 = m1 & cov3(m0, m2);
        uint32_t n2 = m2 & cov3(m1, m3);
        uint32_t n3 = m3 & cov3(m0, m1);
        if (n0 == m0 && n1 == m1 && n2 == m2 && n3 == m3) return false;
        m0 = n0; m1 = n1; m2 = n2; m3 = n3;
    }
    return true;
}

// Exact reducibility on all 5 fibres {0, 1, 2, 3, 4} of C_3^3 x C_5!
inline bool is_red_5f(uint32_t m0, uint32_t m1, uint32_t m2, uint32_t m3, uint32_t m4) {
    while (m0 | m1 | m2 | m3 | m4) {
        uint32_t n0 = m0 & (cov3(m4, m1) | cov3(m3, m2));
        uint32_t n1 = m1 & (cov3(m0, m2) | cov3(m4, m3));
        uint32_t n2 = m2 & (cov3(m1, m3) | cov3(m0, m4));
        uint32_t n3 = m3 & (cov3(m2, m4) | cov3(m1, m0));
        uint32_t n4 = m4 & (cov3(m3, m0) | cov3(m2, m1));
        if (n0 == m0 && n1 == m1 && n2 == m2 && n3 == m3 && n4 == m4) return false;
        m0 = n0; m1 = n1; m2 = n2; m3 = n3; m4 = n4;
    }
    return true;
}

int main() {
    init_c3_3();
    init_mid_chunks();
    cout << "C_3^3: caps9=" << caps9.size() << ", caps8=" << caps8.size() << "\n" << flush;
    uint32_t m0 = caps9[0];
    int orb_sz = compute_agl3_orbits_and_stab(m0);
    if (orb_sz != (int)caps9.size()) {
        cout << "WARNING: multiple orbits!\n";
        return 1;
    }

    // Orbits of m1 in caps9 modulo Stab(m0)!
    unordered_set<uint32_t> vis1;
    vector<uint32_t> reps_m1;
    for (uint32_t m1 : caps9) {
        if (vis1.count(m1)) continue;
        reps_m1.push_back(m1);
        for (const auto& perm : agl3_stab) {
            uint32_t nm = 0, tmp = m1;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; nm |= (1u << perm[i]); }
            vis1.insert(nm);
        }
    }
    cout << "Orbits of m1 in caps9 modulo Stab(m0): " << reps_m1.size() << "\n" << flush;

    // EXHAUSTIVE TEST 1: (9, 9, 9, 9) on {0, 1, 2, 3} of C_3^3 x C_5!
    // NOTE: First check quick necessary condition: at step 1, if ALL 4 fibres are fully covered,
    // wait: cov3(m0, m1) covers m3, cov3(m0, m2) covers m1, etc.!
    // We can precompute `c01 = cov3(m0, m1)` and `c02 = cov3(m0, m2)` outside the innermost loop!
    long long hits_9999 = 0;
    for (uint32_t m1 : reps_m1) {
        uint32_t c01 = cov3(m0, m1);
        for (uint32_t m2 : caps9) {
            uint32_t c02 = cov3(m0, m2);
            bool m1_locked_init = ((m1 & c02) == m1);
            for (uint32_t m3 : caps9) {
                // Fast step-1 reject: if all 4 locked at step 1, immediately false!
                if (m1_locked_init && ((m3 & c01) == m3)) {
                    uint32_t c23 = cov3(m2, m3);
                    if ((m0 & c23) == m0) {
                        uint32_t c13 = cov3(m1, m3);
                        if ((m2 & c13) == m2) continue;
                    }
                }
                if (is_red_4f(m0, m1, m2, m3)) {
                    hits_9999++;
                }
            }
        }
    }
    cout << "*** EXHAUSTIVE (9, 9, 9, 9) HITS ON C_3^3 x C_5: " << hits_9999 << " ***\n" << flush;

    // EXHAUSTIVE TEST 2: What about (9, 9, 9, 8) on {0, 1, 2, 3} of C_3^3 x C_5?!
    // Note: in {0, 1, 2, 3}, symmetry swaps 0<->3 and 1<->2 (x -> 3 - x mod 5)!
    // So the 8-fibre can be at position 3 (outer: (9,9,9,8)) OR position 2 (inner: (9,9,8,9))!
    // Wait: first test how many (m0, m1, m2) triples even have ANY m3 in caps8 for outer=(9,9,9,8) and inner=(9,9,8,9)!
    long long hits_9998_outer = 0, hits_9998_inner = 0;
    // Notice for (9,9,9,8) outer: m0=9, m1=9, m2=9, m3=8 -> ONLY 25 * 2106 * 63180 = 3.3B checks (wait ~10-20s if fast!)
    // Actually we can skip m3 immediately whenever m0, m1, m2, m3 are all locked at step 1!
    // First test ONLY 1 representative m1 (or all reps_m1!) to measure speed!
    int ri = 0;
    for (uint32_t m1 : reps_m1) {
        uint32_t c01 = cov3(m0, m1);
        long long h_out = 0;
        for (uint32_t m2 : caps9) {
            uint32_t c02 = cov3(m0, m2);
            // If m1_locked_init is true AND c01 == all 27 bits, every m3 is locked too!
            for (uint32_t m3 : caps8) {
                if (is_red_4f(m0, m1, m2, m3)) { h_out++; break; } // just check existence first!
            }
            if (h_out > 0) break;
        }
        hits_9998_outer += h_out;
        ri++;
        if (h_out > 0) {
            cout << "  (9,9,9,8) outer EXISTS (at rep m1 #" << ri << ")!\n" << flush;
            break;
        }
    }
    if (hits_9998_outer == 0) {
        cout << "*** EXHAUSTIVE (9, 9, 9, 8) OUTER HITS: 0 (IMPOSSIBLE!) ***\n" << flush;
    }
    return 0;
}
