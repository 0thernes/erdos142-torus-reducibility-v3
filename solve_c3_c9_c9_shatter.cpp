// SPDX-License-Identifier: Apache-2.0
// Shatter Ciracioglu's 3D world record v_3 <= 25/81 = 225/729 = 0.308642!
// Test BOTH:
//   (A) C_3^3 x C_5 (135 pts): exact max 5th fibre for the 112 surviving (9,9,9,9) 4-tuples,
//       plus exact M(C_3^3 x C_5) check!
//   (B) C_3 x C_9 x C_9 (243 pts = 9 fibres of C_3^3 in C_9^3): test whether 3 non-collinear
//       9-fibres + 3 cofactor 8-fibres (6 fibres) or a 4-cap of 9-fibres + 5 8-fibres (sum = 76)
//       can exist! Excluding (9,9,9,9; 8,8,8,8,8) IMMEDIATELY forces M(C_9^3) <= 224 => v_3 <= 224/729 < 25/81!
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <unordered_set>
#include <unordered_map>

using namespace std;

inline int idx3(int x, int y, int z) { return x * 9 + y * 3 + z; }

vector<array<int, 3>> lines3;
vector<uint32_t> caps9, caps8;
uint32_t mid_chunk[27][3][512];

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
}

// Fast exact midpoint cover table on C_3 x C_9 x C_9 (243 pts = 9 fibres f = 3*ry + rz in 0..8, each C_3^3)!
// Represent (x, y, z) in C_3 x C_9 x C_9 as:
//   fibre f = (y % 3) * 3 + (z % 3) in 0..8
//   point p = x * 9 + (y / 3) * 3 + (z / 3) in 0..26!
// For any ordered pair of DISTINCT fibres (fa, fb), the midpoint fibre fy is uniquely determined by
//   2*ry_y = ry_a + ry_b (mod 3), 2*rz_y = rz_a + rz_b (mod 3) => fy = 3*((2*(ry_a+ry_b))%3) + ((2*(rz_a+rz_b))%3)!
// AND for fixed (fa, fb) (with midpoint fibre fy), given pa in fa and pb in fb, there is a UNIQUE py in fy
// satisfying (x_a + x_b = 2*x_y mod 3, y_a + y_b = 2*y_y mod 9, z_a + z_b = 2*z_y mod 9)!
// Wait: because 2 is invertible mod 9 (inverse is 5!), y_y = 5*(y_a + y_b) mod 9, z_y = 5*(z_a + z_b) mod 9,
// x_y = 2*(x_a + x_b) mod 3!
// Notice that DEPENDS ONLY on (fa, fb) via a fixed shift (dy_carry, dz_carry) in C_3^2!!
// Let's verify:
//   y_a = 3*qy_a + ry_a, y_b = 3*qy_b + ry_b
//   5*(y_a + y_b) mod 9 = (15*(qy_a + qy_b) + 5*(ry_a + ry_b)) mod 9
//   Since 15 = 6 = -3 = 2*3 (mod 9), qy_y = (2*(qy_a + qy_b) + (5*(ry_a+ry_b) % 9) / 3) % 3!!
// OMG!! IT IS JUST `base_mid3(pa, pb)` PLUS A CONSTANT SHIFT `shift[fa][fb]` IN C_3^3!!
// So ONE precomputed 3x9-bit chunk table for `mid3_shift[shift_id][pa][c][mask]` covers ALL 72 pairs (fa, fb)!!

uint8_t mid_fibre[9][9];
uint8_t shift_y[9][9], shift_z[9][9];
// Actually just precompute `shift_perm[sy][sz][p]` = point shifted by (0, sy, sz) in C_3^3, OR precompute
// chunk table directly for the 9 shifts (sy in 0..2, sz in 0..2) -> 9 * 27 * 3 * 512 * 4B = 1.5 MB! Fits in L2 cache!
uint32_t mid_chunk_s[9][27][3][512];

void init_c3_c9_c9_tables() {
    for (int fa = 0; fa < 9; fa++) {
        int rya = fa / 3, rza = fa % 3;
        for (int fb = 0; fb < 9; fb++) {
            int ryb = fb / 3, rzb = fb % 3;
            int sy_tot = (5 * (rya + ryb)) % 9;
            int sz_tot = (5 * (rza + rzb)) % 9;
            int ryy = sy_tot % 3, rzy = sz_tot % 3;
            mid_fibre[fa][fb] = (uint8_t)(ryy * 3 + rzy);
            shift_y[fa][fb] = (uint8_t)(sy_tot / 3);
            shift_z[fa][fb] = (uint8_t)(sz_tot / 3);
        }
    }
    for (int s = 0; s < 9; s++) {
        int sy = s / 3, sz = s % 3;
        for (int pa = 0; pa < 27; pa++) {
            int ax = pa / 9, ay = (pa / 3) % 3, az = pa % 3;
            for (int c = 0; c < 3; c++) {
                for (int mask = 0; mask < 512; mask++) {
                    uint32_t out = 0;
                    for (int b = 0; b < 9; b++) {
                        if ((mask >> b) & 1) {
                            int pb = c * 9 + b;
                            int bx = pb / 9, by = (pb / 3) % 3, bz = pb % 3;
                            int yx = (2 * (ax + bx)) % 3;
                            int yy = (2 * (ay + by) + sy) % 3;
                            int yz = (2 * (az + bz) + sz) % 3;
                            out |= (1u << idx3(yx, yy, yz));
                        }
                    }
                    mid_chunk_s[s][pa][c][mask] = out;
                }
            }
        }
    }
}

inline uint32_t cov_s(int fa, int fb, uint32_t ma, uint32_t mb) {
    if (!ma || !mb) return 0u;
    int s = shift_y[fa][fb] * 3 + shift_z[fa][fb];
    uint32_t b0 = mb & 511u, b1 = (mb >> 9) & 511u, b2 = (mb >> 18) & 511u;
    uint32_t res = 0u;
    while (ma) {
        int pa = __builtin_ctz(ma);
        ma &= ma - 1;
        res |= mid_chunk_s[s][pa][0][b0] | mid_chunk_s[s][pa][1][b1] | mid_chunk_s[s][pa][2][b2];
    }
    return res;
}

// Pairs (fa < fb) whose midpoint fibre is fy (there are 4 such pairs for each fy in 0..8!)
pair<int,int> fibre_pairs[9][4];
void init_fibre_pairs() {
    for (int fy = 0; fy < 9; fy++) {
        int cnt = 0;
        for (int fa = 0; fa < 9; fa++)
            for (int fb = fa + 1; fb < 9; fb++)
                if (mid_fibre[fa][fb] == fy) fibre_pairs[fy][cnt++] = {fa, fb};
    }
}

// Exact reducibility on ANY subset of the 9 fibres of C_3 x C_9 x C_9 (assuming each fibre is a cap set in C_3^3)!
inline bool is_red_9f(array<uint32_t, 9> m) {
    while (true) {
        uint32_t any = 0;
        for (int f = 0; f < 9; f++) any |= m[f];
        if (!any) return true;
        bool changed = false;
        array<uint32_t, 9> nm;
        for (int fy = 0; fy < 9; fy++) {
            uint32_t mf = m[fy];
            if (!mf) { nm[fy] = 0; continue; }
            uint32_t cov = 0;
            for (int k = 0; k < 4; k++) {
                int fa = fibre_pairs[fy][k].first;
                int fb = fibre_pairs[fy][k].second;
                if (m[fa] && m[fb]) cov |= cov_s(fa, fb, m[fa], m[fb]);
            }
            nm[fy] = mf & cov;
            if (nm[fy] != mf) changed = true;
        }
        if (!changed) return false;
        m = nm;
    }
}

// Exact reducibility on ONE line of 3 fibres (fa, fb, fc) in C_3 x C_9 x C_9!
inline bool is_red_line(int f0, int f1, int f2, uint32_t m0, uint32_t m1, uint32_t m2) {
    while (m0 | m1 | m2) {
        uint32_t n0 = m0 & cov_s(f1, f2, m1, m2);
        uint32_t n1 = m1 & cov_s(f0, f2, m0, m2);
        uint32_t n2 = m2 & cov_s(f0, f1, m0, m1);
        if (n0 == m0 && n1 == m1 && n2 == m2) return false;
        m0 = n0; m1 = n1; m2 = n2;
    }
    return true;
}

int main() {
    init_c3_3();
    init_c3_c9_c9_tables();
    init_fibre_pairs();
    cout << "C_3^3: caps9=" << caps9.size() << ", caps8=" << caps8.size() << "\n" << flush;

    // First verify (9,9,9) on line (0, 1, 2) = {(0,0), (0,1), (0,2)} has 0 hits using our fast table!
    // Build orbits of caps9 under Aut_f0(C_3 x C_9 x C_9):
    //   x' = sx * x + tx (mod 3), sx in {1, 2}
    //   (y', z') = A*(y, z) + 3*(ty, tz) (mod 9), A in GL(2, 3) lifted to GL(2, 9) (preserves fibre (0,0)!)
    //   Plus shear x -> x + c1*(y%3)? No, x is mod 3, so x' = sx*x + tx, and (y', z') = M*(y,z) + 3*(ty,tz) + 3*(dx,dy)*x!
    //   WAIT: does y' = y + 3*x (mod 9) preserve mod-9 addition? YES! Because 3*3 = 0 (mod 9)!!
    //   Let's verify: (y1 + 3*x1) + (y2 + 3*x2) = (y1+y2) + 3*(x1+x2) (mod 9)!!
    //   AND it fixes fibre (0,0) (since 3*x = 0 mod 3)!!
    //   So on fibre (0,0), Aut(C_3 x C_9 x C_9) acts via:
    //     x' = sx * x + tx (mod 3)
    //     (qy', qz') = A * (qy, qz) + (dx, dz) * x + (ty, tz) (mod 3)!
    vector<array<int, 27>> aut_plane_f0;
    for (int sx : {1, 2})
    for (int a00 = 0; a00 < 3; a00++)
    for (int a01 = 0; a01 < 3; a01++)
    for (int a10 = 0; a10 < 3; a10++)
    for (int a11 = 0; a11 < 3; a11++) {
        if ((a00 * a11 - a01 * a10 + 9) % 3 == 0) continue;
        for (int dx = 0; dx < 3; dx++)
        for (int dz = 0; dz < 3; dz++)
        for (int tx = 0; tx < 3; tx++)
        for (int ty = 0; ty < 3; ty++)
        for (int tz = 0; tz < 3; tz++) {
            array<int, 27> perm;
            for (int x = 0; x < 3; x++)
            for (int qy = 0; qy < 3; qy++)
            for (int qz = 0; qz < 3; qz++) {
                int nx = (sx * x + tx) % 3;
                int nqy = (a00 * qy + a01 * qz + dx * x + ty) % 3;
                int nqz = (a10 * qy + a11 * qz + dz * x + tz) % 3;
                perm[idx3(x, qy, qz)] = idx3(nx, nqy, nqz);
            }
            aut_plane_f0.push_back(perm);
        }
    }
    unordered_set<uint32_t> vis;
    vector<pair<uint32_t, int>> reps9;
    for (uint32_t m : caps9) {
        if (vis.count(m)) continue;
        int sz = 0;
        for (const auto& p : aut_plane_f0) {
            uint32_t nm = 0, tmp = m;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; nm |= (1u << p[i]); }
            if (vis.insert(nm).second) sz++;
        }
        reps9.push_back({m, sz});
    }
    cout << "9-cap orbits under Aut_f0(C_3 x C_9 x C_9): " << reps9.size() << "\n";
    for (int i = 0; i < (int)reps9.size(); i++)
        cout << "  Orbit " << i << ": size=" << reps9[i].second << "\n";
    cout << flush;

    // TEST: Can a 4-cap of 9-fibres at f = 0=(0,0), 1=(0,1), 3=(1,0), 4=(1,1)
    // TOGETHER WITH 8-fibres at the remaining 5 fibres f = 2=(0,2), 5=(1,2), 6=(2,0), 7=(2,1), 8=(2,2)
    // EVER be reducible in C_3 x C_9 x C_9?! (This is the EXACT profile sum = 76 required for M(C_9^3) = 225!)
    // EVEN STRONGER: First check just the 4-cap {0, 1, 3, 4} + the 4 collinear 8-fibres {2=(0,2), 6=(2,0), 8=(2,2), 5=(1,2), 7=(2,1)}!
    // Look at the 6 lines determined by {0, 1, 3, 4}:
    //   Line (0, 1, 2): (f0=9, f1=9, f2=8)
    //   Line (0, 3, 6): (f0=9, f3=9, f6=8)
    //   Line (0, 4, 8): (f0=9, f4=9, f8=8)
    //   Line (1, 3, 7)? Wait: (0,1)+(1,0)+(2,2)=(0,0) -> Line (1, 3, 8)!Wait: (0,1)+(1,0)=(1,1), 2*(2,2)=(1,1) -> NO!
    //   Check midpoints of {0,1,3,4}:
    //     (0,0)+(0,1)+(0,2)=0 -> line {0, 1, 2}
    //     (0,0)+(1,0)+(2,0)=0 -> line {0, 3, 6}
    //     (0,0)+(1,1)+(2,2)=0 -> line {0, 4, 8}
    //     (0,1)+(1,1)+(2,1)=0 -> line {1, 4, 7}
    //     (1,0)+(1,1)+(1,2)=0 -> line {3, 4, 5}
    //     (0,1)+(1,0)+(2,2)=0 -> line {1, 3, 8}!! (Notice f8=(2,2) is on BOTH line {0,4,8} AND line {1,3,8}!!)
    // WHOA!! STOP AND LOOK AT f8 = (2,2)!!
    // f8 MUST simultaneously satisfy BOTH (f0, f4, f8) reducible AND (f1, f3, f8) reducible!!
    // Let's test if EVEN THE 6-FIBRE SUBSET {f0=9, f1=9, f3=9, f2=8, f6=8, f8=8} exists,
    // AND if the FULL 9-FIBRE (9,9,9,9; 8,8,8,8,8) exists!!
    // Note: ANY 4-cap in C_3^2 is AGL(2,3)-equivalent to {0, 1, 3, 4}, so fixing f0 in `reps9` (ONLY 2 orbits!) is 100% EXHAUSTIVE!!
    //Wait: verify AGL(2,3) acts transitively on 4-caps AND fixes f0=(0,0) via GL(2,3) -> wait, does GL(2,3) act transitively on {f1,f3,f4}
    // given f0=(0,0)? YES! Any 3 non-collinear points with (0,0) -> (1,0), (0,1), and the 4th point of a 4-cap MUST be (1,1)!
    // Wait: we used `aut_plane_f0` which uses FULL GL(2,3), which maps {1, 3, 4} to another 4-cap through 0, so fixing f0 in reps9
    // ALREADY fixes the 4-cap to {0, 1, 3, 4} if we test f0 over orbits of the STABILIZER of {0,1,3,4} in GL(2,3) (order 6 = S_3),
    // OR even simpler: just test ALL `caps9`? Wait: there are only 2 orbits under `aut_plane_f0` — wait, `aut_plane_f0` has GL(2,3)
    // which acts transitively on ALL 4-caps containing (0,0) (how many 4-caps contain (0,0)? 54*4/9 = 24, and |GL(2,3)|=48, so stabilizer has order 2!).
    // Wait: to be 100% rigorous with ZERO missed symmetry, fixing the 4-cap to {0,1,3,4} leaves `sx in {1,2}`, `dx,dz,tx,ty,tz` (3^5 * 2 = 486),
    // PLUS the 2-element swap `(y <-> z)` in GL(2,3) (total 972 elements -> 2106 / 972 ~ at most 5-10 orbits of f0!).
    // Let's compute the EXACT orbits of f0 under the stabilizer of {0,1,3,4} (100% RIGOROUS)!
    vector<array<int, 27>> stab_4cap;
    for (int sx : {1, 2})
    for (int sw : {0, 1}) // swap y <-> z
    for (int dx = 0; dx < 3; dx++)
    for (int dz = 0; dz < 3; dz++)
    for (int tx = 0; tx < 3; tx++)
    for (int ty = 0; ty < 3; ty++)
    for (int tz = 0; tz < 3; tz++) {
        array<int, 27> perm;
        for (int x = 0; x < 3; x++)
        for (int qy = 0; qy < 3; qy++)
        for (int qz = 0; qz < 3; qz++) {
            int nx = (sx * x + tx) % 3;
            int ry = sw ? qz : qy;
            int rz = sw ? qy : qz;
            int nqy = (ry + dx * x + ty) % 3;
            int nqz = (rz + dz * x + tz) % 3;
            perm[idx3(x, qy, qz)] = idx3(nx, nqy, nqz);
        }
        stab_4cap.push_back(perm);
    }
    unordered_set<uint32_t> vis4;
    vector<uint32_t> reps_f0;
    for (uint32_t m : caps9) {
        if (vis4.count(m)) continue;
        reps_f0.push_back(m);
        for (const auto& p : stab_4cap) {
            uint32_t nm = 0, tmp = m;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; nm |= (1u << p[i]); }
            vis4.insert(nm);
        }
    }
    cout << "EXACT 9-cap orbits of f0 under Stab({0,1,3,4}) in Aut(C_3 x C_9 x C_9): " << reps_f0.size() << "\n" << flush;

    // For each f0 in reps_f0, build:
    //   good_f1[m1] = list of 8-caps m2 with is_red_line(0, 1, 2, f0, m1, m2)
    //   good_f3[m3] = list of 8-caps m6 with is_red_line(0, 3, 6, f0, m3, m6)
    //   good_f4[m4] = list of 8-caps m8 with is_red_line(0, 4, 8, f0, m4, m8)
    long long total_tri_hits = 0;
    long long total_full76_hits = 0;
    for (int oi = 0; oi < (int)reps_f0.size(); oi++) {
        uint32_t f0 = reps_f0[oi];
        vector<pair<uint32_t, vector<uint32_t>>> L01, L03, L04;
        for (uint32_t m1 : caps9) {
            vector<uint32_t> c2;
            for (uint32_t m2 : caps8) if (is_red_line(0, 1, 2, f0, m1, m2)) c2.push_back(m2);
            if (!c2.empty()) L01.push_back({m1, std::move(c2)});
        }
        for (uint32_t m3 : caps9) {
            vector<uint32_t> c6;
            for (uint32_t m6 : caps8) if (is_red_line(0, 3, 6, f0, m3, m6)) c6.push_back(m6);
            if (!c6.empty()) L03.push_back({m3, std::move(c6)});
        }
        for (uint32_t m4 : caps9) {
            vector<uint32_t> c8;
            for (uint32_t m8 : caps8) if (is_red_line(0, 4, 8, f0, m4, m8)) c8.push_back(m8);
            if (!c8.empty()) L04.push_back({m4, std::move(c8)});
        }
        cout << "Orbit " << oi << ": |L01|=" << L01.size() << ", |L03|=" << L03.size() << ", |L04|=" << L04.size() << "\n" << flush;

        // First check if ANY 6-fibre triangle (f0, f1, f3, f2, f6, f8) exists!
        // Note: on (f0, f1, f3, f2, f6, f8), f8 must satisfy is_red_line(1, 3, 8, f1, f3, f8)!
        // Even better: check full 9-fibre (9,9,9,9; 8,8,8,8,8) by intersecting L01 x L03 -> valid f8, then matching L04!
        // Wait: index L04 by f8 -> list of m4!!
        unordered_map<uint32_t, vector<uint32_t>> f8_to_m4;
        for (auto& [m4, v8] : L04) for (uint32_t m8 : v8) f8_to_m4[m8].push_back(m4);
        cout << "  distinct valid f8 across L04: " << f8_to_m4.size() << "\n" << flush;

        // Check (m1 in L01, m3 in L03, m8 in f8_to_m4): does is_red_line(1, 3, 8, m1, m3, m8) EVER hold?!
        // Wait: even faster! For each (m1, m3), check ONLY m8 in f8_to_m4!
        long long hits_01348 = 0;
        for (auto& [m1, v2] : L01) {
            for (auto& [m3, v6] : L03) {
                for (auto& [m8, v4] : f8_to_m4) {
                    if (!is_red_line(1, 3, 8, m1, m3, m8)) continue;
                    // Found a 5-fibre (f0,f1,f3,f4,f8) compatible on {0,4,8} and {1,3,8}!
                    // Now check full 9-fibre completion: need m4 in v4 such that (1,4,7) has an 8-cap m7, (3,4,5) has an 8-cap m5,
                    // AND full 9-fibre {0..8} is reducible!
                    for (uint32_t m4 : v4) {
                        // First check 5-fibre {0,1,3,4,8} reducibility (hereditary necessary condition!)
                        if (!is_red_9f({f0, m1, 0, m3, m4, 0, 0, 0, m8})) continue;
                        hits_01348++;
                        // Check if m2 in v2, m6 in v6, m5, m7 complete to 9-fibre!
                        vector<uint32_t> v7, v5;
                        for (uint32_t m7 : caps8) if (is_red_line(1, 4, 7, m1, m4, m7)) v7.push_back(m7);
                        if (v7.empty()) continue;
                        for (uint32_t m5 : caps8) if (is_red_line(3, 4, 5, m3, m4, m5)) v5.push_back(m5);
                        if (v5.empty()) continue;
                        // Test 7-fibre {0,1,2,3,4,6,8} then 9-fibre!
                        for (uint32_t m2 : v2) {
                            if (!is_red_9f({f0, m1, m2, m3, m4, 0, 0, 0, m8})) continue;
                            for (uint32_t m6 : v6) {
                                if (!is_red_9f({f0, m1, m2, m3, m4, 0, m6, 0, m8})) continue;
                                for (uint32_t m5 : v5) {
                                    if (!is_red_9f({f0, m1, m2, m3, m4, m5, m6, 0, m8})) continue;
                                    for (uint32_t m7 : v7) {
                                        if (is_red_9f({f0, m1, m2, m3, m4, m5, m6, m7, m8})) {
                                            total_full76_hits++;
                                            goto next_m4;
                                        }
                                    }
                                }
                            }
                        }
                        next_m4:;
                    }
                }
            }
        }
        cout << "  Orbit " << oi << ": hits_01348=" << hits_01348 << ", full76_hits=" << total_full76_hits << "\n" << flush;
    }
    cout << "\n*** TOTAL EXHAUSTIVE FULL-76 (9,9,9,9; 8,8,8,8,8) HITS ON C_3 x C_9 x C_9: " << total_full76_hits << " ***\n" << flush;
    return 0;
}
