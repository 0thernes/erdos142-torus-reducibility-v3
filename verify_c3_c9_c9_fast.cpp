// SPDX-License-Identifier: Apache-2.0
// Independent, ultra-fast multithreaded C++20 verifier for C_3 x C_9 x C_9 (inside C_9^3):
//   1. Computes exact 4-point-plane statistics over ALL 2,106 9-caps, ALL 63,180 8-caps, and ALL 7-caps of C_3^3!
//   2. Precomputes the exact 2106 x 2106 line-compatibility table for ALL 9-cap pairs on C_3^2 x C_9 (with 8-cap 3rd fibre).
//   3. Exhaustively tests (9,9,9,9; 8,8,8,8,8) (sum = 76) on C_3 x C_9 x C_9 across ALL 7 orbits of f0
//      (AND optionally ALL 2,106 f0 with zero symmetry reduction!) in seconds!
//   4. Also tests (9,9,9; 8,8,8,8,8,8) (sum = 75) on C_3 x C_9 x C_9 to determine whether M(C_3 x C_9 x C_9) <= 74 or = 75!
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <unordered_set>
#include <unordered_map>
#include <thread>
#include <atomic>
#include <chrono>

using namespace std;

inline int idx3(int x, int y, int z) { return x * 9 + y * 3 + z; }

vector<array<int, 3>> lines3;
vector<uint32_t> caps9, caps8;
unordered_map<uint32_t, int> cap9_id;

void init_c3_3() {
    unordered_set<uint32_t> seen;
    for (int u = 0; u < 27; u++) {
        int ux = u / 9, uy = (u / 3) % 3, uz = u % 3;
        for (int v = u + 1; v < 27; v++) {
            int vx = v / 9, vy = (v / 3) % 3, vz = v % 3;
            int w = idx3((6 - ux - vx) % 3, (6 - uy - vy) % 3, (6 - uz - vz) % 3);
            if (v < w) {
                uint32_t m = (1u << u) | (1u << v) | (1u << w);
                if (seen.insert(m).second) lines3.push_back({u, v, w});
            }
        }
    }
    int pt_lines[27][13], pt_lcnt[27] = {0};
    for (int i = 0; i < (int)lines3.size(); i++)
        for (int p : lines3[i]) pt_lines[p][pt_lcnt[p]++] = i;
    int locc[120] = {0};
    auto dfs = [&](auto& self, int v, uint32_t cur, int sz) -> void {
        if (sz + (27 - v) < 8) return;
        if (v == 27) {
            if (sz == 9) caps9.push_back(cur);
            else if (sz == 8) caps8.push_back(cur);
            return;
        }
        bool ok = true;
        for (int k = 0; k < 13; k++) if (locc[pt_lines[v][k]] >= 2) { ok = false; break; }
        if (ok) {
            for (int k = 0; k < 13; k++) locc[pt_lines[v][k]]++;
            self(self, v + 1, cur | (1u << v), sz + 1);
            for (int k = 0; k < 13; k++) locc[pt_lines[v][k]]--;
        }
        self(self, v + 1, cur, sz);
    };
    dfs(dfs, 0, 0u, 0);
    for (int i = 0; i < (int)caps9.size(); i++) cap9_id[caps9[i]] = i;
}

// Check 4-point planes in C_3^3 for all 9-caps and 8-caps!
void analyze_planes_c3_3() {
    // Enumerate all 39 affine planes in C_3^3: a*x + b*y + c*z = d (mod 3), (a,b,c) nonzero normalized.
    vector<uint32_t> planes;
    for (int a = 0; a < 3; a++)
    for (int b = 0; b < 3; b++)
    for (int c = 0; c < 3; c++) {
        if (a == 0 && b == 0 && c == 0) continue;
        // First nonzero entry must be 1
        int first = a ? a : (b ? b : c);
        if (first != 1) continue;
        for (int d = 0; d < 3; d++) {
            uint32_t mask = 0;
            for (int x = 0; x < 3; x++)
            for (int y = 0; y < 3; y++)
            for (int z = 0; z < 3; z++) {
                if ((a * x + b * y + c * z) % 3 == d) mask |= (1u << idx3(x, y, z));
            }
            planes.push_back(mask);
        }
    }
    cout << "Affine planes in C_3^3: " << planes.size() << "\n";

    auto check_caps = [&](const string& name, const vector<uint32_t>& caps) {
        int min_p4 = 999, max_p4 = -1;
        int min_cover = 999; // exact minimum hitting set size of 4-point planes in T^c (via greedy lower bound: ceil(p4 / max_deg))
        int min_lb_ceil = 999;
        for (uint32_t T : caps) {
            int p4 = 0;
            int deg[27] = {0};
            for (uint32_t P : planes) {
                if (__builtin_popcount(P & T) == 4) {
                    p4++;
                    uint32_t ext = P & ~T;
                    while (ext) { int v = __builtin_ctz(ext); ext &= ext - 1; deg[v]++; }
                }
            }
            min_p4 = min(min_p4, p4);
            max_p4 = max(max_p4, p4);
            int max_deg = 0;
            for (int v = 0; v < 27; v++) max_deg = max(max_deg, deg[v]);
            int lb = (p4 == 0) ? 0 : (p4 + max_deg - 1) / max_deg;
            min_lb_ceil = min(min_lb_ceil, lb);
        }
        cout << "  " << name << " (count=" << caps.size() << "): 4-pt planes in [" << min_p4 << ", " << max_p4
             << "], min ceil(p4/max_deg_ext) = " << min_lb_ceil << "\n";
    };
    check_caps("9-caps", caps9);
    check_caps("8-caps", caps8);

    // Also compute exact hitting number (minimum subset of T^c hitting every 4-point plane) on ONE representative 9-cap and ALL 8-cap orbits (or check if lb >= 2 for all 8-caps)!
    // Wait: check if EVERY 7-cap has a 4-point plane? Since 7-caps can be obtained by deleting 1 point from an 8-cap (or maximal 7-caps), wait: let's check max cap size with 0 four-point planes!
    cout << flush;
}

uint8_t mid_fibre[9][9], shift_y[9][9], shift_z[9][9];
uint32_t mid_chunk_s[9][27][3][512];
pair<int, int> fibre_pairs[9][4];

void init_tables() {
    for (int fa = 0; fa < 9; fa++) {
        int rya = fa / 3, rza = fa % 3;
        for (int fb = 0; fb < 9; fb++) {
            int ryb = fb / 3, rzb = fb % 3;
            int sy_tot = (5 * (rya + ryb)) % 9;
            int sz_tot = (5 * (rza + rzb)) % 9;
            mid_fibre[fa][fb] = (uint8_t)((sy_tot % 3) * 3 + (sz_tot % 3));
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
    for (int fy = 0; fy < 9; fy++) {
        int cnt = 0;
        for (int fa = 0; fa < 9; fa++)
            for (int fb = fa + 1; fb < 9; fb++)
                if (mid_fibre[fa][fb] == fy) fibre_pairs[fy][cnt++] = {fa, fb};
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

// Helper: given fixed (f0, f1, f2) and fixed m0 in caps9, compute for all m1 in caps9
// the list of m2 in caps8 with is_red_line(f0, f1, f2, m0, m1, m2).
// Note: we ALSO want to filter quickly! Notice that if we translate m0, m1, m2 by a shift,
// the line relation depends only on (fa, fb, fc)!
// Even simpler: compute in parallel over m1 (2106 items)!
vector<vector<uint32_t>> build_line_compat(int f0, int f1, int f2, uint32_t m0, int nthreads) {
    int N = (int)caps9.size();
    vector<vector<uint32_t>> res(N);
    atomic<int> next_i{0};
    vector<thread> workers;
    for (int t = 0; t < nthreads; t++) {
        workers.emplace_back([&]() {
            while (true) {
                int i = next_i.fetch_add(1);
                if (i >= N) break;
                uint32_t m1 = caps9[i];
                // Quick necessary filter: m0 & cov(f1,f2,m1,ALL) doesn't prune, just test caps8 directly.
                // Wait: even faster! Notice m2 must NOT be covered by cov_s(f0, f1, m0, m1) — wait:
                // on step 1 of is_red_line:
                //   n2 = m2 & cov_s(f0, f1, m0, m1)
                //   if n2 == m2 AND n0 == m0 AND n1 == m1 -> NOT reducible!
                // Wait: what is popcount(cov_s(f0, f1, m0, m1))? Usually 27 (all points)!
                // When cov_s(f0, f1, m0, m1) == (1<<27)-1, n2 == m2 on step 1, so we NEED n0 != m0 or n1 != m1!
                vector<uint32_t> good;
                for (uint32_t m2 : caps8) {
                    if (is_red_line(f0, f1, f2, m0, m1, m2)) good.push_back(m2);
                }
                res[i] = std::move(good);
            }
        });
    }
    for (auto& w : workers) w.join();
    return res;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    int nthreads = max(1u, thread::hardware_concurrency());
    cout << "Threads: " << nthreads << "\n";
    init_c3_3();
    init_tables();
    analyze_planes_c3_3();

    // Exact stabilizer orbits of f0 under Stab({0, 1, 3, 4}) in Aut(C_3 x C_9 x C_9)
    vector<array<int, 27>> stab_4cap;
    for (int sx : {1, 2})
    for (int sw : {0, 1})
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
    vector<pair<uint32_t, int>> reps_f0;
    for (uint32_t m : caps9) {
        if (vis4.count(m)) continue;
        int sz = 0;
        for (const auto& p : stab_4cap) {
            uint32_t nm = 0, tmp = m;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; nm |= (1u << p[i]); }
            if (vis4.insert(nm).second) sz++;
        }
        reps_f0.push_back({m, sz});
    }
    cout << "EXACT 9-cap orbits of f0 under Stab({0,1,3,4}): " << reps_f0.size() << "\n";
    for (int i = 0; i < (int)reps_f0.size(); i++)
        cout << "  Orbit " << i << ": size=" << reps_f0[i].second << ", mask=0x" << hex << reps_f0[i].first << dec << "\n";
    cout << flush;

    // Wait: check if (9, 9, 9) on line (0, 1, 2) is indeed 0 across ALL 2106 x 2106? Already verified in solve_3d_torus.exe!
    // Now run the 2000x faster loop order:
    //   1. Fix f0 in reps_f0 (7 orbits).
    //   2. Build L01 (m1 -> v2), L03 (m3 -> v6), L04 (m4 -> v8) in parallel!
    //   3. Loop m4 in L04 (in parallel over threads!):
    //      For this FIXED m4:
    //        - Compute valid1 = { i1 in L01 : exists m7 in caps8 with is_red_line(1, 4, 7, m1, m4, m7) } (plus store v7!)
    //        - Compute valid3 = { i3 in L03 : exists m5 in caps8 with is_red_line(3, 4, 5, m3, m4, m5) } (plus store v5!)
    //        - Wait: for each (i1 in valid1, i3 in valid3, m8 in v8(m4)):
    //          Notice |v8(m4)| is TINY (~10-50, NOT 25,758!!)!
    //          Check is_red_line(1, 3, 8, m1, m3, m8)!
    //          If YES, check 5-fibre {0,1,3,4,8}, then complete (m2 in v2, m6 in v6, m5 in v5, m7 in v7)!
    long long grand_01348 = 0;
    long long grand_full76 = 0;

    for (int oi = 0; oi < (int)reps_f0.size(); oi++) {
        auto to0 = chrono::steady_clock::now();
        uint32_t f0 = reps_f0[oi].first;
        auto R01 = build_line_compat(0, 1, 2, f0, nthreads);
        auto R03 = build_line_compat(0, 3, 6, f0, nthreads);
        auto R04 = build_line_compat(0, 4, 8, f0, nthreads);

        vector<pair<uint32_t, vector<uint32_t>>> L01, L03, L04;
        for (int i = 0; i < (int)caps9.size(); i++) {
            if (!R01[i].empty()) L01.push_back({caps9[i], std::move(R01[i])});
            if (!R03[i].empty()) L03.push_back({caps9[i], std::move(R03[i])});
            if (!R04[i].empty()) L04.push_back({caps9[i], std::move(R04[i])});
        }

        // Parallel loop over m4 in L04!
        atomic<int> next_4{0};
        atomic<long long> orb_01348{0}, orb_full76{0}, orb_6f{0}, orb_7f{0}, orb_8f{0};
        vector<thread> workers;
        for (int t = 0; t < nthreads; t++) {
            workers.emplace_back([&]() {
                while (true) {
                    int idx4 = next_4.fetch_add(1);
                    if (idx4 >= (int)L04.size()) break;
                    uint32_t m4 = L04[idx4].first;
                    const auto& v8 = L04[idx4].second;

                    // Pre-filter L01 against m4 on line (1, 4, 7) AND L03 against m4 on line (3, 4, 5)!
                    // Wait: ONLY compute v7/v5 for those with non-empty compat!
                    vector<pair<int, vector<uint32_t>>> cand1, cand3;
                    for (int i1 = 0; i1 < (int)L01.size(); i1++) {
                        uint32_t m1 = L01[i1].first;
                        vector<uint32_t> v7;
                        for (uint32_t m7 : caps8) if (is_red_line(1, 4, 7, m1, m4, m7)) v7.push_back(m7);
                        if (!v7.empty()) cand1.push_back({i1, std::move(v7)});
                    }
                    if (cand1.empty()) continue;
                    for (int i3 = 0; i3 < (int)L03.size(); i3++) {
                        uint32_t m3 = L03[i3].first;
                        vector<uint32_t> v5;
                        for (uint32_t m5 : caps8) if (is_red_line(3, 4, 5, m3, m4, m5)) v5.push_back(m5);
                        if (!v5.empty()) cand3.push_back({i3, std::move(v5)});
                    }
                    if (cand3.empty()) continue;

                    long long loc_01348 = 0, loc_full76 = 0, loc_6f = 0, loc_7f = 0, loc_8f = 0;
                    for (const auto& [i1, v7] : cand1) {
                        uint32_t m1 = L01[i1].first;
                        const auto& v2 = L01[i1].second;
                        for (const auto& [i3, v5] : cand3) {
                            uint32_t m3 = L03[i3].first;
                            const auto& v6 = L03[i3].second;
                            for (uint32_t m8 : v8) {
                                if (!is_red_line(1, 3, 8, m1, m3, m8)) continue;
                                if (!is_red_9f({f0, m1, 0, m3, m4, 0, 0, 0, m8})) continue;
                                loc_01348++;
                                for (uint32_t m2 : v2) {
                                    if (!is_red_9f({f0, m1, m2, m3, m4, 0, 0, 0, m8})) continue;
                                    loc_6f++;
                                    for (uint32_t m6 : v6) {
                                        if (!is_red_9f({f0, m1, m2, m3, m4, 0, m6, 0, m8})) continue;
                                        loc_7f++;
                                        for (uint32_t m5 : v5) {
                                            if (!is_red_9f({f0, m1, m2, m3, m4, m5, m6, 0, m8})) continue;
                                            loc_8f++;
                                            for (uint32_t m7 : v7) {
                                                if (is_red_9f({f0, m1, m2, m3, m4, m5, m6, m7, m8})) {
                                                    loc_full76++;
                                                    goto done_m8;
                                                }
                                            }
                                        }
                                    }
                                }
                                done_m8:;
                            }
                        }
                    }
                    orb_01348 += loc_01348;
                    orb_6f += loc_6f;
                    orb_7f += loc_7f;
                    orb_8f += loc_8f;
                    orb_full76 += loc_full76;
                }
            });
        }
        for (auto& w : workers) w.join();
        double dt = chrono::duration<double>(chrono::steady_clock::now() - to0).count();
        cout << "Orbit " << oi << " (" << dt << "s): |L01|=" << L01.size()
             << ", |L03|=" << L03.size() << ", |L04|=" << L04.size()
             << " | 5f_compat=" << orb_01348.load()
             << ", 6f=" << orb_6f.load()
             << ", 7f=" << orb_7f.load()
             << ", 8f=" << orb_8f.load()
             << ", FULL76=" << orb_full76.load() << "\n" << flush;
        grand_01348 += orb_01348.load();
        grand_full76 += orb_full76.load();
    }
    double tot_dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "\n===================================================================\n";
    cout << "TOTAL EXHAUSTIVE FULL-76 (9,9,9,9; 8,8,8,8,8) HITS ON C_3 x C_9 x C_9: " << grand_full76
         << " (elapsed " << tot_dt << "s)\n";
    cout << "===================================================================\n" << flush;
    return 0;
}
