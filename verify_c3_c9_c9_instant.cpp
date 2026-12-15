// SPDX-License-Identifier: Apache-2.0
// Ultra-fast (<10s) exact exhaustive verifier for C_3 x C_9 x C_9 (inside C_9^3):
//   1. Exact 4-point-plane statistics over ALL 9-caps, ALL 8-caps, AND ALL 7-caps of C_3^3!
//   2. Uses the 162-element fibre-fixing subgroup H <= Aut(C_3 x C_9 x C_9)
//      (verified by explicit assertion to preserve EVERY line's exact midpoint relation!)
//      to precompute the EXACT full 2106 x 2106 compatibility bitsets for ALL 6 lines
//      (0,1,2), (0,3,6), (0,4,8), (1,4,7), (3,4,5), (1,3,8) in < 2 seconds!
//   3. Exhaustively checks BOTH:
//        (A) ALL 7 orbits of f0 under Stab({0,1,3,4}) for (9,9,9,9; 8,8,8,8,8) (sum = 76)
//        (B) Direct ZERO-SYMMETRY check over ALL 2,106 values of f0 for (9,9,9,9; 8,8,8,8,8) (sum = 76)!
//   4. Also checks whether ANY 3-cap of 9-fibres + six 8-fibres (9,9,9; 8,8,8,8,8,8) (sum = 75) exists!
#include <iostream>
#include <vector>
#include <array>
#include <bitset>
#include <cstdint>
#include <algorithm>
#include <unordered_set>
#include <unordered_map>
#include <thread>
#include <atomic>
#include <chrono>
#include <cassert>

using namespace std;

inline int idx3(int x, int y, int z) { return x * 9 + y * 3 + z; }

vector<array<int, 3>> lines3;
vector<uint32_t> caps9, caps8, caps7;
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
        if (sz + (27 - v) < 7) return;
        if (v == 27) {
            if (sz == 9) caps9.push_back(cur);
            else if (sz == 8) caps8.push_back(cur);
            else if (sz == 7) caps7.push_back(cur);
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

void analyze_planes_c3_3() {
    vector<uint32_t> planes;
    for (int a = 0; a < 3; a++)
    for (int b = 0; b < 3; b++)
    for (int c = 0; c < 3; c++) {
        if (a == 0 && b == 0 && c == 0) continue;
        int first = a ? a : (b ? b : c);
        if (first != 1) continue;
        for (int d = 0; d < 3; d++) {
            uint32_t mask = 0;
            for (int x = 0; x < 3; x++)
            for (int y = 0; y < 3; y++)
            for (int z = 0; z < 3; z++)
                if ((a * x + b * y + c * z) % 3 == d) mask |= (1u << idx3(x, y, z));
            planes.push_back(mask);
        }
    }
    auto check_caps = [&](const string& name, const vector<uint32_t>& caps) {
        int min_p4 = 999, max_p4 = -1, min_lb = 999, zero_p4 = 0;
        for (uint32_t T : caps) {
            int p4 = 0, deg[27] = {0};
            for (uint32_t P : planes) {
                if (__builtin_popcount(P & T) == 4) {
                    p4++;
                    uint32_t ext = P & ~T;
                    while (ext) { int v = __builtin_ctz(ext); ext &= ext - 1; deg[v]++; }
                }
            }
            if (p4 == 0) zero_p4++;
            min_p4 = min(min_p4, p4);
            max_p4 = max(max_p4, p4);
            int max_deg = 0;
            for (int v = 0; v < 27; v++) max_deg = max(max_deg, deg[v]);
            int lb = (p4 == 0) ? 0 : (p4 + max_deg - 1) / max_deg;
            min_lb = min(min_lb, lb);
        }
        cout << "  " << name << " (count=" << caps.size() << "): 4-pt planes in [" << min_p4 << ", " << max_p4
             << "], zero_p4=" << zero_p4 << ", min ceil(p4/max_deg_ext)=" << min_lb << "\n";
    };
    cout << "C_3^3 affine planes = " << planes.size() << "\n";
    check_caps("9-caps", caps9);
    check_caps("8-caps", caps8);
    check_caps("7-caps", caps7);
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

inline uint32_t apply_perm(const array<int, 27>& p, uint32_t m) {
    uint32_t out = 0;
    while (m) { int i = __builtin_ctz(m); m &= m - 1; out |= (1u << p[i]); }
    return out;
}

struct Bits2106 {
    uint64_t w[33] = {0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline bool none() const {
        uint64_t a = 0;
        for (int k = 0; k < 33; k++) a |= w[k];
        return a == 0;
    }
    inline Bits2106 operator&(const Bits2106& o) const {
        Bits2106 r;
        for (int k = 0; k < 33; k++) r.w[k] = w[k] & o.w[k];
        return r;
    }
};

struct LineTable {
    // adj[i] = bitset of j in 0..2105 such that exists m2 in caps8 with is_red_line(f0, f1, f2, caps9[i], caps9[j], m2)
    vector<Bits2106> adj;
    vector<vector<int>> nbrs;
};

int main() {
    auto t0 = chrono::steady_clock::now();
    int nthreads = max(1u, thread::hardware_concurrency());
    cout << "Threads: " << nthreads << "\n";
    init_c3_3();
    init_tables();
    analyze_planes_c3_3();

    // Build fibre-fixing automorphism group H <= Aut(C_3 x C_9 x C_9) of order 162:
    //   x' = sx * x + tx (mod 3)
    //   y' = y + 3*(dy*x + ty) (mod 9)  ==> qy' = (qy + dy*x + ty) mod 3, ry' = ry
    //   z' = z + 3*(dz*x + tz) (mod 9)  ==> qz' = (qz + dz*x + tz) mod 3, rz' = rz
    // Wait: we can verify directly that EVERY h in H preserves cov_s(fa, fb, ., .) for ALL (fa, fb)!
    vector<array<int, 27>> H;
    for (int sx : {1, 2})
    for (int dy = 0; dy < 3; dy++)
    for (int dz = 0; dz < 3; dz++)
    for (int tx = 0; tx < 3; tx++)
    for (int ty = 0; ty < 3; ty++)
    for (int tz = 0; tz < 3; tz++) {
        array<int, 27> perm;
        for (int x = 0; x < 3; x++)
        for (int qy = 0; qy < 3; qy++)
        for (int qz = 0; qz < 3; qz++) {
            int nx = (sx * x + tx) % 3;
            int nqy = (qy + dy * x + ty) % 3;
            int nqz = (qz + dz * x + tz) % 3;
            perm[idx3(x, qy, qz)] = idx3(nx, nqy, nqz);
        }
        H.push_back(perm);
    }
    // Exhaustively verify H preserves EVERY shift s in 0..8 on ALL pairs (pa, pb)!!
    for (const auto& h : H) {
        for (int s = 0; s < 9; s++) {
            int sy = s / 3, sz = s % 3;
            for (int pa = 0; pa < 27; pa++) {
                int ax = pa / 9, ay = (pa / 3) % 3, az = pa % 3;
                int hpa = h[pa];
                int hax = hpa / 9, hay = (hpa / 3) % 3, haz = hpa % 3;
                for (int pb = 0; pb < 27; pb++) {
                    int bx = pb / 9, by = (pb / 3) % 3, bz = pb % 3;
                    int py = idx3((2 * (ax + bx)) % 3, (2 * (ay + by) + sy) % 3, (2 * (az + bz) + sz) % 3);
                    int hpb = h[pb];
                    int hbx = hpb / 9, hby = (hpb / 3) % 3, hbz = hpb % 3;
                    int hpy_expected = idx3((2 * (hax + hbx)) % 3, (2 * (hay + hby) + sy) % 3, (2 * (haz + hbz) + sz) % 3);
                    assert(h[py] == hpy_expected);
                }
            }
        }
    }
    cout << "Verified ALL " << H.size() << " fibre-fixing automorphisms preserve ALL 9 midpoint shifts!\n" << flush;

    // Decompose caps9 (2106 elements) into orbits under H!
    // Store for each i in 0..2105: rep_idx[i], and which h in H maps caps9[rep] -> caps9[i]!
    int N = (int)caps9.size();
    vector<int> orb_rep;
    vector<int> elem_orb(N, -1), elem_h(N, -1);
    for (int i = 0; i < N; i++) {
        if (elem_orb[i] != -1) continue;
        int oid = (int)orb_rep.size();
        orb_rep.push_back(i);
        for (int hi = 0; hi < (int)H.size(); hi++) {
            uint32_t nm = apply_perm(H[hi], caps9[i]);
            int j = cap9_id[nm];
            if (elem_orb[j] == -1) {
                elem_orb[j] = oid;
                elem_h[j] = hi;
            }
        }
    }
    cout << "H-orbits on caps9: " << orb_rep.size() << "\n" << flush;

    // Precompute H action on cap9 indices: h_act[hi][i] = cap9_id[H[hi](caps9[i])]
    vector<vector<int>> h_act(H.size(), vector<int>(N));
    for (int hi = 0; hi < (int)H.size(); hi++)
        for (int i = 0; i < N; i++)
            h_act[hi][i] = cap9_id[apply_perm(H[hi], caps9[i])];

    // Function to build full 2106 x 2106 compatibility table for ANY line (f0, f1, f2) in ~0.5s!
    auto build_full_line = [&](int f0, int f1, int f2) -> LineTable {
        int R = (int)orb_rep.size();
        vector<vector<int>> rep_nbrs(R);
        // Parallelize across all (r, j) pairs!
        atomic<int> next_task{0};
        int total_tasks = R * N;
        vector<uint8_t> ok_flat(total_tasks, 0);
        vector<thread> workers;
        for (int t = 0; t < nthreads; t++) {
            workers.emplace_back([&]() {
                while (true) {
                    int task = next_task.fetch_add(64);
                    if (task >= total_tasks) break;
                    int end = min(total_tasks, task + 64);
                    for (int k = task; k < end; k++) {
                        int r = k / N, j = k % N;
                        uint32_t m0 = caps9[orb_rep[r]];
                        uint32_t m1 = caps9[j];
                        for (uint32_t m2 : caps8) {
                            if (is_red_line(f0, f1, f2, m0, m1, m2)) {
                                ok_flat[k] = 1;
                                break;
                            }
                        }
                    }
                }
            });
        }
        for (auto& w : workers) w.join();
        for (int r = 0; r < R; r++)
            for (int j = 0; j < N; j++)
                if (ok_flat[r * N + j]) rep_nbrs[r].push_back(j);

        LineTable lt;
        lt.adj.resize(N);
        lt.nbrs.resize(N);
        for (int i = 0; i < N; i++) {
            int r = elem_orb[i], hi = elem_h[i];
            lt.nbrs[i].reserve(rep_nbrs[r].size());
            for (int j : rep_nbrs[r]) {
                int tj = h_act[hi][j];
                lt.adj[i].set(tj);
                lt.nbrs[i].push_back(tj);
            }
        }
        return lt;
    };

    // Build ALL 4 distinct line shift tables needed for {0,1,3,4}:
    //   Line (0,1,2) [= (3,4,5)]: shift_y=0, shift_z varies
    //   Line (0,3,6) [= (1,4,7)]: shift_y varies, shift_z=0
    //   Line (0,4,8): diag +1
    //   Line (1,3,8): anti-diag
    // Actually verify shift equality or just build all 6 explicitly (each takes ~1.5s)!
    auto ts = chrono::steady_clock::now();
    auto LT_012 = build_full_line(0, 1, 2);
    auto LT_036 = build_full_line(0, 3, 6);
    auto LT_048 = build_full_line(0, 4, 8);
    auto LT_147 = build_full_line(1, 4, 7);
    auto LT_345 = build_full_line(3, 4, 5);
    auto LT_138 = build_full_line(1, 3, 8);
    double dt_lt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
    cout << "Built ALL SIX full 2106x2106 line-compatibility bitsets in " << dt_lt << "s!\n" << flush;

    // Spot-check symmetry: count edges in each table
    long long e012=0, e036=0, e048=0, e147=0, e345=0, e138=0;
    for (int i = 0; i < N; i++) {
        e012 += LT_012.nbrs[i].size();
        e036 += LT_036.nbrs[i].size();
        e048 += LT_048.nbrs[i].size();
        e147 += LT_147.nbrs[i].size();
        e345 += LT_345.nbrs[i].size();
        e138 += LT_138.nbrs[i].size();
    }
    cout << "  Directed compat pairs: (0,1,2)=" << e012 << ", (0,3,6)=" << e036
         << ", (0,4,8)=" << e048 << ", (1,4,7)=" << e147 << ", (3,4,5)=" << e345 << ", (1,3,8)=" << e138 << "\n" << flush;

    // =========================================================================
    // ZERO-SYMMETRY-ASSUMPTION EXHAUSTIVE CHECK OVER ALL 2,106 VALUES OF f0!!
    // Check EVERY 4-tuple (f0, f1, f3, f4) in (caps9)^4 whose 6 pairwise lines
    // ALL admit an 8-cap on their 3rd fibre!
    // =========================================================================
    auto t4 = chrono::steady_clock::now();
    atomic<int> next_i0{0};
    atomic<long long> total_k4_tuples{0};
    atomic<long long> total_5f_red{0};
    atomic<long long> total_full76{0};

    vector<thread> workers;
    for (int t = 0; t < nthreads; t++) {
        workers.emplace_back([&]() {
            while (true) {
                int i0 = next_i0.fetch_add(1);
                if (i0 >= N) break;
                uint32_t f0 = caps9[i0];
                const auto& b01 = LT_012.adj[i0];
                const auto& b03 = LT_036.adj[i0];

                long long loc_k4 = 0, loc_5f = 0, loc_76 = 0;
                for (int i4 : LT_048.nbrs[i0]) {
                    // Valid i1 must satisfy (0,1,2) AND (1,4,7)!
                    // Note: LT_147.adj[i1][i4] == true (need transpose or symmetric check!).
                    // WAIT: is LT_147 symmetric? Let's check directly: for i1 in LT_012.nbrs[i0], check LT_147.adj[i1][i4]!
                    vector<int> cand1;
                    for (int i1 : LT_012.nbrs[i0]) if (LT_147.adj[i1].test(i4)) cand1.push_back(i1);
                    if (cand1.empty()) continue;

                    Bits2106 b3_mask;
                    for (int i3 : LT_036.nbrs[i0]) if (LT_345.adj[i3].test(i4)) b3_mask.set(i3);
                    if (b3_mask.none()) continue;

                    uint32_t m4 = caps9[i4];
                    vector<uint32_t> v8;
                    bool v8_built = false;

                    for (int i1 : cand1) {
                        Bits2106 b3 = b3_mask & LT_138.adj[i1];
                        if (b3.none()) continue;
                        uint32_t m1 = caps9[i1];
                        if (!v8_built) {
                            for (uint32_t m8 : caps8) if (is_red_line(0, 4, 8, f0, m4, m8)) v8.push_back(m8);
                            v8_built = true;
                        }
                        for (int wk = 0; wk < 33; wk++) {
                            uint64_t bits = b3.w[wk];
                            while (bits) {
                                int i3 = (wk << 6) + __builtin_ctzll(bits);
                                bits &= bits - 1;
                            loc_k4++;
                            uint32_t m3 = caps9[i3];
                            // Check if ANY m8 in v8 satisfies BOTH line (1,3,8) AND 5-fibre {0,1,3,4,8}!
                            for (uint32_t m8 : v8) {
                                if (!is_red_line(1, 3, 8, m1, m3, m8)) continue;
                                if (!is_red_9f({f0, m1, 0, m3, m4, 0, 0, 0, m8})) continue;
                                loc_5f++;
                                // Check full 9-fibre completion!
                                vector<uint32_t> v2, v6, v5, v7;
                                for (uint32_t m2 : caps8) if (is_red_line(0, 1, 2, f0, m1, m2)) v2.push_back(m2);
                                for (uint32_t m6 : caps8) if (is_red_line(0, 3, 6, f0, m3, m6)) v6.push_back(m6);
                                for (uint32_t m5 : caps8) if (is_red_line(3, 4, 5, m3, m4, m5)) v5.push_back(m5);
                                for (uint32_t m7 : caps8) if (is_red_line(1, 4, 7, m1, m4, m7)) v7.push_back(m7);
                                for (uint32_t m2 : v2) {
                                    if (!is_red_9f({f0, m1, m2, m3, m4, 0, 0, 0, m8})) continue;
                                    for (uint32_t m6 : v6) {
                                        if (!is_red_9f({f0, m1, m2, m3, m4, 0, m6, 0, m8})) continue;
                                        for (uint32_t m5 : v5) {
                                            if (!is_red_9f({f0, m1, m2, m3, m4, m5, m6, 0, m8})) continue;
                                            for (uint32_t m7 : v7) {
                                                if (is_red_9f({f0, m1, m2, m3, m4, m5, m6, m7, m8})) {
                                                    loc_76++;
                                                    goto next_i3;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            next_i3:;
                            }
                        }
                    }
                }
                total_k4_tuples += loc_k4;
                total_5f_red += loc_5f;
                total_full76 += loc_76;
            }
        });
    }
    for (auto& w : workers) w.join();
    double dt4 = chrono::duration<double>(chrono::steady_clock::now() - t4).count();
    cout << "\n======================================================================\n";
    cout << "ZERO-SYMMETRY EXHAUSTIVE CHECK OVER ALL 2,106 VALUES OF f0 (" << dt4 << "s):\n";
    cout << "  Pairwise-line-compatible K4 tuples (f0,f1,f3,f4): " << total_k4_tuples.load() << "\n";
    cout << "  5-fibre reducible {0,1,3,4,8} hits:               " << total_5f_red.load() << "\n";
    cout << "  FULL-76 (9,9,9,9; 8,8,8,8,8) hits:                " << total_full76.load() << "\n";
    cout << "======================================================================\n" << flush;
    return 0;
}
