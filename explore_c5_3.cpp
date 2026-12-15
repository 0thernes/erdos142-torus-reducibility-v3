// SPDX-License-Identifier: Apache-2.0
// Fast structural analysis of C_5^2 minimal midpoint cores & 3D torus (C_5^3, C_3xC_3xC_9, C_3xC_9xC_9) density bounds!
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <unordered_set>
#include <random>

using namespace std;

// --- Part 1: Minimal non-collinear midpoint cores of C_5^2 ---
vector<pair<int,int>> pairs2[25];
vector<uint32_t> lines2;
vector<array<int, 25>> agl2;

inline int p2(int x, int y) { return x * 5 + y; }

void init_c5_2() {
    for (int y = 0; y < 25; y++) {
        int yx = y / 5, yy = y % 5;
        for (int u = 0; u < 25; u++) {
            if (u == y) continue;
            int wx = (2 * yx - (u / 5) + 5) % 5;
            int wy = (2 * yy - (u % 5) + 5) % 5;
            int w = p2(wx, wy);
            if (u < w) pairs2[y].push_back({u, w});
        }
    }
    unordered_set<uint32_t> seen;
    for (int x = 0; x < 5; x++)
        for (int y = 0; y < 5; y++)
            for (int dx = 0; dx < 5; dx++)
                for (int dy = 0; dy < 5; dy++) {
                    if (!dx && !dy) continue;
                    uint32_t m = 0;
                    for (int t = 0; t < 5; t++)
                        m |= (1u << p2((x + t*dx)%5, (y + t*dy)%5));
                    if (seen.insert(m).second) lines2.push_back(m);
                }
    for (int a = 0; a < 5; a++)
    for (int b = 0; b < 5; b++)
    for (int c = 0; c < 5; c++)
    for (int d = 0; d < 5; d++) {
        if ((a*d - b*c + 25) % 5 == 0) continue;
        for (int tx = 0; tx < 5; tx++)
        for (int ty = 0; ty < 5; ty++) {
            array<int, 25> perm;
            for (int x = 0; x < 5; x++)
                for (int y = 0; y < 5; y++)
                    perm[p2(x, y)] = p2((a*x + b*y + tx)%5, (c*x + d*y + ty)%5);
            agl2.push_back(perm);
        }
    }
}

inline uint32_t peel_c5_2(uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t peel = 0, tmp = rem;
        while (tmp) {
            int y = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            bool mid = false;
            for (auto [u, w] : pairs2[y])
                if (((rem >> u) & 1u) && ((rem >> w) & 1u)) { mid = true; break; }
            if (!mid) peel |= (1u << y);
        }
        if (!peel) break;
        rem ^= peel;
    }
    return rem;
}

inline bool is_core_c5_2(uint32_t mask) {
    if (!mask) return false;
    uint32_t tmp = mask;
    while (tmp) {
        int y = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        bool mid = false;
        for (auto [u, w] : pairs2[y])
            if (((mask >> u) & 1u) && ((mask >> w) & 1u)) { mid = true; break; }
        if (!mid) return false;
    }
    return true;
}

uint32_t canon2(uint32_t m) {
    uint32_t best = 0xFFFFFFFFu;
    for (const auto& p : agl2) {
        uint32_t nm = 0, tmp = m;
        while (tmp) {
            int i = __builtin_ctz(tmp); tmp &= tmp - 1;
            nm |= (1u << p[i]);
        }
        if (nm < best) best = nm;
    }
    return best;
}

// --- Part 2: SA probe for small 3D tori ---
void sa_torus_3d(int a, int b, int c, int trials = 20, int steps = 400000) {
    int N = a * b * c;
    vector<vector<pair<int,int>>> prs(N);
    auto idx = [&](int x, int y, int z) { return (x * b + y) * c + z; };
    for (int x = 0; x < a; x++)
    for (int y = 0; y < b; y++)
    for (int z = 0; z < c; z++) {
        int v = idx(x, y, z);
        for (int ux = 0; ux < a; ux++)
        for (int uy = 0; uy < b; uy++)
        for (int uz = 0; uz < c; uz++) {
            int u = idx(ux, uy, uz);
            if (u == v) continue;
            int wx = (2*x - ux + a) % a;
            int wy = (2*y - uy + b) % b;
            int wz = (2*z - uz + c) % c;
            int w = idx(wx, wy, wz);
            if (u < w) prs[v].push_back({u, w});
        }
    }
    auto check_red = [&](const vector<uint8_t>& in) -> bool {
        vector<uint8_t> rem = in;
        int cnt = 0;
        for (int i = 0; i < N; i++) cnt += rem[i];
        while (cnt > 0) {
            vector<int> peel;
            for (int y = 0; y < N; y++) {
                if (!rem[y]) continue;
                bool mid = false;
                for (auto [u, w] : prs[y]) {
                    if (rem[u] && rem[w]) { mid = true; break; }
                }
                if (!mid) peel.push_back(y);
            }
            if (peel.empty()) return false;
            for (int y : peel) { rem[y] = 0; cnt--; }
        }
        return true;
    };
    mt19937 rng(20261214);
    int best = 0;
    for (int tr = 0; tr < trials; tr++) {
        vector<uint8_t> cur(N, 0);
        int sz = 0;
        // greedy random fill then local search
        vector<int> ord(N);
        for (int i = 0; i < N; i++) ord[i] = i;
        shuffle(ord.begin(), ord.end(), rng);
        for (int v : ord) {
            cur[v] = 1;
            if (check_red(cur)) sz++;
            else cur[v] = 0;
        }
        // 1-out, 2-in / swap local search
        for (int it = 0; it < steps / trials; it++) {
            // pick a random element in cur, remove it, try adding 2 random elements outside
            vector<int> ins, outs;
            for (int i = 0; i < N; i++) (cur[i] ? ins : outs).push_back(i);
            if (ins.empty() || outs.size() < 2) break;
            int r1 = ins[rng() % ins.size()];
            cur[r1] = 0;
            // shuffle a few candidates
            int a1 = outs[rng() % outs.size()];
            cur[a1] = 1;
            if (check_red(cur)) {
                int a2 = outs[rng() % outs.size()];
                if (a2 != a1) {
                    cur[a2] = 1;
                    if (check_red(cur)) { sz++; continue; }
                    cur[a2] = 0;
                }
                // keep 1-1 swap with 50% prob
                if (rng() & 1) continue;
            }
            cur[a1] = 0;
            cur[r1] = 1;
        }
        if (sz > best) best = sz;
    }
    cout << "SA 3D torus C_" << a << " x C_" << b << " x C_" << c
         << " (N=" << N << "): best reducible LB = " << best
         << " (" << (double)best / N << ")\n";
}

int main() {
    init_c5_2();
    // Enumerate ALL line-cap-3 subsets of C_5^2 and collect ALL minimal 2D cores (up to size 11)!
    int line_of[25][6], lcnt[25] = {0};
    for (int li = 0; li < (int)lines2.size(); li++)
        for (int v = 0; v < 25; v++)
            if ((lines2[li] >> v) & 1u) line_of[v][lcnt[v]++] = li;

    int locc[30] = {0};
    vector<uint32_t> cores_by_sz[16];
    long long line3_nonred_by_sz[16] = {0};
    long long line3_red_by_sz[16] = {0};
    auto dfs = [&](auto& self, int v, uint32_t cur, int sz) -> void {
        if (v == 25) {
            uint32_t core = peel_c5_2(cur);
            if (core == 0) {
                line3_red_by_sz[sz]++;
            } else {
                line3_nonred_by_sz[sz]++;
                if (core == cur && sz <= 12) cores_by_sz[sz].push_back(cur);
            }
            return;
        }
        bool ok = true;
        for (int k = 0; k < 6; k++) if (locc[line_of[v][k]] >= 3) { ok = false; break; }
        if (ok) {
            for (int k = 0; k < 6; k++) locc[line_of[v][k]]++;
            self(self, v + 1, cur | (1u << v), sz + 1);
            for (int k = 0; k < 6; k++) locc[line_of[v][k]]--;
        }
        self(self, v + 1, cur, sz);
    };
    dfs(dfs, 0, 0u, 0);

    cout << "=== C_5^2 Line-Cap-3 Decomposition ===\n";
    for (int s = 0; s <= 14; s++) {
        if (line3_red_by_sz[s] || line3_nonred_by_sz[s] || !cores_by_sz[s].empty()) {
            cout << "sz " << s << ": red=" << line3_red_by_sz[s]
                 << ", nonred=" << line3_nonred_by_sz[s]
                 << ", exact_cores=" << cores_by_sz[s].size() << "\n";
        }
    }
    // Find inclusion-minimal non-collinear cores!
    vector<uint32_t> min_cores;
    for (int s = 1; s <= 12; s++) {
        int added = 0;
        unordered_set<uint32_t> orbs;
        for (uint32_t c : cores_by_sz[s]) {
            bool has_sub = false;
            for (uint32_t mc : min_cores) {
                if ((c & mc) == mc) { has_sub = true; break; }
            }
            if (!has_sub) {
                min_cores.push_back(c);
                added++;
                if (added <= 5000) orbs.insert(canon2(c));
            }
        }
        if (added > 0) {
            cout << "  MINIMAL 2D cores of size " << s << ": count=" << added
                 << ", AGL(2,5) orbits=" << orbs.size() << "\n";
        }
    }
    cout << "Total minimal non-collinear 2D cores of C_5^2: " << min_cores.size() << "\n";

    // Also run 3D SA probes on prime-power 3D tori!
    cout << "\n=== 3D Torus SA Probes (vs Ciracioglu 25/81 = 0.308642) ===\n";
    sa_torus_3d(3, 3, 9, 15, 300000);
    sa_torus_3d(3, 3, 27, 10, 100000);
    sa_torus_3d(5, 5, 5, 15, 250000);
    return 0;
}
