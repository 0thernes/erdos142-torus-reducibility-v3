// SPDX-License-Identifier: Apache-2.0
// Exhaustive census of midpoint-reducible subsets of C_5^2 (25 points) by size & AGL(2,5) orbits!
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <unordered_set>

using namespace std;

// Pairs (u, w) with u < w and u + w = 2*y mod 5 in C_5^2
vector<pair<int,int>> pairs_for[25];

inline int pt_idx(int x, int y) { return x * 5 + y; }

void init_pairs() {
    for (int y = 0; y < 25; y++) {
        int yx = y / 5, yy = y % 5;
        for (int u = 0; u < 25; u++) {
            if (u == y) continue;
            int ux = u / 5, uy = u % 5;
            int wx = (2 * yx - ux + 5) % 5;
            int wy = (2 * yy - uy + 5) % 5;
            int w = pt_idx(wx, wy);
            if (u < w) pairs_for[y].push_back({u, w});
        }
    }
}

// Fast exact check: is bitmask `mask` midpoint-reducible on C_5^2?
inline bool is_reducible(uint32_t mask) {
    uint32_t rem = mask;
    while (rem) {
        uint32_t peel = 0;
        uint32_t tmp = rem;
        while (tmp) {
            int y = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            bool mid = false;
            for (auto [u, w] : pairs_for[y]) {
                if (((rem >> u) & 1u) && ((rem >> w) & 1u)) {
                    mid = true;
                    break;
                }
            }
            if (!mid) peel |= (1u << y);
        }
        if (!peel) return false;
        rem ^= peel;
    }
    return true;
}

// Precompute 30 affine lines of C_5^2 as bitmasks
vector<uint32_t> lines2;
void init_lines() {
    unordered_set<uint32_t> seen;
    for (int x = 0; x < 5; x++)
        for (int y = 0; y < 5; y++)
            for (int dx = 0; dx < 5; dx++)
                for (int dy = 0; dy < 5; dy++) {
                    if (dx == 0 && dy == 0) continue;
                    uint32_t m = 0;
                    for (int t = 0; t < 5; t++)
                        m |= (1u << pt_idx((x + t*dx)%5, (y + t*dy)%5));
                    if (seen.insert(m).second) lines2.push_back(m);
                }
}

// Precompute AGL(2, 5) permutations (size 25 * 480 = 12,000)
vector<array<int, 25>> agl2;
void init_agl2() {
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
                    perm[pt_idx(x, y)] = pt_idx((a*x + b*y + tx)%5, (c*x + d*y + ty)%5);
            agl2.push_back(perm);
        }
    }
}

uint32_t canonical_mask(uint32_t m) {
    uint32_t best = 0xFFFFFFFFu;
    for (const auto& p : agl2) {
        uint32_t nm = 0;
        uint32_t tmp = m;
        while (tmp) {
            int i = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            nm |= (1u << p[i]);
        }
        if (nm < best) best = nm;
    }
    return best;
}

int main() {
    init_pairs();
    init_lines();
    init_agl2();
    cout << "C_5^2: lines=" << lines2.size() << ", |AGL(2,5)|=" << agl2.size() << "\n";

    // Fast branch-and-bound enumeration of ALL line-cap-3 subsets of size >= 7, then filter by is_reducible!
    vector<uint32_t> by_size[16];
    // Actually 2^25 = 33,554,432 — we can prune with line <= 3 via DFS in < 0.3s!
    uint32_t line_masks_of[25][6];
    int line_cnt_of[25] = {0};
    for (int li = 0; li < (int)lines2.size(); li++) {
        uint32_t lm = lines2[li];
        for (int v = 0; v < 25; v++)
            if ((lm >> v) & 1u) line_masks_of[v][line_cnt_of[v]++] = li;
    }

    int line_occ[30] = {0};
    long long visited = 0;
    auto dfs = [&](auto& self, int v, uint32_t cur, int sz) -> void {
        visited++;
        if (sz >= 7) {
            if (is_reducible(cur)) by_size[sz].push_back(cur);
        }
        if (v == 25) return;
        // Max remaining possible: simple bound 25 - v
        // Try not taking v? Wait: check both taking and skipping
        // First try taking v if all 6 incident lines have occ <= 2
        bool ok = true;
        for (int k = 0; k < 6; k++) {
            if (line_occ[line_masks_of[v][k]] >= 3) { ok = false; break; }
        }
        if (ok) {
            for (int k = 0; k < 6; k++) line_occ[line_masks_of[v][k]]++;
            self(self, v + 1, cur | (1u << v), sz + 1);
            for (int k = 0; k < 6; k++) line_occ[line_masks_of[v][k]]--;
        }
        // Skip v
        self(self, v + 1, cur, sz);
    };
    // Wait: dfs above checks `sz >= 7` at EVERY node, causing duplicates when skipping! Fix: check only at v == 25!
    for (int s = 0; s < 16; s++) by_size[s].clear();
    visited = 0;
    auto dfs2 = [&](auto& self, int v, uint32_t cur, int sz) -> void {
        if (v == 25) {
            if (sz >= 7 && is_reducible(cur)) by_size[sz].push_back(cur);
            return;
        }
        if (sz + (25 - v) < 7) return;
        // Try taking v
        bool ok = true;
        for (int k = 0; k < 6; k++) {
            if (line_occ[line_masks_of[v][k]] >= 3) { ok = false; break; }
        }
        if (ok) {
            for (int k = 0; k < 6; k++) line_occ[line_masks_of[v][k]]++;
            self(self, v + 1, cur | (1u << v), sz + 1);
            for (int k = 0; k < 6; k++) line_occ[line_masks_of[v][k]]--;
        }
        self(self, v + 1, cur, sz);
    };
    dfs2(dfs2, 0, 0u, 0);

    for (int s = 7; s <= 12; s++) {
        cout << "size " << s << ": total reducible = " << by_size[s].size();
        if (s >= 9 && !by_size[s].empty()) {
            unordered_set<uint32_t> orbs;
            for (uint32_t m : by_size[s]) orbs.insert(canonical_mask(m));
            cout << ", AGL(2,5) orbits = " << orbs.size();
        }
        cout << "\n";
    }
    return 0;
}
