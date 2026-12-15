// SPDX-License-Identifier: Apache-2.0
// Inspect the exact structure of surviving (9,9,8) and (9,8,8) triples in C_3 x C_3 x C_9,
// AND test whether a 3D 9-fibre plane C_3 x C_9 x C_9 can reach 75 or 76 (beating v_3 <= 25/81 = 75/243)!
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
uint32_t cross_pb[3][27][27];

void init_all() {
    unordered_set<uint32_t> seen;
    for (int u = 0; u < 27; u++) {
        int ux = u / 9, uy = (u / 3) % 3, uz = u % 3;
        for (int v = u + 1; v < 27; v++) {
            int vx = v / 9, vy = (v / 3) % 3, vz = v % 3;
            int w = idx3((6-ux-vx)%3, (6-uy-vy)%3, (6-uz-vz)%3);
            if (v < w) {
                uint32_t m = (1u<<u)|(1u<<v)|(1u<<w);
                if (seen.insert(m).second) lines3.push_back({u, v, w});
            }
        }
    }
    int pt_lines[27][13], pt_lcnt[27] = {0};
    for (int li = 0; li < (int)lines3.size(); li++)
        for (int p : lines3[li]) pt_lines[p][pt_lcnt[p]++] = li;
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

    auto to_c = [](int f, int p) -> array<int, 3> { return {p / 9, (p / 3) % 3, 3 * (p % 3) + f}; };
    auto from_c = [](int x, int y, int z) -> pair<int, int> { return {z % 3, x * 9 + y * 3 + (z / 3)}; };
    for (int f = 0; f < 3; f++) {
        int fa = (f == 0) ? 1 : 0;
        int fb = (f == 2) ? 1 : 2;
        for (int py = 0; py < 27; py++) {
            for (int pa = 0; pa < 27; pa++) cross_pb[f][py][pa] = 0;
            auto [yx, yy, yz] = to_c(f, py);
            for (int pa = 0; pa < 27; pa++) {
                auto [ax, ay, az] = to_c(fa, pa);
                auto [fb_chk, pb] = from_c((2*yx-ax+3)%3, (2*yy-ay+3)%3, (2*yz-az+9)%9);
                if (fb_chk == fb) cross_pb[f][py][pa] |= (1u << pb);
            }
        }
    }
}

inline bool is_red_81(uint32_t m0, uint32_t m1, uint32_t m2) {
    uint32_t m[3] = {m0, m1, m2};
    while (m[0] || m[1] || m[2]) {
        uint32_t p[3] = {0, 0, 0};
        for (int f = 0; f < 3; f++) {
            uint32_t mf = m[f], ma = m[(f==0)?1:0], mb = m[(f==2)?1:2];
            if (!ma || !mb) { p[f] = mf; continue; }
            uint32_t tmp = mf;
            while (tmp) {
                int py = __builtin_ctz(tmp); tmp &= tmp - 1;
                bool mid = false;
                uint32_t ta = ma;
                while (ta) {
                    int pa = __builtin_ctz(ta); ta &= ta - 1;
                    if (mb & cross_pb[f][py][pa]) { mid = true; break; }
                }
                if (!mid) p[f] |= (1u << py);
            }
        }
        if (!(p[0] | p[1] | p[2])) return false;
        m[0] ^= p[0]; m[1] ^= p[1]; m[2] ^= p[2];
    }
    return true;
}

int main() {
    init_all();
    // Build Aut_f0 orbits of caps9
    vector<array<int, 27>> aut_f0;
    for (int a00 = 0; a00 < 3; a00++)
    for (int a01 = 0; a01 < 3; a01++)
    for (int a10 = 0; a10 < 3; a10++)
    for (int a11 = 0; a11 < 3; a11++) {
        if ((a00 * a11 - a01 * a10 + 9) % 3 == 0) continue;
        for (int s : {1, 2})
        for (int c0 = 0; c0 < 3; c0++)
        for (int c1 = 0; c1 < 3; c1++)
        for (int tx = 0; tx < 3; tx++)
        for (int ty = 0; ty < 3; ty++)
        for (int tq = 0; tq < 3; tq++) {
            array<int, 27> perm;
            for (int x = 0; x < 3; x++)
            for (int y = 0; y < 3; y++)
            for (int q = 0; q < 3; q++)
                perm[idx3(x,y,q)] = idx3((a00*x+a01*y+tx)%3, (a10*x+a11*y+ty)%3, (s*q+c0*x+c1*y+tq)%3);
            aut_f0.push_back(perm);
        }
    }
    unordered_set<uint32_t> vis;
    vector<pair<uint32_t, int>> reps9;
    for (uint32_t m : caps9) {
        if (vis.count(m)) continue;
        int sz = 0;
        for (const auto& perm : aut_f0) {
            uint32_t nm = 0, tmp = m;
            while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; nm |= (1u << perm[i]); }
            if (vis.insert(nm).second) sz++;
        }
        reps9.push_back({m, sz});
    }
    cout << "9-cap orbits under Aut_f0: " << reps9.size() << "\n";
    for (int oi = 0; oi < (int)reps9.size(); oi++) {
        uint32_t m0 = reps9[oi].first;
        // Count how many 9-caps m1 have at least one 8-cap m2 with is_red_81(m0, m1, m2)!
        int good_m1 = 0;
        long long total_pairs = 0;
        int max_m2_for_m1 = 0;
        for (uint32_t m1 : caps9) {
            int cnt2 = 0;
            for (uint32_t m2 : caps8) {
                if (is_red_81(m0, m1, m2)) cnt2++;
            }
            if (cnt2 > 0) { good_m1++; total_pairs += cnt2; max_m2_for_m1 = max(max_m2_for_m1, cnt2); }
        }
        // Print fiber distribution of m0 over (x, y) in C_3^2 (9 vertical z-columns of size 3!)
        int col_cnt[9] = {0};
        for (int p = 0; p < 27; p++) if ((m0 >> p) & 1u) col_cnt[p / 3]++;
        cout << "Orbit " << oi << " (size=" << reps9[oi].second << ", z-col weights=[";
        for (int c = 0; c < 9; c++) cout << col_cnt[c] << (c < 8 ? "," : "");
        cout << "]): good m1 (out of 2106) = " << good_m1
             << ", total (m1,m2) pairs = " << total_pairs << ", max m2 per m1 = " << max_m2_for_m1 << "\n";
    }
    return 0;
}
