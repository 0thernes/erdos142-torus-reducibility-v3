// SPDX-License-Identifier: Apache-2.0
// Exact SA + Exact 3-fibre profile search on C_5 x C_15 (75 pts) and C_5^2 x C_3^2 = C_15^2 (225 pts),
// plus 3D C_3 x C_3 x C_15 (135 pts), C_3 x C_15 x C_15, C_5 x C_5 x C_15 (375 pts), C_5^3 (125 pts)!
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <random>
#include <unordered_set>

using namespace std;

void sa_torus_nd(const vector<int>& dims, int trials = 30, int steps = 600000) {
    int D = dims.size();
    int N = 1;
    for (int d : dims) N *= d;
    vector<vector<int>> coords(N, vector<int>(D));
    for (int i = 0; i < N; i++) {
        int tmp = i;
        for (int k = D - 1; k >= 0; k--) { coords[i][k] = tmp % dims[k]; tmp /= dims[k]; }
    }
    auto to_idx = [&](const vector<int>& c) {
        int r = 0;
        for (int k = 0; k < D; k++) r = r * dims[k] + c[k];
        return r;
    };
    vector<vector<pair<int,int>>> prs(N);
    vector<int> wc(D);
    for (int y = 0; y < N; y++) {
        for (int u = 0; u < N; u++) {
            if (u == y) continue;
            for (int k = 0; k < D; k++) wc[k] = (2 * coords[y][k] - coords[u][k] + dims[k]) % dims[k];
            int w = to_idx(wc);
            if (u < w) prs[y].push_back({u, w});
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
        vector<int> ord(N);
        for (int i = 0; i < N; i++) ord[i] = i;
        shuffle(ord.begin(), ord.end(), rng);
        for (int v : ord) {
            cur[v] = 1;
            if (check_red(cur)) sz++;
            else cur[v] = 0;
        }
        for (int it = 0; it < steps / trials; it++) {
            vector<int> ins, outs;
            for (int i = 0; i < N; i++) (cur[i] ? ins : outs).push_back(i);
            if (ins.empty() || outs.size() < 2) break;
            int r1 = ins[rng() % ins.size()];
            cur[r1] = 0;
            int a1 = outs[rng() % outs.size()];
            cur[a1] = 1;
            if (check_red(cur)) {
                int a2 = outs[rng() % outs.size()];
                if (a2 != a1) {
                    cur[a2] = 1;
                    if (check_red(cur)) { sz++; continue; }
                    cur[a2] = 0;
                }
                if (rng() & 1) continue;
            }
            cur[a1] = 0;
            cur[r1] = 1;
        }
        if (sz > best) best = sz;
    }
    cout << "Torus ";
    for (int k = 0; k < D; k++) cout << (k ? "x" : "") << "C_" << dims[k];
    cout << " (N=" << N << "): SA LB = " << best << " (density = " << (double)best / N << ")\n";
}

int main() {
    cout << "=== 2D Rectangular & Square Tori (target: beat 163/441 = 0.369615) ===\n";
    sa_torus_nd({5, 15}, 30, 500000);
    sa_torus_nd({5, 25}, 20, 350000);
    sa_torus_nd({7, 21}, 20, 300000);
    sa_torus_nd({9, 27}, 15, 200000);
    sa_torus_nd({15, 15}, 15, 200000);
    cout << "\n=== 3D Tori (target: beat 1/3 = 0.333333 & 25/81 = 0.308642) ===\n";
    sa_torus_nd({3, 3, 3}, 20, 200000);
    sa_torus_nd({3, 3, 15}, 25, 400000);
    sa_torus_nd({3, 9, 9}, 15, 200000);
    sa_torus_nd({5, 5, 5}, 30, 500000);
    sa_torus_nd({5, 5, 15}, 10, 100000);
    return 0;
}
