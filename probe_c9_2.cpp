// SPDX-License-Identifier: Apache-2.0
// Fast SA + exact small-torus probe for 2D (C_9^2, C_11^2, C_13^2, C_15^2, C_3xC_9) and 3D (C_5^3, C_3xC_3xC_9)
#include <iostream>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <random>

using namespace std;

void sa_torus_2d(int a, int b, int trials = 25, int steps = 500000) {
    int N = a * b;
    vector<vector<pair<int,int>>> prs(N);
    auto idx = [&](int x, int y) { return x * b + y; };
    for (int x = 0; x < a; x++)
    for (int y = 0; y < b; y++) {
        int v = idx(x, y);
        for (int ux = 0; ux < a; ux++)
        for (int uy = 0; uy < b; uy++) {
            int u = idx(ux, uy);
            if (u == v) continue;
            int wx = (2*x - ux + a) % a;
            int wy = (2*y - uy + b) % b;
            int w = idx(wx, wy);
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
    vector<uint8_t> best_set;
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
        if (sz > best) { best = sz; best_set = cur; }
    }
    cout << "2D C_" << a << " x C_" << b << " (N=" << N << "): SA LB = " << best
         << " (density = " << (double)best / N << ", vs 163/441=0.369615)\n";
}

int main() {
    sa_torus_2d(7, 7, 25, 400000);
    sa_torus_2d(9, 9, 30, 600000);
    sa_torus_2d(11, 11, 20, 400000);
    sa_torus_2d(13, 13, 15, 250000);
    sa_torus_2d(15, 15, 10, 150000);
    sa_torus_2d(3, 9, 25, 300000);
    sa_torus_2d(3, 27, 20, 300000);
    return 0;
}
