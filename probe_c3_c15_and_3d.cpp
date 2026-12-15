// SPDX-License-Identifier: Apache-2.0
// Fast exact probe on:
//  1) 2D: C_3 x C_15 (45 pts = 5 fibres of C_3^2) and C_3^2 x C_5^2 = C_15^2 (225 pts)
//  2) 3D: C_3 x C_3 x C_15 (135 pts = 5 fibres of C_3^3) -> target: M <= 41 => v_3 <= 41/135 = 0.303704 < 25/81!
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <unordered_set>

using namespace std;

// --- 1. Exact M(C_3 x C_15) (45 points = 5 fibres of C_3^2) ---
// C_3^2 has 9 points; M(C_3^2) = 4! Count all caps of C_3^2 by size!
void solve_c3_c15() {
    // Points of C_3^2: 0..8 = (x, y)
    int lines[12][3] = {
        {0,1,2},{3,4,5},{6,7,8},
        {0,3,6},{1,4,7},{2,5,8},
        {0,4,8},{1,5,6},{2,3,7},
        {0,5,7},{1,3,8},{2,4,6}
    };
    vector<uint16_t> caps[5];
    for (uint16_t m = 0; m < 512; m++) {
        bool ok = true;
        for (int i = 0; i < 12; i++) {
            uint16_t lm = (1u<<lines[i][0]) | (1u<<lines[i][1]) | (1u<<lines[i][2]);
            if ((m & lm) == lm) { ok = false; break; }
        }
        if (ok) {
            int sz = __builtin_popcount(m);
            if (sz <= 4) caps[sz].push_back(m);
        }
    }
    cout << "C_3^2 caps: ";
    for (int s = 0; s <= 4; s++) cout << "sz" << s << "=" << caps[s].size() << " ";
    cout << "\n";

    // Precompute cross-midpoint map in C_3^2 x C_5 (indexed by f in 0..4, p in 0..8):
    // For y in fibre f, a pair (u in fa, w in fb) has u + w = 2*y <=> fa + fb = 2*f (mod 5) AND pa + pb = 2*py (mod 3)!
    // Note: in C_5, for each f, the pairs {fa, fb} with fa + fb = 2f (mod 5) and fa != fb are:
    //   (f-1, f+1) and (f-2, f+2)!
    uint16_t partner[9][9]; // for py, pa in C_3^2, bitmask of pb = 2*py - pa (mod 3)
    for (int py = 0; py < 9; py++) {
        int yx = py / 3, yy = py % 3;
        for (int pa = 0; pa < 9; pa++) {
            int ax = pa / 3, ay = pa % 3;
            int bx = (2*yx - ax + 3) % 3, by = (2*yy - ay + 3) % 3;
            partner[py][pa] = (1u << (bx * 3 + by));
        }
    }
    auto is_red_45 = [&](const array<uint16_t, 5>& init) -> bool {
        array<uint16_t, 5> m = init;
        while (m[0] | m[1] | m[2] | m[3] | m[4]) {
            array<uint16_t, 5> p = {0,0,0,0,0};
            for (int f = 0; f < 5; f++) {
                uint16_t mf = m[f];
                if (!mf) continue;
                int f1a = (f + 4) % 5, f1b = (f + 1) % 5;
                int f2a = (f + 3) % 5, f2b = (f + 2) % 5;
                uint16_t tmp = mf;
                while (tmp) {
                    int py = __builtin_ctz(tmp); tmp &= tmp - 1;
                    bool mid = false;
                    // Check pair (f1a, f1b)
                    uint16_t ta = m[f1a], tb = m[f1b];
                    if (ta && tb) {
                        uint16_t t = ta;
                        while (t) {
                            int pa = __builtin_ctz(t); t &= t - 1;
                            if (tb & partner[py][pa]) { mid = true; break; }
                        }
                    }
                    // Check pair (f2a, f2b)
                    if (!mid) {
                        ta = m[f2a]; tb = m[f2b];
                        if (ta && tb) {
                            uint16_t t = ta;
                            while (t) {
                                int pa = __builtin_ctz(t); t &= t - 1;
                                if (tb & partner[py][pa]) { mid = true; break; }
                            }
                        }
                    }
                    if (!mid) p[f] |= (1u << py);
                }
            }
            if (!(p[0]|p[1]|p[2]|p[3]|p[4])) return false;
            for (int f = 0; f < 5; f++) m[f] ^= p[f];
        }
        return true;
    };

    // Check max sum of 5 fibres (f0,f1,f2,f3,f4) in C_3^2 x C_5!
    // Notice AGL(2,3) acts transitively on ALL 54 caps of size 4!
    // And on 4 fibres {0,1,2,3} (with f4=0), check if (4,4,4,4,0) is possible!
    // Wait: let's test ALL sorted profiles of sum >= 16!
    uint16_t rep4 = caps[4][0];
    // Test (4,4,4,4,0) on {0,1,2,3} (every 4-subset of C_5 is affine-equivalent to {0,1,2,3}!)
    long long h4444 = 0;
    for (uint16_t m1 : caps[4])
    for (uint16_t m2 : caps[4])
    for (uint16_t m3 : caps[4])
        if (is_red_45({rep4, m1, m2, m3, 0})) h4444++;
    cout << "C_3 x C_15 (4,4,4,4,0) hits (fix f0=rep4): " << h4444 << "\n";

    // Test (4,4,4,3,3) (sum 18) and (4,4,3,3,3) (sum 17) and (4,4,4,3,2) (sum 17)!
    // Check ALL 5-tuples with max=4 and sum >= 17 (fixing f0=rep4 up to C_5 rotation, checking all placements of remaining 4s)!
    // Wait: C_5 has 54 caps of sz 4, 72 caps of sz 3!
    // Let's test ALL (4,4,4,4,x)? We already tested (4,4,4,4,0)!
    // If h4444 == 0, then AT MOST THREE 4-fibres can exist on ANY C_5 line!
    // Check (4,4,4,3,3) for the TWO non-equivalent placements of the three 4s in C_5: {0,1,2} and {0,1,3}!
    for (auto pos : vector<array<int,5>>{{4,4,4,3,3}, {4,4,3,4,3}, {4,4,4,3,2}, {4,4,3,4,2}, {4,4,3,3,3}, {4,3,4,3,3}}) {
        // Fix pos[0]=4 -> rep4, iterate over remaining 4 fibres!
        long long hits = 0;
        // Wait: 54*54*72*72 = 15M -> ~0.3s!
        // Quick prune: first check 3-fibre subset? No, 4 fibres might still peel via f4!
        // Actually 4-fibre subset MUST be reducible too (hereditary!!)!
        // YES!! Midpoint-reducibility is HEREDITARY (every subset of a reducible set is reducible)!!
        for (uint16_t m1 : caps[pos[1]]) {
            for (uint16_t m2 : caps[pos[2]]) {
                if (!is_red_45({rep4, m1, m2, 0, 0})) continue;
                for (uint16_t m3 : caps[pos[3]]) {
                    if (!is_red_45({rep4, m1, m2, m3, 0})) continue;
                    for (uint16_t m4 : caps[pos[4]]) {
                        if (is_red_45({rep4, m1, m2, m3, m4})) { hits++; goto done_pos; }
                    }
                }
            }
        }
        done_pos:
        cout << "C_3 x C_15 profile (" << pos[0] << "," << pos[1] << "," << pos[2] << "," << pos[3] << "," << pos[4]
             << ") sum=" << (pos[0]+pos[1]+pos[2]+pos[3]+pos[4]) << ": " << (hits ? "EXISTS" : "IMPOSSIBLE (0)") << "\n";
    }
}

// --- 2. Test C_3^3 x C_5 = C_3 x C_3 x C_15 (135 pts): can (9,9,9,9,0) exist?! ---
void test_c3_3_c5() {
    // Recall C_3^3 has 2106 caps of size 9, and AGL(3,3) acts transitively on ALL 2106 9-caps?
    // Wait: let's check how many AGL(3,3) orbits of 9-caps exist in C_3^3!
    // In C_3^3 x C_5, the automorphisms of C_3^3 x {id} act as the FULL AGL(3,3) on ALL 5 fibres simultaneously!
    // Because C_3^3 and C_5 are a DIRECT PRODUCT (gcd(3, 5) = 1)!!
    // WAIT A SECOND!! STOP AND REALIZE THAT!!
    // In C_3^3 x C_5 (DIRECT PRODUCT!), ANY g in AGL(3, 3) applied to ALL 5 fibres preserves midpoints!
    // And in AG(3, 3), EVERY 9-cap is an elliptic quadric? Let's check how many AGL(3,3) orbits of 9-caps exist!
    unordered_set<uint32_t> seen;
    vector<array<int,3>> lines;
    auto idx3 = [](int x,int y,int z){return x*9+y*3+z;};
    for (int u = 0; u < 27; u++) {
        int ux=u/9, uy=(u/3)%3, uz=u%3;
        for (int v = u+1; v < 27; v++) {
            int vx=v/9, vy=(v/3)%3, vz=v%3;
            int w = idx3((6-ux-vx)%3, (6-uy-vy)%3, (6-uz-vz)%3);
            if (v < w) {
                uint32_t m = (1u<<u)|(1u<<v)|(1u<<w);
                if (seen.insert(m).second) lines.push_back({u,v,w});
            }
        }
    }
    int pt_lines[27][13], pt_lcnt[27]={0};
    for (int i=0;i<(int)lines.size();i++) for (int p:lines[i]) pt_lines[p][pt_lcnt[p]++]=i;
    int locc[120]={0};
    vector<uint32_t> caps9;
    auto dfs = [&](auto& self, int v, uint32_t cur, int sz) -> void {
        if (sz + (27-v) < 9) return;
        if (v == 27) { if (sz == 9) caps9.push_back(cur); return; }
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
    cout << "\nC_3^3 caps of size 9: " << caps9.size() << "\n";

    // Precompute partner[py][pa] in C_3^3 (2*py - pa mod 3 = -py - pa mod 3)
    uint32_t partner3[27][27];
    for (int py = 0; py < 27; py++) {
        int yx=py/9, yy=(py/3)%3, yz=py%3;
        for (int pa = 0; pa < 27; pa++) {
            int ax=pa/9, ay=(pa/3)%3, az=pa%3;
            int bx=(2*yx-ax+3)%3, by=(2*yy-ay+3)%3, bz=(2*yz-az+3)%3;
            partner3[py][pa] = (1u << idx3(bx, by, bz));
        }
    }
    // Check if (m0, m1, m2) on fibres {0, 1, 2} of C_5 is reducible?
    // Wait: on {0, 1, 2} in C_5:
    //   0 + 2 = 2*1 (so fibre 1 has midpoint pairs (f0, f2))
    //   Does 0 or 2 have ANY midpoint pair inside {0, 1, 2}?
    //   2*0 = 0 = 1+4 (4 not in), 2+3 (3 not in) -> NO! So fibre 0 and fibre 2 peel immediately!
    // What about {0, 1, 2, 3} in C_5?
    //   0: 2*0 = 0 = 2+3 (mod 5)! So (f2, f3) pairs hit f0!
    //   1: 2*1 = 2 = 0+2 (mod 5)! So (f0, f2) pairs hit f1!
    //   2: 2*2 = 4 = 1+3 (mod 5)! So (f1, f3) pairs hit f2!
    //   3: 2*3 = 1 = 0+1 (mod 5)! So (f0, f1) pairs hit f3!
    // EVERY SINGLE ONE OF THE FOUR FIBRES {0, 1, 2, 3} IS A MIDPOINT OF TWO OTHERS IN C_5!!
    // Check if 4 identical copies of a 9-cap on {0,1,2,3} has a free point? NO! If m0=m1=m2=m3, every x is midpoint of (x,x)??
    // WAIT: (x, f0) and (x, f2) are DISTINCT points (different fibre!), so (x, f1) IS midpoint of (x, f0) and (x, f2)!!
    // So in C_3^3 x C_5, (x, f1) is midpoint of (x, f0) and (x, f2) EVEN WHEN pa == py == pb!!
    // Check whether ANY 4-tuple (m0, m1, m2, m3) of 9-caps on {0,1,2,3} in C_3^3 x C_5 is reducible (sample first)!
    auto is_red_4f = [&](uint32_t a, uint32_t b, uint32_t c, uint32_t d) -> bool {
        uint32_t m[4] = {a, b, c, d};
        // Pairs for each fibre: 0:(2,3), 1:(0,2), 2:(1,3), 3:(0,1)
        const int pa_f[4] = {2, 0, 1, 0};
        const int pb_f[4] = {3, 2, 3, 1};
        while (m[0] | m[1] | m[2] | m[3]) {
            uint32_t p[4] = {0, 0, 0, 0};
            for (int f = 0; f < 4; f++) {
                uint32_t mf = m[f], ma = m[pa_f[f]], mb = m[pb_f[f]];
                if (!ma || !mb) { p[f] = mf; continue; }
                uint32_t tmp = mf;
                while (tmp) {
                    int py = __builtin_ctz(tmp); tmp &= tmp - 1;
                    bool mid = false;
                    uint32_t t = ma;
                    while (t) {
                        int pa = __builtin_ctz(t); t &= t - 1;
                        if (mb & partner3[py][pa]) { mid = true; break; }
                    }
                    if (!mid) p[f] |= (1u << py);
                }
            }
            if (!(p[0]|p[1]|p[2]|p[3])) return false;
            for (int f = 0; f < 4; f++) m[f] ^= p[f];
        }
        return true;
    };
    // Quick check: how many 4-tuples of 9-caps (fixing m0=caps9[0]) out of first 50*50*50 are reducible?
    int hits = 0, tested = 0;
    for (int i = 0; i < 60; i++)
    for (int j = 0; j < 60; j++)
    for (int k = 0; k < 60; k++) {
        tested++;
        if (is_red_4f(caps9[0], caps9[i], caps9[j], caps9[k])) hits++;
    }
    cout << "Sampled " << tested << " (9,9,9,9) 4-tuples in C_3^3 x C_5: reducible hits = " << hits << "\n";
}

int main() {
    solve_c3_c15();
    test_c3_3_c5();
    return 0;
}
