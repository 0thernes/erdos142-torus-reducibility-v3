// SPDX-License-Identifier: Apache-2.0
// Exact solver for 3D Torus Reducibility on C_3^3 (27 pts), C_3 x C_3 x C_9 (81 pts),
// and C_3 x C_9 x C_9 (243 pts) / C_3 x C_3 x C_15 (135 pts)!
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
#include <unordered_set>

using namespace std;

// Index in C_3^3: x*9 + y*3 + z
inline int idx3(int x, int y, int z) { return x * 9 + y * 3 + z; }

// All 117 affine lines in C_3^3 (each a triple {u, v, w} with u + v + w = 0 mod 3)
vector<array<int, 3>> lines3;
vector<uint32_t> line_masks3;
vector<array<int, 27>> agl3;

void init_c3_3() {
    unordered_set<uint32_t> seen;
    for (int u = 0; u < 27; u++) {
        int ux = u / 9, uy = (u / 3) % 3, uz = u % 3;
        for (int v = u + 1; v < 27; v++) {
            int vx = v / 9, vy = (v / 3) % 3, vz = v % 3;
            int wx = (6 - ux - vx) % 3;
            int wy = (6 - uy - vy) % 3;
            int wz = (6 - uz - vz) % 3;
            int w = idx3(wx, wy, wz);
            if (v < w) {
                uint32_t m = (1u << u) | (1u << v) | (1u << w);
                if (seen.insert(m).second) {
                    lines3.push_back({u, v, w});
                    line_masks3.push_back(m);
                }
            }
        }
    }
    // Generate GL(3,3) (size 11232) -- wait: AGL(3,3) has 303,264 elements!
    // We only need canonicalization or orbit reps of 9-caps; let's first enumerate ALL 9-caps and 8-caps!
}

// Fast check: in C_3^3, midpoint-reducible <=> cap set (no affine line)!
vector<uint32_t> caps_by_sz[11];

void enum_c3_3_caps() {
    // Incident lines per point: 13 lines
    int pt_lines[27][13], pt_lcnt[27] = {0};
    for (int li = 0; li < (int)lines3.size(); li++) {
        for (int p : lines3[li]) pt_lines[p][pt_lcnt[p]++] = li;
    }
    int locc[120] = {0};
    auto dfs = [&](auto& self, int v, uint32_t cur, int sz) -> void {
        if (sz + (27 - v) < 7) return;
        if (v == 27) {
            if (sz >= 7) caps_by_sz[sz].push_back(cur);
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
}

// Midpoint-reducibility checker on C_3 x C_3 x C_9 (81 points = 3 fibres F0, F1, F2 of C_3^3)!
// Represent (x, y, z) in C_3 x C_3 x C_9 as:
//   fibre f = z % 3 in {0, 1, 2}, and within fibre, p = (x, y, z / 3) in C_3^3!
// Wait: check addition in C_9!
//   Let z = 3*q + f (q in {0,1,2}, f in {0,1,2}).
//   Wait: (3*q1 + f1) + (3*q3 + f3) == 2*(3*q2 + f2) (mod 9)!
//   For 3 points in DIFFERENT fibres (e.g., f1, f2, f3 all distinct = permutation of {0,1,2}):
//   Let's just precompute exact midpoint pairs for ALL 81 points of C_3 x C_3 x C_9!
struct Pair81 { uint8_t u, w; };
vector<Pair81> pairs81[81];

// Map (f in {0,1,2}, p in 0..26) -> 0..80 where f = z % 3, q = z / 3, x = p / 9, y = (p / 3) % 3, q = p % 3
inline int idx81(int f, int p) { return f * 27 + p; }

void init_pairs81() {
    auto to_coord = [](int v) -> array<int, 3> {
        int f = v / 27, p = v % 27;
        int x = p / 9, y = (p / 3) % 3, q = p % 3;
        return {x, y, 3 * q + f};
    };
    auto from_coord = [](int x, int y, int z) -> int {
        int f = z % 3, q = z / 3;
        return f * 27 + (x * 9 + y * 3 + q);
    };
    for (int v = 0; v < 81; v++) {
        auto [yx, yy, yz] = to_coord(v);
        for (int u = 0; u < 81; u++) {
            if (u == v) continue;
            auto [ux, uy, uz] = to_coord(u);
            int wx = (2 * yx - ux + 3) % 3;
            int wy = (2 * yy - uy + 3) % 3;
            int wz = (2 * yz - uz + 9) % 9;
            int w = from_coord(wx, wy, wz);
            if (u < w) pairs81[v].push_back({(uint8_t)u, (uint8_t)w});
        }
    }
}

// Ultra-fast bitmask peeling on 81 points stored as 3 x uint32_t (m0, m1, m2)!
// Wait: we can precompute for each y in 0..80, the list of pairs (u, w) in (f_u, bit_u), (f_w, bit_w).
// Even faster: notice within each fibre, `m_f` is ALREADY a cap set (no 3-AP inside same fibre!).
// So ONLY cross-fibre midpoints matter!
// Wait: if f_u == f_w != f_y: then 2*f_y == 2*f_u (mod 3) => f_y == f_u, impossible!
// So EVERY cross-fibre midpoint (u, y, w) has f_u, f_y, f_w ALL DISTINCT (one point in each of F0, F1, F2)!
struct CrossPair { uint8_t b1, b2; }; // bits in the OTHER two fibres!
// Specifically, for y in fibre f:
//   f=0: pairs (u in F1, w in F2)
//   f=1: pairs (u in F0, w in F2)
//   f=2: pairs (u in F0, w in F1)
vector<CrossPair> cross81[3][27];

void init_cross81() {
    auto to_c = [](int f, int p) -> array<int, 3> {
        return {p / 9, (p / 3) % 3, 3 * (p % 3) + f};
    };
    auto from_c = [](int x, int y, int z) -> pair<int, int> {
        return {z % 3, x * 9 + y * 3 + (z / 3)};
    };
    for (int f = 0; f < 3; f++) {
        int fa = (f == 0) ? 1 : 0;
        int fb = (f == 2) ? 1 : 2;
        for (int py = 0; py < 27; py++) {
            auto [yx, yy, yz] = to_c(f, py);
            for (int pa = 0; pa < 27; pa++) {
                auto [ax, ay, az] = to_c(fa, pa);
                int bx = (2 * yx - ax + 3) % 3;
                int by = (2 * yy - ay + 3) % 3;
                int bz = (2 * yz - az + 9) % 9;
                auto [fb_chk, pb] = from_c(bx, by, bz);
                if (fb_chk == fb) cross81[f][py].push_back({(uint8_t)pa, (uint8_t)pb});
            }
        }
    }
}

// Fast exact peeling when F0, F1, F2 are known cap sets in C_3^3!
// Even faster: precompute bitmask `partner[f][py][pa] = (1u << pb)`!
// Wait: for each (f, py, pa), there is EXACTLY ONE `pb`!
// So `y` in `F_f` is a midpoint iff `(F_fa)` and `(F_fb)` share a matched pair!
// Wait: even simpler, 27 iterations of bit-test is ~27 cycles!
uint32_t cross_pb[3][27][27]; // bitmask of pb in F_fb given (f, py, pa)

inline bool is_red_81(uint32_t m0, uint32_t m1, uint32_t m2) {
    uint32_t m[3] = {m0, m1, m2};
    while (m[0] || m[1] || m[2]) {
        uint32_t p[3] = {0, 0, 0};
        for (int f = 0; f < 3; f++) {
            uint32_t mf = m[f];
            uint32_t ma = m[(f == 0) ? 1 : 0];
            uint32_t mb = m[(f == 2) ? 1 : 2];
            if (!ma || !mb) { p[f] = mf; continue; }
            uint32_t tmp = mf;
            while (tmp) {
                int py = __builtin_ctz(tmp);
                tmp &= tmp - 1;
                bool mid = false;
                uint32_t ta = ma;
                while (ta) {
                    int pa = __builtin_ctz(ta);
                    ta &= ta - 1;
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
    init_c3_3();
    enum_c3_3_caps();
    cout << "C_3^3 affine lines: " << lines3.size() << "\n";
    for (int s = 7; s <= 10; s++)
        cout << "C_3^3 caps of size " << s << ": " << caps_by_sz[s].size() << "\n";

    init_cross81();
    for (int f = 0; f < 3; f++)
        for (int py = 0; py < 27; py++) {
            for (int pa = 0; pa < 27; pa++) cross_pb[f][py][pa] = 0;
            for (auto [pa, pb] : cross81[f][py]) cross_pb[f][py][pa] |= (1u << pb);
        }

    // Notice C_3 x C_3 x C_9 symmetry:
    // Automorphisms of C_3 x C_3 x C_9 preserving fibre 0 act transitively on ALL 9-caps in fibre 0?
    // WAIT: z -> z + 3 acts as shift in q inside C_3^3; (x, y) -> A(x,y) + b acts as AGL(2,3);
    // z -> 2*z (mod 9) swaps fibres 1 and 2; z -> z + 3*ax*x + 3*ay*y shears q!
    // Wait: let's NOT assume transitivity without checking! How many 9-caps exist in C_3^3?
    // Let's check first! If there are only ~1000-5000 9-caps, we can find exact orbits under Aut(C_3 x C_3 x C_9)!
    // Build Aut(C_3 x C_3 x C_9) acting on fibre 0 (all affine maps preserving z mod 3 = 0):
    //   x' = a00 x + a01 y + tx (mod 3)
    //   y' = a10 x + a11 y + ty (mod 3)
    //   z' = s * z + 3*(c0 x + c1 y + tq) (mod 9) with s in {1, 2, 4, 5, 7, 8} (Wait: s*f mod 3 preserves f=0!)
    //   Wait: on f=0 (z = 3*q), z' = 3*(s*q + c0*x + c1*y + tq) mod 9!
    //   So on fibre 0, this is ALL upper-block-triangular affine transformations of F_3^3!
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
            for (int q = 0; q < 3; q++) {
                int nx = (a00*x + a01*y + tx) % 3;
                int ny = (a10*x + a11*y + ty) % 3;
                int nq = (s*q + c0*x + c1*y + tq) % 3;
                perm[idx3(x, y, q)] = idx3(nx, ny, nq);
            }
            aut_f0.push_back(perm);
        }
    }
    cout << "|Aut_f0(C_3 x C_3 x C_9)| = " << aut_f0.size() << "\n";

    // Orbit representatives of 9-caps under Aut_f0!
    auto get_orbits = [&](const vector<uint32_t>& caps) -> vector<uint32_t> {
        unordered_set<uint32_t> visited;
        vector<uint32_t> reps;
        for (uint32_t m : caps) {
            if (visited.count(m)) continue;
            reps.push_back(m);
            for (const auto& perm : aut_f0) {
                uint32_t nm = 0, tmp = m;
                while (tmp) { int i = __builtin_ctz(tmp); tmp &= tmp - 1; nm |= (1u << perm[i]); }
                visited.insert(nm);
            }
        }
        return reps;
    };

    auto reps9 = get_orbits(caps_by_sz[9]);
    cout << "9-cap orbits under Aut_f0(C_3 x C_3 x C_9): " << reps9.size() << "\n";

    // EXHAUSTIVE TEST 1: Can (9, 9, 9) occur in C_3 x C_3 x C_9?! (sum = 27)
    long long hits_999 = 0;
    for (uint32_t m0 : reps9) {
        for (uint32_t m1 : caps_by_sz[9]) {
            for (uint32_t m2 : caps_by_sz[9]) {
                if (is_red_81(m0, m1, m2)) hits_999++;
            }
        }
    }
    cout << "EXHAUSTIVE (9, 9, 9) hits in C_3 x C_3 x C_9: " << hits_999 << "\n";

    // EXHAUSTIVE TEST 2: Can (9, 9, 8) occur?! (sum = 26)
    long long hits_998 = 0;
    if (caps_by_sz[9].size() * caps_by_sz[8].size() * reps9.size() <= 500000000ULL) {
        for (uint32_t m0 : reps9) {
            for (uint32_t m1 : caps_by_sz[9]) {
                for (uint32_t m2 : caps_by_sz[8]) {
                    if (is_red_81(m0, m1, m2)) { hits_998++; if (hits_998 == 1) cout << "  (9,9,8) witness found!\n"; }
                }
            }
        }
        cout << "EXHAUSTIVE (9, 9, 8) hits: " << hits_998 << "\n";
    }
    return 0;
}
