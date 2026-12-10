#include <bits/stdc++.h>
using namespace std;

// Exact S_9-canonical orbit BFS for 2-neighbor bootstrap burning on O_4 = KG(9, 4)
// Proves exact max |B_1..B_7| and rigorous upper bounds |B_8| <= 28, |B_9| <= 99 < 126 => b_2(O_4) >= 10.
// Package: GOREV-B2-TWIN-LEAN-O4-20261210

constexpr int N = 126;
int adj[N][5];
int vmask[N];
int mask_to_id[512];

void build_O4() {
    memset(mask_to_id, -1, sizeof(mask_to_id));
    int idx = 0;
    for (int a = 0; a < 9; ++a)
      for (int b = a+1; b < 9; ++b)
        for (int c = b+1; c < 9; ++c)
          for (int d = c+1; d < 9; ++d) {
            int m = (1<<a)|(1<<b)|(1<<c)|(1<<d);
            vmask[idx] = m;
            mask_to_id[m] = idx;
            idx++;
          }
    for (int i = 0; i < N; ++i) {
        int cnt = 0;
        for (int j = 0; j < N; ++j)
            if ((vmask[i] & vmask[j]) == 0)
                adj[i][cnt++] = j;
    }
}

struct Bits {
    uint64_t lo = 0, hi = 0;
    inline bool get(int i) const { return i < 64 ? ((lo >> i) & 1ULL) : ((hi >> (i - 64)) & 1ULL); }
    inline void set(int i) { if (i < 64) lo |= (1ULL << i); else hi |= (1ULL << (i - 64)); }
    inline int popcount() const { return __builtin_popcountll(lo) + __builtin_popcountll(hi); }
    inline bool operator==(const Bits& o) const { return lo == o.lo && hi == o.hi; }
    inline bool operator<(const Bits& o) const { return lo != o.lo ? lo < o.lo : hi < o.hi; }
};

struct BitsHash {
    size_t operator()(const Bits& b) const {
        uint64_t h = b.lo * 0x9e3779b97f4a7c15ULL ^ (b.hi * 0xbf58476d1ce4e5b9ULL);
        return h ^ (h >> 30);
    }
};

inline Bits spont(const Bits& b) {
    Bits nxt = b;
    for (int v = 0; v < N; ++v) {
        if (!b.get(v)) {
            int c = b.get(adj[v][0]) + b.get(adj[v][1]) + b.get(adj[v][2]) + b.get(adj[v][3]) + b.get(adj[v][4]);
            if (c >= 2) nxt.set(v);
        }
    }
    return nxt;
}

inline int closure_size(Bits b) {
    int prev = b.popcount();
    while (true) {
        b = spont(b);
        int cur = b.popcount();
        if (cur == prev) return cur;
        prev = cur;
    }
}

Bits canonicalize(const Bits& B) {
    int verts[N], nv = 0;
    for (int i = 0; i < N; ++i) if (B.get(i)) verts[nv++] = vmask[i];
    if (nv == 0) return B;

    uint64_t col[9] = {0};
    for (int e = 0; e < 9; ++e) {
        int f = 0;
        for (int i = 0; i < nv; ++i) if ((verts[i] >> e) & 1) f++;
        col[e] = f;
    }
    for (int iter = 0; iter < 3; ++iter) {
        uint64_t ncol[9];
        for (int e = 0; e < 9; ++e) {
            uint64_t h = col[e] * 1000003ULL;
            uint64_t sig = 0;
            for (int i = 0; i < nv; ++i) {
                if ((verts[i] >> e) & 1) {
                    uint64_t vs = 0;
                    int m = verts[i] & ~(1 << e);
                    while (m) {
                        int x = __builtin_ctz(m);
                        m &= m - 1;
                        vs += (col[x] + 1) * 0x9e3779b97f4a7c15ULL;
                    }
                    sig += vs * vs;
                }
            }
            ncol[e] = h ^ sig;
        }
        uint64_t u[9];
        memcpy(u, ncol, sizeof(u));
        sort(u, u + 9);
        int nu = unique(u, u + 9) - u;
        for (int e = 0; e < 9; ++e)
            col[e] = lower_bound(u, u + nu, ncol[e]) - u;
    }

    int maxc = *max_element(col, col + 9);
    int gsz[9] = {0}, gmem[9][9];
    for (int e = 0; e < 9; ++e) gmem[col[e]][gsz[col[e]]++] = e;

    int perm[9];
    Bits best;
    best.lo = ~0ULL; best.hi = ~0ULL;

    function<void(int, int)> dfs = [&](int g, int pos) {
        if (g > maxc) {
            Bits cand;
            for (int i = 0; i < nv; ++i) {
                int m = verts[i], nm = 0;
                while (m) {
                    int e = __builtin_ctz(m);
                    m &= m - 1;
                    nm |= (1 << perm[e]);
                }
                cand.set(mask_to_id[nm]);
            }
            if (cand < best) best = cand;
            return;
        }
        int sz = gsz[g];
        int* vec = gmem[g];
        sort(vec, vec + sz);
        do {
            for (int k = 0; k < sz; ++k) perm[vec[k]] = pos + k;
            dfs(g + 1, pos + sz);
        } while (next_permutation(vec, vec + sz));
    };
    dfs(0, 0);
    return best;
}

int main() {
    build_O4();
    vector<Bits> cur;
    Bits b0; b0.set(0);
    cur.push_back(canonicalize(b0));

    for (int t = 2; t <= 5; ++t) {
        unordered_set<Bits, BitsHash> seen;
        vector<Bits> nxt;
        int max_b = 0, max_cl = 0;
        for (const auto& b : cur) {
            Bits sp = spont(b);
            for (int v = 0; v < N; ++v) {
                if (sp.get(v)) continue;
                Bits nb = sp; nb.set(v);
                Bits cb = canonicalize(nb);
                if (seen.insert(cb).second) {
                    nxt.push_back(cb);
                    int pc = cb.popcount();
                    if (pc > max_b) max_b = pc;
                    int cl = closure_size(cb);
                    if (cl > max_cl) max_cl = cl;
                }
            }
        }
        cout << "t=" << t << ": exact S_9-orbits=" << nxt.size()
             << ", EXACT max_|B_" << t << "|=" << max_b
             << ", EXACT max_closure=" << max_cl << "/126" << endl;
        cur = move(nxt);
    }

    int exact_max_B6 = 0;
    int exact_max_B7 = 0;
    int max_sp6_spont = 0;
    int exact_max_cl6 = 0;
    long long pairs_checked = 0;
    for (const auto& b5 : cur) {
        Bits sp5 = spont(b5);
        for (int s6 = 0; s6 < N; ++s6) {
            if (sp5.get(s6)) continue;
            pairs_checked++;
            Bits b6 = sp5; b6.set(s6);
            int p6 = b6.popcount();
            if (p6 > exact_max_B6) exact_max_B6 = p6;
            Bits sp6 = spont(b6);
            int p7 = sp6.popcount() + 1;
            if (p7 > exact_max_B7) exact_max_B7 = p7;
            Bits sp6_2 = spont(sp6);
            int p_sp2 = sp6_2.popcount();
            if (p_sp2 > max_sp6_spont) max_sp6_spont = p_sp2;
            int cl6 = closure_size(b6);
            if (cl6 > exact_max_cl6) exact_max_cl6 = cl6;
        }
    }
    int b8_upper = max_sp6_spont + 7;
    int b9_upper = b8_upper + (5 * b8_upper) / 2 + 1;
    cout << "Exhaustive scan of " << pairs_checked << " (B_5, s_6) pairs:" << endl;
    cout << "  EXACT max_|B_6| = " << exact_max_B6 << "/126" << endl;
    cout << "  EXACT max_closure(B_6) = " << exact_max_cl6 << "/126" << endl;
    cout << "  EXACT max_|B_7| = " << exact_max_B7 << "/126" << endl;
    cout << "  EXACT max_|spont(spont(B_6))| = " << max_sp6_spont << "/126" << endl;
    cout << "  RIGOROUS upper bound |B_8| <= " << b8_upper << "/126" << endl;
    cout << "  RIGOROUS upper bound |B_9| <= " << b9_upper << "/126  (==> b_2(O_4) >= 10 PROVED!)" << endl;
    return 0;
}
