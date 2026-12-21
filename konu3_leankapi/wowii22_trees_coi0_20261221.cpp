// Clean-room C++17 COI=0 verifier for WOWII Conjecture 22 on unlabeled free trees.
// Generates every unlabeled free tree on n vertices exactly once via Jordan's Centroid Theorem (1869)
// combined with Beyer-Hedetniemi (1980) canonical rooted-tree level-sequence enumeration:
//   - Unicentroidal trees: canonical rooted trees on n vertices with every root-child subtree size <= floor((n-1)/2).
//   - Bicentroidal trees (even n): unordered pairs (T_i, T_j), i <= j, of canonical rooted trees on n/2 vertices.
// Computes exact integer Wiener index S_all and periphery distance sum S_B in O(n) via 2-pass tree DP.

#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using namespace std;

static int N;
static int L[64];
static int par[64];
static int sub_sz[64];
static int down_sum[64];
static int tot_dist[64];
static int down1[64], down2[64], down1_child[64], up_ecc[64];
static int child_head[64], child_next[64];

static uint64_t total_trees = 0;
static uint64_t w22_count = 0;
static uint64_t c22_count = 0;

static inline void eval_tree() {
    total_trees++;

    int last_at_depth[64];
    last_at_depth[0] = 1;
    par[1] = 0;
    for (int i = 1; i <= N; ++i) {
        child_head[i] = 0;
    }
    for (int i = 2; i <= N; ++i) {
        int d = L[i];
        int p = last_at_depth[d - 1];
        par[i] = p;
        child_next[i] = child_head[p];
        child_head[p] = i;
        last_at_depth[d] = i;
    }

    // Bottom-up pass (reverse topological order)
    for (int i = N; i >= 1; --i) {
        int sz = 1;
        int dsum = 0;
        int d1 = 0, d2 = 0, d1c = 0;
        for (int c = child_head[i]; c != 0; c = child_next[c]) {
            sz += sub_sz[c];
            dsum += down_sum[c] + sub_sz[c];
            int cand = down1[c] + 1;
            if (cand > d1) {
                d2 = d1;
                d1 = cand;
                d1c = c;
            } else if (cand > d2) {
                d2 = cand;
            }
        }
        sub_sz[i] = sz;
        down_sum[i] = dsum;
        down1[i] = d1;
        down2[i] = d2;
        down1_child[i] = d1c;
    }

    // Top-down rerooting pass (topological order)
    tot_dist[1] = down_sum[1];
    up_ecc[1] = 0;
    int diam = down1[1];
    int64_t S_all = tot_dist[1];

    for (int i = 2; i <= N; ++i) {
        int p = par[i];
        tot_dist[i] = tot_dist[p] + (N - 2 * sub_sz[i]);
        S_all += tot_dist[i];

        int via_p = up_ecc[p] + 1;
        int sibling = (down1_child[p] == i) ? (down2[p] + 1) : (down1[p] + 1);
        int ue = (via_p > sibling) ? via_p : sibling;
        up_ecc[i] = ue;
        int ecc = (down1[i] > ue) ? down1[i] : ue;
        if (ecc > diam) diam = ecc;
    }

    int64_t B_cnt = 0;
    int64_t S_B = 0;
    for (int i = 1; i <= N; ++i) {
        int ecc = (down1[i] > up_ecc[i]) ? down1[i] : up_ecc[i];
        if (ecc == diam) {
            B_cnt++;
            S_B += tot_dist[i];
        }
    }

    // Exact integer test for w22: avgV > avgB <=> S_all * |B| > n * S_B
    if (S_all * B_cnt > static_cast<int64_t>(N) * S_B) {
        w22_count++;
        // Exact integer test for c22: ceil(2 * avgV) > ceil(2 * avgB)
        int64_t denV = static_cast<int64_t>(N) * (N - 1);
        int64_t denB = B_cnt * (N - 1);
        int64_t ceil2V = (2 * S_all + denV - 1) / denV;
        int64_t ceil2B = (2 * S_B + denB - 1) / denB;
        if (ceil2V > ceil2B) {
            c22_count++;
        }
    }
}

static void run_for_n(int n_val) {
    N = n_val;
    total_trees = 0;
    w22_count = 0;
    c22_count = 0;

    if (N == 1) {
        total_trees = 1;
        return;
    }

    const int cap = (N - 1) / 2;
    for (int i = 1; i <= N; ++i) L[i] = i - 1;

    auto check_unicentroid = [&]() -> bool {
        int last_one = 2;
        for (int i = 3; i <= N; ++i) {
            if (L[i] == 1) {
                if (i - last_one > cap) return false;
                last_one = i;
            }
        }
        return ((N + 1) - last_one <= cap);
    };

    // 1. Unicentroidal free trees
    while (true) {
        if (check_unicentroid()) {
            eval_tree();
        }
        int p = N;
        while (p >= 2 && L[p] == 1) --p;
        if (p < 2) break;
        int target = L[p] - 1;
        int q = p - 1;
        while (L[q] != target) --q;
        int diff = p - q;
        for (int i = p; i <= N; ++i) {
            L[i] = L[i - diff];
        }
    }

    // 2. Bicentroidal free trees (even N)
    if (N % 2 == 0) {
        int m = N / 2;
        vector<vector<int>> half_trees;
        vector<int> H(m + 1);
        for (int i = 1; i <= m; ++i) H[i] = i - 1;
        while (true) {
            half_trees.push_back(H);
            int p = m;
            while (p >= 2 && H[p] == 1) --p;
            if (p < 2) break;
            int target = H[p] - 1;
            int q = p - 1;
            while (H[q] != target) --q;
            int diff = p - q;
            for (int i = p; i <= m; ++i) {
                H[i] = H[i - diff];
            }
        }
        const size_t K = half_trees.size();
        for (size_t i = 0; i < K; ++i) {
            const auto& Ti = half_trees[i];
            for (int x = 1; x <= m; ++x) L[x] = Ti[x];
            for (size_t j = i; j < K; ++j) {
                const auto& Tj = half_trees[j];
                for (int x = 1; x <= m; ++x) L[m + x] = Tj[x] + 1;
                eval_tree();
            }
        }
    }
}

int main(int argc, char** argv) {
    int n_min = 1, n_max = 20;
    if (argc >= 3) {
        n_min = atoi(argv[1]);
        n_max = atoi(argv[2]);
    }
    for (int n = n_min; n <= n_max; ++n) {
        auto t0 = chrono::steady_clock::now();
        run_for_n(n);
        auto t1 = chrono::steady_clock::now();
        double sec = chrono::duration<double>(t1 - t0).count();
        cout << "n=" << n
             << " A000055=" << total_trees
             << " w22=" << w22_count
             << " c22=" << c22_count
             << " time=" << sec << "s" << endl;
    }
    return 0;
}
