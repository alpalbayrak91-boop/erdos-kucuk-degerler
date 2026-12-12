// C++17 Antipodal Parity-Bipartite Meet-in-the-Middle + Anchor Cross-Verifier
#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t;
using u128 = unsigned __int128;

string to_str(u128 x) {
    if (x == 0) return "0";
    string s;
    while (x > 0) { s.push_back(char('0' + int(x % 10))); x /= 10; }
    reverse(s.begin(), s.end());
    return s;
}

bool is_prime_int(int k) {
    if (k < 2) return false;
    if (k % 2 == 0) return k == 2;
    for (int d = 3; d * d <= k; d += 2)
        if (k % d == 0) return false;
    return true;
}

struct CombIndex {
    int N, K;
    vector<int> masks, mask_to_idx;
    void init(int n, int k) {
        N = n; K = k;
        masks.clear();
        mask_to_idx.assign(1 << max(0, n), -1);
        if (k < 0 || k > n) return;
        for (int m = 0; m < (1 << n); m++)
            if (__builtin_popcount(m) == k) {
                mask_to_idx[m] = (int)masks.size();
                masks.push_back(m);
            }
    }
};

u128 solve_A398356_anchor(int n, int anchor_idx) {
    if (n == 0) return 0;
    if (n == 1) return 1;
    vector<int> odds;
    int anchor_val = 2 * anchor_idx + 1;
    for (int i = 0; i < n; i++) if (i != anchor_idx) odds.push_back(2 * i + 1);
    int no = n - 1, ne = n;
    int adj_o0_e = 0;
    for (int j = 0; j < ne; j++) if (is_prime_int(anchor_val * (2*j + 2) + 1)) adj_o0_e |= (1 << j);
    vector<int> adj_o_e(no, 0), adj_e_o(ne, 0);
    for (int i = 0; i < no; i++)
        for (int j = 0; j < ne; j++)
            if (is_prime_int(odds[i] * (2*j + 2) + 1)) { adj_o_e[i] |= (1 << j); adj_e_o[j] |= (1 << i); }
    int m = n / 2, total_pairs = n / 2, e_steps = (n + 1) / 2;
    CombIndex co_prev, ce_prev;
    co_prev.init(no, 0); ce_prev.init(ne, 1);
    vector<u64> dp_e(ce_prev.masks.size(), 0), dp_o;
    for (size_t ie = 0; ie < ce_prev.masks.size(); ie++) if (adj_o0_e & ce_prev.masks[ie]) dp_e[ie] = 1;
    for (int step = 1; step <= total_pairs; step++) {
        CombIndex co_next; co_next.init(no, step);
        size_t num_o = co_next.masks.size(), num_e = ce_prev.masks.size();
        dp_o.assign(num_o * num_e * step, 0);
        for (size_t io_p = 0; io_p < co_prev.masks.size(); io_p++) {
            int mo_p = co_prev.masks[io_p];
            for (size_t ie = 0; ie < num_e; ie++) {
                int me = ce_prev.masks[ie];
                const u64* base_in = &dp_e[(io_p * num_e + ie) * step];
                int tmp_e = me;
                for (int pe = 0; pe < step; pe++) {
                    int lsb_e = tmp_e & -tmp_e; int ej = __builtin_ctz(lsb_e); tmp_e ^= lsb_e;
                    u64 val = base_in[pe]; if (!val) continue;
                    int avail_o = adj_e_o[ej] & (~mo_p);
                    while (avail_o) {
                        int lsb_o = avail_o & -avail_o; avail_o ^= lsb_o;
                        int mo_n = mo_p | lsb_o;
                        dp_o[(co_next.mask_to_idx[mo_n] * num_e + ie) * step + __builtin_popcount(mo_n & (lsb_o - 1))] += val;
                    }
                }
            }
        }
        co_prev = move(co_next);
        if (step < e_steps) {
            vector<u64>().swap(dp_e);
            CombIndex ce_next; ce_next.init(ne, step + 1);
            size_t num_e_next = ce_next.masks.size();
            dp_e.assign(co_prev.masks.size() * num_e_next * (step + 1), 0);
            for (size_t io = 0; io < co_prev.masks.size(); io++) {
                int mo = co_prev.masks[io];
                for (size_t ie_p = 0; ie_p < ce_prev.masks.size(); ie_p++) {
                    int me_p = ce_prev.masks[ie_p];
                    const u64* base_in = &dp_o[(io * ce_prev.masks.size() + ie_p) * step];
                    int tmp_o = mo;
                    for (int po = 0; po < step; po++) {
                        int lsb_o = tmp_o & -tmp_o; int oi = __builtin_ctz(lsb_o); tmp_o ^= lsb_o;
                        u64 val = base_in[po]; if (!val) continue;
                        int avail_e = adj_o_e[oi] & (~me_p);
                        while (avail_e) {
                            int lsb_e = avail_e & -avail_e; avail_e ^= lsb_e;
                            int me_n = me_p | lsb_e;
                            dp_e[(io * num_e_next + ce_next.mask_to_idx[me_n]) * (step + 1) + __builtin_popcount(me_n & (lsb_e - 1))] += val;
                        }
                    }
                }
            }
            vector<u64>().swap(dp_o);
            ce_prev = move(ce_next);
        }
    }
    int full_o = (1 << no) - 1, full_e = (1 << ne) - 1;
    u128 dir_total = 0;
    if (n % 2 == 1) {
        int k_e = m + 1; size_t num_e = ce_prev.masks.size();
        for (size_t io = 0; io < co_prev.masks.size(); io++) {
            int mo = co_prev.masks[io], io_c = co_prev.mask_to_idx[full_o ^ mo];
            for (size_t ie = 0; ie < num_e; ie++) {
                int me = ce_prev.masks[ie];
                const u64* row1 = &dp_e[(io * num_e + ie) * k_e];
                int tmp_e = me;
                for (int pe = 0; pe < k_e; pe++) {
                    int lsb_e = tmp_e & -tmp_e; tmp_e ^= lsb_e;
                    u64 v1 = row1[pe]; if (!v1) continue;
                    int comp_me = (full_e ^ me) | lsb_e;
                    dir_total += (u128)v1 * (u128)dp_e[(io_c * num_e + ce_prev.mask_to_idx[comp_me]) * k_e + __builtin_popcount(comp_me & (lsb_e - 1))];
                }
            }
        }
    } else {
        int k_o = m; size_t num_e = ce_prev.masks.size();
        for (size_t io = 0; io < co_prev.masks.size(); io++) {
            int mo = co_prev.masks[io];
            for (size_t ie = 0; ie < num_e; ie++) {
                int me = ce_prev.masks[ie], ie_c = ce_prev.mask_to_idx[full_e ^ me];
                const u64* row1 = &dp_o[(io * num_e + ie) * k_o];
                int tmp_o = mo;
                for (int po = 0; po < k_o; po++) {
                    int lsb_o = tmp_o & -tmp_o; tmp_o ^= lsb_o;
                    u64 v1 = row1[po]; if (!v1) continue;
                    int comp_mo = (full_o ^ mo) | lsb_o;
                    dir_total += (u128)v1 * (u128)dp_o[(co_prev.mask_to_idx[comp_mo] * num_e + ie_c) * k_o + __builtin_popcount(comp_mo & (lsb_o - 1))];
                }
            }
        }
    }
    return dir_total / 2;
}

int main() {
    for (int n = 1; n <= 13; n++) {
        cout << "A398356(" << n << ") = " << to_str(solve_A398356_anchor(n, 0))
             << " [anchor3=" << to_str(solve_A398356_anchor(n, min(1, n-1))) << "]\n";
    }
    return 0;
}
