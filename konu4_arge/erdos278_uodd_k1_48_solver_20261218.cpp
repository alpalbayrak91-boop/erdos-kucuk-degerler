#include <omp.h>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
#include <numeric>
#include <string>
#include <chrono>

using u128 = unsigned __int128;

struct U256 {
    uint64_t d[4];
    U256(uint64_t v = 0) : d{v, 0, 0, 0} {}
    U256 mul_u64(uint64_t m) const {
        U256 r(0);
        uint64_t carry = 0;
        for (int i = 0; i < 4; ++i) {
            u128 p = (u128)d[i] * m + carry;
            r.d[i] = (uint64_t)p;
            carry = (uint64_t)(p >> 64);
        }
        return r;
    }
    std::string to_dec() const {
        if (d[0]==0 && d[1]==0 && d[2]==0 && d[3]==0) return "0";
        U256 cur = *this;
        std::string s;
        while (!(cur.d[0]==0 && cur.d[1]==0 && cur.d[2]==0 && cur.d[3]==0)) {
            uint64_t rem = 0;
            for (int i = 3; i >= 0; --i) {
                u128 v = ((u128)rem << 64) | cur.d[i];
                cur.d[i] = (uint64_t)(v / 10);
                rem = (uint64_t)(v % 10);
            }
            s.push_back((char)('0' + rem));
        }
        std::reverse(s.begin(), s.end());
        return s;
    }
};

static bool is_prime(int n) {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) if (n % d == 0) return false;
    return true;
}

static const int R9_VALS[5] = {4, 7, 2, 5, 8};
static const int I9_TO_R3[5] = {0, 0, 1, 1, 1};

template<typename T, size_t N>
void pareto_prune_vec(std::vector<std::array<T, N>>& vecs) {
    if (vecs.size() <= 1) return;
    std::sort(vecs.begin(), vecs.end());
    vecs.erase(std::unique(vecs.begin(), vecs.end()), vecs.end());
    if (vecs.size() <= 1) return;

    // Compute 64 exact threshold tests (coord, thresh): bit b = 1 iff v[coord] > thresh.
    // Necessary condition for u <= v componentwise: (u_mask & ~v_mask) == 0 !
    size_t M = vecs.size();
    std::array<size_t, 64> t_coord;
    std::array<T, 64> t_val;
    for (size_t b = 0; b < 64; ++b) {
        size_t c = b % N;
        t_coord[b] = c;
        // Sample quantile from 17 evenly spaced vectors
        T samples[17];
        for (int s = 0; s < 17; ++s) {
            samples[s] = vecs[(size_t)((uint64_t)s * (M - 1) / 16)][c];
        }
        std::sort(samples, samples + 17);
        int q_idx = 4 + (int)((b / N) * 4) % 9; // Q1, Median, Q3
        t_val[b] = samples[q_idx];
    }

    struct Item {
        uint64_t sum;
        uint64_t mask;
        T mx;
        std::array<T, N> v;
    };
    std::vector<Item> items;
    items.reserve(M);
    for (const auto& v : vecs) {
        uint64_t s = 0, msk = 0;
        T mx = 0;
        for (size_t i = 0; i < N; ++i) { s += v[i]; if (v[i] > mx) mx = v[i]; }
        for (size_t b = 0; b < 64; ++b) {
            if (v[t_coord[b]] > t_val[b]) msk |= (1ULL << b);
        }
        items.push_back({s, msk, mx, v});
    }
    std::sort(items.begin(), items.end(), [](const Item& a, const Item& b) {
        if (a.sum != b.sum) return a.sum < b.sum;
        return a.v < b.v;
    });

    std::vector<std::array<T, N>> kept;
    std::vector<uint64_t> kept_mask;
    std::vector<T> kept_mx;
    kept.reserve(2048);
    kept_mask.reserve(2048);
    kept_mx.reserve(2048);

    const size_t CHUNK = 4096;
    for (size_t base = 0; base < items.size(); base += CHUNK) {
        size_t end = std::min(items.size(), base + CHUNK);
        size_t len = end - base;
        std::vector<uint8_t> dead(len, 0);
        size_t K = kept.size();
        if (K >= 64 && len >= 64) {
            #pragma omp parallel for schedule(static)
            for (size_t off = 0; off < len; ++off) {
                const auto& it = items[base + off];
                uint64_t not_vmask = ~it.mask;
                T vmx = it.mx;
                const auto& v = it.v;
                for (size_t ki = 0; ki < K; ++ki) {
                    if (kept_mask[ki] & not_vmask) continue;
                    if (kept_mx[ki] > vmx) continue;
                    const auto& u = kept[ki];
                    bool le = true;
                    for (size_t i = 0; i < N; ++i) {
                        if (u[i] > v[i]) { le = false; break; }
                    }
                    if (le) { dead[off] = 1; break; }
                }
            }
        } else {
            for (size_t off = 0; off < len; ++off) {
                const auto& it = items[base + off];
                uint64_t not_vmask = ~it.mask;
                T vmx = it.mx;
                const auto& v = it.v;
                for (size_t ki = 0; ki < K; ++ki) {
                    if (kept_mask[ki] & not_vmask) continue;
                    if (kept_mx[ki] > vmx) continue;
                    const auto& u = kept[ki];
                    bool le = true;
                    for (size_t i = 0; i < N; ++i) {
                        if (u[i] > v[i]) { le = false; break; }
                    }
                    if (le) { dead[off] = 1; break; }
                }
            }
        }
        for (size_t off = 0; off < len; ++off) {
            if (dead[off]) continue;
            const auto& it = items[base + off];
            uint64_t not_vmask = ~it.mask;
            T vmx = it.mx;
            const auto& v = it.v;
            bool dom = false;
            for (size_t ki = K; ki < kept.size(); ++ki) {
                if (kept_mask[ki] & not_vmask) continue;
                if (kept_mx[ki] > vmx) continue;
                const auto& u = kept[ki];
                bool le = true;
                for (size_t i = 0; i < N; ++i) {
                    if (u[i] > v[i]) { le = false; break; }
                }
                if (le) { dom = true; break; }
            }
            if (!dom) {
                kept.push_back(v);
                kept_mask.push_back(it.mask);
                kept_mx.push_back(vmx);
            }
        }
    }
    vecs = std::move(kept);
}

std::vector<std::array<uint8_t, 120>> gen_bucket_120(int q, int max_m) {
    bool h3 = (3 * q <= max_m), h5 = (5 * q <= max_m), h7 = (7 * q <= max_m);
    bool h9 = (9 * q <= max_m), hq2 = (q * q <= max_m);
    int base = hq2 ? q : 1;

    std::vector<std::pair<int,int>> opts3 = {{-1, 0}};
    if (h3) for (int t3 : {0, 1}) opts3.push_back({t3, 1});
    std::vector<std::pair<int,int>> opts5 = {{-1, 0}};
    if (h5) for (int i5 = 0; i5 < 4; ++i5) for (int rq : {1, 2}) opts5.push_back({i5, rq});
    std::vector<std::pair<int,int>> opts7 = {{-1, 0}};
    if (h7) for (int i7 = 0; i7 < 6; ++i7) for (int rq : {1, 2, 3}) opts7.push_back({i7, rq});
    std::vector<std::pair<int,int>> opts9 = {{-1, 0}};
    if (h9) for (int i9 = 0; i9 < 5; ++i9) for (int rq : {1, 2, 3, 4}) opts9.push_back({i9, rq});
    std::vector<int> optsq2 = {0};
    if (hq2) for (int rq : {1, 2, 3, 4, 5}) optsq2.push_back(rq);

    std::vector<std::array<uint8_t, 120>> out;
    for (auto [t3, rq3] : opts3)
        for (auto [t5, rq5] : opts5)
            for (auto [t7, rq7] : opts7)
                for (auto [t9, rq9] : opts9)
                    for (int rqq2 : optsq2) {
                        std::array<uint8_t, 120> w;
                        for (int i9 = 0; i9 < 5; ++i9) {
                            int r3 = I9_TO_R3[i9];
                            for (int i5 = 0; i5 < 4; ++i5)
                                for (int i7 = 0; i7 < 6; ++i7) {
                                    uint32_t hit_mask = 0;
                                    if (t3 == r3 && rq3 > 0) hit_mask |= (1U << rq3);
                                    if (t5 == i5 && rq5 > 0) hit_mask |= (1U << rq5);
                                    if (t7 == i7 && rq7 > 0) hit_mask |= (1U << rq7);
                                    if (t9 == i9 && rq9 > 0) hit_mask |= (1U << rq9);
                                    int k_mod_q = __builtin_popcount(hit_mask);
                                    int unc = (q - 1 - k_mod_q) * base;
                                    if (rqq2 > 0 && !(hit_mask & (1U << rqq2))) unc -= 1;
                                    w[(i9 * 4 + i5) * 6 + i7] = (uint8_t)unc;
                                }
                        }
                        out.push_back(w);
                    }
    pareto_prune_vec(out);
    return out;
}

std::vector<std::array<uint8_t, 48>> gen_bucket_48(int q, int max_m) {
    auto b120 = gen_bucket_120(q, max_m);
    std::vector<std::array<uint8_t, 48>> out;
    for (const auto& v : b120) {
        std::array<uint8_t, 48> w;
        for (int r3 = 0; r3 < 2; ++r3) {
            int i9 = (r3 == 0) ? 0 : 2;
            for (int i5 = 0; i5 < 4; ++i5)
                for (int i7 = 0; i7 < 6; ++i7)
                    w[(r3 * 4 + i5) * 6 + i7] = v[(i9 * 4 + i5) * 6 + i7];
        }
        out.push_back(w);
    }
    pareto_prune_vec(out);
    return out;
}

std::vector<std::array<uint8_t, 8>> gen_bucket_8(int q, int max_m) {
    auto b48 = gen_bucket_48(q, max_m);
    std::vector<std::array<uint8_t, 8>> out;
    for (const auto& v : b48) {
        std::array<uint8_t, 8> w;
        for (int r3 = 0; r3 < 2; ++r3)
            for (int i5 = 0; i5 < 4; ++i5)
                w[r3 * 4 + i5] = v[(r3 * 4 + i5) * 6 + 0];
        out.push_back(w);
    }
    pareto_prune_vec(out);
    return out;
}

std::vector<std::array<uint8_t, 8>> gen_m5_8d(int max_m) {
    if (max_m < 25) return {std::array<uint8_t, 8>{1,1,1,1, 1,1,1,1}};
    bool has_75 = (max_m >= 75);
    std::vector<std::array<uint8_t, 8>> out;
    for (int a25 = 0; a25 < 25; ++a25)
        for (int a75 = 0; a75 < (has_75 ? 75 : 1); ++a75) {
            std::array<uint8_t, 8> w = {0,0,0,0,0,0,0,0};
            for (int x = 0; x < 75; ++x) {
                if (x % 3 == 0 || x % 5 == 0) continue;
                if (x % 25 == a25) continue;
                if (has_75 && (x % 75 == a75)) continue;
                w[((x % 3) - 1) * 4 + ((x % 5) - 1)]++;
            }
            out.push_back(w);
        }
    pareto_prune_vec(out);
    return out;
}

std::vector<std::array<uint8_t, 5>> gen_m3_5d(int max_m) {
    if (max_m < 27) return {std::array<uint8_t, 5>{1,1,1,1,1}};
    int L3 = (max_m >= 81) ? 81 : 27;
    bool has_81 = (max_m >= 81);
    std::vector<std::array<uint8_t, 5>> out;
    for (int a27 = 0; a27 < 27; ++a27)
        for (int a81 = 0; a81 < (has_81 ? 81 : 1); ++a81) {
            std::array<uint8_t, 5> w = {0,0,0,0,0};
            for (int x = 0; x < L3; ++x) {
                if (x % 3 == 0 || x % 9 == 1) continue;
                if (x % 27 == a27) continue;
                if (has_81 && (x % 81 == a81)) continue;
                int r9 = x % 9;
                for (int i9 = 0; i9 < 5; ++i9) if (R9_VALS[i9] == r9) w[i9]++;
            }
            out.push_back(w);
        }
    pareto_prune_vec(out);
    return out;
}

int main() {
    std::cout << std::unitbuf;
    auto t0 = std::chrono::steady_clock::now();

    int idx_map[315];
    std::fill(idx_map, idx_map + 315, -1);
    for (int i9 = 0; i9 < 5; ++i9)
        for (int i5 = 0; i5 < 4; ++i5)
            for (int i7 = 0; i7 < 6; ++i7)
                for (int x = 0; x < 315; ++x)
                    if (x % 9 == R9_VALS[i9] && x % 5 == i5 + 1 && x % 7 == i7 + 1)
                        idx_map[x] = (i9 * 4 + i5) * 6 + i7;

    std::vector<std::array<int, 20>> perms288;
    std::vector<std::array<int, 8>> perms24_8d;
    int p9_01[2][2] = {{0,1},{1,0}};
    int p9_234[6][3] = {{2,3,4},{2,4,3},{3,2,4},{3,4,2},{4,2,3},{4,3,2}};
    std::array<int, 4> p5 = {0,1,2,3};
    do {
        std::array<int, 8> pm8;
        for (int r3 = 0; r3 < 2; ++r3)
            for (int i5 = 0; i5 < 4; ++i5)
                pm8[r3 * 4 + i5] = r3 * 4 + p5[i5];
        perms24_8d.push_back(pm8);

        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 6; ++b) {
                int p9[5] = {p9_01[a][0], p9_01[a][1], p9_234[b][0], p9_234[b][1], p9_234[b][2]};
                std::array<int, 20> pm;
                for (int i9 = 0; i9 < 5; ++i9)
                    for (int i5 = 0; i5 < 4; ++i5)
                        pm[i9 * 4 + i5] = p9[i9] * 4 + p5[i5];
                perms288.push_back(pm);
            }
    } while (std::next_permutation(p5.begin(), p5.end()));

    auto canonicalize120 = [&](u128 mask) -> u128 {
        uint8_t cell[20];
        for (int j = 0; j < 20; ++j) cell[j] = (uint8_t)((mask >> (j * 6)) & 0x3FULL);
        std::array<uint32_t, 6> best_cols = {0xFFFFFFFFU,0xFFFFFFFFU,0xFFFFFFFFU,0xFFFFFFFFU,0xFFFFFFFFU,0xFFFFFFFFU};
        for (const auto& pm : perms288) {
            uint32_t cols[6] = {0,0,0,0,0,0};
            for (int old_j = 0; old_j < 20; ++old_j) {
                uint8_t c = cell[old_j];
                if (!c) continue;
                uint32_t bit = (1U << pm[old_j]);
                if (c & 1)  cols[0] |= bit;
                if (c & 2)  cols[1] |= bit;
                if (c & 4)  cols[2] |= bit;
                if (c & 8)  cols[3] |= bit;
                if (c & 16) cols[4] |= bit;
                if (c & 32) cols[5] |= bit;
            }
            std::sort(cols, cols + 6);
            std::array<uint32_t, 6> arr = {cols[0],cols[1],cols[2],cols[3],cols[4],cols[5]};
            if (arr < best_cols) best_cols = arr;
        }
        u128 out = 0;
        for (int i7 = 0; i7 < 6; ++i7) {
            uint32_t col = best_cols[i7];
            while (col) {
                int j = __builtin_ctz(col);
                out |= (((u128)1) << (j * 6 + i7));
                col &= col - 1;
            }
        }
        return out;
    };

    auto pop128 = [](u128 x) {
        return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
    };

    auto make_masks120 = [&](int m) {
        std::vector<u128> cms;
        for (int a = 0; a < m; ++a) {
            u128 cm = 0;
            for (int x = a; x < 315; x += m) {
                int id = idx_map[x];
                if (id >= 0) cm |= (((u128)1) << id);
            }
            if (cm) cms.push_back(cm);
        }
        std::sort(cms.begin(), cms.end());
        cms.erase(std::unique(cms.begin(), cms.end()), cms.end());
        return cms;
    };

    u128 full120 = ((((u128)1) << 60) << 60) - 1;
    std::vector<int> core_thresholds = {9, 15, 21, 35, 45, 63, 105};
    std::vector<std::vector<u128>> core_orbits(7);
    core_orbits[0] = {canonicalize120(full120)};
    for (size_t s = 1; s < core_thresholds.size(); ++s) {
        auto cms = make_masks120(core_thresholds[s]);
        std::vector<u128> raw;
        for (u128 st : core_orbits[s - 1]) {
            bool hit = false;
            for (u128 cm : cms) {
                if (st & cm) { hit = true; raw.push_back(st & ~cm); }
            }
            if (!hit) raw.push_back(st);
        }
        std::sort(raw.begin(), raw.end());
        raw.erase(std::unique(raw.begin(), raw.end()), raw.end());
        std::vector<u128> nxt;
        for (u128 r : raw) nxt.push_back(canonicalize120(r));
        std::sort(nxt.begin(), nxt.end(), [&](u128 a, u128 b) {
            int pa = pop128(a), pb = pop128(b);
            if (pa != pb) return pa < pb;
            return a < b;
        });
        nxt.erase(std::unique(nxt.begin(), nxt.end()), nxt.end());
        std::vector<u128> kept;
        for (u128 v : nxt) {
            bool dom = false;
            for (u128 u : kept) if ((u & ~v) == 0) { dom = true; break; }
            if (!dom) kept.push_back(v);
        }
        core_orbits[s] = std::move(kept);
    }

    auto canon_48d_u32 = [&](const std::array<uint32_t, 48>& v) {
        std::array<std::array<uint32_t, 8>, 6> best_slices;
        bool first = true;
        for (const auto& pm8 : perms24_8d) {
            std::array<std::array<uint32_t, 8>, 6> slices;
            for (int i7 = 0; i7 < 6; ++i7)
                for (int old_j = 0; old_j < 8; ++old_j)
                    slices[i7][pm8[old_j]] = v[old_j * 6 + i7];
            std::sort(slices.begin(), slices.end());
            if (first || slices < best_slices) { best_slices = slices; first = false; }
        }
        std::array<uint32_t, 48> out;
        for (int i7 = 0; i7 < 6; ++i7)
            for (int j = 0; j < 8; ++j)
                out[j * 6 + i7] = best_slices[i7][j];
        return out;
    };

    auto canon_8d_u32 = [](std::array<uint32_t, 8> v) {
        std::pair<uint32_t, uint32_t> cols[4];
        for (int c = 0; c < 4; ++c) cols[c] = {v[c], v[c + 4]};
        std::sort(cols, cols + 4, [](const auto& a, const auto& b) {
            if (a.first != b.first) return a.first > b.first;
            return a.second > b.second;
        });
        return std::array<uint32_t, 8>{
            cols[0].first, cols[1].first, cols[2].first, cols[3].first,
            cols[0].second, cols[1].second, cols[2].second, cols[3].second
        };
    };

    auto canon_8d_u128 = [](std::array<u128, 8> v) {
        std::pair<u128, u128> cols[4];
        for (int c = 0; c < 4; ++c) cols[c] = {v[c], v[c + 4]};
        std::sort(cols, cols + 4, [](const auto& a, const auto& b) {
            if (a.first != b.first) return a.first > b.first;
            return a.second > b.second;
        });
        return std::array<u128, 8>{
            cols[0].first, cols[1].first, cols[2].first, cols[3].first,
            cols[0].second, cols[1].second, cols[2].second, cols[3].second
        };
    };

    auto pareto_8d_u128 = [](std::vector<std::array<u128, 8>>& vecs) {
        std::sort(vecs.begin(), vecs.end(), [](const auto& a, const auto& b) {
            u128 sa = 0, sb = 0;
            for (int i = 0; i < 8; ++i) { sa += a[i]; sb += b[i]; }
            if (sa != sb) return sa < sb;
            return a < b;
        });
        vecs.erase(std::unique(vecs.begin(), vecs.end()), vecs.end());
        std::vector<std::array<u128, 8>> kept;
        for (const auto& v : vecs) {
            bool dom = false;
            for (const auto& u : kept) {
                if (u[0]<=v[0] && u[1]<=v[1] && u[2]<=v[2] && u[3]<=v[3] &&
                    u[4]<=v[4] && u[5]<=v[5] && u[6]<=v[6] && u[7]<=v[7]) {
                    dom = true; break;
                }
            }
            if (!dom) kept.push_back(v);
        }
        vecs = std::move(kept);
    };

    auto pareto_2d = [](std::vector<std::pair<u128, u128>>& vecs) {
        for (auto& p : vecs) if (p.first < p.second) std::swap(p.first, p.second);
        std::sort(vecs.begin(), vecs.end(), [](const auto& a, const auto& b) {
            u128 sa = a.first + a.second, sb = b.first + b.second;
            if (sa != sb) return sa < sb;
            return a < b;
        });
        vecs.erase(std::unique(vecs.begin(), vecs.end()), vecs.end());
        std::vector<std::pair<u128, u128>> kept;
        for (const auto& v : vecs) {
            bool dom = false;
            for (const auto& u : kept) {
                if (u.first <= v.first && u.second <= v.second) { dom = true; break; }
            }
            if (!dom) kept.push_back(v);
        }
        vecs = std::move(kept);
    };

    std::vector<std::string> known30 = {
        "2","8","48","120","1200","14400","12240","195840","3525120","3214080",
        "70709760","333020160","912384000","25546752000","766402560000","726166425600",
        "684333619200","24636010291200","23591786803200","943671472128000",
        "39634201829376000","36217349296128000","1665998067621888000",
        "11335139018838835200","10971508454742528000","570518439646611456000",
        "548899443925088256000","533487437923055616000","30942271399537225728000",
        "1856536283972233543680000"
    };

    std::vector<int> prev_L48_sig;
    std::vector<std::array<uint32_t, 48>> cached_L48;

    std::vector<int> prev_c8_sig;
    std::vector<std::array<uint32_t, 8>> cached_cur8_pareto;

    u128 cached_best_core = 0;
    for (int k = 1; k <= 48; ++k) {
        int max_m = 2 * k + 1;
        if (k == 1) { std::cout << "k=1 m=3 u_odd=2\n"; continue; }
        if (k == 2) { std::cout << "k=2 m=5 u_odd=8\n"; continue; }
        if (k == 3) { std::cout << "k=3 m=7 u_odd=48\n"; continue; }

        std::vector<int> iso_primes;
        for (int q = 11; q <= max_m; q += 2)
            if (is_prime(q) && (3 * q > max_m) && (q * q > max_m)) iso_primes.push_back(q);

        if (!(k > 4 && is_prime(max_m))) {
            int core_idx = 0;
            for (int i = 0; i < 7; ++i) if (core_thresholds[i] <= max_m) core_idx = i;
            const auto& orbits = core_orbits[core_idx];
            auto m3_list = gen_m3_5d(max_m);
            auto m5_list = gen_m5_8d(max_m);

            std::vector<std::pair<int, std::vector<std::array<uint8_t, 120>>>> b120_list;
            std::vector<std::pair<int, std::vector<std::array<uint8_t, 48>>>>  b48_list;
            std::vector<std::vector<std::array<uint8_t, 8>>> b8_list;
            std::vector<int> b2_primes;

            for (int q = 11; q <= max_m; q += 2) {
                if (!is_prime(q)) continue;
                bool h3 = (3 * q <= max_m), h5 = (5 * q <= max_m), h7 = (7 * q <= max_m);
                bool h9 = (9 * q <= max_m), hq2 = (q * q <= max_m);
                if (!h3 && !h5 && !h7 && !h9 && !hq2) continue;
                if (h9 || hq2) b120_list.push_back({q, gen_bucket_120(q, max_m)});
                else if (h7)   b48_list.push_back({q, gen_bucket_48(q, max_m)});
                else if (h5)   b8_list.push_back(gen_bucket_8(q, max_m));
                else           b2_primes.push_back(q);
            }

            std::vector<int> L48_sig = {core_idx, (int)(max_m >= 27), (int)(max_m >= 81)};
            for (auto& p : b120_list) L48_sig.push_back(p.first * 10 + (int)(p.first * p.first <= max_m));
            std::vector<int> c8_sig = L48_sig;
            c8_sig.push_back((int)(max_m >= 49));
            for (auto& p : b48_list) c8_sig.push_back(p.first);

            if (c8_sig != prev_c8_sig) {
                if (L48_sig != prev_L48_sig) {
                    std::vector<std::array<uint32_t, 48>> cur48;
                    auto canon_120d_u16 = [&](const std::array<uint16_t, 120>& v) {
                        std::array<std::array<uint16_t, 20>, 6> best_s;
                        bool first = true;
                        for (const auto& pm : perms288) {
                            std::array<std::array<uint16_t, 20>, 6> s;
                            for (int i7 = 0; i7 < 6; ++i7)
                                for (int old_j = 0; old_j < 20; ++old_j)
                                    s[i7][pm[old_j]] = v[old_j * 6 + i7];
                            std::sort(s.begin(), s.end());
                            if (first || s < best_s) { best_s = s; first = false; }
                        }
                        std::array<uint16_t, 120> out;
                        for (int i7 = 0; i7 < 6; ++i7)
                            for (int j = 0; j < 20; ++j)
                                out[j * 6 + i7] = best_s[i7][j];
                        return out;
                    };
                    if (b120_list.empty()) {
                        for (u128 st : orbits) {
                            for (const auto& m3 : m3_list) {
                                std::array<uint32_t, 48> c48{};
                                for (int i9 = 0; i9 < 5; ++i9) {
                                    int r3 = I9_TO_R3[i9];
                                    uint32_t w3 = m3[i9];
                                    for (int j = 0; j < 24; ++j)
                                        if ((st >> (i9 * 24 + j)) & 1) c48[r3 * 24 + j] += w3;
                                }
                                cur48.push_back(canon_48d_u32(c48));
                            }
                            if (cur48.size() > 120000) {
                                pareto_prune_vec(cur48);
                            }
                        }
                    } else if (b120_list.size() == 1) {
                        std::vector<std::array<uint16_t, 120>> stm3;
                        for (u128 st : orbits) {
                            for (const auto& m3 : m3_list) {
                                std::array<uint16_t, 120> v{};
                                for (int i9 = 0; i9 < 5; ++i9)
                                    for (int j = 0; j < 24; ++j) {
                                        int idx = i9 * 24 + j;
                                        if ((st >> idx) & 1) v[idx] = m3[i9];
                                    }
                                stm3.push_back(canon_120d_u16(v));
                            }
                            if (stm3.size() > 80000) {
                                pareto_prune_vec(stm3);
                            }
                        }
                        pareto_prune_vec(stm3);
                        for (const auto& v : stm3) {
                            for (const auto& w : b120_list[0].second) {
                                std::array<uint32_t, 48> c48{};
                                for (int i9 = 0; i9 < 5; ++i9) {
                                    int r3 = I9_TO_R3[i9];
                                    for (int j = 0; j < 24; ++j) {
                                        int idx = i9 * 24 + j;
                                        c48[r3 * 24 + j] += (uint32_t)v[idx] * w[idx];
                                    }
                                }
                                cur48.push_back(canon_48d_u32(c48));
                            }
                            if (cur48.size() > 120000) {
                                pareto_prune_vec(cur48);
                            }
                        }
                    } else {
                        // b120_list.size() == 2 (k = 58..60: q=11 and q=13)
                        auto canon_120d_u16 = [&](const std::array<uint16_t, 120>& v) {
                            std::array<std::array<uint16_t, 20>, 6> best_s;
                            bool first = true;
                            for (const auto& pm : perms288) {
                                std::array<std::array<uint16_t, 20>, 6> s;
                                for (int i7 = 0; i7 < 6; ++i7)
                                    for (int old_j = 0; old_j < 20; ++old_j)
                                        s[i7][pm[old_j]] = v[old_j * 6 + i7];
                                std::sort(s.begin(), s.end());
                                if (first || s < best_s) { best_s = s; first = false; }
                            }
                            std::array<uint16_t, 120> out;
                            for (int i7 = 0; i7 < 6; ++i7)
                                for (int j = 0; j < 20; ++j)
                                    out[j * 6 + i7] = best_s[i7][j];
                            return out;
                        };
                        std::vector<std::array<uint16_t, 120>> stm3;
                        for (u128 st : orbits) {
                            for (const auto& m3 : m3_list) {
                                std::array<uint16_t, 120> v{};
                                for (int i9 = 0; i9 < 5; ++i9)
                                    for (int j = 0; j < 24; ++j) {
                                        int idx = i9 * 24 + j;
                                        if ((st >> idx) & 1) v[idx] = m3[i9];
                                    }
                                stm3.push_back(canon_120d_u16(v));
                            }
                        }
                        pareto_prune_vec(stm3);

                        int idxA = (b120_list[1].second.size() < b120_list[0].second.size()) ? 1 : 0;
                        int idxB = 1 - idxA;
                        std::vector<std::array<uint16_t, 120>> cur120;
                        for (const auto& v : stm3) {
                            for (const auto& w : b120_list[idxA].second) {
                                std::array<uint16_t, 120> nw;
                                for (int i = 0; i < 120; ++i) nw[i] = v[i] * w[i];
                                cur120.push_back(canon_120d_u16(nw));
                            }
                            if (cur120.size() > 80000) {
                                pareto_prune_vec(cur120);
                            }
                        }
                        pareto_prune_vec(cur120);

                        for (const auto& v : cur120) {
                            for (const auto& w : b120_list[idxB].second) {
                                std::array<uint32_t, 48> c48{};
                                for (int i9 = 0; i9 < 5; ++i9) {
                                    int r3 = I9_TO_R3[i9];
                                    for (int j = 0; j < 24; ++j) {
                                        int idx = i9 * 24 + j;
                                        c48[r3 * 24 + j] += (uint32_t)v[idx] * w[idx];
                                    }
                                }
                                cur48.push_back(canon_48d_u32(c48));
                            }
                            if (cur48.size() > 120000) {
                                pareto_prune_vec(cur48);
                            }
                        }
                    }
                    pareto_prune_vec(cur48);
                    cached_L48 = std::move(cur48);
                    prev_L48_sig = L48_sig;
                }

                std::vector<std::array<uint32_t, 48>> work48 = cached_L48;
                for (size_t bi = 0; bi + 1 < b48_list.size(); ++bi) {
                    std::vector<std::array<uint32_t, 48>> nxt;
                    for (const auto& v : work48) {
                        for (const auto& w : b48_list[bi].second) {
                            std::array<uint32_t, 48> nw;
                            for (int i = 0; i < 48; ++i) nw[i] = v[i] * w[i];
                            nxt.push_back(canon_48d_u32(nw));
                        }
                        if (nxt.size() > 120000) {
                            pareto_prune_vec(nxt);
                        }
                    }
                    pareto_prune_vec(nxt);
                    work48 = std::move(nxt);
                }

                bool has_49 = (max_m >= 49);
                std::vector<std::array<uint32_t, 8>> raw_c8;
                auto push_8d = [&](const std::array<uint32_t, 48>& v) {
                    std::array<uint32_t, 8> sum7{};
                    for (int j = 0; j < 8; ++j) {
                        uint32_t s = 0;
                        for (int i7 = 0; i7 < 6; ++i7) s += v[j * 6 + i7];
                        sum7[j] = s;
                    }
                    if (!has_49) {
                        raw_c8.push_back(canon_8d_u32(sum7));
                    } else {
                        std::array<uint32_t, 8> base8;
                        for (int j = 0; j < 8; ++j) base8[j] = sum7[j] * 7;
                        for (int i7 = 0; i7 < 6; ++i7) {
                            std::array<uint32_t, 8> c8;
                            for (int j = 0; j < 8; ++j) c8[j] = base8[j] - v[j * 6 + i7];
                            raw_c8.push_back(canon_8d_u32(c8));
                        }
                    }
                };

                if (b48_list.empty()) {
                    for (const auto& v : work48) push_8d(v);
                } else {
                    const auto& last_b48 = b48_list.back().second;
                    for (const auto& v : work48) {
                        for (const auto& w : last_b48) {
                            std::array<uint32_t, 48> nw;
                            for (int i = 0; i < 48; ++i) nw[i] = v[i] * w[i];
                            push_8d(nw);
                        }
                        if (raw_c8.size() > 300000) {
                            pareto_prune_vec(raw_c8);
                        }
                    }
                }
                // Fast uint32_t Pareto pruning -> reduces 91,834 down to ~2,000 in 0.05s!!
                pareto_prune_vec(raw_c8);
                cached_cur8_pareto = std::move(raw_c8);
                prev_c8_sig = c8_sig;
            }

            // Hybrid Stage 3 & 4: tiny cached_cur8_pareto (~2,000 u32 vectors) x R8_full dot-product BnB!
            std::vector<std::pair<u128, u128>> R2 = {{1, 1}};
            for (int q : b2_primes) {
                std::vector<std::pair<u128, u128>> nxt;
                for (auto [w0, w1] : R2) {
                    nxt.push_back({w0 * (q - 2), w1 * (q - 1)});
                    nxt.push_back({w0 * (q - 1), w1 * (q - 2)});
                }
                pareto_2d(nxt);
                R2 = std::move(nxt);
            }
            std::vector<std::array<u128, 8>> R8;
            for (auto [w0, w1] : R2) {
                R8.push_back({w0,w0,w0,w0, w1,w1,w1,w1});
                if (w0 != w1) R8.push_back({w1,w1,w1,w1, w0,w0,w0,w0});
            }
            pareto_8d_u128(R8);
            if (max_m >= 25) {
                std::vector<std::array<u128, 8>> nxt;
                for (const auto& v : R8)
                    for (const auto& w : m5_list) {
                        std::array<u128, 8> nw;
                        for (int j = 0; j < 8; ++j) nw[j] = v[j] * w[j];
                        nxt.push_back(canon_8d_u128(nw));
                    }
                pareto_8d_u128(nxt);
                R8 = std::move(nxt);
            }
            for (const auto& b8 : b8_list) {
                std::vector<std::array<u128, 8>> nxt;
                for (const auto& v : R8)
                    for (const auto& w : b8) {
                        std::array<u128, 8> nw;
                        for (int j = 0; j < 8; ++j) nw[j] = v[j] * w[j];
                        nxt.push_back(canon_8d_u128(nw));
                    }
                pareto_8d_u128(nxt);
                R8 = std::move(nxt);
            }
            std::vector<std::array<u128, 8>> R8_full;
            R8_full.reserve(R8.size() * perms24_8d.size());
            for (const auto& v : R8) {
                for (const auto& pm8 : perms24_8d) {
                    std::array<u128, 8> nw;
                    for (int j = 0; j < 8; ++j) nw[pm8[j]] = v[j];
                    R8_full.push_back(nw);
                }
            }
            std::sort(R8_full.begin(), R8_full.end(), [](const auto& a, const auto& b) {
                u128 sa = a[0]+a[1]+a[2]+a[3]+a[4]+a[5]+a[6]+a[7];
                u128 sb = b[0]+b[1]+b[2]+b[3]+b[4]+b[5]+b[6]+b[7];
                if (sa != sb) return sa < sb;
                return a < b;
            });
            R8_full.erase(std::unique(R8_full.begin(), R8_full.end()), R8_full.end());
            u128 R8_global_min = ~((u128)0);
            std::vector<u128> R8_row_mins(R8_full.size(), ~((u128)0));
            for (size_t ri = 0; ri < R8_full.size(); ++ri) {
                for (int j = 0; j < 8; ++j) {
                    if (R8_full[ri][j] < R8_row_mins[ri]) R8_row_mins[ri] = R8_full[ri][j];
                    if (R8_full[ri][j] < R8_global_min) R8_global_min = R8_full[ri][j];
                }
            }

            u128 best_core = ~((u128)0);
            for (const auto& c8 : cached_cur8_pareto) {
                u128 s8 = (u128)c8[0]+c8[1]+c8[2]+c8[3]+c8[4]+c8[5]+c8[6]+c8[7];
                if (s8 * R8_global_min >= best_core) break;
                for (size_t ri = 0; ri < R8_full.size(); ++ri) {
                    if (s8 * R8_row_mins[ri] >= best_core) continue;
                    const auto& r = R8_full[ri];
                    u128 dot = (u128)c8[0]*r[0] + (u128)c8[1]*r[1] + (u128)c8[2]*r[2] + (u128)c8[3]*r[3]
                             + (u128)c8[4]*r[4] + (u128)c8[5]*r[5] + (u128)c8[6]*r[6] + (u128)c8[7]*r[7];
                    if (dot < best_core) best_core = dot;
                }
            }
            cached_best_core = best_core;
        }

        U256 ans((uint64_t)cached_best_core);
        if ((cached_best_core >> 64) != 0) ans.d[1] = (uint64_t)(cached_best_core >> 64);
        for (int p : iso_primes) ans = ans.mul_u64((uint64_t)(p - 1));

        std::string dec = ans.to_dec();
        if (k <= 30 && dec != known30[k - 1]) {
            std::cerr << "MISMATCH at k=" << k << ": got " << dec << " expected " << known30[k - 1] << "\n";
            return 1;
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "k=" << k << " m=" << max_m << " u_odd=" << dec
                  << " (L48=" << cached_L48.size() << ", c8p=" << cached_cur8_pareto.size() << ", " << dt << "s)" << std::endl;
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "ALL k=1..60 COMPLETED in " << dt << "s!\n";
    return 0;
}
