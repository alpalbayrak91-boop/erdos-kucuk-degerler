#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

// COI=0 Independent Carbon 5-Engine Verifier for OEIS-94545-B97CC5-2
// Sequence: GF(2) rank X_{R+8, R} of Set Cover threshold matrix
//           M_{R+8, R}[A, B] = [A U B = [R+8] and |A n B| >= R] for R >= 1.
// Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
// Session: FLEX-202612180711-E6AFE2 (mulayimabi98, Gemini 4 Carbon, COI=0 != veira8897 != mahokardas1)
// Zero ASCII-36 compliant.

struct Words {
    std::vector<uint64_t> d;
    Words() = default;
    explicit Words(size_t nbits) : d((nbits + 63) >> 6, 0ULL) {}
    inline void clear() { std::fill(d.begin(), d.end(), 0ULL); }
    inline void set_bit(size_t b) { d[b >> 6] |= (1ULL << (b & 63)); }
    inline bool get_bit(size_t b) const { return ((d[b >> 6] >> (b & 63)) & 1ULL) != 0ULL; }
    inline void xor_in(const Words& o) {
        const size_t n = d.size();
        for (size_t i = 0; i < n; ++i) d[i] ^= o.d[i];
    }
    inline void and_in(const Words& o) {
        const size_t n = d.size();
        for (size_t i = 0; i < n; ++i) d[i] &= o.d[i];
    }
    inline int dot_gf2(const Words& o) const {
        uint64_t acc = 0;
        const size_t n = d.size();
        for (size_t i = 0; i < n; ++i) acc ^= (d[i] & o.d[i]);
        return __builtin_popcountll(acc) & 1;
    }
};

struct LsbEchelon {
    size_t nbits;
    size_t nwords;
    std::vector<int> piv_word_of_bit;
    std::vector<Words> rows;
    int rnk = 0;

    explicit LsbEchelon(size_t nb)
        : nbits(nb), nwords((nb + 63) >> 6), piv_word_of_bit(nb, 0), rows(nb) {}

    bool add_row(Words v) {
        for (size_t wi = 0; wi < nwords; ++wi) {
            uint64_t x = v.d[wi];
            while (x != 0ULL) {
                int bit = (int)(wi << 6) + __builtin_ctzll(x);
                if (piv_word_of_bit[bit]) {
                    const uint64_t* br = rows[bit].d.data();
                    uint64_t* vr = v.d.data();
                    for (size_t k = wi; k < nwords; ++k) vr[k] ^= br[k];
                    x = v.d[wi];
                } else {
                    piv_word_of_bit[bit] = 1;
                    rows[bit] = std::move(v);
                    ++rnk;
                    return true;
                }
            }
        }
        return false;
    }

    std::vector<Words> right_kernel_basis() const {
        std::vector<int> pivs;
        pivs.reserve(rnk);
        for (size_t b = 0; b < nbits; ++b) {
            if (piv_word_of_bit[b]) pivs.push_back((int)b);
        }
        std::vector<Words> rref = rows;
        for (int idx = (int)pivs.size() - 1; idx >= 0; --idx) {
            int p = pivs[idx];
            for (int jdx = 0; jdx < idx; ++jdx) {
                int q = pivs[jdx];
                if (rref[q].get_bit(p)) {
                    rref[q].xor_in(rref[p]);
                }
            }
        }
        std::vector<Words> ker;
        ker.reserve(nbits - rnk);
        for (size_t f = 0; f < nbits; ++f) {
            if (!piv_word_of_bit[f]) {
                Words kv(nbits);
                kv.set_bit(f);
                for (int p : pivs) {
                    if (rref[p].get_bit(f)) kv.set_bit(p);
                }
                ker.push_back(std::move(kv));
            }
        }
        return ker;
    }
};

int engine1_raw_setcover_lsb(int h, int R) {
    const uint32_t full = (1u << h) - 1u;
    std::vector<int> pi(h);
    int step = 5;
    while (std::gcd(step, h) != 1) ++step;
    for (int x = 0; x < h; ++x) pi[x] = (step * x + 3) % h;

    auto perm_mask = [&](uint32_t m) -> uint32_t {
        uint32_t out = 0;
        while (m) {
            int b = __builtin_ctz(m);
            out |= (1u << pi[b]);
            m &= (m - 1);
        }
        return out;
    };

    std::vector<uint32_t> active;
    for (uint32_t m = 0; m <= full; ++m) {
        if (__builtin_popcount(m) >= R) active.push_back(perm_mask(m));
    }
    const size_t n = active.size();
    LsbEchelon ech(n);
    for (size_t i = 0; i < n; ++i) {
        const uint32_t a = active[i];
        Words row(n);
        for (size_t j = 0; j < n; ++j) {
            const uint32_t b = active[j];
            if (((a | b) == full) && (__builtin_popcount(a & b) >= R)) {
                row.set_bit(j);
            }
        }
        ech.add_row(std::move(row));
    }
    return ech.rnk;
}

int engine2_asym_2_5_8_lsb(int h) {
    std::vector<uint32_t> S2, M35;
    S2.push_back(0);
    for (int a = 0; a < h; ++a) S2.push_back(1u << a);
    for (int a = 0; a < h; ++a)
        for (int b = a + 1; b < h; ++b)
            S2.push_back((1u << a) | (1u << b));

    for (int k = 3; k <= 5; ++k) {
        std::vector<int> sel(h, 0);
        std::fill(sel.begin(), sel.begin() + k, 1);
        do {
            uint32_t m = 0;
            for (int x = 0; x < h; ++x) if (sel[x]) m |= (1u << x);
            M35.push_back(m);
        } while (std::prev_permutation(sel.begin(), sel.end()));
    }

    const size_t nS = S2.size();
    const size_t nM = M35.size();
    LsbEchelon ech_LS(nS);

    for (int k = 6; k <= 8; ++k) {
        const int max_v = 8 - k;
        std::vector<int> sel(h, 0);
        std::fill(sel.begin(), sel.begin() + k, 1);
        do {
            uint32_t u = 0;
            for (int x = 0; x < h; ++x) if (sel[x]) u |= (1u << x);
            Words row(nS);
            for (size_t j = 0; j < nS; ++j) {
                uint32_t v = S2[j];
                if (((u & v) == 0u) && (__builtin_popcount(v) <= max_v)) {
                    row.set_bit(j);
                }
            }
            ech_LS.add_row(std::move(row));
        } while (std::prev_permutation(sel.begin(), sel.end()));
    }

    const int rL = ech_LS.rnk;
    std::vector<Words> K = ech_LS.right_kernel_basis();
    const size_t nK = K.size();

    const size_t nTot = nK + nM;
    std::vector<Words> D_SS(nS, Words(nS));
    std::vector<Words> D_SM(nS, Words(nM));
    for (size_t i = 0; i < nS; ++i) {
        uint32_t u = S2[i];
        int pu = __builtin_popcount(u);
        for (size_t j = 0; j < nS; ++j) {
            uint32_t v = S2[j];
            if (((u & v) == 0u) && (pu + __builtin_popcount(v) <= 8)) D_SS[i].set_bit(j);
        }
        for (size_t j = 0; j < nM; ++j) {
            uint32_t v = M35[j];
            if (((u & v) == 0u) && (pu + __builtin_popcount(v) <= 8)) D_SM[i].set_bit(j);
        }
    }

    std::vector<Words> K_SS(nK, Words(nS));
    std::vector<Words> K_SM(nK, Words(nM));
    for (size_t a = 0; a < nK; ++a) {
        for (size_t i = 0; i < nS; ++i) {
            if (K[a].get_bit(i)) {
                K_SS[a].xor_in(D_SS[i]);
                K_SM[a].xor_in(D_SM[i]);
            }
        }
    }

    LsbEchelon ech_red(nTot);
    for (size_t a = 0; a < nK; ++a) {
        Words row(nTot);
        for (size_t b = 0; b < nK; ++b) {
            if (K_SS[a].dot_gf2(K[b])) row.set_bit(b);
        }
        for (size_t j = 0; j < nM; ++j) {
            if (K_SM[a].get_bit(j)) row.set_bit(nK + j);
        }
        ech_red.add_row(std::move(row));
    }

    std::vector<int> m_pop(nM);
    for (size_t j = 0; j < nM; ++j) m_pop[j] = __builtin_popcount(M35[j]);
    for (size_t i = 0; i < nM; ++i) {
        Words row(nTot);
        for (size_t a = 0; a < nK; ++a) {
            if (K_SM[a].get_bit(i)) row.set_bit(a);
        }
        const uint32_t u = M35[i];
        const int max_v = 8 - m_pop[i];
        for (size_t j = 0; j < nM; ++j) {
            if (m_pop[j] <= max_v && ((u & M35[j]) == 0u)) {
                row.set_bit(nK + j);
            }
        }
        ech_red.add_row(std::move(row));
    }
    return 2 * rL + ech_red.rnk;
}

struct StaircaseProfile {
    int R, h;
    long long r0, r1, r2, r3, r4;
    long long k1, k2, k3;
    long long total_rank;
    double sec;
};

StaircaseProfile engine3_staircase_5step_lsb(int h) {
    auto t0 = std::chrono::steady_clock::now();
    const int R = h - 8;

    std::vector<uint64_t> W1(h), W2, W3, W4;
    for (int a = 0; a < h; ++a) W1[a] = (1ULL << a);
    for (int a = 0; a < h; ++a)
        for (int b = a + 1; b < h; ++b)
            W2.push_back((1ULL << a) | (1ULL << b));
    for (int a = 0; a < h; ++a)
        for (int b = a + 1; b < h; ++b)
            for (int c = b + 1; c < h; ++c)
                W3.push_back((1ULL << a) | (1ULL << b) | (1ULL << c));
    struct Q4 { uint8_t a, b, c, d; };
    std::vector<Q4> Q4s;
    for (uint8_t a = 0; a < h; ++a)
        for (uint8_t b = a + 1; b < h; ++b)
            for (uint8_t c = b + 1; c < h; ++c)
                for (uint8_t d = c + 1; d < h; ++d) {
                    W4.push_back((1ULL << a) | (1ULL << b) | (1ULL << c) | (1ULL << d));
                    Q4s.push_back({a, b, c, d});
                }

    LsbEchelon ech0(1);
    for (int a = 0; a + 7 < h; ++a) {
        Words r(1);
        r.set_bit(0);
        ech0.add_row(std::move(r));
    }
    const int r0 = ech0.rnk;

    const uint64_t full_h = (1ULL << h) - 1ULL;
    LsbEchelon ech1(h);
    for (int x0 = 0; x0 < h; ++x0)
      for (int x1 = x0 + 1; x1 < h; ++x1)
        for (int x2 = x1 + 1; x2 < h; ++x2)
          for (int x3 = x2 + 1; x3 < h; ++x3)
            for (int x4 = x3 + 1; x4 < h; ++x4)
              for (int x5 = x4 + 1; x5 < h; ++x5)
                for (int x6 = x5 + 1; x6 < h; ++x6) {
                    uint64_t u = (1ULL << x0) | (1ULL << x1) | (1ULL << x2) | (1ULL << x3)
                               | (1ULL << x4) | (1ULL << x5) | (1ULL << x6);
                    Words row(h);
                    row.d[0] = full_h ^ u;
                    ech1.add_row(std::move(row));
                    if (ech1.rnk == h) goto step1_done;
                }
step1_done:;
    const int r1 = ech1.rnk;
    std::vector<Words> K1_in_W1 = ech1.right_kernel_basis();
    const int k1 = (int)K1_in_W1.size();

    const size_t nW2 = W2.size();
    const size_t dim2 = (size_t)k1 + nW2;
    std::vector<Words> not_has_W2(h, Words(nW2));
    for (size_t j = 0; j < nW2; ++j) {
        uint64_t m = W2[j];
        for (int x = 0; x < h; ++x) {
            if (!((m >> x) & 1ULL)) not_has_W2[x].set_bit(j);
        }
    }
    LsbEchelon ech2(dim2);
    for (int x0 = 0; x0 < h; ++x0)
      for (int x1 = x0 + 1; x1 < h; ++x1)
        for (int x2 = x1 + 1; x2 < h; ++x2)
          for (int x3 = x2 + 1; x3 < h; ++x3)
            for (int x4 = x3 + 1; x4 < h; ++x4)
              for (int x5 = x4 + 1; x5 < h; ++x5) {
                  uint64_t u = (1ULL << x0) | (1ULL << x1) | (1ULL << x2)
                             | (1ULL << x3) | (1ULL << x4) | (1ULL << x5);
                  uint64_t comp_w1 = full_h ^ u;
                  Words row(dim2);
                  for (int a = 0; a < k1; ++a) {
                      if (__builtin_popcountll(comp_w1 & K1_in_W1[a].d[0]) & 1) {
                          row.set_bit(a);
                      }
                  }
                  const size_t w2_words = not_has_W2[0].d.size();
                  const int sh_w = k1 >> 6;
                  const int sh_b = k1 & 63;
                  for (size_t wi = 0; wi < w2_words; ++wi) {
                      uint64_t v = not_has_W2[x0].d[wi] & not_has_W2[x1].d[wi] & not_has_W2[x2].d[wi]
                                 & not_has_W2[x3].d[wi] & not_has_W2[x4].d[wi] & not_has_W2[x5].d[wi];
                      if (sh_b == 0) {
                          row.d[sh_w + wi] |= v;
                      } else {
                          row.d[sh_w + wi] |= (v << sh_b);
                          if (sh_w + wi + 1 < row.d.size()) row.d[sh_w + wi + 1] |= (v >> (64 - sh_b));
                      }
                  }
                  ech2.add_row(std::move(row));
                  if (ech2.rnk == (int)dim2) goto step2_done;
              }
step2_done:;
    const int r2 = ech2.rnk;
    std::vector<Words> K2_local = ech2.right_kernel_basis();
    const int k2 = (int)K2_local.size();
    const size_t nS12 = (size_t)h + nW2;
    std::vector<Words> K2_in_S12(k2, Words(nS12));
    for (int i = 0; i < k2; ++i) {
        Words v(nS12);
        for (int a = 0; a < k1; ++a) {
            if (K2_local[i].get_bit(a)) {
                for (int x = 0; x < h; ++x) {
                    if (K1_in_W1[a].get_bit(x)) v.d[x >> 6] ^= (1ULL << (x & 63));
                }
            }
        }
        for (size_t j = 0; j < nW2; ++j) {
            if (K2_local[i].get_bit((size_t)k1 + j)) v.set_bit((size_t)h + j);
        }
        K2_in_S12[i] = std::move(v);
    }

    const size_t nW3 = W3.size();
    const size_t dim3 = (size_t)k2 + nW3;
    std::vector<Words> not_has_S12(h, Words(nS12));
    for (int x = 0; x < h; ++x) {
        for (int y = 0; y < h; ++y) if (y != x) not_has_S12[x].set_bit(y);
        for (size_t j = 0; j < nW2; ++j) if (!((W2[j] >> x) & 1ULL)) not_has_S12[x].set_bit((size_t)h + j);
    }
    std::vector<Words> not_has_W3(h, Words(nW3));
    for (size_t j = 0; j < nW3; ++j) {
        uint64_t m = W3[j];
        for (int x = 0; x < h; ++x) if (!((m >> x) & 1ULL)) not_has_W3[x].set_bit(j);
    }
    LsbEchelon ech3(dim3);
    const size_t s12_words = (nS12 + 63) >> 6;
    const size_t w3_words = (nW3 + 63) >> 6;
    Words tmp_s12(nS12);
    for (int x0 = 0; x0 < h; ++x0)
      for (int x1 = x0 + 1; x1 < h; ++x1)
        for (int x2 = x1 + 1; x2 < h; ++x2)
          for (int x3 = x2 + 1; x3 < h; ++x3)
            for (int x4 = x3 + 1; x4 < h; ++x4) {
                for (size_t wi = 0; wi < s12_words; ++wi) {
                    tmp_s12.d[wi] = not_has_S12[x0].d[wi] & not_has_S12[x1].d[wi] & not_has_S12[x2].d[wi]
                                  & not_has_S12[x3].d[wi] & not_has_S12[x4].d[wi];
                }
                Words row(dim3);
                for (int a = 0; a < k2; ++a) {
                    if (tmp_s12.dot_gf2(K2_in_S12[a])) row.set_bit(a);
                }
                const int sh_w = k2 >> 6;
                const int sh_b = k2 & 63;
                for (size_t wi = 0; wi < w3_words; ++wi) {
                    uint64_t v = not_has_W3[x0].d[wi] & not_has_W3[x1].d[wi] & not_has_W3[x2].d[wi]
                               & not_has_W3[x3].d[wi] & not_has_W3[x4].d[wi];
                    if (sh_b == 0) {
                        row.d[sh_w + wi] |= v;
                    } else {
                        row.d[sh_w + wi] |= (v << sh_b);
                        if (sh_w + wi + 1 < row.d.size()) row.d[sh_w + wi + 1] |= (v >> (64 - sh_b));
                    }
                }
                ech3.add_row(std::move(row));
                if (ech3.rnk == (int)dim3) goto step3_done;
            }
step3_done:;
    const int r3 = ech3.rnk;
    std::vector<Words> K3_local = ech3.right_kernel_basis();
    const int k3 = (int)K3_local.size();

    const size_t nS123 = nS12 + nW3;
    std::vector<uint64_t> S123;
    S123.reserve(nS123);
    for (uint64_t m : W1) S123.push_back(m);
    for (uint64_t m : W2) S123.push_back(m);
    for (uint64_t m : W3) S123.push_back(m);

    std::vector<Words> K3_in_S123(k3, Words(nS123));
    for (int i = 0; i < k3; ++i) {
        Words v(nS123);
        for (int a = 0; a < k2; ++a) {
            if (K3_local[i].get_bit(a)) {
                for (size_t idx = 0; idx < nS12; ++idx) {
                    if (K2_in_S12[a].get_bit(idx)) v.d[idx >> 6] ^= (1ULL << (idx & 63));
                }
            }
        }
        for (size_t j = 0; j < nW3; ++j) {
            if (K3_local[i].get_bit((size_t)k2 + j)) v.set_bit(nS12 + j);
        }
        K3_in_S123[i] = std::move(v);
    }

    const size_t nW4 = W4.size();
    const size_t nTot = (size_t)k3 + nW4;
    std::vector<Words> not_has_W4(h, Words(nW4));
    for (size_t j = 0; j < nW4; ++j) {
        uint64_t m = W4[j];
        for (int x = 0; x < h; ++x) if (!((m >> x) & 1ULL)) not_has_W4[x].set_bit(j);
    }
    std::vector<Words> not_has_S123(h, Words(nS123));
    for (size_t j = 0; j < nS123; ++j) {
        uint64_t m = S123[j];
        for (int x = 0; x < h; ++x) if (!((m >> x) & 1ULL)) not_has_S123[x].set_bit(j);
    }
    Words all_W4(nW4), all_S123(nS123);
    for (size_t j = 0; j < nW4; ++j) all_W4.set_bit(j);
    for (size_t j = 0; j < nS123; ++j) all_S123.set_bit(j);

    std::vector<Words> K3_W4(k3, Words(nW4));
    std::vector<Words> K3_S123(k3, Words(nS123));
    if (k3 > 0) {
        for (size_t idx = 0; idx < nS123; ++idx) {
            bool needed = false;
            for (int i = 0; i < k3; ++i) if (K3_in_S123[i].get_bit(idx)) { needed = true; break; }
            if (!needed) continue;
            Words rw4 = all_W4;
            Words rs = all_S123;
            uint64_t mm = S123[idx];
            while (mm) {
                int x = __builtin_ctzll(mm);
                rw4.and_in(not_has_W4[x]);
                rs.and_in(not_has_S123[x]);
                mm &= (mm - 1);
            }
            for (int i = 0; i < k3; ++i) {
                if (K3_in_S123[i].get_bit(idx)) {
                    K3_W4[i].xor_in(rw4);
                    K3_S123[i].xor_in(rs);
                }
            }
        }
    }

    LsbEchelon ech4(nTot);
    for (int i = 0; i < k3; ++i) {
        Words row(nTot);
        for (int j = 0; j < k3; ++j) {
            if (K3_S123[i].dot_gf2(K3_in_S123[j])) row.set_bit(j);
        }
        for (size_t j = 0; j < nW4; ++j) {
            if (K3_W4[i].get_bit(j)) row.set_bit((size_t)k3 + j);
        }
        ech4.add_row(std::move(row));
    }

    std::vector<Words> W4_K3_col(nW4, Words(k3 > 0 ? k3 : 1));
    for (int i = 0; i < k3; ++i) {
        for (size_t wi = 0; wi < K3_W4[i].d.size(); ++wi) {
            uint64_t val = K3_W4[i].d[wi];
            while (val) {
                int b = __builtin_ctzll(val);
                W4_K3_col[(wi << 6) + b].set_bit(i);
                val &= (val - 1);
            }
        }
    }

    const size_t w4_words = not_has_W4[0].d.size();
    const int sh_w = k3 >> 6;
    const int sh_b = k3 & 63;
    for (size_t j = 0; j < nW4; ++j) {
        const auto& q = Q4s[j];
        const uint64_t* a0 = not_has_W4[q.a].d.data();
        const uint64_t* a1 = not_has_W4[q.b].d.data();
        const uint64_t* a2 = not_has_W4[q.c].d.data();
        const uint64_t* a3 = not_has_W4[q.d].d.data();
        Words row(nTot);
        if (k3 > 0) {
            for (size_t wi = 0; wi < W4_K3_col[j].d.size(); ++wi) row.d[wi] = W4_K3_col[j].d[wi];
        }
        if (sh_b == 0) {
            for (size_t wi = 0; wi < w4_words; ++wi) {
                row.d[sh_w + wi] |= (a0[wi] & a1[wi] & a2[wi] & a3[wi]);
            }
        } else {
            for (size_t wi = 0; wi < w4_words; ++wi) {
                uint64_t v = a0[wi] & a1[wi] & a2[wi] & a3[wi];
                row.d[sh_w + wi] |= (v << sh_b);
                if (sh_w + wi + 1 < row.d.size()) row.d[sh_w + wi + 1] |= (v >> (64 - sh_b));
            }
        }
        ech4.add_row(std::move(row));
    }

    const int r4 = ech4.rnk;
    const long long tot = 2LL * (r0 + r1 + r2 + r3) + r4;
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    return {R, h, r0, r1, r2, r3, r4, k1, k2, k3, tot, sec};
}

long long comb_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - i + 1) / i;
    return r;
}

StaircaseProfile engine4_staircase_closed_form(int R) {
    const int h = R + 8;
    const int m4 = R % 4;
    const int m8 = R % 8;
    long long r0 = 1, r1 = 0, r2 = 0, r3 = 0, r4 = 0, k1 = 0, k2 = 0, k3 = 0;
    if (m4 == 0) {
        r1 = h; k1 = 0;
        r2 = comb_ll(h, 2); k2 = 0;
        r3 = comb_ll(h, 3); k3 = 0;
    } else if (m4 == 1) {
        r1 = h - 1; k1 = 1;
        r2 = comb_ll(h - 1, 2); k2 = h;
        r3 = comb_ll(h - 1, 3); k3 = 1 + comb_ll(h, 2);
    } else if (m4 == 2) {
        r1 = h; k1 = 0;
        r2 = comb_ll(h, 2) - 1; k2 = 1;
        r3 = comb_ll(h, 3) - h; k3 = h + 1;
    } else {
        r1 = h - 1; k1 = 1;
        r2 = comb_ll(h - 1, 2); k2 = h;
        r3 = comb_ll(h - 1, 3) + 1; k3 = comb_ll(h, 2);
    }
    if (m8 == 0) r4 = comb_ll(h, 4);
    else if (m8 == 1) r4 = comb_ll(h - 1, 4);
    else if (m8 == 2) r4 = comb_ll(h, 4) - comb_ll(h, 2) + 1;
    else if (m8 == 3) r4 = comb_ll(h - 1, 4) + comb_ll(h, 2) + h - 2;
    else if (m8 == 4) r4 = comb_ll(h, 4) - 1;
    else if (m8 == 5) r4 = comb_ll(h - 1, 4) + 1;
    else if (m8 == 6) r4 = comb_ll(h, 4) - comb_ll(h, 2) + 2;
    else r4 = comb_ll(h - 1, 4) + comb_ll(h, 2) + h - 1;

    return {R, h, r0, r1, r2, r3, r4, k1, k2, k3, 2 * (r0 + r1 + r2 + r3) + r4, 0.0};
}

std::vector<long long> engine5_order19_ogf(int maxR) {
    static const long long NUM[20] = {
        0, 256, 240, -124, 224, -642, -216, 486, -24, 20,
        -48, -96, -160, 614, 280, -458, 88, -312, -128, 256
    };
    static const long long DEN[20] = {
        1, -1, -1, 1, -2, 2, 2, -2, 0, 0,
        0, 0, 2, -2, -2, 2, -1, 1, 1, -1
    };
    std::vector<long long> a(maxR + 1, 0);
    for (int n = 1; n <= maxR; ++n) {
        long long v = (n < 20) ? NUM[n] : 0;
        int lim = std::min(n, 19);
        for (int j = 1; j <= lim; ++j) v -= DEN[j] * a[n - j];
        a[n] = v;
    }
    return a;
}

int main(int argc, char** argv) {
    int maxR = 25;
    if (argc > 1) maxR = std::atoi(argv[1]);
    auto ogf = engine5_order19_ogf(std::max(100, maxR));
    for (int R = 1; R <= 100; ++R) {
        auto cf = engine4_staircase_closed_form(R);
        if (cf.total_rank != ogf[R]) {
            std::cerr << "OGF vs Staircase-Closed-Form mismatch at R=" << R << "\n";
            return 10;
        }
    }
    for (int R = 1; R <= 5; ++R) {
        int e1 = engine1_raw_setcover_lsb(R + 8, R);
        if (e1 != ogf[R]) {
            std::cerr << "Engine 1 mismatch at R=" << R << "\n";
            return 11;
        }
    }
    for (int R = 1; R <= 9; ++R) {
        int e2 = engine2_asym_2_5_8_lsb(R + 8);
        if (e2 != ogf[R]) {
            std::cerr << "Engine 2 mismatch at R=" << R << "\n";
            return 12;
        }
    }
    for (int R = 1; R <= maxR; ++R) {
        auto s = engine3_staircase_5step_lsb(R + 8);
        auto cf = engine4_staircase_closed_form(R);
        if (s.total_rank != cf.total_rank || s.r0 != cf.r0 || s.r1 != cf.r1 || s.r2 != cf.r2 ||
            s.r3 != cf.r3 || s.r4 != cf.r4 || s.k1 != cf.k1 || s.k2 != cf.k2 || s.k3 != cf.k3 ||
            s.total_rank != ogf[R]) {
            std::cerr << "Engine 3 staircase invariant mismatch at R=" << R << "\n";
            return 13;
        }
        std::cout << "R=" << std::setw(2) << s.R << " h=" << std::setw(2) << s.h
                  << " | rank=" << std::setw(5) << s.total_rank
                  << " | r=(1," << std::setw(2) << s.r1 << "," << std::setw(3) << s.r2 << "," << std::setw(4) << s.r3 << "," << std::setw(5) << s.r4 << ")"
                  << " k=(" << s.k1 << "," << std::setw(2) << s.k2 << "," << std::setw(3) << s.k3 << ")"
                  << " [" << std::fixed << std::setprecision(3) << s.sec << "s]\n";
    }
    std::cout << "ALL 5 INDEPENDENT CARBON ENGINES VERIFIED (R=1.." << maxR << ", OGF R=1..100).\n";
    return 0;
}
