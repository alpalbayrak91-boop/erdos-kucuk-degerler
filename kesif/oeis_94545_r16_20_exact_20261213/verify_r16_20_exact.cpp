#include <bits/stdc++.h>
using namespace std;

// Exact 3x3 Schur-block GF(2) rank verifier for X_{R+8, R} (OEIS-94545-B97CC5-2)
// Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
// Date: 2026-12-13
// Independent C++17 64-bit word Gaussian elimination engine.
// Verifies direct 2^h x 2^h GF(2) rank (R=1..4) and exact 3x3 Schur-block rank (R=1..20).

struct BitVec {
    vector<uint64_t> w;
    BitVec() = default;
    explicit BitVec(size_t nwords) : w(nwords, 0ULL) {}
    inline void set(size_t idx) { w[idx >> 6] |= (1ULL << (idx & 63)); }
    inline bool test(size_t idx) const { return (w[idx >> 6] >> (idx & 63)) & 1ULL; }
    inline void xor_with(const BitVec& o) {
        size_t n = w.size();
        for (size_t i = 0; i < n; ++i) w[i] ^= o.w[i];
    }
    inline void and_with(const BitVec& o) {
        size_t n = w.size();
        for (size_t i = 0; i < n; ++i) w[i] &= o.w[i];
    }
    inline int parity_and(const BitVec& o) const {
        int p = 0;
        size_t n = w.size();
        for (size_t i = 0; i < n; ++i) {
            p ^= (__builtin_popcountll(w[i] & o.w[i]) & 1);
        }
        return p;
    }
};

struct GF2Basis {
    size_t nbits, nwords;
    vector<int> has_piv;
    vector<BitVec> basis;
    int rank = 0;

    explicit GF2Basis(size_t nb) : nbits(nb), nwords((nb + 63) >> 6), has_piv(nb, 0), basis(nb) {}

    bool insert(BitVec row) {
        for (int wi = (int)nwords - 1; wi >= 0; --wi) {
            uint64_t val = row.w[wi];
            while (val) {
                int b = (wi << 6) + (63 - __builtin_clzll(val));
                if (has_piv[b]) {
                    const uint64_t* bw = basis[b].w.data();
                    uint64_t* rw = row.w.data();
                    for (int k = 0; k <= wi; ++k) rw[k] ^= bw[k];
                    val = row.w[wi];
                } else {
                    has_piv[b] = 1;
                    basis[b] = std::move(row);
                    ++rank;
                    return true;
                }
            }
        }
        return false;
    }
};

int direct_gf2_rank(int h, int R) {
    int g = h - R;
    vector<int> cols;
    vector<int> col_idx(1 << h, -1);
    for (int b = 0; b < (1 << h); ++b) {
        if (__builtin_popcount(b) <= g) {
            col_idx[b] = (int)cols.size();
            cols.push_back(b);
        }
    }
    GF2Basis bas(cols.size());
    for (int a = 0; a < (1 << h); ++a) {
        int pc = __builtin_popcount(a);
        if (pc < R) continue;
        int max_b = pc - R;
        BitVec row(bas.nwords);
        for (int b = a;; b = (b - 1) & a) {
            if (__builtin_popcount(b) <= max_b) {
                row.set(col_idx[b]);
            }
            if (b == 0) break;
        }
        bas.insert(std::move(row));
    }
    return bas.rank;
}

struct SchurResult {
    int h, R;
    int nS, rL, nK, nM, rred, total_rank;
    double elapsed_sec;
};

SchurResult schur_3x3_exact(int h) {
    auto t0 = chrono::steady_clock::now();
    int R = h - 8;

    vector<uint32_t> S;
    int size_end[4];
    S.push_back(0);
    size_end[0] = (int)S.size();
    for (int a = 0; a < h; ++a) S.push_back(1u << a);
    size_end[1] = (int)S.size();
    for (int a = 0; a < h; ++a)
        for (int b = a + 1; b < h; ++b)
            S.push_back((1u << a) | (1u << b));
    size_end[2] = (int)S.size();
    for (int a = 0; a < h; ++a)
        for (int b = a + 1; b < h; ++b)
            for (int c = b + 1; c < h; ++c)
                S.push_back((1u << a) | (1u << b) | (1u << c));
    size_end[3] = (int)S.size();

    int nS = (int)S.size();
    size_t wS = (nS + 63) >> 6;

    vector<BitVec> not_has_S(h, BitVec(wS));
    for (int i = 0; i < nS; ++i) {
        uint32_t m = S[i];
        for (int x = 0; x < h; ++x) {
            if (!((m >> x) & 1u)) not_has_S[x].set(i);
        }
    }
    vector<BitVec> mask_le(4, BitVec(wS));
    for (int k = 0; k < 4; ++k) {
        for (int i = 0; i < size_end[k]; ++i) mask_le[k].set(i);
    }

    GF2Basis basis_LS(nS);
    {
        BitVec r(wS);
        r.set(0);
        basis_LS.insert(std::move(r));
    }
    {
        BitVec r = mask_le[1];
        for (int x = 0; x < 7; ++x) r.and_with(not_has_S[x]);
        basis_LS.insert(std::move(r));
        for (int u = 0; u < h - 1; ++u) {
            BitVec d(wS);
            d.set(1 + u);
            d.set(1 + u + 1);
            basis_LS.insert(std::move(d));
        }
    }
    for (int a = 0; a < h && basis_LS.rank < nS; ++a) {
        BitVec ra = mask_le[3];
        ra.and_with(not_has_S[a]);
        for (int b = a + 1; b < h && basis_LS.rank < nS; ++b) {
            BitVec rb = ra;
            rb.and_with(not_has_S[b]);
            for (int c = b + 1; c < h && basis_LS.rank < nS; ++c) {
                BitVec rc = rb;
                rc.and_with(not_has_S[c]);
                for (int d = c + 1; d < h && basis_LS.rank < nS; ++d) {
                    BitVec rd = rc;
                    rd.and_with(not_has_S[d]);
                    for (int e = d + 1; e < h && basis_LS.rank < nS; ++e) {
                        BitVec re = rd;
                        re.and_with(not_has_S[e]);
                        basis_LS.insert(std::move(re));
                    }
                }
            }
        }
    }
    if (basis_LS.rank < nS) {
        for (int a = 0; a < h && basis_LS.rank < nS; ++a) {
            BitVec ra = mask_le[2];
            ra.and_with(not_has_S[a]);
            for (int b = a + 1; b < h && basis_LS.rank < nS; ++b) {
                BitVec rb = ra;
                rb.and_with(not_has_S[b]);
                for (int c = b + 1; c < h && basis_LS.rank < nS; ++c) {
                    BitVec rc = rb;
                    rc.and_with(not_has_S[c]);
                    for (int d = c + 1; d < h && basis_LS.rank < nS; ++d) {
                        BitVec rd = rc;
                        rd.and_with(not_has_S[d]);
                        for (int e = d + 1; e < h && basis_LS.rank < nS; ++e) {
                            BitVec re = rd;
                            re.and_with(not_has_S[e]);
                            for (int f = e + 1; f < h && basis_LS.rank < nS; ++f) {
                                BitVec rf = re;
                                rf.and_with(not_has_S[f]);
                                basis_LS.insert(std::move(rf));
                            }
                        }
                    }
                }
            }
        }
    }

    int rL = basis_LS.rank;

    vector<int> pivots;
    for (int p = nS - 1; p >= 0; --p) {
        if (basis_LS.has_piv[p]) pivots.push_back(p);
    }
    for (int idx = 0; idx < (int)pivots.size(); ++idx) {
        int p = pivots[idx];
        for (int jdx = 0; jdx < idx; ++jdx) {
            int q = pivots[jdx];
            if (basis_LS.basis[q].test(p)) {
                basis_LS.basis[q].xor_with(basis_LS.basis[p]);
            }
        }
    }
    vector<int> free_cols;
    for (int j = 0; j < nS; ++j) {
        if (!basis_LS.has_piv[j]) free_cols.push_back(j);
    }
    int nK = (int)free_cols.size();
    vector<BitVec> K_vecs(nK, BitVec(wS));
    for (int i = 0; i < nK; ++i) {
        int f = free_cols[i];
        K_vecs[i].set(f);
        for (int p : pivots) {
            if (basis_LS.basis[p].test(f)) K_vecs[i].set(p);
        }
    }

    struct Quad { uint8_t a, b, c, d; };
    vector<Quad> M;
    for (uint8_t a = 0; a < h; ++a)
        for (uint8_t b = a + 1; b < h; ++b)
            for (uint8_t c = b + 1; c < h; ++c)
                for (uint8_t d = c + 1; d < h; ++d)
                    M.push_back({a, b, c, d});
    int nM = (int)M.size();
    size_t wM = (nM + 63) >> 6;

    vector<BitVec> not_has_M(h, BitVec(wM));
    for (int j = 0; j < nM; ++j) {
        uint32_t mask = (1u << M[j].a) | (1u << M[j].b) | (1u << M[j].c) | (1u << M[j].d);
        for (int x = 0; x < h; ++x) {
            if (!((mask >> x) & 1u)) not_has_M[x].set(j);
        }
    }
    BitVec all_M(wM);
    for (int j = 0; j < nM; ++j) all_M.set(j);
    BitVec all_S(wS);
    for (int i = 0; i < nS; ++i) all_S.set(i);

    vector<BitVec> K_SM(nK, BitVec(wM));
    vector<BitVec> K_SS(nK, BitVec(wS));
    if (nK > 0) {
        vector<BitVec> row_SM(nS, BitVec(wM));
        vector<BitVec> row_SS(nS, BitVec(wS));
        for (int a = 0; a < nS; ++a) {
            BitVec rm = all_M;
            BitVec rs = all_S;
            uint32_t mm = S[a];
            while (mm) {
                int x = __builtin_ctz(mm);
                rm.and_with(not_has_M[x]);
                rs.and_with(not_has_S[x]);
                mm &= (mm - 1);
            }
            row_SM[a] = std::move(rm);
            row_SS[a] = std::move(rs);
        }
        for (int i = 0; i < nK; ++i) {
            for (int a = 0; a < nS; ++a) {
                if (K_vecs[i].test(a)) {
                    K_SM[i].xor_with(row_SM[a]);
                    K_SS[i].xor_with(row_SS[a]);
                }
            }
        }
    }

    int nTot = nK + nM;
    GF2Basis basis_red(nTot);
    size_t wTot = basis_red.nwords;

    for (int i = 0; i < nK; ++i) {
        BitVec row(wTot);
        for (int j = 0; j < nK; ++j) {
            if (K_SS[i].parity_and(K_vecs[j])) row.set(j);
        }
        for (int j = 0; j < nM; ++j) {
            if (K_SM[i].test(j)) row.set(nK + j);
        }
        basis_red.insert(std::move(row));
    }

    size_t wK = (nK + 63) >> 6;
    vector<BitVec> M_K_col(nM, BitVec(wK));
    for (int i = 0; i < nK; ++i) {
        for (size_t wi = 0; wi < wM; ++wi) {
            uint64_t val = K_SM[i].w[wi];
            while (val) {
                int bit = __builtin_ctzll(val);
                int j = (int)(wi << 6) + bit;
                M_K_col[j].set(i);
                val &= (val - 1);
            }
        }
    }

    int shift_words = nK >> 6;
    int shift_bits = nK & 63;
    for (int j = 0; j < nM; ++j) {
        const auto& q = M[j];
        const uint64_t* a0 = not_has_M[q.a].w.data();
        const uint64_t* a1 = not_has_M[q.b].w.data();
        const uint64_t* a2 = not_has_M[q.c].w.data();
        const uint64_t* a3 = not_has_M[q.d].w.data();
        BitVec row(wTot);
        if (nK == 0) {
            for (size_t wi = 0; wi < wM; ++wi) {
                row.w[wi] = a0[wi] & a1[wi] & a2[wi] & a3[wi];
            }
        } else {
            for (size_t wi = 0; wi < wK; ++wi) row.w[wi] = M_K_col[j].w[wi];
            if (shift_bits == 0) {
                for (size_t wi = 0; wi < wM; ++wi) {
                    row.w[shift_words + wi] |= (a0[wi] & a1[wi] & a2[wi] & a3[wi]);
                }
            } else {
                for (size_t wi = 0; wi < wM; ++wi) {
                    uint64_t v = a0[wi] & a1[wi] & a2[wi] & a3[wi];
                    row.w[shift_words + wi] |= (v << shift_bits);
                    if (shift_words + wi + 1 < wTot) {
                        row.w[shift_words + wi + 1] |= (v >> (64 - shift_bits));
                    }
                }
            }
        }
        basis_red.insert(std::move(row));
    }

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    return {h, R, nS, rL, nK, nM, basis_red.rank, 2 * rL + basis_red.rank, sec};
}

long long comb_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - i + 1) / i;
    return r;
}

long long quasipoly(int R) {
    static const int C[8][5] = {
        {2, 2, 2, 2, 1}, {1, 1, 1, 1, 1}, {1, 0, 1, 2, 1}, {1, 2, 2, 1, 1},
        {1, 2, 2, 2, 1}, {2, 1, 1, 1, 1}, {2, 0, 1, 2, 1}, {2, 2, 2, 1, 1},
    };
    int h = R + 8;
    int m = R % 8;
    long long s = 0;
    for (int k = 0; k < 5; ++k) s += C[m][k] * comb_ll(h, k);
    return s;
}

int main(int argc, char** argv) {
    int maxR = 20;
    if (argc > 1) maxR = atoi(argv[1]);
    for (int R = 1; R <= 4; ++R) {
        int h = R + 8;
        int d = direct_gf2_rank(h, R);
        auto s = schur_3x3_exact(h);
        long long q = quasipoly(R);
        if (!(d == s.total_rank && s.total_rank == q)) return 1;
    }
    for (int R = 1; R <= maxR; ++R) {
        int h = R + 8;
        auto s = schur_3x3_exact(h);
        long long q = quasipoly(R);
        cout << "R=" << setw(2) << R << " h=" << setw(2) << h
             << " | rank=" << setw(5) << s.total_rank
             << " | qp=" << setw(5) << q
             << " | nS=" << setw(4) << s.nS
             << " rL=" << setw(4) << s.rL
             << " nK=" << setw(3) << s.nK
             << " nM=" << setw(5) << s.nM
             << " rred=" << setw(5) << s.rred
             << " | " << fixed << setprecision(3) << s.elapsed_sec << "s\n";
        if (s.total_rank != q) return 2;
    }
    return 0;
}
