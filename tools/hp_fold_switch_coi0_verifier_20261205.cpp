#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

struct CMap {
    uint64_t mask;
    uint32_t mult;
    uint8_t max_c;
};

struct PairInfo {
    int i;
    int j;
};

static constexpr int GRID_SIZE = 64;
static constexpr int ORIGIN = 32;
static constexpr int DX[4] = {1, -1, 0, 0};
static constexpr int DY[4] = {0, 0, 1, -1};

struct SAWEnumerator {
    int L;
    int grid[GRID_SIZE][GRID_SIZE];
    int px[24], py[24];
    int pair_bit[24][24];
    std::vector<PairInfo> pairs;
    std::unordered_map<uint64_t, uint32_t> cmap_counts;
    uint64_t total_saws = 0;

    explicit SAWEnumerator(int len) : L(len) {
        std::memset(grid, -1, sizeof(grid));
        std::memset(pair_bit, -1, sizeof(pair_bit));
        int bit = 0;
        for (int i = 0; i < L; ++i) {
            for (int j = i + 3; j < L; j += 2) {
                pair_bit[i][j] = bit;
                pair_bit[j][i] = bit;
                pairs.push_back({i, j});
                ++bit;
            }
        }
        assert(bit <= 64 && "Contact pair count exceeds 64 bits!");
        cmap_counts.reserve(1 << 16);
    }

    void dfs(int step, bool turned) {
        if (step == L) {
            ++total_saws;
            uint64_t cmask = 0;
            for (int i = 0; i < L; ++i) {
                int x = px[i], y = py[i];
                for (int d = 0; d < 4; ++d) {
                    int nb = grid[x + DX[d]][y + DY[d]];
                    if (nb >= i + 3) {
                        cmask |= (1ULL << pair_bit[i][nb]);
                    }
                }
            }
            ++cmap_counts[cmask];
            return;
        }
        int x = px[step - 1], y = py[step - 1];
        for (int d = 0; d < 4; ++d) {
            int nx = x + DX[d], ny = y + DY[d];
            if (grid[nx][ny] != -1) continue;
            bool nturned = turned;
            if (!turned) {
                if (ny < ORIGIN) continue;
                if (ny > ORIGIN) nturned = true;
            }
            grid[nx][ny] = step;
            px[step] = nx;
            py[step] = ny;
            dfs(step + 1, nturned);
            grid[nx][ny] = -1;
        }
    }

    void run() {
        grid[ORIGIN][ORIGIN] = 0;
        px[0] = ORIGIN; py[0] = ORIGIN;
        grid[ORIGIN + 1][ORIGIN] = 1;
        px[1] = ORIGIN + 1; py[1] = ORIGIN;
        dfs(2, false);
    }
};

static inline uint32_t rev_bits(uint32_t s, int L) {
    uint32_t r = 0;
    for (int i = 0; i < L; ++i) {
        if ((s >> i) & 1U) r |= (1U << (L - 1 - i));
    }
    return r;
}

static std::string seq_to_str(uint32_t s, int L) {
    std::string out(L, 'P');
    for (int i = 0; i < L; ++i) {
        if ((s >> i) & 1U) out[i] = 'H';
    }
    return out;
}

int main(int argc, char** argv) {
    int Lmin = 4, Lmax = 18;
    bool dump_witnesses = false;
    std::vector<int> pos_args;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--witnesses") == 0) {
            dump_witnesses = true;
        } else {
            pos_args.push_back(std::atoi(argv[i]));
        }
    }
    if (pos_args.size() == 1) Lmax = pos_args[0];
    if (pos_args.size() >= 2) { Lmin = pos_args[0]; Lmax = pos_args[1]; }

    std::printf("L  | SAWs_D4    | cmaps   | U      | D_str | iso  | FS_edge | FS_seq | Neut  | Int  | End  | End_dE2 | End_dk1 | PalFS | Viol | sec\n");
    std::fflush(stdout);

    for (int L = Lmin; L <= Lmax; ++L) {
        auto t0 = std::chrono::steady_clock::now();

        SAWEnumerator en(L);
        en.run();

        std::vector<CMap> cmaps;
        cmaps.reserve(en.cmap_counts.size());
        for (const auto& kv : en.cmap_counts) {
            uint8_t pc = static_cast<uint8_t>(__builtin_popcountll(kv.first));
            cmaps.push_back({kv.first, kv.second, pc});
        }
        std::sort(cmaps.begin(), cmaps.end(), [](const CMap& a, const CMap& b) {
            if (a.max_c != b.max_c) return a.max_c > b.max_c;
            return a.mask < b.mask;
        });

        const uint32_t num_seqs = 1U << L;
        const size_t M = cmaps.size();
        const int num_pairs = static_cast<int>(en.pairs.size());

        std::vector<int32_t> native_idx(num_seqs, -1);
        std::vector<int8_t> native_e(num_seqs, -1);
        std::vector<uint64_t> seq_edge_masks(num_seqs, 0);

        #pragma omp parallel for schedule(dynamic, 256)
        for (uint32_t s = 0; s < num_seqs; ++s) {
            uint64_t smask = 0;
            for (int e = 0; e < num_pairs; ++e) {
                if (((s >> en.pairs[e].i) & 1U) && ((s >> en.pairs[e].j) & 1U)) {
                    smask |= (1ULL << e);
                }
            }
            seq_edge_masks[s] = smask;

            int best_c = -1;
            uint32_t best_mult = 0;
            int best_idx = -1;
            for (size_t k = 0; k < M; ++k) {
                uint8_t mc = cmaps[k].max_c;
                if (static_cast<int>(mc) < best_c) break;
                if (best_mult > 1 && static_cast<int>(mc) == best_c) break;
                int c = __builtin_popcountll(smask & cmaps[k].mask);
                if (c > best_c) {
                    best_c = c;
                    best_mult = cmaps[k].mult;
                    best_idx = static_cast<int>(k);
                } else if (c == best_c) {
                    best_mult += cmaps[k].mult;
                }
            }
            if (best_mult == 1) {
                native_idx[s] = best_idx;
                native_e[s] = static_cast<int8_t>(best_c);
            }
        }

        // Reversal symmetry sanity check
        for (uint32_t s = 0; s < num_seqs; ++s) {
            uint32_t rs = rev_bits(s, L);
            assert((native_idx[s] != -1) == (native_idx[rs] != -1));
            if (native_idx[s] != -1) {
                assert(native_e[s] == native_e[rs]);
            }
        }

        uint64_t U = 0;
        std::unordered_set<int32_t> designable_cmaps;
        uint64_t iso = 0;
        std::unordered_set<uint32_t> fs_seqs;
        uint64_t fs_edges = 0;
        uint64_t neut_edges_2 = 0;
        uint64_t interior_fs = 0;
        uint64_t endpoint_fs = 0;
        uint64_t end_dE2 = 0;
        uint64_t end_dk1 = 0;
        uint64_t pal_fs = 0;
        uint64_t violations = 0;
        std::vector<std::string> witness_lines;

        for (uint32_t s = 0; s < num_seqs; ++s) {
            int32_t idx = native_idx[s];
            if (idx == -1) continue;
            ++U;
            designable_cmaps.insert(idx);

            int deg = 0;
            for (int bit = 0; bit < L; ++bit) {
                uint32_t nb = s ^ (1U << bit);
                int32_t nb_idx = native_idx[nb];
                if (nb_idx != -1) {
                    ++deg;
                    if (nb_idx == idx) {
                        ++neut_edges_2;
                    } else if (((s >> bit) & 1U) == 0U) {
                        ++fs_edges;
                        fs_seqs.insert(s);
                        fs_seqs.insert(nb);

                        if (rev_bits(s, L) == s && bit * 2 + 1 == L) {
                            ++pal_fs;
                        }

                        uint64_t c_old = cmaps[idx].mask;
                        uint64_t c_new = cmaps[nb_idx].mask;
                        int e_old_old = native_e[s];
                        int e_new_new = native_e[nb];
                        int e_old_new = __builtin_popcountll(seq_edge_masks[s] & c_new);
                        int e_new_old = __builtin_popcountll(seq_edge_masks[nb] & c_old);
                        int dk_old = e_new_old - e_old_old;
                        int dk_new = e_new_new - e_old_new;

                        assert(dk_old == __builtin_popcountll((seq_edge_masks[nb] ^ seq_edge_masks[s]) & c_old));
                        assert(dk_new == __builtin_popcountll((seq_edge_masks[nb] ^ seq_edge_masks[s]) & c_new));

                        bool is_end = (bit == 0 || bit == L - 1);
                        if (is_end) {
                            ++endpoint_fs;
                            if (e_new_new - e_old_old == 2) ++end_dE2;
                            if (dk_old == 1) ++end_dk1;
                            if (dump_witnesses && L == 16 && (e_new_new - e_old_old == 2 || dk_old == 1)) {
                                char buf[256];
                                std::snprintf(buf, sizeof(buf),
                                    "WITNESS L=16 pos=%d %s -> %s | e_old=%d e_new=%d (dE=-%d) | e_old_new=%d e_new_old=%d | dk_old=%d dk_new=%d",
                                    bit, seq_to_str(s, L).c_str(), seq_to_str(nb, L).c_str(),
                                    e_old_old, e_new_new, e_new_new - e_old_old,
                                    e_old_new, e_new_old, dk_old, dk_new);
                                witness_lines.emplace_back(buf);
                            }
                            if (!(dk_old <= 1 && 2 <= dk_new && dk_new <= 3 &&
                                  1 <= e_new_new - e_old_old && e_new_new - e_old_old <= 2)) {
                                ++violations;
                            }
                        } else {
                            ++interior_fs;
                            if (!(dk_old == 0 && dk_new == 2 &&
                                  e_new_new == e_old_old + 1 &&
                                  e_old_new + 1 == e_old_old &&
                                  e_new_old + 1 == e_new_new)) {
                                ++violations;
                            }
                        }
                    }
                }
            }
            if (deg == 0) ++iso;
        }

        auto t1 = std::chrono::steady_clock::now();
        double sec = std::chrono::duration<double>(t1 - t0).count();

        std::printf("%2d | %10llu | %7zu | %6llu | %5zu | %4llu | %7llu | %6zu | %5llu | %4llu | %4llu | %7llu | %7llu | %5llu | %4llu | %.3f\n",
            L,
            (unsigned long long)en.total_saws,
            M,
            (unsigned long long)U,
            designable_cmaps.size(),
            (unsigned long long)iso,
            (unsigned long long)fs_edges,
            fs_seqs.size(),
            (unsigned long long)(neut_edges_2 / 2),
            (unsigned long long)interior_fs,
            (unsigned long long)endpoint_fs,
            (unsigned long long)end_dE2,
            (unsigned long long)end_dk1,
            (unsigned long long)pal_fs,
            (unsigned long long)violations,
            sec);
        for (const auto& w : witness_lines) {
            std::printf("  %s\n", w.c_str());
        }
        std::fflush(stdout);
    }
    return 0;
}
