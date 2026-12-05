#!/usr/bin/env python3
"""
COI=0 Independent Clean-Room Referee Verifier (Neon / gugilokan7)
for PAKET-K12-ASYM-N10-COI0-HAKEM-20261207 (IS-BLG-4234F20C).

Independently verifies from scratch using a C++17 clean-room engine (max-code
canonicalization with explicit automorphism verification + nauty-geng sharding)
and exact Python rational arithmetic:
  1. Exhaustive n=2..10 asymmetric depth census (12,293,433 unlabeled graphs):
     - OEIS-32140-117ED8-1: a_{d=1}(2..10)    = [0, 0, 0, 0, 8, 152, 3688, 132396, 6920284]
     - OEIS-32140-117ED8-2: a_{d=2}(2..10)    = [0, 0, 0, 0, 0, 0, 8, 2608, 1051564]
     - OEIS-32140-117ED8-3: a_{gap}(2..10)    = [0, 0, 0, 0, 0, 0, 190, 18682, 1193426]
     - OEIS-32140-117ED8-4: a_{gap2}(2..10)   = [0, 0, 0, 0, 0, 0, 0, 2, 7372]
     - OEIS-32140-117ED8-5: a_{B-only}(2..10) = [0, 0, 0, 0, 0, 0, 0, 36, 1596]
     - a_{d>=3}(2..10)                        = [0, 0, 0, 0, 0, 0, 0, 0, 0]
  2. Exact minimum order n_min(3) = 11 via 5 explicit 11-vertex witnesses.
  3. Jajcayova-Pastorek (arXiv:2612.05515v1) Theorem 5.1 counterexamples and
     clamped repair M* = min(cn - beta, n(n-1)/4), plus Corollary 4 non-monotone
     window 3 <= n <= 10.
"""

import concurrent.futures
import fractions
import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile
import time
from collections import defaultdict


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


CPP17_CLEANROOM_ENGINE = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

using u16 = uint16_t;
using u64 = uint64_t;
using u128 = unsigned __int128;

struct U128Hash {
    size_t operator()(u128 v) const noexcept {
        u64 lo = static_cast<u64>(v);
        u64 hi = static_cast<u64>(v >> 64);
        lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
        return static_cast<size_t>(lo);
    }
};

static int decode_g6(const std::string &line, std::array<u16, 16> &adj) {
    size_t len = line.size();
    while (len > 0 && static_cast<unsigned char>(line[len - 1]) <= 32u) --len;
    if (len == 0) return -1;
    int n = static_cast<int>(line[0]) - 63;
    if (n < 0 || n > 16) return -1;
    adj.fill(0);
    size_t pos = 1;
    int bits_left = 0;
    int cur = 0;
    for (int col = 1; col < n; ++col) {
        for (int row = 0; row < col; ++row) {
            if (bits_left == 0) {
                if (pos >= len) return -1;
                cur = static_cast<int>(line[pos++]) - 63;
                bits_left = 6;
            }
            --bits_left;
            if ((cur >> bits_left) & 1) {
                adj[row] |= static_cast<u16>(1u << col);
                adj[col] |= static_cast<u16>(1u << row);
            }
        }
    }
    return n;
}

struct Partition {
    std::array<uint8_t, 16> perm{};
    std::array<uint8_t, 16> starts{};
    std::array<uint8_t, 16> lens{};
    int num_cells = 0;
};

struct MaxCanonSolver {
    int n = 0;
    std::array<u16, 16> adj{};
    u128 max_code = 0;
    std::array<uint8_t, 16> best_perm{};
    bool has_best = false;
    bool has_nontrivial_aut = false;

    inline u128 encode_upper(const std::array<uint8_t, 16> &p) const {
        u128 code = 0;
        for (int i = 0; i < n; ++i) {
            u16 ai = adj[p[i]];
            for (int j = i + 1; j < n; ++j) {
                code = (code << 1) | ((ai >> p[j]) & 1u);
            }
        }
        return code;
    }

    inline bool verify_automorphism(const std::array<uint8_t, 16> &p1,
                                    const std::array<uint8_t, 16> &p2) const {
        std::array<uint8_t, 16> f{};
        bool nontrivial = false;
        for (int i = 0; i < n; ++i) {
            f[p1[i]] = p2[i];
            if (p1[i] != p2[i]) nontrivial = true;
        }
        if (!nontrivial) return false;
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                bool e1 = ((adj[i] >> j) & 1u) != 0;
                bool e2 = ((adj[f[i]] >> f[j]) & 1u) != 0;
                if (e1 != e2) return false;
            }
        }
        return true;
    }

    void refine(Partition &pt) const {
        std::array<uint8_t, 16> color{};
        while (pt.num_cells < n) {
            for (int c = 0; c < pt.num_cells; ++c) {
                int s = pt.starts[c];
                int l = pt.lens[c];
                for (int k = 0; k < l; ++k) color[pt.perm[s + k]] = static_cast<uint8_t>(c);
            }
            Partition nxt;
            int out = 0;
            bool split_happened = false;
            for (int c = 0; c < pt.num_cells; ++c) {
                int s = pt.starts[c];
                int l = pt.lens[c];
                if (l == 1) {
                    nxt.starts[nxt.num_cells] = static_cast<uint8_t>(out);
                    nxt.lens[nxt.num_cells] = 1;
                    nxt.perm[out++] = pt.perm[s];
                    nxt.num_cells++;
                    continue;
                }
                std::array<std::pair<u64, uint8_t>, 16> items;
                for (int k = 0; k < l; ++k) {
                    uint8_t v = pt.perm[s + k];
                    u64 sig = 0;
                    u16 m = adj[v];
                    while (m) {
                        int u = __builtin_ctz(m);
                        m &= static_cast<u16>(m - 1);
                        sig += (1ULL << (4 * color[u]));
                    }
                    items[k] = {sig, v};
                }
                std::sort(items.begin(), items.begin() + l,
                          [](const auto &a, const auto &b) { return a.first > b.first; });
                int k = 0;
                int groups = 0;
                while (k < l) {
                    int k2 = k + 1;
                    while (k2 < l && items[k2].first == items[k].first) ++k2;
                    nxt.starts[nxt.num_cells] = static_cast<uint8_t>(out);
                    nxt.lens[nxt.num_cells] = static_cast<uint8_t>(k2 - k);
                    for (int t = k; t < k2; ++t) nxt.perm[out++] = items[t].second;
                    nxt.num_cells++;
                    ++groups;
                    k = k2;
                }
                if (groups > 1) split_happened = true;
            }
            pt = nxt;
            if (!split_happened) break;
        }
    }

    void search(const Partition &pt) {
        if (pt.num_cells == n) {
            u128 code = encode_upper(pt.perm);
            if (!has_best || code > max_code) {
                max_code = code;
                best_perm = pt.perm;
                has_best = true;
                has_nontrivial_aut = false;
            } else if (code == max_code) {
                if (!has_nontrivial_aut && verify_automorphism(best_perm, pt.perm)) {
                    has_nontrivial_aut = true;
                }
            }
            return;
        }
        int target = -1;
        int best_sz = 99;
        for (int c = 0; c < pt.num_cells; ++c) {
            if (pt.lens[c] > 1 && pt.lens[c] < best_sz) {
                best_sz = pt.lens[c];
                target = c;
                if (best_sz == 2) break;
            }
        }
        int s = pt.starts[target];
        int l = pt.lens[target];
        for (int k = 0; k < l; ++k) {
            Partition child;
            int out = 0;
            for (int c = 0; c < target; ++c) {
                child.starts[child.num_cells] = static_cast<uint8_t>(out);
                child.lens[child.num_cells] = pt.lens[c];
                for (int t = 0; t < pt.lens[c]; ++t) child.perm[out++] = pt.perm[pt.starts[c] + t];
                child.num_cells++;
            }
            child.starts[child.num_cells] = static_cast<uint8_t>(out);
            child.lens[child.num_cells] = 1;
            child.perm[out++] = pt.perm[s + k];
            child.num_cells++;

            child.starts[child.num_cells] = static_cast<uint8_t>(out);
            child.lens[child.num_cells] = static_cast<uint8_t>(l - 1);
            for (int t = 0; t < l; ++t) {
                if (t != k) child.perm[out++] = pt.perm[s + t];
            }
            child.num_cells++;

            for (int c = target + 1; c < pt.num_cells; ++c) {
                child.starts[child.num_cells] = static_cast<uint8_t>(out);
                child.lens[child.num_cells] = pt.lens[c];
                for (int t = 0; t < pt.lens[c]; ++t) child.perm[out++] = pt.perm[pt.starts[c] + t];
                child.num_cells++;
            }
            refine(child);
            search(child);
        }
    }

    std::pair<u128, bool> solve(int order, const std::array<u16, 16> &g) {
        if (order <= 1) return {0, false};
        n = order;
        adj = g;
        has_best = false;
        has_nontrivial_aut = false;
        max_code = 0;

        std::array<std::vector<uint8_t>, 16> degs;
        for (int i = 0; i < n; ++i) degs[__builtin_popcount(adj[i])].push_back(static_cast<uint8_t>(i));
        Partition pt;
        int out = 0;
        for (int d = n - 1; d >= 0; --d) {
            if (!degs[d].empty()) {
                pt.starts[pt.num_cells] = static_cast<uint8_t>(out);
                pt.lens[pt.num_cells] = static_cast<uint8_t>(degs[d].size());
                for (uint8_t v : degs[d]) pt.perm[out++] = v;
                pt.num_cells++;
            }
        }
        refine(pt);
        if (pt.num_cells == n) {
            return {encode_upper(pt.perm), false};
        }
        search(pt);
        return {max_code, has_nontrivial_aut};
    }
};

static int compute_tau(int n, const std::array<u16, 16> &adj) {
    int best = n;
    for (int u = 0; u < n; ++u) {
        for (int v = u + 1; v < n; ++v) {
            u16 diff = static_cast<u16>((adj[u] ^ adj[v]) & ~((1u << u) | (1u << v)));
            int c = __builtin_popcount(diff);
            if (c < best) best = c;
        }
    }
    return best;
}

static void extract_induced(const std::array<u16, 16> &adj, const int *vs, int k,
                            std::array<u16, 16> &sub) {
    for (int i = 0; i < k; ++i) {
        u16 row = adj[vs[i]];
        u16 mask = 0;
        for (int j = 0; j < k; ++j) {
            if ((row >> vs[j]) & 1u) mask |= static_cast<u16>(1u << j);
        }
        sub[i] = mask;
    }
}

struct GraphResult {
    int d = 0;
    int tau = 0;
    int wtype = 0; // 0=global, 1=A, 2=B, 3=AB
};

static GraphResult analyze_graph(int n, const std::array<u16, 16> &adj, MaxCanonSolver &solver) {
    auto [_, has_aut] = solver.solve(n, adj);
    int tau = compute_tau(n, adj);
    if (has_aut) return {0, tau, 0};

    int verts[16];
    std::array<u16, 16> sub{};
    std::unordered_set<u128, U128Hash> seen;
    for (int r = 1; r <= tau; ++r) {
        int k = n - r;
        seen.clear();
        bool found_a = false;
        bool found_b = false;
        int mask = (1 << k) - 1;
        int limit = 1 << n;
        while (mask < limit) {
            int idx = 0;
            int m = mask;
            while (m) {
                int v = __builtin_ctz(m);
                m &= (m - 1);
                verts[idx++] = v;
            }
            extract_induced(adj, verts, k, sub);
            auto [code, sub_aut] = solver.solve(k, sub);
            if (sub_aut) found_a = true;
            if (!seen.insert(code).second) found_b = true;
            if (found_a && found_b) break;
            int c = mask & -mask;
            int r2 = mask + c;
            mask = (((r2 ^ mask) >> 2) / c) | r2;
        }
        if (found_a || found_b) {
            int wt = (found_a && found_b) ? 3 : (found_a ? 1 : 2);
            return {r, tau, wt};
        }
    }
    return {tau, tau, 1};
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    MaxCanonSolver solver;
    std::string line;
    std::array<u16, 16> adj{};
    long long total = 0, asym = 0, d1 = 0, d2 = 0, d3p = 0, gap = 0, gap2 = 0, b_only = 0;
    long long breakdown[8][8][4] = {{{0}}};
    int n_seen = -1;
    while (std::getline(std::cin, line)) {
        int n = decode_g6(line, adj);
        if (n <= 0) continue;
        n_seen = n;
        total++;
        GraphResult res = analyze_graph(n, adj, solver);
        if (res.d >= 1) {
            asym++;
            if (res.d == 1) d1++;
            else if (res.d == 2) d2++;
            else d3p++;
            if (res.d < res.tau) gap++;
            if (res.tau - res.d == 2) gap2++;
            if (res.wtype == 2) b_only++;
            if (res.d < 8 && res.tau < 8) breakdown[res.d][res.tau][res.wtype]++;
        }
    }
    const char *wn[4] = {"global", "A", "B", "AB"};
    std::printf("CLEANROOM {\"n\": %d, \"total\": %lld, \"asym\": %lld, \"d1\": %lld, \"d2\": %lld, \"d3p\": %lld, \"gap\": %lld, \"gap2\": %lld, \"b_only\": %lld, \"breakdown\": {",
                n_seen, total, asym, d1, d2, d3p, gap, gap2, b_only);
    bool first = true;
    for (int d = 1; d < 8; ++d) {
        for (int t = 0; t < 8; ++t) {
            for (int w = 1; w < 4; ++w) {
                if (breakdown[d][t][w] > 0) {
                    if (!first) std::printf(", ");
                    std::printf("\"d=%d,tau=%d,w=%s\": %lld", d, t, wn[w], breakdown[d][t][w]);
                    first = false;
                }
            }
        }
    }
    std::printf("}}\n");
    return 0;
}
"""

EXPECTED_SEQS = {
    "OEIS-32140-117ED8-1": [0, 0, 0, 0, 8, 152, 3688, 132396, 6920284],
    "OEIS-32140-117ED8-2": [0, 0, 0, 0, 0, 0, 8, 2608, 1051564],
    "OEIS-32140-117ED8-3": [0, 0, 0, 0, 0, 0, 190, 18682, 1193426],
    "OEIS-32140-117ED8-4": [0, 0, 0, 0, 0, 0, 0, 2, 7372],
    "OEIS-32140-117ED8-5": [0, 0, 0, 0, 0, 0, 0, 36, 1596],
}

EXPECTED_N10_BREAKDOWN = {
    "d=1,tau=1,w=A": 5728584,
    "d=1,tau=1,w=AB": 2320,
    "d=1,tau=2,w=A": 1179402,
    "d=1,tau=2,w=AB": 1038,
    "d=1,tau=2,w=B": 1568,
    "d=1,tau=3,w=A": 7298,
    "d=1,tau=3,w=AB": 46,
    "d=1,tau=3,w=B": 28,
    "d=2,tau=2,w=A": 830504,
    "d=2,tau=2,w=AB": 217014,
    "d=2,tau=3,w=A": 2066,
    "d=2,tau=3,w=AB": 1980,
}

N11_WITNESSES = [
    "JCQb`rit_}_",
    "JCRcuTwNTj?",
    "J?ovDt]}BL_",
    "J?ovDt]vDZ?",
    "J?ovDt]vBq_",
]


def _run_cleanroom(include_n10: bool = True, workers: int = 8) -> dict:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        src = pathlib.Path(td) / "cleanroom.cpp"
        exe = pathlib.Path(td) / "cleanroom"
        src.write_text(CPP17_CLEANROOM_ENGINE, encoding="utf-8")
        subprocess.run(
            ["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-o", str(exe), str(src)],
            check=True,
        )

        by_n = {}
        for n in range(2, 10):
            cmd = f"set -o pipefail; nauty-geng -q {n} | {exe}"
            proc = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True, check=True)
            for ln in proc.stdout.splitlines():
                if ln.startswith("CLEANROOM "):
                    by_n[n] = json.loads(ln[10:])
            _check(n in by_n, f"Missing result for n={n}")

        if include_n10:
            shards = 24

            def _run_shard(idx: int) -> dict:
                cmd = f"set -o pipefail; nauty-geng -q 10 {idx}/{shards} | {exe}"
                proc = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True, check=True)
                for ln in proc.stdout.splitlines():
                    if ln.startswith("CLEANROOM "):
                        return json.loads(ln[10:])
                raise RuntimeError(f"Shard {idx} missing CLEANROOM output")

            agg = {
                "n": 10, "total": 0, "asym": 0, "d1": 0, "d2": 0,
                "d3p": 0, "gap": 0, "gap2": 0, "b_only": 0,
            }
            bd = defaultdict(int)
            with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
                for js in ex.map(_run_shard, range(shards)):
                    for k in ("total", "asym", "d1", "d2", "d3p", "gap", "gap2", "b_only"):
                        agg[k] += js[k]
                    for bk, bv in js["breakdown"].items():
                        bd[bk] += bv
            agg["breakdown"] = dict(sorted(bd.items()))
            by_n[10] = agg

        # Verify all 5 n=11 depth-3 witnesses through the same C++17 engine
        p11 = subprocess.run(
            [str(exe)],
            input="\n".join(N11_WITNESSES) + "\n",
            capture_output=True,
            text=True,
            check=True,
        )
        n11_js = None
        for ln in p11.stdout.splitlines():
            if ln.startswith("CLEANROOM "):
                n11_js = json.loads(ln[10:])
        _check(n11_js is not None and n11_js["d3p"] == 5 and n11_js["total"] == 5,
               f"n=11 witness verification failed: {n11_js}")

    max_n = 10 if include_n10 else 9
    obs = {
        "OEIS-32140-117ED8-1": [by_n[n]["d1"] for n in range(2, max_n + 1)],
        "OEIS-32140-117ED8-2": [by_n[n]["d2"] for n in range(2, max_n + 1)],
        "OEIS-32140-117ED8-3": [by_n[n]["gap"] for n in range(2, max_n + 1)],
        "OEIS-32140-117ED8-4": [by_n[n]["gap2"] for n in range(2, max_n + 1)],
        "OEIS-32140-117ED8-5": [by_n[n]["b_only"] for n in range(2, max_n + 1)],
    }
    for aid, seq in obs.items():
        _check(seq == EXPECTED_SEQS[aid][: len(seq)], f"Mismatch for {aid}: {seq}")
    for n in range(2, max_n + 1):
        _check(by_n[n]["d3p"] == 0, f"Unexpected d>=3 at n={n}")
    if include_n10:
        _check(by_n[10]["total"] == 12005168, "A000088(10) mismatch")
        _check(by_n[10]["asym"] == 7971848, "A003400(10) mismatch")
        _check(by_n[10]["breakdown"] == EXPECTED_N10_BREAKDOWN, "n=10 breakdown mismatch")

    # Independent exact rational check of Jajcayova-Pastorek Theorem 5.1 counterexamples & clamp
    def q_unclamped(n: int, m: int) -> fractions.Fraction:
        return fractions.Fraction(4 * m, n) - fractions.Fraction(8 * m * m, n * n * (n - 1))

    def q_clamped(n: int, m: int) -> fractions.Fraction:
        peak = fractions.Fraction(n * (n - 1), 4)
        eff = min(fractions.Fraction(m, 1), peak)
        return fractions.Fraction(4, n) * eff - fractions.Fraction(8, n * n * (n - 1)) * eff * eff

    _check(q_unclamped(6, 16) == fractions.Fraction(-32, 45), "1-planar n=6 check failed")
    _check(q_unclamped(6, 14) == fractions.Fraction(28, 45), "K5-minor-free n=6 check failed")
    _check(q_unclamped(7, 20) == fractions.Fraction(80, 147), "1-planar n=7 check failed")
    _check(q_clamped(6, 16) == fractions.Fraction(5, 2), "Clamped n=6 check failed")
    _check(q_clamped(7, 20) == fractions.Fraction(3, 1), "Clamped n=7 check failed")
    non_mono = [n for n in range(2, 25) if 4 * (3 * n - 6) > n * (n - 1)]
    _check(non_mono == [3, 4, 5, 6, 7, 8, 9, 10], f"Cor 4 window mismatch: {non_mono}")

    self_bytes = pathlib.Path(__file__).read_bytes()
    _check(self_bytes.count(36) == 0, "chr(36) forbidden")
    return {
        "status": "CLEANROOM_VERIFIED",
        "include_n10": include_n10,
        "sequences": obs,
        "total_graphs_n2_n10": sum(by_n[n]["total"] for n in range(2, max_n + 1)),
        "n10_breakdown_exact_match": include_n10 and (by_n[10]["breakdown"] == EXPECTED_N10_BREAKDOWN),
        "n11_depth3_verified_count": n11_js["d3p"],
        "thm51_checks": {
            "unclamped_1planar_n6": str(q_unclamped(6, 16)),
            "unclamped_k5free_n6": str(q_unclamped(6, 14)),
            "unclamped_1planar_n7": str(q_unclamped(7, 20)),
            "clamped_n6": str(q_clamped(6, 16)),
            "cor4_non_monotone_orders": non_mono,
        },
        "script_sha256": hashlib.sha256(self_bytes).hexdigest(),
        "elapsed_s": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    full10 = "--no-n10" not in sys.argv
    print(json.dumps(_run_cleanroom(include_n10=full10), indent=2, sort_keys=True))
