#!/usr/bin/env python3
"""Independent Carbon COI=0 clean-room verifier for Gem-induced-minor-free graphs (n=1..10)
and closed-form 2-connected / 3-connected cograph & Gem-IM-free sequences.

Written independently for PAKET-K12-GEM-IMINOR-N10-CARBON-COI0-20261206 (gugilokan7).
Cross-checks:
  1. Direct nauty-geng enumeration of all connected unlabeled graphs for n = 1..10
     (11,716,571 connected graphs at n=10) via an independent C11/POSIX clean-room solver:
     - c(1..10), b(3..10), t(4..10), m(5..10), triconn_non_cograph(1..10)
     - Direct cograph counts: c_cograph(1..10), b_cograph(3..10), t_cograph(4..10)
  2. Euler transform g(1..10) from c(1..10) via divisor-sum recurrence.
  3. Closed-form cograph connectivity formulas (n=3..20 / 4..20), cross-checked
     against direct nauty-geng counts on n<=10.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

CLEANROOM_C_SOURCE = r"""
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int decode_g6(const char *s, uint16_t adj[16]) {
    int n = (int)(unsigned char)s[0] - 63;
    for (int i = 0; i < n; ++i) adj[i] = 0;
    int pos = 1, bitpos = -1, val = 0;
    for (int col = 1; col < n; ++col) {
        for (int row = 0; row < col; ++row) {
            if (bitpos < 0) {
                val = (int)(unsigned char)s[pos++] - 63;
                bitpos = 5;
            }
            if ((val >> bitpos) & 1) {
                adj[row] |= (uint16_t)(1u << col);
                adj[col] |= (uint16_t)(1u << row);
            }
            --bitpos;
        }
    }
    return n;
}

static uint32_t bfs_component(const uint16_t *adj, uint32_t allowed, uint32_t seed) {
    uint32_t seen = seed, wave = seed;
    while (wave) {
        uint32_t next_wave = 0;
        uint32_t w = wave;
        while (w) {
            int v = __builtin_ctz(w);
            w &= w - 1;
            next_wave |= (adj[v] & allowed) & ~seen;
        }
        seen |= next_wave;
        wave = next_wave;
    }
    return seen;
}

static uint32_t comp_of_lsb(const uint16_t *adj, uint32_t mask) {
    if (!mask) return 0;
    return bfs_component(adj, mask, mask & -mask);
}

static int has_p4(const uint16_t *adj, uint32_t mask) {
    for (uint32_t m0 = mask; m0; m0 &= m0 - 1) {
        int v0 = __builtin_ctz(m0);
        uint32_t n0 = adj[v0] & mask;
        for (uint32_t m1 = n0; m1; m1 &= m1 - 1) {
            int v1 = __builtin_ctz(m1);
            uint32_t n1 = adj[v1] & mask;
            uint32_t c2 = n1 & ~n0 & ~(1u << v0);
            for (uint32_t m2 = c2; m2; m2 &= m2 - 1) {
                int v2 = __builtin_ctz(m2);
                uint32_t c3 = (adj[v2] & mask) & ~n0 & ~n1 & ~(1u << v0) & ~(1u << v1);
                if (c3) return 1;
            }
        }
    }
    return 0;
}

static int has_induced_gem(const uint16_t *adj, uint32_t mask) {
    if (__builtin_popcount(mask) < 5) return 0;
    for (uint32_t mv = mask; mv; mv &= mv - 1) {
        int apex = __builtin_ctz(mv);
        uint32_t nb = adj[apex] & mask;
        if (__builtin_popcount(nb) >= 4 && has_p4(adj, nb)) return 1;
    }
    return 0;
}

static int check_3conn(int n, const uint16_t *adj) {
    if (n < 4) return 0;
    uint32_t all = (1u << n) - 1u;
    for (int i = 0; i < n; ++i) {
        for (int j = i + 1; j < n; ++j) {
            uint32_t rem = all ^ (1u << i) ^ (1u << j);
            if (comp_of_lsb(adj, rem) != rem) return 0;
        }
    }
    return 1;
}

static void relabel_induced(const uint16_t *adj, uint32_t mask, uint16_t out[16], int *out_n) {
    int vs[16], k = 0;
    for (uint32_t m = mask; m; m &= m - 1) vs[k++] = __builtin_ctz(m);
    for (int i = 0; i < k; ++i) {
        uint16_t row = 0;
        uint32_t ai = adj[vs[i]];
        for (int j = 0; j < k; ++j) {
            if ((ai >> vs[j]) & 1u) row |= (uint16_t)(1u << j);
        }
        out[i] = row;
    }
    *out_n = k;
}

static int biconn_has_gem_iminor(int n, const uint16_t *adj) {
    if (n < 5) return 0;
    uint32_t all = (1u << n) - 1u;
    int deg_sum = 0;
    for (int i = 0; i < n; ++i) deg_sum += __builtin_popcount(adj[i]);
    if ((deg_sum >> 1) - n + 1 < 3) return 0;
    if (!has_p4(adj, all)) return 0;
    if (has_induced_gem(adj, all)) return 1;
    if (n == 5) return 0;

    uint16_t bags[2048], bag_nb[2048];
    int nbags = 0;
    int cap = n - 4;
    for (uint32_t m = 1; m < (1u << n); ++m) {
        if (__builtin_popcount(m) > cap) continue;
        if (comp_of_lsb(adj, m) == m) {
            uint32_t nb = 0;
            for (uint32_t x = m; x; x &= x - 1) nb |= adj[__builtin_ctz(x)];
            bags[nbags] = (uint16_t)m;
            bag_nb[nbags] = (uint16_t)(nb & ~m);
            ++nbags;
        }
    }

    int left_mid[2048], right_mid[2048];
    for (int a = 0; a < nbags; ++a) {
        uint32_t B1 = bags[a], N1 = bag_nb[a];
        if (__builtin_popcount(all ^ (B1 | N1)) < 2) continue;
        for (int d = a + 1; d < nbags; ++d) {
            uint32_t B4 = bags[d], N4 = bag_nb[d];
            if ((B1 & B4) || (N1 & B4)) continue;
            uint32_t B14 = B1 | B4;
            if (__builtin_popcount(B14) > n - 3) continue;
            int nl = 0, nr = 0;
            for (int k = 0; k < nbags; ++k) {
                uint32_t Bk = bags[k];
                if (Bk & B14) continue;
                int adj1 = (Bk & N1) != 0;
                int adj4 = (Bk & N4) != 0;
                if (adj1 && !adj4) left_mid[nl++] = k;
                else if (adj4 && !adj1) right_mid[nr++] = k;
            }
            for (int il = 0; il < nl; ++il) {
                uint32_t B2 = bags[left_mid[il]], N2 = bag_nb[left_mid[il]];
                uint32_t B124 = B14 | B2;
                if (__builtin_popcount(B124) > n - 2) continue;
                for (int ir = 0; ir < nr; ++ir) {
                    uint32_t B3 = bags[right_mid[ir]];
                    if ((B2 & B3) || !(N2 & B3)) continue;
                    uint32_t rest = all ^ (B124 | B3);
                    while (rest) {
                        uint32_t C = comp_of_lsb(adj, rest);
                        rest ^= C;
                        uint32_t NC = 0;
                        for (uint32_t x = C; x; x &= x - 1) NC |= adj[__builtin_ctz(x)];
                        if ((NC & B1) && (NC & B2) && (NC & B3) && (NC & B4)) return 1;
                    }
                }
            }
        }
    }
    return 0;
}

static int mask_has_gem_iminor(const uint16_t *adj, uint32_t mask) {
    if (__builtin_popcount(mask) < 5) return 0;
    uint32_t c0 = comp_of_lsb(adj, mask);
    if (c0 != mask) {
        return mask_has_gem_iminor(adj, c0) || mask_has_gem_iminor(adj, mask ^ c0);
    }
    for (uint32_t mv = mask; mv; mv &= mv - 1) {
        int v = __builtin_ctz(mv);
        uint32_t rem = mask ^ (1u << v);
        uint32_t c1 = comp_of_lsb(adj, rem);
        if (c1 != rem) {
            return mask_has_gem_iminor(adj, c1 | (1u << v)) ||
                   mask_has_gem_iminor(adj, (rem ^ c1) | (1u << v));
        }
    }
    uint16_t sub[16];
    int sn = 0;
    relabel_induced(adj, mask, sub, &sn);
    return biconn_has_gem_iminor(sn, sub);
}

int main(int argc, char **argv) {
    const char *geng = argv[1];
    int n = atoi(argv[2]);
    int r = atoi(argv[3]);
    int m = atoi(argv[4]);
    char cmd[256];
    snprintf(cmd, sizeof(cmd), "%s -cq %d %d/%d", geng, n, r, m);
    FILE *fp = popen(cmd, "r");
    if (!fp) return 2;
    char buf[128];
    uint16_t adj[16];
    uint32_t all = (1u << n) - 1u;
    long tot = 0, c_gem = 0, b_gem = 0, t_gem = 0, m_forb = 0, t_non_co = 0;
    long c_co = 0, b_co = 0, t_co = 0;
    while (fgets(buf, sizeof(buf), fp)) {
        if (buf[0] < 63) continue;
        if (decode_g6(buf, adj) != n) continue;
        ++tot;
        int is_co = !has_p4(adj, all);
        if (is_co) ++c_co;

        int is2 = (n >= 3);
        int cut_v = -1;
        uint32_t cut_c = 0;
        if (is2) {
            for (int v = 0; v < n; ++v) {
                uint32_t rem = all ^ (1u << v);
                uint32_t c1 = comp_of_lsb(adj, rem);
                if (c1 != rem) { is2 = 0; cut_v = v; cut_c = c1; break; }
            }
        }
        if (is_co && is2) {
            ++b_co;
            if (check_3conn(n, adj)) ++t_co;
        }
        if (!is2) {
            int gm = (n >= 5) ? (mask_has_gem_iminor(adj, cut_c | (1u << cut_v)) ||
                                 mask_has_gem_iminor(adj, ((all ^ (1u << cut_v)) ^ cut_c) | (1u << cut_v))) : 0;
            if (!gm) ++c_gem;
        } else {
            if (n < 5) {
                ++c_gem; ++b_gem;
                if (check_3conn(n, adj)) ++t_gem;
                continue;
            }
            if (has_induced_gem(adj, all)) {
                if (n == 5) ++m_forb;
                continue;
            }
            int proper_has = 0;
            for (int v = 0; v < n; ++v) {
                if (mask_has_gem_iminor(adj, all ^ (1u << v))) { proper_has = 1; break; }
            }
            if (proper_has) continue;
            if (!biconn_has_gem_iminor(n, adj)) {
                ++c_gem; ++b_gem;
                if (check_3conn(n, adj)) {
                    ++t_gem;
                    if (!is_co) ++t_non_co;
                }
            } else {
                ++m_forb;
            }
        }
    }
    pclose(fp);
    printf("%ld %ld %ld %ld %ld %ld %ld %ld %ld\n",
           tot, c_gem, b_gem, t_gem, m_forb, t_non_co, c_co, b_co, t_co);
    return 0;
}
"""


def euler_transform_divisor(c_1_indexed: list[int], max_n: int) -> list[int]:
    """Compute Euler transform [1..max_n] using the standard divisor-sum recurrence:
       n * a_n = sum_{k=1}^n (sum_{d|k} d * c_d) * a_{n-k}.
    """
    b = [0] * (max_n + 1)
    for k in range(1, max_n + 1):
        s = 0
        for d in range(1, k + 1):
            if k % d == 0 and d < len(c_1_indexed):
                s += d * c_1_indexed[d]
        b[k] = s
    a = [0] * (max_n + 1)
    a[0] = 1
    for n in range(1, max_n + 1):
        total = 0
        for k in range(1, n + 1):
            total += b[k] * a[n - k]
        assert total % n == 0
        a[n] = total // n
    return a[1:]


def compute_closed_form_cograph(max_n: int = 20) -> dict[str, list[int]]:
    C = [0] * (max_n + 1)
    C[1] = 1
    for n in range(2, max_n + 1):
        C[n] = euler_transform_divisor(C[:n], n)[n - 1]
    return {
        "A000084": [1] + [2 * C[n] for n in range(2, max_n + 1)],
        "A000669": C[1:],
        "b_cograph": [C[n] - C[n - 1] for n in range(3, max_n + 1)],
        "t_cograph": [C[n] - C[n - 1] - 2 * C[n - 2] for n in range(4, max_n + 1)],
        "t_gem": [C[n] - C[n - 1] - 2 * C[n - 2] + (1 if n == 6 else 0) for n in range(4, max_n + 1)],
    }


def run_cleanroom(max_n: int = 10, workers: int = 12) -> dict[str, object]:
    gcc = shutil.which("gcc")
    geng = shutil.which("nauty-geng") or shutil.which("geng")
    if not gcc or not geng:
        raise RuntimeError("gcc and nauty-geng/geng are required")
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        c_file = Path(td) / "cleanroom_gem.c"
        bin_file = Path(td) / "cleanroom_gem"
        c_file.write_text(CLEANROOM_C_SOURCE, encoding="utf-8")
        subprocess.run([gcc, "-O3", "-std=gnu11", "-Wall", "-Werror", str(c_file), "-o", str(bin_file)], check=True)

        tot_s, c_s, b_s, t_s, m_s, tnc_s = [], [], [], [], [], []
        cco_s, bco_s, tco_s = [], [], []
        for n in range(1, max_n + 1):
            mod = 96 if n >= 10 else (12 if n >= 8 else 1)
            def _shard(r: int) -> list[int]:
                out = subprocess.check_output([str(bin_file), geng, str(n), str(r), str(mod)], text=True)
                return [int(x) for x in out.strip().split()]
            if mod == 1:
                rows = [_shard(0)]
            else:
                with ThreadPoolExecutor(max_workers=workers) as ex:
                    rows = list(ex.map(_shard, range(mod)))
            sums = [sum(row[i] for row in rows) for i in range(9)]
            tot_s.append(sums[0])
            c_s.append(sums[1])
            if n >= 3: b_s.append(sums[2])
            if n >= 4: t_s.append(sums[3])
            if n >= 5: m_s.append(sums[4])
            tnc_s.append(sums[5])
            cco_s.append(sums[6])
            if n >= 3: bco_s.append(sums[7])
            if n >= 4: tco_s.append(sums[8])

    g_s = euler_transform_divisor([0] + c_s, max_n)
    cf = compute_closed_form_cograph(20)
    assert cco_s == cf["A000669"][:max_n]
    assert bco_s == cf["b_cograph"][:max(0, max_n - 2)]
    assert tco_s == cf["t_cograph"][:max(0, max_n - 3)]
    assert t_s == cf["t_gem"][:max(0, max_n - 3)]
    return {
        "schema": "alplab.konu12.gem_induced_minor_carbon_cleanroom.v1",
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "max_n": max_n,
        "elapsed_s": round(time.time() - t0, 3),
        "conn_totals_A001349": tot_s,
        "g_all": g_s,
        "c_connected": c_s,
        "b_2connected": b_s,
        "t_3connected": t_s,
        "m_min_forbidden": m_s,
        "triconn_non_cograph": tnc_s,
        "direct_cograph_c": cco_s,
        "direct_cograph_b": bco_s,
        "direct_cograph_t": tco_s,
        "closed_form_b_cograph_3_to_14": cf["b_cograph"][:12],
        "closed_form_t_cograph_4_to_15": cf["t_cograph"][:12],
        "closed_form_t_gem_4_to_15": cf["t_gem"][:12],
    }


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--max-n", type=int, default=10)
    p.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 4))
    args = p.parse_args()
    res = run_cleanroom(args.max_n, args.workers)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
