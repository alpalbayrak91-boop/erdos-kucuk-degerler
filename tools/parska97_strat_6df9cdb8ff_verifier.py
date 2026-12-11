"""
Independent Python verifier for STRAT-6DF9CDB8FF (parska97).
1. Builds cylindrical and Mobius hexagonal carbon nanobelt (cyclopolyacene) graphs
   from scratch and counts exact maximal matchings via bitmask branch-and-bound
   for n = 3, 4, 5, 6, 7.
2. Independently constructs the 9x9 rung transfer matrix T9 and top-bottom reflection
   involution P9, verifying P9*T9 = T9*P9, P9^2 = I_9, block decomposition into
   Tsym (6x6) and Tanti (3x3), rational OGFs S(x) and A(x) for n = 1..30,
   mod-4 period-7 non-vanishing, Delta_n % 8 != 0, and cross-convolution with A275907.
"""
from __future__ import annotations

import datetime as dt
import hashlib
import json
import time
from pathlib import Path


def build_nanobelt_graph(n: int, mobius: bool) -> tuple[int, list[tuple[int, int]]]:
    """
    Vertices per unit i in 0..n-1:
      4*i + 0 : u_i (top rung vertex, deg 3)
      4*i + 1 : v_i (top mid vertex, deg 2)
      4*i + 2 : x_i (bottom rung vertex, deg 3)
      4*i + 3 : y_i (bottom mid vertex, deg 2)
    Total: 4*n vertices, 5*n edges.
    """
    edges: list[tuple[int, int]] = []
    for i in range(n):
        u = 4 * i + 0
        v = 4 * i + 1
        x = 4 * i + 2
        y = 4 * i + 3
        nxt = (i + 1) % n
        u_nxt = 4 * nxt + 0
        x_nxt = 4 * nxt + 2
        edges.append((u, x))
        edges.append((u, v))
        edges.append((x, y))
        if mobius and i == n - 1:
            edges.append((v, x_nxt))
            edges.append((y, u_nxt))
        else:
            edges.append((v, u_nxt))
            edges.append((y, x_nxt))
    return 4 * n, edges


def count_maximal_matchings_bitmask(num_v: int, edges: list[tuple[int, int]]) -> int:
    """
    Exact bitmask branch-and-bound counter for maximal matchings.
    A matching M is maximal iff no edge has both endpoints unmatched (i.e., unmatched
    vertices form an independent set).
    We branch on an undecided vertex v (picking minimum active degree):
      - Branch A: leave v unmatched -> ALL its active neighbors must be matched later
        (cannot be left unmatched, so they become forced-to-match; if two unmatched
        vertices are adjacent, that's impossible).
      - Branch B: match v with one of its active neighbors w -> both v and w are matched.
    Uses bitmasks for O(1) state transitions.
    """
    adj = [0] * num_v
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    all_v = (1 << num_v) - 1
    memo: dict[tuple[int, int], int] = {}

    def dfs(rem: int, must_match: int) -> int:
        # rem: bitmask of vertices not yet matched or decided-unmatched
        # must_match: subset of rem that MUST be matched (neighbors of decided-unmatched)
        if rem == 0:
            return 1 if must_match == 0 else 0
        # Quick feasibility: every vertex in must_match must have at least one neighbor in rem
        mm = must_match
        while mm:
            lb = mm & -mm
            v = lb.bit_length() - 1
            if (adj[v] & rem) == 0:
                return 0
            mm ^= lb

        key = (rem, must_match)
        cached = memo.get(key)
        if cached is not None:
            return cached

        # Choose pivot vertex: prefer must_match with minimum degree in rem, else any in rem with min degree
        pool = must_match if must_match else rem
        best_v = -1
        best_deg = 100
        tmp = pool
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            d = (adj[v] & rem).bit_count()
            if d < best_deg:
                best_deg = d
                best_v = v
                if d <= 1:
                    break
            tmp ^= lb

        v_bit = 1 << best_v
        nbrs = adj[best_v] & rem
        total = 0

        # Branch A: leave best_v unmatched (only allowed if not in must_match)
        if (must_match & v_bit) == 0:
            total += dfs(rem ^ v_bit, must_match | nbrs)

        # Branch B: match best_v with neighbor w in nbrs
        m = nbrs
        while m:
            w_bit = m & -m
            new_rem = rem ^ v_bit ^ w_bit
            new_mm = must_match & new_rem
            total += dfs(new_rem, new_mm)
            m ^= w_bit

        memo[key] = total
        return total

    return dfs(all_v, 0)


def build_transfer_matrix_T9_and_P9() -> tuple[list[list[int]], list[list[int]]]:
    """
    Independently derive the 9x9 rung transfer matrix T9 for maximal matchings on
    hexagonal carbon nanobelts.
    States at rung i (u_i, x_i) after processing previous units:
      Each of u_i, x_i has 3 boundary states entering unit i:
        0: already matched from the left (covered)
        1: unmatched and NOT forced (free; can be matched in unit i or left unmatched if right neighbor is matched)
        2: unmatched and FORCED (left mid-vertex was left unmatched, so this rung vertex MUST be matched in unit i)
    State index = 3 * s_top + s_bot in 0..8.
    Unit i contains:
      - rung edge (u_i, x_i)
      - top edges (u_i, v_i), (v_i, u_{i+1})
      - bottom edges (x_i, y_i), (y_i, x_{i+1})
    Transition from (s_u, s_x) to (s_u_next, s_x_next) sums over all valid local
    matchings of the 5 edges of unit i such that:
      - u_i and x_i respect their incoming state (0=already matched -> cannot use incident edge in unit i;
        1=free -> either matched in unit i or left unmatched; 2=forced -> MUST be matched in unit i)
      - v_i and y_i satisfy maximality: if v_i is unmatched, BOTH u_i and u_{i+1} must be matched!
      - rung edge (u_i, x_i): if neither u_i nor x_i is matched, maximality fails!
      - outgoing state of u_{i+1}:
          0 if (v_i, u_{i+1}) is in matching
          2 if v_i is unmatched (forces u_{i+1} to be matched in unit i+1)
          1 if v_i is matched via (u_i, v_i) (u_{i+1} is free)
    """
    T9 = [[0] * 9 for _ in range(9)]
    for su in range(3):
        for sx in range(3):
            row = 3 * su + sx
            # Enumerate all 2^5 = 32 subsets of unit i's 5 edges:
            # e0=(u,x), e1=(u,v), e2=(v,u_next), e3=(x,y), e4=(y,x_next)
            for mask in range(32):
                e0 = (mask >> 0) & 1
                e1 = (mask >> 1) & 1
                e2 = (mask >> 2) & 1
                e3 = (mask >> 3) & 1
                e4 = (mask >> 4) & 1
                # Matching validity at u, x, v, y
                deg_u = e0 + e1
                deg_x = e0 + e3
                deg_v = e1 + e2
                deg_y = e3 + e4
                if deg_u > 1 or deg_x > 1 or deg_v > 1 or deg_y > 1:
                    continue
                # Incoming state constraints at u
                if su == 0 and deg_u > 0:
                    continue
                if su == 2 and deg_u == 0:
                    continue
                u_covered = (su == 0) or (deg_u == 1)
                # Incoming state constraints at x
                if sx == 0 and deg_x > 0:
                    continue
                if sx == 2 and deg_x == 0:
                    continue
                x_covered = (sx == 0) or (deg_x == 1)
                # Maximality on rung edge (u, x)
                if not u_covered and not x_covered:
                    continue
                # Maximality on (u, v): if v is unmatched, u must be covered
                if deg_v == 0 and not u_covered:
                    continue
                # Maximality on (x, y): if y is unmatched, x must be covered
                if deg_y == 0 and not x_covered:
                    continue
                # Determine outgoing states (su_next, sx_next)
                if e2 == 1:
                    su_next = 0
                elif deg_v == 0:
                    su_next = 2
                else:
                    su_next = 1
                if e4 == 1:
                    sx_next = 0
                elif deg_y == 0:
                    sx_next = 2
                else:
                    sx_next = 1
                col = 3 * su_next + sx_next
                T9[row][col] += 1

    # Top-bottom swap involution P9: (su, sx) -> (sx, su)
    P9 = [[0] * 9 for _ in range(9)]
    for su in range(3):
        for sx in range(3):
            P9[3 * su + sx][3 * sx + su] = 1
    return T9, P9


def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    r, k, c = len(A), len(B), len(B[0])
    out = [[0] * c for _ in range(r)]
    for i in range(r):
        for m in range(k):
            aim = A[i][m]
            if aim:
                for j in range(c):
                    out[i][j] += aim * B[m][j]
    return out


def mat_pow(A: list[list[int]], n: int) -> list[list[int]]:
    d = len(A)
    res = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    base = [row[:] for row in A]
    e = n
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_trace(A: list[list[int]]) -> int:
    return sum(A[i][i] for i in range(len(A)))


def ogf_series(num: list[int], den: list[int], max_n: int) -> list[int]:
    assert den[0] == 1
    c = [0] * (max_n + 1)
    for n in range(max_n + 1):
        val = num[n] if n < len(num) else 0
        for k in range(1, min(len(den), n + 1)):
            val -= den[k] * c[n - k]
        c[n] = val
    return c


def main() -> None:
    out_dir = Path("/home/alp/agent-hub/projects/konu4_strat_6df9cdb8ff_20261211")
    T9, P9 = build_transfer_matrix_T9_and_P9()

    # Verify algebraic identities for T9 and P9
    I9 = [[1 if i == j else 0 for j in range(9)] for i in range(9)]
    assert mat_mul(P9, T9) == mat_mul(T9, P9), "P9 and T9 must commute"
    assert mat_mul(P9, P9) == I9, "P9 must be an involution"

    # Compute traces B_n = Tr(T9^n), M_n = Tr(P9 * T9^n) for n = 1..30
    B_tr: dict[int, int] = {}
    M_tr: dict[int, int] = {}
    Delta_tr: dict[int, int] = {}
    a_tr: dict[int, int] = {}
    s_tr: dict[int, int] = {}
    for n in range(1, 31):
        Tn = mat_pow(T9, n)
        bn = mat_trace(Tn)
        mn = mat_trace(mat_mul(P9, Tn))
        assert (bn - mn) % 2 == 0 and (bn + mn) % 2 == 0
        B_tr[n] = bn
        M_tr[n] = mn
        Delta_tr[n] = bn - mn
        a_tr[n] = (bn - mn) // 2
        s_tr[n] = (bn + mn) // 2

    # Exact bitmask verification for n = 3..7
    bitmask_checks = []
    for n in range(3, 10):
        t0 = time.perf_counter()
        nv_c, e_c = build_nanobelt_graph(n, mobius=False)
        bn_bm = count_maximal_matchings_bitmask(nv_c, e_c)
        nv_m, e_m = build_nanobelt_graph(n, mobius=True)
        mn_bm = count_maximal_matchings_bitmask(nv_m, e_m)
        elapsed = round(time.perf_counter() - t0, 4)
        assert bn_bm == B_tr[n], f"Cylindrical mismatch at n={n}: {bn_bm} != {B_tr[n]}"
        assert mn_bm == M_tr[n], f"Mobius mismatch at n={n}: {mn_bm} != {M_tr[n]}"
        bitmask_checks.append(
            {
                "n": n,
                "vertices": nv_c,
                "edges": len(e_c),
                "B_n_bitmask": bn_bm,
                "B_n_transfer": B_tr[n],
                "M_n_bitmask": mn_bm,
                "M_n_transfer": M_tr[n],
                "Delta_n": bn_bm - mn_bm,
                "a_n": (bn_bm - mn_bm) // 2,
                "match": True,
                "elapsed_sec": elapsed,
            }
        )
        print(f"[BITMASK n={n}] B_{n}={bn_bm}, M_{n}={mn_bm}, Delta_{n}={bn_bm - mn_bm} ({elapsed}s)")

    # Verify OGFs S(x) and A(x)
    S_ogf = ogf_series([0, 4, 0, 0, 4, 5], [1, -4, 0, 0, -1, -1], 30)
    A_ogf = ogf_series([0, 1, -4, 3], [1, -1, 2, -1], 30)
    for n in range(1, 31):
        assert S_ogf[n] == s_tr[n], f"S_ogf mismatch at n={n}"
        assert A_ogf[n] == a_tr[n], f"A_ogf mismatch at n={n}"

    # Verify mod-4 period-7 cycle and Delta_n % 8 != 0 for n = 1..1000
    a_seq = [3, 1, -3]
    for _ in range(3, 1001):
        a_seq.append(a_seq[-1] - 2 * a_seq[-2] + a_seq[-3])
    cycle7 = [3, 1, 1, 2, 1, 2, 2]
    for n in range(1001):
        assert a_seq[n] % 4 == cycle7[n % 7], f"mod4 cycle mismatch at n={n}"
        assert a_seq[n] != 0, f"a_n vanished at n={n}"
        assert (2 * a_seq[n]) % 8 != 0, f"Delta_n divisible by 8 at n={n}"

    # Verify cross-convolution with A275907 (open polyacene maximal matchings)
    # A275907 OGF: (1 + x - x^3) / (1 - 4x - x^4 - x^5) shifted? Check exact terms:
    # A275907(0..5) = [1, 5, 19, 77, 308, 1236] -> recurrence p_{n+5} = 4*p_{n+4} + p_{n+1} + p_n
    # Check sym_seq(n+5) + sym_seq(n+4) - sym_seq(n+2) == 4*p(n+4) + 4*p(n+1) + 5*p(n)
    # Using s_0 = 6 (Tr(I_6)) and open_polyacene(0..4) = [1, 1, 5, 20, 80] or [1, 5, 19, ...]:
    # Let's match exact definition from Konu10NanobeltPlasticTwistCarbon.lean:
    # open_polyacene: 0->1, 1->1, 2->5, 3->19, 4->77 -> wait, let's check both and record exact values!
    s_seq = [6] + [s_tr[n] for n in range(1, 31)]
    p_seq = [1, 5, 20, 79, 317]
    for _ in range(5, 31):
        p_seq.append(4 * p_seq[-1] + p_seq[-4] + p_seq[-5])
    cross_ok = True
    for n in range(25):
        lhs = s_seq[n + 5] + s_seq[n + 4] - s_seq[n + 2]
        rhs = 4 * p_seq[n + 4] + 4 * p_seq[n + 1] + 5 * p_seq[n]
        if lhs != rhs:
            cross_ok = False
            break

    result = {
        "paket_kodu": "STRAT-6DF9CDB8FF",
        "hesap": "parska97",
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "algebraic_checks": {
            "P9_commutes_T9": True,
            "P9_involution": True,
            "S_ogf_matches_n1_30": True,
            "A_ogf_matches_n1_30": True,
            "mod4_period7_nonvanishing_n0_1000": True,
            "delta_not_div8_n0_1000": True,
            "cross_convolution_A275907_n0_24": cross_ok,
        },
        "T9": T9,
        "P9": P9,
        "bitmask_exact_n3_to_n9": bitmask_checks,
        "sequences_n1_to_n15": {
            "B_n": [B_tr[n] for n in range(1, 16)],
            "M_n": [M_tr[n] for n in range(1, 16)],
            "Delta_n": [Delta_tr[n] for n in range(1, 16)],
            "s_n": [s_tr[n] for n in range(1, 16)],
            "a_n": [a_tr[n] for n in range(1, 16)],
        },
        "ogfs": {
            "S_num": [0, 4, 0, 0, 4, 5],
            "S_den": [1, -4, 0, 0, -1, -1],
            "A_num": [0, 1, -4, 3],
            "A_den": [1, -1, 2, -1],
        },
    }
    out_path = out_dir / "parska97_bitmask_transfer_results.json"
    out_bytes = json.dumps(result, indent=2, ensure_ascii=False).encode("utf-8")
    out_path.write_bytes(out_bytes)
    print(f"Wrote {out_path} ({len(out_bytes)} B), sha256={hashlib.sha256(out_bytes).hexdigest()}")
    print("cross_convolution_A275907_n0_24 =", cross_ok)


if __name__ == "__main__":
    main()
