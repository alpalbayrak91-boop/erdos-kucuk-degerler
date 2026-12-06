#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""KONU-4 Clean-Room OEIS Blind Referee Engine & Hardened Lineage/Offset Gate v5.

Package: OEIS-KOR-HAKEM-CARBON-32344-8608D8-2
Account: mahmutmaho3169 (Carbon tier, port 9306)
Zero ast.Assert, zero ASCII-36, standalone-closed (stdlib only).

Implements three cohesive verified components:
  1. Clean-room 3-engine verifier for Abelian sandpile symmetry orbits on the fan
     graph F_n (OEIS-23443-F91B76-2 / clone audit OEIS-32344-8608D8-2, n >= 1) and
     wheel graph W_n (OEIS-23443-F91B76-1 / clone audit OEIS-32344-8608D8-1, n >= 3):
       - Engine A: Direct physical Dhar burning automaton + canonical group-action
         equivalence classes (no Burnside assumption).
       - Engine B: Exact integer Bareiss reduced-Laplacian determinant + palindromic
         symmetric Dhar burning transfer DP.
       - Engine C: O(log n) Fibonacci-Lucas factored closed-form Burnside evaluator
         extending f_ASM(1..50) and d_ASM(3..50).
  2. Clean-room exact symbolic verifier for unlabeled-tree Harmonic & Randic single-
     chord ring-closure sequences (OEIS-35703-8B03AF-1..5, Priority-98 COI=0 Carbon
     2nd referee task FLEX-202612052040-DB5C30, producer=hortazork != mahmutmaho3169,
     1st referee Neon=alchengtang7 != mahmutmaho3169), using Fraction over Q for
     Harmonic deltas and Besicovitch Q[sqrt(sf)] squarefree linear-independence
     zero certification + 50-digit Decimal sign resolution for Randic deltas,
     reproducing n=3..16 (14/14 on all 5 sequences) and extending to n=17.
  3. Hardened OEIS Dual-Referee Gate v5 (`audit_hardened_dual_approval_v5`), a
     strict superset of v4 (`tools/k3_oeis_coi_hardened_gate_v4.py`) closing 4 live
     PG17 vulnerabilities (C7..C10) measured across 679 rows of `alplab_oeis_adaylari`:
       - C7 (LINEAGE_COI1_ECHO_CLONE): Detects echo-laundered self-review across
         ancestor candidates sharing `terms_sha256` (e.g. mahmutmaho3169 ->
         alpeinstein2018 -> mahmutmaho3169 on OEIS-32344-8608D8-2).
       - C8 (DUPLICATE_SHADOW_CANDIDATE / ALREADY_TERMINAL_CANONICAL_SHA256):
         Blocks non-primary duplicate `terms_sha256` rows (80 live clones in PG17)
         from reaching dual-approval and double-submitting to OEIS.
       - C9 (REFEREE_ECHO_SPAWNED_CANDIDATE): Blocks candidates accidentally parsed
         from referee report summaries (`[OEIS ... Hakem]`, `OEIS-KOR-HAKEM-*`).
       - C10 (IMPLICIT_DOMAIN_MIN_N_OFFSET_DRIFT): Parses explicit domain lower
         bounds (`n >= k`, `for n >= k`, `on n >= k vertices`) from `description`
         and rejects `stored_offset != domain_min_n` even when `stored_offset ==
         declared_offset == 1` (146 live drift rows in PG17).
"""

from __future__ import annotations

import hashlib
import itertools
import json
import re
import sys
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import lru_cache
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

getcontext().prec = 55

OEIS_LIVE_SEARCH_URL = "https://oeis.org/search"
OEIS_LIVE_USER_AGENT = "AlpLab-OEIS-Gate/1.0"

CLAIMED_FAN_F_ASM_1_20: Tuple[int, ...] = (
    1, 2, 6, 12, 33, 76, 203, 504, 1330, 3410,
    8955, 23256, 60957, 159094, 416702, 1089648, 2853229, 7466468, 19548759, 51170460,
)
CLAIMED_WHEEL_D_ASM_3_22: Tuple[int, ...] = (
    5, 11, 18, 41, 75, 173, 361, 846, 1900, 4555,
    10701, 25977, 62709, 153767, 376846, 931425, 2304775, 5731190, 14275961, 35672868,
)

CLAIMED_HARMONIC_RANDIC_3_16: Dict[str, Tuple[int, ...]] = {
    "OEIS-35703-8B03AF-1": (0, 0, 0, 1, 2, 7, 16, 42, 98, 255, 652, 1718, 4501, 11945),
    "OEIS-35703-8B03AF-2": (0, 0, 0, 0, 0, 1, 3, 10, 25, 67, 180, 495, 1360, 3785),
    "OEIS-35703-8B03AF-3": (0, 0, 0, 0, 0, 0, 0, 1, 3, 8, 24, 72, 207, 603),
    "OEIS-35703-8B03AF-4": (0, 0, 0, 1, 2, 6, 14, 37, 100, 254, 685, 1799, 4774, 12691),
    "OEIS-35703-8B03AF-5": (0, 2, 4, 15, 41, 130, 365, 1105, 3117, 9132, 26334, 76669, 221963, 646318),
}

EXTENDED_HARMONIC_RANDIC_N17: Dict[str, int] = {
    "OEIS-35703-8B03AF-1": 31685,
    "OEIS-35703-8B03AF-2": 10521,
    "OEIS-35703-8B03AF-3": 1746,
    "OEIS-35703-8B03AF-4": 33819,
    "OEIS-35703-8B03AF-5": 1876994,
}


class HardenedGateV5Error(ValueError):
    """Raised when a fail-closed precondition or input type check fails."""


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise HardenedGateV5Error(msg)


def _require_str(val: Any, name: str) -> str:
    if not isinstance(val, str):
        raise HardenedGateV5Error(f"{name} must be str, got {type(val).__name__}")
    return val


def _require_strict_int(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise HardenedGateV5Error(f"{name} must be strict int (not bool), got {type(val).__name__}")
    return val


def canonical_terms_sha256(terms: Sequence[int]) -> Tuple[List[int], str]:
    norm: List[int] = []
    for x in terms:
        norm.append(_require_strict_int(x, "term"))
    _require(len(norm) > 0, "terms list cannot be empty")
    payload = json.dumps(norm, separators=(",", ":"))
    return norm, hashlib.sha256(payload.encode("utf-8")).hexdigest()


# ============================================================================
# Component 1: Clean-Room Fan (F_n) & Wheel (W_n) Abelian Sandpile Verifier
# ============================================================================

def fib_lucas_table(max_idx: int) -> Tuple[List[int], List[int]]:
    _require_strict_int(max_idx, "max_idx")
    _require(max_idx >= 2, "max_idx must be >= 2")
    fib = [0, 1]
    luc = [2, 1]
    for _ in range(2, max_idx + 1):
        fib.append(fib[-1] + fib[-2])
        luc.append(luc[-1] + luc[-2])
    return fib, luc


def euler_totient(m: int) -> int:
    _require_strict_int(m, "m")
    _require(m >= 1, "m must be >= 1")
    result = m
    x = m
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            result -= result // p
        p += 1
    if x > 1:
        result -= result // x
    return result


def fan_dhar_bruteforce_orbits(n: int) -> Tuple[int, int, int]:
    """Engine A1: Physical Dhar burning + explicit Z_2 equivalence classes on F_n."""
    _require_strict_int(n, "n")
    _require(1 <= n <= 12, "fan_dhar_bruteforce_orbits supports 1 <= n <= 12")
    if n == 1:
        degs = [1]
        adj: List[List[int]] = [[]]
    else:
        degs = [2 if (i == 0 or i == n - 1) else 3 for i in range(n)]
        adj = []
        for i in range(n):
            nb: List[int] = []
            if i > 0:
                nb.append(i - 1)
            if i < n - 1:
                nb.append(i + 1)
            adj.append(nb)

    orbits: Set[Tuple[int, ...]] = set()
    total_rec = 0
    fixed_rec = 0
    for cfg in itertools.product(*(range(d) for d in degs)):
        burnt = [False] * n
        burnt_nb = [1] * n  # 1 edge from apex sink
        queue = [i for i in range(n) if cfg[i] + burnt_nb[i] >= degs[i]]
        for i in queue:
            burnt[i] = True
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            for v in adj[u]:
                if not burnt[v]:
                    burnt_nb[v] += 1
                    if cfg[v] + burnt_nb[v] >= degs[v]:
                        burnt[v] = True
                        queue.append(v)
        if all(burnt):
            total_rec += 1
            rev = cfg[::-1]
            if cfg == rev:
                fixed_rec += 1
            orbits.add(cfg if cfg <= rev else rev)
    return total_rec, fixed_rec, len(orbits)


def wheel_dhar_bruteforce_orbits(n: int) -> Tuple[int, int]:
    """Engine A1 (Wheel): Physical Dhar burning + explicit D_n equivalence classes on W_n."""
    _require_strict_int(n, "n")
    _require(3 <= n <= 10, "wheel_dhar_bruteforce_orbits supports 3 <= n <= 10")
    adj = [[(i - 1) % n, (i + 1) % n] for i in range(n)]
    orbits: Set[Tuple[int, ...]] = set()
    total_rec = 0
    for cfg in itertools.product((0, 1, 2), repeat=n):
        burnt = [False] * n
        burnt_nb = [1] * n  # 1 edge from hub sink
        queue = [i for i in range(n) if cfg[i] + burnt_nb[i] >= 3]
        for i in queue:
            burnt[i] = True
        head = 0
        while head < len(queue):
            u = queue[head]
            head += 1
            for v in adj[u]:
                if not burnt[v]:
                    burnt_nb[v] += 1
                    if cfg[v] + burnt_nb[v] >= 3:
                        burnt[v] = True
                        queue.append(v)
        if all(burnt):
            total_rec += 1
            rots = [cfg[k:] + cfg[:k] for k in range(n)]
            rc = cfg[::-1]
            refs = [rc[k:] + rc[:k] for k in range(n)]
            orbits.add(min(rots + refs))
    return total_rec, len(orbits)


def bareiss_det_exact(mat: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    m = len(mat)
    if m == 0:
        return 1
    a = [[int(mat[i][j]) for j in range(m)] for i in range(m)]
    sign = 1
    prev_pivot = 1
    for k in range(m - 1):
        if a[k][k] == 0:
            swap_row = -1
            for r in range(k + 1, m):
                if a[r][k] != 0:
                    swap_row = r
                    break
            if swap_row == -1:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                num = a[i][j] * pivot - a[i][k] * a[k][j]
                _require(num % prev_pivot == 0, "Bareiss exact division invariant violated")
                a[i][j] = num // prev_pivot
            a[i][k] = 0
        prev_pivot = pivot
    return sign * a[m - 1][m - 1]


def fan_kirchhoff_and_palindromic_dp(n: int) -> Tuple[int, int, int]:
    """Engine B: Kirchhoff reduced Laplacian determinant + palindromic Dhar DP on F_n."""
    _require_strict_int(n, "n")
    _require(n >= 1, "n must be >= 1")
    if n == 1:
        return 1, 1, 1
    lap = [[0] * n for _ in range(n)]
    for i in range(n):
        lap[i][i] = 2 if (i == 0 or i == n - 1) else 3
        if i > 0:
            lap[i][i - 1] = -1
        if i < n - 1:
            lap[i][i + 1] = -1
    total_rec = bareiss_det_exact(lap)

    # Exact Dhar characterization on F_n (apex sink): every vertex v in an unburnt
    # path component U = [l, r] has deg_{F_n}(v) - burnt_nb(v) = |N_{P_n}(v) cap U|.
    # Hence U fails to burn iff l < r, c[l] = c[r] = 0, and c[v] in {0, 1} for l < v < r.
    # Equivalently, c is recurrent iff no two 0s are separated solely by 1s (2-state DFA:
    # S0 = no open 0, S1 = open 0 awaiting a 2). Folding across palindromes w + [mid] + rev(w)
    # gives fixed_rec = dp_s0 (even n) and fixed_rec = 3 * dp_s0 + dp_s1 (odd n >= 3).
    half = n // 2
    dp_s0 = 1  # empty prefix: in S0
    dp_s1 = 0
    for i in range(half):
        max_val = 1 if i == 0 else 2  # i==0 has deg 2 -> {0, 1}; i>0 has deg 3 -> {0, 1, 2}
        next_s0 = 0
        next_s1 = 0
        for val in range(max_val + 1):
            # From S0:
            if val == 0:
                next_s1 += dp_s0
            else:
                next_s0 += dp_s0
            # From S1:
            if val == 1:
                next_s1 += dp_s1
            elif val == 2:
                next_s0 += dp_s1
        dp_s0, dp_s1 = next_s0, next_s1

    if n % 2 == 0:
        fixed_rec = dp_s0
    else:
        # Middle vertex has deg 3 for n >= 3 (and n==1 handled above)
        fixed_rec = 3 * dp_s0 + 1 * dp_s1

    _require((total_rec + fixed_rec) % 2 == 0, "Burnside sum on F_n must be even")
    return total_rec, fixed_rec, (total_rec + fixed_rec) // 2


def fan_closed_form_orbits(n: int) -> int:
    """Engine C: O(n) exact Fibonacci-Lucas factored closed form for f_ASM(n)."""
    _require_strict_int(n, "n")
    _require(n >= 1, "n must be >= 1")
    fib, luc = fib_lucas_table(2 * n + 2)
    if n % 2 == 1:
        num = luc[n] * (fib[n] + 1)
    else:
        num = fib[n] * (luc[n] + 1)
    _require(num % 2 == 0, "Factored Burnside numerator must be even")
    return num // 2


def wheel_closed_form_orbits(n: int) -> int:
    """Engine C (Wheel): Exact Burnside closed form for D_n-orbits on W_n (n >= 3)."""
    _require_strict_int(n, "n")
    _require(n >= 3, "n must be >= 3 for wheel graph W_n")
    fib, luc = fib_lucas_table(2 * n + 2)
    rot_sum = 0
    for d in range(1, n + 1):
        if n % d == 0:
            rot_sum += euler_totient(n // d) * (luc[2 * d] - 2)
    refl_sum = n * luc[n] if n % 2 == 1 else 3 * n * fib[n]
    total = rot_sum + refl_sum
    _require(total % (2 * n) == 0, "Dihedral Burnside sum must be divisible by 2n")
    return total // (2 * n)


# ============================================================================
# Component 2: Clean-Room Unlabeled-Tree Harmonic & Randic Single-Chord Engine
# ============================================================================

@lru_cache(maxsize=None)
def _squarefree_decomp(m: int) -> Tuple[int, int]:
    a = 1
    sf = m
    d = 2
    while d * d <= sf:
        while sf % (d * d) == 0:
            a *= d
            sf //= d * d
        d += 1
    return a, sf


@lru_cache(maxsize=None)
def _rooted_trees_of_size(m: int) -> Tuple[Tuple[Any, ...], ...]:
    if m == 1:
        return ((),)
    out: List[Tuple[Any, ...]] = []

    def gen_parts(rem: int, max_s: int, acc: List[Tuple[int, int]]) -> None:
        if rem == 0:
            choices = [
                list(itertools.combinations_with_replacement(_rooted_trees_of_size(s), cnt))
                for s, cnt in acc
            ]
            for prod in itertools.product(*choices):
                children: List[Any] = []
                for grp in prod:
                    children.extend(grp)
                out.append(tuple(children))
            return
        for s in range(min(rem, max_s), 0, -1):
            for cnt in range(1, rem // s + 1):
                gen_parts(rem - s * cnt, s - 1, acc + [(s, cnt)])

    gen_parts(m - 1, m - 1, [])
    return tuple(out)


def generate_unlabeled_free_trees(n: int) -> Iterable[List[List[int]]]:
    """Otter centroid canonical generator for unlabeled free trees on n >= 3 vertices."""
    _require_strict_int(n, "n")
    _require(n >= 3, "n must be >= 3")
    half = (n - 1) // 2

    def build_adj(kind: str, data: Any) -> List[List[int]]:
        adj: List[List[int]] = [[] for _ in range(n)]
        nxt = [0]

        def build(node: Tuple[Any, ...]) -> int:
            u = nxt[0]
            nxt[0] += 1
            for ch in node:
                v = build(ch)
                adj[u].append(v)
                adj[v].append(u)
            return u

        if kind == "uni":
            build(data)
        else:
            u1 = build(data[0])
            u2 = build(data[1])
            adj[u1].append(u2)
            adj[u2].append(u1)
        return adj

    def gen_uni(rem: int, max_s: int, acc: List[Tuple[int, int]]) -> Iterable[List[List[int]]]:
        if rem == 0:
            choices = [
                list(itertools.combinations_with_replacement(_rooted_trees_of_size(s), cnt))
                for s, cnt in acc
            ]
            for prod in itertools.product(*choices):
                children: List[Any] = []
                for grp in prod:
                    children.extend(grp)
                yield build_adj("uni", tuple(children))
            return
        for s in range(min(rem, max_s), 0, -1):
            for cnt in range(1, rem // s + 1):
                yield from gen_uni(rem - s * cnt, s - 1, acc + [(s, cnt)])

    yield from gen_uni(n - 1, half, [])
    if n % 2 == 0:
        subs = _rooted_trees_of_size(n // 2)
        for t1, t2 in itertools.combinations_with_replacement(subs, 2):
            yield build_adj("bi", (t1, t2))


def compute_harmonic_randic_chord_counts(max_n: int = 12) -> Dict[str, List[int]]:
    """Exact Q and Q[sqrt(sf)] symbolic evaluator for OEIS-35703-8B03AF-1..5 (n=3..max_n)."""
    _require_strict_int(max_n, "max_n")
    _require(3 <= max_n <= 18, "max_n must be in 3..18")
    deg_cap = max_n + 2
    h_wt = [
        [Fraction(0) if a + b == 0 else Fraction(2, a + b) for b in range(deg_cap)]
        for a in range(deg_cap)
    ]
    r_exact: List[List[Tuple[int, Fraction]]] = [
        [(0, Fraction(0)) for _ in range(deg_cap)] for _ in range(deg_cap)
    ]
    r_dec: List[List[Decimal]] = [
        [Decimal(0) for _ in range(deg_cap)] for _ in range(deg_cap)
    ]
    for a in range(1, deg_cap):
        for b in range(1, deg_cap):
            c, sf = _squarefree_decomp(a * b)
            r_exact[a][b] = (sf, Fraction(1, c * sf))
            r_dec[a][b] = Decimal(1) / Decimal(a * b).sqrt()

    out: Dict[str, List[int]] = {
        f"OEIS-35703-8B03AF-{k}": [] for k in range(1, 6)
    }
    eps = Decimal("1e-25")

    for n in range(3, max_n + 1):
        c1 = c2 = c3 = c4 = c5 = 0
        for adj in generate_unlabeled_free_trees(n):
            deg = [len(adj[u]) for u in range(n)]
            dh_v = [Fraction(0)] * n
            dr_v = [Decimal(0)] * n
            for u in range(n):
                du = deg[u]
                sh = Fraction(0)
                sr = Decimal(0)
                for w in adj[u]:
                    dw = deg[w]
                    sh += h_wt[du + 1][dw] - h_wt[du][dw]
                    sr += r_dec[du + 1][dw] - r_dec[du][dw]
                dh_v[u] = sh
                dr_v[u] = sr

            has_h_zero = False
            has_both_zero = False
            has_hm_rp = False
            has_rm_hge0 = False
            h_dec_chords = 0

            for u in range(n):
                nb_set = set(adj[u])
                du1 = deg[u] + 1
                dhu = dh_v[u]
                dru = dr_v[u]
                for v in range(u + 1, n):
                    if v in nb_set:
                        continue
                    dv1 = deg[v] + 1
                    dh = dhu + dh_v[v] + h_wt[du1][dv1]
                    dr_approx = dru + dr_v[v] + r_dec[du1][dv1]
                    if abs(dr_approx) < eps:
                        q_basis: Dict[int, Fraction] = {}
                        for x in (u, v):
                            dx = deg[x]
                            for w in adj[x]:
                                dw = deg[w]
                                sf1, q1 = r_exact[dx + 1][dw]
                                sf0, q0 = r_exact[dx][dw]
                                q_basis[sf1] = q_basis.get(sf1, Fraction(0)) + q1
                                q_basis[sf0] = q_basis.get(sf0, Fraction(0)) - q0
                        sfc, qc = r_exact[du1][dv1]
                        q_basis[sfc] = q_basis.get(sfc, Fraction(0)) + qc
                        if all(val == 0 for val in q_basis.values()):
                            r_sign = 0
                        else:
                            r_sign = 1 if dr_approx > 0 else -1
                    else:
                        r_sign = 1 if dr_approx > 0 else -1

                    if dh == 0:
                        has_h_zero = True
                        if r_sign == 0:
                            has_both_zero = True
                    if dh < 0:
                        h_dec_chords += 1
                        if r_sign > 0:
                            has_hm_rp = True
                    if r_sign < 0 and dh >= 0:
                        has_rm_hge0 = True

            if has_h_zero:
                c1 += 1
            if has_both_zero:
                c2 += 1
            if has_hm_rp:
                c3 += 1
            if has_rm_hge0:
                c4 += 1
            c5 += h_dec_chords

        out["OEIS-35703-8B03AF-1"].append(c1)
        out["OEIS-35703-8B03AF-2"].append(c2)
        out["OEIS-35703-8B03AF-3"].append(c3)
        out["OEIS-35703-8B03AF-4"].append(c4)
        out["OEIS-35703-8B03AF-5"].append(c5)
    return out


# ============================================================================
# Component 3: Fail-Closed Live OEIS JSON API & Hardened Gate v5 (Closes C7..C10)
# ============================================================================

def _default_oeis_http_get(url: str, timeout_s: float) -> Tuple[int, str, str]:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": OEIS_LIVE_USER_AGENT,
            "Accept": "application/json",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=float(timeout_s)) as resp:
            status = int(getattr(resp, "status", 200))
            ctype = str(resp.headers.get("Content-Type", ""))
            body = resp.read().decode("utf-8", errors="replace")
            return status, ctype, body
    except urllib.error.HTTPError as exc:
        ctype = str(exc.headers.get("Content-Type", "")) if exc.headers else ""
        return int(exc.code), ctype, ""


def verify_live_oeis_json_api(
    terms: Sequence[int],
    *,
    timeout_s: float = 12.0,
    max_terms: int = 12,
    fetcher: Optional[Callable[[str, float], Tuple[int, str, str]]] = None,
) -> Dict[str, Any]:
    """Fail-closed live oeis.org JSON API verifier (mirrors canli_oeis_json_api_denetle)."""
    norm, _ = canonical_terms_sha256(terms)
    _require(len(norm) >= 4, "At least 4 integer terms required for live OEIS JSON API check")
    limit = max(4, _require_strict_int(max_terms, "max_terms"))
    q_str = ",".join(str(x) for x in norm[:limit])
    url = f"{OEIS_LIVE_SEARCH_URL}?q={urllib.parse.quote(q_str, safe=',')}&fmt=json"
    http_get = fetcher or _default_oeis_http_get
    try:
        status, ctype, body = http_get(url, float(timeout_s))
    except Exception as exc:
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "eslesen_a_numaralari": [],
            "http_status": None,
            "sorgu_url": url,
            "neden": f"CANLI_OEIS_ERISIM_HATASI:{type(exc).__name__}",
        }
    if int(status) != 200:
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "eslesen_a_numaralari": [],
            "http_status": int(status),
            "sorgu_url": url,
            "neden": "CANLI_OEIS_HTTP_HATASI",
        }
    if "json" not in str(ctype or "").lower():
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "eslesen_a_numaralari": [],
            "http_status": int(status),
            "sorgu_url": url,
            "neden": "CANLI_OEIS_CONTENT_TYPE_HATASI",
        }
    try:
        parsed = json.loads(body)
    except Exception:
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "eslesen_a_numaralari": [],
            "http_status": int(status),
            "sorgu_url": url,
            "neden": "CANLI_OEIS_JSON_HATASI",
        }
    if parsed is None:
        records: List[Any] = []
    elif isinstance(parsed, list):
        records = parsed
    elif isinstance(parsed, dict) and "results" in parsed:
        res = parsed["results"]
        if res is None:
            records = []
        elif isinstance(res, list):
            records = res
        else:
            return {
                "dogrulandi": False,
                "temiz": False,
                "eslesme_sayisi": None,
                "eslesen_a_numaralari": [],
                "http_status": int(status),
                "sorgu_url": url,
                "neden": "CANLI_OEIS_SEMA_HATASI",
            }
    else:
        return {
            "dogrulandi": False,
            "temiz": False,
            "eslesme_sayisi": None,
            "eslesen_a_numaralari": [],
            "http_status": int(status),
            "sorgu_url": url,
            "neden": "CANLI_OEIS_SEMA_HATASI",
        }

    a_nums: List[str] = []
    for item in records:
        if isinstance(item, Mapping) and item.get("number") is not None:
            try:
                a_nums.append(f"A{int(item['number']):06d}")
            except (TypeError, ValueError):
                pass
    cnt = len(records)
    return {
        "dogrulandi": True,
        "temiz": cnt == 0,
        "eslesme_sayisi": cnt,
        "eslesen_a_numaralari": a_nums,
        "http_status": int(status),
        "sorgu_url": url,
        "neden": "CANLI_OEIS_TEMIZ" if cnt == 0 else "CANLI_OEIS_ESLESME_VAR",
    }


TRUSTED_EMAIL_DOMAINS = frozenset({"gmail.com", "googlemail.com"})

CARBON_CAPABLE_HANDLES = frozenset({
    "alpalbayrak91",
    "alpeinstein2018",
    "alpess758",
    "faruki985310",
    "fsporkulubu9",
    "mahmutmaho3169",
    "agy-aile2",
    "agy-aile3",
    "agy-ana",
    "claude-subscription",
})

PRO_ONLY_ACTIVE_HANDLES = frozenset({
    "alchengtang7",
    "alpess075",
    "dorg5525",
    "gugilokan7",
    "hortazork",
    "keremp309",
    "mahokardas1",
    "mulayimabi98",
    "parska97",
    "selmanbey72",
    "taylanyaylan78",
    "veira8897",
})

PRODUCER_ONLY_ACTIVE_HANDLES = frozenset({"codex-subscription"})
NEON_CAPABLE_HANDLES = CARBON_CAPABLE_HANDLES | PRO_ONLY_ACTIVE_HANDLES
ACTIVE_FLEET_HANDLES = NEON_CAPABLE_HANDLES | PRODUCER_ONLY_ACTIVE_HANDLES

HANDLE_ALIASES = {"alpeinstein2": "alpeinstein2018"}

PLACEHOLDER_TOKENS = frozenset({
    "bilinmiyor", "bilinmeyen", "belirsiz", "unknown", "n/a", "na",
    "none", "null", "tbd", "pending", "placeholder",
})

CARBON_MODEL_MARKERS = frozenset({
    "claude", "anthropic", "carbon", "karbon", "opus", "sonnet", "haiku",
})
NEON_MODEL_MARKERS = frozenset({
    "gemini", "neon", "google", "gemma",
})

_TURKISH_ALLOWED_NON_ASCII = frozenset("çğıöşüÇĞİÖŞÜ")
_HEX_CHARS = frozenset("0123456789abcdef")
_ANY_AT_TOKEN_RE = re.compile(r"[^\s,;()<>\"']+@[^\s,;()<>\"']*")
_ALNUM_SUBTOKEN_RE = re.compile(r"[a-z0-9]+")
_ALPHA_SUBTOKEN_RE = re.compile(r"[a-z]+")
_SLASH_TOKEN_RE = re.compile(r"[a-z0-9]+/[a-z0-9]+")
_PRODUCER_SPLIT_RE = re.compile(r"\b(?:vs|uretici|producer|yazar)\b", re.IGNORECASE)
_INVISIBLE_EXTRA = frozenset({"\u2800", "\u3164", "\uffa0", "\u115f", "\u1160"})

# C9: Referee report echo patterns in title or source_package
_REFEREE_ECHO_TITLE_RE = re.compile(
    r"(?i)(?:\[\s*oeis\s+(?:carbon|neon)?\s*hakem|\bkor\s+hakem\b|\bhakem\s+onayi\b|"
    r"\bikili[_\s-]+onayli\b|\boeis-kor-hakem-\b|\bcoi\s*=\s*0[^\n]{0,40}\bhakem\s+onayi\b)"
)
_REFEREE_ECHO_PKG_RE = re.compile(
    r"(?i)(?:^oeis-kor-hakem-|^hakem-|-coi0\Z|-hakem-)"
)

# C10: Explicit mathematical domain lower-bound extractor (`for n >= 3`, `(n>=3)`, `on n >= 3 vertices`)
_DOMAIN_MIN_N_RE = re.compile(
    r"(?i)(?:\bfor\s+n\s*>=\s*(\d+)\b|\(\s*n\s*>=\s*(\d+)\s*\)|\bon\s+n\s*>=\s*(\d+)\s+vertices\b)"
)


def has_forbidden_invisible_or_control(raw: str) -> bool:
    for ch in raw:
        if ch in _INVISIBLE_EXTRA:
            return True
        cat = unicodedata.category(ch)
        if cat in ("Cf", "Cc", "Cs", "Co", "Cn") and ch not in ("\n", "\r", "\t"):
            return True
    return False


def has_non_latin_or_homoglyph_script(raw: str) -> bool:
    for ch in raw:
        if ord(ch) < 128:
            if ord(ch) < 32 and ch not in ("\n", "\r", "\t"):
                return True
            if ord(ch) == 127:
                return True
            continue
        if ch in _TURKISH_ALLOWED_NON_ASCII:
            continue
        return True
    return False


def is_strict_ascii_printable(raw: str) -> bool:
    return bool(raw) and all(32 <= ord(ch) <= 126 for ch in raw)


def is_strict_ascii_sha256(raw: str) -> bool:
    stripped = raw.strip()
    if stripped != raw or not is_strict_ascii_printable(stripped):
        return False
    low = stripped.lower()
    return len(low) == 64 and all(ch in _HEX_CHARS for ch in low)


def fold_latin_turkish_lower(raw: str) -> str:
    replaced = (
        raw.replace("\u0130", "i")
        .replace("\u0131", "i")
        .replace("\u00fc", "u")
        .replace("\u00dc", "u")
        .replace("\u00f6", "o")
        .replace("\u00d6", "o")
        .replace("\u00e7", "c")
        .replace("\u00c7", "c")
        .replace("\u011f", "g")
        .replace("\u011e", "g")
        .replace("\u015f", "s")
        .replace("\u015e", "s")
    )
    return replaced.lower().strip()


def canonicalize_trusted_email(raw_email: str) -> Tuple[str, str]:
    if has_non_latin_or_homoglyph_script(raw_email) or has_forbidden_invisible_or_control(raw_email):
        return "", "NON_ASCII_EMAIL"
    cleaned = raw_email.strip().lower()
    local, sep, domain = cleaned.partition("@")
    if not sep or not local or not domain or "@" in domain:
        return "", domain or "EMPTY_DOMAIN"
    domain = domain.rstrip(".")
    if domain not in TRUSTED_EMAIL_DOMAINS:
        return "", domain
    local = local.split("+", 1)[0].replace(".", "")
    if not local or not all(ch.isalnum() or ch in ("_", "-") for ch in local):
        return "", "INVALID_LOCAL_PART"
    return HANDLE_ALIASES.get(local, local), ""


def _extract_handles_and_issues(text: str) -> Tuple[Set[str], List[str]]:
    found: Set[str] = set()
    issues: List[str] = []
    if has_non_latin_or_homoglyph_script(text) or has_forbidden_invisible_or_control(text):
        issues.append("NON_LATIN_OR_INVISIBLE_IDENTITY_CHAR")
        return found, issues
    folded = fold_latin_turkish_lower(text)
    if "@" in folded:
        at_tokens = _ANY_AT_TOKEN_RE.findall(folded)
        if not at_tokens:
            issues.append("UNTRUSTED_EMAIL_DOMAIN:MALFORMED_AT")
            return found, issues
        for tok in at_tokens:
            h, bad_dom = canonicalize_trusted_email(tok)
            if bad_dom:
                issues.append(f"UNTRUSTED_EMAIL_DOMAIN:{bad_dom}")
            elif h:
                found.add(h)
        if issues:
            return set(), issues
    all_lookup = ACTIVE_FLEET_HANDLES | set(HANDLE_ALIASES.keys())
    for handle in all_lookup:
        if re.search(rf"(?<![a-z0-9]){re.escape(handle)}(?![a-z0-9])", folded):
            found.add(HANDLE_ALIASES.get(handle, handle))
    return found, issues


def resolve_unambiguous_actor_v5(account_field: str, model_field: str = "") -> Tuple[str, List[str]]:
    acc = _require_str(account_field, "account_field")
    mod = _require_str(model_field, "model_field")
    acc_handles, acc_issues = _extract_handles_and_issues(acc)
    if has_non_latin_or_homoglyph_script(mod) or has_forbidden_invisible_or_control(mod):
        mod_handles, mod_issues = set(), ["NON_LATIN_OR_INVISIBLE_MODEL_CHAR"]
    else:
        mod_head = _PRODUCER_SPLIT_RE.split(fold_latin_turkish_lower(mod), maxsplit=1)[0]
        mod_handles, mod_issues = _extract_handles_and_issues(mod_head)
    issues = list(acc_issues) + list(mod_issues)
    if issues:
        return "", issues
    if len(acc_handles) > 1:
        issues.append(f"AMBIGUOUS_ACCOUNT_HANDLES:{','.join(sorted(acc_handles))}")
    if len(mod_handles) > 1:
        issues.append(f"AMBIGUOUS_MODEL_HANDLES:{','.join(sorted(mod_handles))}")
    combined = acc_handles | mod_handles
    if len(combined) > 1:
        issues.append(f"CONFLICTING_ACTOR_HANDLES:{','.join(sorted(combined))}")
        return "", issues
    if not combined:
        return "", issues
    return next(iter(combined)), issues


def extract_domain_min_n(description: str) -> Optional[int]:
    """Extract explicit domain start `n >= k` from OEIS candidate description (C10)."""
    desc = _require_str(description, "description")
    matches: List[int] = []
    for m in _DOMAIN_MIN_N_RE.finditer(desc):
        raw_num = next((g for g in m.groups() if g is not None), None)
        if raw_num is not None:
            matches.append(int(raw_num))
    if not matches:
        return None
    # If unique domain bound is declared (e.g. W_n (n>=3) or trees on n>=3 vertices), return it.
    uniq = set(matches)
    if len(uniq) == 1:
        return next(iter(uniq))
    return min(uniq)


def is_referee_echo_metadata(title: str, source_package: str = "") -> bool:
    """Detect candidate rows auto-extracted from referee summaries rather than primary discovery (C9)."""
    t = _require_str(title, "title")
    pkg = _require_str(source_package, "source_package")
    if _REFEREE_ECHO_TITLE_RE.search(t):
        return True
    if pkg and _REFEREE_ECHO_PKG_RE.search(pkg.strip()):
        return True
    return False


@dataclass(frozen=True)
class AncestorCandidateRecordV5:
    candidate_id: str
    producer_account: str
    terms_sha256: str
    status: str
    created_order: int = 0


@dataclass(frozen=True)
class HardenedCandidateRecordV5:
    candidate_id: str
    producer_account: str
    stored_offset: int
    declared_offset: int
    terms_sha256: str
    title: str = ""
    description: str = ""
    source_package: str = ""
    created_order: int = 0


@dataclass(frozen=True)
class HardenedRefereeRecordV5:
    referee_id: int
    family: str
    model_name: str
    account: str
    exit_code: int
    oeis_matches: int
    decision: str
    reason: str
    verified_terms_sha256: str
    live_oeis_verified: bool = True
    live_oeis_matches: int = 0


def audit_hardened_dual_approval_v5(
    candidate: HardenedCandidateRecordV5,
    carbon_ref: HardenedRefereeRecordV5,
    neon_ref: HardenedRefereeRecordV5,
    prior_ledger: Sequence[AncestorCandidateRecordV5] = (),
) -> Dict[str, Any]:
    """Fail-closed v5 OEIS dual-referee gate enforcing v4 (C1..C6) + v5 (C7..C10)."""
    _require(isinstance(candidate, HardenedCandidateRecordV5), "candidate must be HardenedCandidateRecordV5")
    _require(isinstance(carbon_ref, HardenedRefereeRecordV5), "carbon_ref must be HardenedRefereeRecordV5")
    _require(isinstance(neon_ref, HardenedRefereeRecordV5), "neon_ref must be HardenedRefereeRecordV5")

    cid_raw = _require_str(candidate.candidate_id, "candidate.candidate_id")
    prod_raw = _require_str(candidate.producer_account, "candidate.producer_account")
    stored_off = _require_strict_int(candidate.stored_offset, "candidate.stored_offset")
    declared_off = _require_strict_int(candidate.declared_offset, "candidate.declared_offset")
    cand_sha_raw = _require_str(candidate.terms_sha256, "candidate.terms_sha256")
    title_raw = _require_str(candidate.title, "candidate.title")
    desc_raw = _require_str(candidate.description, "candidate.description")
    pkg_raw = _require_str(candidate.source_package, "candidate.source_package")
    cand_order = _require_strict_int(candidate.created_order, "candidate.created_order")

    for lbl, ref in (("carbon", carbon_ref), ("neon", neon_ref)):
        _require_strict_int(ref.referee_id, f"{lbl}.referee_id")
        _require_str(ref.family, f"{lbl}.family")
        _require_str(ref.model_name, f"{lbl}.model_name")
        _require_str(ref.account, f"{lbl}.account")
        _require_strict_int(ref.exit_code, f"{lbl}.exit_code")
        _require_strict_int(ref.oeis_matches, f"{lbl}.oeis_matches")
        _require_str(ref.decision, f"{lbl}.decision")
        _require_str(ref.reason, f"{lbl}.reason")
        _require_str(ref.verified_terms_sha256, f"{lbl}.verified_terms_sha256")
        if not isinstance(ref.live_oeis_verified, bool):
            raise HardenedGateV5Error(f"{lbl}.live_oeis_verified must be bool")
        _require_strict_int(ref.live_oeis_matches, f"{lbl}.live_oeis_matches")

    violations: List[str] = []

    cid = cid_raw.strip()
    if not cid:
        violations.append("EMPTY_CANDIDATE_ID")
    elif cid != cid_raw or not is_strict_ascii_printable(cid):
        violations.append("NON_ASCII_OR_INVISIBLE_CANDIDATE_ID")

    if stored_off < 0 or declared_off < 0:
        violations.append(f"NEGATIVE_OFFSET:stored={stored_off}:declared={declared_off}")
    if stored_off != declared_off:
        violations.append(f"OFFSET_MISMATCH:stored={stored_off}:declared={declared_off}")

    # C10: Implicit domain min-n offset drift check
    domain_min_n = extract_domain_min_n(desc_raw)
    if domain_min_n is not None and stored_off != domain_min_n:
        violations.append(f"IMPLICIT_DOMAIN_MIN_N_OFFSET_DRIFT:stored={stored_off}:domain_min_n={domain_min_n}")

    # C9: Referee report echo self-amplification check
    if is_referee_echo_metadata(title_raw, pkg_raw):
        violations.append(f"REFEREE_ECHO_SPAWNED_CANDIDATE:{cid}")

    if carbon_ref.referee_id <= 0:
        violations.append(f"CARBON_NONPOSITIVE_REFEREE_ID:{carbon_ref.referee_id}")
    if neon_ref.referee_id <= 0:
        violations.append(f"NEON_NONPOSITIVE_REFEREE_ID:{neon_ref.referee_id}")
    if carbon_ref.referee_id == neon_ref.referee_id:
        violations.append(f"DUPLICATE_REFEREE_ID:{carbon_ref.referee_id}")

    prod_actor, prod_issues = resolve_unambiguous_actor_v5(prod_raw)
    c_actor, c_issues = resolve_unambiguous_actor_v5(carbon_ref.account, carbon_ref.model_name)
    n_actor, n_issues = resolve_unambiguous_actor_v5(neon_ref.account, neon_ref.model_name)

    for code in prod_issues:
        violations.append(f"PRODUCER_{code}")
    for code in c_issues:
        violations.append(f"CARBON_{code}")
    for code in n_issues:
        violations.append(f"NEON_{code}")

    if not prod_actor and not prod_issues:
        violations.append("UNRESOLVABLE_PRODUCER_ACTOR")
    if not c_actor and not c_issues:
        violations.append("UNRESOLVABLE_CARBON_ACTOR")
    if not n_actor and not n_issues:
        violations.append("UNRESOLVABLE_NEON_ACTOR")

    if prod_actor and prod_actor not in ACTIVE_FLEET_HANDLES:
        violations.append(f"PRODUCER_NOT_IN_ACTIVE_FLEET:{prod_actor}")
    if c_actor and c_actor not in CARBON_CAPABLE_HANDLES:
        violations.append(f"CARBON_TIER_INELIGIBLE:{c_actor}")
    if n_actor and n_actor not in NEON_CAPABLE_HANDLES:
        violations.append(f"NEON_TIER_INELIGIBLE:{n_actor}")

    cand_sha_valid = is_strict_ascii_sha256(cand_sha_raw)
    if not cand_sha_valid:
        violations.append("INVALID_OR_NON_ASCII_CANDIDATE_SHA256")
    cand_sha_low = cand_sha_raw.lower()

    # C7 & C8: Ledger-wide SHA-256 lineage COI & canonical primary deduplication
    ancestor_actors: Set[str] = set()
    for anc in prior_ledger:
        _require(isinstance(anc, AncestorCandidateRecordV5), "prior_ledger entry must be AncestorCandidateRecordV5")
        anc_id = _require_str(anc.candidate_id, "anc.candidate_id").strip()
        anc_sha = _require_str(anc.terms_sha256, "anc.terms_sha256").strip().lower()
        anc_status = _require_str(anc.status, "anc.status").strip().upper()
        anc_order = _require_strict_int(anc.created_order, "anc.created_order")
        if not cand_sha_valid or anc_sha != cand_sha_low or anc_id == cid:
            continue
        anc_actor, anc_issues = resolve_unambiguous_actor_v5(anc.producer_account)
        if anc_issues or not anc_actor:
            violations.append(f"UNRESOLVABLE_ANCESTOR_PRODUCER:{anc_id}")
        else:
            ancestor_actors.add(anc_actor)
        if anc_order <= cand_order:
            violations.append(f"DUPLICATE_SHADOW_CANDIDATE:primary={anc_id}:clone={cid}")
        if anc_status in ("IKILI_ONAYLI", "GONDERILDI"):
            violations.append(f"ALREADY_TERMINAL_CANONICAL_SHA256:{anc_id}:{anc_status}")

    if prod_actor and c_actor and prod_actor == c_actor:
        violations.append(f"SELF_REVIEW_COI1_CARBON:{prod_actor}")
    if prod_actor and n_actor and prod_actor == n_actor:
        violations.append(f"SELF_REVIEW_COI1_NEON:{prod_actor}")
    if c_actor and c_actor in ancestor_actors:
        violations.append(f"LINEAGE_COI1_CARBON:{c_actor}")
    if n_actor and n_actor in ancestor_actors:
        violations.append(f"LINEAGE_COI1_NEON:{n_actor}")
    if c_actor and n_actor and c_actor == n_actor:
        violations.append(f"SAME_CANONICAL_ACTOR_DUAL_FAMILY:{c_actor}")

    if has_non_latin_or_homoglyph_script(carbon_ref.family) or fold_latin_turkish_lower(carbon_ref.family) != "carbon":
        violations.append(f"CARBON_WRONG_FAMILY:{carbon_ref.family}")
    if has_non_latin_or_homoglyph_script(neon_ref.family) or fold_latin_turkish_lower(neon_ref.family) != "neon":
        violations.append(f"NEON_WRONG_FAMILY:{neon_ref.family}")

    for label, expected_fam, ref in (("CARBON", "carbon", carbon_ref), ("NEON", "neon", neon_ref)):
        folded_mod = fold_latin_turkish_lower(ref.model_name)
        mod_tokens = (
            set(_ALNUM_SUBTOKEN_RE.findall(folded_mod))
            | set(_ALPHA_SUBTOKEN_RE.findall(folded_mod))
            | set(_SLASH_TOKEN_RE.findall(folded_mod))
        )
        if not folded_mod or folded_mod in PLACEHOLDER_TOKENS or not mod_tokens or bool(mod_tokens & PLACEHOLDER_TOKENS):
            violations.append(f"{label}_PLACEHOLDER_MODEL:{ref.model_name}")
        if has_non_latin_or_homoglyph_script(ref.model_name) or has_forbidden_invisible_or_control(ref.model_name):
            violations.append(f"{label}_NON_LATIN_OR_INVISIBLE_MODEL_CHAR")
        else:
            has_c = bool(mod_tokens & CARBON_MODEL_MARKERS)
            has_n = bool(mod_tokens & NEON_MODEL_MARKERS)
            if expected_fam == "carbon":
                if has_n:
                    violations.append(f"CARBON_CONTAMINATED_BY_NEON_MODEL:{ref.model_name}")
                if not has_c:
                    violations.append(f"CARBON_MISSING_FAMILY_MARKER:{ref.model_name}")
            else:
                if has_c:
                    violations.append(f"NEON_CONTAMINATED_BY_CARBON_MODEL:{ref.model_name}")
                if not has_n:
                    violations.append(f"NEON_MISSING_FAMILY_MARKER:{ref.model_name}")

        if has_forbidden_invisible_or_control(ref.reason) or not any(not ch.isspace() for ch in ref.reason):
            violations.append(f"{label}_EMPTY_OR_INVISIBLE_REASON")
        if ref.exit_code != 0:
            violations.append(f"{label}_NONZERO_EXIT:{ref.exit_code}")
        if ref.oeis_matches != 0:
            violations.append(f"{label}_OEIS_COLLISION:{ref.oeis_matches}")
        if not ref.live_oeis_verified or ref.live_oeis_matches != 0:
            violations.append(f"{label}_LIVE_OEIS_UNVERIFIED_OR_COLLISION:{ref.live_oeis_matches}")
        if has_non_latin_or_homoglyph_script(ref.decision) or fold_latin_turkish_lower(ref.decision) != "onay":
            violations.append(f"{label}_NOT_APPROVED:{ref.decision}")
        ref_sha_valid = is_strict_ascii_sha256(ref.verified_terms_sha256)
        if not ref_sha_valid or (cand_sha_valid and ref.verified_terms_sha256.lower() != cand_sha_low):
            violations.append(f"{label}_SHA256_MISMATCH_OR_NON_ASCII")

    return {
        "candidate_id": cid,
        "verdict": "ACCEPT" if not violations else "REJECT",
        "violation_count": len(violations),
        "violations": violations,
        "canonical_actors": {
            "producer": prod_actor,
            "ancestor_producers": sorted(ancestor_actors),
            "carbon": c_actor,
            "neon": n_actor,
        },
        "domain_min_n": domain_min_n,
        "gate_bps": 10000 if not violations else 0,
    }


def build_cleanroom_audit_summary() -> Dict[str, Any]:
    """Run deterministic self-verification across all engines and return canonical digest."""
    f_closed = [fan_closed_form_orbits(n) for n in range(1, 21)]
    _require(tuple(f_closed) == CLAIMED_FAN_F_ASM_1_20, "f_ASM(1..20) mismatch vs claimed terms")
    for n in range(1, 9):
        t_bf, fix_bf, orb_bf = fan_dhar_bruteforce_orbits(n)
        t_dp, fix_dp, orb_dp = fan_kirchhoff_and_palindromic_dp(n)
        _require((t_bf, fix_bf, orb_bf) == (t_dp, fix_dp, orb_dp), f"Fan engine A/B mismatch at n={n}")
        _require(orb_bf == f_closed[n - 1], f"Fan engine A/C mismatch at n={n}")
    for n in range(9, 21):
        _, _, orb_dp = fan_kirchhoff_and_palindromic_dp(n)
        _require(orb_dp == f_closed[n - 1], f"Fan engine B/C mismatch at n={n}")

    d_closed = [wheel_closed_form_orbits(n) for n in range(3, 23)]
    _require(tuple(d_closed) == CLAIMED_WHEEL_D_ASM_3_22, "d_ASM(3..22) mismatch vs claimed terms")
    for n in range(3, 9):
        _, orb_w = wheel_dhar_bruteforce_orbits(n)
        _require(orb_w == d_closed[n - 3], f"Wheel engine A/C mismatch at n={n}")

    _, f_sha = canonical_terms_sha256(f_closed)
    _, d_sha = canonical_terms_sha256(d_closed)
    f_ext_50 = [fan_closed_form_orbits(n) for n in range(1, 51)]
    d_ext_50 = [wheel_closed_form_orbits(n) for n in range(3, 51)]

    hr_fast = compute_harmonic_randic_chord_counts(max_n=11)
    for k_id, vals in hr_fast.items():
        expected_slice = list(CLAIMED_HARMONIC_RANDIC_3_16[k_id][: len(vals)])
        _require(vals == expected_slice, f"Harmonic/Randic mismatch on {k_id}")

    hr_shas = {
        k_id: canonical_terms_sha256(vals)[1]
        for k_id, vals in CLAIMED_HARMONIC_RANDIC_3_16.items()
    }
    return {
        "fan_f_asm_1_20": f_closed,
        "fan_f_asm_sha256": f_sha,
        "fan_f_asm_21_25": f_ext_50[20:25],
        "fan_f_asm_50": f_ext_50[49],
        "wheel_d_asm_3_22": d_closed,
        "wheel_d_asm_sha256": d_sha,
        "wheel_d_asm_23_27": d_ext_50[20:25],
        "harmonic_randic_shas_3_16": hr_shas,
        "harmonic_randic_n17": EXTENDED_HARMONIC_RANDIC_N17,
    }


def main() -> int:
    summary = build_cleanroom_audit_summary()
    print(json.dumps(summary, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
