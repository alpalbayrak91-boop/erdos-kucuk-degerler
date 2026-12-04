"""Stdlib-only verifier for STRAT-031983D9F1:
- Exact Polya/Otter generating-function enumerator for c in {7, 8, 9} up to n <= 75.
- SHA-256 & witness graph6 verification for data/mod4_c89_n26_cpsat_tabu_and_polya.json.
- Structural & AST syntax verification for notebooks/colab_mod4_c89_n26_cpsat_tabu_search.ipynb.
"""
from __future__ import annotations

import ast
import hashlib
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_JSON = REPO_ROOT / "data" / "mod4_c89_n26_cpsat_tabu_and_polya.json"
DEFAULT_NOTEBOOK = REPO_ROOT / "notebooks" / "colab_mod4_c89_n26_cpsat_tabu_search.ipynb"

KNOWN_9_LOBES: List[Tuple[str, str]] = [
    ("K3", "Bw"),
    ("H7", "FCZTO"),
    ("H7p", "FCptO"),
    ("G10", "IK?G`LIb?"),
    ("H12", "K???hKwQCWWA"),
    ("H12p", "K??GhGpQCOwO"),
    ("H17", "P????CDAGQAOG`KAG_CG@oC?"),
    ("H17p", "P?????BAGYAOG`KCG_CG@oO?"),
    ("H17pp", "P?????@AgYAOG`KGG_CG@oO?"),
]


def decode_graph6(s: str) -> Tuple[int, List[List[int]]]:
    data = [ord(c) - 63 for c in s.strip()]
    n, pos = (data[0], 1) if data[0] < 63 else ((data[1] << 12) | (data[2] << 6) | data[3], 4)
    bits = [(v >> sh) & 1 for v in data[pos:] for sh in range(5, -1, -1)]
    adj: List[List[int]] = [[] for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i].append(j)
                adj[j].append(i)
            idx += 1
    return n, adj


def is_2_connected(n: int, adj: List[List[int]]) -> bool:
    if n < 3:
        return False
    for skip in range(n):
        start = 1 if skip == 0 else 0
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v != skip and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n - 1:
            return False
    return True


def has_0mod4_cycle(n: int, adj: List[List[int]]) -> bool:
    for start in range(n):
        stack: List[Tuple[int, List[int], int]] = [(start, [start], 1 << start)]
        while stack:
            u, path, mask = stack.pop()
            plen = len(path)
            for v in adj[u]:
                if v == start and plen >= 4 and plen % 4 == 0:
                    return True
                if v > start and not (mask & (1 << v)):
                    stack.append((v, path + [v], mask | (1 << v)))
    return False


def all_automorphisms_stdlib(n: int, adj: List[List[int]]) -> List[List[int]]:
    adj_sets = [set(a) for a in adj]
    colors = [len(a) for a in adj]
    for _ in range(n):
        sigs = [(colors[u], tuple(sorted(colors[v] for v in adj[u]))) for u in range(n)]
        uniq = {sig: i for i, sig in enumerate(sorted(set(sigs)))}
        new_colors = [uniq[s] for s in sigs]
        if new_colors == colors:
            break
        colors = new_colors
    by_color: Dict[int, List[int]] = {}
    for u, c in enumerate(colors):
        by_color.setdefault(c, []).append(u)
    order = sorted(range(n), key=lambda u: (len(by_color[colors[u]]), colors[u], u))
    pos_in_order = {u: idx for idx, u in enumerate(order)}
    mapping = [-1] * n
    used = [False] * n
    auts: List[List[int]] = []

    def backtrack(idx: int) -> None:
        if idx == n:
            auts.append(list(mapping))
            return
        u = order[idx]
        c = colors[u]
        prev_nbrs = [v for v in adj[u] if pos_in_order[v] < idx]
        for cand in by_color[c]:
            if used[cand]:
                continue
            if all(mapping[v] in adj_sets[cand] for v in prev_nbrs):
                mapping[u] = cand
                used[cand] = True
                backtrack(idx + 1)
                used[cand] = False
                mapping[u] = -1

    backtrack(0)
    return auts


def cycle_type(perm: Sequence[int], domain: List[int]) -> Tuple[int, ...]:
    visited: Set[int] = set()
    lens: List[int] = []
    for x in domain:
        if x in visited:
            continue
        cur = x
        length = 0
        while cur not in visited:
            visited.add(cur)
            cur = perm[cur]
            length += 1
        lens.append(length)
    lens.sort()
    return tuple(lens)


def poly_mul(a: List[Fraction], b: List[Fraction], max_deg: int) -> List[Fraction]:
    res = [Fraction(0)] * (max_deg + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j in range(min(len(b), max_deg + 1 - i)):
            if b[j] != 0:
                res[i + j] += ai * b[j]
    return res


def series_2d_mul(A: Dict[int, List[Fraction]], B: Dict[int, List[Fraction]], max_n: int, max_y: int = 2) -> Dict[int, List[Fraction]]:
    out = {y: [Fraction(0)] * (max_n + 1) for y in range(max_y + 1)}
    for y1 in range(max_y + 1):
        for y2 in range(max_y + 1 - y1):
            prod = poly_mul(A[y1], B[y2], max_n)
            for i in range(max_n + 1):
                out[y1 + y2][i] += prod[i]
    return out


def series_2d_sub_power(F: Dict[int, List[Fraction]], k: int, max_n: int, max_y: int = 2) -> Dict[int, List[Fraction]]:
    out = {y: [Fraction(0)] * (max_n + 1) for y in range(max_y + 1)}
    for y in range(max_y + 1):
        if y * k > max_y:
            continue
        for i in range(max_n // k + 1):
            out[y * k][i * k] = F[y][i]
    return out


def eval_cycle_index(ci: Dict[Tuple[int, ...], int], order: int, F1: Dict[int, List[Fraction]], max_n: int, max_y: int = 2) -> Dict[int, List[Fraction]]:
    subs = {k: series_2d_sub_power(F1, k, max_n, max_y) for k in range(1, 6)}
    total = {y: [Fraction(0)] * (max_n + 1) for y in range(max_y + 1)}
    for ctype, mult in ci.items():
        term = {y: [Fraction(0)] * (max_n + 1) for y in range(max_y + 1)}
        term[0][0] = Fraction(mult, order)
        for clen in ctype:
            term = series_2d_mul(term, subs[clen], max_n, max_y)
        for y in range(max_y + 1):
            for i in range(max_n + 1):
                total[y][i] += term[y][i]
    return total


def polya_otter_enumerate_stdlib(max_n: int = 75) -> Dict[str, Dict[int, int]]:
    lobe_data = []
    for name, g6 in KNOWN_9_LOBES:
        n, adj = decode_graph6(g6)
        e = sum(len(a) for a in adj) // 2
        c_val = 10 * n - 7 * e
        deg2 = [u for u in range(n) if len(adj[u]) == 2]
        auts = all_automorphisms_stdlib(n, adj)
        ci_full = Counter(cycle_type(a, deg2) for a in auts)
        orbits: List[Set[int]] = []
        seen: Set[int] = set()
        for v in deg2:
            if v in seen:
                continue
            orb = {a[v] for a in auts}
            orbits.append(orb)
            seen |= orb
        stabs = []
        for orb in orbits:
            rep = min(orb)
            rem = [u for u in deg2 if u != rep]
            stab = [a for a in auts if a[rep] == rep]
            stabs.append({"stab_order": len(stab), "ci": dict(Counter(cycle_type(a, rem) for a in stab))})
        lobe_data.append({"n": n, "c": c_val, "aut_order": len(auts), "ci_full": dict(ci_full), "orbit_stabs": stabs})

    R = {y: [Fraction(0)] * (max_n + 1) for y in range(3)}
    for _ in range(max_n // 3 + 2):
        F1 = {y: list(R[y]) for y in range(3)}
        F1[0][0] += 1
        new_R = {y: [Fraction(0)] * (max_n + 1) for y in range(3)}
        for ld in lobe_data:
            dn, dy = ld["n"], ld["c"] - 7
            for st in ld["orbit_stabs"]:
                zv = eval_cycle_index(st["ci"], st["stab_order"], F1, max_n - dn, 2 - dy)
                for y in range(2 - dy + 1):
                    for i in range(max_n - dn + 1):
                        new_R[y + dy][i + dn] += zv[y][i]
        if new_R == R:
            break
        R = new_R

    F1 = {y: list(R[y]) for y in range(3)}
    F1[0][0] += 1
    V = {y: [Fraction(0)] * (max_n + 1) for y in range(3)}
    for ld in lobe_data:
        dn, dy = ld["n"], ld["c"] - 7
        zv = eval_cycle_index(ld["ci_full"], ld["aut_order"], F1, max_n - dn, 2 - dy)
        for y in range(2 - dy + 1):
            for i in range(max_n - dn + 1):
                V[y + dy][i + dn] += zv[y][i]

    R2 = series_2d_mul(R, R, max_n, 2)
    R_sq = series_2d_sub_power(R, 2, max_n, 2)
    U: Dict[str, Dict[int, int]] = {"c7": {}, "c8": {}, "c9": {}}
    for dy, key in [(0, "c7"), (1, "c8"), (2, "c9")]:
        for n in range(1, max_n + 1):
            val = V[dy][n] - (R2[dy][n] - R_sq[dy][n]) / 2
            assert val.denominator == 1
            ival = int(val.numerator)
            if ival > 0 or (key == "c8" and n == 5):
                U[key][n] = ival
    return U


def verify_all(json_path: Path = DEFAULT_JSON, nb_path: Path = DEFAULT_NOTEBOOK) -> Dict[str, object]:
    env = json.loads(json_path.read_text(encoding="utf-8"))
    payload = env["payload"]
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    sha_ok = hashlib.sha256(canon).hexdigest() == env["payload_sha256"]

    recomputed = polya_otter_enumerate_stdlib(max_n=75)
    stored = {k: {int(n): v for n, v in d.items()} for k, d in payload["polya_otter_exact_counts_n_le_75"].items()}
    polya_ok = recomputed == stored

    witnesses_ok = True
    for r in payload["cpsat_search_runs"]:
        if r.get("witness_g6"):
            n, adj = decode_graph6(r["witness_g6"])
            if n != r["n"] or not is_2_connected(n, adj) or has_0mod4_cycle(n, adj):
                witnesses_ok = False
    for r in payload["tabu_search_runs"]:
        if r.get("witness_found") and r.get("best_g6"):
            n, adj = decode_graph6(r["best_g6"])
            if n != r["n"] or not is_2_connected(n, adj) or has_0mod4_cycle(n, adj):
                witnesses_ok = False

    nb = json.loads(nb_path.read_text(encoding="utf-8"))
    code_cells = [c for c in nb["cells"] if c.get("cell_type") == "code"]
    for cell in code_cells:
        ast.parse("".join(cell["source"]))
    nb_ok = nb.get("nbformat") == 4 and len(code_cells) >= 4

    return {
        "verified": sha_ok and polya_ok and witnesses_ok and nb_ok,
        "sha_ok": sha_ok,
        "polya_ok": polya_ok,
        "witnesses_ok": witnesses_ok,
        "notebook_ok": nb_ok,
        "c7_n70": recomputed["c7"][70],
        "c8_n75": recomputed["c8"][75],
        "c9_n73": recomputed["c9"][73],
    }


if __name__ == "__main__":
    print(json.dumps(verify_all(), indent=2))
