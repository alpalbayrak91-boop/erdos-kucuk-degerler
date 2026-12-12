#!/usr/bin/env python3
"""Dual-Algorithm Independent Verifier for AlpLab Dalga-2 External Contributions (2026-12-12)."""
from __future__ import annotations

import ast
from collections import deque
import hashlib
import itertools
import json
import pathlib
import re
import subprocess
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


FC_UPSTREAM = pathlib.Path("~/workspace/matematik-hatti/fc-upstream")
PR_MAP_PATH = pathlib.Path("~/dunyalab/veri/lean_hatti/acik_pr_haritasi.json")
OEIS_STRIPPED_PATH = pathlib.Path("~/dunyalab/veri/ham/oeis/stripped_2026-01.txt")
FORMAL_DIR = pathlib.Path("~/workspace/agent-hub/projects/formal")

LEAN_COMP1 = FORMAL_DIR / "FcZeroPrSolvedClosure_20261212.lean"
PATCH_COMP1 = FORMAL_DIR / "FcZeroPrSolvedClosure_20261212.patch"
LEAN_COMP2 = FORMAL_DIR / "YfOeisZeroPrNeighborAudit_20261212.lean"
SELF_PATH = FORMAL_DIR / "fc_zeropr_and_oeis_audit_20261212.py"

FORBIDDEN_LEAN_RE = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|sorryAx|ofReduceBool|skipKernelTC|proofAsSorry)\b"
)


def strip_lean_comments(src: str) -> str:
    out: List[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth == 0 and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth += 1
            i += 2
            continue
        if depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(ch)
        i += 1
    return "".join(out)


def sha256_file(path: pathlib.Path) -> Tuple[int, str]:
    raw = path.read_bytes()
    return len(raw), hashlib.sha256(raw).hexdigest()


def build_catlin_adj(k: int) -> List[int]:
    n = 2 * k - 1
    adj = [0] * n
    for u in range(n):
        cu = u % 5
        for v in range(u + 1, n):
            cv = v % 5
            if cu == cv or (cu + 1) % 5 == cv or (cv + 1) % 5 == cu:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    return adj


def verify_component1_algo_a() -> Dict[str, object]:
    checked_ks: List[int] = []
    for k in range(7, 21):
        n = 2 * k - 1
        adj = build_catlin_adj(k)
        for u, v, w in itertools.combinations(range(n), 3):
            has_edge = ((adj[u] >> v) & 1) or ((adj[u] >> w) & 1) or ((adj[v] >> w) & 1)
            require(bool(has_edge), f"Independent triple ({u},{v},{w}) in catlinGraph({k})")
        s = [((2 * k - 1) + 4 - i) // 5 for i in range(5)]
        require(sum(s) == n, f"Class sum mismatch at k={k}")
        feasible_count = 0
        for c in itertools.product(*(range(si + 1) for si in s)):
            if sum(c) != k:
                continue
            r = [s[i] - c[i] for i in range(5)]
            e = [c[i] * c[(i + 2) % 5] for i in range(5)]
            for y0 in range(min(e[0], r[4], r[3]) + 1):
                if e[0] - y0 > r[1]:
                    continue
                for y1 in range(min(e[1], r[0], r[4]) + 1):
                    if e[1] - y1 > r[2]:
                        continue
                    for y2 in range(min(e[2], r[1], r[0]) + 1):
                        if e[2] - y2 > r[3]:
                            continue
                        for y3 in range(min(e[3], r[2], r[1]) + 1):
                            if e[3] - y3 > r[4]:
                                continue
                            for y4 in range(min(e[4], r[3], r[2]) + 1):
                                if e[4] - y4 > r[0]:
                                    continue
                                y = [y0, y1, y2, y3, y4]
                                x = [e[i] - y[i] for i in range(5)]
                                if all(x[(j - 1) % 5] + y[(j + 1) % 5] + y[(j + 2) % 5] <= r[j] for j in range(5)):
                                    feasible_count += 1
        require(feasible_count == 0, f"Feasible subdivision budget found at k={k}")
        checked_ks.append(k)
    return {"algo_1a_checked_k": checked_ks, "feasible_subdivision_budgets": 0}


def edmonds_karp_unit_vertex_cap(
    n: int, adj: List[int], branch_set: Sequence[int], pairs: Sequence[Tuple[int, int]]
) -> int:
    bset = set(branch_set)
    src = 2 * n
    snk = 2 * n + 1
    total_nodes = 2 * n + 2
    cap: Dict[int, Dict[int, int]] = {i: {} for i in range(total_nodes)}

    def add_edge(u: int, v: int, c: int) -> None:
        cap[u][v] = cap[u].get(v, 0) + c
        cap[v].setdefault(u, 0)

    for v in range(n):
        if v not in bset:
            add_edge(2 * v, 2 * v + 1, 1)
            for w in range(n):
                if w not in bset and ((adj[v] >> w) & 1):
                    add_edge(2 * v + 1, 2 * w, 1)
    starts = {u for u, _ in pairs}
    ends = {w for _, w in pairs}
    for u in starts:
        for v in range(n):
            if v not in bset and ((adj[u] >> v) & 1):
                add_edge(src, 2 * v, len(pairs))
    for w in ends:
        for v in range(n):
            if v not in bset and ((adj[v] >> w) & 1):
                add_edge(2 * v + 1, snk, len(pairs))

    flow = 0
    while True:
        parent = [-1] * total_nodes
        parent[src] = src
        q = deque([src])
        while q and parent[snk] == -1:
            u = q.popleft()
            for v, rem in cap[u].items():
                if rem > 0 and parent[v] == -1:
                    parent[v] = u
                    q.append(v)
        if parent[snk] == -1:
            break
        aug = 10**9
        cur = snk
        while cur != src:
            prev = parent[cur]
            if cap[prev][cur] < aug:
                aug = cap[prev][cur]
            cur = prev
        cur = snk
        while cur != src:
            prev = parent[cur]
            cap[prev][cur] -= aug
            cap[cur][prev] += aug
            cur = prev
        flow += aug
    return flow


def verify_component1_algo_b() -> Dict[str, object]:
    adj7 = build_catlin_adj(7)
    tested_7 = 0
    for bverts in itertools.combinations(range(13), 7):
        tested_7 += 1
        by_cls = [[v for v in bverts if v % 5 == i] for i in range(5)]
        blocked = False
        for i in range(5):
            j = (i + 2) % 5
            missing_ij = [(u, w) for u in by_cls[i] for w in by_cls[j]]
            if missing_ij:
                mf = edmonds_karp_unit_vertex_cap(13, adj7, bverts, missing_ij)
                if mf < len(missing_ij):
                    blocked = True
                    break
        if not blocked:
            r = [((13 + 4 - i) // 5) - len(by_cls[i]) for i in range(5)]
            e = [len(by_cls[i]) * len(by_cls[(i + 2) % 5]) for i in range(5)]
            l_vec = [max(0, e[i] - r[(i + 1) % 5]) for i in range(5)]
            if sum(e) + sum(l_vec) > 6 or any(l_vec[(j + 1) % 5] + l_vec[(j + 2) % 5] > r[j] for j in range(5)):
                blocked = True
        require(blocked, f"Unblocked 7-branch set in catlinGraph(7): {bverts}")
    require(tested_7 == 1716, f"Expected 1716 7-subsets, got {tested_7}")

    for k in range(17, 121):
        m_cap = (2 * k + 3) // 5
        lb = m_cap * (k - 2 * m_cap)
        require(lb >= k, f"Quadratic bound M*(k-2M) < k at k={k}: {lb} < {k}")
    return {"algo_1b_k7_all_subsets_checked": tested_7, "quadratic_regime_checked": "17..120"}


def load_local_oeis(target_ids: Sequence[str]) -> Dict[str, List[int]]:
    wanted = set(target_ids)
    out: Dict[str, List[int]] = {}
    with OEIS_STRIPPED_PATH.open("r", encoding="utf-8", errors="ignore") as fh:
        for line in fh:
            if line.startswith("A") and line[:7] in wanted:
                parts = [p.strip() for p in line[8:].strip().strip(",").split(",") if p.strip()]
                out[line[:7]] = [int(x) for x in parts[:30] if re.fullmatch(r"-?\d+", x)]
    require(set(out.keys()) == wanted, f"Missing OEIS IDs: {wanted - set(out.keys())}")
    return out


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def is_prime_miller_rabin_det64(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                comp = False
                break
        if comp:
            return False
    return True


def verify_pr8626_oeis92243() -> Dict[str, int]:
    limit = 3700000
    sieve_a = bytearray(b"\x01") * (limit + 1)
    sieve_a[0:2] = b"\x00\x00"
    for i in range(2, int(limit**0.5) + 1):
        if sieve_a[i]:
            sieve_a[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    primes_a = [i for i, v in enumerate(sieve_a) if v]

    half = limit // 2 + 1
    sieve_b = bytearray(b"\x01") * half
    sieve_b[0] = 0
    for i in range(1, int(limit**0.5) // 2 + 1):
        if sieve_b[i]:
            p = 2 * i + 1
            start = (p * p) // 2
            sieve_b[start:half:p] = b"\x00" * ((half - 1 - start) // p + 1)
    primes_b = [2] + [2 * i + 1 for i in range(1, half) if sieve_b[i]]

    require(primes_a[:261155] == primes_b[:261155], "Prime list mismatch between sieves A and B")
    n = 261150
    p_n = primes_a[n]
    p_prev = primes_a[n - 1]
    p_next = primes_a[n + 1]
    require(p_n == 3666581, f"Expected p_261150 = 3666581, got {p_n}")
    return {"witness_n": n, "p_n": p_n, "gap_prev": p_n - p_prev, "gap_next": p_next - p_n}


def verify_component2_neighbors() -> Dict[str, object]:
    oeis_db = load_local_oeis(["A087455", "A087571", "A091591"])

    a87455_rec = [1, 1]
    for i in range(2, 30):
        a87455_rec.append(2 * a87455_rec[i - 1] - 3 * a87455_rec[i - 2])
    num = [1, -1] + [0] * 28
    den = [1, -2, 3] + [0] * 27
    a87455_gf = [0] * 30
    for i in range(30):
        acc = num[i]
        for j in range(1, i + 1):
            acc -= den[j] * a87455_gf[i - j]
        a87455_gf[i] = acc
    require(a87455_rec == a87455_gf, "A087455 Algo A vs Algo B mismatch")
    ref_87455 = oeis_db["A087455"][:24]
    require(a87455_rec[: len(ref_87455)] == ref_87455, "A087455 local OEIS mismatch")
    require(all(x % 2 == 1 and x != 0 and len(str(abs(x))) >= 1 for x in a87455_rec), "A087455 parity fail")

    def digits10(x: int) -> List[int]:
        if x == 0:
            return []
        out_d: List[int] = []
        while x > 0:
            out_d.append(x % 10)
            x //= 10
        return out_d

    def concat_num_lean(n: int, k: int) -> int:
        flat: List[int] = []
        for i in range(k + 1):
            sub = max(0, n - i)
            flat.extend(reversed(digits10(sub)))
        acc = 0
        for d in flat:
            acc = acc * 10 + d
        return acc

    def a87571_algo_a(n: int) -> int:
        for k in range(n):
            cand = concat_num_lean(n, k)
            if is_prime_trial(cand):
                return cand
        return 0

    def a87571_algo_b(n: int) -> int:
        for k in range(n):
            cand = int("".join(str(n - i) for i in range(k + 1)))
            if is_prime_miller_rabin_det64(cand):
                return cand
        return 0

    vals_a = [a87571_algo_a(n) for n in range(1, 25)]
    vals_b = [a87571_algo_b(n) for n in range(1, 25)]
    require(vals_a == vals_b, "A087571 Algo A vs Algo B mismatch")
    ref_87571 = oeis_db["A087571"][:24]
    require(vals_a[: len(ref_87571)] == ref_87571, "A087571 local OEIS mismatch")
    for n in range(1, 50):
        require(concat_num_lean(n, n) == concat_num_lean(n, n - 1), f"Expected Nat-sub collapse at n={n}")
    require(a87571_algo_a(4) == 43 and a87571_algo_a(10) == 109 and a87571_algo_a(22) == 2221, "A087571 witnesses")

    max_n = 150
    a91591_a = [
        sum(
            1
            for p in range(n * n + 1, (n + 1) * (n + 1))
            if p + 2 < (n + 1) * (n + 1) and is_prime_trial(p) and is_prime_trial(p + 2)
        )
        for n in range(max_n + 1)
    ]
    top = (max_n + 1) ** 2 + 5
    sv = bytearray(b"\x01") * (top + 1)
    sv[0:2] = b"\x00\x00"
    for i in range(2, int(top**0.5) + 1):
        if sv[i]:
            sv[i * i : top + 1 : i] = b"\x00" * ((top - i * i) // i + 1)
    twin_pref = [0] * (top + 1)
    running = 0
    for x in range(1, top - 1):
        if sv[x] and sv[x + 2]:
            running += 1
        twin_pref[x] = running
    a91591_b = [
        0 if n == 0 else max(0, twin_pref[(n + 1) * (n + 1) - 3] - twin_pref[n * n])
        for n in range(max_n + 1)
    ]
    require(a91591_a == a91591_b, "A091591 Algo A vs Algo B mismatch")
    ref_91591 = oeis_db["A091591"][:24]
    require(a91591_a[3 : 3 + len(ref_91591)] == ref_91591, "A091591 offset_a=3 local OEIS mismatch")
    zeros = [n for n, val in enumerate(a91591_a) if val == 0]
    require(zeros == [0, 1, 9, 19, 26, 27, 30, 34, 39, 49, 53, 77, 122], f"Unexpected zeros: {zeros}")
    require(a91591_a[122] == 0 and a91591_a[123] == 5, "A091591 sharp threshold 122 fail")

    return {
        "A087455_first10": a87455_rec[:10],
        "A087571_first10": vals_a[:10],
        "A091591_0_to_10": a91591_a[:11],
        "A091591_zeros_upto_150": zeros,
        "A091591_a122_a123": [a91591_a[122], a91591_a[123]],
    }


def verify_hygiene_and_noncollision() -> Dict[str, object]:
    pr_data = json.loads(PR_MAP_PATH.read_text(encoding="utf-8"))
    file_prs: Dict[str, List[int]] = pr_data["dosya"]
    targets = [
        "FormalConjectures/Wikipedia/HajosConjecture.lean",
        "FormalConjectures/OEIS/87455.lean",
        "FormalConjectures/OEIS/87571.lean",
        "FormalConjectures/OEIS/91591.lean",
    ]
    for rel in targets:
        prs = file_prs.get(rel, [])
        require(len(prs) == 0, f"Open PR collision on {rel}: {prs}")

    git_st = subprocess.run(
        ["git", "-C", str(FC_UPSTREAM), "status", "--porcelain", "--untracked-files=no"],
        capture_output=True,
        text=True,
        check=True,
    )
    require(git_st.stdout.strip() == "", f"Dirty tracked files in fc-upstream: {git_st.stdout}")

    if PATCH_COMP1.is_file():
        ap = subprocess.run(
            ["git", "-C", str(FC_UPSTREAM), "apply", "--check", str(PATCH_COMP1)],
            capture_output=True,
            text=True,
        )
        require(ap.returncode == 0, f"git apply --check failed: {ap.stderr}")

    digests: Dict[str, Dict[str, object]] = {}
    for path in (LEAN_COMP1, PATCH_COMP1, LEAN_COMP2, SELF_PATH):
        if not path.is_file():
            continue
        raw = path.read_bytes()
        require(36 not in raw, f"ASCII-36 byte detected in {path}")
        text = raw.decode("utf-8")
        if path.suffix == ".py":
            tree = ast.parse(text)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            require(len(assert_nodes) == 0, f"ast.Assert detected in {path}")
        elif path.suffix == ".lean":
            nc = strip_lean_comments(text)
            m = FORBIDDEN_LEAN_RE.search(nc)
            require(m is None, f"Forbidden Lean token {m.group(0) if m else ''} in {path}")
        sz, h = sha256_file(path)
        digests[path.name] = {"bytes": sz, "sha256": h, "chr36": 0}
    return {"pr_map_utc": pr_data.get("olcum_utc"), "open_prs_total": pr_data.get("acik_pr"), "files": digests}


def main() -> int:
    c1a = verify_component1_algo_a()
    c1b = verify_component1_algo_b()
    pr8626 = verify_pr8626_oeis92243()
    c2 = verify_component2_neighbors()
    hyg = verify_hygiene_and_noncollision()
    report = {
        "status": "ALL_CHECKS_PASSED",
        "python_optimized_flag": not __debug__,
        "component1_algo_a": c1a,
        "component1_algo_b": c1b,
        "pr8626_oeis92243": pr8626,
        "component2_neighbors": c2,
        "hygiene_and_digests": hyg,
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
