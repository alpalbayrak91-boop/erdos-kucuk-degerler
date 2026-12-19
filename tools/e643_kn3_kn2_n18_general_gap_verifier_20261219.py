"""Erdos Problem #643 (t = 3) Multi-Gap k = n-4, n-3, n-2 Clean-Room Verifier & COI=0 Audit.

Package: FLEX-202612132345-BE37A3 (KONU-4-MATEMATIK-KESIF)
Account: faruki985310@gmail.com (Model: Carbon) | Date: 2026-12-19 UTC | Cost: 0.0000 USD
Hygiene: Stdlib-only, ast.Assert == 0, chr(36) == 0.
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
from pathlib import Path
import sys
import time


def star_matching_base(n: int) -> int:
    return ((n - 1) * (n - 2)) // 2 + (n - 1) // 3


def is_valid_643_family(triples: list[tuple[int, int, int]]) -> bool:
    seen: set[tuple[int, int, int]] = set()
    masks: list[int] = []
    for t in triples:
        st = tuple(sorted(t))
        if len(set(st)) != 3 or st in seen:
            return False
        seen.add(st)
        masks.append((1 << st[0]) | (1 << st[1]) | (1 << st[2]))
    unions: dict[int, tuple[int, int]] = {}
    m = len(masks)
    for i in range(m):
        mi = masks[i]
        for j in range(i + 1, m):
            mj = masks[j]
            if (mi & mj) == 0:
                u = mi | mj
                if u in unions:
                    return False
                unions[u] = (i, j)
    return True


def build_linear_caseA_family(n: int, k: int) -> tuple[list[tuple[int, int, int]], set[tuple[int, int]]]:
    """Constructs an explicit valid ForbiddenFree family F = (Star(0) minus M) + F0
    with |M| = k and |F0| = ((n - 1) + k) // 3 for all n >= 7 and k in {n-4, n-3, n-2, n-1}."""
    v = n - 1
    target_f0 = (v + k) // 3
    blocks = [
        (7, 5, 8, "fano5"),
        (9, 6, 9, "fano5_p1"),
        (11, 7, 10, "fano5_p2"),
        (8, 5, 7, "b8_5_7"),
        (6, 4, 6, "pasch"),
        (10, 6, 8, "pasch_p2"),
        (7, 4, 5, "split_pasch"),
        (6, 3, 3, "tri3"),
        (5, 2, 1, "fan2"),
        (3, 1, 0, "single"),
        (1, 0, 0, "iso"),
    ]
    memo: dict[tuple[int, int, int], list[str] | None] = {}

    def find_decomp(rem_v: int, rem_m: int, need_t: int) -> list[str] | None:
        if need_t == 0 and rem_v >= 0 and rem_m >= 0:
            return ["iso"] * rem_v
        if rem_v <= 0 or rem_m < 0 or need_t < 0:
            return None
        state = (rem_v, rem_m, need_t)
        if state in memo:
            return memo[state]
        for bv, bt, bm, bname in blocks:
            if bt == 0:
                continue
            if bv <= rem_v and bm <= rem_m and bt <= need_t:
                sub = find_decomp(rem_v - bv, rem_m - bm, need_t - bt)
                if sub is not None:
                    memo[state] = [bname] + sub
                    return memo[state]
        memo[state] = None
        return None

    plan = find_decomp(v, k, target_f0)
    if plan is None:
        raise RuntimeError(f"No linear Case-A block plan for n={n}, k={k}, target={target_f0}")

    cur = 1
    offstar: list[tuple[int, int, int]] = []
    missing: set[tuple[int, int]] = set()

    def add_m(a: int, b: int) -> None:
        missing.add((min(a, b), max(a, b)))

    for bname in plan:
        if bname in ("fano5", "fano5_p1", "fano5_p2"):
            extra = 0 if bname == "fano5" else (1 if bname == "fano5_p1" else 2)
            p = list(range(cur, cur + 7 + 2 * extra))
            cur += 7 + 2 * extra
            offstar.extend([
                (p[0], p[1], p[2]), (p[0], p[3], p[4]), (p[0], p[5], p[6]),
                (p[1], p[3], p[5]), (p[1], p[4], p[6]),
            ])
            for a, b in (
                (p[1], p[3]), (p[1], p[4]), (p[1], p[5]), (p[1], p[6]),
                (p[3], p[4]), (p[3], p[5]), (p[4], p[6]), (p[5], p[6]),
            ):
                add_m(a, b)
            for s in range(extra):
                u1, u2 = p[7 + 2 * s], p[8 + 2 * s]
                offstar.append((p[0], u1, u2))
                add_m(u1, u2)
        elif bname == "b8_5_7":
            p = list(range(cur, cur + 8))
            cur += 8
            offstar.extend([
                (p[0], p[1], p[2]), (p[0], p[3], p[4]), (p[0], p[5], p[6]),
                (p[1], p[3], p[5]), (p[1], p[4], p[7]),
            ])
            for a, b in (
                (p[1], p[3]), (p[1], p[5]), (p[1], p[7]),
                (p[3], p[4]), (p[3], p[5]), (p[4], p[7]), (p[5], p[6]),
            ):
                add_m(a, b)
        elif bname == "pasch":
            p = list(range(cur, cur + 6))
            cur += 6
            offstar.extend([
                (p[0], p[1], p[2]),
                (p[0], p[3], p[4]),
                (p[1], p[3], p[5]),
                (p[2], p[4], p[5]),
            ])
            for a, b in ((p[1], p[2]), (p[0], p[2]), (p[0], p[1]), (p[0], p[4]), (p[0], p[3]), (p[1], p[3])):
                add_m(a, b)
        elif bname == "pasch_p2":
            p = list(range(cur, cur + 10))
            cur += 10
            offstar.extend([
                (p[0], p[1], p[2]),
                (p[0], p[3], p[4]),
                (p[1], p[3], p[5]),
                (p[2], p[4], p[5]),
                (p[0], p[6], p[7]),
                (p[1], p[8], p[9]),
            ])
            for a, b in (
                (p[1], p[2]), (p[0], p[2]), (p[0], p[1]),
                (p[0], p[4]), (p[0], p[3]), (p[1], p[3]),
                (p[6], p[7]), (p[8], p[9]),
            ):
                add_m(a, b)
        elif bname == "split_pasch":
            p = list(range(cur, cur + 7))
            cur += 7
            offstar.extend([
                (p[0], p[1], p[2]),
                (p[0], p[3], p[4]),
                (p[1], p[3], p[5]),
                (p[2], p[4], p[6]),
            ])
            for a, b in ((p[1], p[2]), (p[0], p[2]), (p[0], p[1]), (p[0], p[4]), (p[0], p[3])):
                add_m(a, b)
        elif bname == "tri3":
            p = list(range(cur, cur + 6))
            cur += 6
            offstar.extend([
                (p[0], p[1], p[3]),
                (p[1], p[2], p[4]),
                (p[2], p[0], p[5]),
            ])
            for a, b in ((p[1], p[3]), (p[2], p[4]), (p[0], p[5])):
                add_m(a, b)
        elif bname == "fan2":
            p = list(range(cur, cur + 5))
            cur += 5
            offstar.extend([(p[0], p[1], p[2]), (p[0], p[3], p[4])])
            add_m(p[1], p[2])
        elif bname == "single":
            p = list(range(cur, cur + 3))
            cur += 3
            offstar.append((p[0], p[1], p[2]))
        elif bname == "iso":
            cur += 1

    for a, b in itertools.combinations(range(1, n), 2):
        if len(missing) >= k:
            break
        if (a, b) not in missing:
            missing.add((a, b))

    star = [(0, a, b) for a, b in itertools.combinations(range(1, n), 2) if (a, b) not in missing]
    return star + offstar, missing


def canon_graph(v: int, edges: list[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
    adj = [0] * v
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    def refine(part: list[list[int]]) -> list[list[int]]:
        while True:
            ch = False
            np: list[list[int]] = []
            ms = [sum(1 << x for x in c) for c in part]
            for cell in part:
                if len(cell) == 1:
                    np.append(cell)
                    continue
                bk: dict[tuple[int, ...], list[int]] = {}
                for u in cell:
                    sig = tuple((adj[u] & cm).bit_count() for cm in ms)
                    bk.setdefault(sig, []).append(u)
                if len(bk) > 1:
                    ch = True
                for key in sorted(bk):
                    np.append(bk[key])
            part = np
            if not ch:
                break
        return part

    best: tuple[tuple[int, int], ...] | None = None

    def dfs(part: list[list[int]]) -> None:
        nonlocal best
        part = refine(part)
        for idx, cell in enumerate(part):
            if len(cell) > 1:
                seen: set[int] = set()
                for u in cell:
                    m = adj[u]
                    if m in seen:
                        continue
                    seen.add(m)
                    dfs(part[:idx] + [[u], [x for x in cell if x != u]] + part[idx + 1 :])
                return
        inv = [0] * v
        for pos, u in enumerate(c[0] for c in part):
            inv[u] = pos
        ed = tuple(sorted((min(inv[a], inv[b]), max(inv[a], inv[b])) for a, b in edges))
        if best is None or ed < best:
            best = ed

    dfs([list(range(v))])
    if best is None:
        raise RuntimeError("canon_graph failed")
    return best


def enum_g2_active(n: int, gap: int) -> list[list[tuple[int, int]]]:
    v = n - 1
    et = n - 5 + gap
    found: dict[tuple[tuple[int, int], ...], list[tuple[int, int]]] = {}
    for w in range(max(0, v - 4), min(et, v - 2) + 1):
        s = et - w
        for cc in range(s + 1):
            r = s - cc
            for ac in range(w - cc + 1):
                bc = w - cc - ac
                if ac < bc:
                    continue
                be: list[tuple[int, int]] = []
                idx = 2
                a_set = list(range(idx, idx + ac))
                idx += ac
                b_set = list(range(idx, idx + bc))
                idx += bc
                c_set = list(range(idx, idx + cc))
                idx += cc
                z_set = list(range(idx, v))
                for u in a_set:
                    be.append((0, u))
                for u in b_set:
                    be.append((1, u))
                for u in c_set:
                    be.append((0, u))
                    be.append((1, u))
                pool: list[tuple[int, int]] = [(0, 1)]
                reps = a_set[: 2 * r] + b_set[: 2 * r] + c_set[: 2 * r] + z_set[: 2 * r]
                for x, y in itertools.combinations(reps, 2):
                    pool.append((x, y))
                for ex in itertools.combinations(pool, r):
                    ae = be + list(ex)
                    cn = canon_graph(v, ae)
                    if cn not in found:
                        found[cn] = ae
    return list(found.values())


def solve_caseB_exact_mcq(n: int, m_edges: list[tuple[int, int]], lb_hint: int = 0) -> int:
    v = n - 1
    adj = [0] * v
    m_set: set[tuple[int, int]] = set()
    for a, b in m_edges:
        if a > b:
            a, b = b, a
        adj[a] |= 1 << b
        adj[b] |= 1 << a
        m_set.add((a, b))
    all_v = (1 << v) - 1
    active_p: list[tuple[int, int, int, int]] = []
    uncov: dict[tuple[int, int], int] = {}
    for u1 in range(v):
        for u2 in range(u1 + 1, v):
            uc = all_v ^ (adj[u1] | adj[u2] | (1 << u1) | (1 << u2))
            uncov[(u1, u2)] = uc
            cnt = uc.bit_count()
            if cnt <= 2:
                active_p.append((u1, u2, uc, cnt))
    triples = list(itertools.combinations(range(v), 3))
    t_masks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in triples]
    m_t = len(triples)
    opp = [((b, c) in m_set, (a, c) in m_set, (a, b) in m_set) for a, b, c in triples]

    def compat(i: int, j: int) -> bool:
        inter = t_masks[i] & t_masks[j]
        ic = inter.bit_count()
        if ic == 0:
            return True
        if ic == 1:
            w = inter.bit_length() - 1
            a1, b1, _ = triples[i]
            if opp[i][0 if w == a1 else (1 if w == b1 else 2)]:
                return True
            a2, b2, _ = triples[j]
            return opp[j][0 if w == a2 else (1 if w == b2 else 2)]
        sym = t_masks[i] ^ t_masks[j]
        u1 = (sym & -sym).bit_length() - 1
        u2 = (sym ^ (1 << u1)).bit_length() - 1
        if u1 > u2:
            u1, u2 = u2, u1
        return (uncov[(u1, u2)] & ~inter) == 0

    t_idx = {t: idx for idx, t in enumerate(triples)}
    v2: list[tuple[int, int]] = []
    seen_p: set[tuple[int, int]] = set()
    for u1, u2, uc, cnt in active_p:
        rem = [x for x in range(v) if x != u1 and x != u2 and not ((uc >> x) & 1)]
        if cnt == 2:
            a = (uc & -uc).bit_length() - 1
            b = (uc ^ (1 << a)).bit_length() - 1
            spines = [(a, b)]
        elif cnt == 1:
            a = uc.bit_length() - 1
            spines = [(min(a, b), max(a, b)) for b in rem]
        else:
            spines = list(itertools.combinations(rem, 2))
        for a, b in spines:
            i = t_idx[tuple(sorted((a, b, u1)))]
            j = t_idx[tuple(sorted((a, b, u2)))]
            if i > j:
                i, j = j, i
            if (i, j) not in seen_p:
                seen_p.add((i, j))
                v2.append((i, j))

    best = lb_hint
    forbh: set[tuple[int, int]] = set()
    for i, j in v2:
        cands = [
            k for k in range(m_t)
            if k != i and k != j
            and (min(i, k), max(i, k)) not in forbh
            and (min(j, k), max(j, k)) not in forbh
            and compat(i, k) and compat(j, k)
        ]
        if 2 + len(cands) > best:
            nc = len(cands)
            lcompat = [0] * nc
            for a in range(nc):
                ca = cands[a]
                for b in range(a + 1, nc):
                    cb = cands[b]
                    if (min(ca, cb), max(ca, cb)) not in forbh and compat(ca, cb):
                        lcompat[a] |= 1 << b
                        lcompat[b] |= 1 << a
            chosen = [t_masks[i], t_masks[j]]
            unions: set[int] = set()

            def dfs(cmask: int) -> None:
                nonlocal best
                cur = len(chosen)
                if cur > best:
                    best = cur
                if cur + cmask.bit_count() <= best:
                    return
                rem = cmask
                colors = 0
                order: list[int] = []
                col: list[int] = []
                while rem:
                    colors += 1
                    indep = rem
                    while indep:
                        lsb = indep & -indep
                        u = lsb.bit_length() - 1
                        indep ^= lsb
                        rem ^= lsb
                        indep &= ~lcompat[u]
                        order.append(u)
                        col.append(colors)
                for pos in range(len(order) - 1, -1, -1):
                    if cur + col[pos] <= best:
                        return
                    u = order[pos]
                    cmask ^= 1 << u
                    um = t_masks[cands[u]]
                    bad = False
                    new_u: list[int] = []
                    for cm in chosen:
                        if (cm & um) == 0:
                            uni = cm | um
                            if uni in unions:
                                bad = True
                                break
                            new_u.append(uni)
                    if not bad:
                        chosen.append(um)
                        for nu in new_u:
                            unions.add(nu)
                        dfs(cmask & lcompat[u])
                        for nu in new_u:
                            unions.remove(nu)
                        chosen.pop()

            dfs((1 << nc) - 1)
        forbh.add((i, j))
    return best


def resolve_lean_path() -> Path:
    here = Path(__file__).resolve().parent
    cand1 = here / "Erdos643GeneralGapTransversalOneAndKn3Laws20261219.lean"
    if cand1.is_file():
        return cand1
    return here.parent / "e643" / "Erdos643GeneralGapTransversalOneAndKn3Laws20261219.lean"


def main() -> int:
    t0 = time.perf_counter()
    only_n: int | None = None
    if "--only-n" in sys.argv:
        pos = sys.argv.index("--only-n")
        only_n = int(sys.argv[pos + 1])
    max_n = 15 if "--to-15" in sys.argv else 13

    lean_path = resolve_lean_path()
    lean_raw = lean_path.read_bytes()
    lean_txt = lean_raw.decode("utf-8")
    if lean_txt.count(chr(36)) != 0:
        raise RuntimeError("ASCII-36 detected in Lean file")
    for forbidden in ("sorry", "admit", "decide", "native_decide", "axiom ", "import Mathlib"):
        if forbidden in lean_txt:
            raise RuntimeError(f"Forbidden token {forbidden} in Lean file")
    thm_count = sum(1 for ln in lean_txt.splitlines() if ln.startswith("theorem "))
    ax_count = sum(1 for ln in lean_txt.splitlines() if ln.startswith("#print axioms "))
    if thm_count != 27 or ax_count != 27:
        raise RuntimeError(f"Unexpected theorem/axiom counts: {thm_count}, {ax_count}")

    for gap in (1, 2, 3, 4):
        for n in range(7, 26):
            k = n - 5 + gap
            fam, miss = build_linear_caseA_family(n, k)
            expected_size = ((n - 1) * (n - 2)) // 2 - k + ((n - 1) + k) // 3
            if len(miss) != k or len(fam) != expected_size or not is_valid_643_family(fam):
                raise RuntimeError(f"Invalid Case-A witness at gap={gap}, n={n}")

    exp_act_g1 = {7: 5, 8: 9, 9: 14, 10: 18, 11: 23, 12: 27, 13: 32, 14: 36, 15: 41, 16: 45}
    exp_act_g2 = {7: 9, 8: 21, 9: 48, 10: 76, 11: 108, 12: 136, 13: 168, 14: 196, 15: 228, 16: 256}
    exp_max_g1 = {7: 15, 8: 21, 9: 27, 10: 35, 11: 44, 12: 53, 13: 64, 14: 75, 15: 88, 16: 102}
    exp_max_g2 = {7: 15, 8: 20, 9: 27, 10: 35, 11: 44, 12: 53, 13: 63, 14: 75, 15: 87, 16: 101}

    n_values = [only_n] if only_n is not None else list(range(7, max_n + 1))
    act_g1: dict[int, int] = {}
    act_g2: dict[int, int] = {}
    max_g1: dict[int, int] = {}
    max_g2: dict[int, int] = {}
    for n in n_values:
        gs1 = enum_g2_active(n, 1)
        act_g1[n] = len(gs1)
        k1 = n - 4
        bfp1 = ((n - 1) + k1) // 3
        for g in gs1:
            bfp1 = solve_caseB_exact_mcq(n, g, bfp1)
        max_g1[n] = ((n - 1) * (n - 2)) // 2 - k1 + bfp1

        gs2 = enum_g2_active(n, 2)
        act_g2[n] = len(gs2)
        k2 = n - 3
        bfp2 = ((n - 1) + k2) // 3
        for g in gs2:
            bfp2 = solve_caseB_exact_mcq(n, g, bfp2)
        max_g2[n] = ((n - 1) * (n - 2)) // 2 - k2 + bfp2
        if act_g1[n] != exp_act_g1[n] or act_g2[n] != exp_act_g2[n]:
            raise RuntimeError(f"Active count mismatch at n={n}")
        if max_g1[n] != exp_max_g1[n] or max_g2[n] != exp_max_g2[n]:
            raise RuntimeError(f"Exact max |F| mismatch at n={n}")

    act_g3: dict[int, int] = {}
    max_g3: dict[int, int] = {}
    if only_n is None:
        for n in (14, 15):
            act_g1[n] = len(enum_g2_active(n, 1))
            act_g2[n] = len(enum_g2_active(n, 2))
            if act_g1[n] != exp_act_g1[n] or act_g2[n] != exp_act_g2[n]:
                raise RuntimeError(f"Active count mismatch at n={n}")
        exp_act_g3 = {7: 15, 8: 41, 9: 114, 10: 265}
        exp_max_g3 = {7: 15, 8: 20, 9: 27, 10: 34}
        for n in range(7, 11):
            gs3 = enum_g2_active(n, 3)
            act_g3[n] = len(gs3)
            k3 = n - 2
            bfp3 = ((n - 1) + k3) // 3
            for g in gs3:
                bfp3 = solve_caseB_exact_mcq(n, g, bfp3)
            max_g3[n] = ((n - 1) * (n - 2)) // 2 - k3 + bfp3
            if act_g3[n] != exp_act_g3[n] or max_g3[n] != exp_max_g3[n]:
                raise RuntimeError(f"Gap-3 mismatch at n={n}: {act_g3[n]}, {max_g3[n]}")

    self_raw = Path(__file__).resolve().read_bytes()
    tree = ast.parse(self_raw.decode("utf-8"))
    if any(isinstance(node, ast.Assert) for node in ast.walk(tree)):
        raise RuntimeError("ast.Assert detected")
    if self_raw.count(bytes([36])) != 0:
        raise RuntimeError("ASCII-36 detected in Python verifier")

    report = {
        "package": "FLEX-202612132345-BE37A3",
        "model": "Carbon",
        "mode": f"only_n={only_n}" if only_n is not None else f"range_7_{max_n}",
        "kn4_active": act_g1,
        "kn4_max_F": max_g1,
        "kn3_active": act_g2,
        "kn3_max_F": max_g2,
        "kn2_active": act_g3,
        "kn2_max_F": max_g3,
        "caseA_sharp_witnesses_verified": "gap=1..4, n=7..25 (76 valid families)",
        "lean_file": {
            "bytes": len(lean_raw),
            "sha256": hashlib.sha256(lean_raw).hexdigest(),
            "theorems": thm_count,
            "print_axioms": ax_count,
        },
        "verifier_sha256": hashlib.sha256(self_raw).hexdigest(),
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }
    payload = json.dumps(report, sort_keys=True)
    print(payload)
    print("REPORT_SHA256:", hashlib.sha256(payload.encode("utf-8")).hexdigest())
    return 0


if __name__ == "__main__":
    sys.exit(main())
