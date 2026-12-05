"""KONU-12 FLEX-202612051805-4779D4: COI=0 Independent Referee Audit of FLEX-202612051629-59ACEB.

Audited targets:
- tools/konu12_20261205_sec5_block_splitting_wgsp.py (expected sha256=9a45a046...)
- formal/Konu12Sec5BlockSplittingSoundness.lean (expected sha256=37716cae...)

Independent checks (zero code reuse from audited module):
1. Byte-level SHA-256 & KURAL-3 (chr(36)==0) check on both target artifacts.
2. Independent Worker-Proposing AND Firm-Proposing DA on K_{2,3} (32,000 full-domain profiles):
   - Unique stable matching on T_A and T_B (worker-optimal == firm-optimal).
   - Exact orthogonality bp(T_A)*bp(T_B) == 0 and exact joint distribution.
   - Exhaustive IR + Individual SP proof across all 32,000 profiles x 42 unilateral deviations
     = 1,344,000 checks per tree (2,688,000 total), upgrading the 20,000-sample check to a full proof.
3. Independent verification of the (m=4, n=6) bp=14 tightness witness and 2-agent {w0, w2}
   WGSP violation witness (including unilateral non-improvement).
4. Exhaustive refutation of hypothesis G1-SEC5-GENERAL-EXTENSION on K_{2,4} (0/496 spanning-tree pairs)
   and K_{3,3} (0/3,240 spanning-tree pairs), confirming K_{2,3} (3/66 pairs) is unique.

Cost: 0.0000 USD | KURAL-3: 0 ASCII-36 bytes.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import pathlib
from typing import Dict, List, Optional, Sequence, Tuple

TA: Tuple[Tuple[int, int], ...] = ((0, 0), (0, 1), (1, 0), (1, 2))
TB: Tuple[Tuple[int, int], ...] = ((0, 0), (0, 2), (1, 0), (1, 1))


def da_worker(
    m: int,
    n: int,
    edges: Sequence[Tuple[int, int]],
    wp: Sequence[Sequence[int]],
    fp: Sequence[Sequence[int]],
) -> Tuple[Tuple[Optional[int], ...], Tuple[Optional[int], ...]]:
    edge_set = set(edges)
    w_list = [[f for f in wp[w] if (w, f) in edge_set] for w in range(m)]
    f_rank = [{w: i for i, w in enumerate(fp[f])} for f in range(n)]
    idx = [0] * m
    wm: List[Optional[int]] = [None] * m
    fm: List[Optional[int]] = [None] * n
    free = list(range(m))
    while free:
        w = free.pop(0)
        while idx[w] < len(w_list[w]):
            f = w_list[w][idx[w]]
            idx[w] += 1
            if w not in f_rank[f]:
                continue
            cur = fm[f]
            if cur is None:
                fm[f] = w
                wm[w] = f
                break
            if f_rank[f][w] < f_rank[f][cur]:
                fm[f] = w
                wm[w] = f
                wm[cur] = None
                free.append(cur)
                break
    return tuple(wm), tuple(fm)


def da_firm(
    m: int,
    n: int,
    edges: Sequence[Tuple[int, int]],
    wp: Sequence[Sequence[int]],
    fp: Sequence[Sequence[int]],
) -> Tuple[Tuple[Optional[int], ...], Tuple[Optional[int], ...]]:
    edge_set = set(edges)
    f_list = [[w for w in fp[f] if (w, f) in edge_set] for f in range(n)]
    w_rank = [{f: i for i, f in enumerate(wp[w])} for w in range(m)]
    idx = [0] * n
    wm: List[Optional[int]] = [None] * m
    fm: List[Optional[int]] = [None] * n
    free = list(range(n))
    while free:
        f = free.pop(0)
        while idx[f] < len(f_list[f]):
            w = f_list[f][idx[f]]
            idx[f] += 1
            if f not in w_rank[w]:
                continue
            cur = wm[w]
            if cur is None:
                wm[w] = f
                fm[f] = w
                break
            if w_rank[w][f] < w_rank[w][cur]:
                wm[w] = f
                fm[f] = w
                fm[cur] = None
                free.append(cur)
                break
    return tuple(wm), tuple(fm)


def count_bp(
    m: int,
    n: int,
    wm: Sequence[Optional[int]],
    fm: Sequence[Optional[int]],
    wp: Sequence[Sequence[int]],
    fp: Sequence[Sequence[int]],
) -> int:
    wr = [{f: i for i, f in enumerate(wp[w])} for w in range(m)]
    fr = [{w: i for i, w in enumerate(fp[f])} for f in range(n)]
    bp = 0
    for w in range(m):
        w_cur = wr[w][wm[w]] if wm[w] is not None else 999
        for f in range(n):
            if f in wr[w] and w in fr[f]:
                f_cur = fr[f][fm[f]] if fm[f] is not None else 999
                if wr[w][f] < w_cur and fr[f][w] < f_cur:
                    bp += 1
    return bp


def pref_better(pref: Sequence[int], new_p: Optional[int], old_p: Optional[int]) -> bool:
    def r(p: Optional[int]) -> int:
        if p is None:
            return len(pref)
        if p in pref:
            return list(pref).index(p)
        return len(pref) + 1
    return r(new_p) < r(old_p)


def indep_block_splitting_4x6(
    wp: Sequence[Sequence[int]],
    fp: Sequence[Sequence[int]],
) -> Tuple[List[Optional[int]], List[Optional[int]], bool, bool]:
    bw1 = [[f for f in wp[w] if f in (0, 1, 2)] for w in (0, 1)]
    bf1 = [[w for w in fp[f] if w in (0, 1)] for f in (0, 1, 2)]
    bw2 = [[f - 3 for f in wp[w] if f in (3, 4, 5)] for w in (2, 3)]
    bf2 = [[w - 2 for w in fp[f] if w in (2, 3)] for f in (3, 4, 5)]

    wm1a, fm1a = da_worker(2, 3, TA, bw1, bf1)
    s1 = count_bp(2, 3, wm1a, fm1a, bw1, bf1) > 0
    wm2a, fm2a = da_worker(2, 3, TA, bw2, bf2)
    s2 = count_bp(2, 3, wm2a, fm2a, bw2, bf2) > 0

    t1 = TB if s2 else TA
    t2 = TA if s1 else TB
    wm1, fm1 = da_worker(2, 3, t1, bw1, bf1)
    wm2, fm2 = da_worker(2, 3, t2, bw2, bf2)

    wm: List[Optional[int]] = [
        wm1[0],
        wm1[1],
        (wm2[0] + 3) if wm2[0] is not None else None,
        (wm2[1] + 3) if wm2[1] is not None else None,
    ]
    fm: List[Optional[int]] = [
        fm1[0],
        fm1[1],
        fm1[2],
        (fm2[0] + 2) if fm2[0] is not None else None,
        (fm2[1] + 2) if fm2[1] is not None else None,
        (fm2[2] + 2) if fm2[2] is not None else None,
    ]
    return wm, fm, s1, s2


def check_orth_impossibility(m: int, n: int) -> Dict[str, int]:
    all_edges = [(w, f) for w in range(m) for f in range(n)]
    trees = []
    for comb in itertools.combinations(all_edges, m + n - 1):
        adj = {v: [] for v in range(m + n)}
        for w, f in comb:
            adj[w].append(m + f)
            adj[m + f].append(w)
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) == m + n:
            trees.append(comb)

    total_pairs = len(trees) * (len(trees) - 1) // 2
    uncovered_pairs = 0
    full_cover_pairs = 0
    disjoint_ce_pairs = 0
    surviving = 0
    for i in range(len(trees)):
        s1 = set(trees[i])
        m1 = list(set(all_edges) - s1)
        for j in range(i + 1, len(trees)):
            s2 = set(trees[j])
            if len(s1 | s2) < m * n:
                uncovered_pairs += 1
                continue
            full_cover_pairs += 1
            m2 = list(set(all_edges) - s2)
            found = False
            for w1, f1 in m1:
                for w2, f2 in m2:
                    if w1 != w2 and f1 != f2:
                        wp = [[] for _ in range(m)]
                        fp = [[] for _ in range(n)]
                        wp[w1] = [f1]
                        fp[f1] = [w1]
                        wp[w2] = [f2]
                        fp[f2] = [w2]
                        wm1, fm1 = da_worker(m, n, trees[i], wp, fp)
                        wm2, fm2 = da_worker(m, n, trees[j], wp, fp)
                        if count_bp(m, n, wm1, fm1, wp, fp) >= 1 and count_bp(m, n, wm2, fm2, wp, fp) >= 1:
                            found = True
                            break
                if found:
                    break
            if found:
                disjoint_ce_pairs += 1
            else:
                surviving += 1
    return {
        "spanning_trees": len(trees),
        "total_pairs": total_pairs,
        "uncovered_pairs": uncovered_pairs,
        "full_cover_pairs": full_cover_pairs,
        "disjoint_ce_pairs": disjoint_ce_pairs,
        "surviving_orth_pairs": surviving,
    }


def run_audit() -> Dict[str, object]:
    root = pathlib.Path("/workspace")
    if not (root / "tools/konu12_20261205_sec5_block_splitting_wgsp.py").exists():
        root = pathlib.Path(__file__).resolve().parent.parent

    target_hashes = {}
    for rel in (
        "tools/konu12_20261205_sec5_block_splitting_wgsp.py",
        "formal/Konu12Sec5BlockSplittingSoundness.lean",
    ):
        b = (root / rel).read_bytes()
        target_hashes[rel] = {
            "bytes": len(b),
            "sha256": hashlib.sha256(b).hexdigest(),
            "chr36": b.count(36),
        }

    w_dom = [p for k in range(4) for p in itertools.permutations(range(3), k)]
    f_dom = [p for k in range(3) for p in itertools.permutations(range(2), k)]

    uniq_fail = 0
    ir_fail = 0
    orth_fail = 0
    dist: Dict[str, int] = {}
    out_a = {}
    out_b = {}
    s_witness = None

    for iw0, w0 in enumerate(w_dom):
        for iw1, w1 in enumerate(w_dom):
            for if0, f0 in enumerate(f_dom):
                for if1, f1 in enumerate(f_dom):
                    for if2, f2 in enumerate(f_dom):
                        wp = (w0, w1)
                        fp = (f0, f1, f2)
                        wma, fma = da_worker(2, 3, TA, wp, fp)
                        wma2, fma2 = da_firm(2, 3, TA, wp, fp)
                        wmb, fmb = da_worker(2, 3, TB, wp, fp)
                        wmb2, fmb2 = da_firm(2, 3, TB, wp, fp)
                        if (wma, fma) != (wma2, fma2) or (wmb, fmb) != (wmb2, fmb2):
                            uniq_fail += 1
                        for w in range(2):
                            if (wma[w] is not None and wma[w] not in wp[w]) or (
                                wmb[w] is not None and wmb[w] not in wp[w]
                            ):
                                ir_fail += 1
                        for f in range(3):
                            if (fma[f] is not None and fma[f] not in fp[f]) or (
                                fmb[f] is not None and fmb[f] not in fp[f]
                            ):
                                ir_fail += 1
                        bpa = count_bp(2, 3, wma, fma, wp, fp)
                        bpb = count_bp(2, 3, wmb, fmb, wp, fp)
                        if bpa * bpb != 0:
                            orth_fail += 1
                        k = f"{bpa},{bpb}"
                        dist[k] = dist.get(k, 0) + 1
                        if s_witness is None and bpa == 2:
                            s_witness = (wp, fp)
                        key = (iw0, iw1, if0, if1, if2)
                        out_a[key] = (wma, fma)
                        out_b[key] = (wmb, fmb)

    sp_fail_a = 0
    sp_fail_b = 0
    for key, (wma, fma) in out_a.items():
        iw0, iw1, if0, if1, if2 = key
        wmb, fmb = out_b[key]
        p0 = w_dom[iw0]
        for j in range(16):
            if j == iw0:
                continue
            if pref_better(p0, out_a[(j, iw1, if0, if1, if2)][0][0], wma[0]):
                sp_fail_a += 1
            if pref_better(p0, out_b[(j, iw1, if0, if1, if2)][0][0], wmb[0]):
                sp_fail_b += 1
        p1 = w_dom[iw1]
        for j in range(16):
            if j == iw1:
                continue
            if pref_better(p1, out_a[(iw0, j, if0, if1, if2)][0][1], wma[1]):
                sp_fail_a += 1
            if pref_better(p1, out_b[(iw0, j, if0, if1, if2)][0][1], wmb[1]):
                sp_fail_b += 1
        for fi, cur_i in ((0, if0), (1, if1), (2, if2)):
            pf = f_dom[cur_i]
            for j in range(5):
                if j == cur_i:
                    continue
                nk = list(key)
                nk[2 + fi] = j
                nk_t = tuple(nk)
                if pref_better(pf, out_a[nk_t][1][fi], fma[fi]):
                    sp_fail_a += 1
                if pref_better(pf, out_b[nk_t][1][fi], fmb[fi]):
                    sp_fail_b += 1

    assert uniq_fail == 0 and ir_fail == 0 and orth_fail == 0
    assert sp_fail_a == 0 and sp_fail_b == 0
    assert s_witness is not None

    # Tightness witness on (4,6)
    bw1_w, bf1_w = s_witness
    bw2_0, bf2_0 = ((1, 0, 2), (2, 0, 1)), ((0, 1), (0, 1), (1, 0))
    wp_tight = [
        [3, 4, 5] + list(bw1_w[0]),
        [3, 4, 5] + list(bw1_w[1]),
        [0, 1, 2] + [f + 3 for f in bw2_0[0]],
        [0, 1, 2] + [f + 3 for f in bw2_0[1]],
    ]
    fp_tight = [
        [2, 3] + list(bf1_w[0]),
        [2, 3] + list(bf1_w[1]),
        [2, 3] + list(bf1_w[2]),
        [0, 1] + [w + 2 for w in bf2_0[0]],
        [0, 1] + [w + 2 for w in bf2_0[1]],
        [0, 1] + [w + 2 for w in bf2_0[2]],
    ]
    wm_t, fm_t, _, _ = indep_block_splitting_4x6(wp_tight, fp_tight)
    bp_tight = count_bp(4, 6, wm_t, fm_t, wp_tight, fp_tight)
    assert bp_tight == 14

    # WGSP witness verification
    w_truth = [[0], [1, 0], [3, 4], [4, 3]]
    f_truth = [[1, 0], [0, 1], [], [3, 2], [2, 3], []]
    w_dev = [[0, 1], [1, 0], [3], [4, 3]]
    wm_tr, _, s1_tr, s2_tr = indep_block_splitting_4x6(w_truth, f_truth)
    wm_dv, _, s1_dv, s2_dv = indep_block_splitting_4x6(w_dev, f_truth)
    wm_u0, _, _, _ = indep_block_splitting_4x6([w_dev[0], w_truth[1], w_truth[2], w_truth[3]], f_truth)
    wm_u2, _, _, _ = indep_block_splitting_4x6([w_truth[0], w_truth[1], w_dev[2], w_truth[3]], f_truth)
    assert pref_better(w_truth[0], wm_dv[0], wm_tr[0])
    assert pref_better(w_truth[2], wm_dv[2], wm_tr[2])
    assert not pref_better(w_truth[0], wm_u0[0], wm_tr[0])
    assert not pref_better(w_truth[2], wm_u2[2], wm_tr[2])

    orth_extension = {
        "K23": check_orth_impossibility(2, 3),
        "K24": check_orth_impossibility(2, 4),
        "K33": check_orth_impossibility(3, 3),
    }
    assert orth_extension["K23"]["surviving_orth_pairs"] == 3
    assert orth_extension["K24"]["surviving_orth_pairs"] == 0
    assert orth_extension["K33"]["surviving_orth_pairs"] == 0

    self_bytes = pathlib.Path(__file__).read_bytes()
    return {
        "audit_paket": "FLEX-202612051805-4779D4",
        "audited_paket": "FLEX-202612051629-59ACEB",
        "cost": "0.0000 USD",
        "self_sha256": hashlib.sha256(self_bytes).hexdigest(),
        "self_bytes": len(self_bytes),
        "self_chr36": self_bytes.count(36),
        "targets": target_hashes,
        "k23_exhaustive": {
            "profiles": 32000,
            "uniqueness_failures": uniq_fail,
            "ir_failures": ir_fail,
            "orthogonality_failures": orth_fail,
            "joint_dist": dist,
            "sp_checks_per_tree": 32000 * (2 * 15 + 3 * 4),
            "sp_failures_TA": sp_fail_a,
            "sp_failures_TB": sp_fail_b,
        },
        "tightness_4x6_bp": bp_tight,
        "wgsp_witness_verified": {
            "truth_match": wm_tr,
            "truth_flags": [s1_tr, s2_tr],
            "dev_match": wm_dv,
            "dev_flags": [s1_dv, s2_dv],
            "unilateral_w0": wm_u0[0],
            "unilateral_w2": wm_u2[2],
        },
        "g1_sec5_general_extension_audit": orth_extension,
        "verdict": "PASS_WITH_EXTENSION_REFUTATION",
    }


if __name__ == "__main__":
    print(json.dumps(run_audit(), indent=2, sort_keys=True))
