"""Zero-SciPy, zero-NumPy pure-Python stdlib exact-integer Farkas verifier for 14x20 K_{3,3}-free w=134 (88 -> 79).

Eliminates 9 of the 88 open column-degree profiles at w = 134 via 326 self-contained exact integer Farkas certificates:
  - 7 profiles eliminated by fixed-point 2-column MIR-Farkas (234 exact integer steps)
  - 8:8,6:10,5:2 (unique n_8 = 8 profile) eliminated at 3-column (8,8,8) MIR-Farkas (19 + 3 = 22 steps -> n_8 <= 7 unconditionally)
  - 8:7,7:4,6:5,5:4 eliminated at 5-column (8,8,8,8,8) MIR-Farkas (33 + 1 + 6 + 30 = 70 steps)

Also verifies the structural rigidity of the unique doubled complement-Fano matrix M_7 = 2 * PG(2,2)^c
(masks [27, 46, 53, 77, 86, 99, 120]): all 7 twin-row pairs have size 2, all 21 pairs intersect in exactly 2
8-columns, forcing a_u + a_v <= 2 and hence a_u <= 1 for every remaining column of degree >= 3.
"""

from __future__ import annotations

import base64
import hashlib
import itertools
import json
import time
import zlib
from math import comb
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

IDX_TO_M3: Tuple[int, ...] = (7, 3, 5, 1, 6, 2, 4, 0)

ELIMINATED_9_PROFILES: Tuple[str, ...] = (
    "8:7,7:4,6:6,5:2,4:1",
    "8:6,7:8,5:6",
    "8:6,7:8,6:1,5:4,4:1",
    "8:5,7:10,5:4,4:1",
    "8:5,7:9,6:3,5:2,3:1",
    "8:4,7:11,6:2,5:2,3:1",
    "8:4,7:11,6:2,5:1,4:2",
    "8:8,6:10,5:2",
    "8:7,7:4,6:5,5:4",
)

FANO_M7_MASKS: Tuple[int, ...] = (27, 46, 53, 77, 86, 99, 120)


def parse_profile(pstr: str) -> Dict[int, int]:
    out: Dict[int, int] = {}
    for part in pstr.split(","):
        d, c = part.split(":")
        out[int(d)] = int(c)
    return out


def mir_int(u: int, a: int, v: int) -> int:
    q, r = divmod(v, u)
    return q * (u - a) + (r - a if r > a else 0)


def venn_key(venn: Dict[int, int]) -> str:
    return ",".join(f"{m}:{venn[m]}" for m in sorted(venn.keys()) if venn[m] > 0)


def build_kcol_mir_system(
    d_fixed: Sequence[int],
    venn: Dict[int, int],
    tail: Dict[int, int],
    ap: Dict[Tuple[int, int], Set[int]],
) -> Tuple[List[int], Dict[str, Tuple[List[int], int]]]:
    k_cols = len(d_fixed)
    masks = sorted(m for m, s in venn.items() if s > 0)
    sizes = [venn[m] for m in masks]
    if sum(sizes) != 14:
        raise ValueError(f"Venn sizes must sum to 14, got {sum(sizes)}")
    k = len(masks)
    allowed_degs = set(tail.keys())
    max_d = max(allowed_degs)
    cols: List[Tuple[Tuple[int, ...], int]] = []

    def gen(idx: int, cur: List[int], s_deg: int) -> None:
        if s_deg > max_d:
            return
        if idx == k:
            if s_deg not in allowed_degs:
                return
            for b in range(k_cols):
                ov = sum(cur[t] for t in range(k) if (masks[t] >> b) & 1)
                key = (min(d_fixed[b], s_deg), max(d_fixed[b], s_deg))
                if key in ap and ov not in ap[key]:
                    return
            for b1 in range(k_cols):
                for b2 in range(b1 + 1, k_cols):
                    if (
                        sum(
                            cur[t]
                            for t in range(k)
                            if ((masks[t] >> b1) & 1) and ((masks[t] >> b2) & 1)
                        )
                        > 2
                    ):
                        return
            cols.append((tuple(cur), s_deg))
            return
        for val in range(sizes[idx] + 1):
            cur.append(val)
            gen(idx + 1, cur, s_deg + val)
            cur.pop()

    gen(0, [], 0)
    degs = [d for _, d in cols]
    if not cols:
        return degs, {}
    deg_m2 = [max(0, d - 2) for d in degs]
    cuts: Dict[str, Tuple[List[int], int]] = {}
    for t1 in range(k):
        for t2 in range(t1, k):
            for t3 in range(t2, k):
                m1, m2, m3 = masks[t1], masks[t2], masks[t3]
                fixed_cov = bin(m1 & m2 & m3).count("1")
                if t1 == t2 == t3:
                    nt = comb(sizes[t1], 3)
                elif t1 == t2:
                    nt = comb(sizes[t1], 2) * sizes[t3]
                elif t2 == t3:
                    nt = sizes[t1] * comb(sizes[t2], 2)
                else:
                    nt = sizes[t1] * sizes[t2] * sizes[t3]
                if nt == 0:
                    continue
                rhs = (2 - fixed_cov) * nt
                row: List[int] = []
                for cur, _ in cols:
                    if t1 == t2 == t3:
                        c = comb(cur[t1], 3)
                    elif t1 == t2:
                        c = comb(cur[t1], 2) * cur[t3]
                    elif t2 == t3:
                        c = cur[t1] * comb(cur[t2], 2)
                    else:
                        c = cur[t1] * cur[t2] * cur[t3]
                    row.append(c)
                if any(row) or rhs < 0:
                    cuts[f"t({m1},{m2},{m3})"] = (row, rhs)
    pacts: List[Tuple[Tuple[int, int], ...]] = []
    for ia in range(k):
        if sizes[ia] >= 2:
            pacts.append(((ia, 2),))
        for ib in range(ia + 1, k):
            pacts.append(((ia, 1), (ib, 1)))
    for act in pacts:
        npairs = (
            comb(sizes[act[0][0]], 2)
            if len(act) == 1
            else sizes[act[0][0]] * sizes[act[1][0]]
        )
        used = sum(
            d_fixed[b] - 2
            for b in range(k_cols)
            if all((masks[i] >> b) & 1 for i, _ in act)
        )
        scap = 24 - used
        wcol = (
            [comb(cur[act[0][0]], 2) for cur, _ in cols]
            if len(act) == 1
            else [cur[act[0][0]] * cur[act[1][0]] for cur, _ in cols]
        )
        row_pb = [wc * dm for wc, dm in zip(wcol, deg_m2)]
        act_m = tuple((masks[i], mult) for i, mult in act)
        if any(row_pb) or scap < 0:
            cuts[f"pb{act_m}"] = (row_pb, npairs * scap)
        if scap >= 0:
            for um in (2, 3, 4, 5, 6):
                al = scap % um
                if al != 0:
                    row_pm = [wc * mir_int(um, al, dm) for wc, dm in zip(wcol, deg_m2)]
                    if any(row_pm):
                        cuts[f"pm({act_m},{um})"] = (
                            row_pm,
                            npairs * (scap // um) * (um - al),
                        )
    for dv, cv in sorted(tail.items()):
        cuts[f"deg_ub({dv})"] = ([1 if dg == dv else 0 for dg in degs], cv)
    return degs, cuts


def verify_exact_farkas(
    degs: List[int],
    cuts: Dict[str, Tuple[List[int], int]],
    tail: Dict[int, int],
    cert: Dict[str, Any],
) -> None:
    kind = cert.get("kind")
    if kind == "empty_cols":
        if len(degs) != 0:
            raise ValueError(f"empty_cols invalid: {len(degs)} cols")
        return
    if kind == "missing_deg":
        present = set(degs)
        if all(d in present for d in tail):
            raise ValueError("missing_deg invalid: all degrees present")
        return
    if kind == "trivial_cut":
        row, rhs = cuts[cert["cut"]]
        if not (rhs < 0 and all(c >= 0 for c in row)):
            raise ValueError("trivial_cut invalid")
        return
    if kind != "farkas":
        raise ValueError(f"Unknown cert kind: {kind}")
    y_map = {str(k): int(v) for k, v in cert["y"].items()}
    mu_map = {int(k): int(v) for k, v in cert["mu"].items()}
    if any(yv <= 0 for yv in y_map.values()):
        raise ValueError("y must be strictly positive integers")
    if set(mu_map.keys()) != set(tail.keys()):
        raise ValueError("mu keys mismatch tail")
    rhs_total = sum(yv * cuts[cn][1] for cn, yv in y_map.items()) + sum(
        mu_map[d] * cnt for d, cnt in tail.items()
    )
    if rhs_total >= 0:
        raise ValueError(f"Farkas RHS >= 0: {rhs_total}")
    if "rhs" in cert and int(cert["rhs"]) != rhs_total:
        raise ValueError(f"Farkas RHS mismatch: {cert['rhs']} vs {rhs_total}")
    active = [(cuts[cn][0], yv) for cn, yv in y_map.items()]
    for i, d in enumerate(degs):
        lhs = mu_map[d]
        for row, yv in active:
            lhs += yv * row[i]
        if lhs < 0:
            raise ValueError(f"Farkas LHS < 0 at col {i}: {lhs}")


def expand_one_col(
    d_fixed: Tuple[int, ...],
    venn: Dict[int, int],
    d_new: int,
    ap: Dict[Tuple[int, int], Set[int]],
) -> List[Dict[int, int]]:
    k_cols = len(d_fixed)
    masks = sorted(m for m, s in venn.items() if s > 0)
    sizes = [venn[m] for m in masks]
    k = len(masks)
    out: List[Dict[int, int]] = []
    seen: Set[str] = set()
    sym3 = k_cols == 3 and d_fixed[0] == d_fixed[1] == d_fixed[2] and (
        venn.get(0b011, 0) == venn.get(0b101, 0) == venn.get(0b110, 0)
        and venn.get(0b001, 0) == venn.get(0b010, 0) == venn.get(0b100, 0)
    )
    sym4 = k_cols == 4 and all(d == d_fixed[0] for d in d_fixed) and (
        len({venn.get(m, 0) for m in (0b0011, 0b0101, 0b0110, 0b1001, 0b1010, 0b1100)}) == 1
        and len({venn.get(m, 0) for m in (0b0001, 0b0010, 0b0100, 0b1000)}) == 1
        and len({venn.get(m, 0) for m in (0b0111, 0b1011, 0b1101, 0b1110)}) == 1
    )

    def rec(idx: int, cur: List[int], s_deg: int) -> None:
        if s_deg > d_new:
            return
        if idx == k:
            if s_deg != d_new:
                return
            ovs = [sum(cur[t] for t in range(k) if (masks[t] >> b) & 1) for b in range(k_cols)]
            for b in range(k_cols):
                key = (min(d_fixed[b], d_new), max(d_fixed[b], d_new))
                if key in ap and ovs[b] not in ap[key]:
                    return
            if sym3 and not (ovs[0] >= ovs[1] >= ovs[2]):
                return
            if sym4 and not (ovs[0] >= ovs[1] >= ovs[2] >= ovs[3]):
                return
            for b1 in range(k_cols):
                for b2 in range(b1 + 1, k_cols):
                    if (
                        sum(
                            cur[t]
                            for t in range(k)
                            if ((masks[t] >> b1) & 1) and ((masks[t] >> b2) & 1)
                        )
                        > 2
                    ):
                        return
            v_next: Dict[int, int] = {}
            bit = 1 << k_cols
            for t in range(k):
                if cur[t] > 0:
                    v_next[masks[t] | bit] = cur[t]
                if sizes[t] - cur[t] > 0:
                    v_next[masks[t]] = sizes[t] - cur[t]
            vk = venn_key(v_next)
            if vk not in seen:
                seen.add(vk)
                out.append(v_next)
            return
        for val in range(sizes[idx] + 1):
            cur.append(val)
            rec(idx + 1, cur, s_deg + val)
            cur.pop()

    rec(0, [], 0)
    return out


def verify_fano_m7_rigidity() -> Dict[str, Any]:
    M7 = [[(FANO_M7_MASKS[r // 2] >> c) & 1 for c in range(7)] for r in range(14)]
    col_degs = [sum(M7[r][c] for r in range(14)) for c in range(7)]
    if col_degs != [8] * 7:
        raise ValueError(f"M_7 column degrees != 8: {col_degs}")
    for c1, c2 in itertools.combinations(range(7), 2):
        if sum(M7[r][c1] & M7[r][c2] for r in range(14)) != 4:
            raise ValueError("M_7 pair overlap != 4")
    for c1, c2, c3 in itertools.combinations(range(7), 3):
        if sum(M7[r][c1] & M7[r][c2] & M7[r][c3] for r in range(14)) > 2:
            raise ValueError("M_7 has K_{3,3}")
    pair_specs = [bin(FANO_M7_MASKS[i] & FANO_M7_MASKS[j]).count("1") for i, j in itertools.combinations(range(7), 2)]
    if pair_specs != [2] * 21:
        raise ValueError("M_7 row-pair intersection spectrum != [2]*21")
    triple_covs = [bin(FANO_M7_MASKS[i] & FANO_M7_MASKS[j] & FANO_M7_MASKS[k]).count("1") for i, j, k in itertools.combinations(range(7), 3)]
    if triple_covs.count(1) != 28 or triple_covs.count(0) != 7:
        raise ValueError("M_7 Fano/non-Fano triple split != (7, 28)")
    return {
        "masks": list(FANO_M7_MASKS),
        "col_degs": col_degs,
        "row_pair_intersections_all_2": True,
        "fano_lines_cov0": 7,
        "non_fano_triples_cov1": 28,
    }


def verify_profile_record(rec: Dict[str, Any]) -> Dict[str, Any]:
    prof = rec["profile"]
    pd = parse_profile(prof)
    ap: Dict[Tuple[int, int], Set[int]] = {}
    ds = sorted(pd.keys())
    for i in range(len(ds)):
        for j in range(i, len(ds)):
            d1, d2 = ds[i], ds[j]
            if d1 == d2 and pd[d1] < 2:
                continue
            ap[(d1, d2)] = set(range(max(0, d1 + d2 - 14), min(d1, d2) + 1))
    for step in rec["pair_steps"]:
        d1, d2 = int(step["pair"][0]), int(step["pair"][1])
        ov = int(step["excluded_ov"])
        tail2 = dict(pd)
        tail2[d1] -= 1
        if tail2[d1] == 0:
            del tail2[d1]
        tail2[d2] -= 1
        if tail2[d2] == 0:
            del tail2[d2]
        venn = {m: s for m, s in {3: ov, 1: d1 - ov, 2: d2 - ov, 0: 14 - d1 - d2 + ov}.items() if s > 0}
        degs, cuts = build_kcol_mir_system((d1, d2), venn, tail2, ap)
        verify_exact_farkas(degs, cuts, tail2, step["cert"])
        ap[(d1, d2)].remove(ov)
    if rec["method"] == "2col_fixed_point":
        ep = tuple(rec["emptied_pair"])
        if ap[ep]:
            raise ValueError(f"{prof}: pair {ep} not emptied: {ap[ep]}")
        return {"profile": prof, "method": "2col_fixed_point", "certs_verified": len(rec["pair_steps"])}
    max_depth = int(rec["max_depth"])
    tail = dict(pd)
    tail[8] -= 3
    if tail[8] == 0:
        del tail[8]
    leaf_cnt = 0
    surv: List[Dict[int, int]] = []
    a88 = sorted(ap[(8, 8)])
    for p12 in a88:
        for p13 in a88:
            if p12 < p13:
                continue
            for p23 in a88:
                if p13 < p23:
                    continue
                for n111 in range(3):
                    vv = (
                        n111, p12 - n111, p13 - n111, 8 - p12 - p13 + n111,
                        p23 - n111, 8 - p12 - p23 + n111, 8 - p13 - p23 + n111,
                        14 - (24 - p12 - p13 - p23 + n111),
                    )
                    if any(x < 0 for x in vv):
                        continue
                    v8 = {IDX_TO_M3[i]: vv[i] for i in range(8) if vv[i] > 0}
                    vk = venn_key(v8)
                    if vk in rec["certs_by_depth"]["3"]:
                        degs, cuts = build_kcol_mir_system((8, 8, 8), v8, tail, ap)
                        verify_exact_farkas(degs, cuts, tail, rec["certs_by_depth"]["3"][vk])
                        leaf_cnt += 1
                    elif vk in rec["surv_by_depth"]["3"]:
                        surv.append(v8)
                    else:
                        raise ValueError(f"Missing 3-col cert for {prof} {vk}")
    for depth in range(4, max_depth + 1):
        tail[8] -= 1
        if tail[8] == 0:
            del tail[8]
        nxt_surv: List[Dict[int, int]] = []
        seen: Set[str] = set()
        for vc in surv:
            for ch in expand_one_col((8,) * (depth - 1), vc, 8, ap):
                vk = venn_key(ch)
                if vk in seen:
                    continue
                seen.add(vk)
                if vk in rec["certs_by_depth"][str(depth)]:
                    degs, cuts = build_kcol_mir_system((8,) * depth, ch, tail, ap)
                    verify_exact_farkas(degs, cuts, tail, rec["certs_by_depth"][str(depth)][vk])
                    leaf_cnt += 1
                elif str(depth) in rec["surv_by_depth"] and vk in rec["surv_by_depth"][str(depth)]:
                    nxt_surv.append(ch)
                else:
                    raise ValueError(f"Missing {depth}-col cert for {prof} {vk}")
        surv = nxt_surv
    if surv:
        raise ValueError(f"{prof} has {len(surv)} surviving leaves!")
    return {
        "profile": prof,
        "method": rec["method"],
        "pair_steps_verified": len(rec["pair_steps"]),
        "leaf_certs_verified": leaf_cnt,
        "certs_verified": len(rec["pair_steps"]) + leaf_cnt,
    }


def run_full_verification(cert_path: Optional[Path] = None) -> Dict[str, Any]:
    t0 = time.time()
    repo_root = Path(__file__).resolve().parent.parent
    cpath = cert_path or (repo_root / "data" / "zar14x20_w134_frontier_88_to_79_certs.json")
    base_path = repo_root / "data" / "zarankiewicz_14x20_w134_certificates_20261208.json"
    wrapper = json.loads(cpath.read_text(encoding="utf-8"))
    raw = zlib.decompress(base64.b64decode(wrapper["zlib_b64"]))
    if hashlib.sha256(raw).hexdigest() != wrapper["uncompressed_sha256"]:
        raise ValueError("SHA-256 mismatch on compressed 88->79 cert payload")
    payload = json.loads(raw.decode("utf-8"))
    per_prof = [verify_profile_record(payload["profiles"][p]) for p in ELIMINATED_9_PROFILES]
    base_open = json.loads(base_path.read_text(encoding="utf-8"))["open_profiles"]
    if len(base_open) != 88:
        raise ValueError(f"Expected 88 base open profiles, got {len(base_open)}")
    elim_set = set(ELIMINATED_9_PROFILES)
    if not elim_set.issubset(set(base_open)):
        raise ValueError("Eliminated profiles not subset of base 88 open profiles")
    rem_79 = [p for p in base_open if p not in elim_set]
    if len(rem_79) != 79:
        raise ValueError(f"Expected 79 remaining profiles, got {len(rem_79)}")
    if any(parse_profile(p).get(8, 0) >= 8 for p in rem_79):
        raise ValueError("n_8 >= 8 profile still present in remaining 79!")
    fano = verify_fano_m7_rigidity()
    return {
        "status": "VERIFIED_W134_FRONTIER_88_TO_79_PURE_INT",
        "eliminated_now": len(per_prof),
        "total_w134_eliminated": 1769 + len(per_prof),
        "total_w134_kst_profiles": 1857,
        "remaining_open_count": len(rem_79),
        "n8_upper_bound_unconditional": 7,
        "total_exact_farkas_certs_verified": sum(r["certs_verified"] for r in per_prof),
        "per_profile": per_prof,
        "fano_m7_rigidity": fano,
        "cert_sha256": wrapper["uncompressed_sha256"],
        "elapsed_s": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    print(json.dumps(run_full_verification(), indent=2))
