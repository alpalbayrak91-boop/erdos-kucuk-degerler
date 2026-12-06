"""Zero-SciPy exact-integer Farkas verifier narrowing the 14x20 K_{3,3}-free w=136 frontier from 12 to 8.

Eliminates 4 of the 12 open c_max in {7, 8} column-degree profiles:
  1. 8:4,7:10,6:4,5:2  (3-col MIR-Farkas: 3/3 exact integer certificates, 0 surviving)
  2. 8:5,7:6,6:9       (3/4/5-col MIR-Farkas: 1+10+6 = 17 exact integer certificates, 0 surviving)
  3. 8:4,7:9,6:6,5:1   (3/4/5-col MIR-Farkas on d5=5: exact integer certificates, 0 surviving)
  4. 8:3,7:12,6:3,5:2  (3/4-col MIR-Farkas on d4=5: exact integer certificates, 0 surviving)

Consequences for any 14x20 K_{3,3}-free matrix of weight w = 136:
  - 512 / 520 KST profiles eliminated (98.46%), open frontier shrunk from 12 -> 8.
  - c_8 <= 4 unconditionally (all 8:5 profiles eliminated).
  - c_5 <= 1 unconditionally (all 5:2 profiles eliminated).
"""

from __future__ import annotations

import base64
import hashlib
import json
import zlib
from math import comb
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import zar14x20_w136_cmax10_cmax9_and_z10x19_verifier as base_v

ELIMINATED_4_PROFILES: Tuple[str, ...] = (
    "8:4,7:10,6:4,5:2",
    "8:5,7:6,6:9",
    "8:4,7:9,6:6,5:1",
    "8:3,7:12,6:3,5:2",
)

EXPECTED_OPEN_8_PROFILES: Tuple[str, ...] = (
    "7:16,6:4",
    "8:1,7:14,6:5",
    "8:1,7:15,6:3,5:1",
    "8:2,7:12,6:6",
    "8:2,7:13,6:4,5:1",
    "8:3,7:10,6:7",
    "8:3,7:11,6:5,5:1",
    "8:4,7:8,6:8",
)

IDX_TO_M3: Tuple[int, ...] = (7, 3, 5, 1, 6, 2, 4, 0)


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
                    ov2 = sum(
                        cur[t]
                        for t in range(k)
                        if ((masks[t] >> b1) & 1) and ((masks[t] >> b2) & 1)
                    )
                    if ov2 > 2:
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
                    cuts[f"t({masks[t1]},{masks[t2]},{masks[t3]})"] = (row, rhs)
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
                    row_pm = [wc * base_v._mir_int(um, al, dm) for wc, dm in zip(wcol, deg_m2)]
                    if any(row_pm):
                        cuts[f"pm({act_m},{um})"] = (
                            row_pm,
                            npairs * (scap // um) * (um - al),
                        )
    for dv, cv in sorted(tail.items()):
        cuts[f"deg_ub({dv})"] = ([1 if dg == dv else 0 for dg in degs], cv)
    return degs, cuts


def verify_exact_integer_farkas(
    degs: List[int],
    cuts: Dict[str, Tuple[List[int], int]],
    tail: Dict[int, int],
    cert: Dict[str, Any],
) -> None:
    kind = cert.get("kind")
    if kind == "empty_cols":
        if len(degs) != 0:
            raise ValueError(f"empty_cols cert invalid: {len(degs)} cols exist")
        return
    if kind == "missing_deg":
        present = set(degs)
        missing = [d for d in tail if d not in present]
        if not missing:
            raise ValueError("missing_deg cert invalid: all tail degrees present")
        return
    if kind == "trivial_cut":
        cname = cert["cut"]
        row, rhs = cuts[cname]
        if not (rhs < 0 and all(c >= 0 for c in row)):
            raise ValueError(f"trivial_cut cert invalid for {cname}")
        return
    if kind != "farkas":
        raise ValueError(f"Unknown cert kind: {kind}")
    y_map: Dict[str, int] = {str(k): int(v) for k, v in cert["y"].items()}
    mu_map: Dict[int, int] = {int(k): int(v) for k, v in cert["mu"].items()}
    if any(yv <= 0 for yv in y_map.values()):
        raise ValueError("Dual multipliers y must be strictly positive integers")
    for cn in y_map:
        if cn not in cuts:
            raise ValueError(f"Unknown cut name in certificate: {cn}")
    if set(mu_map.keys()) != set(tail.keys()):
        raise ValueError(f"mu keys {set(mu_map.keys())} != tail keys {set(tail.keys())}")
    # Exact integer RHS check
    rhs_total = sum(yv * cuts[cn][1] for cn, yv in y_map.items()) + sum(
        mu_map[d] * cnt for d, cnt in tail.items()
    )
    if rhs_total >= 0:
        raise ValueError(f"Farkas RHS must be < 0, got {rhs_total}")
    if "rhs" in cert and int(cert["rhs"]) != rhs_total:
        raise ValueError(f"Farkas RHS mismatch: cert={cert['rhs']} computed={rhs_total}")
    # Exact integer LHS >= 0 check for EVERY feasible column type
    active = [(cuts[cn][0], yv) for cn, yv in y_map.items()]
    for i, d in enumerate(degs):
        lhs = mu_map[d]
        for row, yv in active:
            lhs += yv * row[i]
        if lhs < 0:
            raise ValueError(f"Farkas LHS < 0 at column {i} (deg {d}): {lhs}")


def verify_profile_elimination(
    prof: str,
    node: Dict[str, Any],
    base_pn_prof: Dict[str, Any],
) -> Dict[str, Any]:
    pd = base_v.parse_profile_key(prof)
    ap = {tuple(map(int, k.split("_"))): set(sub["allowed"]) for k, sub in base_pn_prof.items()}
    # Verify allowed_pairs match certified base pair_narrow_mir
    for (a, b), s in ap.items():
        if sorted(s) != node["allowed_pairs"].get(f"{a}_{b}"):
            raise ValueError(f"allowed_pairs mismatch on {prof} pair {a}_{b}")
    d4_choice: Optional[int] = node["d4"]
    d5_choice: Optional[int] = node["d5"]
    tail3 = dict(pd)
    tail3[8] -= 3
    if tail3[8] == 0:
        del tail3[8]
    c3_verified = 0
    surv3_v: List[Tuple[int, int, int, int, Tuple[int, ...]]] = []
    for p12 in sorted(ap[(8, 8)]):
        for p13 in sorted(ap[(8, 8)]):
            if p12 < p13:
                continue
            for p23 in sorted(ap[(8, 8)]):
                if p13 < p23:
                    continue
                for n111 in range(3):
                    vv = (
                        n111,
                        p12 - n111,
                        p13 - n111,
                        8 - p12 - p13 + n111,
                        p23 - n111,
                        8 - p12 - p23 + n111,
                        8 - p13 - p23 + n111,
                        14 - (24 - p12 - p13 - p23 + n111),
                    )
                    if any(x < 0 for x in vv):
                        continue
                    v8 = {IDX_TO_M3[i]: vv[i] for i in range(8) if vv[i] > 0}
                    k3 = venn_key(v8)
                    if k3 in node["certs_3col"]:
                        degs, cuts = build_kcol_mir_system((8, 8, 8), v8, tail3, ap)
                        verify_exact_integer_farkas(degs, cuts, tail3, node["certs_3col"][k3])
                        c3_verified += 1
                    elif k3 in node["surv3"]:
                        surv3_v.append((p12, p13, p23, n111, vv))
                    else:
                        raise ValueError(f"Missing 3-col certificate for {prof} {k3}")
    c4_verified = 0
    surv4_v: List[Dict[int, int]] = []
    if surv3_v:
        if d4_choice is None:
            raise ValueError(f"Surviving 3-col cases in {prof} with d4=None")
        tail4 = dict(tail3)
        tail4[d4_choice] -= 1
        if tail4[d4_choice] == 0:
            del tail4[d4_choice]
        seen4: Set[str] = set()
        for p12, p13, p23, n111, vv in surv3_v:
            def rec4(idx: int, cur: List[int], s_deg: int) -> None:
                nonlocal c4_verified
                if s_deg > d4_choice:
                    return
                if idx == 8:
                    if s_deg != d4_choice:
                        return
                    ov1 = cur[0] + cur[1] + cur[2] + cur[3]
                    ov2 = cur[0] + cur[1] + cur[4] + cur[5]
                    ov3 = cur[0] + cur[2] + cur[4] + cur[6]
                    key = (min(8, d4_choice), max(8, d4_choice))
                    if ov1 not in ap[key] or ov2 not in ap[key] or ov3 not in ap[key]:
                        return
                    if p12 == p13 == p23 and not (ov1 >= ov2 >= ov3):
                        return
                    if cur[0] + cur[1] > 2 or cur[0] + cur[2] > 2 or cur[0] + cur[4] > 2:
                        return
                    v16: Dict[int, int] = {}
                    for i8 in range(8):
                        m3 = IDX_TO_M3[i8]
                        if cur[i8] > 0:
                            v16[m3 | 8] = cur[i8]
                        if vv[i8] - cur[i8] > 0:
                            v16[m3] = vv[i8] - cur[i8]
                    k4 = venn_key(v16)
                    if k4 in seen4:
                        return
                    seen4.add(k4)
                    if k4 in node["certs_4col"]:
                        degs, cuts = build_kcol_mir_system((8, 8, 8, d4_choice), v16, tail4, ap)
                        verify_exact_integer_farkas(degs, cuts, tail4, node["certs_4col"][k4])
                        c4_verified += 1
                    elif k4 in node["surv4"]:
                        surv4_v.append(v16)
                    else:
                        raise ValueError(f"Missing 4-col certificate for {prof} {k4}")
                    return
                for val in range(vv[idx] + 1):
                    cur.append(val)
                    rec4(idx + 1, cur, s_deg + val)
                    cur.pop()
            rec4(0, [], 0)
    c5_verified = 0
    if surv4_v:
        if d5_choice is None:
            raise ValueError(f"Surviving 4-col cases in {prof} with d5=None")
        tail5 = dict(tail3)
        tail5[d4_choice] -= 1
        if tail5[d4_choice] == 0:
            del tail5[d4_choice]
        tail5[d5_choice] -= 1
        if tail5[d5_choice] == 0:
            del tail5[d5_choice]
        seen5: Set[str] = set()
        for v16 in surv4_v:
            masks = sorted(v16.keys())
            sizes = [v16[m] for m in masks]
            k = len(masks)
            sym4 = (
                d4_choice == 8
                and all(v16.get(m, 0) == 2 for m in (15, 3, 5, 6, 9, 10, 12))
            )
            def rec5(idx: int, cur: List[int], s_deg: int) -> None:
                nonlocal c5_verified
                if s_deg > d5_choice:
                    return
                if idx == k:
                    if s_deg != d5_choice:
                        return
                    ovs = [sum(cur[t] for t in range(k) if (masks[t] >> b) & 1) for b in range(4)]
                    for b in range(4):
                        dc = 8 if b < 3 else d4_choice
                        key = (min(dc, d5_choice), max(dc, d5_choice))
                        if key in ap and ovs[b] not in ap[key]:
                            return
                    if sym4 and not (ovs[0] >= ovs[1] >= ovs[2] >= ovs[3]):
                        return
                    for b1 in range(4):
                        for b2 in range(b1 + 1, 4):
                            if sum(cur[t] for t in range(k) if ((masks[t] >> b1) & 1) and ((masks[t] >> b2) & 1)) > 2:
                                return
                    v32: Dict[int, int] = {}
                    for t in range(k):
                        if cur[t] > 0:
                            v32[masks[t] | 16] = cur[t]
                        if sizes[t] - cur[t] > 0:
                            v32[masks[t]] = sizes[t] - cur[t]
                    k5 = venn_key(v32)
                    if k5 in seen5:
                        return
                    seen5.add(k5)
                    if k5 not in node["certs_5col"]:
                        raise ValueError(f"Missing 5-col certificate for {prof} {k5}")
                    degs, cuts = build_kcol_mir_system(
                        (8, 8, 8, d4_choice, d5_choice), v32, tail5, ap
                    )
                    verify_exact_integer_farkas(degs, cuts, tail5, node["certs_5col"][k5])
                    c5_verified += 1
                    return
                for val in range(sizes[idx] + 1):
                    cur.append(val)
                    rec5(idx + 1, cur, s_deg + val)
                    cur.pop()
            rec5(0, [], 0)
    return {
        "profile": prof,
        "certs_3col_verified": c3_verified,
        "certs_4col_verified": c4_verified,
        "certs_5col_verified": c5_verified,
        "total_leaves_verified": c3_verified + c4_verified + c5_verified,
        "surviving_leaves": 0,
    }


def run_full_verification(
    cert_path: Optional[Path] = None,
    base_cert_path: Optional[Path] = None,
) -> Dict[str, Any]:
    repo_root = Path(__file__).resolve().parent.parent
    cpath = cert_path or (repo_root / "data" / "zar14x20_w136_frontier_12_to_8_certs.json")
    bpath = base_cert_path or base_v.resolve_default_cert_path()
    wrapper = json.loads(cpath.read_text())
    raw_bytes = zlib.decompress(base64.b64decode(wrapper["zlib_b64"]))
    if hashlib.sha256(raw_bytes).hexdigest() != wrapper["uncompressed_sha256"]:
        raise ValueError("SHA-256 mismatch on 12->8 certificate payload")
    payload = json.loads(raw_bytes.decode())
    base_wrap = json.loads(bpath.read_text())
    base_raw = json.loads(zlib.decompress(base64.b64decode(base_wrap["zlib_b64"])).decode())
    base_pn = base_raw["pair_narrow_mir"]
    results: List[Dict[str, Any]] = []
    for prof in ELIMINATED_4_PROFILES:
        results.append(verify_profile_elimination(prof, payload["profiles"][prof], base_pn[prof]))
    remaining = tuple(p for p in base_v.EXPECTED_OPEN_12_PROFILES if p not in set(ELIMINATED_4_PROFILES))
    if remaining != EXPECTED_OPEN_8_PROFILES:
        raise ValueError(f"Remaining frontier mismatch: {remaining}")
    return {
        "status": "VERIFIED_12_TO_8_EXACT_INTEGER_FARKAS",
        "eliminated_profiles_count": len(results),
        "total_w136_eliminated": 508 + len(results),
        "total_w136_kst_profiles": 520,
        "remaining_open_8_profiles": list(remaining),
        "total_exact_farkas_leaves": sum(r["total_leaves_verified"] for r in results),
        "per_profile": results,
        "cert_sha256": wrapper["uncompressed_sha256"],
    }


if __name__ == "__main__":
    print(json.dumps(run_full_verification(), indent=2))
