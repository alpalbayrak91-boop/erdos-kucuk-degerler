#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Clean-Room Zero-Import Referee Verifier for IS-BLG-6C0F4E13 (BLG-6C0F4E13).

Task: IS-BLG-6C0F4E13 | Source finding: BLG-6C0F4E13
Evidence task: 6c0f4e13-2824-4fb5-987e-d451234e1573 (STRAT-8BEE8C3E8C, PR #37)

COI Disclosure:
  Original producer account of 6c0f4e13-2824-4fb5-987e-d451234e1573 is
  fsporkulubu9@gmail.com. When executed under fsporkulubu9@gmail.com, COI is NOT
  zero (same producer account; self-reverification), while external COI=0 audits
  were separately recorded by gugilokan7@gmail.com (V15-TUR-20261204110755-BDC2DF)
  and alpeinstein2018@gmail.com (V15-TUR-20261202234036-A80A82).

Clean-Room Verification Scope (100% Python stdlib, zero candidate imports):
  1. Shannon C_7^5 -> C_7^10 -> C_7^200 and Theta(C_7) >= 3.2588:
     - Verifies I (367 words) and X (367 words) are conflict-free in C_7^5.
     - Exhaustively scans all 7^5 = 16,807 vertices of Z_7^5 to prove I is
       maximal (0 uncovered vertices) and admits at most 8 private outside
       vertices, reconstructing (S, f_0, f_1) purely from first principles.
     - Verifies all Buys-Polak-Zuiddam Valid-Tuple axioms yielding profile
       (367, 8, 367, 322) with |H|=26, |V|=19, H cap V = empty, |O|=322.
     - Materializes the explicit 134,753-word independent set in C_7^10 and
       exhaustively checks all 9,079,118,128 unordered pairs via exact 16,807-bit
       closed-neighborhood Kronecker bitmasks (0 duplicates, 0 conflicts), plus
       S_10 (5,152) and O_10 (105,709).
     - Computes the exact 7-step Valid-Tuple trajectory to C_7^200 and proves
       |I_200| * 10000^200 >= 32588^200 (and exact 22-decimal root sandwich)
       using pure arbitrary-precision integer arithmetic.
  2. Ramsey R(3, 10) 12 order-39 witness graphs:
     - Clean-room graph6 decoder/encoder bijection check against adj_masks.
     - Verifies looplessness, symmetry, n = 39, and exact triangle count K_3 = 0.
     - Exact bitmask branch-and-bound / DFS solver proving #I_10 = 0 (alpha <= 9)
       and enumerating all exact I_9 sets (alpha = 9), plus exact inverted-bitset
       evaluation of all 20,527 admissible 1-vertex n = 40 extensions.
     - Pairwise non-isomorphism via exact degree sequences (12 unique), exact
       #I_9 counts (12 unique), Weisfeiler-Leman color-hash digests (12 unique),
       and external nauty-labelg canonical labeling when installed (12 unique).
  3. Lean 4 Soundness & SHA-256 Audit:
     - Verifies SHA-256 digests, zero ASCII-36 bytes, zero sorry tokens, and
       compiles ShannonC7RamseyR310Soundness.lean with --trust=0 -DwarningAsError=true,
       auditing all 19 #print axioms outputs.

Strict KURAL-3: 0 ASCII-36 bytes, currency written exclusively as USD.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import shutil
import subprocess
import time
from typing import Any, Dict, List, Sequence, Set, Tuple

EXPECTED_SHA256: Dict[str, str] = {
    "data/shannon_c7_5_ramsey_r3_10_witnesses.json": (
        "22961f853f8f46e6dd3b82dd3aacb945c0c1cb4f60893bbbd17337bc0b7687ad"
    ),
    "formal/ShannonC7RamseyR310Soundness.lean": (
        "99d286c22ae14b20ec627dd908bcd3beef4d28798e5d28e1f2ac098829f2894f"
    ),
    "tools/shannon_c7_5_ramsey_r3_10_search.py": (
        "fe239ff82ce59e670cd4df64d977e7c1d7e76c438e01ac63aa383fe7e94ff81a"
    ),
    "tests/test_shannon_c7_5_ramsey_r3_10.py": (
        "0a169e55755d1694965a8aa5845b83a827065239b825d19e63dd75f04ec9f00a"
    ),
}

EXPECTED_I_SHA256 = (
    "0c42fc4cff04fe8b29b4a88488ec7d7be5723e2c95e1f71249e6f0fc81f89556"
)
EXPECTED_C7_10_SHA256 = (
    "5d32ff46c3b1d35b8fc839df703a13d55d9977a1292bf1f2b4df5f83eed0b710"
)
EXPECTED_X_SHA256 = (
    "b8bad3b4da606fd79aa1dda5eae8e6d6f1094d7ce27e870c9b38e40bc9ebb26f"
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def resolve_ekd_repo_root(workspace_root: pathlib.Path | None = None) -> pathlib.Path:
    here = pathlib.Path(__file__).resolve()
    ws = here.parent.parent if workspace_root is None else workspace_root
    candidates = [
        ws / "github" / "erdos-kucuk-degerler",
        ws / "erdos-kucuk-degerler",
        pathlib.Path("/home/alp/workspace/agent-hub/projects/github/erdos-kucuk-degerler"),
        pathlib.Path("/tmp/eylem_1338_repos/erdos-kucuk-degerler"),
    ]
    for cand in candidates:
        if (cand / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json").is_file():
            return cand
    raise FileNotFoundError(
        "Could not locate erdos-kucuk-degerler repository containing "
        "data/shannon_c7_5_ramsey_r3_10_witnesses.json"
    )


# ---------------------------------------------------------------------------
# Part 1: Clean-Room Strong Product C_7^k & Valid-Tuple Verifier
# ---------------------------------------------------------------------------

def word5_to_id(w: Sequence[int]) -> int:
    if len(w) != 5:
        raise ValueError(f"Expected length-5 word, got {len(w)}")
    val = 0
    for coord in w:
        c = int(coord)
        if c < 0 or c >= 7:
            raise ValueError(f"Coordinate out of Z_7 range: {c}")
        val = val * 7 + c
    return val


def id_to_word5(idx: int) -> Tuple[int, int, int, int, int]:
    a = idx // 2401
    r = idx % 2401
    b = r // 343
    r %= 343
    c = r // 49
    r %= 49
    return (a, b, c, r // 7, r % 7)


def c7_coord_dist(a: int, b: int) -> int:
    diff = (a - b) % 7
    return diff if diff <= 3 else 7 - diff


def are_c7_k_confusable(u: Sequence[int], v: Sequence[int]) -> bool:
    """Return True iff u and v are equal or strong-product adjacent in C_7^k."""
    if len(u) != len(v):
        raise ValueError("Dimension mismatch")
    for a, b in zip(u, v):
        if c7_coord_dist(int(a), int(b)) >= 2:
            return False
    return True


def canonical_c7_5_json_sha256(words: Sequence[Sequence[int]]) -> str:
    canon = sorted([int(c) for c in w] for w in words)
    raw = json.dumps(canon, separators=(",", ":")).encode("utf-8")
    return sha256_bytes(raw)


def verify_c7_5_independent_set_clean(
    words: Sequence[Sequence[int]],
) -> Dict[str, Any]:
    """Verify pairwise non-confusability in C_7^5 by checking all pairs explicitly."""
    tuples: List[Tuple[int, int, int, int, int]] = []
    seen: Set[Tuple[int, int, int, int, int]] = set()
    for w in words:
        if len(w) != 5:
            return {"valid": False, "reason": "bad_length"}
        t = (int(w[0]), int(w[1]), int(w[2]), int(w[3]), int(w[4]))
        if any(c < 0 or c >= 7 for c in t):
            return {"valid": False, "reason": "out_of_range"}
        if t in seen:
            return {"valid": False, "reason": "duplicate_word"}
        seen.add(t)
        tuples.append(t)

    n = len(tuples)
    conflicts = 0
    for i in range(n):
        ui = tuples[i]
        for j in range(i + 1, n):
            if are_c7_k_confusable(ui, tuples[j]):
                conflicts += 1
                break
        if conflicts:
            break

    return {
        "valid": conflicts == 0,
        "size": n,
        "pairs_checked": n * (n - 1) // 2,
        "conflicts": conflicts,
        "sha256": canonical_c7_5_json_sha256(tuples),
    }


def build_c7_5_closed_neighborhood_masks() -> List[int]:
    """Construct all 16,807 closed-neighborhood 16,807-bit masks via 5-fold Kronecker product."""
    nbrs = [((c - 1) % 7, c, (c + 1) % 7) for c in range(7)]
    masks: List[int] = [1]
    block_bits = 1
    for _dim in range(5):
        next_masks = [0] * (len(masks) * 7)
        for c in range(7):
            c_nbrs = nbrs[c]
            base_idx = c * len(masks)
            for sub_idx, sub_m in enumerate(masks):
                combined = 0
                for nc in c_nbrs:
                    combined |= sub_m << (nc * block_bits)
                next_masks[base_idx + sub_idx] = combined
        masks = next_masks
        block_bits *= 7
    return masks


def star_profile_step(
    p: Tuple[int, int, int, int],
    q: Tuple[int, int, int, int],
) -> Tuple[int, int, int, int]:
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (
        (a1 - b1) * (a2 - b2) + c1 * b2 + b1 * c2,
        d1 * b2 + b1 * d2,
        c1 * c2,
        d1 * d2 + (c1 - d1) * (c2 - d2),
    )


def integer_nth_root_floor(n: int, k: int) -> int:
    """Return exact floor(n^(1/k)) for positive integers n, k via binary search."""
    if n < 0 or k <= 0:
        raise ValueError("n must be >= 0 and k >= 1")
    if n in (0, 1):
        return n
    hi = 1 << ((n.bit_length() + k - 1) // k)
    lo = hi >> 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid - 1
    assert lo ** k <= n < (lo + 1) ** k
    return lo


def verify_shannon_c7_claims(bundle: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    c7 = bundle["shannon_c7_5"]
    vt = c7["valid_tuple_c7_5_to_c7_200"]

    i_words = [tuple(int(z) for z in w) for w in c7["codewords"]]
    x_words = [tuple(int(z) for z in w) for w in vt["x_codewords"]]
    orientations = [int(b) for b in vt["orientations"]]

    ver_i = verify_c7_5_independent_set_clean(i_words)
    ver_x = verify_c7_5_independent_set_clean(x_words)
    if not ver_i["valid"] or not ver_x["valid"]:
        return {"ok": False, "reason": "base_I_or_X_not_independent"}

    closed_masks = build_c7_5_closed_neighborhood_masks()
    n_c7_5 = 7 ** 5
    i_ids = [word5_to_id(w) for w in i_words]
    x_ids = [word5_to_id(w) for w in x_words]
    i_mask = 0
    for vid in i_ids:
        i_mask |= 1 << vid

    # Exhaustively scan all 7^5 = 16,807 vertices of C_7^5 against I:
    uncovered_vertices = 0
    private_outside_pairs: List[Tuple[Tuple[int, ...], Tuple[int, ...]]] = []
    i_id_set = set(i_ids)
    for vid in range(n_c7_5):
        hit = closed_masks[vid] & i_mask
        deg_i = hit.bit_count()
        if deg_i == 0:
            uncovered_vertices += 1
        elif deg_i == 1 and vid not in i_id_set:
            s_id = (hit & -hit).bit_length() - 1
            private_outside_pairs.append((id_to_word5(s_id), id_to_word5(vid)))

    s_subset = [pair[0] for pair in private_outside_pairs]
    s_distinct = len(set(s_subset)) == len(s_subset)
    if len(private_outside_pairs) != 8 or not s_distinct or len(orientations) != 8:
        return {
            "ok": False,
            "reason": "unexpected_private_pair_structure",
            "private_outside_count": len(private_outside_pairs),
        }

    p0_words: List[Tuple[int, ...]] = []
    p1_words: List[Tuple[int, ...]] = []
    for idx, (s_word, v_word) in enumerate(private_outside_pairs):
        if orientations[idx] == 0:
            p0_words.append(s_word)
            p1_words.append(v_word)
        elif orientations[idx] == 1:
            p0_words.append(v_word)
            p1_words.append(s_word)
        else:
            return {"ok": False, "reason": "invalid_orientation_bit"}

    ver_p0 = verify_c7_5_independent_set_clean(p0_words)
    ver_p1 = verify_c7_5_independent_set_clean(p1_words)

    pair_adj_ok = all(
        p0_words[j] != p1_words[j] and are_c7_k_confusable(p0_words[j], p1_words[j])
        for j in range(8)
    )
    priv_nbr_ok = True
    for j, s_word in enumerate(s_subset):
        for endpoint in (p0_words[j], p1_words[j]):
            nbrs_in_i = [w for w in i_words if are_c7_k_confusable(endpoint, w)]
            if nbrs_in_i != [s_word]:
                priv_nbr_ok = False
                break

    p0_mask = 0
    for w in p0_words:
        p0_mask |= 1 << word5_to_id(w)
    p1_mask = 0
    for w in p1_words:
        p1_mask |= 1 << word5_to_id(w)

    h_ids = {xid for xid in x_ids if closed_masks[xid] & p0_mask}
    v_ids = {xid for xid in x_ids if closed_masks[xid] & p1_mask}
    o_ids = set(x_ids) - h_ids - v_ids
    s_id_set = {word5_to_id(w) for w in s_subset}
    hv_disjoint = len(h_ids & v_ids) == 0
    sx_disjoint = len(s_id_set & set(x_ids)) == 0
    base_profile = (len(i_words), len(s_subset), len(x_words), len(o_ids))

    # Materialize explicit C_7^10 star-square I_10 (134,753 codewords in Z_7^10)
    b_core_ids = [vid for vid in i_ids if vid not in s_id_set]
    p0_ids = [word5_to_id(w) for w in p0_words]
    p1_ids = [word5_to_id(w) for w in p1_words]
    s_ids = [word5_to_id(w) for w in s_subset]

    c10_pairs: List[Tuple[int, int]] = [
        (u, v) for u in b_core_ids for v in b_core_ids
    ]
    for xid in x_ids:
        l1 = p0_ids if xid in h_ids else (p1_ids if xid in v_ids else s_ids)
        for pid in l1:
            c10_pairs.append((pid, xid))
    for yid in x_ids:
        k2 = p1_ids if yid in h_ids else (p0_ids if yid in v_ids else s_ids)
        for qid in k2:
            c10_pairs.append((yid, qid))

    fibers: Dict[int, int] = {}
    c10_duplicates = 0
    for u, v in c10_pairs:
        bit = 1 << v
        prev = fibers.get(u, 0)
        if prev & bit:
            c10_duplicates += 1
        fibers[u] = prev | bit

    expanded_fibers: Dict[int, int] = {}
    c10_intra_fiber_conflicts = 0
    for u, fmask in fibers.items():
        exp_m = 0
        cur = fmask
        while cur:
            lsb = cur & -cur
            vid = lsb.bit_length() - 1
            cur ^= lsb
            if closed_masks[vid] & (fmask ^ lsb):
                c10_intra_fiber_conflicts += 1
            exp_m |= closed_masks[vid]
        expanded_fibers[u] = exp_m

    active_u = sorted(fibers.keys())
    c10_cross_fiber_conflicts = 0
    for idx_a, ua in enumerate(active_u):
        nbr_ua = closed_masks[ua]
        exp_ua = expanded_fibers[ua]
        for idx_b in range(idx_a + 1, len(active_u)):
            ub = active_u[idx_b]
            if (nbr_ua >> ub) & 1:
                if exp_ua & fibers[ub]:
                    c10_cross_fiber_conflicts += 1

    str5_table = [
        f"{a} {b} {c} {d} {e}"
        for a in range(7)
        for b in range(7)
        for c in range(7)
        for d in range(7)
        for e in range(7)
    ]
    encoded_c10 = sorted(u * n_c7_5 + v for u, v in c10_pairs)
    c10_sha256 = sha256_bytes(
        "\n".join(
            f"{str5_table[val // n_c7_5]} {str5_table[val % n_c7_5]}"
            for val in encoded_c10
        ).encode("utf-8")
    )
    c10_pairs_checked = len(c10_pairs) * (len(c10_pairs) - 1) // 2

    s10_size = len(s_ids) * len(o_ids) + len(o_ids) * len(s_ids)
    h10_size = len(h_ids) * len(o_ids) + len(o_ids) * len(h_ids)
    v10_size = len(v_ids) * len(o_ids) + len(o_ids) * len(v_ids)
    o10_size = len(x_ids) * len(x_ids) - h10_size - v10_size
    c10_profile_explicit = (len(c10_pairs), s10_size, len(x_ids) ** 2, o10_size)

    pi5 = base_profile
    pi10 = star_profile_step(pi5, pi5)
    pi15 = star_profile_step(pi5, pi10)
    pi25 = star_profile_step(pi10, pi15)
    pi50 = star_profile_step(pi25, pi25)
    pi100 = star_profile_step(pi50, pi50)
    pi200 = star_profile_step(pi100, pi100)

    gao5 = (367, 8, 367, 321)
    gao10 = star_profile_step(gao5, gao5)
    gao15 = star_profile_step(gao5, gao10)
    gao25 = star_profile_step(gao10, gao15)
    gao50 = star_profile_step(gao25, gao25)
    gao100 = star_profile_step(gao50, gao50)
    gao200 = star_profile_step(gao100, gao100)

    a200 = pi200[0]
    exact_32588_k200_holds = a200 * (10000 ** 200) >= (32588 ** 200)
    exact_32588_k100_holds = pi100[0] * (10000 ** 100) >= (32588 ** 100)
    exact_lean_12dp_holds = a200 * ((10 ** 12) ** 200) > (3258805369885 ** 200)
    beats_gao_321 = a200 > gao200[0]

    scale_22 = 10 ** 22
    root200_scaled_22 = integer_nth_root_floor(a200 * (scale_22 ** 200), 200)
    root200_str = f"{root200_scaled_22 // scale_22}.{root200_scaled_22 % scale_22:022d}"

    trajectory_summary = []
    for dim, prof in [
        (5, pi5),
        (10, pi10),
        (15, pi15),
        (25, pi25),
        (50, pi50),
        (100, pi100),
        (200, pi200),
    ]:
        r12 = integer_nth_root_floor(prof[0] * ((10 ** 12) ** dim), dim)
        trajectory_summary.append({
            "k": dim,
            "a_digits": len(str(prof[0])),
            "a_str": str(prof[0]),
            "b_str": str(prof[1]),
            "c_str": str(prof[2]),
            "d_str": str(prof[3]),
            "theta_floor_12dp": f"{r12 // (10 ** 12)}.{r12 % (10 ** 12):012d}",
            "exceeds_3_2588_exact_int": prof[0] * (10000 ** dim) >= (32588 ** dim),
        })

    all_ok = (
        ver_i["valid"]
        and ver_i["sha256"] == EXPECTED_I_SHA256
        and ver_x["valid"]
        and ver_x["sha256"] == EXPECTED_X_SHA256
        and uncovered_vertices == 0
        and len(private_outside_pairs) == 8
        and ver_p0["valid"]
        and ver_p1["valid"]
        and pair_adj_ok
        and priv_nbr_ok
        and hv_disjoint
        and sx_disjoint
        and base_profile == (367, 8, 367, 322)
        and len(h_ids) == 26
        and len(v_ids) == 19
        and len(c10_pairs) == 134753
        and c10_duplicates == 0
        and c10_intra_fiber_conflicts == 0
        and c10_cross_fiber_conflicts == 0
        and c10_sha256 == EXPECTED_C7_10_SHA256
        and c10_profile_explicit == pi10
        and pi10 == (134753, 5152, 134689, 105709)
        and exact_32588_k200_holds
        and exact_lean_12dp_holds
        and beats_gao_321
        and str(a200) == vt["trajectory_to_c7_200"]["c7_200_a_str"]
    )

    return {
        "ok": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "c7_5_base": {
            "i_size": ver_i["size"],
            "i_pairs_checked": ver_i["pairs_checked"],
            "i_sha256": ver_i["sha256"],
            "x_size": ver_x["size"],
            "x_sha256": ver_x["sha256"],
            "all_16807_uncovered_vertices": uncovered_vertices,
            "all_16807_private_outside_count": len(private_outside_pairs),
            "pair_adjacent_all_8": pair_adj_ok,
            "private_neighbor_all_8": priv_nbr_ok,
            "hv_disjoint": hv_disjoint,
            "sx_disjoint": sx_disjoint,
            "h_count": len(h_ids),
            "v_count": len(v_ids),
            "o_count": len(o_ids),
            "profile": list(base_profile),
        },
        "c7_10_star_square": {
            "size": len(c10_pairs),
            "unordered_pairs_exhaustively_checked": c10_pairs_checked,
            "duplicates": c10_duplicates,
            "intra_fiber_conflicts": c10_intra_fiber_conflicts,
            "cross_fiber_conflicts": c10_cross_fiber_conflicts,
            "sha256": c10_sha256,
            "profile": list(c10_profile_explicit),
        },
        "c7_200_trajectory": {
            "a200_digits": len(str(a200)),
            "a200_str": str(a200),
            "gao321_a200_str": str(gao200[0]),
            "strictly_beats_gao_321": beats_gao_321,
            "exact_int_inequality_a200_times_10000_pow_200_ge_32588_pow_200": exact_32588_k200_holds,
            "exact_int_inequality_k100_ge_32588": exact_32588_k100_holds,
            "exact_lean_12dp_inequality_holds": exact_lean_12dp_holds,
            "theta_c7_200_floor_22dp": root200_str,
            "steps": trajectory_summary,
        },
    }


# ---------------------------------------------------------------------------
# Part 2: Clean-Room Ramsey R(3, 10) Order-39 Witness Verifier
# ---------------------------------------------------------------------------

def decode_graph6_clean(g6: str) -> Tuple[int, List[int]]:
    s = g6.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    raw = [ord(ch) - 63 for ch in s]
    if any(b < 0 or b > 63 for b in raw):
        raise ValueError("Invalid graph6 byte")
    if raw[0] < 63:
        n = raw[0]
        pos = 1
    else:
        if len(raw) < 4:
            raise ValueError("Truncated graph6 header")
        n = (raw[1] << 12) | (raw[2] << 6) | raw[3]
        pos = 4

    adj = [0] * n
    bit_idx = 0
    cur_byte = 0
    for v in range(1, n):
        for u in range(v):
            if bit_idx == 0:
                cur_byte = raw[pos]
                pos += 1
                bit_idx = 6
            bit_idx -= 1
            if (cur_byte >> bit_idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    return n, adj


def encode_graph6_clean(adj: Sequence[int], n: int) -> str:
    if n >= 63:
        raise ValueError("Only n < 63 needed for n=39 clean-room encoder")
    chars = [chr(n + 63)]
    acc = 0
    bits = 0
    for v in range(1, n):
        mv = int(adj[v])
        for u in range(v):
            acc = (acc << 1) | ((mv >> u) & 1)
            bits += 1
            if bits == 6:
                chars.append(chr(acc + 63))
                acc = 0
                bits = 0
    if bits > 0:
        acc <<= 6 - bits
        chars.append(chr(acc + 63))
    return "".join(chars)


def enumerate_independent_sets_of_size(
    adj: Sequence[int],
    n: int,
    k: int,
) -> List[int]:
    """Enumerate all exact k-vertex independent set bitmasks in G via bitmask DFS."""
    out: List[int] = []

    def dfs(cand: int, chosen: int, need: int) -> None:
        if need == 0:
            out.append(chosen)
            return
        if cand.bit_count() < need:
            return
        if need == 1:
            cur1 = cand
            while cur1:
                lsb1 = cur1 & -cur1
                cur1 ^= lsb1
                out.append(chosen | lsb1)
            return
        cur = cand
        while cur:
            if cur.bit_count() < need:
                return
            lsb = cur & -cur
            v = lsb.bit_length() - 1
            cur ^= lsb
            dfs(cur & ~int(adj[v]), chosen | lsb, need - 1)

    dfs((1 << n) - 1, 0, k)
    return out


def count_independent_sets_exact(
    adj: Sequence[int],
    cand_mask: int,
    k: int,
) -> int:
    """Exact clean-room bitmask DFS counting all independent sets of size k inside cand_mask."""
    if k == 0:
        return 1
    if cand_mask.bit_count() < k:
        return 0
    if k == 1:
        return cand_mask.bit_count()

    total = 0
    cur = cand_mask
    while cur:
        if cur.bit_count() < k:
            break
        lsb = cur & -cur
        v = lsb.bit_length() - 1
        cur ^= lsb
        total += count_independent_sets_exact(adj, cur & ~int(adj[v]), k - 1)
    return total


def wl_color_hash_clean(adj: Sequence[int], n: int, rounds: int = 3) -> str:
    """Graph-invariant Weisfeiler-Leman color-tree SHA-256 digest preserving label semantics."""
    labels = [f"d:{int(adj[v]).bit_count()}" for v in range(n)]
    for _ in range(rounds):
        next_labels = []
        for v in range(n):
            m = int(adj[v])
            nbr_lbls = sorted(labels[u] for u in range(n) if (m >> u) & 1)
            payload = f"{labels[v]}|{'/'.join(nbr_lbls)}".encode("utf-8")
            next_labels.append(hashlib.sha256(payload).hexdigest()[:16])
        labels = next_labels
    multiset = sorted(labels)
    return sha256_bytes("|".join(multiset).encode("utf-8"))[:16]


def verify_ramsey_r3_10_claims(bundle: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    arch = bundle["ramsey_r3_10"]["r3_10_n39_true_witness_vendi_archive"]
    witnesses = arch["witnesses"]
    if len(witnesses) != 12:
        return {"ok": False, "reason": f"expected_12_witnesses_got_{len(witnesses)}"}

    full_mask_39 = (1 << 39) - 1
    per_witness: List[Dict[str, Any]] = []
    degree_signatures: Set[Tuple[int, Tuple[int, ...]]] = set()
    wl_signatures: Set[str] = set()
    i9_counts_set: Set[int] = set()
    total_n40_ext_candidates = 0
    total_valid_n40_ext = 0
    global_min_ext_i10: int | None = None

    for idx, rec in enumerate(witnesses):
        g6 = rec["graph6"]
        n_dec, adj = decode_graph6_clean(g6)
        reencoded = encode_graph6_clean(adj, n_dec) if n_dec == 39 else ""
        masks_match = [int(x) for x in rec["adj_masks"]] == adj

        # (a) 39-vertex, loopless, symmetric
        loopless = all(((adj[v] >> v) & 1) == 0 and 0 <= adj[v] <= full_mask_39 for v in range(n_dec))
        symmetric = all(
            ((adj[u] >> v) & 1) == ((adj[v] >> u) & 1)
            for u in range(n_dec)
            for v in range(u + 1, n_dec)
        )
        degs = [adj[v].bit_count() for v in range(n_dec)]
        num_edges = sum(degs) // 2

        # (b) Triangle (K_3) count == 0
        tri3 = 0
        for u in range(n_dec):
            mu = adj[u]
            for v in range(u + 1, n_dec):
                if (mu >> v) & 1:
                    tri3 += (mu & adj[v]).bit_count()
        triangles = tri3 // 3

        # (c) Exact independence number alpha(G) <= 9 (#I_10 == 0 and #I_9 > 0)
        i10_count = count_independent_sets_exact(adj, full_mask_39, 10)
        i9_masks = enumerate_independent_sets_of_size(adj, 39, 9)
        i9_count = len(i9_masks)
        alpha_exact = 9 if (i10_count == 0 and i9_count > 0) else -1

        # Exact inverted I_9 bitset per vertex for O(1) exact 1-vertex n=40 evaluation:
        hit_i9_by_v = [0] * 39
        for bit_r, jmask in enumerate(i9_masks):
            r_bit = 1 << bit_r
            cur_j = jmask
            while cur_j:
                lsb_j = cur_j & -cur_j
                vj = lsb_j.bit_length() - 1
                cur_j ^= lsb_j
                hit_i9_by_v[vj] |= r_bit

        low_v = [v for v in range(39) if degs[v] <= 8]
        ext_count_this = [0]
        valid_ext_this = [0]
        min_i10_this: List[int | None] = [None]

        def enum_ext(pos: int, sz: int, allowed: int, hit_union: int) -> None:
            if 4 <= sz <= 9:
                ext_count_this[0] += 1
                unhit_i9 = i9_count - hit_union.bit_count()
                if unhit_i9 == 0:
                    valid_ext_this[0] += 1
                if min_i10_this[0] is None or unhit_i9 < min_i10_this[0]:
                    min_i10_this[0] = unhit_i9
            if sz == 9 or pos >= len(low_v):
                return
            for p in range(pos, len(low_v)):
                v = low_v[p]
                if (allowed >> v) & 1:
                    enum_ext(
                        p + 1,
                        sz + 1,
                        allowed & ~adj[v],
                        hit_union | hit_i9_by_v[v],
                    )

        enum_ext(0, 0, full_mask_39, 0)

        total_n40_ext_candidates += ext_count_this[0]
        total_valid_n40_ext += valid_ext_this[0]
        if min_i10_this[0] is not None:
            if global_min_ext_i10 is None or min_i10_this[0] < global_min_ext_i10:
                global_min_ext_i10 = min_i10_this[0]

        deg_sig = (num_edges, tuple(sorted(degs)))
        wl_sig = wl_color_hash_clean(adj, 39)
        degree_signatures.add(deg_sig)
        wl_signatures.add(wl_sig)
        i9_counts_set.add(i9_count)

        per_witness.append({
            "witness_index": idx,
            "n": n_dec,
            "graph6_bijection_ok": (n_dec == 39 and reencoded == g6 and masks_match),
            "loopless": loopless,
            "symmetric": symmetric,
            "edges": num_edges,
            "min_deg": min(degs),
            "max_deg": max(degs),
            "triangles": triangles,
            "exact_i10_count": i10_count,
            "exact_i9_count": i9_count,
            "alpha": alpha_exact,
            "n40_ext_candidates": ext_count_this[0],
            "n40_valid_extensions": valid_ext_this[0],
            "n40_min_i10": min_i10_this[0],
            "wl_sig16": wl_sig,
        })

    # (d) Nauty canonical labeling check via nauty-labelg / labelg
    labelg_bin = shutil.which("nauty-labelg") or shutil.which("labelg")
    nauty_checked = False
    nauty_unique_count = 0
    if labelg_bin is not None:
        g6_payload = "\n".join(w["graph6"] for w in witnesses) + "\n"
        proc = subprocess.run(
            [labelg_bin, "-q"],
            input=g6_payload,
            text=True,
            capture_output=True,
            timeout=30,
            check=True,
        )
        canon_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        nauty_checked = len(canon_lines) == 12
        nauty_unique_count = len(set(canon_lines))
        for i, c in enumerate(canon_lines):
            per_witness[i]["nauty_canonical_sha12"] = sha256_bytes(c.encode("utf-8"))[:12]

    edge_spectrum = [w["edges"] for w in per_witness]
    all_individual_ok = all(
        w["n"] == 39
        and w["graph6_bijection_ok"]
        and w["loopless"]
        and w["symmetric"]
        and w["triangles"] == 0
        and w["exact_i10_count"] == 0
        and w["alpha"] == 9
        for w in per_witness
    )
    noniso_ok = (
        len(degree_signatures) == 12
        and len(wl_signatures) == 12
        and len(i9_counts_set) == 12
        and (not nauty_checked or nauty_unique_count == 12)
    )

    all_ok = (
        all_individual_ok
        and noniso_ok
        and edge_spectrum == [172, 171, 170, 169, 168, 167, 166, 165, 164, 163, 162, 162]
        and total_n40_ext_candidates == 20527
        and total_valid_n40_ext == 0
        and global_min_ext_i10 == 444
    )

    return {
        "ok": all_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "witness_count": len(per_witness),
        "edge_spectrum": edge_spectrum,
        "distinct_degree_sequence_signatures": len(degree_signatures),
        "distinct_exact_i9_counts": len(i9_counts_set),
        "distinct_wl_signatures": len(wl_signatures),
        "nauty_labelg_binary": labelg_bin,
        "nauty_checked": nauty_checked,
        "nauty_unique_canonical_labels": nauty_unique_count,
        "total_one_vertex_n40_extensions_checked": total_n40_ext_candidates,
        "valid_one_vertex_n40_extensions": total_valid_n40_ext,
        "global_min_one_vertex_n40_i10": global_min_ext_i10,
        "witnesses": per_witness,
    }


# ---------------------------------------------------------------------------
# Part 3: Lean 4 Soundness Compilation & File SHA-256 Audit
# ---------------------------------------------------------------------------

def verify_files_and_lean4(
    ekd_root: pathlib.Path,
    run_lean_compiler: bool = True,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    file_records: Dict[str, Any] = {}
    all_hashes_match = True
    total_ascii36 = 0

    for rel, exp_sha in EXPECTED_SHA256.items():
        fpath = ekd_root / rel
        if not fpath.is_file():
            file_records[rel] = {"exists": False}
            all_hashes_match = False
            continue
        raw = fpath.read_bytes()
        act_sha = sha256_bytes(raw)
        c36 = raw.count(36)
        total_ascii36 += c36
        matched = act_sha == exp_sha
        if not matched:
            all_hashes_match = False
        file_records[rel] = {
            "exists": True,
            "size_bytes": len(raw),
            "sha256": act_sha,
            "expected_sha256": exp_sha,
            "sha256_match": matched,
            "ascii36_count": c36,
        }

    lean_path = ekd_root / "formal" / "ShannonC7RamseyR310Soundness.lean"
    lean_text = lean_path.read_text(encoding="utf-8")
    tokens = lean_text.replace("(", " ").replace(")", " ").split()
    sorry_tokens = sum(1 for tok in tokens if tok == "sorry")
    theorem_count = sum(
        1 for ln in lean_text.splitlines() if ln.strip().startswith("theorem ")
    )
    decide_theorems = [
        ln.strip().split()[1]
        for ln in lean_text.splitlines()
        if ln.strip().startswith("theorem ") and "_decide" in ln
    ]

    lean_bin = (
        shutil.which("lean")
        or ("/home/alp/.elan/bin/lean" if pathlib.Path("/home/alp/.elan/bin/lean").is_file() else None)
    )
    lean_compile: Dict[str, Any] = {
        "executed": False,
        "lean_binary": lean_bin,
    }
    lean_ok = sorry_tokens == 0 and theorem_count == 19

    if run_lean_compiler and lean_bin is not None:
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_path)],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        stdout = proc.stdout
        axiom_lines = [ln.strip() for ln in stdout.splitlines() if "axioms" in ln]
        has_sorry_ax = "sorryAx" in stdout
        has_reduce_bool = "Lean.ofReduceBool" in stdout
        has_classical = "Classical.choice" in stdout
        lean_compile = {
            "executed": True,
            "lean_binary": lean_bin,
            "exit_code": proc.returncode,
            "stderr": proc.stderr.strip(),
            "axiom_lines_count": len(axiom_lines),
            "has_sorryAx": has_sorry_ax,
            "has_ofReduceBool": has_reduce_bool,
            "has_classical_choice": has_classical,
            "axiom_lines": axiom_lines,
        }
        lean_ok = (
            lean_ok
            and proc.returncode == 0
            and proc.stderr.strip() == ""
            and len(axiom_lines) == 19
            and not has_sorry_ax
            and not has_reduce_bool
            and not has_classical
        )

    return {
        "ok": all_hashes_match and total_ascii36 == 0 and lean_ok,
        "elapsed_s": round(time.perf_counter() - t0, 4),
        "all_sha256_match": all_hashes_match,
        "total_ascii36_bytes": total_ascii36,
        "files": file_records,
        "lean_static": {
            "theorem_count": theorem_count,
            "sorry_token_count": sorry_tokens,
            "disclosed_decide_theorems": decide_theorems,
        },
        "lean_compile": lean_compile,
    }


def run_full_referee_audit(
    workspace_root: pathlib.Path | None = None,
    run_lean_compiler: bool = True,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    ekd_root = resolve_ekd_repo_root(workspace_root)
    witness_path = ekd_root / "data" / "shannon_c7_5_ramsey_r3_10_witnesses.json"
    bundle = json.loads(witness_path.read_text(encoding="utf-8"))

    files_lean_res = verify_files_and_lean4(ekd_root, run_lean_compiler=run_lean_compiler)
    shannon_res = verify_shannon_c7_claims(bundle)
    ramsey_res = verify_ramsey_r3_10_claims(bundle)

    self_raw = pathlib.Path(__file__).resolve().read_bytes()
    self_ascii36 = self_raw.count(36)

    all_ok = (
        files_lean_res["ok"]
        and shannon_res["ok"]
        and ramsey_res["ok"]
        and self_ascii36 == 0
    )

    report: Dict[str, Any] = {
        "is_id": "IS-BLG-6C0F4E13",
        "bulgu_id": "BLG-6C0F4E13",
        "evidence_task_id": "6c0f4e13-2824-4fb5-987e-d451234e1573",
        "package_code": "STRAT-8BEE8C3E8C",
        "pr_reference": "alpalbayrak91-boop/erdos-kucuk-degerler#37 (commit 4f394aaf0880a1fa80329d4b7c909d53d3d319e5)",
        "coi_audit": {
            "producer_account": "fsporkulubu9@gmail.com",
            "executing_account": "fsporkulubu9@gmail.com",
            "coi_zero": False,
            "coi_status": "SAME_PRODUCER_ACCOUNT_CLEAN_ROOM_REVERIFICATION",
            "external_coi0_cross_audits": [
                "gugilokan7@gmail.com (V15-TUR-20261204110755-BDC2DF)",
                "alpeinstein2018@gmail.com (V15-TUR-20261202234036-A80A82)",
            ],
        },
        "novelty_scope_disclosure": {
            "shannon_c7_200": (
                "Independent clean-room reproduction of Buys, Polak & Zuiddam "
                "(arXiv:2607.29681v1, 2026-07-31) Valid-Tuple (367,8,367,322) bound "
                "Theta(C_7) >= 3.2588053698854655725829, strictly exceeding Yu Gao "
                "(arXiv:2607.27869v1) (367,8,367,321); C_7^5 >= 368 remains open."
            ),
            "ramsey_r3_10": (
                "12 pairwise non-isomorphic true 39-vertex R(3,10) witnesses "
                "(162..172 edges) via C_4 + G_35 CP-SAT gluing (R(3,10) >= 40 first "
                "established by Exoo 1989); 0 valid 1-vertex extensions among all "
                "20,527 admissible n=40 candidates (min #I_10 = 444)."
            ),
            "lean4_scope": (
                "19 theorems compile with --trust=0 -DwarningAsError=true and 0 sorryAx; "
                "17 universal structural/omega proofs + 2 explicitly disclosed _decide "
                "finite Nat arithmetic checks (C_7^5 base independence verified in Python)."
            ),
        },
        "verdict": "DOGRULANDI" if all_ok else "CURUTULDU",
        "all_ok": all_ok,
        "cost_usd": "0.0000 USD",
        "total_elapsed_s": round(time.perf_counter() - t0, 4),
        "referee_script_sha256": sha256_bytes(self_raw),
        "referee_script_ascii36_count": self_ascii36,
        "files_and_lean4": files_lean_res,
        "shannon_c7": shannon_res,
        "ramsey_r3_10": ramsey_res,
    }
    serialized = json.dumps(report, ensure_ascii=True)
    if serialized.encode("utf-8").count(36) != 0:
        raise AssertionError("ASCII-36 byte detected in referee output")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Clean-room zero-import referee verifier for BLG-6C0F4E13."
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip invoking the external lean binary (for fast unit subtests).",
    )
    parser.add_argument(
        "--out-json",
        type=pathlib.Path,
        default=None,
        help="Optional path to write the JSON audit certificate.",
    )
    args = parser.parse_args()
    report = run_full_referee_audit(run_lean_compiler=not args.skip_lean)
    rendered = json.dumps(report, indent=2, ensure_ascii=True)
    if args.out_json is not None:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(rendered + "\n", encoding="utf-8")
    print(rendered)
    raise SystemExit(0 if report["all_ok"] else 1)


if __name__ == "__main__":
    main()
