#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Zero-dependency (100% Python 3 stdlib, zero float, zero ast.Assert, zero byte-36)
length-checked compatibility bridge verifier for Zarankiewicz z(14,20;3,3) w=134
P4 = (8:3,7:8,6:9) tight77 MBF Farkas certificates.

Mirrors the Lean 4 length-checked API without modifying the PR #91 certificate
schema or verify_zar14x20_w134_n8eq3_p4_tight77_20261222.py.

Author: Alp Albayrak (Istanbul, Turkiye)
"""
from __future__ import annotations

import base64
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path
import sys
import time
from typing import Any, Sequence

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_zar14x20_w134_n8eq3_p3orb16_p4orb28_20261221 as v3  # noqa: E402
import verify_zar14x20_w134_n8eq3_p4_tight77_20261222 as p4  # noqa: E402

EXPECTED_PR91_VERIFIER_SHA256 = (
    "14a5698fa2e69afc61a1e8fb7761e404c859dcb7b830c83e6d28e878a6d44fa7"
)
EXPECTED_PR91_CERT_B64_SHA256 = (
    "43d53d51efa85f701bbb9e614d57f6177c232e0260168a22189898e8c4d81ec1"
)


class VerificationError(RuntimeError):
    """Base error raised whenever any bridge check fails closed."""


class LengthMismatchError(VerificationError):
    """Raised when vector lengths disagree in dot product or penalty checks."""


class PenaltyBoundError(VerificationError):
    """Raised when an upper bound is invalid or base_rhs + penalty >= 0."""


def _require_int(value: Any, label: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise VerificationError(f"{label} must be an exact int, got {type(value).__name__}")
    return value


def _require(cond: bool, msg: str, exc_cls: type[VerificationError] = VerificationError) -> None:
    if not cond:
        raise exc_cls(msg)


def dot_int_exact(rcs: Sequence[int], xs: Sequence[int]) -> int:
    """Exact integer dot product that fails closed on any length mismatch."""
    if len(rcs) != len(xs):
        raise LengthMismatchError(
            f"dot_int_exact length mismatch: len(rcs)={len(rcs)} != len(xs)={len(xs)}"
        )
    total = 0
    for idx in range(len(rcs)):
        rc = _require_int(rcs[idx], f"rcs[{idx}]")
        x = _require_int(xs[idx], f"xs[{idx}]")
        total += rc * x
    return total


def check_pointwise_bounded(xs: Sequence[int], ubs: Sequence[int]) -> bool:
    """Check len(xs) == len(ubs) and 0 <= xs[i] <= ubs[i] for every coordinate."""
    if len(xs) != len(ubs):
        raise LengthMismatchError(
            f"check_pointwise_bounded length mismatch: len(xs)={len(xs)} != len(ubs)={len(ubs)}"
        )
    for idx in range(len(xs)):
        x = _require_int(xs[idx], f"xs[{idx}]")
        ub = _require_int(ubs[idx], f"ubs[{idx}]")
        if ub < 0:
            raise PenaltyBoundError(f"Negative upper bound ubs[{idx}]={ub}")
        if x < 0 or x > ub:
            return False
    return True


def mbf_upper_penalty(rcs: Sequence[int], ubs: Sequence[int]) -> int:
    """Exact bounded-variable Farkas penalty sum(ub * (-rc) for rc < 0)."""
    if len(rcs) != len(ubs):
        raise LengthMismatchError(
            f"mbf_upper_penalty length mismatch: len(rcs)={len(rcs)} != len(ubs)={len(ubs)}"
        )
    penalty = 0
    for idx in range(len(rcs)):
        rc = _require_int(rcs[idx], f"rcs[{idx}]")
        ub = _require_int(ubs[idx], f"ubs[{idx}]")
        if ub < 0:
            raise PenaltyBoundError(f"Negative upper bound ubs[{idx}]={ub}")
        if rc < 0:
            penalty += ub * (-rc)
    return penalty


def verify_bounded_mbf_farkas_vector(
    rcs: Sequence[int],
    ubs: Sequence[int],
    base_rhs: int,
    expected_len: int | None = None,
) -> dict[str, int]:
    """Mirror of Lean 4 bounded_mbf_farkas_infeasible_checked.

    Verifies exact vector length equality, non-negative upper bounds, exact
    negative-rc upper-bound penalty accounting, and strict infeasibility
    base_rhs + mbf_upper_penalty(rcs, ubs) < 0.
    """
    base_rhs_int = _require_int(base_rhs, "base_rhs")
    if len(rcs) != len(ubs):
        raise LengthMismatchError(
            f"Farkas vector length mismatch: len(rcs)={len(rcs)} != len(ubs)={len(ubs)}"
        )
    if expected_len is not None:
        exp_len_int = _require_int(expected_len, "expected_len")
        if len(rcs) != exp_len_int:
            raise LengthMismatchError(
                f"Candidate column count mismatch: len(rcs)={len(rcs)} != expected_len={exp_len_int}"
            )
    penalty = mbf_upper_penalty(rcs, ubs)
    total_rhs = base_rhs_int + penalty
    if total_rhs >= 0:
        raise PenaltyBoundError(
            f"Bounded-variable MBF Farkas RHS is not negative: "
            f"base_rhs={base_rhs_int}, penalty={penalty}, total_rhs={total_rhs}"
        )
    neg_rc_count = sum(1 for rc in rcs if rc < 0)
    ub_1_count = sum(1 for ub in ubs if ub == 1)
    ub_2_count = sum(1 for ub in ubs if ub == 2)
    return {
        "len_rcs": len(rcs),
        "neg_rc_count": neg_rc_count,
        "ub_1_vars": ub_1_count,
        "ub_2_vars": ub_2_count,
        "base_rhs": base_rhs_int,
        "penalty": penalty,
        "total_rhs": total_rhs,
    }


def extract_farkas_vectors(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict[str, Any],
    allowed: dict[int, list[int]] | None,
) -> tuple[list[int], list[int], int, dict[int, list[int]], dict[int, int]]:
    """Extract (rcs, ubs, base_rhs, by_w, ub_w_map) from a PR #91 FARKAS cert."""
    _require(isinstance(cert, dict) and cert.get("kind") == "FARKAS", "Expected FARKAS certificate")
    cf = [sum(1 for c in fixed_cols if (c & t) == t) for t in v3.TRIPLES]
    _require(all(v <= 2 for v in cf), "Fixed columns violate K_{3,3}-freeness in FARKAS cert")
    bad_t = [v3.TRIPLES[i] for i, v in enumerate(cf) if v >= 2]
    rem_w = sorted(w for w, cnt in rem_dict.items() if cnt > 0)

    by_w: dict[int, list[int]] = {}
    for w in rem_w:
        src = (
            tuple(sorted(allowed[w]))
            if (allowed and w in allowed and allowed[w] is not None)
            else v3.ALL_MASKS[w]
        )
        ok_list: list[int] = []
        for m in src:
            if any((m & t) == t for t in bad_t):
                continue
            ok = True
            for c in fixed_cols:
                wc = c.bit_count()
                k1, k2 = (w, wc) if w <= wc else (wc, w)
                key = f"{k1}_{k2}"
                if key in ap_eff and (m & c).bit_count() not in ap_eff[key]:
                    ok = False
                    break
            if ok:
                ok_list.append(m)
        by_w[w] = ok_list

    y_eq_raw = cert.get("y_eq")
    _require(isinstance(y_eq_raw, dict), "y_eq must be a dict")
    _require(set(y_eq_raw.keys()) == {str(w) for w in rem_w}, "y_eq keys mismatch rem_w")
    y_eq = {w: _require_int(y_eq_raw[str(w)], f"y_eq[{w}]") for w in rem_w}

    y_ub_list = cert.get("y_ub")
    _require(isinstance(y_ub_list, list), "y_ub must be a list")
    active_triples: list[tuple[int, int]] = []
    seen_ti: set[int] = set()
    base_rhs = 0
    for item in y_ub_list:
        _require(isinstance(item, (list, tuple)) and len(item) == 2, "Invalid y_ub entry")
        ti = _require_int(item[0], "y_ub triple index")
        val = _require_int(item[1], "y_ub dual value")
        _require(
            0 <= ti < len(v3.TRIPLES) and val > 0 and ti not in seen_ti,
            f"Invalid y_ub triple/val {(ti, val)}",
        )
        _require(cf[ti] <= 1, f"y_ub references saturated triple {ti} with cf={cf[ti]}")
        seen_ti.add(ti)
        base_rhs += (2 - cf[ti]) * val
        active_triples.append((v3.TRIPLES[ti], val))

    for w in rem_w:
        base_rhs += rem_dict[w] * y_eq[w]

    rcs: list[int] = []
    ubs: list[int] = []
    ub_w_map: dict[int, int] = {}
    for w in rem_w:
        ub_w = 1 if (f"{w}_{w}" in ap_eff and w not in ap_eff[f"{w}_{w}"]) else 2
        ub_w_map[w] = ub_w
        yw = y_eq[w]
        for m in by_w[w]:
            rc = yw
            for t_mask, val in active_triples:
                if (m & t_mask) == t_mask:
                    rc += val
            rcs.append(rc)
            ubs.append(ub_w)

    return rcs, ubs, base_rhs, by_w, ub_w_map


_ORIG_VERIFY_MBF_CERT_STDLIB = v3.verify_mbf_cert_stdlib


def verify_mbf_cert_length_checked(
    fixed_cols: list[int],
    rem_dict: dict[int, int],
    ap_eff: dict[str, list[int]],
    cert: dict[str, Any],
    allowed: dict[int, list[int]] | None,
    stats: Counter,
    telemetry: list[dict[str, Any]] | None = None,
    upstream_fn: Any = None,
) -> dict[str, Any]:
    """Compatibility adapter wrapping v3.verify_mbf_cert_stdlib with strict checks."""
    _require(isinstance(cert, dict) and "kind" in cert, "Malformed MBF certificate")
    ref_fn = _ORIG_VERIFY_MBF_CERT_STDLIB if upstream_fn is None else upstream_fn
    kind = cert["kind"]
    if kind != "FARKAS":
        ref_fn(fixed_cols, rem_dict, ap_eff, cert, allowed, stats)
        info: dict[str, Any] = {"kind": str(kind)}
        if telemetry is not None:
            telemetry.append(info)
        return info

    rcs, ubs, base_rhs, by_w, ub_w_map = extract_farkas_vectors(
        fixed_cols, rem_dict, ap_eff, cert, allowed
    )
    total_candidate_cols = sum(len(ms) for ms in by_w.values())
    check = verify_bounded_mbf_farkas_vector(
        rcs, ubs, base_rhs, expected_len=total_candidate_cols
    )

    # Cross-check exact agreement with the unmodified upstream stdlib verifier.
    ref_fn(fixed_cols, rem_dict, ap_eff, cert, allowed, stats)

    info = {
        "kind": "FARKAS",
        "ub_w_map": ub_w_map,
        **check,
    }
    if telemetry is not None:
        telemetry.append(info)
    return info


def load_xz_or_b64(path: Path) -> bytes:
    if path.name.endswith(".b64"):
        return base64.b64decode(path.read_text(encoding="ascii"))
    return path.read_bytes()


def verify_bundle_dict_checked(d: dict[str, Any]) -> dict[str, Any]:
    """Verify all 353 P4 tight77 certificates via the length-checked bridge."""
    t0 = time.monotonic_ns()
    telemetry: list[dict[str, Any]] = []
    orig_fn = v3.verify_mbf_cert_stdlib

    def _adapter(
        fixed_cols: list[int],
        rem_dict: dict[int, int],
        ap_eff: dict[str, list[int]],
        cert: dict[str, Any],
        allowed: dict[int, list[int]] | None,
        stats: Counter,
    ) -> None:
        verify_mbf_cert_length_checked(
            fixed_cols, rem_dict, ap_eff, cert, allowed, stats, telemetry=telemetry
        )

    # Temporarily bind v3.verify_mbf_cert_stdlib to the compatibility adapter;
    # inside verify_mbf_cert_length_checked we call the saved orig_fn directly.
    v3.verify_mbf_cert_stdlib = _adapter
    try:
        upstream_res = p4.verify_bundle_dict(d)
    finally:
        v3.verify_mbf_cert_stdlib = orig_fn

    kind_counts = Counter(rec["kind"] for rec in telemetry)
    farkas = [rec for rec in telemetry if rec["kind"] == "FARKAS"]
    total_farkas = len(farkas)
    _require(
        total_farkas == upstream_res["total_farkas_certs_verified"],
        "Bridge FARKAS count disagrees with upstream verifier",
    )
    elapsed_ms = (time.monotonic_ns() - t0) // 1_000_000
    return {
        **upstream_res,
        "bridge_status": "ZAR14X20_MBF_FARKAS_LENGTH_CHECKED_BRIDGE_OK",
        "kind_counts": dict(kind_counts),
        "total_candidate_vars": sum(rec["len_rcs"] for rec in farkas),
        "min_len_rcs": min(rec["len_rcs"] for rec in farkas) if farkas else 0,
        "max_len_rcs": max(rec["len_rcs"] for rec in farkas) if farkas else 0,
        "certs_with_neg_rc": sum(1 for rec in farkas if rec["neg_rc_count"] > 0),
        "certs_with_penalty_gt_0": sum(1 for rec in farkas if rec["penalty"] > 0),
        "certs_with_zero_penalty": sum(1 for rec in farkas if rec["penalty"] == 0),
        "total_neg_rc_vars": sum(rec["neg_rc_count"] for rec in farkas),
        "total_ub1_vars": sum(rec["ub_1_vars"] for rec in farkas),
        "total_ub2_vars": sum(rec["ub_2_vars"] for rec in farkas),
        "certs_with_ub1_weight": sum(1 for rec in farkas if rec["ub_1_vars"] > 0),
        "certs_with_ub2_weight": sum(1 for rec in farkas if rec["ub_2_vars"] > 0),
        "min_base_rhs": min(rec["base_rhs"] for rec in farkas) if farkas else 0,
        "max_base_rhs": max(rec["base_rhs"] for rec in farkas) if farkas else 0,
        "min_penalty": min(rec["penalty"] for rec in farkas) if farkas else 0,
        "max_penalty": max(rec["penalty"] for rec in farkas) if farkas else 0,
        "min_total_rhs": min(rec["total_rhs"] for rec in farkas) if farkas else 0,
        "max_total_rhs": max(rec["total_rhs"] for rec in farkas) if farkas else 0,
        "bridge_elapsed_ms": int(elapsed_ms),
    }


def verify_bundle_bytes_checked(xz_bytes: bytes) -> dict[str, Any]:
    d = json.loads(lzma.decompress(xz_bytes).decode("utf-8"))
    res = verify_bundle_dict_checked(d)
    res["bundle_xz_bytes"] = len(xz_bytes)
    res["bundle_sha256"] = hashlib.sha256(xz_bytes).hexdigest()
    return res


def main() -> int:
    if len(sys.argv) > 1:
        bp = Path(sys.argv[1])
    else:
        cand_b64 = (
            HERE.parent / "data" / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64"
        )
        bp = cand_b64 if cand_b64.is_file() else (
            HERE / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64"
        )
    res = verify_bundle_bytes_checked(load_xz_or_b64(bp))
    print(json.dumps(res, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
