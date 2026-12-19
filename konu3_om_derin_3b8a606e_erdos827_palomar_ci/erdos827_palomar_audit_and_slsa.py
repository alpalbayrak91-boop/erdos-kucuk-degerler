#!/usr/bin/env python3
"""
KONU-3-LEAN4-META-DENETIM | Paket: FLEX-OM-DERIN-3B8A606E
Erdos Problem #827 (Erdos827.erdos_827.variants.n_four_le & Erdos827.n_four_ge_seven)
Independent Multi-Engine Mathematical Verifier (Exact Rational + SymPy + Z3 SMT),
RFC 8032 Ed25519 DSSE v1.0 / SLSA v1.0 / in-toto Statement v1 Provenance Engine,
and Batch-21 Forensic & Speedup Hypothesis Auditor.

Hygiene: 0 ast.Assert, 0 ASCII-36.
"""
from __future__ import annotations

import base64
from fractions import Fraction
import hashlib
import itertools
import json
from typing import Any, Dict, List, Optional, Sequence, Tuple


PointQ = Tuple[Fraction, Fraction]


# ---------------------------------------------------------------------------
# 1. Pure-Python RFC 8032 Ed25519 + DSSE v1.0 PAE (Zero external deps)
# ---------------------------------------------------------------------------

_P25519 = (1 << 255) - 19
_L25519 = (1 << 252) + 27742317777372353535851937790883648493


def _inv25519(x: int) -> int:
    return pow(x % _P25519, _P25519 - 2, _P25519)


_D25519 = (-121665 * _inv25519(121666)) % _P25519
_I25519 = pow(2, (_P25519 - 1) // 4, _P25519)


def _xrecover(y: int) -> int:
    xx = ((y * y - 1) * _inv25519(_D25519 * y * y + 1)) % _P25519
    x = pow(xx, (_P25519 + 3) // 8, _P25519)
    if (x * x - xx) % _P25519 != 0:
        x = (x * _I25519) % _P25519
    if x % 2 != 0:
        x = _P25519 - x
    return x


_BY = (4 * _inv25519(5)) % _P25519
_BX = _xrecover(_BY)
_BASE_EXT = (_BX % _P25519, _BY % _P25519, 1, (_BX * _BY) % _P25519)


def _ed_add(
    p1: Tuple[int, int, int, int], p2: Tuple[int, int, int, int]
) -> Tuple[int, int, int, int]:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _P25519
    b = ((y1 + x1) * (y2 + x2)) % _P25519
    c = (t1 * 2 * _D25519 * t2) % _P25519
    d = (z1 * 2 * z2) % _P25519
    e = (b - a) % _P25519
    f = (d - c) % _P25519
    g = (d + c) % _P25519
    h = (b + a) % _P25519
    return ((e * f) % _P25519, (g * h) % _P25519, (f * g) % _P25519, (e * h) % _P25519)


def _ed_scalarmult(
    pt: Tuple[int, int, int, int], scalar: int
) -> Tuple[int, int, int, int]:
    res = (0, 1, 1, 0)
    cur = pt
    k = scalar
    while k > 0:
        if k & 1:
            res = _ed_add(res, cur)
        cur = _ed_add(cur, cur)
        k >>= 1
    return res


def _encode_point(pt: Tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zi = _inv25519(z)
    xp = (x * zi) % _P25519
    yp = (y * zi) % _P25519
    val = yp | ((xp & 1) << 255)
    return val.to_bytes(32, "little")


def _decode_point(buf: bytes) -> Tuple[int, int, int, int]:
    if len(buf) != 32:
        raise ValueError("Ed25519 point must be 32 bytes")
    val = int.from_bytes(buf, "little")
    sign = (val >> 255) & 1
    y = val & ((1 << 255) - 1)
    if y >= _P25519:
        raise ValueError("Ed25519 y coordinate out of range")
    xx = ((y * y - 1) * _inv25519(_D25519 * y * y + 1)) % _P25519
    x = pow(xx, (_P25519 + 3) // 8, _P25519)
    if (x * x - xx) % _P25519 != 0:
        x = (x * _I25519) % _P25519
    if (x * x - xx) % _P25519 != 0:
        raise ValueError("Point is not on Ed25519 curve")
    if x == 0 and sign == 1:
        raise ValueError("Invalid negative zero x on Ed25519")
    if (x & 1) != sign:
        x = _P25519 - x
    return (x, y, 1, (x * y) % _P25519)


def ed25519_pubkey_from_seed(seed32: bytes) -> bytes:
    if len(seed32) != 32:
        raise ValueError("Ed25519 seed must be 32 bytes")
    h = hashlib.sha512(seed32).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return _encode_point(_ed_scalarmult(_BASE_EXT, a))


def ed25519_sign_rfc8032(seed32: bytes, msg: bytes) -> bytes:
    h = hashlib.sha512(seed32).digest()
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    prefix = h[32:]
    pub = _encode_point(_ed_scalarmult(_BASE_EXT, a))
    r = int.from_bytes(hashlib.sha512(prefix + msg).digest(), "little") % _L25519
    r_bytes = _encode_point(_ed_scalarmult(_BASE_EXT, r))
    k = int.from_bytes(hashlib.sha512(r_bytes + pub + msg).digest(), "little") % _L25519
    s = (r + k * a) % _L25519
    return r_bytes + s.to_bytes(32, "little")


def ed25519_verify_rfc8032(pub32: bytes, msg: bytes, sig64: bytes) -> bool:
    if len(pub32) != 32 or len(sig64) != 64:
        return False
    try:
        a_pt = _decode_point(pub32)
        r_pt = _decode_point(sig64[:32])
    except ValueError:
        return False
    s = int.from_bytes(sig64[32:], "little")
    if s >= _L25519:
        return False
    k = int.from_bytes(hashlib.sha512(sig64[:32] + pub32 + msg).digest(), "little") % _L25519
    lhs = _encode_point(_ed_scalarmult(_BASE_EXT, s))
    rhs = _encode_point(_ed_add(r_pt, _ed_scalarmult(a_pt, k)))
    return lhs == rhs


def spki_der_from_ed25519_pub(pub32: bytes) -> bytes:
    if len(pub32) != 32:
        raise ValueError("Ed25519 raw public key must be 32 bytes")
    return bytes.fromhex("302a300506032b6570032100") + pub32


def ed25519_pub_from_spki_pem(pem_text: str) -> Tuple[bytes, str]:
    lines = [
        ln.strip()
        for ln in pem_text.strip().splitlines()
        if ln.strip() and not ln.strip().startswith("-----")
    ]
    der = base64.b64decode("".join(lines))
    prefix = bytes.fromhex("302a300506032b6570032100")
    if len(der) != 44 or not der.startswith(prefix):
        raise ValueError("Unexpected SPKI DER structure for Ed25519 public key")
    keyid = hashlib.sha256(der).hexdigest()
    return der[12:], keyid


def dsse_pae(payload_type: str, payload: bytes) -> bytes:
    pt = payload_type.encode("utf-8")
    return (
        b"DSSEv1 "
        + str(len(pt)).encode("ascii")
        + b" "
        + pt
        + b" "
        + str(len(payload)).encode("ascii")
        + b" "
        + payload
    )


def create_slsa_dsse_envelope(
    statement: Dict[str, Any], seed32: bytes
) -> Tuple[Dict[str, Any], str]:
    payload_bytes = json.dumps(statement, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload_type = "application/vnd.in-toto+json"
    pae = dsse_pae(payload_type, payload_bytes)
    pub32 = ed25519_pubkey_from_seed(seed32)
    spki_der = spki_der_from_ed25519_pub(pub32)
    keyid = hashlib.sha256(spki_der).hexdigest()
    sig64 = ed25519_sign_rfc8032(seed32, pae)
    b64_der = base64.b64encode(spki_der).decode("ascii")
    pem = "-----BEGIN PUBLIC KEY-----\n" + b64_der + "\n-----END PUBLIC KEY-----\n"
    envelope = {
        "payloadType": payload_type,
        "payload": base64.b64encode(payload_bytes).decode("ascii"),
        "signatures": [
            {
                "keyid": keyid,
                "sig": base64.b64encode(sig64).decode("ascii"),
            }
        ],
    }
    return envelope, pem


def verify_slsa_dsse_envelope(
    envelope: Dict[str, Any],
    pub_pem: str,
    expected_subjects: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    if envelope.get("payloadType") != "application/vnd.in-toto+json":
        raise ValueError("Invalid DSSE payloadType")
    pub32, expected_keyid = ed25519_pub_from_spki_pem(pub_pem)
    payload_bytes = base64.b64decode(envelope["payload"])
    pae = dsse_pae("application/vnd.in-toto+json", payload_bytes)
    matched = False
    for entry in envelope.get("signatures", []):
        if entry.get("keyid") == expected_keyid:
            sig64 = base64.b64decode(entry["sig"])
            if ed25519_verify_rfc8032(pub32, pae, sig64):
                matched = True
                break
    if not matched:
        raise ValueError("DSSE Ed25519 signature verification failed")
    stmt = json.loads(payload_bytes.decode("utf-8"))
    if stmt.get("_type") != "https://in-toto.io/Statement/v1":
        raise ValueError("Invalid in-toto Statement _type")
    if stmt.get("predicateType") != "https://slsa.dev/provenance/v1":
        raise ValueError("Invalid SLSA predicateType")
    if expected_subjects is not None:
        got = {s["name"]: s["digest"]["sha256"] for s in stmt.get("subject", [])}
        for name, digest in expected_subjects.items():
            if got.get(name) != digest:
                raise ValueError(f"Subject SHA-256 mismatch for {name}")
    return stmt


# ---------------------------------------------------------------------------
# 2. Exact Rational Geometry Engine (Engine 1: Pure Exact Q^2 Arithmetic)
# ---------------------------------------------------------------------------

OCTAHEDRAL_SIX_Z: Tuple[Tuple[int, int], ...] = (
    (2, 3),
    (-2, -3),
    (1, 1),
    (-1, -1),
    (1, 0),
    (-1, 0),
)

BATCH21_FOUR_WITNESS_Z: Tuple[Tuple[int, int], ...] = (
    (0, 0),
    (1, 0),
    (0, 2),
    (2, 3),
)


def to_point_q(pt: Tuple[int, int]) -> PointQ:
    return (Fraction(pt[0], 1), Fraction(pt[1], 1))


def det3_q(a: PointQ, b: PointQ, c: PointQ) -> Fraction:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def det4_concyclic_q(a: PointQ, b: PointQ, c: PointQ, d: PointQ) -> Fraction:
    la = a[0] * a[0] + a[1] * a[1]
    x1, y1, z1 = b[0] - a[0], b[1] - a[1], (b[0] * b[0] + b[1] * b[1]) - la
    x2, y2, z2 = c[0] - a[0], c[1] - a[1], (c[0] * c[0] + c[1] * c[1]) - la
    x3, y3, z3 = d[0] - a[0], d[1] - a[1], (d[0] * d[0] + d[1] * d[1]) - la
    return (
        x1 * (y2 * z3 - y3 * z2)
        - y1 * (x2 * z3 - x3 * z2)
        + z1 * (x2 * y3 - x3 * y2)
    )


def circumcircle_q(a: PointQ, b: PointQ, c: PointQ) -> Tuple[PointQ, Fraction]:
    denom = 2 * det3_q(a, b, c)
    if denom == 0:
        raise ValueError("Collinear triple has no circumcircle")
    na = a[0] * a[0] + a[1] * a[1]
    nb = b[0] * b[0] + b[1] * b[1]
    nc = c[0] * c[0] + c[1] * c[1]
    ox = (na * (b[1] - c[1]) + nb * (c[1] - a[1]) + nc * (a[1] - b[1])) / denom
    oy = (na * (c[0] - b[0]) + nb * (a[0] - c[0]) + nc * (b[0] - a[0])) / denom
    r2 = (a[0] - ox) ** 2 + (a[1] - oy) ** 2
    return ((ox, oy), r2)


def verify_general_position_q(points: Sequence[PointQ]) -> Dict[str, Any]:
    n_pts = len(points)
    if len(set(points)) != n_pts:
        raise ValueError("Duplicate points found")
    triples_checked = 0
    for a, b, c in itertools.combinations(points, 3):
        if det3_q(a, b, c) == 0:
            raise ValueError(f"Collinear triple detected: {a}, {b}, {c}")
        triples_checked += 1
    quads_checked = 0
    for a, b, c, d in itertools.combinations(points, 4):
        if det4_concyclic_q(a, b, c, d) == 0:
            raise ValueError(f"Concyclic quadruple detected: {a}, {b}, {c}, {d}")
        quads_checked += 1
    return {
        "num_points": n_pts,
        "triples_non_collinear": triples_checked,
        "quadruples_non_concyclic": quads_checked,
    }


def audit_octahedral_lower_bound_q() -> Dict[str, Any]:
    pts = [to_point_q(p) for p in OCTAHEDRAL_SIX_Z]
    gp = verify_general_position_q(pts)
    transversal_r2: List[Fraction] = []
    for s0 in (0, 1):
        for s1 in (2, 3):
            for s2 in (4, 5):
                _, r2 = circumcircle_q(pts[s0], pts[s1], pts[s2])
                transversal_r2.append(r2)
    if len(set(transversal_r2)) != 1 or transversal_r2[0] != Fraction(25, 2):
        raise ValueError(f"Transversal R^2 mismatch: {transversal_r2}")

    quad_collisions = []
    for quad_idx in itertools.combinations(range(6), 4):
        radii_map: Dict[Fraction, List[Tuple[int, int, int]]] = {}
        for tri in itertools.combinations(quad_idx, 3):
            _, r2 = circumcircle_q(pts[tri[0]], pts[tri[1]], pts[tri[2]])
            radii_map.setdefault(r2, []).append(tri)
        repeated = {str(k): v for k, v in radii_map.items() if len(v) >= 2}
        if not repeated:
            raise ValueError(f"Found good 4-subset in octahedral 6-point set: {quad_idx}")
        quad_collisions.append({"quad": quad_idx, "distinct_r2_count": len(radii_map)})

    def dot(p: Tuple[int, int], q: Tuple[int, int]) -> int:
        return p[0] * q[0] + p[1] * q[1]

    def cross(p: Tuple[int, int], q: Tuple[int, int]) -> int:
        return p[0] * q[1] - p[1] * q[0]

    u, v, w = OCTAHEDRAL_SIX_Z[0], OCTAHEDRAL_SIX_Z[2], OCTAHEDRAL_SIX_Z[4]
    oct_invariant = (
        dot(u, v) * cross(u, v)
        + dot(v, w) * cross(v, w)
        + dot(w, u) * cross(w, u)
    )
    if oct_invariant != 0:
        raise ValueError(f"Octahedral cyclic invariant non-zero: {oct_invariant}")

    return {
        "general_position": gp,
        "transversal_r2": str(transversal_r2[0]),
        "all_15_quads_have_collision": len(quad_collisions) == 15,
        "octahedral_cyclic_invariant": oct_invariant,
        "lower_bound_certified": "7 <= n_4",
    }


def audit_batch21_good_four_witness_q() -> Dict[str, Any]:
    pts = [to_point_q(p) for p in BATCH21_FOUR_WITNESS_Z]
    gp = verify_general_position_q(pts)
    radii = [circumcircle_q(a, b, c)[1] for a, b, c in itertools.combinations(pts, 3)]
    if len(set(radii)) != 4:
        raise ValueError(f"Expected 4 distinct circumradii, got {radii}")
    return {
        "general_position": gp,
        "r2_values": [str(r) for r in radii],
        "distinct_count": len(set(radii)),
    }


# ---------------------------------------------------------------------------
# 3. Engine 2 (SymPy Symbolic Polynomial Ideal) & Engine 3 (Z3 SMT QF_NRA)
# ---------------------------------------------------------------------------

def run_sympy_symbolic_verification() -> Dict[str, Any]:
    import sympy as sp

    ux, uy, vx, vy, wx, wy = sp.symbols("ux uy vx vy wx wy")

    def r2_num_den(ax: Any, ay: Any, bx: Any, by: Any, cx: Any, cy: Any) -> Tuple[Any, Any]:
        ab2 = (ax - bx) ** 2 + (ay - by) ** 2
        bc2 = (bx - cx) ** 2 + (by - cy) ** 2
        ca2 = (cx - ax) ** 2 + (cy - ay) ** 2
        det = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax)
        return ab2 * bc2 * ca2, 4 * det ** 2

    n_pos, d_pos = r2_num_den(ux, uy, vx, vy, wx, wy)
    n_neg, d_neg = r2_num_den(-ux, -uy, vx, vy, wx, wy)
    diff_poly = sp.expand(n_pos * d_neg - n_neg * d_pos)

    oct_poly = sp.expand(
        (ux * vx + uy * vy) * (ux * vy - uy * vx)
        + (vx * wx + vy * wy) * (vx * wy - vy * wx)
        + (wx * ux + wy * uy) * (wx * uy - wy * ux)
    )
    quotient, remainder = sp.div(diff_poly, oct_poly, ux, uy, vx, vy, wx, wy)
    if remainder != 0:
        raise ValueError("Octahedral polynomial failed to divide R^2(u,v,w) - R^2(-u,v,w)")
    if sp.expand(oct_poly * quotient - diff_poly) != 0:
        raise ValueError("Polynomial quotient reconstruction mismatch")

    return {
        "engine": "SymPy",
        "version": sp.__version__,
        "octahedral_divides_r2_flip_difference": True,
        "remainder_is_zero": remainder == 0,
        "quotient_monomial_count": len(sp.Add.make_args(quotient)),
        "quotient_nonzero": quotient != 0,
    }


def run_z3_smt_verification() -> Dict[str, Any]:
    import z3

    results: Dict[str, str] = {}

    s1 = z3.Solver()
    r = z3.Real("r")
    o1x, o1y, o2x, o2y, o3x, o3y = z3.Reals("o1x o1y o2x o2y o3x o3y")
    for ox, oy in [(o1x, o1y), (o2x, o2y), (o3x, o3y)]:
        s1.add(ox ** 2 + oy ** 2 == r ** 2)
        s1.add((1 - ox) ** 2 + oy ** 2 == r ** 2)
    s1.add(z3.Or(o1x != o2x, o1y != o2y))
    s1.add(z3.Or(o1x != o3x, o1y != o3y))
    s1.add(z3.Or(o2x != o3x, o2y != o3y))
    r1 = str(s1.check())
    if r1 != "unsat":
        raise ValueError(f"Z3 at_most_two_centers expected unsat, got {r1}")
    results["at_most_two_centers_three_distinct_sat"] = r1

    s2 = z3.Solver()
    cx, cy, r1sq, r2sq = z3.Reals("cx cy r1sq r2sq")
    s2.add(cy != 0, r1sq != r2sq)
    for px, py in [(0, 0), (1, 0), (cx, cy)]:
        s2.add((px - o1x) ** 2 + (py - o1y) ** 2 == r1sq)
        s2.add((px - o2x) ** 2 + (py - o2y) ** 2 == r2sq)
    r2 = str(s2.check())
    if r2 != "unsat":
        raise ValueError(f"Z3 unique_circle_of_noncollinear expected unsat, got {r2}")
    results["unique_circle_distinct_radii_sat"] = r2

    s3 = z3.Solver()
    b = [[z3.Bool(f"b_{g}_{v}") for v in range(7)] for g in range(4)]
    for g in range(4):
        s3.add(z3.PbEq([(b[g][v], 1) for v in range(7)], 2))
    for v in range(7):
        s3.add(z3.PbLe([(b[g][v], 1) for g in range(4)], 1))
    r3 = str(s3.check())
    if r3 != "unsat":
        raise ValueError(f"Z3 fiber_disjoint_4x2_in_7 expected unsat, got {r3}")
    results["fiber_4_disjoint_pairs_in_7_sat"] = r3

    for idx, q in enumerate(itertools.combinations(OCTAHEDRAL_SIX_Z, 4)):
        sq = z3.Solver()
        ox_v, oy_v, rsq_v = z3.Reals(f"ox_{idx} oy_{idx} rsq_{idx}")
        for px, py in q:
            sq.add((px - ox_v) ** 2 + (py - oy_v) ** 2 == rsq_v)
        rq = str(sq.check())
        if rq != "unsat":
            raise ValueError(f"Z3 octahedral quad {q} concyclic check got {rq}")
    results["octahedral_15_quads_concyclic_sat"] = "unsat"

    s5 = z3.Solver()
    ox_w, oy_w, rsq_w = z3.Reals("ox_w oy_w rsq_w")
    for px, py in BATCH21_FOUR_WITNESS_Z:
        s5.add((px - ox_w) ** 2 + (py - oy_w) ** 2 == rsq_w)
    r5 = str(s5.check())
    if r5 != "unsat":
        raise ValueError(f"Z3 4pt witness concyclic check got {r5}")
    results["witness_4pt_concyclic_sat"] = r5

    return {
        "engine": "Z3",
        "version": z3.get_version_string(),
        "queries": results,
    }


# ---------------------------------------------------------------------------
# 4. Forensic Audit of Batch 21 (V15-TUR-20261214093105-19EBA9) Defects
# ---------------------------------------------------------------------------

def audit_comparator_config_portability(config_obj: Dict[str, Any]) -> Dict[str, Any]:
    has_external = "external_kernels" in config_obj
    hardcoded_paths: List[str] = []
    if has_external and isinstance(config_obj["external_kernels"], dict):
        for _, cmd_list in config_obj["external_kernels"].items():
            for item in cmd_list:
                if "/home/" in str(item) or ".elan" in str(item):
                    hardcoded_paths.append(str(item))
    palomar_compliant = (
        not has_external
        and config_obj.get("challenge_module") == "Challenge"
        and config_obj.get("solution_module") == "Solution"
        and config_obj.get("theorem_names") == ["Erdos827.erdos_827.variants.n_four_le"]
        and set(config_obj.get("permitted_axioms", []))
        == {"propext", "Quot.sound", "Classical.choice"}
    )
    return {
        "has_forbidden_external_kernels_field": has_external,
        "hardcoded_host_paths": hardcoded_paths,
        "palomar_v04_compliant": palomar_compliant,
    }


def main() -> int:
    report: Dict[str, Any] = {
        "paket_kodu": "FLEX-OM-DERIN-3B8A606E",
        "hedef_epizot": "V15-TUR-20261214093105-19EBA9",
        "octahedral_q2": audit_octahedral_lower_bound_q(),
        "batch21_four_witness_q2": audit_batch21_good_four_witness_q(),
    }
    try:
        report["sympy"] = run_sympy_symbolic_verification()
    except ImportError:
        report["sympy"] = {"available": False}
    try:
        report["z3"] = run_z3_smt_verification()
    except ImportError:
        report["z3"] = {"available": False}

    seed = hashlib.sha256(b"FLEX-OM-DERIN-3B8A606E-SLSA-SELF-TEST").digest()
    sample_stmt = {
        "_type": "https://in-toto.io/Statement/v1",
        "subject": [
            {
                "name": "Solution.lean",
                "digest": {"sha256": hashlib.sha256(b"Erdos827").hexdigest()},
            }
        ],
        "predicateType": "https://slsa.dev/provenance/v1",
        "predicate": {"buildDefinition": {"buildType": "palomar-lean4-v1"}},
    }
    env, pem = create_slsa_dsse_envelope(sample_stmt, seed)
    verified = verify_slsa_dsse_envelope(
        env, pem, {"Solution.lean": hashlib.sha256(b"Erdos827").hexdigest()}
    )
    report["slsa_dsse_selftest_ok"] = verified["_type"] == "https://in-toto.io/Statement/v1"
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
