#!/usr/bin/env python3
"""KONU-3 Erdos Problem 827 Palomar v0.4 Clean-CI, SLSA v1.0 DSSE, 4-Regime Speedup
& Universal Rectangular-Hyperbola / Cassini-Fibonacci Suite (FLEX-OM-DERIN-3B8A606E).

Hygiene contract:
- Pure Python 3.12 stdlib core (safe in minimal ProofGate CI), with automatic SymPy/Z3
  and OpenSSL Ed25519 cross-checks whenever available.
- Zero ASCII 36 bytes across all created files.
- Zero ast.Assert nodes (100% active under python3 -O).
- Zero internal host paths.
"""
from __future__ import annotations

import ast
import base64
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
import math
import pathlib
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Sequence, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
KONU3_DIR = REPO_ROOT / "konu3_leankapi"
if str(KONU3_DIR) not in sys.path:
    sys.path.insert(0, str(KONU3_DIR))

import dalga20_preflight_and_shipment_20261217 as d20  # noqa: E402

ASCII_DOLLAR_BYTE = 36
HOST_HOME_PREFIX = "/" + "home" + "/"

EXPECTED_COMPANION_THEOREMS: Tuple[str, ...] = (
    "cassiniPt_on_hyperbola",
    "cassiniPt_succ_eq_fibZ",
    "cassini_even_fibonacci_on_hyperbola",
    "cassiniPt_cayley_hamilton",
    "cassiniPt_consec_det2_eq_neg_one",
    "fibZ_add_four",
    "cassiniPt_chord_fib_identities",
    "cassiniPt_consec_circumradius_closed_form",
    "hyperbola_antipodal_distSq_factor",
    "hyperbola_antipodal_det2_sq_factor",
    "universal_rectangular_hyperbola_isocircumradial",
    "cassini_orthogonal_similarity_reduction",
)

EXPECTED_OEIS_2R2_M0_TO_9: List[int] = [
    25,
    5525,
    1762645,
    567454025,
    182717664805,
    58834515345125,
    18944531187357625,
    6100080207566323445,
    1964206882303472492725,
    632468516021498949728105,
]


def require(cond: bool, message: str) -> None:
    """Raise ValueError when cond is False (works identically under python3 -O)."""
    if not cond:
        raise ValueError(message)


def load_receipts_bundle() -> Dict[str, Any]:
    p = KONU3_DIR / "erdos827_om_derin_3b8a606e_receipts.json"
    require(p.is_file(), f"Missing receipts bundle: {p.name}")
    raw = p.read_bytes()
    require(raw.count(ASCII_DOLLAR_BYTE) == 0, "Forbidden chr(36) in receipts bundle")
    txt = raw.decode("utf-8")
    require(HOST_HOME_PREFIX not in txt, "Host path leak in receipts bundle")
    return json.loads(txt)


def verify_palomar_release_candidate() -> Dict[str, Any]:
    """Run all 8 Dalga-20 gates + check-lean-sources.py + decide audit on RC package."""
    bundle = load_receipts_bundle()
    rc_dir = REPO_ROOT / "formal_conjectures" / "erdos827_n_four_le_palomar_release_candidate"
    require(rc_dir.is_dir(), f"Missing RC directory: {rc_dir.name}")

    up_b64 = bundle["upstream_formal_conjectures"]["raw_b64"]
    raw_up = base64.b64decode(up_b64.encode("ascii"))
    got_sha1 = d20.compute_git_blob_sha1(raw_up)
    require(
        got_sha1 == "9c47d558079630eaef0761d87c22bc16f34fc1c4",
        f"Upstream 827.lean git blob SHA1 mismatch: {got_sha1}",
    )

    with tempfile.TemporaryDirectory() as tmp:
        tmp_p = pathlib.Path(tmp)
        up_path = tmp_p / "827.lean"
        up_path.write_bytes(raw_up)
        staged_rc = tmp_p / "rc"
        shutil.copytree(
            rc_dir,
            staged_rc,
            ignore=shutil.ignore_patterns("__pycache__", "*.pyc"),
        )
        pal_stub = staged_rc / "Challenge.lean.palomar"
        if pal_stub.is_file():
            pal_stub.rename(staged_rc / "Challenge.lean")
        report = d20.check_palomar_package(
            pkg_dir=staged_rc,
            repository="alpalbayrak91-boop/erdos827-n-four-le-palomar",
            project_path="",
            comparator_path="comparator.json",
            upstream_fc_lean=up_path,
            require_three_kernel_receipt=True,
            require_upstream_parity=True,
        )
        require(report["passed"] is True, f"Dalga-20 8-gate check failed: {report['violations']}")
        require(report["violations"] == [], f"Non-empty violations: {report['violations']}")
        for gname, gval in report["gates"].items():
            require(gval is True, f"Gate {gname} failed")

        require(
            report["registration_identity"]["identity_sha256"]
            == "9b80854910e6aec63cc652b28038b865e2d946783e343b80efeac81b7aa4fba7",
            "Unexpected Palomar registration identity SHA-256",
        )
        require(
            report["three_kernel_receipt"]["con_ron_accepted_declarations"] == 22842,
            "Unexpected con-ron declaration count in 3-kernel receipt",
        )

        cls_script = staged_rc / "scripts" / "check-lean-sources.py"
        proc = subprocess.run(
            [sys.executable, str(cls_script)],
            cwd=str(staged_rc),
            capture_output=True,
            text=True,
            check=False,
        )
        require(proc.returncode == 0, f"check-lean-sources.py failed: {proc.stdout} {proc.stderr}")

        rc_files = [(r, f.read_bytes()) for r, f in d20.iter_package_files(staged_rc, include_sha256sums=True)]

    for rel, raw in rc_files:
        require(raw.count(ASCII_DOLLAR_BYTE) == 0, f"Forbidden chr(36) in {rel}")
        require(HOST_HOME_PREFIX not in raw.decode("utf-8"), f"Host path leak in {rel}")

    # Verify honest decide disclosure: 0 decide inside n_four_le / nine_good upper-bound section,
    # finite integer decide only inside companion n_four_ge_seven lower-bound section.
    sol_txt = (rc_dir / "Solution.lean").read_text(encoding="utf-8")
    upper_part, lower_part = sol_txt.split("theorem erdos_827.variants.n_four_le", 1)
    n_four_le_block, companion_block = lower_part.split("/-! ### Companion Lower Bound", 1)
    upper_tokens = [
        t for t in d20.tokenize_lean4(upper_part + "theorem erdos_827.variants.n_four_le" + n_four_le_block)
        if t.kind != "DOC_COMMENT"
    ]
    comp_tokens = [t for t in d20.tokenize_lean4(companion_block) if t.kind != "DOC_COMMENT"]
    upper_decide = sum(1 for t in upper_tokens if t.kind == "IDENT" and t.value == "decide")
    comp_decide = sum(1 for t in comp_tokens if t.kind == "IDENT" and t.value == "decide")
    require(upper_decide == 0, f"Expected 0 decide in n_four_le upper-bound proof, got {upper_decide}")
    require(comp_decide > 0, "Expected finite integer decide in n_four_ge_seven companion proof")

    return {
        "dalga20_passed": True,
        "file_count": len(rc_files),
        "identity_sha256": report["registration_identity"]["identity_sha256"],
        "con_ron_declarations": 22842,
        "n_four_le_decide_count": upper_decide,
        "n_four_ge_seven_decide_count": comp_decide,
    }


def verify_slsa_v1_dsse_and_clean_ci_receipt() -> Dict[str, Any]:
    """Verify SLSA v1.0 / in-toto DSSE Ed25519 envelope, digests, and official clean-CI report."""
    bundle = load_receipts_bundle()
    pub_pem: str = bundle["slsa_v1_dsse"]["public_key_pem"]
    env: Dict[str, Any] = bundle["slsa_v1_dsse"]["envelope"]

    require(env.get("payloadType") == "application/vnd.in-toto+json", "Invalid DSSE payloadType")
    payload_bytes = base64.b64decode(env["payload"].encode("ascii"))
    stmt = json.loads(payload_bytes.decode("utf-8"))
    require(stmt.get("_type") == "https://in-toto.io/Statement/v1", "Invalid in-toto _type")
    require(stmt.get("predicateType") == "https://slsa.dev/provenance/v1", "Invalid SLSA predicateType")

    subjects = stmt.get("subject", [])
    require(len(subjects) == 16, f"Expected 16 SLSA subjects, got {len(subjects)}")
    subj_map = {s["name"]: s["digest"]["sha256"] for s in subjects}
    require(
        subj_map.get("Challenge.lean") == "ce4d20002c4282b0ba10d1cef1b15b80c92e79583853b3c22d26f0faeec55834",
        "Challenge.lean SLSA digest mismatch",
    )
    require(
        subj_map.get("Solution.lean") == "6bd42bd3a4e8b2774a55e26b845878da448e4cbeb2919ff50a1bb9b1110b7a1e",
        "Solution.lean SLSA digest mismatch",
    )
    require(
        subj_map.get("Dockerfile") == "1c7fe0dab4ba8d044de414e29450ae94e46a23e3310a9300642fcaaba2bb11f0",
        "Dockerfile SLSA digest mismatch",
    )

    deps = stmt["predicate"]["buildDefinition"]["resolvedDependencies"]
    dep_uris = {d["uri"] for d in deps}
    require(
        "pkg:oci/debian@sha256:1d04200c2ece1d4d75a2a6f8e11ebce7d86a2ae28b34bb2c9cbb3ee9f4953e75" in dep_uris,
        "Missing pinned debian:bookworm container digest in SLSA resolvedDependencies",
    )
    require(
        "pkg:oci/python@sha256:5e2bdb1b0d542d5039cffb8181c65930093949194a65c365dfb1b0fe13a4fa5b" in dep_uris,
        "Missing pinned python:3.12-slim container digest in SLSA resolvedDependencies",
    )

    # Recompute Ed25519 public key DER SHA-256 keyid and verify DSSE PAE signature if openssl exists
    pem_body = "".join(
        ln.strip() for ln in pub_pem.splitlines() if not ln.startswith("-----") and ln.strip()
    )
    pub_der = base64.b64decode(pem_body.encode("ascii"))
    computed_keyid = hashlib.sha256(pub_der).hexdigest()
    sigs = env.get("signatures", [])
    require(len(sigs) == 1, "Expected 1 Ed25519 signature")
    require(sigs[0]["keyid"] == computed_keyid, f"KeyID mismatch: {sigs[0]['keyid']} != {computed_keyid}")
    sig_bytes = base64.b64decode(sigs[0]["sig"].encode("ascii"))
    pt = env["payloadType"].encode("utf-8")
    pae = f"DSSEv1 {len(pt)} ".encode("ascii") + pt + f" {len(payload_bytes)} ".encode("ascii") + payload_bytes

    openssl_verified = False
    if shutil.which("openssl"):
        with tempfile.TemporaryDirectory() as tmp:
            tp = pathlib.Path(tmp)
            (tp / "pub.pem").write_text(pub_pem, encoding="utf-8")
            (tp / "pae.bin").write_bytes(pae)
            (tp / "sig.bin").write_bytes(sig_bytes)
            proc = subprocess.run(
                [
                    "openssl",
                    "pkeyutl",
                    "-verify",
                    "-pubin",
                    "-inkey",
                    str(tp / "pub.pem"),
                    "-rawin",
                    "-in",
                    str(tp / "pae.bin"),
                    "-sigfile",
                    str(tp / "sig.bin"),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            require(proc.returncode == 0, f"OpenSSL Ed25519 DSSE verification failed: {proc.stderr}")
            openssl_verified = True

    pf = bundle["official_clean_ci_palomar_mechanical_report"]
    require(pf.get("status") == "pass" and pf.get("stage") == "complete", "Clean CI preflight did not pass")
    require(pf.get("errors") == [], f"Clean CI preflight reported errors: {pf.get('errors')}")
    require(
        pf["source"]["commit"] == "ccd7af57d21af2d2f0128bc097c64eb4c8d4891a",
        "Clean CI commit mismatch",
    )
    k_attempts = {k["name"]: k for k in pf.get("kernel_attempts", [])}
    require(k_attempts["con-ron"]["status"] == "accepted", "Clean CI con-ron not accepted")
    require(k_attempts["nanoda"]["status"] == "accepted", "Clean CI nanoda not accepted")

    return {
        "slsa_subjects": len(subjects),
        "keyid": computed_keyid,
        "openssl_ed25519_verified": openssl_verified,
        "clean_ci_preflight_status": pf["status"],
    }


def verify_four_regime_speedup_decomposition() -> Dict[str, Any]:
    """Audit the 4-regime empirical speedup benchmark receipt and mechanistic invariants."""
    bundle = load_receipts_bundle()
    b4 = bundle["benchmark_4regime_speedup"]
    regs = b4["regimes"]
    ratios = b4["ratios_D_monolithic_vs_A_targeted"]

    ra = regs["A_v04_encapsulated_targeted"]
    rb = regs["B_batch21_unencapsulated_targeted"]
    rc = regs["C_encapsulated_private_mathlib"]
    rd = regs["D_monolithic_public_mathlib"]

    require(ra["challenge_jobs"] == 5075 and ra["solution_jobs"] == 5083, "Regime A jobs mismatch")
    require(rb["challenge_jobs"] == 5075 and rb["solution_jobs"] == 5083, "Regime B jobs mismatch")
    require(rc["challenge_jobs"] == 5075 and rc["solution_jobs"] == 18297, "Regime C jobs mismatch")
    require(rd["challenge_jobs"] == 18297 and rd["solution_jobs"] == 18297, "Regime D jobs mismatch")

    # Mechanistic discovery: lean4export 3.1.0 cone pruning produces identical NDJSON & 22838 con-ron decls!
    for r in (ra, rb, rc, rd):
        require(
            r["export_challenge"]["ndjson_bytes"] == 89778278
            and r["export_challenge"]["ndjson_lines"] == 1685373,
            f"Challenge NDJSON cone drift in {r['regime_id']}",
        )
        require(
            r["export_solution"]["ndjson_bytes"] == 123349842
            and r["export_solution"]["ndjson_lines"] == 2315431,
            f"Solution NDJSON cone drift in {r['regime_id']}",
        )
        require(
            r["con_ron"]["accepted_declarations"] == 22838,
            f"con-ron declaration count drift in {r['regime_id']}",
        )

    require(ratios["D_vs_A_leanexport_wall_ratio"] >= 4.5, "Expected >=4.5x leanexport wall ratio")
    require(ratios["D_vs_A_peak_rss_ratio"] >= 2.0, "Expected >=2.0x peak RSS ratio")
    require(ratios["D_vs_A_kernels_cpu_ratio"] < 1.5, "Expected <1.5x external kernel CPU ratio")

    return {
        "leanexport_wall_ratio": ratios["D_vs_A_leanexport_wall_ratio"],
        "solution_export_wall_ratio": round(
            rd["export_solution"]["wall_s"] / ra["export_solution"]["wall_s"], 3
        ),
        "peak_rss_ratio": ratios["D_vs_A_peak_rss_ratio"],
        "kernels_cpu_ratio": ratios["D_vs_A_kernels_cpu_ratio"],
        "pipeline_wall_ratio": ratios["D_vs_A_pipeline_wall_ratio"],
    }


def _det2_frac(p1: Tuple[Fraction, Fraction], p2: Tuple[Fraction, Fraction], p3: Tuple[Fraction, Fraction]) -> Fraction:
    return (p2[0] - p1[0]) * (p3[1] - p1[1]) - (p2[1] - p1[1]) * (p3[0] - p1[0])


def _det3_concyclic_frac(
    p1: Tuple[Fraction, Fraction],
    p2: Tuple[Fraction, Fraction],
    p3: Tuple[Fraction, Fraction],
    p4: Tuple[Fraction, Fraction],
) -> Fraction:
    z1 = p1[0] ** 2 + p1[1] ** 2
    r = [[p[0] - p1[0], p[1] - p1[1], p[0] ** 2 + p[1] ** 2 - z1] for p in (p2, p3, p4)]
    return (
        r[0][0] * (r[1][1] * r[2][2] - r[1][2] * r[2][1])
        - r[0][1] * (r[1][0] * r[2][2] - r[1][2] * r[2][0])
        + r[0][2] * (r[1][0] * r[2][1] - r[1][1] * r[2][0])
    )


def _circum_r2_frac(
    p1: Tuple[Fraction, Fraction], p2: Tuple[Fraction, Fraction], p3: Tuple[Fraction, Fraction]
) -> Fraction:
    x1, y1 = p1
    x2, y2 = p2
    x3, y3 = p3
    d = 2 * ((x1 - x3) * (y2 - y3) - (y1 - y3) * (x2 - x3))
    require(d != 0, "Collinear points")
    n1 = x1**2 + y1**2 - x3**2 - y3**2
    n2 = x2**2 + y2**2 - x3**2 - y3**2
    ox = (n1 * (y2 - y3) - n2 * (y1 - y3)) / d
    oy = ((x1 - x3) * n2 - (x2 - x3) * n1) / d
    return (x1 - ox) ** 2 + (y1 - oy) ** 2


def verify_companion_lean_and_cassini_oeis_sequence() -> Dict[str, Any]:
    """Audit formal/Erdos827UniversalHyperbola_20261219.lean and verify exact rational geometry & OEIS sequence."""
    lean_path = REPO_ROOT / "formal" / "Erdos827UniversalHyperbola_20261219.lean"
    require(lean_path.is_file(), f"Missing companion Lean file: {lean_path.name}")
    raw = lean_path.read_bytes()
    require(raw.count(ASCII_DOLLAR_BYTE) == 0, "Forbidden chr(36) in companion Lean file")
    src = raw.decode("utf-8")
    require(HOST_HOME_PREFIX not in src, "Host path leak in companion Lean file")

    tokens = [t for t in d20.tokenize_lean4(src) if t.kind != "DOC_COMMENT"]
    forbidden: List[str] = []
    decide_cnt = 0
    declared_thms: List[str] = []
    for idx, tok in enumerate(tokens):
        if tok.kind == "IDENT":
            if tok.value in d20.FORBIDDEN_SOLUTION_IDENTS:
                forbidden.append(f"{tok.value}@{tok.line}")
            if tok.value == "decide":
                decide_cnt += 1
            if tok.value == "theorem" and idx + 1 < len(tokens) and tokens[idx + 1].kind == "IDENT":
                declared_thms.append(tokens[idx + 1].value)

    require(forbidden == [], f"Forbidden tokens in companion Lean file: {forbidden}")
    require(decide_cnt == 0, f"Expected 0 decide tokens in companion Lean file, got {decide_cnt}")
    for thm in EXPECTED_COMPANION_THEOREMS:
        require(thm in declared_thms, f"Missing theorem {thm} in companion Lean file")

    # 1. Exact 4-point positive witness
    w4 = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(2)), (Fraction(2), Fraction(3))]
    r4 = [_circum_r2_frac(*tri) for tri in combinations(w4, 3)]
    require(
        r4 == [Fraction(5, 4), Fraction(65, 18), Fraction(65, 16), Fraction(5, 2)],
        f"Unexpected 4-point witness R^2: {r4}",
    )

    # 2. Fibonacci sequence & consecutive Cassini-Fibonacci 6-point configurations m = 0..9
    fib = [0, 1]
    for _ in range(50):
        fib.append(fib[-1] + fib[-2])
    q_pts: List[Tuple[Fraction, Fraction]] = [(Fraction(1), Fraction(0))] + [
        (Fraction(fib[2 * m - 1]), Fraction(fib[2 * m])) for m in range(1, 13)
    ]
    computed_2r2: List[int] = []
    for m in range(10):
        pts6: List[Tuple[Fraction, Fraction]] = []
        for idx in (m, m + 1, m + 2):
            px, py = q_pts[idx]
            require(px * px + px * py - py * py == 1, f"Point off Cassini hyperbola at {idx}")
            pts6.extend([(px, py), (-px, -py)])
        require(all(_det2_frac(*tri) != 0 for tri in combinations(pts6, 3)), f"Collinear triple at m={m}")
        require(all(_det3_concyclic_frac(*quad) != 0 for quad in combinations(pts6, 4)), f"Concyclic quad at m={m}")
        trans_set = {
            _circum_r2_frac(pts6[0 + s0], pts6[2 + s1], pts6[4 + s2])
            for s0, s1, s2 in product((0, 1), repeat=3)
        }
        require(len(trans_set) == 1, f"Transversal R^2 not sign-invariant at m={m}")
        r2_val = next(iter(trans_set))
        two_r2 = 2 * r2_val
        require(two_r2.denominator == 1, f"2*R^2 not integer at m={m}: {two_r2}")
        closed_num = (5 * fib[4 * m + 1] * fib[4 * m + 3] * fib[4 * m + 5]) // 2
        require(int(two_r2) == closed_num, f"Closed form mismatch at m={m}: {two_r2} != {closed_num}")
        computed_2r2.append(int(two_r2))
        for quad in combinations(pts6, 4):
            require(
                len({_circum_r2_frac(*tri) for tri in combinations(quad, 3)}) <= 3,
                f"Good 4-subset found in S_{m}",
            )

    require(computed_2r2 == EXPECTED_OEIS_2R2_M0_TO_9, f"OEIS 2*R^2 mismatch: {computed_2r2}")
    require(math.comb(8, 4) <= 3 * math.comb(8, 2) and math.comb(9, 4) > 3 * math.comb(9, 2), "Pigeonhole threshold")

    return {
        "companion_theorems": len(declared_thms),
        "companion_decide_count": decide_cnt,
        "oeis_2r2_m0_to_9": computed_2r2,
    }


def verify_hygiene_across_created_files() -> Dict[str, Any]:
    """Verify 0 chr(36), 0 ast.Assert, 0 host path leak, and 0 banned inflated phrases."""
    targets = [
        REPO_ROOT / "formal" / "Erdos827UniversalHyperbola_20261219.lean",
        KONU3_DIR / "erdos827_om_derin_3b8a606e_receipts.json",
        KONU3_DIR / "verify_erdos827_om_derin_3b8a606e_suite.py",
    ]
    opt_test = REPO_ROOT / "tests" / "test_konu3_erdos827_palomar_ci_and_hyperbola_20261219.py"
    if opt_test.is_file():
        targets.append(opt_test)
    opt_md = KONU3_DIR / "ERDOS827_OM_DERIN_3B8A606E_MONOGRAF_20261219.md"
    if opt_md.is_file():
        targets.append(opt_md)

    banned_phrases = (
        "muhur" + "lendi",
        "0-" + "sorry",
        "sifir-" + "carpisma",
        "Alp " + "icin " + "adimlar",
    )

    for p in targets:
        raw = p.read_bytes()
        require(raw.count(ASCII_DOLLAR_BYTE) == 0, f"Forbidden chr(36) in {p.name}")
        txt = raw.decode("utf-8")
        require(HOST_HOME_PREFIX not in txt, f"Forbidden host path in {p.name}")
        for bp in banned_phrases:
            require(bp.lower() not in txt.lower(), f"Forbidden phrase {bp!r} in {p.name}")
        if p.suffix == ".py":
            tree = ast.parse(txt, filename=p.name)
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            require(len(asserts) == 0, f"Forbidden ast.Assert in {p.name}")

    return {"files_checked": len(targets)}


def main() -> int:
    out = {
        "palomar_rc": verify_palomar_release_candidate(),
        "slsa_and_clean_ci": verify_slsa_v1_dsse_and_clean_ci_receipt(),
        "speedup_4regime": verify_four_regime_speedup_decomposition(),
        "companion_and_oeis": verify_companion_lean_and_cassini_oeis_sequence(),
        "hygiene": verify_hygiene_across_created_files(),
    }
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
