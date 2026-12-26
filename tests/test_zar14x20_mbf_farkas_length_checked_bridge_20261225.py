"""Adversarial regression and ProofGate unittest suite for the Zarankiewicz
z(14,20;3,3) w=134 P4 tight77 length-checked MBF Farkas compatibility bridge.
"""
from __future__ import annotations

import ast
from collections import Counter
import copy
import hashlib
import json
import lzma
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any
import unittest

HERE = Path(__file__).resolve().parent
if (HERE.parent / "tools" / "verify_zar14x20_mbf_farkas_length_checked_bridge_20261225.py").is_file():
    REPO_ROOT = HERE.parent
    TOOLS_DIR = REPO_ROOT / "tools"
    DATA_DIR = REPO_ROOT / "data"
    FORMAL_DIR = REPO_ROOT / "formal"
else:
    REPO_ROOT = HERE
    TOOLS_DIR = HERE
    DATA_DIR = HERE
    FORMAL_DIR = HERE

if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import privacy_scan  # noqa: E402
import verify_zar14x20_mbf_farkas_length_checked_bridge_20261225 as bridge  # noqa: E402
import verify_zar14x20_w134_n8eq3_p3_p4_20261222 as bv  # noqa: E402
import verify_zar14x20_w134_n8eq3_p3orb16_p4orb28_20261221 as v3  # noqa: E402
import verify_zar14x20_w134_n8eq3_p4_tight77_20261222 as p4  # noqa: E402

BUNDLE_PATH = DATA_DIR / "zar14x20_w134_n8eq3_p4_tight77_certs_20261222.json.xz.b64"
UPSTREAM_VERIFIER_PATH = TOOLS_DIR / "verify_zar14x20_w134_n8eq3_p4_tight77_20261222.py"
BRIDGE_VERIFIER_PATH = TOOLS_DIR / "verify_zar14x20_mbf_farkas_length_checked_bridge_20261225.py"
LEAN_BRIDGE_PATH = FORMAL_DIR / "Zar14x20BoundedMBFFarkasBridge20261225.lean"
LEAN_PR91_PATH = FORMAL_DIR / "Zar14x20W134N8Eq3P4Tight77Soundness20261222.lean"
LEAN_COI0_SYNC_PATH = FORMAL_DIR / "pr106_coi0_nonvacuity_sync_20261226.lean"
LEAN_REAL_PR91_E2E_PATH = FORMAL_DIR / "pr106_real_pr91_cert_end_to_end_20261226.lean"
ALL_LEAN_MODULES = (
    LEAN_PR91_PATH,
    LEAN_BRIDGE_PATH,
    LEAN_COI0_SYNC_PATH,
    LEAN_REAL_PR91_E2E_PATH,
)
EXPECTED_LEAN_COI0_SYNC_SHA256 = (
    "567e463fcf8f0dc9f041d2641a90f4d258c19e42a209b27fa4425aa3049f2239"
)
EXPECTED_LEAN_REAL_PR91_E2E_SHA256 = (
    "f0731e177eb123fff3f3882dc14bf0e15143b468dcb33d46174ce8bb7ccdc5ed"
)


def _find_lean_binary() -> str | None:
    on_path = shutil.which("lean")
    if on_path:
        return on_path
    elan_lean = Path.home() / ".elan" / "bin" / "lean"
    if elan_lean.is_file():
        return str(elan_lean)
    return None


def _strip_print_axioms_lines(src: str) -> str:
    return (
        "\n".join(
            ln for ln in src.splitlines() if not ln.startswith("#print axioms ")
        )
        + "\n"
    )


def _extract_lean_list_literal(src: str, def_name: str) -> Any:
    marker = f"def {def_name} :"
    idx = src.find(marker)
    if idx < 0:
        raise ValueError(f"Missing definition {def_name}")
    assign_idx = src.find(":=", idx)
    open_idx = src.find("[", assign_idx)
    close_idx = src.find("]", open_idx)
    if assign_idx < 0 or open_idx < 0 or close_idx < 0:
        raise ValueError(f"Malformed list literal for {def_name}")
    cleaned = src[open_idx : close_idx + 1].replace(" : Int)", ")")
    return ast.literal_eval(cleaned)


class TestZar14x20MBFFarkasLengthCheckedBridge(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.xz_bytes = bridge.load_xz_or_b64(BUNDLE_PATH)
        cls.bundle_dict = json.loads(lzma.decompress(cls.xz_bytes).decode("utf-8"))
        cls.result = bridge.verify_bundle_bytes_checked(cls.xz_bytes)

    def test_01_upstream_sha256_preserved_and_353_bridge_stats(self) -> None:
        v_sha = hashlib.sha256(UPSTREAM_VERIFIER_PATH.read_bytes()).hexdigest()
        b_sha = hashlib.sha256(BUNDLE_PATH.read_bytes()).hexdigest()
        self.assertEqual(v_sha, bridge.EXPECTED_PR91_VERIFIER_SHA256)
        self.assertEqual(b_sha, bridge.EXPECTED_PR91_CERT_B64_SHA256)

        r = self.result
        self.assertEqual(r["bridge_status"], "ZAR14X20_MBF_FARKAS_LENGTH_CHECKED_BRIDGE_OK")
        self.assertEqual(r["status"], "ZAR14X20_W134_N8EQ3_P4_TIGHT77_VERIFIED_OK")
        self.assertEqual(r["total_farkas_certs_verified"], 353)
        self.assertEqual(r["total_trivial_certs_verified"], 0)
        self.assertEqual(r["kind_counts"], {"FARKAS": 353})
        self.assertEqual(r["total_candidate_vars"], 321533)
        self.assertEqual(r["min_len_rcs"], 428)
        self.assertEqual(r["max_len_rcs"], 1583)
        self.assertEqual(r["certs_with_neg_rc"], 342)
        self.assertEqual(r["certs_with_penalty_gt_0"], 342)
        self.assertEqual(r["certs_with_zero_penalty"], 11)
        self.assertEqual(r["total_neg_rc_vars"], 17889)
        self.assertEqual(r["total_ub1_vars"], 321533)
        self.assertEqual(r["total_ub2_vars"], 0)
        self.assertEqual(r["certs_with_ub1_weight"], 353)
        self.assertEqual(r["certs_with_ub2_weight"], 0)
        self.assertEqual(r["min_base_rhs"], -3130)
        self.assertEqual(r["max_base_rhs"], -5)
        self.assertEqual(r["min_penalty"], 0)
        self.assertEqual(r["max_penalty"], 368)
        self.assertEqual(r["min_total_rhs"], -3128)
        self.assertEqual(r["max_total_rhs"], -1)
        self.assertLess(r["max_total_rhs"], 0)

    def test_02_length_mismatch_dot_int_truncation_attack(self) -> None:
        short_rcs = [-3]
        full_rcs = [-3, 5]
        xs = [1, 1]
        truncated_zip_dot = sum(a * b for a, b in zip(short_rcs, xs))
        self.assertEqual(truncated_zip_dot, -3)
        self.assertLess(truncated_zip_dot, 0)
        self.assertEqual(bridge.dot_int_exact(full_rcs, xs), 2)
        self.assertGreaterEqual(bridge.dot_int_exact(full_rcs, xs), 0)

        with self.assertRaises(bridge.LengthMismatchError):
            bridge.dot_int_exact(short_rcs, xs)
        with self.assertRaises(bridge.LengthMismatchError):
            bridge.dot_int_exact(full_rcs, [1])

    def test_03_length_mismatch_penalty_and_vector_verifier(self) -> None:
        with self.assertRaises(bridge.LengthMismatchError):
            bridge.mbf_upper_penalty([-3, 2], [1])
        with self.assertRaises(bridge.LengthMismatchError):
            bridge.mbf_upper_penalty([-3], [1, 1])
        with self.assertRaises(bridge.LengthMismatchError):
            bridge.verify_bounded_mbf_farkas_vector([-3], [1, 1], -3)
        with self.assertRaises(bridge.LengthMismatchError):
            bridge.verify_bounded_mbf_farkas_vector([-3, 1], [1, 1], -3, expected_len=3)
        with self.assertRaises(bridge.LengthMismatchError):
            bridge.check_pointwise_bounded([1, 0], [1])
        self.assertTrue(bridge.check_pointwise_bounded([1, 0], [1, 2]))
        self.assertFalse(bridge.check_pointwise_bounded([2, 0], [1, 2]))
        self.assertFalse(bridge.check_pointwise_bounded([-1, 0], [1, 2]))

    def test_04_penalty_omission_and_multiplicity_underestimation(self) -> None:
        rcs = [-3, 1]
        ubs = [1, 1]
        xs = [1, 0]
        self.assertTrue(bridge.check_pointwise_bounded(xs, ubs))
        base_rhs = -2
        self.assertLess(base_rhs, 0)
        penalty = bridge.mbf_upper_penalty(rcs, ubs)
        self.assertEqual(penalty, 3)
        self.assertGreaterEqual(base_rhs + penalty, 0)
        with self.assertRaises(bridge.PenaltyBoundError):
            bridge.verify_bounded_mbf_farkas_vector(rcs, ubs, base_rhs)

        rcs_m2 = [-2]
        xs_m2 = [2]
        self.assertTrue(bridge.check_pointwise_bounded(xs_m2, [2]))
        base_rhs_m2 = -3
        self.assertEqual(
            bridge.verify_bounded_mbf_farkas_vector(rcs_m2, [1], base_rhs_m2)["total_rhs"],
            -1,
        )
        with self.assertRaises(bridge.PenaltyBoundError):
            bridge.verify_bounded_mbf_farkas_vector(rcs_m2, [2], base_rhs_m2)

        with self.assertRaises(bridge.PenaltyBoundError):
            bridge.mbf_upper_penalty([-2], [-1])
        with self.assertRaises(bridge.PenaltyBoundError):
            bridge.check_pointwise_bounded([0], [-1])
        self.assertEqual(bridge.mbf_upper_penalty([0, 5, 100], [2, 2, 1]), 0)
        self.assertEqual(bridge.mbf_upper_penalty([-4, 7], [2, 2]), 8)

    def test_05_real_pr91_tamper_penalty_and_zero_slack_rejected(self) -> None:
        bad = copy.deepcopy(self.bundle_dict)
        cert = bad["p4_orb16_tight77"]["ov5_5col_kills"][0]["cert"]
        self.assertEqual(cert["kind"], "FARKAS")
        cert["y_eq"]["7"] = int(cert["y_eq"]["7"]) + 10_000_000
        with self.assertRaises(bridge.VerificationError):
            bridge.verify_bundle_dict_checked(bad)

        s16 = self.bundle_dict["p4_orb16_tight77"]
        cols16 = s16["cols3"]
        krec = s16["ov5_5col_kills"][0]
        fixed_cols = cols16 + krec["pair"]
        rcs_real, ubs_real, base_rhs_real, by_w, _ = bridge.extract_farkas_vectors(
            fixed_cols, {7: 6, 6: 9}, v3.P4_AP, krec["cert"], None
        )
        self.assertEqual(len(rcs_real), len(ubs_real))
        self.assertEqual(len(rcs_real), sum(len(ms) for ms in by_w.values()))
        pen_real = bridge.mbf_upper_penalty(rcs_real, ubs_real)
        with self.assertRaises(bridge.PenaltyBoundError):
            bridge.verify_bounded_mbf_farkas_vector(rcs_real, ubs_real, -pen_real)
        with self.assertRaises(bridge.LengthMismatchError):
            bridge.verify_bounded_mbf_farkas_vector(
                rcs_real[:-1], ubs_real, base_rhs_real, expected_len=len(rcs_real)
            )

    def test_06_hygiene_ast_privacy_and_lean_static_audit(self) -> None:
        home_marker = b"/" + b"home" + b"/" + b"alp"
        py_files = (BRIDGE_VERIFIER_PATH, Path(__file__).resolve())
        for py_fp in py_files:
            raw = py_fp.read_bytes()
            self.assertEqual(raw.count(36), 0, f"Byte 36 found in {py_fp.name}")
            self.assertNotIn(home_marker, raw, f"Host path found in {py_fp.name}")
            txt = raw.decode("utf-8")
            self.assertEqual(
                privacy_scan.findings(txt), [], f"privacy_scan finding in {py_fp.name}"
            )
            tree = ast.parse(txt)
            self.assertFalse(
                any(isinstance(n, ast.Assert) for n in ast.walk(tree)),
                f"ast.Assert found in {py_fp.name}",
            )
            self.assertFalse(
                any(
                    isinstance(n, ast.Constant) and isinstance(n.value, float)
                    for n in ast.walk(tree)
                ),
                f"Float literal found in {py_fp.name}",
            )
            self.assertFalse(
                any(
                    isinstance(n, ast.Call)
                    and isinstance(n.func, ast.Name)
                    and n.func.id == "float"
                    for n in ast.walk(tree)
                ),
                f"float() call found in {py_fp.name}",
            )

        for l_fp in ALL_LEAN_MODULES:
            self.assertTrue(l_fp.is_file(), f"Missing Lean file {l_fp.name}")
            raw = l_fp.read_bytes()
            self.assertEqual(raw.count(36), 0, f"Byte 36 found in {l_fp.name}")
            self.assertNotIn(home_marker, raw, f"Host path found in {l_fp.name}")
            lean_txt = raw.decode("utf-8")
            self.assertEqual(
                privacy_scan.findings(lean_txt),
                [],
                f"privacy_scan finding in {l_fp.name}",
            )
            for banned in ("sor" + "ry", "ad" + "mit", "native_" + "decide", "axi" + "om "):
                self.assertNotIn(banned, lean_txt, f"Banned token {banned!r} in {l_fp.name}")
        pr91_txt = LEAN_PR91_PATH.read_text(encoding="utf-8")
        for req_sym in (
            "PointwiseBounded",
            "dotIntExact",
            "dotInt_eq_dotIntExact_of_length_eq",
            "mbfUpperPenalty",
            "bounded_mbf_farkas_infeasible_checked",
            "p4_ov5_pair_elimination_via_checked_farkas",
            "orbit_peeling_via_checked_farkas",
        ):
            self.assertIn(req_sym, pr91_txt)

        sync_txt = LEAN_COI0_SYNC_PATH.read_text(encoding="utf-8")
        for req_sym in (
            "bridge_soundness_fn_sync",
            "bridge_soundness_pointwise_bounded_iff",
            "strict_constructive_p4_ov5_nonvacuity",
            "strict_constructive_orbit_peeling_nonvacuity",
        ):
            self.assertIn(req_sym, sync_txt)

        e2e_txt = LEAN_REAL_PR91_E2E_PATH.read_text(encoding="utf-8")
        for req_sym in (
            "real_mbf_primal_implies_dual_le",
            "end_to_end_real_pr91_orbit_peeling_1397",
            "end_to_end_real_pr91_ov5_pair_4439_5403",
            "razor_sharp_real_pr91_4717_certificate",
        ):
            self.assertIn(req_sym, e2e_txt)

    def test_07_lean4_kernel_regression_gate(self) -> None:
        lean_bin = _find_lean_binary()
        if lean_bin is None:
            self.skipTest("lean binary not installed in this environment")
        banned_ax = "sor" + "ryAx"
        for l_fp in ALL_LEAN_MODULES:
            self.assertTrue(l_fp.is_file(), f"Missing Lean file {l_fp.name}")
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(l_fp)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(
                proc.returncode,
                0,
                f"Lean kernel check failed on {l_fp.name}: {proc.stderr}\n{proc.stdout}",
            )
            self.assertNotIn(banned_ax, proc.stdout)
            self.assertNotIn("Lean.ofReduceBool", proc.stdout)

        bridge_src = LEAN_BRIDGE_PATH.read_text(encoding="utf-8")
        ns = "Zar14x20BoundedMBFFarkasBridge20261225"
        neg_len_snippet = (
            bridge_src
            + f"\nexample : {ns}.dotIntChecked [-3] [1, 1] = some (-3) := by decide\n"
        )
        neg_pen_snippet = (
            bridge_src
            + "\nexample : False :=\n"
            + f"  {ns}.bounded_mbf_farkas_infeasible_checked [-2, 1] [1, 0] [1, 1] (-2)\n"
            + "    rfl\n"
            + f"    ({ns}.PointwiseBounded.cons (by omega) (by omega)\n"
            + f"      ({ns}.PointwiseBounded.cons (by omega) (by omega) {ns}.PointwiseBounded.nil))\n"
            + "    (by decide)\n"
            + "    (by decide)\n"
        )
        with tempfile.TemporaryDirectory() as tmpdir:
            for fname, snippet in (
                ("NegLenMismatch.lean", neg_len_snippet),
                ("NegOmittedPenalty.lean", neg_pen_snippet),
            ):
                neg_fp = Path(tmpdir) / fname
                neg_fp.write_text(snippet, encoding="utf-8")
                neg_proc = subprocess.run(
                    [lean_bin, "--trust=0", "-DwarningAsError=true", str(neg_fp)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                combined_err = (neg_proc.stdout or "") + "\n" + (neg_proc.stderr or "")
                self.assertNotEqual(
                    neg_proc.returncode,
                    0,
                    f"Expected Lean 4 kernel to reject {fname}",
                )
                self.assertNotIn("unknown identifier", combined_err)
                self.assertIn("proved that the proposition", combined_err)

    def test_08_zero_diff_prefix_sync_and_real_pr91_vector_provenance(self) -> None:
        sync_bytes = LEAN_COI0_SYNC_PATH.read_bytes()
        e2e_bytes = LEAN_REAL_PR91_E2E_PATH.read_bytes()
        self.assertEqual(len(sync_bytes), 29487)
        self.assertEqual(len(e2e_bytes), 46532)
        self.assertEqual(
            hashlib.sha256(sync_bytes).hexdigest(), EXPECTED_LEAN_COI0_SYNC_SHA256
        )
        self.assertEqual(
            hashlib.sha256(e2e_bytes).hexdigest(), EXPECTED_LEAN_REAL_PR91_E2E_SHA256
        )

        b_clean = _strip_print_axioms_lines(LEAN_BRIDGE_PATH.read_text(encoding="utf-8"))
        s_clean = _strip_print_axioms_lines(LEAN_PR91_PATH.read_text(encoding="utf-8"))
        sync_txt = sync_bytes.decode("utf-8")
        e2e_txt = e2e_bytes.decode("utf-8")
        self.assertTrue(
            sync_txt.startswith(b_clean + s_clean),
            "pr106_coi0_nonvacuity_sync_20261226.lean drifted from Bridge + Soundness prefix",
        )
        self.assertTrue(
            e2e_txt.startswith(s_clean),
            "pr106_real_pr91_cert_end_to_end_20261226.lean drifted from Soundness prefix",
        )

        s16 = self.bundle_dict["p4_orb16_tight77"]
        cols16 = s16["cols3"]
        cf3 = [sum(1 for c in cols16 if (c & t) == t) for t in bv.TRIPLES]
        bt3 = [bv.TRIPLES[i] for i, v in enumerate(cf3) if v >= 2]
        c7_all = [
            m
            for m in bv.ALL_MASKS[7]
            if all((m & c).bit_count() in v3.P4_AP["7_8"] for c in cols16)
            and not any((m & t) == t for t in bt3)
        ]
        o4: dict[tuple[int, ...], list[int]] = {}
        for m in c7_all:
            o4.setdefault(bv.canon4_w8887(cols16 + [m]), []).append(m)
        up11 = {int(x) for x in s16["upstream_11_reps"]}
        surv4 = {min(ms): sorted(ms) for ms in o4.values() if min(ms) in up11}
        pool7_11 = sorted(m for ms in surv4.values() for m in ms)
        pool6 = v3.verify_c6_pool_sieve_stdlib(
            cols16,
            pool7_11,
            {7: 8, 6: 8},
            v3.P4_AP,
            s16["c6_4col_sieve_kills"],
            s16["pool6_surv_count"],
            Counter(),
        )

        # 1. Real PR #91 certificate 1: r4 = 1397 final_cert from raw 14-bit masks & active triple.
        rec1397 = s16["joint_iter5_kills"]["1397"]
        fixed4_1397 = cols16 + [1397]
        cf4_1397 = [sum(1 for c in fixed4_1397 if (c & t) == t) for t in v3.TRIPLES]
        bt4_1397 = [v3.TRIPLES[i] for i, v in enumerate(cf4_1397) if v >= 2]
        pool_1397 = sorted(
            m
            for m in pool7_11
            if (m & 1397).bit_count() in v3.P4_AP["7_7"]
            and not any((m & t) == t for t in bt4_1397)
        )
        for rnd in rec1397["rounds"]:
            orbs5: dict[tuple[int, ...], list[int]] = {}
            for m in pool_1397:
                orbs5.setdefault(bv.canon5_s3(fixed4_1397 + [m]), []).append(m)
            rep_to_ms5 = {
                int(ms5[0]): sorted(int(x) for x in ms5) for ms5 in orbs5.values()
            }
            pool_1397 = sorted(
                x
                for r5, ms5 in sorted(rep_to_ms5.items())
                if str(r5) not in rnd["kills"]
                for x in ms5
            )
        rcs1397, ubs1397, base1397, by_w1397, _ = bridge.extract_farkas_vectors(
            fixed4_1397,
            {7: 7, 6: 9},
            v3.P4_AP,
            rec1397["final_cert"],
            {7: pool_1397, 6: pool6},
        )
        act1397 = [
            (v3.TRIPLES[ti], 2 - cf4_1397[ti], val)
            for ti, val in rec1397["final_cert"]["y_ub"]
        ]
        self.assertEqual(
            _extract_lean_list_literal(e2e_txt, "peel1397Masks6"), by_w1397[6]
        )
        self.assertEqual(
            _extract_lean_list_literal(e2e_txt, "peel1397Masks7"), by_w1397[7]
        )
        self.assertEqual(
            [tuple(x) for x in _extract_lean_list_literal(e2e_txt, "peel1397Active")],
            act1397,
        )
        self.assertEqual(base1397, -5)
        self.assertEqual(bridge.mbf_upper_penalty(rcs1397, ubs1397), 2)

        # 2. Real PR #91 certificate 2: ov5_6col_kills[20] pair=[4439, 5403] from raw masks.
        s3 = self.bundle_dict["p4_orb3_tight77"]
        cols3 = s3["cols3"]
        fixed4_o3 = cols3 + [s3["fixed_4th_col"]]
        cf4_o3 = [sum(1 for c in fixed4_o3 if (c & t) == t) for t in bv.TRIPLES]
        bt4_o3 = [bv.TRIPLES[i] for i, v in enumerate(cf4_o3) if v >= 2]
        cand5 = [
            m
            for m in bv.ALL_MASKS[7]
            if all((m & c).bit_count() in v3.P4_AP["7_8"] for c in cols3)
            and (m & 3277).bit_count() in v3.P4_AP["7_7"]
            and not any((m & t) == t for t in bt4_o3)
        ]
        o5: dict[tuple[int, ...], list[int]] = {}
        for m in cand5:
            o5.setdefault(bv.canon5_s3(fixed4_o3 + [m]), []).append(m)
        up10 = {int(x) for x in s3["upstream_10_reps"]}
        pool7_o3 = sorted(m for ms in o5.values() if ms[0] in up10 for m in ms)
        self.assertIn(1447, pool7_o3)
        k20 = s3["ov5_6col_kills"][20]
        self.assertEqual(k20["pair"], [4439, 5403])
        fixed6_20 = fixed4_o3 + k20["pair"]
        cf6_20 = [sum(1 for c in fixed6_20 if (c & t) == t) for t in v3.TRIPLES]
        rcs20, ubs20, base20, by_w20, _ = bridge.extract_farkas_vectors(
            fixed6_20, {7: 5, 6: 9}, v3.P4_AP, k20["cert"], {7: pool7_o3}
        )
        act20 = [
            (v3.TRIPLES[ti], 2 - cf6_20[ti], val) for ti, val in k20["cert"]["y_ub"]
        ]
        self.assertEqual(
            _extract_lean_list_literal(e2e_txt, "ov5Pair20Masks6"), by_w20[6]
        )
        self.assertEqual(
            _extract_lean_list_literal(e2e_txt, "ov5Pair20Masks7"), by_w20[7]
        )
        self.assertEqual(
            [tuple(x) for x in _extract_lean_list_literal(e2e_txt, "ov5Pair20Active")],
            act20,
        )
        self.assertEqual(
            _extract_lean_list_literal(e2e_txt, "ov5Pair20RcsVec"), rcs20
        )
        self.assertEqual(base20, -241)
        self.assertEqual(bridge.mbf_upper_penalty(rcs20, ubs20), 25)

        # 3. Real PR #91 certificate 3: r4=1367, it=0, r5=4717 pre-extracted 847-element rcs vector
        #    (linking the embedded rcs vector directly back to raw PR #91 masks & unique total_rhs=-1).
        k4717 = s16["joint_iter5_kills"]["1367"]["rounds"][0]["kills"]["4717"]
        rcs4717, ubs4717, base4717, _, _ = bridge.extract_farkas_vectors(
            cols16 + [1367, 4717],
            {7: 6, 6: 9},
            v3.P4_AP,
            k4717["cert"],
            {7: pool7_11, 6: pool6},
        )
        self.assertEqual(len(rcs4717), 847)
        self.assertEqual(ubs4717, [1] * 847)
        self.assertEqual(
            _extract_lean_list_literal(e2e_txt, "tight4717RcsVec"), rcs4717
        )
        self.assertEqual(base4717, -28)
        self.assertEqual(bridge.mbf_upper_penalty(rcs4717, ubs4717), 27)
        self.assertEqual(base4717 + bridge.mbf_upper_penalty(rcs4717, ubs4717), -1)

        telemetry: list[dict[str, Any]] = []
        orig_fn = v3.verify_mbf_cert_stdlib

        def _collect(
            fixed_cols: list[int],
            rem_dict: dict[int, int],
            ap_eff: dict[str, list[int]],
            cert: dict[str, Any],
            allowed: dict[int, list[int]] | None,
            st: Counter,
        ) -> None:
            bridge.verify_mbf_cert_length_checked(
                fixed_cols, rem_dict, ap_eff, cert, allowed, st, telemetry=telemetry
            )

        v3.verify_mbf_cert_stdlib = _collect
        try:
            p4.verify_bundle_dict(self.bundle_dict)
        finally:
            v3.verify_mbf_cert_stdlib = orig_fn
        sharp_minus_one = [
            rec for rec in telemetry if rec.get("kind") == "FARKAS" and rec["total_rhs"] == -1
        ]
        self.assertEqual(len(sharp_minus_one), 1)
        self.assertEqual(sharp_minus_one[0]["len_rcs"], 847)
        self.assertEqual(sharp_minus_one[0]["base_rhs"], -28)
        self.assertEqual(sharp_minus_one[0]["penalty"], 27)


if __name__ == "__main__":
    unittest.main()
