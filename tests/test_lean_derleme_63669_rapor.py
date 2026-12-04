# SPDX-License-Identifier: MIT
r"""Unit tests for EYLEM-63669 (STRAT-37F4894941 & PAKET-E63669-L4L6-ISO-BUILD-20261205)
isolated Lean recovery report, admission gate, L4/L6 seals, and formal/erdos272/ sync.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import tempfile
import unittest

from tools.eylem_63669_izole_lean_kurtarma import (
    build_isolated_lean_path,
    classify_lean_failure,
    evaluate_admission_gate,
    prefetch_olean_page_cache,
    scan_hardlink_chain,
    sha256_file,
    stage_unlinked_file,
    sync_verified_layer_to_dir,
    verify_erdos272_l4_sharp_small_n,
    verify_erdos272_l6_witness_source,
)

ROOT = Path(__file__).resolve().parent.parent
REPORT_MD = ROOT / "lean_derleme_63669_rapor.md"
DATA_JSON = ROOT / "data" / "lean_derleme_63669_izole_katmanlar.json"
TOOL_PY = ROOT / "tools" / "eylem_63669_izole_lean_kurtarma.py"
LEAN_SOUNDNESS = ROOT / "formal" / "Erdos272IsolatedBuildAdmissionSoundness.lean"
FORMAL_L4 = ROOT / "formal" / "Erdos272L4SharpDegreeTheorem.lean"
FORMAL_L6 = ROOT / "formal" / "Erdos272L6Witness17Card134.lean"
ERDOS272_DIR = ROOT / "formal" / "erdos272"
ERDOS272_README = ERDOS272_DIR / "README.md"
ERDOS272_L4 = ERDOS272_DIR / "Erdos272L4SharpDegreeTheorem.lean"
ERDOS272_L6 = ERDOS272_DIR / "Erdos272L6Witness17Card134.lean"

SHA256_RE = re.compile(r"^[0-9a-f]{64}\Z")
FORBIDDEN_CURRENCY_CHARS = (chr(36), "\u20ac", "\u00a3", "\u20ba", "\u00a5")


class TestEylem63669AdmissionOperator(unittest.TestCase):
    def test_admission_blocks_active_hardlink_overload_and_low_ram(self) -> None:
        blocked_hl = evaluate_admission_gate(
            avail_ram_mib=31240.0,
            swap_used_mib=15360.0,
            swap_total_mib=16384.0,
            load_1m=12.0,
            cpu_cores=12,
            expected_peak_rss_mib=7600.0,
            active_hardlink_pids=[1636776],
        )
        self.assertFalse(blocked_hl.admitted)
        self.assertIn("BLOCKED_ACTIVE_HARDLINK_PROC", blocked_hl.reason)

        blocked_load = evaluate_admission_gate(
            avail_ram_mib=31240.0,
            swap_used_mib=15360.0,
            swap_total_mib=16384.0,
            load_1m=48.5,
            cpu_cores=12,
            expected_peak_rss_mib=7600.0,
        )
        self.assertFalse(blocked_load.admitted)
        self.assertIn("BLOCKED_HOST_LOAD_HIGH", blocked_load.reason)

        blocked_ram = evaluate_admission_gate(
            avail_ram_mib=9000.0,
            swap_used_mib=14000.0,
            swap_total_mib=16384.0,
            load_1m=6.0,
            cpu_cores=12,
            expected_peak_rss_mib=7600.0,
            reserve_ram_mib=4096.0,
        )
        self.assertFalse(blocked_ram.admitted)
        self.assertEqual(blocked_ram.reason, "BLOCKED_INSUFFICIENT_AVAILABLE_RAM")

    def test_admission_accepts_recovered_host_with_single_thread_9g_cap(self) -> None:
        ok = evaluate_admission_gate(
            avail_ram_mib=31240.0,
            swap_used_mib=11040.0,
            swap_total_mib=16384.0,
            load_1m=13.90,
            cpu_cores=12,
            expected_peak_rss_mib=7600.0,
        )
        self.assertTrue(ok.admitted)
        self.assertEqual(ok.recommended_threads, 1)
        self.assertEqual(ok.recommended_memory_max_gib, 9)
        self.assertEqual(ok.recommended_cpu_quota_pct, 100)
        self.assertEqual(ok.recommended_io_class, "best-effort")
        self.assertEqual(ok.estimated_swap_spill_mib, 0.0)
        self.assertGreaterEqual(ok.max_safe_workers, 3)

    def test_hardlink_scanner_unlinked_staging_and_qd_prefetch(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            base = Path(tmpdir)
            src_dir = base / "shared"
            src_dir.mkdir()
            f1 = src_dir / "a.olean"
            f2 = src_dir / "b.olean"
            f1.write_bytes(b"lean-olean-payload-272")
            os.link(f1, f2)

            census = scan_hardlink_chain(src_dir)
            self.assertEqual(census["total_files"], 2)
            self.assertEqual(census["hardlinked_files"], 2)
            self.assertEqual(census["max_nlink"], 2)

            iso_dst = base / "isolated" / "a.olean"
            staged = stage_unlinked_file(f1, iso_dst)
            self.assertEqual(staged["nlink"], 1)
            self.assertNotEqual(staged["inode"], f1.stat().st_ino)

            iso_census = scan_hardlink_chain(base / "isolated")
            self.assertEqual(iso_census["hardlinked_files"], 0)
            self.assertEqual(iso_census["max_nlink"], 1)

            pref = prefetch_olean_page_cache([base / "isolated"], max_workers=4)
            self.assertEqual(pref["candidate_files"], 1)
            self.assertEqual(pref["files_warmed"], 1)
            self.assertEqual(pref["bytes_warmed"], len(b"lean-olean-payload-272"))

    def test_sync_verified_layer_to_dir_gate(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            base = Path(tmpdir)
            src = base / "formal" / "SampleLayer.lean"
            src.parent.mkdir(parents=True)
            src.write_text("-- sample verified layer\n", encoding="utf-8")
            digest = sha256_file(src)
            good_seal = {
                "layer_id": "L_SAMPLE",
                "exit_code": 0,
                "warning_as_error": True,
                "has_sorry_ax": False,
                "source_sha256": digest,
                "olean": {
                    "sha256": "a" * 64,
                    "bytes": 4096,
                    "nlink": 1,
                },
            }
            target_dir = base / "formal" / "erdos272"
            res = sync_verified_layer_to_dir(src, target_dir, good_seal)
            self.assertTrue(res["byte_identical"])
            self.assertEqual(res["target_nlink"], 1)
            self.assertEqual(res["target_sha256"], digest)

            for bad_patch in (
                {"exit_code": 1},
                {"warning_as_error": False},
                {"has_sorry_ax": True},
                {"source_sha256": "b" * 64},
            ):
                bad_seal = dict(good_seal)
                bad_seal.update(bad_patch)
                with self.assertRaises(ValueError):
                    sync_verified_layer_to_dir(src, target_dir, bad_seal)

    def test_failure_classifier_buckets_and_lean_path_order(self) -> None:
        lp = build_isolated_lean_path(
            Path("/iso/build/lib/lean"),
            Path("/fc"),
            Path("/elan/lib/lean"),
            ["mathlib"],
        )
        parts = lp.split(":")
        self.assertEqual(parts[0], "/iso/build/lib/lean")
        self.assertEqual(parts[-1], "/elan/lib/lean")

        self.assertEqual(classify_lean_failure(0, "'x' depends on axioms: [propext]")["category"], "CLEAN_PASS")
        self.assertEqual(classify_lean_failure(0, "'x' depends on axioms: [sorryAx]")["category"], "SORRY_AX_TAINTED")
        self.assertEqual(
            classify_lean_failure(1, "272.lean:45:4: warning: declaration uses `sorry`")["category"],
            "UPSTREAM_SORRY_STUB_WAE",
        )
        self.assertEqual(
            classify_lean_failure(1, "warning: Unused tactic linter: `exact hd21` does nothing")["category"],
            "LINTER_DEAD_TACTIC_WAE",
        )
        self.assertEqual(
            classify_lean_failure(1, "input file must be contained in root directory")["category"],
            "ROOT_DIR_CONTAINMENT",
        )
        self.assertEqual(
            classify_lean_failure(1, "failed to create file '=/tmp/out.olean'")["category"],
            "CLI_OUTPUT_PATH_SYNTAX",
        )
        self.assertEqual(
            classify_lean_failure(137, "", ru_maxrss_mib=6140.0, memory_max_mib=6144.0)["category"],
            "CGROUP_MEMORY_OR_OOM",
        )


class TestLeanDerleme63669Deliverables(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.report_text = REPORT_MD.read_text(encoding="utf-8")
        cls.data_raw = DATA_JSON.read_text(encoding="utf-8")
        cls.data = json.loads(cls.data_raw)
        cls.lean_text = LEAN_SOUNDNESS.read_text(encoding="utf-8")
        cls.tool_text = TOOL_PY.read_text(encoding="utf-8")
        cls.erdos272_readme = ERDOS272_README.read_text(encoding="utf-8")
        cls.l4_text = FORMAL_L4.read_text(encoding="utf-8")
        cls.l6_text = FORMAL_L6.read_text(encoding="utf-8")

    def test_zero_currency_symbols_and_usd_compliance(self) -> None:
        for path_label, content in (
            ("lean_derleme_63669_rapor.md", self.report_text),
            ("lean_derleme_63669_izole_katmanlar.json", self.data_raw),
            ("Erdos272IsolatedBuildAdmissionSoundness.lean", self.lean_text),
            ("eylem_63669_izole_lean_kurtarma.py", self.tool_text),
            ("formal/erdos272/README.md", self.erdos272_readme),
            ("formal/Erdos272L4SharpDegreeTheorem.lean", self.l4_text),
            ("formal/Erdos272L6Witness17Card134.lean", self.l6_text),
        ):
            for ch in FORBIDDEN_CURRENCY_CHARS:
                self.assertNotIn(ch, content, f"forbidden currency symbol {ch!r} found in {path_label}")
        self.assertIn("USD", self.report_text)
        self.assertEqual(self.data["cost_usd"], "0.0000 USD")

    def test_host_forensics_and_hardlink_audit_recorded(self) -> None:
        forensics = self.data["host_forensics"]
        self.assertFalse(forensics["pid_1636776_running"])
        self.assertEqual(forensics["active_hardlink_procs"], [])
        self.assertGreater(forensics["elan_toolchains_hardlinked_files"], 30000)
        self.assertEqual(forensics["fc_lake_hardlinked_files"], 0)
        self.assertIn("1636776", self.report_text)
        self.assertIn("/dev/zram0", self.report_text)
        self.assertIn("/swapfile", self.report_text)

    def test_per_layer_seals_olean_hashes_and_failure_diagnostics(self) -> None:
        layers = {entry["layer_id"]: entry for entry in self.data["layers"]}
        for ok_id in ("L0_272", "L1", "L2", "L3_canonical", "L4", "L6"):
            self.assertIn(ok_id, layers)
            rec = layers[ok_id]
            self.assertEqual(rec["exit_code"], 0)
            self.assertFalse(rec["has_sorry_ax"])
            self.assertIsNotNone(rec["olean"])
            self.assertEqual(rec["olean"]["nlink"], 1)
            self.assertRegex(rec["olean"]["sha256"], SHA256_RE)
            self.assertIn(rec["olean"]["sha256"], self.report_text)
            self.assertIn(rec["olean"]["path"], self.report_text)

        for strict_id in ("L1", "L2", "L3_canonical", "L4", "L6"):
            self.assertTrue(layers[strict_id]["warning_as_error"])
            self.assertIn(layers[strict_id]["olean"]["sha256"], self.erdos272_readme)

        for fail_id in ("L0_272_strict_wae", "L3_legacy_strict_wae"):
            self.assertIn(fail_id, layers)
            frec = layers[fail_id]
            self.assertNotEqual(frec["exit_code"], 0)
            self.assertIn("failure_classification", frec)

    def test_l4_and_l6_formal_erdos272_sync_and_combinatorial_verifiers(self) -> None:
        self.assertTrue(ERDOS272_L4.is_file())
        self.assertTrue(ERDOS272_L6.is_file())

        l4_sha = sha256_file(FORMAL_L4)
        l6_sha = sha256_file(FORMAL_L6)
        self.assertEqual(l4_sha, sha256_file(ERDOS272_L4))
        self.assertEqual(l6_sha, sha256_file(ERDOS272_L6))
        self.assertEqual(l4_sha, "147dddb096d70b2f745e53edee414683e318fcb07ccfebf362ced9ca6c3e0ec7")
        self.assertEqual(l6_sha, "b4d406b6c1cb74df457f1345df3b5e8142e5d4ef400306d42fdad4f7f33b81b1")
        self.assertIn(l4_sha, self.erdos272_readme)
        self.assertIn(l6_sha, self.erdos272_readme)

        layers = {entry["layer_id"]: entry for entry in self.data["layers"]}
        self.assertEqual(layers["L4"]["source_sha256"], l4_sha)
        self.assertEqual(layers["L6"]["source_sha256"], l6_sha)
        self.assertEqual(
            layers["L4"]["olean"]["sha256"],
            "42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719",
        )
        self.assertEqual(
            layers["L6"]["olean"]["sha256"],
            "975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7",
        )

        l6_audit = verify_erdos272_l6_witness_source(self.l6_text)
        self.assertTrue(l6_audit["valid"])
        self.assertEqual(l6_audit["card_g"], 134)
        self.assertEqual(l6_audit["relative_avoider_c"], [-8, -2, 1, 4])
        self.assertEqual(l6_audit["pairwise_ap_checks"], 8911)
        self.assertEqual(l6_audit["size_histogram"], {"2": 12, "3": 111, "4": 8, "5": 3})

        l4_small = verify_erdos272_l4_sharp_small_n(5)
        self.assertTrue(l4_small["all_within_choose_two_minus_one"])
        self.assertEqual(l4_small["per_n_max_card"], {"3": 2, "4": 5, "5": 9})

    def test_pure_init_soundness_theorems_present(self) -> None:
        self.assertNotIn("sorry", self.lean_text.lower())
        for thm in (
            "theorem single_worker_zero_swap_spill",
            "theorem parallel_workers_positive_swap_spill",
            "theorem cgroup_cap_below_rss_forces_spill",
            "theorem cgroup_cap_above_rss_zero_spill",
            "theorem sequential_three_layer_peak_le_sum",
            "theorem sequential_five_layer_peak_bounded",
            "theorem sequential_five_layer_peak_le_sum",
            "theorem fresh_isolated_copy_unaliased",
            "theorem layer_sync_admitted_sound",
            "theorem l4_good_pair_strict_deficit",
            "theorem l6_witness_17_partition_identity",
        ):
            self.assertIn(thm, self.lean_text)


if __name__ == "__main__":
    unittest.main()
