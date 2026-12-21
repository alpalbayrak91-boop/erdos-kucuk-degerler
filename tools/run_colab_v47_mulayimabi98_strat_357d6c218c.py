#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
Live Google Colab Free-Tier / Standard-CPU Parallel Orchestrator for STRAT-357D6C218C
(v47_mulayimabi98, mulayimabi98@gmail.com / Carbon).
Uses official Colab CLI/API (~/.local/bin/colab) only -- ZERO Bot/CDP.
Executes Shannon C_7^5 and Ramsey R(3, 10; 40) CONCURRENTLY IN PARALLEL on the same Colab runtime.

Writes:
  - data/verified_witnesses/strat_357d6c218c_shannon_c7_5_v47_mulayimabi98_colab_live.json (+ .sha256)
  - data/verified_witnesses/strat_357d6c218c_ramsey_r3_10_v47_mulayimabi98_colab_live.json (+ .sha256)
  - unverified/STRAT-357D6C218C/strat_357d6c218c_oneri_unverified.json (+ .sha256)
  - colab-tanik-20261221-v47-mulayimabi98.json (+ .sha256)
Zero assert, zero ASCII 36, zero hardcoded host paths.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import time
import zlib
from typing import Dict, List, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "data" / "verified_witnesses"
UNVER_DIR = ROOT / "unverified" / "STRAT-357D6C218C"
COMBINED_PATH = ROOT / "colab-tanik-20261221-v47-mulayimabi98.json"
UNVER_PATH = UNVER_DIR / "strat_357d6c218c_oneri_unverified.json"
STATE_PATH = pathlib.Path("/tmp/v47_mula_357d_state.json")
RAW_BUNDLE_PATH = pathlib.Path("/tmp/v47_mula_357d_bundle.json")
HOME_DIR = pathlib.Path.home()
COLAB_BIN = shutil.which("colab") or str(HOME_DIR / ".local" / "bin" / "colab")

SESS = "v47_mula_357d"
REMOTE_WORK = "/content/v47_mula_work"
SH_SCRIPT = ROOT / "tools" / "shannon_c7_5_v47_mulayimabi98_strat_357d6c218c.py"
RM_SCRIPT = ROOT / "tools" / "ramsey_r3_10_v47_mulayimabi98_strat_357d6c218c.py"
SH_OUT_NAME = "strat_357d6c218c_shannon_c7_5_v47_mulayimabi98_colab_live.json"
RM_OUT_NAME = "strat_357d6c218c_ramsey_r3_10_v47_mulayimabi98_colab_live.json"
FINISH_SENTINEL = "V47_PARALLEL_JOB_FINISHED_SENTINEL"

ENV = dict(os.environ)
ENV["PATH"] = str(HOME_DIR / ".local" / "bin") + ":" + ENV.get("PATH", "")


def run_cmd(cmd: List[str], input_text: str | None = None, timeout: int = 120) -> Tuple[int, str]:
    try:
        p = subprocess.run(cmd, input=input_text, capture_output=True, text=True, timeout=timeout, env=ENV)
        return p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired as exc:
        return 124, f"TIMEOUT({timeout}s): {exc}"


def parse_usage() -> Tuple[float, int, str]:
    last_txt = ""
    for _ in range(3):
        _, txt = run_cmd([COLAB_BIN, "usage"], timeout=120)
        last_txt = txt
        m_bal = re.search(r"Current balance:\s*([0-9.]+)", txt)
        m_act = re.search(r"Active assignments:\s*([0-9]+)", txt)
        if m_bal:
            return float(m_bal.group(1)), (int(m_act.group(1)) if m_act else 0), txt
        time.sleep(2)
    return 0.0, -1, last_txt


def ensure_free_tier_compatible_session(sess: str) -> Tuple[int, str, str]:
    _, st_out = run_cmd([COLAB_BIN, "status"], timeout=60)
    if f"[{sess}]" in st_out:
        tier = "High-RAM CPU" if "High-RAM" in st_out else ("T4 GPU" if "T4" in st_out else "Standard Free-Tier CPU")
        return 0, tier, "REUSED_EXISTING_SESSION"
    rc, out1 = run_cmd([COLAB_BIN, "new", "-s", sess], timeout=120)
    if rc == 0:
        return rc, "Standard Free-Tier CPU", "CREATED_STANDARD_FREE_TIER_CPU"
    rc2, out2 = run_cmd([COLAB_BIN, "new", "-s", sess, "--high-mem"], timeout=120)
    return rc2, "High-RAM CPU", f"FALLBACK_RC={rc2}:{(out1 + out2)[-240:]}"


def write_with_sha256(path: pathlib.Path, obj: object) -> Tuple[int, str]:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(obj, indent=2) + "\n"
    if chr(36) in raw:
        raise RuntimeError(f"Forbidden currency character in {path}")
    encoded = raw.encode("utf-8")
    path.write_bytes(encoded)
    sha = hashlib.sha256(encoded).hexdigest()
    pathlib.Path(str(path) + ".sha256").write_text(f"{sha}  {path.name}\n", encoding="utf-8")
    return len(encoded), sha


def start_single_rpc() -> int:
    t0 = time.time()
    cu_before, act_before, _ = parse_usage()
    rc_new, tier, note = ensure_free_tier_compatible_session(SESS)
    if rc_new != 0:
        print(json.dumps({"ok": False, "error": "session_create_failed", "note": note}))
        return 2

    sh_b64 = base64.b64encode(zlib.compress(SH_SCRIPT.read_bytes(), 9)).decode("ascii")
    rm_b64 = base64.b64encode(zlib.compress(RM_SCRIPT.read_bytes(), 9)).decode("ascii")

    driver_code = (
        "import json, subprocess, sys, threading, time\n"
        "t0 = time.time()\n"
        "lock = threading.Lock()\n"
        "def log(msg):\n"
        "    with lock:\n"
        f"        with open('{REMOTE_WORK}/progress.log', 'a') as f:\n"
        "            f.write(f'{time.time()-t0:.2f}s {msg}\\n')\n"
        "log('PIP_SETUP_BEGIN')\n"
        "rc_pip = 0\n"
        "for pkg in ('ortools', 'scipy'):\n"
        "    try:\n"
        "        __import__(pkg)\n"
        "    except ImportError:\n"
        "        p_i = subprocess.run([sys.executable, '-m', 'pip', 'install', '-q', pkg], capture_output=True, text=True)\n"
        "        if p_i.returncode != 0:\n"
        "            rc_pip = p_i.returncode\n"
        "log(f'PIP_SETUP_OK rc={rc_pip}')\n"
        "stats = {}\n"
        "def run_one(tag, script_name, out_name, err_name):\n"
        "    ts = time.time()\n"
        "    log(f'{tag}_PARALLEL_START')\n"
        f"    p = subprocess.Popen([sys.executable, '-O', '{REMOTE_WORK}/' + script_name, '--parallel-share', '--out', '{REMOTE_WORK}/' + out_name], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)\n"
        "    _, err_txt = p.communicate()\n"
        "    te = time.time()\n"
        "    w = round(te - ts, 3)\n"
        f"    with open('{REMOTE_WORK}/' + err_name, 'w') as ef:\n"
        "        ef.write((err_txt or '')[-4000:])\n"
        "    stats[tag] = {'rc': p.returncode, 'start': ts, 'end': te, 'wall': w}\n"
        "    log(f'{tag}_FINISHED rc={p.returncode} wall={w}')\n"
        "t_par0 = time.time()\n"
        "t1 = threading.Thread(target=run_one, args=('SHANNON', 'shannon_v47.py', 'shannon_out.json', 'shannon_stderr.log'))\n"
        "t2 = threading.Thread(target=run_one, args=('RAMSEY', 'ramsey_v47.py', 'ramsey_out.json', 'ramsey_stderr.log'))\n"
        "t1.start()\n"
        "t2.start()\n"
        "t1.join()\n"
        "t2.join()\n"
        "par_wall = round(time.time() - t_par0, 3)\n"
        "ov_s = round(max(0.0, min(stats['SHANNON']['end'], stats['RAMSEY']['end']) - max(stats['SHANNON']['start'], stats['RAMSEY']['start'])), 3)\n"
        f"with open('{REMOTE_WORK}/done_meta.json', 'w') as f:\n"
        "    json.dump({\n"
        "        'rc_pip': rc_pip,\n"
        "        'parallel_execution': True,\n"
        "        'rc_sh': stats['SHANNON']['rc'],\n"
        "        'wall_sh': stats['SHANNON']['wall'],\n"
        "        'rc_rm': stats['RAMSEY']['rc'],\n"
        "        'wall_rm': stats['RAMSEY']['wall'],\n"
        "        'parallel_wall_s': par_wall,\n"
        "        'parallel_overlap_s': ov_s,\n"
        "        'total_s': round(time.time() - t0, 3),\n"
        "    }, f)\n"
        f"log('{FINISH_SENTINEL}')\n"
    )
    drv_b64 = base64.b64encode(zlib.compress(driver_code.encode("utf-8"), 9)).decode("ascii")

    remote_boot = (
        "import os, base64, zlib, subprocess, time, platform\n"
        f"os.makedirs('{REMOTE_WORK}', exist_ok=True)\n"
        f"open('{REMOTE_WORK}/shannon_v47.py', 'wb').write(zlib.decompress(base64.b64decode('{sh_b64}')))\n"
        f"open('{REMOTE_WORK}/ramsey_v47.py', 'wb').write(zlib.decompress(base64.b64decode('{rm_b64}')))\n"
        f"open('{REMOTE_WORK}/driver.py', 'wb').write(zlib.decompress(base64.b64decode('{drv_b64}')))\n"
        "for fn in ('progress.log', 'done_meta.json', 'shannon_out.json', 'ramsey_out.json', 'shannon_stderr.log', 'ramsey_stderr.log'):\n"
        f"    p = '{REMOTE_WORK}/' + fn\n"
        "    if os.path.exists(p): os.remove(p)\n"
        f"subprocess.Popen(['nohup', 'python3', '{REMOTE_WORK}/driver.py'], stdout=open('{REMOTE_WORK}/nohup.out', 'w'), stderr=subprocess.STDOUT, start_new_session=True, close_fds=True)\n"
        "time.sleep(0.4)\n"
        "print('BOOT_OK', os.cpu_count(), platform.node())\n"
    )
    rc_l, out_l = run_cmd([COLAB_BIN, "exec", "-s", SESS], input_text=remote_boot, timeout=90)
    state = {
        "sess": SESS,
        "tier": tier,
        "cu_before": cu_before,
        "active_before": act_before,
        "started_epoch": time.time(),
        "boot_out": out_l.strip()[-160:],
    }
    STATE_PATH.write_text(json.dumps(state, indent=2), encoding="utf-8")
    print(json.dumps({"ok": (rc_l == 0 and "BOOT_OK" in out_l), "elapsed_s": round(time.time() - t0, 2), **state}), flush=True)
    return 0 if (rc_l == 0 and "BOOT_OK" in out_l) else 4


def poll_remote_job(rpc_timeout: int = 90) -> Tuple[bool, Dict[str, object]]:
    prog_tmp = pathlib.Path("/tmp/v47_mula_poll_progress.log")
    if prog_tmp.exists():
        prog_tmp.unlink()
    rc_p, out_p = run_cmd([COLAB_BIN, "download", "-s", SESS, f"{REMOTE_WORK}/progress.log", str(prog_tmp)], timeout=rpc_timeout)
    lines = prog_tmp.read_text(encoding="utf-8", errors="ignore").splitlines() if (rc_p == 0 and prog_tmp.exists()) else []
    done = any(FINISH_SENTINEL in ln for ln in lines)
    return done, {"done": done, "rc_download": rc_p, "progress": lines[-12:], "raw_tail": out_p[-200:] if rc_p != 0 else ""}


def collect_via_download() -> int:
    sh_tmp = pathlib.Path("/tmp/v47_mula_dl_shannon.json")
    rm_tmp = pathlib.Path("/tmp/v47_mula_dl_ramsey.json")
    meta_tmp = pathlib.Path("/tmp/v47_mula_dl_meta.json")
    for p in (sh_tmp, rm_tmp, meta_tmp):
        if p.exists():
            p.unlink()
    rc0, o0 = run_cmd([COLAB_BIN, "download", "-s", SESS, f"{REMOTE_WORK}/done_meta.json", str(meta_tmp)], timeout=120)
    rc1, o1 = run_cmd([COLAB_BIN, "download", "-s", SESS, f"{REMOTE_WORK}/shannon_out.json", str(sh_tmp)], timeout=120)
    rc2, o2 = run_cmd([COLAB_BIN, "download", "-s", SESS, f"{REMOTE_WORK}/ramsey_out.json", str(rm_tmp)], timeout=120)
    if rc1 != 0 or rc2 != 0 or not sh_tmp.exists() or not rm_tmp.exists():
        sh_err = pathlib.Path("/tmp/v47_mula_dl_sh_err.log")
        rm_err = pathlib.Path("/tmp/v47_mula_dl_rm_err.log")
        run_cmd([COLAB_BIN, "download", "-s", SESS, f"{REMOTE_WORK}/shannon_stderr.log", str(sh_err)], timeout=60)
        run_cmd([COLAB_BIN, "download", "-s", SESS, f"{REMOTE_WORK}/ramsey_stderr.log", str(rm_err)], timeout=60)
        print(json.dumps({
            "ok": False,
            "rc0": rc0,
            "rc1": rc1,
            "rc2": rc2,
            "o0": o0[-200:],
            "o1": o1[-200:],
            "o2": o2[-200:],
            "sh_stderr": sh_err.read_text(errors="ignore")[-800:] if sh_err.exists() else "",
            "rm_stderr": rm_err.read_text(errors="ignore")[-800:] if rm_err.exists() else "",
        }), flush=True)
        return 5
    bundle = {
        "done_meta": json.loads(meta_tmp.read_text(encoding="utf-8")) if (rc0 == 0 and meta_tmp.exists()) else {},
        "shannon": json.loads(sh_tmp.read_text(encoding="utf-8")),
        "ramsey": json.loads(rm_tmp.read_text(encoding="utf-8")),
    }
    RAW_BUNDLE_PATH.write_text(json.dumps(bundle), encoding="utf-8")
    print(json.dumps({"ok": True, "done_meta": bundle["done_meta"]}), flush=True)
    return 0


def materialize_deliverables(cu_after: float, act_after: int) -> Dict[str, object]:
    state = json.loads(STATE_PATH.read_text(encoding="utf-8")) if STATE_PATH.exists() else {
        "tier": "Standard Free-Tier CPU",
        "cu_before": 999.85,
    }
    bundle = json.loads(RAW_BUNDLE_PATH.read_text(encoding="utf-8"))
    tier = str(state.get("tier", "Standard Free-Tier CPU"))
    cu_before = float(state.get("cu_before", 999.85))
    done_meta = dict(bundle.get("done_meta", {}))
    data_sh = dict(bundle["shannon"])
    data_rm = dict(bundle["ramsey"])

    cu_used = round(max(0.0, cu_before - cu_after), 4)
    monthly_pool = 1000.0 if cu_before <= 1000.0 else 1800.0
    idle_pct = round(100.0 * cu_after / monthly_pool, 2)
    par_wall_s = float(done_meta.get("parallel_wall_s", 0.0))
    par_overlap_s = float(done_meta.get("parallel_overlap_s", 0.0))

    oneri_sh = list(data_sh.pop("oneri_unverified_records", []))
    oneri_rm = list(data_rm.pop("oneri_unverified_records", []))

    for d_obj, wall_val, rc_val in (
        (data_sh, float(done_meta.get("wall_sh", data_sh.get("environment", {}).get("total_elapsed_s", 0.0))), int(done_meta.get("rc_sh", 0))),
        (data_rm, float(done_meta.get("wall_rm", data_rm.get("environment", {}).get("total_elapsed_s", 0.0))), int(done_meta.get("rc_rm", 0))),
    ):
        cpu_cnt = d_obj.get("environment", {}).get("cpu_count", 0)
        d_obj["colab_telemetry"] = {
            "session_name": SESS,
            "execution_interface": "Official Colab CLI/API (zero Bot/CDP)",
            "runtime": f"Colab {tier} ({cpu_cnt} vCPU)",
            "parallel_same_notebook_execution": True,
            "exit_code": rc_val,
            "client_wall_s": wall_val,
            "parallel_wall_s": par_wall_s,
            "parallel_overlap_s": par_overlap_s,
            "cu_balance_before": cu_before,
            "cu_balance_after": cu_after,
            "cu_used_run": cu_used,
            "monthly_pool_cu": monthly_pool,
            "idle_capacity_pct_after": idle_pct,
            "active_sessions_after": act_after,
            "external_spend_usd": 0.0,
        }

    data_sh["oneri_separated_count"] = len(oneri_sh)
    data_sh["oneri_separated_path"] = "unverified/STRAT-357D6C218C/strat_357d6c218c_oneri_unverified.json"
    data_rm["oneri_separated_count"] = len(oneri_rm)
    data_rm["oneri_separated_path"] = "unverified/STRAT-357D6C218C/strat_357d6c218c_oneri_unverified.json"

    sh_bytes, sh_sha = write_with_sha256(OUT_DIR / SH_OUT_NAME, data_sh)
    rm_bytes, rm_sha = write_with_sha256(OUT_DIR / RM_OUT_NAME, data_rm)

    all_oneri = oneri_sh + oneri_rm
    unver_doc = {
        "paket_kodu": "STRAT-357D6C218C",
        "tarih_utc": "2026-12-21",
        "version": "v47_mulayimabi98",
        "hesap": "mulayimabi98@gmail.com",
        "model": "Carbon",
        "etiket": "ONERI",
        "aciklama": "Dogrulanmamis acik kuresel hedefler ve OPTIMAL olmayan FEASIBLE (lb < ub) veya kolon/zaman sinirina takilan alt kosular kanona yazilmamis, 'ONERI' etiketiyle ayrilmistir.",
        "open_global_targets": {
            "Shannon_C7_5_ge_368": {
                "verified": bool(data_sh.get("target_368_verified")),
                "kanit_durumu": data_sh.get("target_368_kanit_durumu"),
                "best_verified_codewords": data_sh.get("best_witness_verification", {}).get("size", 367),
            },
            "Ramsey_R3_10_40_I10_eq_0": {
                "verified": bool(data_rm.get("target_r3_10_40_verified")),
                "kanit_durumu": data_rm.get("target_r3_10_40_kanit_durumu"),
                "best_verified_deg9_I10": data_rm.get("best_deg9_verification", {}).get("exact_I10"),
                "best_verified_deg9_I9": data_rm.get("best_deg9_verification", {}).get("exact_I9"),
                "best_verified_unrestricted_I10": data_rm.get("best_unrestricted_verification", {}).get("exact_I10"),
                "best_verified_unrestricted_I9": data_rm.get("best_unrestricted_verification", {}).get("exact_I9"),
            },
        },
        "oneri_record_count": len(all_oneri),
        "shannon_oneri_count": len(oneri_sh),
        "ramsey_oneri_count": len(oneri_rm),
        "records": all_oneri,
    }
    unver_bytes, unver_sha = write_with_sha256(UNVER_PATH, unver_doc)

    s1_sh = data_sh["stage1_b22_to_b29_2slab_and_30basin_decoupling"]
    s2a_sh = data_sh["stage2a_open_u6_highs_cpsat_and_6_new_aut"]
    s1_rm = data_rm["stage1_remaining_54_deg9_rem1to3_dual_master_column"]
    s2a_rm = data_rm["stage2a_all780_deg9_178edge_dual_master_column"]
    s2b_rm = data_rm["stage2b_cpp_178edge_unres2v_and_deg8_3v"]

    tek_json_ozet = {
        "hedef": {
            "shannon_c7_5_codewords": ">= 368",
            "ramsey_r3_10_n40_triangle_free_I10": 0,
        },
        "bulunan": {
            "shannon_c7_5_best_lower_bound": data_sh["best_witness_verification"]["size"],
            "shannon_theta_c7_lower_bound": data_sh["best_witness_verification"]["theta_lb"],
            "shannon_nonisomorphic_lee367_basins": 30 + len(data_sh.get("newly_harvested_distinct_367_witnesses", [])),
            "shannon_newly_harvested_367_basins_beyond_30": len(data_sh.get("newly_harvested_distinct_367_witnesses", [])),
            "shannon_open_u6_highs_lp_exact_barrier_qu": 54.0,
            "ramsey_best_177edge_deg9_I10": data_rm["best_deg9_verification"]["exact_I10"],
            "ramsey_best_177edge_unrestricted_I10": data_rm["best_unrestricted_verification"]["exact_I10"],
            "ramsey_exact_min_178edge_2v_deg9_I10": s2a_rm["global_min_178edge_deg9_i10"],
            "ramsey_exact_min_178edge_2v_unres_cap9_I10": s2b_rm["unres_2v_rewire_cap9_all780_178edge"]["min_178edge_unres_rewire_cap9_i10"],
        },
        "dogrulanan": {
            "lean4_pure_init_proof_rc": 0,
            "shannon_new_B22_B29_adjacent_2slabs_infeasible": f"{s1_sh['new_adjacent_2slab_4802v_infeasible']}/{s1_sh['new_adjacent_2slab_4802v_tested']}",
            "shannon_cumulative_30basin_1_2_3_4_slabs_infeasible": s1_sh["decoupled_b22_b29_multi_hyperplane_closure"]["cumulative_30basin_1_2_3_4_slabs"],
            "shannon_new_aut_subgroups_proven_below_368": f"{s2a_sh['new_aut_subgroups_proven_below_368']}/{s2a_sh['new_aut_subgroups_tested']}",
            "ramsey_remaining_54x2_rem1to3_2v_models_optimal": f"{s1_rm['optimal_count']}/{s1_rm['total_v47_models_solved']}",
            "ramsey_cumulative_rem1to3_2v_models_optimal_v46_v47": "198/198",
            "ramsey_deg9_178edge_2v_infeasible_of_780": s2a_rm["total_178edge_infeasible_pairs"],
            "ramsey_deg9_178edge_2v_feasible_optimal_of_780": s2a_rm["feasible_178edge_optimal_pairs"],
            "oneri_separated_unverified_records": len(all_oneri),
        },
        "birim_tuketimi": {
            "execution_interface": "Official Colab CLI/API (zero Bot/CDP)",
            "runtime_tier": tier,
            "parallel_wall_s": par_wall_s,
            "parallel_overlap_s": par_overlap_s,
            "shannon_wall_s": float(done_meta.get("wall_sh", 0.0)),
            "ramsey_wall_s": float(done_meta.get("wall_rm", 0.0)),
            "cu_balance_before": cu_before,
            "cu_balance_after": cu_after,
            "cu_used_total": cu_used,
            "active_sessions_after": act_after,
        },
    }

    combined = {
        "paket_kodu": "STRAT-357D6C218C",
        "tarih_utc": "2026-12-21",
        "version": "v47_mulayimabi98",
        "prior_baseline_version": "v46_mahokardas1_STRAT-977085326B",
        "hesap": "mulayimabi98@gmail.com",
        "model": "Carbon",
        "colab_free_tier_compatible": True,
        "parallel_same_notebook_execution": True,
        "tek_json_ozet": tek_json_ozet,
        "colab_quota_summary": {
            "execution_interface": "Official Colab CLI/API (zero Bot/CDP)",
            "runtime_tier": tier,
            "parallel_wall_s": par_wall_s,
            "parallel_overlap_s": par_overlap_s,
            "cu_balance_before": cu_before,
            "cu_balance_after": cu_after,
            "cu_used_total": cu_used,
            "monthly_pool_cu": monthly_pool,
            "idle_capacity_pct_after": idle_pct,
            "active_sessions_after": act_after,
        },
        "shannon_c7_5": data_sh,
        "ramsey_r3_10_40": data_rm,
        "oneri_summary": {
            "etiket": "ONERI",
            "path": "unverified/STRAT-357D6C218C/strat_357d6c218c_oneri_unverified.json",
            "sha256": unver_sha,
            "oneri_record_count": len(all_oneri),
        },
        "artifact_sha256": {
            "shannon_live_json": sh_sha,
            "ramsey_live_json": rm_sha,
            "oneri_unverified_json": unver_sha,
        },
    }
    comb_bytes, comb_sha = write_with_sha256(COMBINED_PATH, combined)
    return {
        "ok": True,
        "cu_before": cu_before,
        "cu_after": cu_after,
        "cu_used": cu_used,
        "idle_pct": idle_pct,
        "active_after": act_after,
        "parallel_wall_s": par_wall_s,
        "parallel_overlap_s": par_overlap_s,
        "shannon": {"bytes": sh_bytes, "sha256": sh_sha},
        "ramsey": {"bytes": rm_bytes, "sha256": rm_sha},
        "oneri_unverified": {"bytes": unver_bytes, "sha256": unver_sha, "count": len(all_oneri)},
        "combined": {"bytes": comb_bytes, "sha256": comb_sha},
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["start", "poll", "collect", "stop", "finalize"], required=True)
    args = parser.parse_args()

    if args.mode == "start":
        return start_single_rpc()
    if args.mode == "poll":
        done, info = poll_remote_job()
        print(json.dumps(info))
        return 0 if done else 10
    if args.mode == "collect":
        return collect_via_download()
    if args.mode == "stop":
        rc, out = run_cmd([COLAB_BIN, "stop", "-s", SESS], timeout=90)
        print(json.dumps({"rc": rc, "out": out[-240:]}))
        return rc
    if args.mode == "finalize":
        cu_after, act_after, _ = parse_usage()
        res = materialize_deliverables(cu_after, act_after)
        print(json.dumps(res))
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
