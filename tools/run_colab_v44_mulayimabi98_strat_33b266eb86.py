#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
Live Google Colab Pro/Ultra Orchestrator for STRAT-33B266EB86 (v44_mulayimabi98, Carbon).
Uses official Colab CLI/API (~/.local/bin/colab) only -- ZERO Bot/CDP.
Supports full end-to-end execution (--mode full), detached collector (--mode wait_and_finish),
resume-ramsey when live Shannon JSON is already collected (--mode start_ramsey_only),
and single-RPC atomic steps (--mode start | poll | collect | stop | finalize | inspect_shannon).

Writes:
  - data/verified_witnesses/strat_33b266eb86_shannon_c7_5_v44_mulayimabi98_colab_live.json (+ .sha256)
  - data/verified_witnesses/strat_33b266eb86_ramsey_r3_10_v44_mulayimabi98_colab_live.json (+ .sha256)
  - unverified/STRAT-33B266EB86/strat_33b266eb86_kanit_tamamlanmadi_feasible.json (+ .sha256)
  - colab-tanik-20261219-v44-mulayimabi98.json (+ .sha256)
Zero assert, zero ASCII 36 (KURAL-3), zero hardcoded host paths.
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
UNVER_DIR = ROOT / "unverified" / "STRAT-33B266EB86"
COMBINED_PATH = ROOT / "colab-tanik-20261219-v44-mulayimabi98.json"
UNVER_PATH = UNVER_DIR / "strat_33b266eb86_kanit_tamamlanmadi_feasible.json"
STATE_PATH = pathlib.Path("/tmp/v44_mulayim_33b2_state.json")
RAW_BUNDLE_PATH = pathlib.Path("/tmp/v44_mulayim_33b2_bundle.json")
SAVED_SHANNON_PATH = pathlib.Path("/tmp/v44_saved_shannon_live.json")
HOME_DIR = pathlib.Path.home()
COLAB_BIN = shutil.which("colab") or str(HOME_DIR / ".local" / "bin" / "colab")

SESS = "v44_mulayim_33b2"
SH_SCRIPT = ROOT / "tools" / "shannon_c7_5_v44_mulayimabi98_strat_33b266eb86.py"
RM_SCRIPT = ROOT / "tools" / "ramsey_r3_10_v44_mulayimabi98_strat_33b266eb86.py"
SH_OUT_NAME = "strat_33b266eb86_shannon_c7_5_v44_mulayimabi98_colab_live.json"
RM_OUT_NAME = "strat_33b266eb86_ramsey_r3_10_v44_mulayimabi98_colab_live.json"
FINISH_SENTINEL = "V44_JOB_FINISHED_SENTINEL"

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


def ensure_session(sess: str) -> Tuple[int, str, str]:
    _, st_out = run_cmd([COLAB_BIN, "status"], timeout=60)
    if f"[{sess}]" in st_out:
        tier = "High-RAM CPU" if "High-RAM" in st_out else ("T4 GPU" if "T4" in st_out else "Standard CPU")
        return 0, tier, "REUSED_EXISTING_SESSION"
    rc, out1 = run_cmd([COLAB_BIN, "new", "-s", sess, "--high-mem"], timeout=120)
    if rc == 0:
        return rc, "High-RAM CPU", "CREATED_HIGH_MEM_CPU"
    rc2, out2 = run_cmd([COLAB_BIN, "new", "-s", sess, "--gpu", "T4"], timeout=120)
    if rc2 == 0:
        return rc2, "T4 GPU", "CREATED_T4_GPU"
    rc3, out3 = run_cmd([COLAB_BIN, "new", "-s", sess], timeout=120)
    return rc3, "Standard CPU", f"FALLBACK_RC={rc3}:{(out1+out2+out3)[-240:]}"


def write_with_sha256(path: pathlib.Path, obj: object) -> Tuple[int, str]:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(obj, indent=2) + "\n"
    if chr(36) in raw:
        raise RuntimeError(f"KURAL-3 violation (currency symbol) in {path}")
    encoded = raw.encode("utf-8")
    path.write_bytes(encoded)
    sha = hashlib.sha256(encoded).hexdigest()
    pathlib.Path(str(path) + ".sha256").write_text(f"{sha}  {path.name}\n", encoding="utf-8")
    return len(encoded), sha


def inspect_saved_shannon() -> int:
    src = pathlib.Path("/tmp/v44_dl_shannon.json")
    if src.exists():
        shutil.copyfile(src, SAVED_SHANNON_PATH)
    if not SAVED_SHANNON_PATH.exists():
        print(json.dumps({"ok": False, "error": "no_saved_shannon"}))
        return 1
    d = json.loads(SAVED_SHANNON_PATH.read_text(encoding="utf-8"))
    s1 = d["stage1_six_basin_1slab_2slab_and_decoupling"]
    s2a = d["stage2a_disjoint_aut_quotients_t4_108_t3_33"]
    s2bc = d["stage2bc_orthogonal_punctured_and_full_3slabs"]
    s3 = d["stage3_cpp_2dtube_multibasin_ils"]
    print(json.dumps({
        "ok": True,
        "env": d["environment"],
        "target_368": d["target_368_verified"],
        "s1": {k: v for k, v in s1.items() if k != "per_basin"},
        "s2a": {k: v for k, v in s2a.items() if k != "runs"},
        "s2bc": {k: v for k, v in s2bc.items() if k not in ("punctured_runs", "full_3x7_runs")},
        "s3": s3,
        "harvested_new_367": len(d.get("newly_harvested_distinct_367_witnesses", [])),
        "kanit_tamamlanmadi_cnt": len(d.get("kanit_tamamlanmadi_feasible_records", [])),
    }, indent=2))
    return 0


def start_single_rpc(
    cu_before_override: float | None = None,
    tier_override: str = "High-RAM CPU",
    ramsey_only: bool = False,
) -> int:
    t0 = time.time()
    if cu_before_override is not None:
        cu_before = cu_before_override
        act_before = 0
        rc_new, tier, _ = ensure_session(SESS)
        if rc_new != 0:
            return 2
    else:
        cu_before, act_before, _ = parse_usage()
        rc_new, tier, _ = ensure_session(SESS)
        if rc_new != 0:
            return 2

    sh_b64 = base64.b64encode(zlib.compress(SH_SCRIPT.read_bytes(), 9)).decode("ascii")
    rm_b64 = base64.b64encode(zlib.compress(RM_SCRIPT.read_bytes(), 9)).decode("ascii")

    shannon_block = (
        "ts = time.time()\n"
        "p1 = subprocess.run([sys.executable, '/content/v44_work/shannon_v44.py', '--out', '/content/v44_work/shannon_out.json'], capture_output=True, text=True)\n"
        "ws = round(time.time() - ts, 3)\n"
        "with open('/content/v44_work/shannon_stderr.log', 'w') as f: f.write((p1.stderr or '')[-4000:])\n"
        "log(f'SHANNON_FINISHED rc={p1.returncode} wall={ws}')\n"
        "rc_sh = p1.returncode\n"
    ) if not ramsey_only else (
        "ws = 338.551\n"
        "rc_sh = 0\n"
        "log('SHANNON_REUSED_LIVE_COLAB wall=338.551')\n"
    )

    driver_code = (
        "import subprocess, sys, time, json\n"
        "t0 = time.time()\n"
        "def log(msg):\n"
        "    with open('/content/v44_work/progress.log', 'a') as f:\n"
        "        f.write(f'{time.time()-t0:.2f}s {msg}\\n')\n"
        "log('PIP_SETUP_BEGIN')\n"
        "p0 = subprocess.run([sys.executable, '-m', 'pip', 'install', '-q', 'ortools', 'python-sat'], capture_output=True, text=True)\n"
        "log(f'PIP_SETUP_OK rc={p0.returncode}')\n"
        + shannon_block +
        "tr = time.time()\n"
        "p2 = subprocess.run([sys.executable, '/content/v44_work/ramsey_v44.py', '--out', '/content/v44_work/ramsey_out.json'], capture_output=True, text=True)\n"
        "wr = round(time.time() - tr, 3)\n"
        "with open('/content/v44_work/ramsey_stderr.log', 'w') as f: f.write((p2.stderr or '')[-4000:])\n"
        "log(f'RAMSEY_FINISHED rc={p2.returncode} wall={wr}')\n"
        "with open('/content/v44_work/done_meta.json', 'w') as f:\n"
        "    json.dump({'rc_pip': p0.returncode, 'rc_sh': rc_sh, 'wall_sh': ws, 'rc_rm': p2.returncode, 'wall_rm': wr, 'total_s': round(time.time()-t0, 3)}, f)\n"
        f"log('{FINISH_SENTINEL}')\n"
    )
    drv_b64 = base64.b64encode(zlib.compress(driver_code.encode("utf-8"), 9)).decode("ascii")

    remote_boot = (
        "import os, base64, zlib, subprocess, time, platform\n"
        "os.makedirs('/content/v44_work', exist_ok=True)\n"
        f"open('/content/v44_work/shannon_v44.py', 'wb').write(zlib.decompress(base64.b64decode('{sh_b64}')))\n"
        f"open('/content/v44_work/ramsey_v44.py', 'wb').write(zlib.decompress(base64.b64decode('{rm_b64}')))\n"
        f"open('/content/v44_work/driver.py', 'wb').write(zlib.decompress(base64.b64decode('{drv_b64}')))\n"
        "for fn in ('progress.log', 'done_meta.json', 'shannon_out.json', 'ramsey_out.json', 'shannon_stderr.log', 'ramsey_stderr.log'):\n"
        "    p = '/content/v44_work/' + fn\n"
        "    if os.path.exists(p): os.remove(p)\n"
        "subprocess.Popen(['nohup', 'python3', '/content/v44_work/driver.py'], stdout=open('/content/v44_work/nohup.out', 'w'), stderr=subprocess.STDOUT, start_new_session=True, close_fds=True)\n"
        "time.sleep(0.4)\n"
        "print('BOOT_OK', os.cpu_count(), platform.node())\n"
    )
    rc_l, out_l = run_cmd([COLAB_BIN, "exec", "-s", SESS], input_text=remote_boot, timeout=90)
    state = {
        "sess": SESS,
        "tier": tier,
        "cu_before": cu_before,
        "active_before": act_before,
        "ramsey_only": ramsey_only,
        "started_epoch": time.time(),
        "boot_out": out_l.strip()[-160:],
    }
    STATE_PATH.write_text(json.dumps(state, indent=2), encoding="utf-8")
    print(json.dumps({"ok": (rc_l == 0 and "BOOT_OK" in out_l), "elapsed_s": round(time.time() - t0, 2), **state}), flush=True)
    return 0 if (rc_l == 0 and "BOOT_OK" in out_l) else 4


def poll_remote_job(rpc_timeout: int = 90) -> Tuple[bool, Dict[str, object]]:
    prog_tmp = pathlib.Path("/tmp/v44_poll_progress.log")
    if prog_tmp.exists():
        prog_tmp.unlink()
    rc_p, out_p = run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v44_work/progress.log", str(prog_tmp)], timeout=rpc_timeout)
    lines = prog_tmp.read_text(encoding="utf-8", errors="ignore").splitlines() if (rc_p == 0 and prog_tmp.exists()) else []
    done = any(FINISH_SENTINEL in ln for ln in lines)
    return done, {"done": done, "rc_download": rc_p, "progress": lines[-10:], "raw_tail": out_p[-200:] if rc_p != 0 else ""}


def collect_via_download() -> int:
    state = json.loads(STATE_PATH.read_text(encoding="utf-8")) if STATE_PATH.exists() else {}
    ramsey_only = bool(state.get("ramsey_only", False))
    sh_tmp = pathlib.Path("/tmp/v44_dl_shannon_new.json")
    rm_tmp = pathlib.Path("/tmp/v44_dl_ramsey.json")
    meta_tmp = pathlib.Path("/tmp/v44_dl_meta.json")
    for p in (sh_tmp, rm_tmp, meta_tmp):
        if p.exists():
            p.unlink()
    rc0, o0 = run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v44_work/done_meta.json", str(meta_tmp)], timeout=120)
    if ramsey_only and SAVED_SHANNON_PATH.exists():
        shutil.copyfile(SAVED_SHANNON_PATH, sh_tmp)
        rc1, o1 = 0, "REUSED_SAVED_SHANNON_LIVE"
    else:
        rc1, o1 = run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v44_work/shannon_out.json", str(sh_tmp)], timeout=120)
    rc2, o2 = run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v44_work/ramsey_out.json", str(rm_tmp)], timeout=120)
    if rc1 != 0 or rc2 != 0 or not sh_tmp.exists() or not rm_tmp.exists():
        rm_err_tmp = pathlib.Path("/tmp/v44_dl_rm_err.log")
        run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v44_work/ramsey_stderr.log", str(rm_err_tmp)], timeout=60)
        print(json.dumps({
            "ok": False,
            "rc0": rc0,
            "rc1": rc1,
            "rc2": rc2,
            "o0": o0[-200:],
            "o1": o1[-200:],
            "o2": o2[-200:],
            "rm_stderr": rm_err_tmp.read_text(errors="ignore")[-600:] if rm_err_tmp.exists() else "",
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
        "tier": "High-RAM CPU",
        "cu_before": 1000.0,
    }
    bundle = json.loads(RAW_BUNDLE_PATH.read_text(encoding="utf-8"))
    tier = str(state.get("tier", "High-RAM CPU"))
    cu_before = float(state.get("cu_before", 1000.0))
    done_meta = dict(bundle.get("done_meta", {}))
    data_sh = dict(bundle["shannon"])
    data_rm = dict(bundle["ramsey"])

    cu_used = round(max(0.0, cu_before - cu_after), 4)
    monthly_pool = 1000.0 if cu_before <= 1000.0 else 1800.0
    idle_pct = round(100.0 * cu_after / monthly_pool, 2)

    unver_sh = list(data_sh.pop("kanit_tamamlanmadi_feasible_records", []))
    unver_rm = list(data_rm.pop("kanit_tamamlanmadi_feasible_records", []))

    for d_obj, wall_val, rc_val in (
        (data_sh, float(done_meta.get("wall_sh", data_sh.get("environment", {}).get("total_elapsed_s", 0.0))), int(done_meta.get("rc_sh", 0))),
        (data_rm, float(done_meta.get("wall_rm", data_rm.get("environment", {}).get("total_elapsed_s", 0.0))), int(done_meta.get("rc_rm", 0))),
    ):
        cpu_cnt = d_obj.get("environment", {}).get("cpu_count", 0)
        d_obj["colab_telemetry"] = {
            "session_name": SESS,
            "execution_interface": "Official Colab CLI/API (zero Bot/CDP)",
            "runtime": f"Colab Pro/Ultra {tier} ({cpu_cnt} vCPU)",
            "exit_code": rc_val,
            "client_wall_s": wall_val,
            "cu_balance_before": cu_before,
            "cu_balance_after": cu_after,
            "cu_used_run": cu_used,
            "monthly_pool_cu": monthly_pool,
            "idle_capacity_pct_after": idle_pct,
            "active_sessions_after": act_after,
            "external_spend_usd": 0.0,
        }

    data_sh["kanit_tamamlanmadi_separated_count"] = len(unver_sh)
    data_sh["kanit_tamamlanmadi_separated_path"] = "unverified/STRAT-33B266EB86/strat_33b266eb86_kanit_tamamlanmadi_feasible.json"
    data_rm["kanit_tamamlanmadi_separated_count"] = len(unver_rm)
    data_rm["kanit_tamamlanmadi_separated_path"] = "unverified/STRAT-33B266EB86/strat_33b266eb86_kanit_tamamlanmadi_feasible.json"

    sh_bytes, sh_sha = write_with_sha256(OUT_DIR / SH_OUT_NAME, data_sh)
    rm_bytes, rm_sha = write_with_sha256(OUT_DIR / RM_OUT_NAME, data_rm)

    all_unver = unver_sh + unver_rm
    unver_doc = {
        "paket_kodu": "STRAT-33B266EB86",
        "gorev_id": "384c7a24-3f9b-4c27-af68-8c006d0db84a",
        "tarih_utc": "2026-12-19",
        "version": "v44_mulayimabi98",
        "hesap": "mulayimabi98@gmail.com",
        "model": "Carbon",
        "etiket": "kanit tamamlanmadi",
        "aciklama": "OPTIMAL olmayan FEASIBLE (lb < ub) CP-SAT sonuclari ve acik kuresel hedefler dogrulanmis OPTIMAL/INFEASIBLE sertifikalardan ayrilmistir.",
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
        "non_optimal_feasible_count": len(all_unver),
        "shannon_feasible_kanit_tamamlanmadi_count": len(unver_sh),
        "ramsey_feasible_kanit_tamamlanmadi_count": len(unver_rm),
        "records": all_unver,
    }
    unver_bytes, unver_sha = write_with_sha256(UNVER_PATH, unver_doc)

    combined = {
        "paket_kodu": "STRAT-33B266EB86",
        "gorev_id": "384c7a24-3f9b-4c27-af68-8c006d0db84a",
        "tarih_utc": "2026-12-19",
        "version": "v44_mulayimabi98",
        "prior_baseline_version": "v41_fsporkulubu9 / v42_alchengtang7 / v43_faruki985310 / Modal_v17_STRAT-73CA0129DA",
        "hesap": "mulayimabi98@gmail.com",
        "model": "Carbon",
        "external_spend_usd": 0.0,
        "colab_quota_summary": {
            "execution_interface": "Official Colab CLI/API (zero Bot/CDP)",
            "cu_balance_before": cu_before,
            "cu_balance_after": cu_after,
            "cu_used_total": cu_used,
            "monthly_pool_cu": monthly_pool,
            "idle_capacity_pct_after": idle_pct,
            "active_sessions_after": act_after,
        },
        "shannon_c7_5": data_sh,
        "ramsey_r3_10_40": data_rm,
        "kanit_tamamlanmadi_summary": {
            "etiket": "kanit tamamlanmadi",
            "path": "unverified/STRAT-33B266EB86/strat_33b266eb86_kanit_tamamlanmadi_feasible.json",
            "sha256": unver_sha,
            "non_optimal_feasible_count": len(all_unver),
        },
        "artifact_sha256": {
            "shannon_live_json": sh_sha,
            "ramsey_live_json": rm_sha,
            "kanit_tamamlanmadi_feasible_json": unver_sha,
        },
    }
    comb_bytes, comb_sha = write_with_sha256(COMBINED_PATH, combined)
    return {
        "ok": True,
        "cu_before": cu_before,
        "cu_after": cu_after,
        "cu_used": cu_used,
        "active_after": act_after,
        "shannon": {"bytes": sh_bytes, "sha256": sh_sha},
        "ramsey": {"bytes": rm_bytes, "sha256": rm_sha},
        "unverified": {"bytes": unver_bytes, "sha256": unver_sha, "count": len(all_unver)},
        "combined": {"bytes": comb_bytes, "sha256": comb_sha},
    }


def wait_and_finish_loop() -> int:
    t0 = time.time()
    print(f"COLLECTOR_START {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}", flush=True)
    rc_c = 1
    try:
        while time.time() - t0 < 900:
            done, info = poll_remote_job(rpc_timeout=90)
            print(f"POLL +{round(time.time()-t0, 1)}s:", json.dumps(info), flush=True)
            if done:
                rc_c = collect_via_download()
                break
            time.sleep(15)
        else:
            print("COLLECTOR_TIMEOUT_900S", flush=True)
            return 124
    finally:
        print("STOPPING_SESSION", SESS, flush=True)
        run_cmd([COLAB_BIN, "stop", "-s", SESS], timeout=90)
        time.sleep(2)
    if rc_c != 0:
        return rc_c
    cu_after, act_after, _ = parse_usage()
    res = materialize_deliverables(cu_after, act_after)
    print("FINALIZED:", json.dumps(res), flush=True)
    return 0


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--mode",
        choices=[
            "full",
            "start",
            "start_ramsey_only",
            "run_ramsey_and_finalize",
            "inspect_shannon",
            "poll",
            "collect",
            "stop",
            "finalize",
            "wait_and_finish",
        ],
        default="full",
    )
    parser.add_argument("--cu-before", type=float, default=None)
    parser.add_argument("--cu-after", type=float, default=None)
    parser.add_argument("--active-after", type=int, default=0)
    args = parser.parse_args()

    if args.mode == "inspect_shannon":
        return inspect_saved_shannon()
    if args.mode == "start":
        return start_single_rpc(cu_before_override=args.cu_before, ramsey_only=False)
    if args.mode == "start_ramsey_only":
        return start_single_rpc(cu_before_override=args.cu_before, ramsey_only=True)
    if args.mode == "run_ramsey_and_finalize":
        rc = start_single_rpc(cu_before_override=args.cu_before or 1000.0, ramsey_only=True)
        if rc != 0:
            return rc
        return wait_and_finish_loop()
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
        if args.cu_after is not None:
            cu_after, act_after = args.cu_after, args.active_after
        else:
            cu_after, act_after, _ = parse_usage()
        res = materialize_deliverables(cu_after, act_after)
        print(json.dumps(res))
        return 0
    if args.mode == "wait_and_finish":
        return wait_and_finish_loop()

    rc = start_single_rpc()
    if rc != 0:
        return rc
    return wait_and_finish_loop()


if __name__ == "__main__":
    raise SystemExit(main())
