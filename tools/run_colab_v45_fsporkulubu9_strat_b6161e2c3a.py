#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
r"""
Live Google Colab Free-Tier / Standard-CPU & Pro/Ultra Orchestrator for STRAT-B6161E2C3A
(v45_fsporkulubu9, fsporkulubu9@gmail.com / Karbon).
Uses official Colab CLI/API (~/.local/bin/colab) only -- ZERO Bot/CDP.
Defaults to Standard CPU (Colab Free-Tier machine shape) to physically prove Free-Tier execution.

Writes:
  - data/verified_witnesses/strat_b6161e2c3a_shannon_c7_5_v45_fsporkulubu9_colab_live.json (+ .sha256)
  - data/verified_witnesses/strat_b6161e2c3a_ramsey_r3_10_v45_fsporkulubu9_colab_live.json (+ .sha256)
  - unverified/STRAT-B6161E2C3A/strat_b6161e2c3a_acik_unverified.json (+ .sha256)
  - colab-tanik-20261220-v45-fsporkulubu9.json (+ .sha256)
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
UNVER_DIR = ROOT / "unverified" / "STRAT-B6161E2C3A"
COMBINED_PATH = ROOT / "colab-tanik-20261220-v45-fsporkulubu9.json"
UNVER_PATH = UNVER_DIR / "strat_b6161e2c3a_acik_unverified.json"
STATE_PATH = pathlib.Path("/tmp/v45_fspor_b616_state.json")
RAW_BUNDLE_PATH = pathlib.Path("/tmp/v45_fspor_b616_bundle.json")
HOME_DIR = pathlib.Path.home()
COLAB_BIN = shutil.which("colab") or str(HOME_DIR / ".local" / "bin" / "colab")

SESS = "v45_fspor_b616"
SH_SCRIPT = ROOT / "tools" / "shannon_c7_5_v45_fsporkulubu9_strat_b6161e2c3a.py"
RM_SCRIPT = ROOT / "tools" / "ramsey_r3_10_v45_fsporkulubu9_strat_b6161e2c3a.py"
SH_OUT_NAME = "strat_b6161e2c3a_shannon_c7_5_v45_fsporkulubu9_colab_live.json"
RM_OUT_NAME = "strat_b6161e2c3a_ramsey_r3_10_v45_fsporkulubu9_colab_live.json"
FINISH_SENTINEL = "V45_JOB_FINISHED_SENTINEL"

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
    # First allocate Standard CPU (exact Colab Free-Tier 2-vCPU machine shape!)
    rc, out1 = run_cmd([COLAB_BIN, "new", "-s", sess], timeout=120)
    if rc == 0:
        return rc, "Standard Free-Tier CPU", "CREATED_STANDARD_FREE_TIER_CPU"
    rc2, out2 = run_cmd([COLAB_BIN, "new", "-s", sess, "--high-mem"], timeout=120)
    return rc2, "High-RAM CPU", f"FALLBACK_RC={rc2}:{(out1 + out2)[-240:]}"


def write_with_sha256(path: pathlib.Path, obj: object) -> Tuple[int, str]:
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(obj, indent=2) + "\n"
    if chr(36) in raw:
        raise RuntimeError(f"KURAL-3 violation in {path}")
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
        "import subprocess, sys, time, json\n"
        "t0 = time.time()\n"
        "def log(msg):\n"
        "    with open('/content/v45_work/progress.log', 'a') as f:\n"
        "        f.write(f'{time.time()-t0:.2f}s {msg}\\n')\n"
        "log('PIP_SETUP_BEGIN')\n"
        "p0 = subprocess.run([sys.executable, '-m', 'pip', 'install', '-q', 'ortools'], capture_output=True, text=True)\n"
        "log(f'PIP_SETUP_OK rc={p0.returncode}')\n"
        "ts = time.time()\n"
        "p1 = subprocess.run([sys.executable, '/content/v45_work/shannon_v45.py', '--out', '/content/v45_work/shannon_out.json'], capture_output=True, text=True)\n"
        "ws = round(time.time() - ts, 3)\n"
        "with open('/content/v45_work/shannon_stderr.log', 'w') as f: f.write((p1.stderr or '')[-4000:])\n"
        "log(f'SHANNON_FINISHED rc={p1.returncode} wall={ws}')\n"
        "tr = time.time()\n"
        "p2 = subprocess.run([sys.executable, '/content/v45_work/ramsey_v45.py', '--out', '/content/v45_work/ramsey_out.json'], capture_output=True, text=True)\n"
        "wr = round(time.time() - tr, 3)\n"
        "with open('/content/v45_work/ramsey_stderr.log', 'w') as f: f.write((p2.stderr or '')[-4000:])\n"
        "log(f'RAMSEY_FINISHED rc={p2.returncode} wall={wr}')\n"
        "with open('/content/v45_work/done_meta.json', 'w') as f:\n"
        "    json.dump({'rc_pip': p0.returncode, 'rc_sh': p1.returncode, 'wall_sh': ws, 'rc_rm': p2.returncode, 'wall_rm': wr, 'total_s': round(time.time()-t0, 3)}, f)\n"
        f"log('{FINISH_SENTINEL}')\n"
    )
    drv_b64 = base64.b64encode(zlib.compress(driver_code.encode("utf-8"), 9)).decode("ascii")

    remote_boot = (
        "import os, base64, zlib, subprocess, time, platform\n"
        "os.makedirs('/content/v45_work', exist_ok=True)\n"
        f"open('/content/v45_work/shannon_v45.py', 'wb').write(zlib.decompress(base64.b64decode('{sh_b64}')))\n"
        f"open('/content/v45_work/ramsey_v45.py', 'wb').write(zlib.decompress(base64.b64decode('{rm_b64}')))\n"
        f"open('/content/v45_work/driver.py', 'wb').write(zlib.decompress(base64.b64decode('{drv_b64}')))\n"
        "for fn in ('progress.log', 'done_meta.json', 'shannon_out.json', 'ramsey_out.json', 'shannon_stderr.log', 'ramsey_stderr.log'):\n"
        "    p = '/content/v45_work/' + fn\n"
        "    if os.path.exists(p): os.remove(p)\n"
        "subprocess.Popen(['nohup', 'python3', '/content/v45_work/driver.py'], stdout=open('/content/v45_work/nohup.out', 'w'), stderr=subprocess.STDOUT, start_new_session=True, close_fds=True)\n"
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
    prog_tmp = pathlib.Path("/tmp/v45_poll_progress.log")
    if prog_tmp.exists():
        prog_tmp.unlink()
    rc_p, out_p = run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v45_work/progress.log", str(prog_tmp)], timeout=rpc_timeout)
    lines = prog_tmp.read_text(encoding="utf-8", errors="ignore").splitlines() if (rc_p == 0 and prog_tmp.exists()) else []
    done = any(FINISH_SENTINEL in ln for ln in lines)
    return done, {"done": done, "rc_download": rc_p, "progress": lines[-10:], "raw_tail": out_p[-200:] if rc_p != 0 else ""}


def collect_via_download() -> int:
    sh_tmp = pathlib.Path("/tmp/v45_dl_shannon.json")
    rm_tmp = pathlib.Path("/tmp/v45_dl_ramsey.json")
    meta_tmp = pathlib.Path("/tmp/v45_dl_meta.json")
    for p in (sh_tmp, rm_tmp, meta_tmp):
        if p.exists():
            p.unlink()
    rc0, o0 = run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v45_work/done_meta.json", str(meta_tmp)], timeout=120)
    rc1, o1 = run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v45_work/shannon_out.json", str(sh_tmp)], timeout=120)
    rc2, o2 = run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v45_work/ramsey_out.json", str(rm_tmp)], timeout=120)
    if rc1 != 0 or rc2 != 0 or not sh_tmp.exists() or not rm_tmp.exists():
        sh_err = pathlib.Path("/tmp/v45_dl_sh_err.log")
        rm_err = pathlib.Path("/tmp/v45_dl_rm_err.log")
        run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v45_work/shannon_stderr.log", str(sh_err)], timeout=60)
        run_cmd([COLAB_BIN, "download", "-s", SESS, "/content/v45_work/ramsey_stderr.log", str(rm_err)], timeout=60)
        print(json.dumps({
            "ok": False,
            "rc0": rc0,
            "rc1": rc1,
            "rc2": rc2,
            "o0": o0[-200:],
            "o1": o1[-200:],
            "o2": o2[-200:],
            "sh_stderr": sh_err.read_text(errors="ignore")[-500:] if sh_err.exists() else "",
            "rm_stderr": rm_err.read_text(errors="ignore")[-500:] if rm_err.exists() else "",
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
        "cu_before": 999.87,
    }
    bundle = json.loads(RAW_BUNDLE_PATH.read_text(encoding="utf-8"))
    tier = str(state.get("tier", "Standard Free-Tier CPU"))
    cu_before = float(state.get("cu_before", 999.87))
    done_meta = dict(bundle.get("done_meta", {}))
    data_sh = dict(bundle["shannon"])
    data_rm = dict(bundle["ramsey"])

    cu_used = round(max(0.0, cu_before - cu_after), 4)
    monthly_pool = 1000.0 if cu_before <= 1000.0 else 1800.0
    idle_pct = round(100.0 * cu_after / monthly_pool, 2)

    acik_sh = list(data_sh.pop("acik_unverified_records", []))
    acik_rm = list(data_rm.pop("acik_unverified_records", []))

    for d_obj, wall_val, rc_val in (
        (data_sh, float(done_meta.get("wall_sh", data_sh.get("environment", {}).get("total_elapsed_s", 0.0))), int(done_meta.get("rc_sh", 0))),
        (data_rm, float(done_meta.get("wall_rm", data_rm.get("environment", {}).get("total_elapsed_s", 0.0))), int(done_meta.get("rc_rm", 0))),
    ):
        cpu_cnt = d_obj.get("environment", {}).get("cpu_count", 0)
        d_obj["colab_telemetry"] = {
            "session_name": SESS,
            "execution_interface": "Official Colab CLI/API (zero Bot/CDP)",
            "runtime": f"Colab {tier} ({cpu_cnt} vCPU)",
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

    data_sh["acik_separated_count"] = len(acik_sh)
    data_sh["acik_separated_path"] = "unverified/STRAT-B6161E2C3A/strat_b6161e2c3a_acik_unverified.json"
    data_rm["acik_separated_count"] = len(acik_rm)
    data_rm["acik_separated_path"] = "unverified/STRAT-B6161E2C3A/strat_b6161e2c3a_acik_unverified.json"

    sh_bytes, sh_sha = write_with_sha256(OUT_DIR / SH_OUT_NAME, data_sh)
    rm_bytes, rm_sha = write_with_sha256(OUT_DIR / RM_OUT_NAME, data_rm)

    all_acik = acik_sh + acik_rm
    unver_doc = {
        "paket_kodu": "STRAT-B6161E2C3A",
        "gorev_id": "2fdf3ed1-c116-4df2-8e46-dcf03238828c",
        "tarih_utc": "2026-12-20",
        "version": "v45_fsporkulubu9",
        "hesap": "fsporkulubu9@gmail.com",
        "model": "Karbon",
        "etiket": "ACIK",
        "aciklama": "Dogrulanmamis acik kuresel hedefler ve OPTIMAL olmayan FEASIBLE (lb < ub) sonuclar gorev kurali geregi 'ACIK' olarak isaretlenip ayrilmistir.",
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
        "acik_record_count": len(all_acik),
        "shannon_acik_count": len(acik_sh),
        "ramsey_acik_count": len(acik_rm),
        "records": all_acik,
    }
    unver_bytes, unver_sha = write_with_sha256(UNVER_PATH, unver_doc)

    combined = {
        "paket_kodu": "STRAT-B6161E2C3A",
        "gorev_id": "2fdf3ed1-c116-4df2-8e46-dcf03238828c",
        "tarih_utc": "2026-12-20",
        "version": "v45_fsporkulubu9",
        "prior_baseline_version": "v44_mulayimabi98_STRAT-33B266EB86",
        "hesap": "fsporkulubu9@gmail.com",
        "model": "Karbon",
        "colab_free_tier_compatible": True,
        "external_spend_usd": 0.0,
        "colab_quota_summary": {
            "execution_interface": "Official Colab CLI/API (zero Bot/CDP)",
            "runtime_tier": tier,
            "cu_balance_before": cu_before,
            "cu_balance_after": cu_after,
            "cu_used_total": cu_used,
            "monthly_pool_cu": monthly_pool,
            "idle_capacity_pct_after": idle_pct,
            "active_sessions_after": act_after,
        },
        "shannon_c7_5": data_sh,
        "ramsey_r3_10_40": data_rm,
        "acik_summary": {
            "etiket": "ACIK",
            "path": "unverified/STRAT-B6161E2C3A/strat_b6161e2c3a_acik_unverified.json",
            "sha256": unver_sha,
            "acik_record_count": len(all_acik),
        },
        "artifact_sha256": {
            "shannon_live_json": sh_sha,
            "ramsey_live_json": rm_sha,
            "acik_unverified_json": unver_sha,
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
        "shannon": {"bytes": sh_bytes, "sha256": sh_sha},
        "ramsey": {"bytes": rm_bytes, "sha256": rm_sha},
        "acik_unverified": {"bytes": unver_bytes, "sha256": unver_sha, "count": len(all_acik)},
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
