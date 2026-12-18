#!/usr/bin/env python3
"""
Live Colab Pro/Ultra Orchestrator for STRAT-6EEC6BADF9 (v37_hortazork, Gemini).
Captures exact CU telemetry before/after, stops ONLY our own two sessions
(shannon_v37_hz, ramsey_v37_hz), and saves:
  - erdos-kucuk-degerler/data/verified_witnesses/strat_6eec6badf9_shannon_c7_5_v37_hortazork_colab_live.json
  - erdos-kucuk-degerler/data/verified_witnesses/strat_6eec6badf9_ramsey_r3_10_v37_hortazork_colab_live.json
  - erdos-kucuk-degerler/colab-tanik-20261218-v37-hortazork.json
Zero ast.Assert, zero ASCII 36, portable paths, API/CLI only (zero bot/CDP).
"""
from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import time
from typing import Dict, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "data" / "verified_witnesses"
COMBINED_PATH = ROOT / "colab-tanik-20261218-v37-hortazork.json"
HOME_DIR = pathlib.Path(os.environ.get("HOME", "."))
COLAB_BIN = shutil.which("colab") or str(HOME_DIR / ".local" / "bin" / "colab")

SESS_SH = "shannon_v37_hz"
SESS_RM = "ramsey_v37_hz"
SH_SCRIPT = ROOT / "tools" / "shannon_c7_5_v37_hortazork_strat_6eec6badf9.py"
RM_SCRIPT = ROOT / "tools" / "ramsey_r3_10_v37_hortazork_strat_6eec6badf9.py"
SH_OUT_NAME = "strat_6eec6badf9_shannon_c7_5_v37_hortazork_colab_live.json"
RM_OUT_NAME = "strat_6eec6badf9_ramsey_r3_10_v37_hortazork_colab_live.json"

ENV = dict(os.environ)
ENV["PATH"] = str(HOME_DIR / ".local" / "bin") + ":" + ENV.get("PATH", "")


def run_cmd(cmd: list[str], timeout: int = 360) -> Tuple[int, str]:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=ENV)
        return p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired as exc:
        return 124, f"TIMEOUT({timeout}s): {exc}"


def parse_usage() -> Tuple[float, int, str]:
    rc, txt = run_cmd([COLAB_BIN, "usage"], timeout=45)
    m_bal = re.search(r"Current balance:\s*([0-9.]+)", txt)
    m_act = re.search(r"Active assignments:\s*([0-9]+)", txt)
    bal = float(m_bal.group(1)) if m_bal else 0.0
    act = int(m_act.group(1)) if m_act else -1
    return bal, act, txt


def create_session(sess: str) -> Tuple[int, str, str]:
    rc, out = run_cmd([COLAB_BIN, "new", "-s", sess, "--high-mem"], timeout=95)
    if rc == 0:
        return rc, "High-RAM CPU", out
    rc2, out2 = run_cmd([COLAB_BIN, "new", "-s", sess], timeout=95)
    return rc2, "Standard CPU (fallback)", out + "\nFALLBACK:\n" + out2


def install_ortools(sess: str) -> Tuple[int, str]:
    rc, out = run_cmd([COLAB_BIN, "install", "-s", sess, "ortools"], timeout=180)
    if rc != 0:
        time.sleep(3)
        rc, out2 = run_cmd([COLAB_BIN, "install", "-s", sess, "ortools"], timeout=180)
        out = out + "\nRETRY:\n" + out2
    time.sleep(3)
    return rc, out


def exec_script(sess: str, script_path: pathlib.Path) -> Tuple[int, float, str]:
    t0 = time.time()
    rc, out = run_cmd([COLAB_BIN, "exec", "-s", sess, "-f", str(script_path), "--timeout", "0"], timeout=360)
    if rc != 0 and "Connection was lost" in out:
        time.sleep(4)
        rc, out2 = run_cmd([COLAB_BIN, "exec", "-s", sess, "-f", str(script_path), "--timeout", "0"], timeout=360)
        out = out + "\nRETRY:\n" + out2
    return rc, round(time.time() - t0, 3), out


def save_artifact(
    raw_out: str,
    out_name: str,
    sess_name: str,
    tier_label: str,
    rc: int,
    wall_s: float,
    cu_before: float,
    cu_after: float,
    active_after: int,
) -> Tuple[Dict[str, object], Dict[str, object] | None]:
    if "===JSON_START===" not in raw_out or "===JSON_END===" not in raw_out:
        return {"ok": False, "out_name": out_name, "tail": raw_out[-1000:]}, None
    blob = raw_out.split("===JSON_START===")[1].split("===JSON_END===")[0].strip()
    data = json.loads(blob)
    cu_used = round(max(0.0, cu_before - cu_after), 4)
    monthly_pool = 1800.0
    idle_pct = round(100.0 * cu_after / monthly_pool, 2)
    cpu_cnt = data.get("environment", {}).get("cpu_count", 0)
    data["colab_telemetry"] = {
        "session_name": sess_name,
        "runtime": f"Colab Pro/Ultra {tier_label} ({cpu_cnt} vCPU)",
        "exit_code": rc,
        "client_wall_s": wall_s,
        "cu_balance_before": cu_before,
        "cu_balance_after": cu_after,
        "cu_used_run": cu_used,
        "monthly_pool_cu": monthly_pool,
        "idle_capacity_pct_after": idle_pct,
        "active_sessions_after": active_after,
        "external_spend_usd": 0.0,
    }
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_path = OUT_DIR / out_name
    encoded = (json.dumps(data, indent=2) + "\n").encode("utf-8")
    out_path.write_bytes(encoded)
    sha = hashlib.sha256(encoded).hexdigest()
    (OUT_DIR / (out_name + ".sha256")).write_text(f"{sha}  {out_name}\n", encoding="utf-8")
    return {"ok": True, "out_name": out_name, "bytes": len(encoded), "sha256": sha}, data


def main() -> int:
    t_start = time.time()
    print(f"=== START_V37_HORTAZORK {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} ===", flush=True)
    cu_before, act_before, _ = parse_usage()
    print(f"USAGE_BEFORE: bal={cu_before} active={act_before}", flush=True)

    rc_sh_new, tier_sh, _ = create_session(SESS_SH)
    print(f"CREATE {SESS_SH}: rc={rc_sh_new} tier={tier_sh}", flush=True)
    rc_rm_new, tier_rm, _ = create_session(SESS_RM)
    print(f"CREATE {SESS_RM}: rc={rc_rm_new} tier={tier_rm}", flush=True)

    rc_sh_exec, wall_sh, out_sh = 1, 0.0, ""
    rc_rm_exec, wall_rm, out_rm = 1, 0.0, ""

    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            f_i1 = pool.submit(install_ortools, SESS_SH)
            f_i2 = pool.submit(install_ortools, SESS_RM)
            rc_i1, _ = f_i1.result()
            rc_i2, _ = f_i2.result()
            print(f"INSTALL_ORTOOLS: sh_rc={rc_i1} rm_rc={rc_i2}", flush=True)

            f_r1 = pool.submit(exec_script, SESS_SH, SH_SCRIPT)
            f_r2 = pool.submit(exec_script, SESS_RM, RM_SCRIPT)
            rc_sh_exec, wall_sh, out_sh = f_r1.result()
            rc_rm_exec, wall_rm, out_rm = f_r2.result()
            print(f"EXEC_DONE: sh_rc={rc_sh_exec} ({wall_sh}s) rm_rc={rc_rm_exec} ({wall_rm}s)", flush=True)
    finally:
        print("=== STOPPING ONLY OUR TWO SESSIONS ===", flush=True)
        run_cmd([COLAB_BIN, "stop", "-s", SESS_SH], timeout=45)
        run_cmd([COLAB_BIN, "stop", "-s", SESS_RM], timeout=45)
        time.sleep(3)

    cu_after, act_after, _ = parse_usage()
    print(f"USAGE_AFTER: bal={cu_after} active={act_after} cu_used={round(max(0.0, cu_before - cu_after), 4)}", flush=True)

    res_sh, data_sh = save_artifact(out_sh, SH_OUT_NAME, SESS_SH, tier_sh, rc_sh_exec, wall_sh, cu_before, cu_after, act_after)
    res_rm, data_rm = save_artifact(out_rm, RM_OUT_NAME, SESS_RM, tier_rm, rc_rm_exec, wall_rm, cu_before, cu_after, act_after)
    print("SAVE_SH:", json.dumps(res_sh), flush=True)
    print("SAVE_RM:", json.dumps(res_rm), flush=True)

    if res_sh.get("ok") and res_rm.get("ok") and data_sh is not None and data_rm is not None:
        combined = {
            "paket_kodu": "STRAT-6EEC6BADF9",
            "tarih_utc": "2026-12-18",
            "version": "v37_hortazork",
            "model": "Gemini",
            "hesap": "hortazork",
            "external_spend_usd": 0.0,
            "colab_quota_summary": {
                "cu_balance_before": cu_before,
                "cu_balance_after": cu_after,
                "cu_used_total": round(max(0.0, cu_before - cu_after), 4),
                "monthly_pool_cu": 1800.0,
                "idle_capacity_pct_after": round(100.0 * cu_after / 1800.0, 2),
                "active_sessions_after": act_after,
            },
            "shannon_c7_5": data_sh,
            "ramsey_r3_10_40": data_rm,
            "artifact_sha256": {
                "shannon_live_json": str(res_sh["sha256"]),
                "ramsey_live_json": str(res_rm["sha256"]),
            },
        }
        enc = (json.dumps(combined, indent=2) + "\n").encode("utf-8")
        COMBINED_PATH.write_bytes(enc)
        comb_sha = hashlib.sha256(enc).hexdigest()
        (ROOT / (COMBINED_PATH.name + ".sha256")).write_text(f"{comb_sha}  {COMBINED_PATH.name}\n", encoding="utf-8")
        print("SAVE_COMBINED:", json.dumps({"ok": True, "name": COMBINED_PATH.name, "bytes": len(enc), "sha256": comb_sha}), flush=True)
        print(f"=== DONE_V37_HORTAZORK total_wall={round(time.time() - t_start, 2)}s ===", flush=True)
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
