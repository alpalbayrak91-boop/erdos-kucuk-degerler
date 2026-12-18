#!/usr/bin/env python3
"""
Live Colab Pro/Ultra Orchestrator for STRAT-C8EF7EC91E (v40, faruki985310@gmail.com / Carbon).
Uses gugilokan7@gmail.com idle Colab Pro/Ultra compute units (>80% idle, 0.00 USD external spend).
Installs ortools and python-sat on the remote Colab session, runs Shannon v40 and Ramsey v40,
stops ONLY our own session in finally:, and writes:
  - data/verified_witnesses/strat_c8ef7ec91e_shannon_c7_5_v40_faruki985310_colab_live.json (+ .sha256)
  - data/verified_witnesses/strat_c8ef7ec91e_ramsey_r3_10_v40_faruki985310_colab_live.json (+ .sha256)
  - colab-tanik-20261218-v40-faruki985310.json (+ .sha256)
  - logs/strat_c8ef7ec91e_v40_faruki985310_acik_hata_kaydi.json (+ .sha256)
Zero assert, zero ASCII 36, portable paths.
"""
from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import time
from typing import Dict, List, Tuple

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "data" / "verified_witnesses"
LOG_DIR = ROOT / "logs"
COMBINED_PATH = ROOT / "colab-tanik-20261218-v40-faruki985310.json"
ERROR_LOG_PATH = LOG_DIR / "strat_c8ef7ec91e_v40_faruki985310_acik_hata_kaydi.json"
HOME_DIR = pathlib.Path(os.environ.get("HOME", "."))
COLAB_BIN = shutil.which("colab") or str(HOME_DIR / ".local" / "bin" / "colab")

SESS = "v40_faruki_c8ef"
SH_SCRIPT = ROOT / "tools" / "shannon_c7_5_v40_faruki985310_strat_c8ef7ec91e.py"
RM_SCRIPT = ROOT / "tools" / "ramsey_r3_10_v40_faruki985310_strat_c8ef7ec91e.py"
SH_OUT_NAME = "strat_c8ef7ec91e_shannon_c7_5_v40_faruki985310_colab_live.json"
RM_OUT_NAME = "strat_c8ef7ec91e_ramsey_r3_10_v40_faruki985310_colab_live.json"

ENV = dict(os.environ)
ENV["PATH"] = str(HOME_DIR / ".local" / "bin") + ":" + ENV.get("PATH", "")


def run_cmd(cmd: List[str], timeout: int = 360) -> Tuple[int, str]:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=ENV)
        return p.returncode, (p.stdout or "") + (p.stderr or "")
    except subprocess.TimeoutExpired as exc:
        return 124, f"TIMEOUT({timeout}s): {exc}"


def parse_usage() -> Tuple[float, int, str]:
    last_txt = ""
    for _ in range(4):
        rc, txt = run_cmd([COLAB_BIN, "usage"], timeout=45)
        last_txt = txt
        m_bal = re.search(r"Current balance:\s*([0-9.]+)", txt)
        m_act = re.search(r"Active assignments:\s*([0-9]+)", txt)
        if m_bal:
            return float(m_bal.group(1)), (int(m_act.group(1)) if m_act else 0), txt
        time.sleep(3)
    return 0.0, -1, last_txt


def ensure_session(sess: str) -> Tuple[int, str, str]:
    rc_st, st_out = run_cmd([COLAB_BIN, "status"], timeout=45)
    if f"[{sess}]" in st_out:
        tier = "High-RAM CPU" if "High-RAM" in st_out else ("T4 GPU" if "T4" in st_out else "Standard CPU")
        return 0, tier, "REUSED_EXISTING_SESSION"
    rc, _ = run_cmd([COLAB_BIN, "new", "-s", sess, "--high-mem"], timeout=95)
    if rc == 0:
        return rc, "High-RAM CPU", "CREATED_HIGH_MEM_CPU"
    rc2, _ = run_cmd([COLAB_BIN, "new", "-s", sess, "--gpu", "T4"], timeout=95)
    if rc2 == 0:
        return rc2, "T4 GPU", "CREATED_T4_GPU"
    rc3, _ = run_cmd([COLAB_BIN, "new", "-s", sess], timeout=95)
    return rc3, "Standard CPU", f"FALLBACK_RC={rc3}"


def install_deps(sess: str) -> Tuple[int, str]:
    rc, out = run_cmd([COLAB_BIN, "install", "-s", sess, "ortools", "python-sat"], timeout=180)
    if rc != 0:
        time.sleep(3)
        rc1, o1 = run_cmd([COLAB_BIN, "install", "-s", sess, "ortools"], timeout=180)
        rc2, o2 = run_cmd([COLAB_BIN, "install", "-s", sess, "python-sat"], timeout=180)
        rc = 0 if (rc1 == 0 and rc2 == 0) else (rc1 or rc2)
        out = out + "\nRETRY:\n" + o1 + "\n" + o2
    time.sleep(2)
    return rc, out


def exec_script(sess: str, script_path: pathlib.Path) -> Tuple[int, float, str]:
    t0 = time.time()
    rc, out = run_cmd([COLAB_BIN, "exec", "-s", sess, "-f", str(script_path), "--timeout", "0"], timeout=360)
    if rc != 0 and "Connection was lost" in out:
        time.sleep(4)
        rc, out2 = run_cmd([COLAB_BIN, "exec", "-s", sess, "-f", str(script_path), "--timeout", "0"], timeout=360)
        out = out + "\nRETRY:\n" + out2
    return rc, round(time.time() - t0, 3), out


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
        return {"ok": False, "out_name": out_name, "tail": raw_out[-1200:]}, None
    blob = raw_out.split("===JSON_START===")[1].split("===JSON_END===")[0].strip()
    data = json.loads(blob)
    cu_used = round(max(0.0, cu_before - cu_after), 4)
    monthly_pool = 1800.0
    idle_pct = round(100.0 * cu_after / monthly_pool, 2)
    cpu_cnt = data.get("environment", {}).get("cpu_count", 0)
    data["colab_telemetry"] = {
        "session_name": sess_name,
        "colab_pool_account": "gugilokan7@gmail.com",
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
    nbytes, sha = write_with_sha256(OUT_DIR / out_name, data)
    return {"ok": True, "out_name": out_name, "bytes": nbytes, "sha256": sha}, data


def main() -> int:
    t_start = time.time()
    print(f"=== START_V40_FARUKI985310 {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} ===", flush=True)
    cu_before, act_before, _ = parse_usage()
    print(f"USAGE_BEFORE: bal={cu_before} active={act_before}", flush=True)

    rc_new, tier, note = ensure_session(SESS)
    print(f"SESSION {SESS}: rc={rc_new} tier={tier} note={note}", flush=True)

    rc_sh_exec, wall_sh, out_sh = 1, 0.0, ""
    rc_rm_exec, wall_rm, out_rm = 1, 0.0, ""

    try:
        rc_i, _ = install_deps(SESS)
        print(f"INSTALL_DEPS: rc={rc_i}", flush=True)

        print("EXEC_SHANNON_START", flush=True)
        rc_sh_exec, wall_sh, out_sh = exec_script(SESS, SH_SCRIPT)
        print(f"EXEC_SHANNON_DONE: rc={rc_sh_exec} ({wall_sh}s)", flush=True)

        print("EXEC_RAMSEY_START", flush=True)
        rc_rm_exec, wall_rm, out_rm = exec_script(SESS, RM_SCRIPT)
        print(f"EXEC_RAMSEY_DONE: rc={rc_rm_exec} ({wall_rm}s)", flush=True)
    finally:
        print("=== STOPPING OUR SESSION ===", flush=True)
        run_cmd([COLAB_BIN, "stop", "-s", SESS], timeout=45)
        time.sleep(3)

    cu_after, act_after, _ = parse_usage()
    print(f"USAGE_AFTER: bal={cu_after} active={act_after} cu_used={round(max(0.0, cu_before - cu_after), 4)}", flush=True)

    res_sh, data_sh = save_artifact(out_sh, SH_OUT_NAME, SESS, tier, rc_sh_exec, wall_sh, cu_before, cu_after, act_after)
    res_rm, data_rm = save_artifact(out_rm, RM_OUT_NAME, SESS, tier, rc_rm_exec, wall_rm, cu_before, cu_after, act_after)
    print("SAVE_SH:", json.dumps(res_sh), flush=True)
    print("SAVE_RM:", json.dumps(res_rm), flush=True)

    if res_sh.get("ok") and res_rm.get("ok") and data_sh is not None and data_rm is not None:
        all_errors = (
            list(data_sh.get("acik_hata_kayitlari", []))
            + list(data_rm.get("acik_hata_kayitlari", []))
        )
        err_doc = {
            "paket_kodu": "STRAT-C8EF7EC91E",
            "tarih_utc": "2026-12-18",
            "version": "v40_faruki985310",
            "hesap": "faruki985310@gmail.com",
            "colab_pool_hesap": "gugilokan7@gmail.com",
            "model": "Carbon",
            "policy": "EXPLICIT_ERROR_LOG_NO_RAPORDA_KALDI",
            "total_error_records": len(all_errors),
            "records": all_errors,
        }
        err_bytes, err_sha = write_with_sha256(ERROR_LOG_PATH, err_doc)
        print("SAVE_ERROR_LOG:", json.dumps({"ok": True, "name": ERROR_LOG_PATH.name, "bytes": err_bytes, "sha256": err_sha}), flush=True)

        combined = {
            "paket_kodu": "STRAT-C8EF7EC91E",
            "tarih_utc": "2026-12-18",
            "version": "v40_faruki985310",
            "hesap": "faruki985310@gmail.com",
            "colab_pool_hesap": "gugilokan7@gmail.com",
            "model": "Carbon",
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
                "acik_hata_kaydi_json": err_sha,
            },
        }
        comb_bytes, comb_sha = write_with_sha256(COMBINED_PATH, combined)
        print("SAVE_COMBINED:", json.dumps({"ok": True, "name": COMBINED_PATH.name, "bytes": comb_bytes, "sha256": comb_sha}), flush=True)
        print(f"=== DONE_V40_FARUKI985310 total_wall={round(time.time() - t_start, 2)}s ===", flush=True)
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
