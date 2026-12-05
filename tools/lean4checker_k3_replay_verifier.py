#!/usr/bin/env python3
"""
lean4checker_k3_replay_verifier.py
Konu: KONU-3-LEAN4-META-DENETIM | Paket: STRAT-042AB1635D
alp-bulut uzerinde /usr/local/bin/lean4checker (Lean 4.36.0 yerlesik leanchecker)
ve lean4_meta_audit_gate.py --lean4checker-module canli .olean yeniden oynatma dogrulayicisi.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import time
from typing import Any


EXPECTED_LEAN436_CHECKER_SHA256 = (
    "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798"
)
EXPECTED_LEAN436_TARBALL_SHA256 = (
    "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def build_lean_env(lean_paths: list[pathlib.Path]) -> dict[str, str]:
    env = os.environ.copy()
    parts = [str(p.resolve()) for p in lean_paths]
    if env.get("LEAN_PATH"):
        parts.append(env["LEAN_PATH"])
    if parts:
        env["LEAN_PATH"] = os.pathsep.join(parts)
    return env


def run_cmd(
    cmd: list[str],
    env: dict[str, str] | None = None,
    timeout: int = 120,
) -> dict[str, Any]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return {
            "cmd": cmd,
            "returncode": proc.returncode,
            "status": "PASS" if proc.returncode == 0 else "FAIL",
            "stdout": proc.stdout.strip(),
            "stderr": proc.stderr.strip(),
            "elapsed_s": round(time.monotonic() - t0, 3),
        }
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.strip() if isinstance(exc.stdout, str) else ""
        return {
            "cmd": cmd,
            "returncode": 124,
            "status": "FAIL",
            "stdout": out,
            "stderr": f"TIMEOUT after {timeout}s",
            "elapsed_s": round(time.monotonic() - t0, 3),
        }


def check_lean4checker_version(checker_bin: str = "lean4checker") -> dict[str, Any]:
    resolved = shutil.which(checker_bin)
    if not resolved:
        return {
            "available": False,
            "resolved_path": None,
            "returncode": None,
            "status": "FAIL",
            "stdout": "",
            "stderr": f"{checker_bin} not found in PATH",
        }
    res = run_cmd([resolved, "--version"], timeout=15)
    res["available"] = True
    res["resolved_path"] = resolved
    return res


def replay_module(
    module_name: str,
    lean_paths: list[pathlib.Path],
    fresh: bool = True,
    checker_bin: str = "lean4checker",
    timeout: int = 120,
) -> dict[str, Any]:
    resolved = shutil.which(checker_bin)
    if not resolved:
        return {
            "module": module_name,
            "mode": "fresh" if fresh else "imports",
            "status": "FAIL",
            "returncode": None,
            "stdout": "",
            "stderr": f"{checker_bin} not found in PATH",
            "elapsed_s": 0.0,
        }
    cmd = ["nice", "-n", "19", resolved]
    if fresh:
        cmd.append("--fresh")
    cmd.extend(["-v", module_name])
    res = run_cmd(cmd, env=build_lean_env(lean_paths), timeout=timeout)
    res["module"] = module_name
    res["mode"] = "fresh" if fresh else "imports"
    return res


def run_meta_audit_gate_with_checker(
    gate_script: pathlib.Path,
    target_lean: pathlib.Path,
    module_name: str,
    lean_paths: list[pathlib.Path],
    lean_bin: str = "lean",
    timeout: int = 180,
) -> dict[str, Any]:
    cmd = [
        "nice",
        "-n",
        "19",
        sys.executable,
        str(gate_script.resolve()),
        "--target",
        str(target_lean.resolve()),
        "--lean-bin",
        lean_bin,
    ]
    for lp in lean_paths:
        cmd.extend(["--lean-path", str(lp.resolve())])
    cmd.extend(["--lean4checker-module", module_name])
    res = run_cmd(cmd, env=build_lean_env(lean_paths), timeout=timeout)
    res["module"] = module_name
    res["target"] = str(target_lean.resolve())
    try:
        res["manifest"] = json.loads(res["stdout"]) if res["stdout"] else None
    except json.JSONDecodeError:
        res["manifest"] = None
    return res


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="KONU-3 lean4checker canli .olean yeniden oynatma dogrulayicisi"
    )
    parser.add_argument(
        "--lean-path",
        action="append",
        type=pathlib.Path,
        default=[],
        help=".olean arama dizini (birden fazla verilebilir)",
    )
    parser.add_argument(
        "--fresh-module",
        action="append",
        default=[],
        help="lean4checker --fresh -v ile oynatilacak modul",
    )
    parser.add_argument(
        "--import-module",
        action="append",
        default=[],
        help="lean4checker -v (import tabanli) ile oynatilacak modul",
    )
    parser.add_argument(
        "--gate-script",
        type=pathlib.Path,
        default=None,
        help="lean4_meta_audit_gate.py yolu",
    )
    parser.add_argument(
        "--gate-target",
        type=pathlib.Path,
        default=None,
        help="--lean4checker-module ile denetlenecek .lean dosyasi",
    )
    parser.add_argument(
        "--gate-module",
        default=None,
        help="--lean4checker-module parametresine verilecek modul adi",
    )
    parser.add_argument(
        "--lean-bin",
        default="/home/alp/.elan/bin/lean",
        help="Lean 4 derleyici yolu",
    )
    parser.add_argument(
        "--output-json",
        type=pathlib.Path,
        default=None,
        help="JSON rapor cikti yolu",
    )
    args = parser.parse_args(argv)

    version_info = check_lean4checker_version()
    import_results = [
        replay_module(m, args.lean_path, fresh=False) for m in args.import_module
    ]
    fresh_results = [
        replay_module(m, args.lean_path, fresh=True) for m in args.fresh_module
    ]
    gate_result = None
    if args.gate_script and args.gate_target and args.gate_module:
        gate_result = run_meta_audit_gate_with_checker(
            gate_script=args.gate_script,
            target_lean=args.gate_target,
            module_name=args.gate_module,
            lean_paths=args.lean_path,
            lean_bin=args.lean_bin,
        )

    payload = {
        "paket_kodu": "STRAT-042AB1635D",
        "konu": "KONU-3-LEAN4-META-DENETIM",
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "expected_lean436_tarball_sha256": EXPECTED_LEAN436_TARBALL_SHA256,
        "expected_lean436_checker_sha256": EXPECTED_LEAN436_CHECKER_SHA256,
        "lean4checker_version": version_info,
        "import_replays": import_results,
        "fresh_replays": fresh_results,
        "gate_run": gate_result,
    }
    text = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    if args.output_json:
        args.output_json.parent.mkdir(parents=True, exist_ok=True)
        args.output_json.write_text(text, encoding="utf-8")
    print(text)
    all_ok = (
        version_info.get("status") == "PASS"
        and all(r["status"] == "PASS" for r in import_results)
        and all(r["status"] == "PASS" for r in fresh_results)
    )
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
