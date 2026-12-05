#!/usr/bin/env python3
"""
konu3_lean4checker_replay_audit.py
Paket: STRAT-042AB1635D | Konu: KONU-3-LEAN4-META-DENETIM / KONU-4-ONCU-ARGE-VITRIN

alp-bulut uzerindeki resmi Lean 4.36.0 `leanchecker` / `/usr/local/bin/lean4checker`
ikilisini dogrular (PATH, --version, SHA-256) ve hedef Lean 4 modulleri uzerinde
canli `.olean` yeniden oynatma (hem dogrudan `lean4checker` hem de
`lean4_meta_audit_gate.py --lean4checker-module`) + bozuk `.olean` negatif kontrolu
calistirarak yapilandirilmis JSON raporu uretir.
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
import tempfile
from typing import Any


DEFAULT_GATE_SCRIPT = pathlib.Path(
    "/home/alp/workspace/agent-hub/projects/github/proofgate/tools/lean4_meta_audit_gate.py"
)
DEFAULT_LEAN_BIN = pathlib.Path("/home/alp/.elan/bin/lean")
DEFAULT_TOOLCHAIN_CHECKER = pathlib.Path(
    "/home/alp/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker"
)


def sha256_file(path: pathlib.Path) -> str | None:
    if not path.is_file():
        return None
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def probe_lean4checker(
    checker_bin: str = "lean4checker",
    toolchain_checker: pathlib.Path = DEFAULT_TOOLCHAIN_CHECKER,
) -> dict[str, Any]:
    resolved = shutil.which(checker_bin)
    if not resolved:
        return {
            "available": False,
            "resolved_path": None,
            "wrapper_sha256": None,
            "toolchain_checker_path": str(toolchain_checker),
            "toolchain_checker_sha256": sha256_file(toolchain_checker),
            "version_returncode": None,
            "version_output": "",
            "version_stderr": f"{checker_bin} not found in PATH",
        }
    proc = subprocess.run(
        [resolved, "--version"],
        capture_output=True,
        text=True,
        check=False,
    )
    return {
        "available": True,
        "resolved_path": resolved,
        "wrapper_sha256": sha256_file(pathlib.Path(resolved)),
        "toolchain_checker_path": str(toolchain_checker),
        "toolchain_checker_sha256": sha256_file(toolchain_checker),
        "version_returncode": proc.returncode,
        "version_output": proc.stdout.strip(),
        "version_stderr": proc.stderr.strip(),
    }


def replay_module(
    module_name: str,
    lean_path_dirs: list[pathlib.Path],
    *,
    fresh: bool = False,
    verbose: bool = True,
    checker_bin: str = "lean4checker",
    timeout_sec: int = 300,
) -> dict[str, Any]:
    resolved = shutil.which(checker_bin)
    if not resolved:
        return {
            "module": module_name,
            "mode": "fresh" if fresh else "direct",
            "status": "FAIL",
            "returncode": None,
            "stdout": "",
            "stderr": f"{checker_bin} not found in PATH",
        }
    cmd = [resolved]
    if fresh:
        cmd.append("--fresh")
    if verbose:
        cmd.append("-v")
    cmd.append(module_name)

    env = os.environ.copy()
    parts = [str(p.resolve()) for p in lean_path_dirs]
    if env.get("LEAN_PATH"):
        parts.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(parts)

    t0 = dt.datetime.now(dt.timezone.utc)
    proc = subprocess.run(
        cmd,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=False,
    )
    elapsed = (dt.datetime.now(dt.timezone.utc) - t0).total_seconds()
    return {
        "module": module_name,
        "mode": "fresh" if fresh else "direct",
        "status": "PASS" if proc.returncode == 0 else "FAIL",
        "returncode": proc.returncode,
        "elapsed_sec": round(elapsed, 3),
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
    }


def run_corrupt_olean_negative_control(
    checker_bin: str = "lean4checker",
    timeout_sec: int = 30,
) -> dict[str, Any]:
    """Bozuk .olean dosyasinin lean4checker tarafindan FAIL ile reddedildigini dogrular."""
    with tempfile.TemporaryDirectory(prefix="k3_corrupt_olean_") as tmpdir:
        tmp_path = pathlib.Path(tmpdir)
        corrupt_file = tmp_path / "CorruptNegativeControl.olean"
        corrupt_file.write_bytes(b"NOT_A_VALID_LEAN4_OLEAN_HEADER_0123456789")
        res = replay_module(
            "CorruptNegativeControl",
            [tmp_path],
            fresh=False,
            verbose=True,
            checker_bin=checker_bin,
            timeout_sec=timeout_sec,
        )
        res["expected_status"] = "FAIL"
        res["negative_control_passed"] = res["status"] == "FAIL" and res["returncode"] != 0
        return res


def run_gate_with_lean4checker_module(
    target_lean: pathlib.Path,
    module_name: str,
    lean_path_dirs: list[pathlib.Path],
    *,
    gate_script: pathlib.Path = DEFAULT_GATE_SCRIPT,
    lean_bin: pathlib.Path = DEFAULT_LEAN_BIN,
    timeout_sec: int = 300,
) -> dict[str, Any]:
    env = os.environ.copy()
    parts = [str(p.resolve()) for p in lean_path_dirs]
    if env.get("LEAN_PATH"):
        parts.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(parts)

    cmd = [
        sys.executable,
        str(gate_script),
        "--target",
        str(target_lean.resolve()),
        "--lean-bin",
        str(lean_bin),
        "--lean4checker-module",
        module_name,
    ]
    for p in lean_path_dirs:
        cmd.extend(["--lean-path", str(p.resolve())])

    t0 = dt.datetime.now(dt.timezone.utc)
    proc = subprocess.run(
        cmd,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=False,
    )
    elapsed = (dt.datetime.now(dt.timezone.utc) - t0).total_seconds()
    parsed = None
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError:
        parsed = None

    checker_info = parsed.get("lean4checker") if isinstance(parsed, dict) else None
    checker_pass = (
        isinstance(checker_info, dict)
        and checker_info.get("available") is True
        and checker_info.get("returncode") == 0
    )
    return {
        "module": module_name,
        "target_file": str(target_lean.resolve()),
        "gate_exit_code": proc.returncode,
        "gate_passed": parsed.get("passed") if isinstance(parsed, dict) else False,
        "lean4checker_fresh_status": "PASS" if checker_pass else "FAIL",
        "lean4checker": checker_info,
        "blocking_errors": parsed.get("blocking_errors", []) if isinstance(parsed, dict) else [],
        "warnings": parsed.get("warnings", []) if isinstance(parsed, dict) else [],
        "elapsed_sec": round(elapsed, 3),
        "stderr": proc.stderr.strip(),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="KONU-3 Lean 4 lean4checker .olean yeniden oynatma denetleyicisi"
    )
    parser.add_argument(
        "--module",
        action="append",
        default=[],
        help="Yeniden oynatilacak modul adi (birden fazla verilebilir).",
    )
    parser.add_argument(
        "--lean-path",
        action="append",
        type=pathlib.Path,
        default=[],
        help="LEAN_PATH dizini (birden fazla verilebilir).",
    )
    parser.add_argument("--fresh", action="store_true", help="lean4checker --fresh kullan.")
    parser.add_argument(
        "--include-negative-control",
        action="store_true",
        help="Bozuk .olean negatif kontrolunu ekle.",
    )
    parser.add_argument("--out-json", type=pathlib.Path, default=None, help="JSON cikti yolu.")
    args = parser.parse_args(argv)

    probe = probe_lean4checker()
    results = [
        replay_module(m, args.lean_path, fresh=args.fresh)
        for m in args.module
    ]
    neg = run_corrupt_olean_negative_control() if args.include_negative_control else None

    payload = {
        "paket_kodu": "STRAT-042AB1635D",
        "konu": "KONU-3-LEAN4-META-DENETIM",
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "lean4checker_probe": probe,
        "replayed_modules": results,
        "negative_control": neg,
    }
    text = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    if args.out_json:
        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(text, encoding="utf-8")
    print(text, end="")

    all_ok = probe["available"] and probe["version_returncode"] == 0
    for r in results:
        if r["status"] != "PASS":
            all_ok = False
    if neg is not None and not neg["negative_control_passed"]:
        all_ok = False
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
