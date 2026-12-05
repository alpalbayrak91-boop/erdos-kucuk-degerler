#!/usr/bin/env python3
"""
STRAT-304E88E842 | KONU-4-ONCU-ARGE-VITRIN | hesap=gugilokan7
Live lean4checker binary manifest + --lean4checker-module replay runner.
Writes logs, exit codes, elapsed times, and KANITLI / TASLAK_ONERI ledger
under lean4checker/20261205/.
"""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import os
import pathlib
import platform
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any


ROOT = pathlib.Path("/home/alp/workspace/agent-hub/projects")
OUT_DIR = ROOT / "lean4checker" / "20261205"
LOG_DIR = OUT_DIR / "logs"
GATE_SCRIPT = ROOT / "tools" / "lean4_meta_audit_gate.py"
CLEAN_TARGET = ROOT / "formal" / "Lean4MetaAuditCleanSample.lean"
LEAN_436_BIN = "/home/alp/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
FORMAL_DIR = ROOT / "formal"


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(
    cmd: list[str],
    env: dict[str, str] | None = None,
    cwd: pathlib.Path | None = None,
    timeout: int = 60,
) -> dict[str, Any]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            env=env,
            cwd=str(cwd) if cwd else None,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return {
            "cmd": cmd,
            "cwd": str(cwd) if cwd else os.getcwd(),
            "returncode": proc.returncode,
            "elapsed_s": round(time.monotonic() - t0, 3),
            "stdout": proc.stdout,
            "stderr": proc.stderr,
            "timed_out": False,
        }
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        return {
            "cmd": cmd,
            "cwd": str(cwd) if cwd else os.getcwd(),
            "returncode": 124,
            "elapsed_s": round(time.monotonic() - t0, 3),
            "stdout": out,
            "stderr": (err + f"\nTIMEOUT after {timeout}s").strip(),
            "timed_out": True,
        }


def collect_binary_manifest() -> dict[str, Any]:
    resolved = shutil.which("lean4checker")
    ver = run_cmd([resolved, "--version"], timeout=15) if resolved else None
    toolchains = []
    tc_root = pathlib.Path("/home/alp/.elan/toolchains")
    if tc_root.exists():
        for tc in sorted(tc_root.iterdir()):
            chk = tc / "bin" / "leanchecker"
            if chk.exists():
                toolchains.append({
                    "toolchain": tc.name,
                    "path": str(chk),
                    "size_bytes": chk.stat().st_size,
                    "sha256": sha256_file(chk),
                })
    return {
        "paket_kodu": "STRAT-304E88E842",
        "konu": "KONU-4-ONCU-ARGE-VITRIN",
        "hesap": "gugilokan7",
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "host": platform.uname()._asdict(),
        "lean4checker_in_path": resolved,
        "wrapper_sha256": sha256_file(pathlib.Path(resolved)) if resolved else None,
        "version_output": ver["stdout"].strip() if ver else None,
        "version_returncode": ver["returncode"] if ver else None,
        "elan_toolchains": toolchains,
    }


def get_lake_lean_path(project_dir: pathlib.Path) -> str:
    res = run_cmd(["lake", "env", "printenv", "LEAN_PATH"], cwd=project_dir, timeout=30)
    if res["returncode"] == 0 and res["stdout"].strip():
        return res["stdout"].strip()
    return str(project_dir / ".lake" / "build" / "lib" / "lean")


def write_log(module_name: str, gate_res: dict[str, Any], import_res: dict[str, Any], meta: dict[str, Any]) -> str:
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    log_path = LOG_DIR / f"{module_name}.log"
    lines = [
        f"# lean4checker replay log: {module_name}",
        f"timestamp_utc: {dt.datetime.now(dt.timezone.utc).isoformat()}",
        f"olean_path: {meta['olean_path']}",
        f"olean_sha256: {meta['olean_sha256']}",
        f"toolchain: {meta['toolchain']}",
        f"status: {meta['status']}",
        "",
        "=== 1. lean4_meta_audit_gate.py --lean4checker-module (fresh) ===",
        f"cmd: {' '.join(gate_res['cmd'])}",
        f"cwd: {gate_res['cwd']}",
        f"returncode: {gate_res['returncode']}",
        f"elapsed_s: {gate_res['elapsed_s']}",
        "--- stdout ---",
        gate_res["stdout"].strip(),
        "--- stderr ---",
        gate_res["stderr"].strip(),
        "",
        "=== 2. lean4checker -v (import-mode diagnostic) ===",
        f"cmd: {' '.join(import_res['cmd'])}",
        f"cwd: {import_res['cwd']}",
        f"returncode: {import_res['returncode']}",
        f"elapsed_s: {import_res['elapsed_s']}",
        "--- stdout ---",
        import_res["stdout"].strip(),
        "--- stderr ---",
        import_res["stderr"].strip(),
        "",
    ]
    log_path.write_text("\n".join(lines), encoding="utf-8")
    return str(log_path.relative_to(ROOT))


def main() -> int:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    LOG_DIR.mkdir(parents=True, exist_ok=True)

    binary_manifest = collect_binary_manifest()
    (OUT_DIR / "binary_manifest.json").write_text(
        json.dumps(binary_manifest, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    results: list[dict[str, Any]] = []

    # Prepare isolated prelude .olean from existing formal/Lean4MetaAuditPreludeSample.lean
    with tempfile.TemporaryDirectory(prefix="strat304e_prelude_") as tmpdir:
        tmp_path = pathlib.Path(tmpdir)
        prelude_lean = FORMAL_DIR / "Lean4MetaAuditPreludeSample.lean"
        prelude_olean = tmp_path / "Lean4MetaAuditPreludeSample.olean"
        build_res = run_cmd(
            [LEAN_436_BIN, "-o", str(prelude_olean), str(prelude_lean)],
            timeout=30,
        )

        modules: list[dict[str, Any]] = []
        if build_res["returncode"] == 0 and prelude_olean.exists():
            modules.append({
                "module": "Lean4MetaAuditPreludeSample",
                "olean_path": str(prelude_olean),
                "source_kind": "existing_lean_compiled_isolated_prelude",
                "toolchain": "v4.36.0",
                "cwd": ROOT,
                "lean_path": f"{tmp_path}{os.pathsep}{FORMAL_DIR}",
                "gate_timeout": 45,
                "import_timeout": 30,
            })

        # Pre-existing .olean files on alp-bulut
        modules.extend([
            {
                "module": "Lean4MetaAudit",
                "olean_path": str(FORMAL_DIR / "Lean4MetaAudit.olean"),
                "source_kind": "preexisting_olean_on_disk",
                "toolchain": "v4.36.0",
                "cwd": ROOT,
                "lean_path": str(FORMAL_DIR),
                "gate_timeout": 60,
                "import_timeout": 45,
            },
            {
                "module": "Erdos21And573",
                "olean_path": "/home/alp/workspace/erdos21-573-palomar/.lake/build/lib/lean/Erdos21And573.olean",
                "source_kind": "preexisting_olean_on_disk",
                "toolchain": "v4.37.0-rc1",
                "cwd": pathlib.Path("/home/alp/workspace/erdos21-573-palomar"),
                "lean_path": get_lake_lean_path(pathlib.Path("/home/alp/workspace/erdos21-573-palomar")),
                "gate_timeout": 60,
                "import_timeout": 45,
            },
            {
                "module": "Erdos210",
                "olean_path": "/home/alp/workspace/erdos210-tam-palomar/.lake/build/lib/lean/Erdos210.olean",
                "source_kind": "preexisting_olean_on_disk",
                "toolchain": "v4.37.0-rc1",
                "cwd": pathlib.Path("/home/alp/workspace/erdos210-tam-palomar"),
                "lean_path": get_lake_lean_path(pathlib.Path("/home/alp/workspace/erdos210-tam-palomar")),
                "gate_timeout": 60,
                "import_timeout": 45,
            },
            {
                "module": "MMSQuadratic",
                "olean_path": "/home/alp/workspace/mms-quadratic-palomar/.lake/build/lib/lean/MMSQuadratic.olean",
                "source_kind": "preexisting_olean_on_disk",
                "toolchain": "v4.37.0-rc1",
                "cwd": pathlib.Path("/home/alp/workspace/mms-quadratic-palomar"),
                "lean_path": get_lake_lean_path(pathlib.Path("/home/alp/workspace/mms-quadratic-palomar")),
                "gate_timeout": 60,
                "import_timeout": 45,
            },
        ])

        for m in modules:
            olean_p = pathlib.Path(m["olean_path"])
            olean_sha = sha256_file(olean_p) if olean_p.exists() else "MISSING"
            env = os.environ.copy()
            env["LEAN_PATH"] = m["lean_path"]

            gate_cmd = [
                sys.executable,
                str(GATE_SCRIPT),
                "--target",
                str(CLEAN_TARGET),
                "--lean-bin",
                LEAN_436_BIN,
                "--lean-path",
                str(FORMAL_DIR),
                "--lean4checker-module",
                m["module"],
            ]
            gate_res = run_cmd(gate_cmd, env=env, cwd=m["cwd"], timeout=m["gate_timeout"])

            import_cmd = ["lean4checker", "-v", m["module"]]
            import_res = run_cmd(import_cmd, env=env, cwd=m["cwd"], timeout=m["import_timeout"])

            gate_manifest = None
            try:
                if gate_res["stdout"].strip():
                    gate_manifest = json.loads(gate_res["stdout"])
            except json.JSONDecodeError:
                gate_manifest = None

            fresh_ok = (
                gate_res["returncode"] == 0
                and isinstance(gate_manifest, dict)
                and gate_manifest.get("passed") is True
            )
            status = "KANITLI" if fresh_ok else "TASLAK_ONERI"

            meta = {
                "module": m["module"],
                "source_kind": m["source_kind"],
                "olean_path": m["olean_path"],
                "olean_sha256": olean_sha,
                "toolchain": m["toolchain"],
                "gate_exit_code": gate_res["returncode"],
                "gate_elapsed_s": gate_res["elapsed_s"],
                "gate_timed_out": gate_res["timed_out"],
                "gate_passed": fresh_ok,
                "import_mode_exit_code": import_res["returncode"],
                "import_mode_elapsed_s": import_res["elapsed_s"],
                "import_mode_timed_out": import_res["timed_out"],
                "status": status,
            }
            meta["log_file"] = write_log(m["module"], gate_res, import_res, meta)
            results.append(meta)

    summary = {
        "paket_kodu": "STRAT-304E88E842",
        "konu": "KONU-4-ONCU-ARGE-VITRIN",
        "hesap": "gugilokan7",
        "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "binary_manifest_file": "lean4checker/20261205/binary_manifest.json",
        "total_modules": len(results),
        "kanitli_count": sum(1 for r in results if r["status"] == "KANITLI"),
        "taslak_oneri_count": sum(1 for r in results if r["status"] == "TASLAK_ONERI"),
        "results": results,
    }
    (OUT_DIR / "replay_summary.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    md_lines = [
        "# lean4checker Canli .olean Yeniden Oynatma Defteri (2026-12-05)",
        "",
        "- **Paket**: `STRAT-304E88E842` | **Konu**: `KONU-4-ONCU-ARGE-VITRIN` | **Hesap**: `gugilokan7`",
        f"- **Ikili**: `{binary_manifest['lean4checker_in_path']}` (wrapper sha256: `{binary_manifest['wrapper_sha256']}`)",
        f"- **Surum**: `{binary_manifest['version_output']}`",
        f"- **Ozet**: {summary['kanitli_count']}/{summary['total_modules']} `KANITLI`, {summary['taslak_oneri_count']}/{summary['total_modules']} `TASLAK_ONERI`",
        "",
        "| Modul | Toolchain | `--lean4checker-module` Exit | Sure (s) | `lean4checker -v` Exit | Sure (s) | Durum | Log |",
        "|---|---|---:|---:|---:|---:|---|---|",
    ]
    for r in results:
        md_lines.append(
            f"| `{r['module']}` | `{r['toolchain']}` | `{r['gate_exit_code']}` | {r['gate_elapsed_s']} | "
            f"`{r['import_mode_exit_code']}` | {r['import_mode_elapsed_s']} | **{r['status']}** | `{r['log_file']}` |"
        )
    md_lines.append("")
    (OUT_DIR / "status_ledger.md").write_text("\n".join(md_lines), encoding="utf-8")
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
