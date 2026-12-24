#!/usr/bin/env python3
"""
STRAT-A422853472 / OT-HAVUZ-2612221944-7ea3
Restartable Modal 0.00 USD Free-Pool runner for:
  (1) W_3(7) exact threshold probing (parallel native Kissat / CaDiCaL)
  (2) W_3(7) 14 canonical S_3 4-prefix cube DRAT + external drat-trim + C++17 lrat_rup_audit certification
  (3) Independent Lean 4.36.0 (--trust=0 -DwarningAsError=true) verification of Pure-Init proofs

Reuses the cached `modal_image` from `modal_strat_a422853472_sat_unittest_drat.py` for zero rebuild cost.
All budget metrics use "USD" (KURAL-3). Hard safety cap: 28.50 USD / 30.00 USD monthly free pool (0.00 USD net billed).
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import modal

THIS_DIR = pathlib.Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

S3_CANONICAL_4PREFIX_CUBES = (
    (0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0), (0, 0, 1, 1), (0, 0, 1, 2),
    (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 0, 2), (0, 1, 1, 0), (0, 1, 1, 1),
    (0, 1, 1, 2), (0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2),
)
if modal.is_local():
    from modal_strat_a422853472_sat_unittest_drat import modal_image  # noqa: E402
else:
    modal_image = None

APP_NAME = "alplab-strat-a422853472-w3-a7-cert"
SAFE_FREE_POOL_CAP_USD = 28.50

app = modal.App(APP_NAME)


def _weighted_3ap_triples(a: int, n: int) -> List[Tuple[int, int, int]]:
    """All injective triples (x, y, z) in [1..n] with x != y and x + a*y = (a+1)*z."""
    triples: List[Tuple[int, int, int]] = []
    denom = a + 1
    for y in range(1, n + 1):
        ay = a * y
        for x in range(1, n + 1):
            if x == y:
                continue
            s = x + ay
            if s % denom == 0:
                z = s // denom
                if 1 <= z <= n:
                    triples.append((x, y, z))
    return triples


def _build_dimacs(a: int, n: int, k: int = 3, symmetry_break: bool = False) -> Tuple[int, List[List[int]]]:
    """Standard 1-hot k-coloring DIMACS CNF matching modal_strat_a422853472_sat_unittest_drat.py."""
    num_vars = n * k
    clauses: List[List[int]] = []
    # At-least-one and at-most-one color per element 1..n
    for i in range(1, n + 1):
        base = (i - 1) * k
        clauses.append([base + c + 1 for c in range(k)])
        for c1 in range(k):
            for c2 in range(c1 + 1, k):
                clauses.append([-(base + c1 + 1), -(base + c2 + 1)])
    # Symmetry breaking (for probes only; never used in unrestricted cube certificates)
    if symmetry_break and n >= 1:
        clauses.append([1])
        if n >= 2 and k >= 2:
            # Color(2) in {0, 1}
            for c in range(2, k):
                clauses.append([-(k + c + 1)])
    # No monochromatic weighted 3-AP triple
    for x, y, z in _weighted_3ap_triples(a, n):
        bx, by, bz = (x - 1) * k, (y - 1) * k, (z - 1) * k
        for c in range(k):
            clauses.append([-(bx + c + 1), -(by + c + 1), -(bz + c + 1)])
    return num_vars, clauses


def _write_cnf(path: pathlib.Path, num_vars: int, clauses: Sequence[Sequence[int]]) -> None:
    lines = [f"p cnf {num_vars} {len(clauses)}\n"]
    lines.extend(" ".join(str(lit) for lit in cl) + " 0\n" for cl in clauses)
    path.write_text("".join(lines), encoding="utf-8")


def _verify_coloring(a: int, colors: Sequence[int], k: int = 3) -> Dict[str, Any]:
    n = len(colors)
    if any((not isinstance(c, int) or c < 0 or c >= k) for c in colors):
        return {"valid": False, "reason": "invalid_color_value", "n": n}
    for x, y, z in _weighted_3ap_triples(a, n):
        cx, cy, cz = colors[x - 1], colors[y - 1], colors[z - 1]
        if cx == cy == cz:
            return {"valid": False, "bad_triple": [x, y, z], "color": cx, "n": n}
    sha = hashlib.sha256(json.dumps(list(colors)).encode("utf-8")).hexdigest()
    return {"valid": True, "n": n, "sha256": sha}


def _parse_dimacs_model(stdout_text: str) -> List[int]:
    model: List[int] = []
    for line in stdout_text.splitlines():
        if line.startswith("v ") or line == "v":
            for tok in line.split()[1:]:
                val = int(tok)
                if val != 0:
                    model.append(val)
    return model


def _run_solver(
    cnf_path: pathlib.Path,
    solver: str,
    drat_path: Optional[pathlib.Path],
    timeout_sec: int,
) -> Tuple[Optional[bool], List[int], float]:
    t0 = time.perf_counter()
    if solver == "kissat":
        cmd = ["kissat", "-q", str(cnf_path)]
    elif solver == "cadical":
        if drat_path is not None:
            cmd = ["cadical", "--no-binary", str(cnf_path), str(drat_path)]
        else:
            cmd = ["cadical", "-q", str(cnf_path)]
    else:
        raise ValueError(f"Unsupported solver: {solver}")
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return None, [], round(time.perf_counter() - t0, 4)
    wall = round(time.perf_counter() - t0, 4)
    if proc.returncode == 10:
        return True, _parse_dimacs_model(proc.stdout or ""), wall
    if proc.returncode == 20:
        return False, [], wall
    return None, [], wall


@app.function(image=modal_image, cpu=2.0, memory=2048, timeout=240)
def modal_w3_single_probe(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    a = int(payload["a"])
    n_val = int(payload["n"])
    timeout_sec = int(payload.get("timeout_sec", 120))
    solver = str(payload.get("solver", "kissat"))
    if solver == "kissat" and not shutil.which("kissat"):
        solver = "cadical"
    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix=f"w3_probe_a{a}_n{n_val}_"))
    try:
        nv, cls = _build_dimacs(a, n_val, 3, symmetry_break=True)
        cnf_p = tmp_dir / f"probe_a{a}_n{n_val}.cnf"
        _write_cnf(cnf_p, nv, cls)
        sat_res, model, wall_s = _run_solver(cnf_p, solver, None, timeout_sec)
        out: Dict[str, Any] = {
            "a": a,
            "n": n_val,
            "num_vars": nv,
            "num_clauses": len(cls),
            "solver": solver,
            "verdict": "SAT" if sat_res is True else ("UNSAT" if sat_res is False else "TIMEOUT"),
            "wall_sec": wall_s,
            "worker_host": socket.gethostname(),
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
        if sat_res is True:
            pos = {x for x in model if x > 0}
            cols: List[int] = []
            for i in range(1, n_val + 1):
                ch = 0
                for c in range(3):
                    if ((i - 1) * 3 + c + 1) in pos:
                        ch = c
                        break
                cols.append(ch)
            ver = _verify_coloring(a, cols, 3)
            out["witness_valid"] = bool(ver["valid"])
            out["witness_sha256"] = ver.get("sha256", "")
            out["witness_coloring"] = cols
        return out
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


@app.function(image=modal_image, cpu=2.0, memory=4096, timeout=600)
def modal_w3_cube_drat_lrat(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    a = int(payload["a"])
    n_val = int(payload["n"])
    cube_id = int(payload["cube_id"])
    prefix4 = [int(x) for x in payload["prefix4"]]
    timeout_sec = int(payload.get("timeout_sec", 300))
    drat_trim_timeout = int(payload.get("drat_trim_timeout_sec", 180))
    lrat_timeout = int(payload.get("lrat_timeout_sec", 120))

    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix=f"w3_cube_{cube_id}_a{a}_n{n_val}_"))
    try:
        nv, cls = _build_dimacs(a, n_val, 3, symmetry_break=False)
        unit_cls = [[(idx_pos * 3) + col_val + 1] for idx_pos, col_val in enumerate(prefix4)]
        cnf_p = tmp_dir / f"cube_{cube_id}_a{a}_n{n_val}.cnf"
        drat_p = tmp_dir / f"cube_{cube_id}_a{a}_n{n_val}.drat"
        lrat_p = tmp_dir / f"cube_{cube_id}_a{a}_n{n_val}.lrat"
        _write_cnf(cnf_p, nv, list(cls) + unit_cls)

        sat_res, model, wall_s = _run_solver(cnf_p, "cadical", drat_p, timeout_sec)
        if sat_res is True:
            pos = {x for x in model if x > 0}
            cols: List[int] = []
            for i in range(1, n_val + 1):
                ch = 0
                for c in range(3):
                    if ((i - 1) * 3 + c + 1) in pos:
                        ch = c
                        break
                cols.append(ch)
            ver = _verify_coloring(a, cols, 3)
            return {
                "cube_id": cube_id,
                "a": a,
                "n": n_val,
                "prefix4": prefix4,
                "verdict": "SAT",
                "cadical_wall_sec": wall_s,
                "witness_valid": bool(ver["valid"]),
                "witness_sha256": ver.get("sha256", ""),
                "witness_coloring": cols,
                "worker_host": socket.gethostname(),
                "elapsed_sec": round(time.perf_counter() - t0, 4),
            }

        if sat_res is False and drat_p.is_file():
            drat_bytes = drat_p.read_bytes()
            drat_sha = hashlib.sha256(drat_bytes).hexdigest()
            t_dt = time.perf_counter()
            try:
                p_dt = subprocess.run(
                    ["/usr/local/bin/drat-trim", str(cnf_p), str(drat_p), "-L", str(lrat_p)],
                    capture_output=True,
                    text=True,
                    timeout=drat_trim_timeout,
                    check=False,
                )
                dt_wall = round(time.perf_counter() - t_dt, 4)
                dt_out = (p_dt.stdout or "") + "\n" + (p_dt.stderr or "")
                dt_ok = (p_dt.returncode == 0) and ("s VERIFIED" in dt_out)
            except subprocess.TimeoutExpired:
                dt_wall = round(time.perf_counter() - t_dt, 4)
                dt_ok = False
                dt_out = "TIMEOUT"

            lr_ok = False
            lr_json: Dict[str, Any] = {}
            lr_wall = 0.0
            lrat_bytes = 0
            lrat_sha = ""
            if dt_ok and lrat_p.is_file():
                lrat_raw = lrat_p.read_bytes()
                lrat_bytes = len(lrat_raw)
                lrat_sha = hashlib.sha256(lrat_raw).hexdigest()
                t_lr = time.perf_counter()
                try:
                    p_lr = subprocess.run(
                        ["/usr/local/bin/lrat_rup_audit", str(cnf_p), str(lrat_p)],
                        capture_output=True,
                        text=True,
                        timeout=lrat_timeout,
                        check=False,
                    )
                    lr_wall = round(time.perf_counter() - t_lr, 4)
                    lr_ok = p_lr.returncode == 0
                    if p_lr.stdout.strip():
                        lr_json = json.loads(p_lr.stdout.strip())
                except subprocess.TimeoutExpired:
                    lr_wall = round(time.perf_counter() - t_lr, 4)
                    lr_ok = False
                    lr_json = {"error": "TIMEOUT"}

            return {
                "cube_id": cube_id,
                "a": a,
                "n": n_val,
                "prefix4": prefix4,
                "verdict": "UNSAT",
                "cadical_wall_sec": wall_s,
                "drat_bytes": len(drat_bytes),
                "drat_sha256": drat_sha,
                "drat_trim_verified": dt_ok,
                "drat_trim_wall_sec": dt_wall,
                "lrat_bytes": lrat_bytes,
                "lrat_sha256": lrat_sha,
                "lrat_cpp_verified": lr_ok,
                "lrat_cpp_wall_sec": lr_wall,
                "lrat_audit": lr_json,
                "worker_host": socket.gethostname(),
                "elapsed_sec": round(time.perf_counter() - t0, 4),
            }

        return {
            "cube_id": cube_id,
            "a": a,
            "n": n_val,
            "prefix4": prefix4,
            "verdict": "TIMEOUT",
            "cadical_wall_sec": wall_s,
            "worker_host": socket.gethostname(),
            "elapsed_sec": round(time.perf_counter() - t0, 4),
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


@app.function(image=modal_image, cpu=2.0, memory=4096, timeout=300)
def modal_lean436_verify(payload: Dict[str, Any]) -> Dict[str, Any]:
    t0 = time.perf_counter()
    code = str(payload["code"])
    filename = str(payload.get("filename", "Weighted3ApAndK8OddCycleRamseyLowerBounds.lean"))
    tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="lean436_verify_"))
    try:
        lean_p = tmp_dir / filename
        lean_p.write_text(code, encoding="utf-8")
        ver_p = subprocess.run(["/opt/elan/bin/lean", "--version"], capture_output=True, text=True, check=False)
        proc = subprocess.run(
            ["/opt/elan/bin/lean", "--trust=0", "-DwarningAsError=true", str(lean_p)],
            capture_output=True,
            text=True,
            timeout=240,
            check=False,
        )
        return {
            "lean_version": (ver_p.stdout or "").strip(),
            "returncode": proc.returncode,
            "stdout": proc.stdout,
            "stderr": proc.stderr,
            "code_sha256": hashlib.sha256(code.encode("utf-8")).hexdigest(),
            "elapsed_sec": round(time.perf_counter() - t0, 4),
            "worker_host": socket.gethostname(),
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)



def audit_s3_cover_and_cnf_invariance(a: int = 7, n: int = 97) -> Dict[str, Any]:
    """Deterministic local audit of:
      (1) Exact 81/81 disjoint S_3 orbit partition of {0,1,2}^4 by S3_CANONICAL_4PREFIX_CUBES,
      (2) Exact S_3 color-permutation invariance of the unrestricted (symmetry_break=False) DIMACS CNF,
      (3) Consistency of CNF var/clause counts (+4 unit clauses) against recorded cube LRAT audits.
    """
    import itertools

    perms = list(itertools.permutations((0, 1, 2)))
    orbit_map: Dict[str, Dict[str, Any]] = {}
    per_cube_orbits: List[Dict[str, Any]] = []
    disjoint = True
    overlap_examples: List[List[int]] = []

    for cid, pref in enumerate(S3_CANONICAL_4PREFIX_CUBES):
        orbit_members = sorted({tuple(perm[c] for c in pref) for perm in perms})
        per_cube_orbits.append({
            "cube_id": cid,
            "prefix4": list(pref),
            "orbit_size": len(orbit_members),
        })
        for member in orbit_members:
            key = "".join(str(x) for x in member)
            if key in orbit_map:
                disjoint = False
                overlap_examples.append(list(member))
            else:
                # Record the first permutation mapping canonical pref -> member
                witness_perm = next(list(perm) for perm in perms if tuple(perm[c] for c in pref) == member)
                orbit_map[key] = {"cube_id": cid, "perm": witness_perm}

    all_81 = {
        "".join(str(x) for x in tup)
        for tup in itertools.product((0, 1, 2), repeat=4)
    }
    missing = sorted(all_81 - set(orbit_map.keys()))
    extra = sorted(set(orbit_map.keys()) - all_81)
    orbit_sum = sum(x["orbit_size"] for x in per_cube_orbits)

    # Verify exact S_3 invariance of unrestricted DIMACS CNF
    nv, cls = _build_dimacs(a, n, 3, symmetry_break=False)
    canon_base = sorted(tuple(sorted(c)) for c in cls)
    base_sha = hashlib.sha256(json.dumps(canon_base).encode("utf-8")).hexdigest()

    def _perm_lit(lit: int, perm: Sequence[int]) -> int:
        sign = 1 if lit > 0 else -1
        v = abs(lit) - 1
        elem, col = divmod(v, 3)
        return sign * (elem * 3 + perm[col] + 1)

    invariance_checks = []
    all_invariant = True
    for perm in perms:
        permuted = sorted(tuple(sorted(_perm_lit(l, perm) for l in c)) for c in cls)
        ok = (permuted == canon_base)
        if not ok:
            all_invariant = False
        invariance_checks.append({"perm": list(perm), "cnf_identical": ok})

    orbit_map_sha = hashlib.sha256(
        json.dumps(orbit_map, sort_keys=True).encode("utf-8")
    ).hexdigest()

    return {
        "a": a,
        "n": n,
        "num_cubes": len(S3_CANONICAL_4PREFIX_CUBES),
        "total_4prefixes": len(all_81),
        "covered_4prefixes": len(orbit_map),
        "orbit_size_sum": orbit_sum,
        "disjoint_orbits": disjoint,
        "overlap_count": len(overlap_examples),
        "missing_prefixes": missing,
        "extra_prefixes": extra,
        "per_cube_orbits": per_cube_orbits,
        "orbit_map_sha256": orbit_map_sha,
        "unrestricted_cnf_vars": nv,
        "unrestricted_cnf_clauses": len(cls),
        "cube_cnf_clauses_with_4units": len(cls) + 4,
        "unrestricted_cnf_sha256": base_sha,
        "s3_cnf_invariant_all_6_perms": all_invariant,
        "s3_invariance_checks": invariance_checks,
    }


def _live_modal_month_usd() -> float:
    p = subprocess.run(
        ["/home/alp/.venvs/modal/bin/modal", "billing", "report", "--start", "2026-12-01", "--json"],
        capture_output=True,
        text=True,
        timeout=30,
        check=False,
    )
    if p.returncode != 0:
        raise RuntimeError(f"modal billing report failed: {p.stderr}")
    rows = json.loads(p.stdout)
    total = 0.0
    for r in rows:
        for key in ("Cost", "cost", "amount_usd"):
            if key in r and r[key] is not None:
                try:
                    total += float(r[key])
                    break
                except (TypeError, ValueError):
                    pass
    return round(total, 6)


@app.local_entrypoint()
def main(
    mode: str = "probe",
    a: int = 7,
    n: int = 0,
    probe_ns: str = "94,96,98,100,102,104,106,110",
    cube_ids: str = "0,1,2,3,4,5,6,7,8,9,10,11,12,13",
    timeout_sec: int = 120,
    solver: str = "kissat",
    lean_file: str = "",
    state_file: str = "/home/alp/workspace/agent-hub/projects/erdos-kucuk-degerler/results/w3_a7_cert_state.json",
) -> None:
    before_usd = _live_modal_month_usd()
    if before_usd >= SAFE_FREE_POOL_CAP_USD:
        raise RuntimeError(
            f"Free-pool safety cap reached: {before_usd:.6f} USD >= {SAFE_FREE_POOL_CAP_USD:.2f} USD"
        )
    print(json.dumps({"event": "billing_before", "month_usd": before_usd, "cap_usd": SAFE_FREE_POOL_CAP_USD}))

    state_path = pathlib.Path(state_file)
    state_path.parent.mkdir(parents=True, exist_ok=True)
    if state_path.is_file():
        state = json.loads(state_path.read_text(encoding="utf-8"))
    else:
        state = {"a": a, "probes": {}, "cubes_by_n": {}, "lean_verify": None}

    if mode == "probe":
        ns = [int(x.strip()) for x in probe_ns.split(",") if x.strip()]
        payloads = [{"a": a, "n": nv, "timeout_sec": timeout_sec, "solver": solver} for nv in ns]
        results = list(modal_w3_single_probe.map(payloads))
        for res in results:
            state["probes"][str(res["n"])] = res
            print(
                json.dumps(
                    {
                        "mode": "probe",
                        "a": res["a"],
                        "n": res["n"],
                        "verdict": res["verdict"],
                        "wall_sec": res["wall_sec"],
                        "witness_valid": res.get("witness_valid"),
                        "witness_sha256": res.get("witness_sha256", "")[:16],
                    }
                )
            )
    elif mode == "cubes":
        if n <= 0:
            raise ValueError("mode=cubes requires --n > 0")
        cids = [int(x.strip()) for x in cube_ids.split(",") if x.strip()]
        n_key = str(n)
        if n_key not in state["cubes_by_n"]:
            state["cubes_by_n"][n_key] = {}
        payloads = [
            {
                "a": a,
                "n": n,
                "cube_id": cid,
                "prefix4": list(S3_CANONICAL_4PREFIX_CUBES[cid]),
                "timeout_sec": timeout_sec,
            }
            for cid in cids
        ]
        results = list(modal_w3_cube_drat_lrat.map(payloads))
        for res in results:
            state["cubes_by_n"][n_key][str(res["cube_id"])] = res
            print(
                json.dumps(
                    {
                        "mode": "cube",
                        "n": n,
                        "cube_id": res["cube_id"],
                        "prefix4": res["prefix4"],
                        "verdict": res["verdict"],
                        "cadical_wall_sec": res.get("cadical_wall_sec"),
                        "drat_trim_verified": res.get("drat_trim_verified"),
                        "lrat_cpp_verified": res.get("lrat_cpp_verified"),
                        "drat_bytes": res.get("drat_bytes"),
                    }
                )
            )
    elif mode == "lean_verify":
        if not lean_file:
            raise ValueError("mode=lean_verify requires --lean-file")
        code = pathlib.Path(lean_file).read_text(encoding="utf-8")
        res = modal_lean436_verify.remote({"code": code, "filename": pathlib.Path(lean_file).name})
        state["lean_verify"] = res
        print(json.dumps({k: v for k, v in res.items() if k != "code"}))
    else:
        raise ValueError(f"Unknown mode: {mode}")

    after_usd = _live_modal_month_usd()
    state["last_billing_usd"] = {"before_usd": before_usd, "after_usd": after_usd}
    state_path.write_text(json.dumps(state, indent=2), encoding="utf-8")
    print(json.dumps({"event": "billing_after", "month_usd": after_usd, "state_file": str(state_path)}))


if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser(description="Local zero-cost S3 4-prefix cover & CNF invariance audit")
    ap.add_argument("--a", type=int, default=7)
    ap.add_argument("--n", type=int, default=97)
    ap.add_argument("--state-file", default="/home/alp/workspace/agent-hub/projects/erdos-kucuk-degerler/results/w3_a7_cert_state.json")
    args = ap.parse_args()
    audit = audit_s3_cover_and_cnf_invariance(args.a, args.n)
    sp = pathlib.Path(args.state_file)
    st = json.loads(sp.read_text(encoding="utf-8")) if sp.is_file() else {}
    # Cross-check against recorded cube LRAT counts if present
    cubes = st.get("cubes_by_n", {}).get(str(args.n), {})
    if cubes:
        cube_vars_match = all(cubes[str(i)].get("lrat_audit", {}).get("cnf_vars") == audit["unrestricted_cnf_vars"] for i in range(14) if str(i) in cubes)
        cube_cls_match = all(cubes[str(i)].get("lrat_audit", {}).get("cnf_clauses") == audit["cube_cnf_clauses_with_4units"] for i in range(14) if str(i) in cubes)
        audit["matches_all_14_cube_lrat_dims"] = bool(len(cubes) == 14 and cube_vars_match and cube_cls_match)
    st["s3_4prefix_cover_audit"] = audit
    sp.write_text(json.dumps(st, indent=2), encoding="utf-8")
    print(json.dumps({k: v for k, v in audit.items() if k != "per_cube_orbits"}, indent=2))
