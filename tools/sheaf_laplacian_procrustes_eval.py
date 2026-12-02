"""Sheaf Laplacian O(d) Orthogonal Procrustes Measurement & Modal-Ready Harness.

Package: STRAT-EA96D09EDD | Track: KONU-4-ONCU-ARGE-VITRIN
Purpose:
  1. Fits pairwise orthogonal transition maps R_e in O(d) via exact SVD Orthogonal
     Procrustes: min_{R in O(d)} ||X_u R - X_v||_F.
  2. Constructs the cellular sheaf coboundary operator delta^0 in R^{(|E|d) x (|V|d)}
     and Sheaf Laplacian L_F = (delta^0)^T delta^0.
  3. Computes exact gauge-invariant spanning-tree fundamental cycle basis holonomies
     over all cycles in H_1(G), measuring max ||M_gamma - I_d||_F (fixes single-outer-cycle
     blindspot on chorded graphs like diamond-with-chord).
  4. Measures smallest eigenvalue lambda_0(L_F), spectral gap, dim H^0, dim H^1,
     Procrustes orthogonality error ||R^T R - I_d||_F, SO(d) rotation holonomy
     spectrum 2*(1 - cos(theta/3)), and Dirichlet energy under harmonic diffusion.
  5. Provides a Modal 30 USD/month serverless entrypoint (`run_modal_procrustes_suite`)
     guarded so local deterministic execution runs without Modal credentials.

Currency policy: USD only (zero ASCII dollar symbols).
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass, asdict
import hashlib
import json
import math
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

try:
    import modal  # type: ignore[import-not-found]
    MODAL_AVAILABLE = True
except ImportError:
    modal = None
    MODAL_AVAILABLE = False


def orthogonal_procrustes(X_u: np.ndarray, X_v: np.ndarray) -> Tuple[np.ndarray, float, float]:
    """Solve min_{R in O(d)} ||X_u R - X_v||_F via SVD.

    Returns (R, fit_residual_fro, ortho_err_fro).
    """
    M = X_u.T @ X_v
    U, _s, Vt = np.linalg.svd(M, full_matrices=True)
    R = U @ Vt
    fit_res = float(np.linalg.norm(X_u @ R - X_v, ord="fro"))
    ortho_err = float(np.linalg.norm(R.T @ R - np.eye(R.shape[0]), ord="fro"))
    return R, fit_res, ortho_err


def block_rotation_matrix(d: int, theta: float) -> np.ndarray:
    """Construct a block-diagonal SO(d) rotation matrix rotating each 2D plane by theta."""
    R = np.eye(d, dtype=np.float64)
    c, s = math.cos(theta), math.sin(theta)
    for i in range(0, d - 1, 2):
        R[i, i] = c
        R[i, i + 1] = -s
        R[i + 1, i] = s
        R[i + 1, i + 1] = c
    return R


def compute_fundamental_cycle_holonomies(
    num_verts: int,
    edge_pairs: Sequence[Tuple[int, int]],
    R_list: Sequence[np.ndarray],
    d: int,
) -> Tuple[float, List[float], int]:
    """Compute exact gauge-invariant holonomy defects ||M_gamma - I_d||_F for every
    fundamental cycle in a BFS spanning forest of the graph.
    """
    adj: List[List[Tuple[int, int, bool]]] = [[] for _ in range(num_verts)]
    for idx, (u, v) in enumerate(edge_pairs):
        adj[u].append((v, idx, True))
        adj[v].append((u, idx, False))

    visited = [False] * num_verts
    potential: List[Optional[np.ndarray]] = [None] * num_verts
    tree_edges = set()

    for root in range(num_verts):
        if visited[root]:
            continue
        visited[root] = True
        potential[root] = np.eye(d, dtype=np.float64)
        q: deque[int] = deque([root])
        while q:
            curr = q.popleft()
            p_curr = potential[curr]
            assert p_curr is not None
            for nxt, e_idx, forward in adj[curr]:
                if not visited[nxt]:
                    visited[nxt] = True
                    tree_edges.add(e_idx)
                    R_step = R_list[e_idx] if forward else R_list[e_idx].T
                    potential[nxt] = R_step @ p_curr
                    q.append(nxt)

    I_d = np.eye(d, dtype=np.float64)
    defects: List[float] = []
    for idx, (u, v) in enumerate(edge_pairs):
        if idx in tree_edges:
            continue
        p_u = potential[u]
        p_v = potential[v]
        assert p_u is not None and p_v is not None
        # Transport from root -> u (p_u), across chord u->v (R_list[idx]), back v -> root (p_v.T)
        M_hol = p_v.T @ R_list[idx] @ p_u
        defects.append(float(np.linalg.norm(M_hol - I_d, ord="fro")))

    max_defect = max(defects) if defects else 0.0
    return max_defect, [round(x, 8) for x in defects], len(defects)


def build_sheaf_coboundary(
    num_verts: int,
    edges: Sequence[Tuple[int, int, np.ndarray, np.ndarray]],
    d: int,
) -> np.ndarray:
    """Build cellular sheaf coboundary delta^0 of shape (|E|*d, |V|*d).

    Each edge tuple is (u, v, O_u, O_v) with O_u, O_v in O(d), contributing
    (delta^0 x)_e = O_v x_v - O_u x_u.
    """
    m = len(edges)
    delta = np.zeros((m * d, num_verts * d), dtype=np.float64)
    for idx, (u, v, O_u, O_v) in enumerate(edges):
        r0, r1 = idx * d, (idx + 1) * d
        delta[r0:r1, u * d : (u + 1) * d] -= O_u
        delta[r0:r1, v * d : (v + 1) * d] += O_v
    return delta


@dataclass(frozen=True)
class SheafProcrustesWitness:
    scenario: str
    num_verts: int
    num_edges: int
    stalk_dim: int
    noise_sigma: float
    holonomy_angle_rad: float
    num_fundamental_cycles: int
    max_procrustes_ortho_err: float
    mean_procrustes_fit_res: float
    cycle_holonomy_defect_fro: float
    fundamental_cycle_defects: List[float]
    lambda_0: float
    spectral_gap: float
    dim_h0_num: int
    dim_h1_num: int
    euler_char: int
    dirichlet_energy_init: float
    dirichlet_energy_diffused: float
    runtime_ms: float
    execution_env: str


def _random_orthogonal(rng: np.random.Generator, d: int) -> np.ndarray:
    A = rng.standard_normal((d, d))
    Q, R = np.linalg.qr(A)
    signs = np.sign(np.diag(R))
    signs[signs == 0] = 1.0
    return Q * signs


def evaluate_scenario(
    scenario: str,
    num_verts: int,
    edge_pairs: Sequence[Tuple[int, int]],
    d: int,
    *,
    noise_sigma: float = 0.0,
    twist_last_edge: bool = False,
    rotation_angle_rad: float = 0.0,
    seed: int = 20261202,
    execution_env: str = "local_cpu_numpy",
    tol: float = 1e-9,
) -> SheafProcrustesWitness:
    t0 = time.perf_counter()
    rng = np.random.default_rng(seed)
    n_samples = max(4 * d, 32)
    Z = rng.standard_normal((n_samples, d))
    Q_list = [_random_orthogonal(rng, d) for _ in range(num_verts)]
    X_list = [Z @ Q.T for Q in Q_list]

    edges_with_maps: List[Tuple[int, int, np.ndarray, np.ndarray]] = []
    ortho_errs: List[float] = []
    fit_residuals: List[float] = []
    R_list: List[np.ndarray] = []
    I_d = np.eye(d, dtype=np.float64)
    rot_mat = block_rotation_matrix(d, rotation_angle_rad) if rotation_angle_rad != 0.0 else None

    for idx, (u, v) in enumerate(edge_pairs):
        Xu = X_list[u]
        Xv = X_list[v]
        if idx == len(edge_pairs) - 1:
            if twist_last_edge:
                Xv = -Xv
            elif rot_mat is not None:
                # Inject SO(d) holonomy rotation on the closing edge
                Xv = Xv @ rot_mat
        if noise_sigma > 0.0:
            Xv = Xv + rng.normal(0.0, noise_sigma, size=Xv.shape)
        R_uv, fit_res, ortho_err = orthogonal_procrustes(Xu, Xv)
        edges_with_maps.append((u, v, R_uv.T, I_d))
        R_list.append(R_uv.T)
        ortho_errs.append(ortho_err)
        fit_residuals.append(fit_res)

    holonomy_defect, fund_defects, num_cycles = compute_fundamental_cycle_holonomies(
        num_verts, edge_pairs, R_list, d
    )

    delta = build_sheaf_coboundary(num_verts, edges_with_maps, d)
    L_F = delta.T @ delta
    L_F = 0.5 * (L_F + L_F.T)
    evals = np.linalg.eigvalsh(L_F)
    evals = np.maximum(evals, 0.0)
    lambda_0 = float(evals[0])
    nonzero = evals[evals > tol]
    spectral_gap = float(nonzero[0]) if nonzero.size > 0 else 0.0

    dim_c0 = num_verts * d
    dim_c1 = len(edge_pairs) * d
    rank_d0 = int(np.sum(evals > tol))
    dim_h0 = dim_c0 - rank_d0
    dim_h1 = dim_c1 - rank_d0
    euler_char = dim_c0 - dim_c1

    x0 = rng.standard_normal(dim_c0)
    x0 /= max(1e-12, float(np.linalg.norm(x0)))
    energy_init = float(x0 @ (L_F @ x0))
    max_eval = float(evals[-1]) if evals.size > 0 else 1.0
    step = 0.5 / max(1.0, max_eval)
    xt = x0.copy()
    for _ in range(25):
        xt = xt - step * (L_F @ xt)
    energy_diff = float(xt @ (L_F @ xt))

    eff_angle = math.pi if twist_last_edge else rotation_angle_rad
    runtime_ms = round((time.perf_counter() - t0) * 1000.0, 3)
    return SheafProcrustesWitness(
        scenario=scenario,
        num_verts=num_verts,
        num_edges=len(edge_pairs),
        stalk_dim=d,
        noise_sigma=noise_sigma,
        holonomy_angle_rad=round(eff_angle, 8),
        num_fundamental_cycles=num_cycles,
        max_procrustes_ortho_err=round(max(ortho_errs) if ortho_errs else 0.0, 14),
        mean_procrustes_fit_res=round(float(np.mean(fit_residuals)) if fit_residuals else 0.0, 8),
        cycle_holonomy_defect_fro=round(holonomy_defect, 8),
        fundamental_cycle_defects=fund_defects,
        lambda_0=round(lambda_0, 12),
        spectral_gap=round(spectral_gap, 8),
        dim_h0_num=dim_h0,
        dim_h1_num=dim_h1,
        euler_char=euler_char,
        dirichlet_energy_init=round(energy_init, 8),
        dirichlet_energy_diffused=round(energy_diff, 8),
        runtime_ms=runtime_ms,
        execution_env=execution_env,
    )


def run_procrustes_suite(
    seed: int = 20261202,
    execution_env: str = "local_cpu_numpy",
) -> Dict[str, Any]:
    witnesses: List[SheafProcrustesWitness] = []

    # 1. Acyclic 4-agent chain (H^1 = 0, lambda_0 = 0, dim H^0 = d)
    chain4 = [(0, 1), (1, 2), (2, 3)]
    for d in (2, 8, 32):
        witnesses.append(
            evaluate_scenario(
                f"acyclic_chain4_d{d}",
                4,
                chain4,
                d,
                noise_sigma=0.0,
                twist_last_edge=False,
                seed=seed + d,
                execution_env=execution_env,
            )
        )

    # 2. Consistent 3-agent cycle (trivial holonomy M = I_d: lambda_0 = 0, dim H^0 = d, dim H^1 = d)
    cycle3 = [(0, 1), (1, 2), (2, 0)]
    for d in (2, 8):
        witnesses.append(
            evaluate_scenario(
                f"consistent_cycle3_d{d}",
                3,
                cycle3,
                d,
                noise_sigma=0.0,
                twist_last_edge=False,
                seed=seed + 100 + d,
                execution_env=execution_env,
            )
        )

    # 3. Twisted 3-agent cycle (holonomy M = -I_d: lambda_0 = 1.0, dim H^0 = 0 over R)
    for d in (2, 8, 16):
        witnesses.append(
            evaluate_scenario(
                f"twisted_cycle3_negI_d{d}",
                3,
                cycle3,
                d,
                noise_sigma=0.0,
                twist_last_edge=True,
                seed=seed + 200 + d,
                execution_env=execution_env,
            )
        )

    # 4. Frustrated 4-agent diamond-with-chord (5 edges, 2 fundamental cycles, chord (0,2) twisted by -I_4)
    diamond5 = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
    witnesses.append(
        evaluate_scenario(
            "frustrated_diamond5_d4",
            4,
            diamond5,
            4,
            noise_sigma=0.0,
            twist_last_edge=True,
            seed=seed + 300,
            execution_env=execution_env,
        )
    )

    # 5. Noisy Procrustes alignment sweep on 6-agent ring (d=16, sigma in {0.0, 0.05, 0.25})
    ring6 = [(i, (i + 1) % 6) for i in range(6)]
    for idx, sigma in enumerate((0.0, 0.05, 0.25)):
        witnesses.append(
            evaluate_scenario(
                f"noisy_ring6_d16_sigma{str(sigma).replace('.', 'p')}",
                6,
                ring6,
                16,
                noise_sigma=sigma,
                twist_last_edge=False,
                seed=seed + 400 + idx,
                execution_env=execution_env,
            )
        )

    # 6. Continuous SO(d) rotation holonomy sweep on 3-agent cycle: analytical lambda_0 = 2*(1 - cos(theta/3))
    for name, d, theta, offset in (
        ("so2_cycle3_theta_pi4", 2, math.pi / 4.0, 501),
        ("so2_cycle3_theta_pi2", 2, math.pi / 2.0, 502),
        ("so4_cycle3_theta_pi2", 4, math.pi / 2.0, 503),
    ):
        witnesses.append(
            evaluate_scenario(
                name,
                3,
                cycle3,
                d,
                noise_sigma=0.0,
                rotation_angle_rad=theta,
                seed=seed + offset,
                execution_env=execution_env,
            )
        )

    rows = [asdict(w) for w in witnesses]
    det_rows = [{k: v for k, v in r.items() if k != "runtime_ms"} for r in rows]
    digest = hashlib.sha256(
        json.dumps(det_rows, sort_keys=True).encode("utf-8")
    ).hexdigest()[:16]

    return {
        "suite": "AlpLab Sheaf Laplacian O(d) Procrustes Measurement v1.1",
        "paket": "STRAT-EA96D09EDD",
        "seed": seed,
        "execution_env": execution_env,
        "modal_sdk_available": MODAL_AVAILABLE,
        "modal_free_tier_cap_usd_per_month": 30.0,
        "witness_count": len(rows),
        "deterministic_sha256": digest,
        "witnesses": rows,
    }


if MODAL_AVAILABLE:
    app = modal.App("alplab-sheaf-laplacian-procrustes")
    _image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy")

    @app.function(image=_image, cpu=2.0, memory=1024, timeout=120)
    def run_modal_procrustes_suite(seed: int = 20261202) -> Dict[str, Any]:
        return run_procrustes_suite(seed=seed, execution_env="modal_serverless_cpu")

    @app.local_entrypoint()
    def modal_main(seed: int = 20261202) -> None:
        res = run_modal_procrustes_suite.remote(seed=seed)
        print(json.dumps(res, ensure_ascii=False, indent=2))


def main() -> int:
    parser = argparse.ArgumentParser(description="Sheaf Laplacian O(d) Procrustes Eval")
    parser.add_argument("--seed", type=int, default=20261202)
    args = parser.parse_args()
    report = run_procrustes_suite(seed=args.seed)
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
