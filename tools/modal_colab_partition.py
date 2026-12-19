# SPDX-License-Identifier: MIT
"""Deterministic non-collision workload partitioner and SHA-256 deduplication gate
between Modal Free-Tier Serverless (30.00 USD/month pool, 0.00 USD net billed)
and Colab Pro/Ultra GPU/High-RAM pool (gugilokan7@gmail.com) for STRAT-A38959893C.

Strict compliance: zero ASCII 36, zero assert statements.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import pathlib
from typing import Any, Dict, FrozenSet, Sequence, Set, Tuple

POOL_MODAL_FREE_30: str = "MODAL_FREE_30_SERVERLESS"
POOL_COLAB_GUGILOKAN7: str = "COLAB_GUGILOKAN7_GPU_HIGHRAM"
POOL_ALP_BULUT_ORCHESTRATOR: str = "ALP_BULUT_HOST_ORCHESTRATOR_ONLY"

MODAL_WORKLOAD_KINDS: FrozenSet[str] = frozenset(
    {
        "sat_cdcl_cube_and_conquer",
        "drat_lrat_rup_verification",
        "cpsat_bounded_quotient_and_tube_cuts",
        "cpsat_polynomial_and_cross_basin_cavities",
        "exact_k_vertex_bitset_bnb_frontier",
        "bounded_hybrid_tabu_cpsat_polish",
        "python_counterexample_prefilter",
        "lean4_trust0_isolated_compile",
        "eylem_177598_sharded_unittest_ci",
    }
)

COLAB_WORKLOAD_KINDS: FrozenSet[str] = frozenset(
    {
        "gpu_cuda_l4_tensor_bitboard_sweep",
        "long_horizon_openmp_cpp_ils_tabu_basin_harvest",
        "high_ram_spectral_sdp_dense_matrix",
        "deep_neural_guided_graph_generation",
    }
)

MODAL_MAX_SHARD_WALL_SEC: int = 180
MODAL_MAX_SHARD_RAM_GIB: int = 16


@dataclass(frozen=True)
class WorkloadDescriptor:
    workload_id: str
    problem_id: str
    workload_kind: str
    requires_gpu: bool
    estimated_shard_wall_sec: int
    estimated_ram_gib: int
    seed_sha256: str
    subspace_selector: str


@dataclass(frozen=True)
class PartitionRoute:
    workload_id: str
    target_pool: str
    admitted_on_modal: bool
    admitted_on_colab: bool
    dedup_sha256: str
    reason: str


def compute_workload_dedup_key(desc: WorkloadDescriptor) -> str:
    """Compute canonical SHA-256 deduplication key preventing duplicate Modal/Colab runs."""
    canonical = json.dumps(
        {
            "problem_id": desc.problem_id.strip(),
            "workload_kind": desc.workload_kind.strip(),
            "seed_sha256": desc.seed_sha256.strip().lower(),
            "subspace_selector": desc.subspace_selector.strip(),
        },
        sort_keys=True,
        separators=(",", ":"),
    )
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def classify_workload_target(desc: WorkloadDescriptor) -> PartitionRoute:
    """Deterministically route each workload to exactly one of Modal or Colab (XOR invariant)."""
    if desc.estimated_shard_wall_sec < 0 or desc.estimated_ram_gib < 0:
        raise ValueError("Estimated wall seconds and RAM GiB must be non-negative")
    dedup = compute_workload_dedup_key(desc)

    if desc.requires_gpu:
        return PartitionRoute(
            workload_id=desc.workload_id,
            target_pool=POOL_COLAB_GUGILOKAN7,
            admitted_on_modal=False,
            admitted_on_colab=True,
            dedup_sha256=dedup,
            reason="GPU_REQUIRED_ROUTES_TO_COLAB_GUGILOKAN7",
        )
    if desc.estimated_ram_gib > MODAL_MAX_SHARD_RAM_GIB:
        return PartitionRoute(
            workload_id=desc.workload_id,
            target_pool=POOL_COLAB_GUGILOKAN7,
            admitted_on_modal=False,
            admitted_on_colab=True,
            dedup_sha256=dedup,
            reason="HIGH_RAM_GT_16GIB_ROUTES_TO_COLAB_GUGILOKAN7",
        )
    if desc.estimated_shard_wall_sec > MODAL_MAX_SHARD_WALL_SEC:
        return PartitionRoute(
            workload_id=desc.workload_id,
            target_pool=POOL_COLAB_GUGILOKAN7,
            admitted_on_modal=False,
            admitted_on_colab=True,
            dedup_sha256=dedup,
            reason="LONG_HORIZON_GT_180S_ROUTES_TO_COLAB_GUGILOKAN7",
        )
    if desc.workload_kind in COLAB_WORKLOAD_KINDS:
        return PartitionRoute(
            workload_id=desc.workload_id,
            target_pool=POOL_COLAB_GUGILOKAN7,
            admitted_on_modal=False,
            admitted_on_colab=True,
            dedup_sha256=dedup,
            reason="COLAB_OWNED_WORKLOAD_CLASS",
        )
    if desc.workload_kind not in MODAL_WORKLOAD_KINDS:
        raise ValueError(f"Unrecognized workload_kind: {desc.workload_kind!r}")

    return PartitionRoute(
        workload_id=desc.workload_id,
        target_pool=POOL_MODAL_FREE_30,
        admitted_on_modal=True,
        admitted_on_colab=False,
        dedup_sha256=dedup,
        reason="BOUNDED_CPU_SAT_CPSAT_CE_LEAN_CI_ROUTES_TO_MODAL_FREE_30",
    )


def verify_batch_non_collision(
    descriptors: Sequence[WorkloadDescriptor],
    prior_closed_dedup_keys: Set[str] | None = None,
) -> Dict[str, Any]:
    """Verify that a batch of Modal workloads has zero overlap with Colab and prior closed runs."""
    closed = prior_closed_dedup_keys or set()
    seen_batch: Set[str] = set()
    modal_routes = []
    colab_routes = []
    collisions = []

    for d in descriptors:
        route = classify_workload_target(d)
        if route.admitted_on_modal == route.admitted_on_colab:
            raise RuntimeError(f"XOR partition invariant violated on {d.workload_id}")
        if route.dedup_sha256 in closed or route.dedup_sha256 in seen_batch:
            collisions.append(d.workload_id)
        seen_batch.add(route.dedup_sha256)
        rec = {
            "workload_id": route.workload_id,
            "target_pool": route.target_pool,
            "dedup_sha256": route.dedup_sha256,
            "reason": route.reason,
        }
        if route.admitted_on_modal:
            modal_routes.append(rec)
        else:
            colab_routes.append(rec)

    return {
        "total_descriptors": len(descriptors),
        "modal_count": len(modal_routes),
        "colab_count": len(colab_routes),
        "collision_count": len(collisions),
        "collisions": collisions,
        "disjoint_and_duplicate_free": (len(collisions) == 0),
        "modal_routes": modal_routes,
        "colab_routes": colab_routes,
    }


def load_partition_contract_json(contract_path: pathlib.Path | None = None) -> Dict[str, Any]:
    p = contract_path or (pathlib.Path(__file__).resolve().parent / "modal_colab_partition_contract.json")
    text = p.read_text(encoding="utf-8")
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: ASCII 36 found in modal_colab_partition_contract.json")
    return json.loads(text)
