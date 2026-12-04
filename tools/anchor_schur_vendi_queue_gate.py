# SPDX-License-Identifier: MIT
r"""Prefix-Invariant Anchor Deduplication, Offline-Worker Gate, and Schur-Vendi Batch Selector.

Provides a zero-dependency AST + token-shingle admission and diversity-selection
operator for multi-agent CI and research task queues:

1. ``strip_dispatch_wrappers``: Idempotently strips dynamic dispatch wrapper tags
   (such as ``[FLEX-...]``, ``[SAAT-...]``, ``[KOTA-...]``, ``[STRAT-...]``,
   ``[HIBRIT-...]``, ``[TAKIP-...]``, ``[PAKET-...]``) that otherwise defeat raw
   SHA-256 prompt deduplication.
2. ``extract_canonical_anchor``: Maps a stripped task specification to a canonical
   semantic target anchor (pull-request target, action item ID, issue slug, DOI/record
   identifier, or normalized token + Python AST structural stem).
3. ``admit_queue_items``: Deterministic single-pass admission gate matching the
   Pure-Init Lean 4 specification in ``formal/AnchorPrefixDedupSoundness.lean``:
   excludes closed/merged targets, reroutes offline/restricted worker assignments,
   and enforces pairwise distinct canonical anchors while preserving active-anchor
   coverage.
4. ``vendi_score_matrix`` and ``select_vendi_diverse_batch``: Computes the exact
   Shannon-entropy Vendi Score (Friedman & Dieng, TMLR 2023) via a self-contained
   Jacobi symmetric eigensolver on the normalized token + AST-bigram similarity
   kernel, and selects a budget-k batch via priority-weighted Schur-complement
   (Incumbent-as-Ingredient) greedy pivoting.
5. ``audit_ci_and_branches``: Audits workflow run histories (detecting pre-fix race
   failures vs main-branch regressions), open draft vs active pull-request discipline,
   and stale merged-PR queue watchers.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import math
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

PROVENANCE_SUSPECT_CODE = "VERIFIER_INPUT_SUSPECT"

_WRAPPER_TAG_RE = re.compile(
    r"\A(?:\s*(?:\[(?:FLEX|SAAT|KOTA|STRAT|HIBRIT|TAKIP|PAKET|RADAR|TURN|WAVE)"
    r"[^\]]*\]|\((?:retry|wave|slot)[^)]*\)))+\s*",
    re.IGNORECASE,
)

_PR_TARGET_RE = re.compile(
    r"\b(?:pull\s*request|pr)\s*#?\s*(\d+)\b|\bpr(\d+)\b",
    re.IGNORECASE,
)
_ACTION_ITEM_RE = re.compile(r"\b(eylem[-_ ]?\d+)\b", re.IGNORECASE)
_ISSUE_SLUG_RE = re.compile(r"\b(is-[a-z0-9]+(?:-[a-z0-9]+)+)\b", re.IGNORECASE)
_RECORD_ID_RE = re.compile(r"\b(?:zenodo|doi)[:/ -]+(\d{6,12})\b", re.IGNORECASE)
_WORD_RE = re.compile(r"[a-z0-9_]{2,}", re.IGNORECASE)

_STOPWORDS = frozenset(
    {
        "the",
        "and",
        "for",
        "with",
        "from",
        "into",
        "that",
        "this",
        "run",
        "task",
        "queue",
        "check",
        "verify",
        "update",
        "ve",
        "ile",
        "icin",
        "olan",
        "gorev",
        "kontrol",
    }
)


@dataclass(frozen=True)
class QueueCandidate:
    """Normalized representation of a queued dispatch item."""

    item_id: str
    prompt: str
    worker: str
    priority: float = 1.0
    code_payload: str = ""
    explicit_anchor: str = ""


@dataclass(frozen=True)
class AdmissionDecision:
    """Result of running ``admit_queue_items`` across a queue snapshot."""

    admitted: Tuple[QueueCandidate, ...]
    dropped_closed: Tuple[Tuple[str, str], ...]
    rerouted_offline: Tuple[Tuple[str, str, Optional[str]], ...]
    dropped_duplicate: Tuple[Tuple[str, str], ...]
    anchor_map: Dict[str, str]


def validate_snapshot_provenance(records: Sequence[Mapping[str, Any]]) -> Tuple[bool, str]:
    """Validate minimal schema integrity on raw queue/CI audit records."""
    if not isinstance(records, Sequence):
        return False, PROVENANCE_SUSPECT_CODE
    seen_ids: Set[str] = set()
    for row in records:
        if not isinstance(row, Mapping):
            return False, PROVENANCE_SUSPECT_CODE
        raw_id = str(row.get("item_id", "")).strip()
        prompt = str(row.get("prompt", "")).strip()
        if not raw_id or not prompt or raw_id in seen_ids:
            return False, PROVENANCE_SUSPECT_CODE
        seen_ids.add(raw_id)
    return True, "OK"


def strip_dispatch_wrappers(text: str) -> str:
    """Idempotently strip leading bracketed/parenthesized dispatch wrapper tags."""
    cur = text.strip()
    while True:
        nxt = _WRAPPER_TAG_RE.sub("", cur).strip()
        if nxt == cur:
            return cur
        cur = nxt


def ast_structural_shingles(code: str) -> Set[str]:
    """Extract parent->child AST node-type bigrams invariant to identifier renaming."""
    if not code or not code.strip():
        return set()
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return set()
    shingles: Set[str] = set()
    for node in ast.walk(tree):
        parent_name = type(node).__name__
        for child in ast.iter_child_nodes(node):
            shingles.add(f"ast:{parent_name}>{type(child).__name__}")
    return shingles


def extract_feature_shingles(prompt: str, code_payload: str = "") -> Set[str]:
    """Build combined normalized lexical + AST structural shingles."""
    core = strip_dispatch_wrappers(prompt).lower()
    tokens = [
        tok
        for tok in _WORD_RE.findall(core)
        if tok not in _STOPWORDS and not tok.isdigit()
    ]
    lexical: Set[str] = {f"tok:{tok}" for tok in tokens}
    for idx in range(len(tokens) - 1):
        lexical.add(f"bg:{tokens[idx]}_{tokens[idx + 1]}")
    return lexical | ast_structural_shingles(code_payload)


def extract_canonical_anchor(prompt: str, code_payload: str = "", explicit_anchor: str = "") -> str:
    """Derive a prefix-invariant canonical target anchor for deduplication."""
    if explicit_anchor.strip():
        return explicit_anchor.strip().lower()
    core = strip_dispatch_wrappers(prompt)

    issue_match = _ISSUE_SLUG_RE.search(core)
    if issue_match:
        return f"issue:{issue_match.group(1).lower()}"

    action_match = _ACTION_ITEM_RE.search(core)
    if action_match:
        norm = re.sub(r"[-_ ]+", "-", action_match.group(1).lower())
        return f"action:{norm}"

    pr_match = _PR_TARGET_RE.search(core)
    if pr_match:
        pr_num = pr_match.group(1) or pr_match.group(2)
        return f"pr:{int(pr_num)}"

    rec_match = _RECORD_ID_RE.search(core)
    if rec_match:
        return f"record:{rec_match.group(1)}"

    tokens = [
        tok
        for tok in _WORD_RE.findall(core.lower())
        if tok not in _STOPWORDS
    ]
    ast_tags = sorted(ast_structural_shingles(code_payload))
    canonical_material = " ".join(tokens[:16]) + "|" + ",".join(ast_tags[:16])
    digest = hashlib.sha256(canonical_material.encode("utf-8")).hexdigest()[:16]
    return f"stem:{digest}"


def admit_queue_items(
    candidates: Sequence[QueueCandidate],
    closed_anchors: Iterable[str] = (),
    offline_workers: Iterable[str] = (),
    already_running_anchors: Iterable[str] = (),
    idle_online_workers: Sequence[str] = (),
) -> AdmissionDecision:
    """Single-pass deterministic queue gate matching ``QueueDedupGate.admitTasks``.

    - Drops items targeting ``closed_anchors`` (e.g., already-merged PRs).
    - Excludes items pinned to ``offline_workers`` and proposes round-robin
      reassignment onto ``idle_online_workers`` when available.
    - Enforces pairwise distinct canonical anchors across ``already_running_anchors``
      and all admitted items.
    """
    closed_set = {a.strip().lower() for a in closed_anchors if a.strip()}
    offline_set = {w.strip().lower() for w in offline_workers if w.strip()}
    seen_anchors = {a.strip().lower() for a in already_running_anchors if a.strip()}

    admitted: List[QueueCandidate] = []
    dropped_closed: List[Tuple[str, str]] = []
    rerouted_offline: List[Tuple[str, str, Optional[str]]] = []
    dropped_duplicate: List[Tuple[str, str]] = []
    anchor_map: Dict[str, str] = {}
    rr_idx = 0

    for item in candidates:
        anchor = extract_canonical_anchor(
            item.prompt,
            code_payload=item.code_payload,
            explicit_anchor=item.explicit_anchor,
        )
        anchor_map[item.item_id] = anchor
        worker_norm = item.worker.strip().lower()

        if anchor in closed_set:
            dropped_closed.append((item.item_id, anchor))
            continue

        if worker_norm in offline_set:
            replacement: Optional[str] = None
            if idle_online_workers:
                replacement = idle_online_workers[rr_idx % len(idle_online_workers)]
                rr_idx += 1
            rerouted_offline.append((item.item_id, item.worker, replacement))
            continue

        if anchor in seen_anchors:
            dropped_duplicate.append((item.item_id, anchor))
            continue

        seen_anchors.add(anchor)
        admitted.append(item)

    return AdmissionDecision(
        admitted=tuple(admitted),
        dropped_closed=tuple(dropped_closed),
        rerouted_offline=tuple(rerouted_offline),
        dropped_duplicate=tuple(dropped_duplicate),
        anchor_map=anchor_map,
    )


def build_similarity_kernel(items: Sequence[QueueCandidate]) -> List[List[float]]:
    """Construct symmetric cosine similarity matrix K with K_ii = 1 and K_ij in [0, 1]."""
    n = len(items)
    if n == 0:
        return []
    shingle_sets = [
        extract_feature_shingles(it.prompt, it.code_payload) for it in items
    ]
    kernel = [[0.0] * n for _ in range(n)]
    for i in range(n):
        kernel[i][i] = 1.0
        si = shingle_sets[i]
        for j in range(i + 1, n):
            sj = shingle_sets[j]
            if not si or not sj:
                sim = 0.0
            else:
                inter = len(si & sj)
                sim = inter / math.sqrt(len(si) * len(sj))
            kernel[i][j] = sim
            kernel[j][i] = sim
    return kernel


def _jacobi_eigenvalues_symmetric(matrix: Sequence[Sequence[float]], max_sweeps: int = 60) -> List[float]:
    """Pure-Python cyclic Jacobi eigensolver for real symmetric matrices."""
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [float(matrix[0][0])]
    a = [[float(matrix[r][c]) for c in range(n)] for r in range(n)]
    eps = 1e-12
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) > max_off:
                    max_off = abs(a[p][q])
        if max_off < eps:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < eps:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = a[k][p]
                        akq = a[k][q]
                        a[k][p] = c * akp - s * akq
                        a[p][k] = a[k][p]
                        a[k][q] = s * akp + c * akq
                        a[q][k] = a[k][q]
    return [a[i][i] for i in range(n)]


def vendi_score_matrix(kernel: Sequence[Sequence[float]]) -> float:
    """Compute exact Shannon-entropy Vendi Score exp(-sum_i p_i log p_i) where p_i = eig_i / tr(K)."""
    n = len(kernel)
    if n == 0:
        return 0.0
    if n == 1:
        return 1.0
    trace = sum(float(kernel[i][i]) for i in range(n))
    if trace <= 0.0:
        return 0.0
    eigs = _jacobi_eigenvalues_symmetric(kernel)
    entropy = 0.0
    for val in eigs:
        if val > 1e-12:
            p = val / trace
            entropy -= p * math.log(p)
    return math.exp(entropy)


def select_vendi_diverse_batch(
    items: Sequence[QueueCandidate],
    batch_size: int,
    incumbent_indices: Sequence[int] = (),
    priority_weight: float = 0.15,
    jitter: float = 1e-6,
) -> Tuple[List[int], float]:
    """Select up to ``batch_size`` indices via Schur-complement pivoted Cholesky.

    Conditions first on ``incumbent_indices`` (Incumbent-as-Ingredient), updating
    residual conditional variances ``d_j <- d_j - L_{j,r}^2`` so redundant template
    clones are suppressed while novel AST/topic directions are promoted.
    Returns ``(selected_indices, batch_vendi_score)``.
    """
    n = len(items)
    if batch_size <= 0 or n == 0:
        return [], 0.0
    target_k = min(batch_size, n)
    kernel = build_similarity_kernel(items)
    reg_k = [
        [kernel[r][c] + (jitter if r == c else 0.0) for c in range(n)]
        for r in range(n)
    ]

    factors: List[List[float]] = [[] for _ in range(n)]
    diag = [reg_k[i][i] for i in range(n)]
    chosen: List[int] = []
    chosen_set: Set[int] = set()

    def _pivot_step(piv: int) -> None:
        piv_prev = list(factors[piv])
        prev_rank = len(piv_prev)
        chosen.append(piv)
        chosen_set.add(piv)
        rad = math.sqrt(max(diag[piv], 1e-15))
        new_col: List[float] = [0.0] * n
        for j in range(n):
            if j == piv:
                l_jp = rad
            elif j in chosen_set:
                l_jp = 0.0
            else:
                dot = sum(factors[j][r] * piv_prev[r] for r in range(prev_rank))
                l_jp = (reg_k[j][piv] - dot) / rad
            new_col[j] = l_jp
        for j in range(n):
            l_jp = new_col[j]
            factors[j].append(l_jp)
            if j not in chosen_set:
                diag[j] = max(0.0, diag[j] - l_jp * l_jp)
        diag[piv] = 0.0

    for inc in incumbent_indices:
        if 0 <= inc < n and inc not in chosen_set and len(chosen) < target_k:
            _pivot_step(inc)

    while len(chosen) < target_k:
        best_idx = -1
        best_gain = -1.0
        for idx in range(n):
            if idx in chosen_set:
                continue
            prio_boost = 1.0 + priority_weight * max(0.0, float(items[idx].priority))
            gain = prio_boost * diag[idx]
            if gain > best_gain:
                best_gain = gain
                best_idx = idx
        if best_idx < 0:
            break
        _pivot_step(best_idx)

    sub_kernel = [[kernel[i][j] for j in chosen] for i in chosen]
    return chosen, vendi_score_matrix(sub_kernel)


def audit_ci_and_branches(
    runs: Sequence[Mapping[str, Any]],
    open_prs: Sequence[Mapping[str, Any]],
    total_branch_count: int,
    main_fix_timestamp_iso: str = "",
) -> Dict[str, Any]:
    """Summarize CI health, PR discipline, and pre-fix race failures."""
    main_runs = [r for r in runs if r.get("branch") == "main"]
    main_green = bool(main_runs) and all(r.get("conclusion") == "success" for r in main_runs)

    failed_runs = [r for r in runs if r.get("conclusion") == "failure"]
    pre_fix_race_ids: List[int] = []
    post_fix_failure_ids: List[int] = []
    for fr in failed_runs:
        run_id = int(fr.get("id", 0))
        created_at = str(fr.get("created_at", ""))
        if main_fix_timestamp_iso and created_at and created_at < main_fix_timestamp_iso:
            pre_fix_race_ids.append(run_id)
        else:
            post_fix_failure_ids.append(run_id)

    non_draft_open = [pr for pr in open_prs if not bool(pr.get("draft", False))]
    draft_open = [pr for pr in open_prs if bool(pr.get("draft", False))]
    unpruned_branches = max(0, int(total_branch_count) - 1)

    return {
        "total_runs_checked": len(runs),
        "success_count": sum(1 for r in runs if r.get("conclusion") == "success"),
        "failure_count": len(failed_runs),
        "main_green": main_green,
        "pre_fix_race_run_ids": pre_fix_race_ids,
        "post_fix_failure_run_ids": post_fix_failure_ids,
        "open_non_draft_pr_count": len(non_draft_open),
        "open_draft_pr_count": len(draft_open),
        "single_active_pr_compliant": len(non_draft_open) <= 1,
        "unpruned_feature_branches": unpruned_branches,
    }


if __name__ == "__main__":
    sample = [
        QueueCandidate("q1", "[FLEX-20261204-A] Audit PR #52 merge state", "slot_a"),
        QueueCandidate("q2", "[SAAT-20261204-B] EYLEM-21404 verify source links", "slot_offline"),
        QueueCandidate("q3", "[STRAT-11] IS-ALPHA-GATE-01 build AST gate", "slot_a", code_payload="def f(x):\n    return x + 1\n"),
        QueueCandidate("q4", "[FLEX-99] IS-ALPHA-GATE-01 duplicate wrapper", "slot_b", code_payload="def g(y):\n    return y + 1\n"),
        QueueCandidate("q5", "Verify cycle resolution on n=9 witness", "slot_b", code_payload="for u in range(9):\n    pass\n"),
    ]
    decision = admit_queue_items(
        sample,
        closed_anchors=["pr:52"],
        offline_workers=["slot_offline"],
        idle_online_workers=["slot_idle_1"],
    )
    idxs, vs = select_vendi_diverse_batch(decision.admitted, batch_size=2)
    print(f"Admitted={len(decision.admitted)} Selected={idxs} VendiScore={vs:.4f}")
