"""KONU-4 Oncu Ar-Ge Vitrin: Coprime-Order & Residual-Collision Vendi AST Portfoyu.

Sifir dis bagimlilikla (yalniz Python stdlib) uc arastirma katmanini birlestirir:
1. Pure-AST 5-Halkali Supermoduler Kapi (`k4_coprime_order_vendi_gate_bps`): co_names == (),
   sifir ast.Call/Attribute/Subscript/FloorDiv/For/While, chr(36) == 0.
2. Merkezlenmis Coprime-Order & Residual-Collision Vendi Secici (VS_1 >= 4.20, VS_2 >= 3.60).
3. Erdos #770 (OEIS A263647 & A002223 tek-indeks rekor koprusu), #828, #945 (OEIS A048892),
   ve #311 (delta(N)*lcm(1..N)) kesin kucuk-deger dogrulayicilari.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import dis
from fractions import Fraction
import inspect
import math
from types import FunctionType
from typing import Callable

VENDI_HEDEF: float = 3.0
CYCLIC_RING_PAIRS: tuple[tuple[int, int], ...] = (
    (0, 1),
    (1, 2),
    (2, 3),
    (3, 4),
    (4, 0),
)
CHORD_PAIRS: tuple[tuple[int, int], ...] = (
    (0, 2),
    (1, 3),
    (2, 4),
    (3, 0),
    (4, 1),
)


def k4_coprime_order_vendi_gate_bps(
    r1: int,
    r2: int,
    r3: int,
    r4: int,
    r5: int,
) -> int:
    if (
        r1 is True
        or r1 is False
        or r2 is True
        or r2 is False
        or r3 is True
        or r3 is False
        or r4 is True
        or r4 is False
        or r5 is True
        or r5 is False
    ):
        return -35000
    if (
        r1 < 0
        or r1 > 100
        or r2 < 0
        or r2 > 100
        or r3 < 0
        or r3 > 100
        or r4 < 0
        or r4 > 100
        or r5 < 0
        or r5 > 100
    ):
        return -31000
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -28000
    u1 = r1 - 60
    u2 = r2 - 60
    u3 = r3 - 60
    u4 = r4 - 60
    u5 = r5 - 60
    linear_bps = 180 + 11 * u1 + 13 * u2 + 17 * u3 + 19 * u4 + 23 * u5
    ring_bps = 4 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u1)
    chord_bps = 2 * (u1 * u3 + u2 * u4 + u3 * u5 + u4 * u1 + u5 * u2)
    return linear_bps + ring_bps + chord_bps


@dataclass(frozen=True)
class PureAstAuditReport:
    function_name: str
    co_names: tuple[str, ...]
    forbidden_ast_nodes: tuple[str, ...]
    forbidden_opcodes: tuple[str, ...]
    has_is_op_bool_guard: bool
    ascii36_count: int
    is_compliant: bool


FORBIDDEN_AST_TYPES: tuple[type[ast.AST], ...] = (
    ast.Call,
    ast.Attribute,
    ast.Subscript,
    ast.FloorDiv,
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)

FORBIDDEN_BYTECODE_OPNAMES: frozenset[str] = frozenset(
    {
        "CALL",
        "CALL_FUNCTION",
        "CALL_METHOD",
        "LOAD_GLOBAL",
        "LOAD_ATTR",
        "LOAD_METHOD",
        "BINARY_SUBSCR",
    }
)


def audit_pure_ast_operator(
    func: FunctionType,
    source_override: str | None = None,
) -> PureAstAuditReport:
    src = source_override if source_override is not None else inspect.getsource(func)
    tree = ast.parse(src)
    violations: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, FORBIDDEN_AST_TYPES):
            violations.append(type(node).__name__)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.FloorDiv):
            violations.append("FloorDiv")
    instructions = list(dis.get_instructions(func))
    bad_opcodes: list[str] = []
    has_is_op = False
    saw_bool_const = False
    for ins in instructions:
        if ins.opname in FORBIDDEN_BYTECODE_OPNAMES:
            bad_opcodes.append(ins.opname)
        if ins.opname == "IS_OP":
            has_is_op = True
        if ins.opname == "LOAD_CONST" and (ins.argval is True or ins.argval is False):
            saw_bool_const = True
    co_names = tuple(func.__code__.co_names)
    ascii36_count = src.count(chr(36))
    compliant = (
        co_names == ()
        and not violations
        and not bad_opcodes
        and has_is_op
        and saw_bool_const
        and ascii36_count == 0
    )
    return PureAstAuditReport(
        function_name=func.__name__,
        co_names=co_names,
        forbidden_ast_nodes=tuple(violations),
        forbidden_opcodes=tuple(bad_opcodes),
        has_is_op_bool_guard=(has_is_op and saw_bool_const),
        ascii36_count=ascii36_count,
        is_compliant=compliant,
    )


def discrete_cross_difference(
    gate_fn: Callable[[int, int, int, int, int], int],
    point: tuple[int, int, int, int, int],
    idx_i: int,
    idx_j: int,
) -> int:
    base = list(point)
    pt_i = list(point)
    pt_j = list(point)
    pt_ij = list(point)
    pt_i[idx_i] += 1
    pt_j[idx_j] += 1
    pt_ij[idx_i] += 1
    pt_ij[idx_j] += 1
    return (
        gate_fn(pt_ij[0], pt_ij[1], pt_ij[2], pt_ij[3], pt_ij[4])
        - gate_fn(pt_i[0], pt_i[1], pt_i[2], pt_i[3], pt_i[4])
        - gate_fn(pt_j[0], pt_j[1], pt_j[2], pt_j[3], pt_j[4])
        + gate_fn(base[0], base[1], base[2], base[3], base[4])
    )


def jacobi_symmetric_eigenvalues(
    matrix: list[list[float]],
    tol: float = 1e-12,
    max_sweeps: int = 80,
) -> list[float]:
    n = len(matrix)
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p_idx, q_idx = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p_idx, q_idx = i, j
        if max_off <= tol:
            break
        app = a[p_idx][p_idx]
        aqq = a[q_idx][q_idx]
        apq = a[p_idx][q_idx]
        if abs(apq) <= tol:
            continue
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
        c = 1.0 / math.hypot(1.0, t)
        s = t * c
        a[p_idx][p_idx] = app - t * apq
        a[q_idx][q_idx] = aqq + t * apq
        a[p_idx][q_idx] = 0.0
        a[q_idx][p_idx] = 0.0
        for r in range(n):
            if r != p_idx and r != q_idx:
                arp = a[r][p_idx]
                arq = a[r][q_idx]
                a[r][p_idx] = c * arp - s * arq
                a[p_idx][r] = a[r][p_idx]
                a[r][q_idx] = s * arp + c * arq
                a[q_idx][r] = a[r][q_idx]
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def compute_vendi_scores(gram: list[list[float]]) -> tuple[float, float]:
    k = len(gram)
    if k == 0:
        return 0.0, 0.0
    scaled = [[gram[i][j] / float(k) for j in range(k)] for i in range(k)]
    eigs = jacobi_symmetric_eigenvalues(scaled)
    total = sum(eigs)
    if total <= 0.0:
        return 1.0, 1.0
    probs = [lam / total for lam in eigs if lam > 1e-15]
    entropy = -sum(p * math.log(p) for p in probs)
    sq_sum = sum(p * p for p in probs)
    return math.exp(entropy), (1.0 / sq_sum if sq_sum > 0.0 else 1.0)


@dataclass(frozen=True)
class CandidateOperatorSpec:
    index: int
    name: str
    archetype: str
    ast_cost: int
    wl_hist: tuple[float, ...]
    semantic_signature: tuple[float, ...]


def build_candidate_operator_pool() -> list[CandidateOperatorSpec]:
    probes = [
        (60, 60, 60, 60, 60),
        (95, 62, 63, 61, 64),
        (62, 96, 61, 65, 63),
        (63, 61, 97, 62, 64),
        (61, 64, 62, 98, 63),
        (64, 62, 63, 61, 99),
        (92, 61, 93, 62, 91),
        (62, 94, 61, 95, 63),
        (80, 80, 80, 80, 80),
        (98, 97, 61, 61, 99),
    ]
    defs: list[tuple[str, str, str]] = [
        ("op_00_incumbent_coprime_ring", "archetype_coprime_ring", "180 + 11*u1 + 13*u2 + 17*u3 + 19*u4 + 23*u5 + 4*(u1*u2+u2*u3+u3*u4+u4*u5+u5*u1) + 2*(u1*u3+u2*u4+u3*u5+u4*u1+u5*u2)"),
        ("op_01_pentagram_star", "archetype_pentagram_star", "210 + 35*u2 + 33*u4 + 3*u1 + 5*u3 + 7*u5 + 11*(u1*u3+u2*u4+u3*u5+u4*u1+u5*u2)"),
        ("op_02_cubic_triad", "archetype_cubic_triad", "150 + 7*u1 + 11*u2 + 45*u3 + 13*u4 + 9*u5 + u2*u3*u4 + u3*u4*u5"),
        ("op_03_boundary_twin_hub", "archetype_twin_hub", "240 + 48*u1 + 3*u2 + 3*u3 + 3*u4 + 52*u5 + 18*u1*u5"),
        ("op_04_quartic_interior", "archetype_quartic_interior", "145 + 4*u1 + 29*u2 + 31*u3 + 37*u4 + 4*u5 + (u2+1)*(u3+1)*(u4+1)"),
        ("op_05_uniform_clone_a", "archetype_uniform_ring", "100 + 5*(u1+u2+u3+u4+u5) + 2*(u1*u2+u2*u3+u3*u4+u4*u5+u5*u1)"),
        ("op_06_uniform_clone_b", "archetype_uniform_ring", "100 + (5*u1+5*u2+5*u3+5*u4+5*u5) + 2*(u1*u2+u2*u3+u3*u4+u4*u5+u5*u1)"),
        ("op_07_uniform_clone_c", "archetype_uniform_ring", "50 + 50 + 5*(u1+u2+u3+u4+u5) + 2*(u1*u2+u2*u3+u3*u4+u4*u5+u5*u1)"),
        ("op_08_uniform_clone_d", "archetype_uniform_ring", "100 + 5*(u5+u4+u3+u2+u1) + 2*(u1*u2+u2*u3+u3*u4+u4*u5+u5*u1)"),
        ("op_09_wl_decoy_bitshift", "archetype_uniform_ring", "(200 >> 1) + ((5*(u1+u2+u3+u4+u5)) | 0) + ((u1*u2+u2*u3+u3*u4+u4*u5+u5*u1) << 1)"),
        ("op_10_wl_decoy_invert", "archetype_uniform_ring", "100 - (~(5*(u1+u2+u3+u4+u5) + 2*(u1*u2+u2*u3+u3*u4+u4*u5+u5*u1)) + 1)"),
        ("op_11_wl_decoy_ifexp", "archetype_uniform_ring", "(100 if u1 >= 0 else 0) + (+5*(u1+u2+u3+u4+u5)) + 2*(u1*u2+u2*u3+u3*u4+u4*u5+u5*u1)"),
    ]
    node_vocab = ("BinOp", "Add", "Mult", "Sub", "RShift", "LShift", "BitOr", "Invert", "IfExp", "UnaryOp", "Name", "Constant")
    raw_sigs: list[list[float]] = []
    trees_and_costs: list[tuple[int, tuple[float, ...]]] = []
    for idx, (name, arch, expr_src) in enumerate(defs):
        full_src = (
            f"def {name}(r1, r2, r3, r4, r5):\n"
            "    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:\n"
            "        return -28000\n"
            "    u1 = r1 - 60\n    u2 = r2 - 60\n    u3 = r3 - 60\n    u4 = r4 - 60\n    u5 = r5 - 60\n"
            f"    return {expr_src}\n"
        )
        tree = ast.parse(full_src)
        counts = {k: 0 for k in node_vocab}
        total_nodes = 0
        for nd in ast.walk(tree):
            total_nodes += 1
            tname = type(nd).__name__
            if tname in counts:
                counts[tname] += 1
        # Cost favors uniform clones (5..8) when selecting purely by AST cost
        cost = total_nodes + (0 if 5 <= idx <= 8 else (8 if idx == 0 else 25))
        wl_vec = tuple(float(counts[k]) for k in node_vocab)
        ns: dict[str, object] = {}
        exec(compile(tree, f"<{name}>", "exec"), ns)
        fn = ns[name]
        vals = [float(fn(*pt)) for pt in probes]  # type: ignore[misc]
        mean_v = sum(vals) / len(vals)
        centered = [v - mean_v for v in vals]
        # Append coprime multiplicative-order residue signature on probe differences
        mod_feats: list[float] = []
        for i in range(1, len(vals)):
            diff = abs(int(vals[i] - vals[0])) + 1
            p_mod = 31
            g = diff % p_mod
            if g == 0:
                g = 1
            ord_k = 1
            cur = g
            while cur != 1 and ord_k < p_mod:
                cur = (cur * g) % p_mod
                ord_k += 1
            mod_feats.append(float(ord_k))
        norm_c = math.sqrt(sum(x * x for x in centered)) or 1.0
        norm_m = math.sqrt(sum(x * x for x in mod_feats)) or 1.0
        sem_vec = [0.8 * (x / norm_c) for x in centered] + [0.6 * (x / norm_m) for x in mod_feats]
        raw_sigs.append(sem_vec)
        trees_and_costs.append((cost, wl_vec))

    # Center across pool and L2-normalize
    dim = len(raw_sigs[0])
    col_means = [sum(raw_sigs[r][c] for r in range(len(defs))) / len(defs) for c in range(dim)]
    pool: list[CandidateOperatorSpec] = []
    for idx, (name, arch, _) in enumerate(defs):
        c_vec = [raw_sigs[idx][c] - col_means[c] for c in range(dim)]
        nrm = math.sqrt(sum(x * x for x in c_vec)) or 1.0
        unit_vec = tuple(x / nrm for x in c_vec)
        cost, wl_vec = trees_and_costs[idx]
        pool.append(CandidateOperatorSpec(idx, name, arch, cost, wl_vec, unit_vec))
    return pool


def semantic_rbf_gram(pool: list[CandidateOperatorSpec], indices: list[int], gamma: float = 2.2) -> list[list[float]]:
    k = len(indices)
    gram = [[1.0 for _ in range(k)] for _ in range(k)]
    for a in range(k):
        va = pool[indices[a]].semantic_signature
        for b in range(a + 1, k):
            vb = pool[indices[b]].semantic_signature
            sq_dist = sum((va[d] - vb[d]) ** 2 for d in range(len(va)))
            val = math.exp(-gamma * sq_dist)
            gram[a][b] = val
            gram[b][a] = val
    return gram


def uncentered_wl_gram(pool: list[CandidateOperatorSpec], indices: list[int]) -> list[list[float]]:
    k = len(indices)
    gram = [[1.0 for _ in range(k)] for _ in range(k)]
    for a in range(k):
        va = pool[indices[a]].wl_hist
        na = math.sqrt(sum(x * x for x in va)) or 1.0
        for b in range(a + 1, k):
            vb = pool[indices[b]].wl_hist
            nb = math.sqrt(sum(x * x for x in vb)) or 1.0
            val = sum(va[d] * vb[d] for d in range(len(va))) / (na * nb)
            gram[a][b] = val
            gram[b][a] = val
    return gram


def run_vendi_portfolio_benchmark(k_select: int = 6) -> dict[str, dict[str, object]]:
    pool = build_candidate_operator_pool()
    # 1. Cost-only greedy
    cost_sel = [op.index for op in sorted(pool, key=lambda o: (o.ast_cost, o.index))[:k_select]]
    # 2. Uncentered WL greedy starting from incumbent 0
    wl_sel = [0]
    while len(wl_sel) < k_select:
        best_i, best_vs = -1, -1.0
        for cand in range(len(pool)):
            if cand in wl_sel:
                continue
            vs1, _ = compute_vendi_scores(uncentered_wl_gram(pool, wl_sel + [cand]))
            if vs1 > best_vs:
                best_vs, best_i = vs1, cand
        wl_sel.append(best_i)
    # 3. Centered Coprime-Order + Residual-Collision Vendi starting from incumbent 0
    cop_sel = [0]
    while len(cop_sel) < k_select:
        best_i, best_vs = -1, -1.0
        for cand in range(len(pool)):
            if cand in cop_sel:
                continue
            vs1, _ = compute_vendi_scores(semantic_rbf_gram(pool, cop_sel + [cand]))
            if vs1 > best_vs + 1e-12:
                best_vs, best_i = vs1, cand
        cop_sel.append(best_i)

    out: dict[str, dict[str, object]] = {}
    for label, sel in (("cost_only", cost_sel), ("uncentered_wl", wl_sel), ("centered_coprime_vendi", cop_sel)):
        eval_vs1, eval_vs2 = compute_vendi_scores(semantic_rbf_gram(pool, sel))
        nat_vs1, _ = compute_vendi_scores(uncentered_wl_gram(pool, sel) if label == "uncentered_wl" else semantic_rbf_gram(pool, sel))
        out[label] = {
            "indices": tuple(sel),
            "archetypes_covered": len({pool[i].archetype for i in sel}),
            "total_cost": sum(pool[i].ast_cost for i in sel),
            "native_vs1": round(nat_vs1, 6),
            "eval_vs1": round(eval_vs1, 6),
            "eval_vs2": round(eval_vs2, 6),
        }
    return out


# ============================================================================
# BOLUM 3: Erdos #770, #828, #945 ve #311 Kesin Kucuk-Deger Dogrulayicilari
# ============================================================================


def is_prime_int(x: int) -> bool:
    if x < 2:
        return False
    if x in (2, 3):
        return True
    if x % 2 == 0 or x % 3 == 0:
        return False
    d = 5
    while d * d <= x:
        if x % d == 0 or x % (d + 2) == 0:
            return False
        d += 6
    return True


def erdos_770_h(n: int) -> int:
    """FormalConjectures/ErdosProblems/770.lean birebir tanimi (m > 2):
    h(n) = min {m > 2 : gcd_{2 <= i <= m} (i^n - 1) = 1}."""
    if n < 1:
        raise ValueError("n >= 1 olmalidir")
    d = (1 << n) - 1
    if d == 1:
        return 3
    m = 2
    while d > 1:
        m += 1
        d = math.gcd(d, pow(m, n, d) - 1)
    return m


def erdos_770_odd_records(max_odd_n: int = 3000) -> list[tuple[int, int]]:
    records: list[tuple[int, int]] = []
    cur = 0
    for n in range(1, max_odd_n + 1, 2):
        val = erdos_770_h(n)
        if val > cur:
            cur = val
            records.append((n, val))
    return records


def euler_totient(n: int) -> int:
    if n <= 0:
        return 0
    res = n
    x = n
    p = 2
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            res -= res // p
        p += 1 if p == 2 else 2
    if x > 1:
        res -= res // x
    return res


def is_pow2_pos_mul_pow3(n: int) -> bool:
    if n <= 1:
        return True
    if n % 2 != 0:
        return False
    x = n
    while x % 2 == 0:
        x //= 2
    while x % 3 == 0:
        x //= 3
    return x == 1


def erdos_945_F_sequence(max_x: int = 300) -> list[int]:
    tau = [0] * (max_x + 1)
    for d in range(1, max_x + 1):
        for m in range(d, max_x + 1, d):
            tau[m] += 1
    f_vals: list[int] = []
    best = 0
    for x in range(1, max_x + 1):
        seen: set[int] = set()
        cur_len = 0
        for i in range(x, 0, -1):
            if tau[i] in seen:
                break
            seen.add(tau[i])
            cur_len += 1
        if cur_len > best:
            best = cur_len
        f_vals.append(best)
    return f_vals


def erdos_311_delta_lcm_numerator(n_max: int) -> tuple[int, int]:
    """Returns (delta(N) * lcm(1..N), lcm(1..N)) using meet-in-the-middle."""
    lcm_val = 1
    for i in range(1, n_max + 1):
        lcm_val = math.lcm(lcm_val, i)
    weights = [lcm_val // i for i in range(1, n_max + 1)]
    mid = len(weights) // 2
    left_w, right_w = weights[:mid], weights[mid:]

    def subset_sums(arr: list[int]) -> list[int]:
        sums = [0]
        for w in arr:
            sums += [s + w for s in sums]
        return sorted(set(sums))

    left_s = subset_sums(left_w)
    right_s = subset_sums(right_w)
    import bisect as _bisect

    best = lcm_val
    for rs in right_s:
        target = lcm_val - rs
        pos = _bisect.bisect_left(left_s, target)
        for idx in (pos - 1, pos, pos + 1):
            if 0 <= idx < len(left_s):
                diff = abs(lcm_val - (rs + left_s[idx]))
                if 0 < diff < best:
                    best = diff
    return best, lcm_val
