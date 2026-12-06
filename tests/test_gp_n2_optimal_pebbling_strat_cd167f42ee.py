"""Unit tests for GP(n, 2) optimal pebbling CP-SAT, MILP, LP export, and DRAT proofs."""

from pathlib import Path
import sys

_HERE = Path(__file__).resolve().parent
for _cand in [_HERE, _HERE.parent / "tools"]:
    if _cand.exists() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

from oeis_precheck_gp_n2 import build_oeis_queries
from solve_gp_n2_optimal_pebbling_cpsat_milp import (
    all_pairs_dist,
    build_gp_n2_adj,
    export_gp_n2_lp,
    solve_optimal_pebbling_cpsat,
    solve_optimal_pebbling_milp,
    solve_optimal_pebbling_sat_drat,
    verify_pebbling_witness,
)


def test_gp_n2_cubic_structure_and_diameters():
    expected_diam = {5: 2, 6: 4, 7: 3, 8: 4, 9: 4, 10: 5, 11: 5}
    for n, d_exp in expected_diam.items():
        adj = build_gp_n2_adj(n)
        assert len(adj) == 2 * n
        for u in range(2 * n):
            assert len(adj[u]) == 3
            for v in adj[u]:
                assert u in adj[v]
        dists = all_pairs_dist(adj)
        diam = max(max(row) for row in dists)
        assert diam == d_exp


def test_petersen_gp5_2_exact_is_4_not_5(tmp_path: Path):
    """Corrects dorg5525 draft bug: unrestricted pi*(GP(5,2)) = 4 (whereas 2-restricted pi*_2 = 5)."""
    res_unsat_cpsat = solve_optimal_pebbling_cpsat(5, target_k=3, time_limit=10.0)
    assert res_unsat_cpsat["status"] == "UNSAT"

    res_unsat_milp = solve_optimal_pebbling_milp(5, target_k=3, time_limit=10.0)
    assert res_unsat_milp["status"] == "UNSAT"

    drat_file = tmp_path / "gp_5_2_k3.drat"
    res_drat = solve_optimal_pebbling_sat_drat(5, k=3, drat_path=drat_file)
    assert res_drat["status"] == "UNSAT"
    assert res_drat["drat_steps"] > 0
    assert drat_file.exists() and drat_file.stat().st_size > 0

    res_sat = solve_optimal_pebbling_cpsat(5, target_k=4, time_limit=10.0)
    assert res_sat["status"] == "SAT"
    assert res_sat["opt_k"] == 4
    chk = verify_pebbling_witness(5, {0: 4})
    assert chk["valid"] is True


def test_gp6_and_gp7_exact_cpsat_and_witnesses():
    for n, k_exact, witness in [
        (6, 6, {0: 2, 2: 2, 3: 1, 4: 1}),
        (7, 6, {7: 4, 10: 1, 11: 1}),
    ]:
        res_u = solve_optimal_pebbling_cpsat(n, target_k=k_exact - 1, time_limit=15.0)
        assert res_u["status"] == "UNSAT"
        chk = verify_pebbling_witness(n, witness)
        assert chk["valid"] is True
        assert chk["total_pebbles"] == k_exact


def test_gp8_k6_k7_unsat_and_k8_witness():
    res_u6 = solve_optimal_pebbling_cpsat(8, target_k=6, time_limit=15.0)
    assert res_u6["status"] == "UNSAT"
    res_u7 = solve_optimal_pebbling_cpsat(8, target_k=7, time_limit=25.0)
    assert res_u7["status"] == "UNSAT"
    chk = verify_pebbling_witness(8, {2: 4, 7: 4})
    assert chk["valid"] is True
    assert chk["total_pebbles"] == 8


def test_gp9_gp10_gp11_verified_witnesses():
    for n, k_ub, witness in [
        (9, 8, {1: 4, 5: 4}),
        (10, 8, {0: 4, 5: 4}),
        (11, 10, {0: 4, 5: 4, 19: 2}),
    ]:
        chk = verify_pebbling_witness(n, witness)
        assert chk["valid"] is True
        assert chk["total_pebbles"] == k_ub


def test_lp_export_and_oeis_query_builder(tmp_path: Path):
    lp_file = export_gp_n2_lp(8, 7, tmp_path / "gp_8_2_k7.lp")
    txt = lp_file.read_text(encoding="utf-8")
    assert "Minimize" in txt
    assert "weight_0:" in txt
    assert "flow_0_0:" in txt
    assert "End" in txt

    queries = build_oeis_queries([4, 6, 6, 8, 8, 8])
    kinds = {q["kind"] for q in queries}
    assert "exact_offset_n5" in kinds
    assert "shifted_offset_n6" in kinds
    assert "keyword_pebbling_number" in kinds
