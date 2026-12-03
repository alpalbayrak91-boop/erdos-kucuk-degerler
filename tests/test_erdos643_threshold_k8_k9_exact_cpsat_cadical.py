from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.erdos643_threshold_k8_k9_exact_cpsat_cadical import (
    is_gen_c4_free,
    solve_n13_k9_all_orbits,
    solve_threshold_case,
    star_plus_matching,
)


def test_star_plus_matching_values() -> None:
    assert star_plus_matching(13) == 70
    assert star_plus_matching(14) == 82


def test_threshold_n13_k8_all_five_transversals_exact() -> None:
    for r in range(5):
        res = solve_threshold_case(13, r)
        assert res["k"] == 8
        assert res["d0"] == 58
        assert res["active_count"] == 58
        assert res["W_only"] is True
        assert res["all_W_intersections_blocked"] is True
        assert res["opt_b"] == 4
        assert res["opt_T"] == 62
        assert res["deficit"] == 8
        assert res["cadical_b_plus_1_unsat"] is True
        assert res["full_c4_free"] is True


def test_threshold_n14_k9_all_five_transversals_exact() -> None:
    for r in range(5):
        res = solve_threshold_case(14, r)
        assert res["k"] == 9
        assert res["d0"] == 69
        assert res["active_count"] == 86
        assert res["W_only"] is True
        assert res["all_W_intersections_blocked"] is True
        assert res["opt_b"] == 5
        assert res["opt_T"] == 74
        assert res["deficit"] == 8
        assert res["cadical_b_plus_1_unsat"] is True
        assert res["full_c4_free"] is True


def test_threshold_progression_n7_to_n12() -> None:
    for n in range(7, 13):
        for r in range((n - 5) // 2 + 1):
            res = solve_threshold_case(n, r)
            assert res["W_only"] is True
            assert res["all_W_intersections_blocked"] is True
            assert res["opt_b"] == 2 + (n - 5) // 3
            assert res["cadical_b_plus_1_unsat"] is True
            assert res["full_c4_free"] is True


def test_n13_k9_all_50_orbits_exact_closure() -> None:
    res = solve_n13_k9_all_orbits()
    assert res["orbits_tested"] == 50
    assert res["total_pairs_covered"] == 290
    assert res["max_b"] == 6
    assert res["max_T"] == 63
    assert res["deficit"] == 7
    assert res["all_cadical_unsat"] is True
    bw = res["best_witness"]
    assert bw["opt_b"] == 6
    assert bw["opt_T"] == 63
    assert bw["full_c4_free"] is True


def test_c4_free_rejects_pasch_collision() -> None:
    pasch = [(1, 2, 3), (1, 2, 4), (5, 6, 3), (5, 6, 4)]
    assert not is_gen_c4_free(7, pasch)
