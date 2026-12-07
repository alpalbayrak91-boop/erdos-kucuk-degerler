"""Deterministic tests for SPEX(n, C_4) vs EX(n, C_4) p-spectral crossover p*(q) -> 2+."""
from tools.konu12_c4_pspectral_crossover_2026 import (
    find_crossover_p_star,
    lambda_p_friendship,
    lambda_p_graph,
    build_er_q_prime,
)


def test_q2_tie_and_friendship_dominance() -> None:
    res = find_crossover_p_star(2)
    assert res["n"] == 7
    assert res["edges_er"] == 9
    assert res["edges_f"] == 9
    assert res["c4_free"] is True
    assert res["p_star"] is None
    _, _, adj = build_er_q_prime(2)
    for p in (2.0, 3.0, 5.0, 10.0):
        assert lambda_p_friendship(7, p) > lambda_p_graph(adj, p)


def test_q3_to_q11_c4_free_exact_degrees_and_monotone_p_star() -> None:
    p_stars = []
    for q in (3, 5, 7, 11):
        res = find_crossover_p_star(q)
        assert res["c4_free"] is True
        assert res["deg_q_count"] == q + 1
        assert res["deg_q1_count"] == q * q
        assert abs(res["lambda2_f"] - (q + 1)) < 1e-6
        assert res["lambda2_f"] > res["lambda2_er"]
        assert res["p_star"] is not None and res["p_star"] > 2.0
        p_stars.append(res["p_star"])
    # Strictly decreasing toward critical exponent p_c = 2
    assert p_stars[0] > p_stars[1] > p_stars[2] > p_stars[3] > 2.0
    assert p_stars[3] < 2.01


def test_q5_and_q7_spectral_gap_near_inv_q_plus_1() -> None:
    for q in (5, 7):
        res = find_crossover_p_star(q)
        assert abs(res["gap_lambda2"] - res["inv_q_plus_1"]) < 1e-3
