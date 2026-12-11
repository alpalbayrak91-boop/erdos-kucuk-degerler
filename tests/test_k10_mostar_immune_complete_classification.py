from pathlib import Path

from tools.k10_mostar_immune_complete_classification import (
    build_diam4_tree,
    delta_a,
    delta_b,
    delta_c,
    delta_d,
    delta_e,
    mb_immune_breakdown_ge21,
    mb_immune_exact,
    mostar_index_bfs,
)
from tools.k10_mostar_immune_diam5_uniqueness import count_mb_immune_fast


def test_diam4_five_chord_formulas_match_bfs():
    for br in [(3, 2), (4, 3, 2), (5, 4, 3, 1), (4, 4, 4, 4), (5, 3, 2, 2, 1)]:
        n, edges, us, ls = build_diam4_tree(br)
        m0 = mostar_index_bfs(n, edges)
        for i, bi in enumerate(br):
            if bi >= 2:
                assert mostar_index_bfs(n, edges + [(0, ls[i][0])]) - m0 == delta_a(n, bi)
            if bi >= 3:
                assert mostar_index_bfs(n, edges + [(ls[i][0], ls[i][1])]) - m0 == delta_c(n)
        for i in range(len(br)):
            for j in range(len(br)):
                if i == j:
                    continue
                if i < j:
                    assert mostar_index_bfs(n, edges + [(us[i], us[j])]) - m0 == delta_b(n, br[i], br[j])
                if br[i] >= 2:
                    assert mostar_index_bfs(n, edges + [(ls[i][0], us[j])]) - m0 == delta_d(n, br[i], br[j])
                if i < j and br[i] >= 2 and br[j] >= 2:
                    assert mostar_index_bfs(n, edges + [(ls[i][0], ls[j][0])]) - m0 == delta_e(n, br[i], br[j])


def test_exact_parity_n3_to_n36():
    for n in range(3, 37):
        fast_tot = count_mb_immune_fast(n)["total"]
        assert mb_immune_exact(n) == fast_tot


def test_o1_quasipolynomial_and_recurrence_n21_to_n500():
    for n in range(21, 501):
        bd = mb_immune_breakdown_ge21(n)
        assert mb_immune_exact(n) == bd["total"]
        assert mb_immune_exact(n + 60) - mb_immune_exact(n) == n + 41


def test_no_dollar_sign_in_deliverables():
    repo = Path(__file__).resolve().parents[1]
    for rel in [
        "formal/Konu10MostarDiam4Classification.lean",
        "tools/k10_mostar_immune_complete_classification.py",
        "tests/test_k10_mostar_immune_complete_classification.py",
    ]:
        txt = (repo / rel).read_text(encoding="utf-8")
        assert chr(36) not in txt, f"Forbidden dollar sign in {rel}"
