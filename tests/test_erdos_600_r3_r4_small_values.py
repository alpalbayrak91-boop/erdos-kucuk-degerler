from pathlib import Path
import sys

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from erdos_600_r3_r4_small_values import (
    EXACT_E_R3,
    EXACT_E_R4,
    EXACT_E_R5,
    EXACT_E_R6,
    WITNESS_EDGES_R3,
    WITNESS_EDGES_R4,
    WITNESS_EDGES_R5,
    WITNESS_EDGES_R6,
    double_counting_upper_bounds,
    verify_erdos600_witness,
)


def test_erdos600_r3_exact_3_to_12_and_surface_transitions() -> None:
    seq = [verify_erdos600_witness(n, WITNESS_EDGES_R3[n], r=3)["implied_e_lower_bound"] for n in range(3, 13)]
    assert seq == [4, 7, 9, 13, 16, 19, 22, 27, 31, 37]
    for n in range(3, 8):
        assert double_counting_upper_bounds(n, r=3)["best_e_ub"] == EXACT_E_R3[n]
    c10 = verify_erdos600_witness(10, WITNESS_EDGES_R3[10], r=3)
    assert c10["m"] == 26 > 3 * 10 - 6 and c10["book_histogram"] == {1: 4, 2: 22}
    c11 = verify_erdos600_witness(11, WITNESS_EDGES_R3[11], r=3)
    assert c11["m"] == 30 and c11["book_histogram"] == {2: 30} and c11["euler_characteristic"] == 1
    c12 = verify_erdos600_witness(12, WITNESS_EDGES_R3[12], r=3)
    assert c12["m"] == 36 > 3 * 12 - 3 and c12["book_histogram"] == {2: 36}
    assert c12["euler_characteristic"] == 0 and c12["degrees"] == [6] * 12


def test_erdos600_r4_exact_3_to_12_and_nonmonotone_gap() -> None:
    seq4 = [verify_erdos600_witness(n, WITNESS_EDGES_R4[n], r=4)["implied_e_lower_bound"] for n in range(3, 13)]
    assert seq4 == [4, 7, 11, 13, 17, 22, 28, 32, 37, 41]
    gaps = [EXACT_E_R4[n] - EXACT_E_R3[n] for n in range(4, 13)]
    assert gaps == [0, 2, 0, 1, 3, 6, 5, 6, 4]
    assert double_counting_upper_bounds(8, r=4)["best_e_ub"] == 22
    assert double_counting_upper_bounds(9, r=4)["best_e_ub"] == 28
    c10_r4 = verify_erdos600_witness(10, WITNESS_EDGES_R4[10], r=4)
    assert c10_r4["m"] == 31 and c10_r4["implied_e_lower_bound"] == 32
    c11_r4 = verify_erdos600_witness(11, WITNESS_EDGES_R4[11], r=4)
    assert c11_r4["m"] == 36 and c11_r4["implied_e_lower_bound"] == 37
    c12_r4 = verify_erdos600_witness(12, WITNESS_EDGES_R4[12], r=4)
    assert c12_r4["m"] == 40 and c12_r4["implied_e_lower_bound"] == 41


def test_erdos600_r5_exact_3_to_15_and_complement_duality() -> None:
    seq5 = [verify_erdos600_witness(n, WITNESS_EDGES_R5[n], r=5)["implied_e_lower_bound"] for n in range(3, 16)]
    assert seq5 == [4, 7, 11, 16, 19, 25, 29, 34, 41, 49, 54, 61, 67]
    for n in (3, 4, 5, 6, 8, 12):
        assert double_counting_upper_bounds(n, r=5)["best_e_ub"] == EXACT_E_R5[n]
    c8_r5 = verify_erdos600_witness(8, WITNESS_EDGES_R5[8], r=5)
    assert c8_r5["m"] == 24 and c8_r5["book_histogram"] == {4: 24}
    c12_r5 = verify_erdos600_witness(12, WITNESS_EDGES_R5[12], r=5)
    assert c12_r5["m"] == 48 and c12_r5["book_histogram"] == {4: 48}
    c14_r5 = verify_erdos600_witness(14, WITNESS_EDGES_R5[14], r=5)
    assert c14_r5["m"] == 60 and c14_r5["implied_e_lower_bound"] == 61
    c15_r5 = verify_erdos600_witness(15, WITNESS_EDGES_R5[15], r=5)
    assert c15_r5["m"] == 66 and c15_r5["implied_e_lower_bound"] == 67


def test_erdos600_r6_exact_3_to_15_and_turan_peaks() -> None:
    seq6 = [verify_erdos600_witness(n, WITNESS_EDGES_R6[n], r=6)["implied_e_lower_bound"] for n in range(3, 16)]
    assert seq6 == [4, 7, 11, 16, 22, 25, 31, 37, 43, 49, 57, 66, 76]
    for n in (3, 4, 5, 6, 7, 15):
        assert double_counting_upper_bounds(n, r=6)["best_e_ub"] == EXACT_E_R6[n]
    c12_r6 = verify_erdos600_witness(12, WITNESS_EDGES_R6[12], r=6)
    assert c12_r6["m"] == 48 and EXACT_E_R6[12] == EXACT_E_R5[12] == 49
    c15_r6 = verify_erdos600_witness(15, WITNESS_EDGES_R6[15], r=6)
    assert c15_r6["m"] == 75 and c15_r6["book_histogram"] == {5: 75} and c15_r6["degrees"] == [10] * 15


def test_invalid_inputs_and_zero_chr36() -> None:
    for bad_n, bad_edges in [
        (4, [(0, 1), (0, 2), (1, 2), (2, 3)]),
        (5, [(i, j) for i in range(5) for j in range(i + 1, 5)]),
        (3, [(True, 1), (1, 2), (0, 2)]),
    ]:
        ok = False
        try:
            verify_erdos600_witness(bad_n, bad_edges, r=3)
        except ValueError:
            ok = True
        assert ok
    for p in (ROOT_DIR / "erdos_600_r3_r4_small_values.py", Path(__file__).resolve()):
        assert chr(36) not in p.read_text(encoding="utf-8")
