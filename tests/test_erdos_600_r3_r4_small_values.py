from pathlib import Path
import sys
import unittest

ROOT_DIR = Path(__file__).resolve().parent.parent
if str(ROOT_DIR) not in sys.path:
    sys.path.insert(0, str(ROOT_DIR))

from erdos_600_r3_r4_small_values import (
    EXACT_E_R3,
    EXACT_E_R4,
    EXACT_E_R5,
    EXACT_E_R6,
    EXACT_E_R7,
    EXACT_E_R8,
    EXACT_E_R9,
    WITNESS_EDGES_R3,
    WITNESS_EDGES_R4,
    WITNESS_EDGES_R5,
    WITNESS_EDGES_R6,
    WITNESS_EDGES_R7,
    WITNESS_EDGES_R8,
    WITNESS_EDGES_R9,
    closed_neighborhood_partition_upper_bound,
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


def test_erdos600_r4_exact_3_to_13_and_cubic_join_law() -> None:
    seq4 = [verify_erdos600_witness(n, WITNESS_EDGES_R4[n], r=4)["implied_e_lower_bound"] for n in range(3, 14)]
    assert seq4 == [4, 7, 11, 13, 17, 22, 28, 32, 37, 41, 46]
    gaps = [EXACT_E_R4[n] - EXACT_E_R3[n] for n in range(4, 13)]
    assert gaps == [0, 2, 0, 1, 3, 6, 5, 6, 4]
    for n in range(10, 14):
        assert EXACT_E_R4[n] - 1 == (9 * (n - 3)) // 2
    c13_r4 = verify_erdos600_witness(13, WITNESS_EDGES_R4[13], r=4)
    assert c13_r4["m"] == 45 and c13_r4["book_histogram"] == {3: 45}


def test_erdos600_r5_exact_3_to_15_and_complement_duality() -> None:
    seq5 = [verify_erdos600_witness(n, WITNESS_EDGES_R5[n], r=5)["implied_e_lower_bound"] for n in range(3, 16)]
    assert seq5 == [4, 7, 11, 16, 19, 25, 29, 34, 41, 49, 54, 61, 67]
    for n in (3, 4, 5, 6, 8, 12):
        assert double_counting_upper_bounds(n, r=5)["best_e_ub"] == EXACT_E_R5[n]
    c12_r5 = verify_erdos600_witness(12, WITNESS_EDGES_R5[12], r=5)
    assert c12_r5["m"] == 48 and c12_r5["book_histogram"] == {4: 48}


def test_erdos600_r6_exact_3_to_15_and_turan_peaks() -> None:
    seq6 = [verify_erdos600_witness(n, WITNESS_EDGES_R6[n], r=6)["implied_e_lower_bound"] for n in range(3, 16)]
    assert seq6 == [4, 7, 11, 16, 22, 25, 31, 37, 43, 49, 57, 66, 76]
    for n in (3, 4, 5, 6, 7, 15):
        assert double_counting_upper_bounds(n, r=6)["best_e_ub"] == EXACT_E_R6[n]
    assert EXACT_E_R6[12] == EXACT_E_R5[12] == 49


def test_erdos600_r7_exact_3_to_16_and_n15_plateau() -> None:
    seq7 = [verify_erdos600_witness(n, WITNESS_EDGES_R7[n], r=7)["implied_e_lower_bound"] for n in range(3, 17)]
    assert seq7 == [4, 7, 11, 16, 22, 29, 33, 41, 46, 55, 61, 67, 76, 86]
    for n in (3, 4, 5, 6, 7, 8, 10, 12):
        assert double_counting_upper_bounds(n, r=7)["best_e_ub"] == EXACT_E_R7[n]
    c13_r7 = verify_erdos600_witness(13, WITNESS_EDGES_R7[13], r=7)
    assert c13_r7["m"] == 60 and c13_r7["book_histogram"] == {6: 60}
    c15_r7 = verify_erdos600_witness(15, WITNESS_EDGES_R7[15], r=7)
    assert c15_r7["m"] == 75 and EXACT_E_R7[15] == EXACT_E_R6[15] == 76
    c16_r7 = verify_erdos600_witness(16, WITNESS_EDGES_R7[16], r=7)
    assert c16_r7["m"] == 85 and c16_r7["implied_e_lower_bound"] == 86


def test_erdos600_r8_exact_3_to_20_and_closed_neighborhood_partition() -> None:
    seq8 = [verify_erdos600_witness(n, WITNESS_EDGES_R8[n], r=8)["implied_e_lower_bound"] for n in range(3, 21)]
    assert seq8 == [4, 7, 11, 16, 22, 29, 37, 41, 49, 56, 64, 72, 79, 89, 98, 109, 121, 134]
    assert [EXACT_E_R8[n] for n in range(3, 21)] == seq8
    assert EXACT_E_R8[10] == EXACT_E_R7[10] == 41
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 20):
        assert closed_neighborhood_partition_upper_bound(n, r=8)["partition_e_ub"] == EXACT_E_R8[n]
    c12_r8 = verify_erdos600_witness(12, WITNESS_EDGES_R8[12], r=8)
    assert c12_r8["m"] == 55 and c12_r8["book_histogram"] == {6: 28, 7: 27}
    c18_r8 = verify_erdos600_witness(18, WITNESS_EDGES_R8[18], r=8)
    assert c18_r8["m"] == 108 and c18_r8["book_histogram"] == {6: 108}
    c19_r8 = verify_erdos600_witness(19, WITNESS_EDGES_R8[19], r=8)
    assert c19_r8["m"] == 120 and c19_r8["book_histogram"] == {6: 84, 7: 36}
    c20_r8 = verify_erdos600_witness(20, WITNESS_EDGES_R8[20], r=8)
    assert c20_r8["m"] == 133 and c20_r8["book_histogram"] == {6: 49, 7: 84}


def test_erdos600_r9_exact_3_to_18_and_parity_switch_phenomenon() -> None:
    seq9 = [verify_erdos600_witness(n, WITNESS_EDGES_R9[n], r=9)["implied_e_lower_bound"] for n in range(3, 19)]
    assert seq9 == [4, 7, 11, 16, 22, 29, 37, 46, 51, 61, 67, 76, 85, 97, 104, 113]
    assert [EXACT_E_R9[n] for n in range(3, 19)] == seq9
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16):
        assert closed_neighborhood_partition_upper_bound(n, r=9)["partition_e_ub"] == EXACT_E_R9[n]
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 12, 16):
        assert double_counting_upper_bounds(n, r=9)["best_e_ub"] == EXACT_E_R9[n]
    c16_r9 = verify_erdos600_witness(16, WITNESS_EDGES_R9[16], r=9)
    assert c16_r9["m"] == 96 and c16_r9["book_histogram"] == {8: 96}
    c17_r9 = verify_erdos600_witness(17, WITNESS_EDGES_R9[17], r=9)
    assert c17_r9["m"] == 103 and c17_r9["implied_e_lower_bound"] == 104
    c18_r9 = verify_erdos600_witness(18, WITNESS_EDGES_R9[18], r=9)
    assert c18_r9["m"] == 112 and c18_r9["implied_e_lower_bound"] == 113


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

class TestErdos600SmallValues(unittest.TestCase):
    def test_r3_exact_3_to_12_and_surface_transitions(self) -> None:
        test_erdos600_r3_exact_3_to_12_and_surface_transitions()

    def test_r4_exact_3_to_13_and_cubic_join_law(self) -> None:
        test_erdos600_r4_exact_3_to_13_and_cubic_join_law()

    def test_r5_exact_3_to_15_and_complement_duality(self) -> None:
        test_erdos600_r5_exact_3_to_15_and_complement_duality()

    def test_r6_exact_3_to_15_and_turan_peaks(self) -> None:
        test_erdos600_r6_exact_3_to_15_and_turan_peaks()

    def test_r7_exact_3_to_16_and_n15_plateau(self) -> None:
        test_erdos600_r7_exact_3_to_16_and_n15_plateau()

    def test_r8_exact_3_to_20_and_closed_neighborhood_partition(self) -> None:
        test_erdos600_r8_exact_3_to_20_and_closed_neighborhood_partition()

    def test_r9_exact_3_to_18_and_parity_switch_phenomenon(self) -> None:
        test_erdos600_r9_exact_3_to_18_and_parity_switch_phenomenon()

    def test_invalid_inputs_and_zero_chr36(self) -> None:
        test_invalid_inputs_and_zero_chr36()


if __name__ == "__main__":
    unittest.main()
