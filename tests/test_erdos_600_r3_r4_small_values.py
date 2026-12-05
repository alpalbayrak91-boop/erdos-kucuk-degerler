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
    EXACT_E_R10,
    EXACT_E_R11,
    EXACT_E_R12,
    EXACT_E_R13,
    EXACT_E_R14,
    EXACT_E_R15,
    EXACT_E_R16,
    EXACT_E_R17,
    EXACT_E_R18,
    WITNESS_EDGES_R3,
    WITNESS_EDGES_R4,
    WITNESS_EDGES_R5,
    WITNESS_EDGES_R6,
    WITNESS_EDGES_R7,
    WITNESS_EDGES_R8,
    WITNESS_EDGES_R9,
    WITNESS_EDGES_R10,
    WITNESS_EDGES_R11,
    WITNESS_EDGES_R12,
    WITNESS_EDGES_R13,
    WITNESS_EDGES_R14,
    WITNESS_EDGES_R15,
    WITNESS_EDGES_R16,
    WITNESS_EDGES_R17,
    WITNESS_EDGES_R18,
    closed_neighborhood_partition_upper_bound,
    double_counting_upper_bounds,
    diagonal_s3_exact_formula,
    diagonal_s4_mod3_exact_formula,
    diagonal_s5_exact_formula,
    diagonal_s6_mod4_exact_formula,
    diagonal_s7_exact_formula,
    diagonal_s8_mod5_exact_formula,
    diagonal_s9_mod6_exact_formula,
    diagonal_s10_mod6_exact_formula,
    diagonal_s11_mod7_exact_formula,
    diagonal_s12_mod7_exact_formula,
    diagonal_s13_mod8_exact_formula,
    lateral_inhibition_triad_cap_audit,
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
    assert seq8 == [4, 7, 11, 16, 22, 29, 37, 41, 49, 56, 64, 72, 80, 89, 98, 109, 121, 134]
    assert [EXACT_E_R8[n] for n in range(3, 21)] == seq8
    assert EXACT_E_R8[10] == EXACT_E_R7[10] == 41
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 20):
        assert closed_neighborhood_partition_upper_bound(n, r=8)["partition_e_ub"] == EXACT_E_R8[n]
    c12_r8 = verify_erdos600_witness(12, WITNESS_EDGES_R8[12], r=8)
    assert c12_r8["m"] == 55 and c12_r8["book_histogram"] == {6: 28, 7: 27}
    c15_r8 = verify_erdos600_witness(15, WITNESS_EDGES_R8[15], r=8)
    assert c15_r8["m"] == 79 and c15_r8["implied_e_lower_bound"] == 80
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


def test_erdos600_r10_exact_3_to_18_and_symmetric_turan_breaking() -> None:
    seq10 = [verify_erdos600_witness(n, WITNESS_EDGES_R10[n], r=10)["implied_e_lower_bound"] for n in range(3, 19)]
    assert seq10 == [4, 7, 11, 16, 22, 29, 37, 46, 56, 61, 71, 79, 91, 98, 109, 119]
    assert [EXACT_E_R10[n] for n in range(3, 19)] == seq10
    assert EXACT_E_R10[12] == EXACT_E_R9[12] == 61
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16):
        assert closed_neighborhood_partition_upper_bound(n, r=10)["partition_e_ub"] == EXACT_E_R10[n]
    c16_r10 = verify_erdos600_witness(16, WITNESS_EDGES_R10[16], r=10)
    assert c16_r10["m"] == 97 > 96 and c16_r10["implied_e_lower_bound"] == 98
    c18_r10 = verify_erdos600_witness(18, WITNESS_EDGES_R10[18], r=10)
    assert c18_r10["m"] == 118 and c18_r10["implied_e_lower_bound"] == 119


def test_diagonal_s3_s4_closed_forms_and_lateral_inhibition_operator() -> None:
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10,
    }
    for r in range(3, 11):
        n = r + 4
        assert exact_tables[r][n] == diagonal_s3_exact_formula(n)
    for r in range(3, 11):
        n = r + 5
        assert exact_tables[r][n] == diagonal_s4_mod3_exact_formula(n)
    mh_s4 = [n * (n - 1) // 2 - (diagonal_s4_mod3_exact_formula(n) - 1) for n in range(10, 16)]
    assert mh_s4 == [12, 13, 12, 15, 16, 15]
    g16_set = set(WITNESS_EDGES_R10[16])
    h16_edges = [(i, j) for i in range(16) for j in range(i + 1, 16) if (i, j) not in g16_set]
    aud = lateral_inhibition_triad_cap_audit(16, h16_edges, max_triad_gain=9)
    assert aud["inhibitory_wiring_cost"] == 23 and aud["excitatory_capacity"] == 97
    assert aud["wiring_slack_vs_partition_lb"] == 0


def test_erdos600_r11_exact_3_to_20_and_diagonal_s5_universal_law() -> None:
    seq11 = [verify_erdos600_witness(n, WITNESS_EDGES_R11[n], r=11)["implied_e_lower_bound"] for n in range(3, 21)]
    assert seq11 == [4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 73, 85, 92, 103, 113, 123, 136, 151]
    assert [EXACT_E_R11[n] for n in range(3, 21)] == seq11
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20):
        assert closed_neighborhood_partition_upper_bound(n, r=11)["partition_e_ub"] == EXACT_E_R11[n]
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 20):
        assert double_counting_upper_bounds(n, r=11)["best_e_ub"] == EXACT_E_R11[n]
    c18_r11 = verify_erdos600_witness(18, WITNESS_EDGES_R11[18], r=11)
    assert c18_r11["m"] == 122 and c18_r11["implied_e_lower_bound"] == 123
    c20_r11 = verify_erdos600_witness(20, WITNESS_EDGES_R11[20], r=11)
    assert c20_r11["m"] == 150 and c20_r11["book_histogram"] == {10: 150}
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10, 11: EXACT_E_R11,
    }
    for r in range(3, 12):
        assert exact_tables[r][r + 4] == diagonal_s3_exact_formula(r + 4)
        assert exact_tables[r][r + 5] == diagonal_s4_mod3_exact_formula(r + 5)
        assert exact_tables[r][r + 6] == diagonal_s5_exact_formula(r + 6)


def test_erdos600_r12_exact_3_to_20_and_diagonal_s6_s7_universal_laws() -> None:
    seq12 = [verify_erdos600_witness(n, WITNESS_EDGES_R12[n], r=12)["implied_e_lower_bound"] for n in range(3, 21)]
    assert seq12 == [4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 85, 97, 106, 118, 128, 140, 153]
    assert [EXACT_E_R12[n] for n in range(3, 21)] == seq12
    assert EXACT_E_R12[14] == EXACT_E_R11[14] == 85
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 18, 20):
        assert closed_neighborhood_partition_upper_bound(n, r=12)["partition_e_ub"] == EXACT_E_R12[n]
    c19_r12 = verify_erdos600_witness(19, WITNESS_EDGES_R12[19], r=12)
    assert c19_r12["m"] == 139 and c19_r12["implied_e_lower_bound"] == 140
    c20_r12 = verify_erdos600_witness(20, WITNESS_EDGES_R12[20], r=12)
    assert c20_r12["m"] == 152 > 150 and c20_r12["book_histogram"] == {10: 16, 11: 136}
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10,
        11: EXACT_E_R11, 12: EXACT_E_R12,
    }
    for r in range(3, 13):
        assert exact_tables[r][r + 4] == diagonal_s3_exact_formula(r + 4)
        assert exact_tables[r][r + 5] == diagonal_s4_mod3_exact_formula(r + 5)
        assert exact_tables[r][r + 6] == diagonal_s5_exact_formula(r + 6)
        assert exact_tables[r][r + 7] == diagonal_s6_mod4_exact_formula(r + 7)
        assert exact_tables[r][r + 8] == diagonal_s7_exact_formula(r + 8)


def test_erdos600_r13_exact_3_to_22_and_diagonal_s8_mod5_law() -> None:
    seq13 = [verify_erdos600_witness(n, WITNESS_EDGES_R13[n], r=13)["implied_e_lower_bound"] for n in range(3, 23)]
    assert seq13 == [4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 99, 113, 121, 136, 145, 161, 171, 182]
    assert [EXACT_E_R13[n] for n in range(3, 23)] == seq13
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21):
        assert closed_neighborhood_partition_upper_bound(n, r=13)["partition_e_ub"] == EXACT_E_R13[n]
    c19_r10 = verify_erdos600_witness(19, WITNESS_EDGES_R10[19], r=10)
    assert c19_r10["m"] == 128 > 120 and c19_r10["implied_e_lower_bound"] == 129
    c21_r12 = verify_erdos600_witness(21, WITNESS_EDGES_R12[21], r=12)
    assert c21_r12["m"] == 165 and c21_r12["implied_e_lower_bound"] == 166
    c21_r13 = verify_erdos600_witness(21, WITNESS_EDGES_R13[21], r=13)
    assert c21_r13["m"] == 170 > 165 and c21_r13["implied_e_lower_bound"] == 171
    c22_r13 = verify_erdos600_witness(22, WITNESS_EDGES_R13[22], r=13)
    assert c22_r13["m"] == 181 and c22_r13["implied_e_lower_bound"] == 182
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10,
        11: EXACT_E_R11, 12: EXACT_E_R12, 13: EXACT_E_R13,
    }
    for r in range(3, 14):
        assert exact_tables[r][r + 4] == diagonal_s3_exact_formula(r + 4)
        assert exact_tables[r][r + 5] == diagonal_s4_mod3_exact_formula(r + 5)
        assert exact_tables[r][r + 6] == diagonal_s5_exact_formula(r + 6)
        assert exact_tables[r][r + 7] == diagonal_s6_mod4_exact_formula(r + 7)
        assert exact_tables[r][r + 8] == diagonal_s7_exact_formula(r + 8)
        assert exact_tables[r][r + 9] == diagonal_s8_mod5_exact_formula(r + 9)
    s8_seq = [diagonal_s8_mod5_exact_formula(n) for n in range(12, 23)]
    assert s8_seq == [37, 46, 61, 76, 86, 98, 113, 129, 151, 166, 182]


def test_erdos600_r14_exact_3_to_24_and_diagonal_s9_mod6_law() -> None:
    seq14 = [verify_erdos600_witness(n, WITNESS_EDGES_R14[n], r=14)["implied_e_lower_bound"] for n in range(3, 25)]
    assert seq14 == [4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 106, 113, 127, 137, 151, 162, 177, 190, 202, 217]
    assert [EXACT_E_R14[n] for n in range(3, 25)] == seq14
    assert EXACT_E_R14[16] == EXACT_E_R13[16] == 113
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 22):
        assert closed_neighborhood_partition_upper_bound(n, r=14)["partition_e_ub"] == EXACT_E_R14[n]
    c16_r6 = verify_erdos600_witness(16, WITNESS_EDGES_R6[16], r=6)
    assert c16_r6["m"] == 81 > 64 and c16_r6["implied_e_lower_bound"] == 82
    c17_r7 = verify_erdos600_witness(17, WITNESS_EDGES_R7[17], r=7)
    assert c17_r7["m"] == 96 and c17_r7["implied_e_lower_bound"] == 97
    c19_r9 = verify_erdos600_witness(19, WITNESS_EDGES_R9[19], r=9)
    assert c19_r9["m"] == 121 > 120 and c19_r9["implied_e_lower_bound"] == 122
    c20_r10 = verify_erdos600_witness(20, WITNESS_EDGES_R10[20], r=10)
    assert c20_r10["m"] == 140 > 133 and c20_r10["implied_e_lower_bound"] == 141
    c21_r11 = verify_erdos600_witness(21, WITNESS_EDGES_R11[21], r=11)
    assert c21_r11["m"] == 158 > 147 and c21_r11["implied_e_lower_bound"] == 159
    c22_r12 = verify_erdos600_witness(22, WITNESS_EDGES_R12[22], r=12)
    assert c22_r12["m"] == 177 > 161 and c22_r12["implied_e_lower_bound"] == 178
    c23_r13 = verify_erdos600_witness(23, WITNESS_EDGES_R13[23], r=13)
    assert c23_r13["m"] == 198 and c23_r13["implied_e_lower_bound"] == 199
    c22_r14 = verify_erdos600_witness(22, WITNESS_EDGES_R14[22], r=14)
    assert c22_r14["m"] == 189 > 181 and c22_r14["implied_e_lower_bound"] == 190
    c23_r14 = verify_erdos600_witness(23, WITNESS_EDGES_R14[23], r=14)
    assert c23_r14["m"] == 201 > 198 and c23_r14["implied_e_lower_bound"] == 202
    c24_r14 = verify_erdos600_witness(24, WITNESS_EDGES_R14[24], r=14)
    assert c24_r14["m"] == 216 and c24_r14["implied_e_lower_bound"] == 217
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10,
        11: EXACT_E_R11, 12: EXACT_E_R12, 13: EXACT_E_R13, 14: EXACT_E_R14,
    }
    for r in range(3, 15):
        assert exact_tables[r][r + 4] == diagonal_s3_exact_formula(r + 4)
        assert exact_tables[r][r + 5] == diagonal_s4_mod3_exact_formula(r + 5)
        assert exact_tables[r][r + 6] == diagonal_s5_exact_formula(r + 6)
        assert exact_tables[r][r + 7] == diagonal_s6_mod4_exact_formula(r + 7)
        assert exact_tables[r][r + 8] == diagonal_s7_exact_formula(r + 8)
        assert exact_tables[r][r + 9] == diagonal_s8_mod5_exact_formula(r + 9)
    for r in range(5, 15):
        assert exact_tables[r][r + 10] == diagonal_s9_mod6_exact_formula(r + 10)
    s9_seq = [diagonal_s9_mod6_exact_formula(n) for n in range(13, 25)]
    assert s9_seq == [40, 54, 67, 82, 97, 109, 122, 141, 159, 178, 199, 217]


def test_erdos600_r15_exact_3_to_26_and_diagonal_s10_mod6_law() -> None:
    seq15 = [verify_erdos600_witness(n, WITNESS_EDGES_R15[n], r=15)["implied_e_lower_bound"] for n in range(3, 27)]
    assert seq15 == [
        4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 106, 121,
        129, 145, 154, 169, 181, 195, 210, 224, 237, 254,
    ]
    assert [EXACT_E_R15[n] for n in range(3, 27)] == seq15
    assert EXACT_E_R14[24] == EXACT_E_R13[24] == 217
    assert EXACT_E_R8[18] == EXACT_E_R7[18] == 109
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 23):
        assert closed_neighborhood_partition_upper_bound(n, r=15)["partition_e_ub"] == EXACT_E_R15[n]
    c17_r6 = verify_erdos600_witness(17, WITNESS_EDGES_R6[17], r=6)
    assert c17_r6["m"] == 90 > 87 and c17_r6["implied_e_lower_bound"] == 91
    c18_r7 = verify_erdos600_witness(18, WITNESS_EDGES_R7[18], r=7)
    assert c18_r7["m"] == 108 and c18_r7["implied_e_lower_bound"] == 109
    c20_r9 = verify_erdos600_witness(20, WITNESS_EDGES_R9[20], r=9)
    assert c20_r9["m"] == 135 > 133 and c20_r9["implied_e_lower_bound"] == 136
    c21_r10 = verify_erdos600_witness(21, WITNESS_EDGES_R10[21], r=10)
    assert c21_r10["m"] == 152 > 150 and c21_r10["implied_e_lower_bound"] == 153
    c22_r11 = verify_erdos600_witness(22, WITNESS_EDGES_R11[22], r=11)
    assert c22_r11["m"] == 168 > 161 and c22_r11["implied_e_lower_bound"] == 169
    c23_r12 = verify_erdos600_witness(23, WITNESS_EDGES_R12[23], r=12)
    assert c23_r12["m"] == 189 > 176 and c23_r12["implied_e_lower_bound"] == 190
    c24_r13 = verify_erdos600_witness(24, WITNESS_EDGES_R13[24], r=13)
    assert c24_r13["m"] == 216 and c24_r13["implied_e_lower_bound"] == 217
    c25_r14 = verify_erdos600_witness(25, WITNESS_EDGES_R14[25], r=14)
    assert c25_r14["m"] == 234 and c25_r14["implied_e_lower_bound"] == 235
    c23_r15 = verify_erdos600_witness(23, WITNESS_EDGES_R15[23], r=15)
    assert c23_r15["m"] == 209 and c23_r15["implied_e_lower_bound"] == 210
    c25_r15 = verify_erdos600_witness(25, WITNESS_EDGES_R15[25], r=15)
    assert c25_r15["m"] == 236 > 234 and c25_r15["implied_e_lower_bound"] == 237
    c26_r15 = verify_erdos600_witness(26, WITNESS_EDGES_R15[26], r=15)
    assert c26_r15["m"] == 253 and c26_r15["implied_e_lower_bound"] == 254
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10,
        11: EXACT_E_R11, 12: EXACT_E_R12, 13: EXACT_E_R13, 14: EXACT_E_R14,
        15: EXACT_E_R15,
    }
    for r in range(3, 16):
        assert exact_tables[r][r + 4] == diagonal_s3_exact_formula(r + 4)
        assert exact_tables[r][r + 5] == diagonal_s4_mod3_exact_formula(r + 5)
        assert exact_tables[r][r + 6] == diagonal_s5_exact_formula(r + 6)
        assert exact_tables[r][r + 7] == diagonal_s6_mod4_exact_formula(r + 7)
        assert exact_tables[r][r + 8] == diagonal_s7_exact_formula(r + 8)
        assert exact_tables[r][r + 9] == diagonal_s8_mod5_exact_formula(r + 9)
    for r in range(5, 16):
        assert exact_tables[r][r + 10] == diagonal_s9_mod6_exact_formula(r + 10)
    for r in range(6, 16):
        assert exact_tables[r][r + 11] == diagonal_s10_mod6_exact_formula(r + 11)
    s10_seq = [diagonal_s10_mod6_exact_formula(n) for n in range(14, 27)]
    assert s10_seq == [45, 61, 73, 91, 109, 121, 136, 153, 169, 190, 217, 235, 254]


def test_erdos600_r16_exact_3_to_27_and_diagonal_s11_mod7_law() -> None:
    seq16 = [verify_erdos600_witness(n, WITNESS_EDGES_R16[n], r=16)["implied_e_lower_bound"] for n in range(3, 28)]
    assert seq16 == [
        4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 106, 121, 137,
        145, 161, 172, 190, 200, 216, 231, 251, 261, 277,
    ]
    assert [EXACT_E_R16[n] for n in range(3, 28)] == seq16
    assert EXACT_E_R16[18] == EXACT_E_R15[18] == 145
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 25):
        assert closed_neighborhood_partition_upper_bound(n, r=16)["partition_e_ub"] == EXACT_E_R16[n]
    c16_r5 = verify_erdos600_witness(16, WITNESS_EDGES_R5[16], r=5)
    assert c16_r5["m"] == 72 and c16_r5["implied_e_lower_bound"] == 73
    c17_r5 = verify_erdos600_witness(17, WITNESS_EDGES_R5[17], r=5)
    assert c17_r5["m"] == 80 and c17_r5["implied_e_lower_bound"] == 81
    c18_r6 = verify_erdos600_witness(18, WITNESS_EDGES_R6[18], r=6)
    assert c18_r6["m"] == 96 and c18_r6["implied_e_lower_bound"] == 97
    c19_r7 = verify_erdos600_witness(19, WITNESS_EDGES_R7[19], r=7)
    assert c19_r7["m"] == 115 > 114 and c19_r7["implied_e_lower_bound"] == 116
    c21_r9 = verify_erdos600_witness(21, WITNESS_EDGES_R9[21], r=9)
    assert c21_r9["m"] == 147 and c21_r9["implied_e_lower_bound"] == 148
    c22_r10 = verify_erdos600_witness(22, WITNESS_EDGES_R10[22], r=10)
    assert c22_r10["m"] == 161 and c22_r10["implied_e_lower_bound"] == 162
    c23_r11 = verify_erdos600_witness(23, WITNESS_EDGES_R11[23], r=11)
    assert c23_r11["m"] == 182 > 176 and c23_r11["implied_e_lower_bound"] == 183
    c24_r12 = verify_erdos600_witness(24, WITNESS_EDGES_R12[24], r=12)
    assert c24_r12["m"] == 204 > 192 and c24_r12["implied_e_lower_bound"] == 205
    c25_r13 = verify_erdos600_witness(25, WITNESS_EDGES_R13[25], r=13)
    assert c25_r13["m"] == 225 > 216 and c25_r13["implied_e_lower_bound"] == 226
    c26_r14 = verify_erdos600_witness(26, WITNESS_EDGES_R14[26], r=14)
    assert c26_r14["m"] == 248 and c26_r14["implied_e_lower_bound"] == 249
    c27_r15 = verify_erdos600_witness(27, WITNESS_EDGES_R15[27], r=15)
    assert c27_r15["m"] == 273 and c27_r15["implied_e_lower_bound"] == 274
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10,
        11: EXACT_E_R11, 12: EXACT_E_R12, 13: EXACT_E_R13, 14: EXACT_E_R14,
        15: EXACT_E_R15, 16: EXACT_E_R16,
    }
    for r in range(3, 17):
        assert exact_tables[r][r + 4] == diagonal_s3_exact_formula(r + 4)
        assert exact_tables[r][r + 5] == diagonal_s4_mod3_exact_formula(r + 5)
        assert exact_tables[r][r + 6] == diagonal_s5_exact_formula(r + 6)
        assert exact_tables[r][r + 7] == diagonal_s6_mod4_exact_formula(r + 7)
        assert exact_tables[r][r + 8] == diagonal_s7_exact_formula(r + 8)
        assert exact_tables[r][r + 9] == diagonal_s8_mod5_exact_formula(r + 9)
    for r in range(5, 17):
        assert exact_tables[r][r + 10] == diagonal_s9_mod6_exact_formula(r + 10)
        assert exact_tables[r][r + 11] == diagonal_s10_mod6_exact_formula(r + 11)
    for r in range(5, 16):
        assert exact_tables[r][r + 12] == diagonal_s11_mod7_exact_formula(r + 12)
    s11_seq = [diagonal_s11_mod7_exact_formula(n) for n in range(15, 29)]
    assert s11_seq == [46, 65, 81, 97, 116, 134, 148, 162, 183, 205, 226, 249, 274, 295]


def test_erdos600_r17_exact_3_to_28_and_diagonal_s12_mod7_law() -> None:
    seq17 = [verify_erdos600_witness(n, WITNESS_EDGES_R17[n], r=17)["implied_e_lower_bound"] for n in range(3, 29)]
    assert seq17 == [
        4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 106, 121, 137, 154,
        163, 181, 191, 208, 221, 241, 253, 271, 285, 301,
    ]
    assert [EXACT_E_R17[n] for n in range(3, 29)] == seq17
    assert EXACT_E_R9[21] == EXACT_E_R8[21] == 148
    assert EXACT_E_R10[22] == EXACT_E_R9[22] == 162
    assert EXACT_E_R16[28] == EXACT_E_R15[28] == 295
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24):
        assert closed_neighborhood_partition_upper_bound(n, r=17)["partition_e_ub"] == EXACT_E_R17[n]
    c18_r5 = verify_erdos600_witness(18, WITNESS_EDGES_R5[18], r=5)
    assert c18_r5["m"] == 90 and c18_r5["implied_e_lower_bound"] == 91
    c19_r6 = verify_erdos600_witness(19, WITNESS_EDGES_R6[19], r=6)
    assert c19_r6["m"] == 104 and c19_r6["implied_e_lower_bound"] == 105
    c20_r7 = verify_erdos600_witness(20, WITNESS_EDGES_R7[20], r=7)
    assert c20_r7["m"] == 126 > 122 and c20_r7["implied_e_lower_bound"] == 127
    c21_r8 = verify_erdos600_witness(21, WITNESS_EDGES_R8[21], r=8)
    assert c21_r8["m"] == 147 and c21_r8["implied_e_lower_bound"] == 148
    c22_r9 = verify_erdos600_witness(22, WITNESS_EDGES_R9[22], r=9)
    assert c22_r9["m"] == 161 and c22_r9["implied_e_lower_bound"] == 162
    c23_r10 = verify_erdos600_witness(23, WITNESS_EDGES_R10[23], r=10)
    assert c23_r10["m"] == 176 and c23_r10["implied_e_lower_bound"] == 177
    c24_r11 = verify_erdos600_witness(24, WITNESS_EDGES_R11[24], r=11)
    assert c24_r11["m"] == 198 > 191 and c24_r11["implied_e_lower_bound"] == 199
    c25_r12 = verify_erdos600_witness(25, WITNESS_EDGES_R12[25], r=12)
    assert c25_r12["m"] == 216 > 210 and c25_r12["implied_e_lower_bound"] == 217
    c26_r13 = verify_erdos600_witness(26, WITNESS_EDGES_R13[26], r=13)
    assert c26_r13["m"] == 237 and c26_r13["implied_e_lower_bound"] == 238
    c27_r14 = verify_erdos600_witness(27, WITNESS_EDGES_R14[27], r=14)
    assert c27_r14["m"] == 262 and c27_r14["implied_e_lower_bound"] == 263
    c28_r15 = verify_erdos600_witness(28, WITNESS_EDGES_R15[28], r=15)
    assert c28_r15["m"] == 294 and c28_r15["implied_e_lower_bound"] == 295
    c28_r16 = verify_erdos600_witness(28, WITNESS_EDGES_R16[28], r=16)
    assert c28_r16["m"] == 294 and c28_r16["implied_e_lower_bound"] == 295
    c29_r16 = verify_erdos600_witness(29, WITNESS_EDGES_R16[29], r=16)
    assert c29_r16["m"] == 315 and c29_r16["implied_e_lower_bound"] == 316
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10,
        11: EXACT_E_R11, 12: EXACT_E_R12, 13: EXACT_E_R13, 14: EXACT_E_R14,
        15: EXACT_E_R15, 16: EXACT_E_R16, 17: EXACT_E_R17,
    }
    for r in range(3, 18):
        assert exact_tables[r][r + 4] == diagonal_s3_exact_formula(r + 4)
        assert exact_tables[r][r + 5] == diagonal_s4_mod3_exact_formula(r + 5)
        assert exact_tables[r][r + 6] == diagonal_s5_exact_formula(r + 6)
        assert exact_tables[r][r + 7] == diagonal_s6_mod4_exact_formula(r + 7)
        assert exact_tables[r][r + 8] == diagonal_s7_exact_formula(r + 8)
        assert exact_tables[r][r + 9] == diagonal_s8_mod5_exact_formula(r + 9)
    for r in range(5, 18):
        assert exact_tables[r][r + 10] == diagonal_s9_mod6_exact_formula(r + 10)
        assert exact_tables[r][r + 11] == diagonal_s10_mod6_exact_formula(r + 11)
    for r in range(5, 17):
        assert exact_tables[r][r + 12] == diagonal_s11_mod7_exact_formula(r + 12)
        assert exact_tables[r][r + 13] == diagonal_s12_mod7_exact_formula(r + 13)
    s12_seq = [diagonal_s12_mod7_exact_formula(n) for n in range(16, 30)]
    assert s12_seq == [49, 71, 91, 105, 127, 148, 162, 177, 199, 217, 238, 263, 295, 316]


def test_erdos600_r18_exact_3_to_29_and_diagonal_s13_mod8_law() -> None:
    seq18 = [verify_erdos600_witness(n, WITNESS_EDGES_R18[n], r=18)["implied_e_lower_bound"] for n in range(3, 30)]
    assert seq18 == [
        4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 106, 121, 137, 154, 172,
        181, 199, 211, 229, 242, 261, 276, 292, 310, 328,
    ]
    assert [EXACT_E_R18[n] for n in range(3, 30)] == seq18
    assert EXACT_E_R18[20] == EXACT_E_R17[20] == 181
    assert EXACT_E_R10[23] == EXACT_E_R9[23] == 177
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26):
        assert closed_neighborhood_partition_upper_bound(n, r=18)["partition_e_ub"] == EXACT_E_R18[n]
    c19_r5 = verify_erdos600_witness(19, WITNESS_EDGES_R5[19], r=5)
    assert c19_r5["m"] == 94 and c19_r5["implied_e_lower_bound"] == 95
    c20_r6 = verify_erdos600_witness(20, WITNESS_EDGES_R6[20], r=6)
    assert c20_r6["m"] == 114 and c20_r6["implied_e_lower_bound"] == 115
    c21_r7 = verify_erdos600_witness(21, WITNESS_EDGES_R7[21], r=7)
    assert c21_r7["m"] == 133 and c21_r7["implied_e_lower_bound"] == 134
    c22_r8 = verify_erdos600_witness(22, WITNESS_EDGES_R8[22], r=8)
    assert c22_r8["m"] == 155 and c22_r8["implied_e_lower_bound"] == 156
    c23_r9 = verify_erdos600_witness(23, WITNESS_EDGES_R9[23], r=9)
    assert c23_r9["m"] == 176 and c23_r9["implied_e_lower_bound"] == 177
    c24_r10 = verify_erdos600_witness(24, WITNESS_EDGES_R10[24], r=10)
    assert c24_r10["m"] == 192 and c24_r10["implied_e_lower_bound"] == 193
    c25_r11 = verify_erdos600_witness(25, WITNESS_EDGES_R11[25], r=11)
    assert c25_r11["m"] == 208 and c25_r11["implied_e_lower_bound"] == 209
    c26_r12 = verify_erdos600_witness(26, WITNESS_EDGES_R12[26], r=12)
    assert c26_r12["m"] == 228 > 225 and c26_r12["implied_e_lower_bound"] == 229
    c27_r13 = verify_erdos600_witness(27, WITNESS_EDGES_R13[27], r=13)
    assert c27_r13["m"] == 254 > 243 and c27_r13["implied_e_lower_bound"] == 255
    c28_r14 = verify_erdos600_witness(28, WITNESS_EDGES_R14[28], r=14)
    assert c28_r14["m"] == 280 > 261 and c28_r14["implied_e_lower_bound"] == 281
    c29_r15 = verify_erdos600_witness(29, WITNESS_EDGES_R15[29], r=15)
    assert c29_r15["m"] == 304 and c29_r15["implied_e_lower_bound"] == 305
    c30_r16 = verify_erdos600_witness(30, WITNESS_EDGES_R16[30], r=16)
    assert c30_r16["m"] == 331 and c30_r16["implied_e_lower_bound"] == 332
    exact_tables = {
        3: EXACT_E_R3, 4: EXACT_E_R4, 5: EXACT_E_R5, 6: EXACT_E_R6,
        7: EXACT_E_R7, 8: EXACT_E_R8, 9: EXACT_E_R9, 10: EXACT_E_R10,
        11: EXACT_E_R11, 12: EXACT_E_R12, 13: EXACT_E_R13, 14: EXACT_E_R14,
        15: EXACT_E_R15, 16: EXACT_E_R16, 17: EXACT_E_R17, 18: EXACT_E_R18,
    }
    for r in range(3, 19):
        assert exact_tables[r][r + 4] == diagonal_s3_exact_formula(r + 4)
        assert exact_tables[r][r + 5] == diagonal_s4_mod3_exact_formula(r + 5)
        assert exact_tables[r][r + 6] == diagonal_s5_exact_formula(r + 6)
        assert exact_tables[r][r + 7] == diagonal_s6_mod4_exact_formula(r + 7)
        assert exact_tables[r][r + 8] == diagonal_s7_exact_formula(r + 8)
        assert exact_tables[r][r + 9] == diagonal_s8_mod5_exact_formula(r + 9)
    for r in range(5, 19):
        assert exact_tables[r][r + 10] == diagonal_s9_mod6_exact_formula(r + 10)
        assert exact_tables[r][r + 11] == diagonal_s10_mod6_exact_formula(r + 11)
    for r in range(5, 17):
        assert exact_tables[r][r + 12] == diagonal_s11_mod7_exact_formula(r + 12)
        assert exact_tables[r][r + 13] == diagonal_s12_mod7_exact_formula(r + 13)
        assert exact_tables[r][r + 14] == diagonal_s13_mod8_exact_formula(r + 14)
    s13_seq = [diagonal_s13_mod8_exact_formula(n) for n in range(19, 31)]
    assert s13_seq == [95, 115, 134, 156, 177, 193, 209, 229, 255, 281, 305, 332]


class TestErdos600SmallValues(unittest.TestCase):
    def test_r3(self) -> None:
        test_erdos600_r3_exact_3_to_12_and_surface_transitions()

    def test_r4(self) -> None:
        test_erdos600_r4_exact_3_to_13_and_cubic_join_law()

    def test_r5(self) -> None:
        test_erdos600_r5_exact_3_to_15_and_complement_duality()

    def test_r6(self) -> None:
        test_erdos600_r6_exact_3_to_15_and_turan_peaks()

    def test_r7(self) -> None:
        test_erdos600_r7_exact_3_to_16_and_n15_plateau()

    def test_r8(self) -> None:
        test_erdos600_r8_exact_3_to_20_and_closed_neighborhood_partition()

    def test_r9(self) -> None:
        test_erdos600_r9_exact_3_to_18_and_parity_switch_phenomenon()

    def test_r10(self) -> None:
        test_erdos600_r10_exact_3_to_18_and_symmetric_turan_breaking()

    def test_diagonals_and_operator(self) -> None:
        test_diagonal_s3_s4_closed_forms_and_lateral_inhibition_operator()

    def test_r11_and_s5(self) -> None:
        test_erdos600_r11_exact_3_to_20_and_diagonal_s5_universal_law()

    def test_r12_and_s6_s7(self) -> None:
        test_erdos600_r12_exact_3_to_20_and_diagonal_s6_s7_universal_laws()

    def test_r13_and_s8(self) -> None:
        test_erdos600_r13_exact_3_to_22_and_diagonal_s8_mod5_law()

    def test_r14_and_s9(self) -> None:
        test_erdos600_r14_exact_3_to_24_and_diagonal_s9_mod6_law()

    def test_r15_and_s10(self) -> None:
        test_erdos600_r15_exact_3_to_26_and_diagonal_s10_mod6_law()

    def test_r16_and_s11(self) -> None:
        test_erdos600_r16_exact_3_to_27_and_diagonal_s11_mod7_law()

    def test_r17_and_s12(self) -> None:
        test_erdos600_r17_exact_3_to_28_and_diagonal_s12_mod7_law()

    def test_r18_and_s13(self) -> None:
        test_erdos600_r18_exact_3_to_29_and_diagonal_s13_mod8_law()

    def test_guards(self) -> None:
        test_invalid_inputs_and_zero_chr36()


if __name__ == "__main__":
    unittest.main()
