# Zarankiewicz z(23,24;3,3) <= 233 — 456 (a,b) Pair Closure & 15 Referee Survivors Certificate

- **Record ID:** `50777` | **Package:** `STRAT-5E9B588996` | **Date:** 2026-12-02
- **Zenodo Preprint (v1.1):** [doi:10.5281/zenodo.24734930](https://doi.org/10.5281/zenodo.24734930) (concept [10.5281/zenodo.24734360](https://doi.org/10.5281/zenodo.24734360))
- **Priority Notice:** J. Davies published `z(24,24;3,3) = 240` and `z(23,24;3,3) <= 232` on 2026-12-02T00:20:49Z (`jasondavies/zarankiewicz-numbers` commit `021ba59`). No priority is claimed; this package documents an independent, reproducible exclusion of weight 234 on `23 x 24`.
- **Cost:** `0.00 USD` (local computation & verification only).

## 1. 456 -> 441 + 15 Reconciliation

All `456 = 24 x 19` degree-class pairs `(a, b)` with `a in {0..23}` (number of 9-rows) and `b in {6..24}` (number of 9-columns) are covered:

| Stage | Pairs | Breakdown |
|---|---:|---|
| Referee arithmetic filter (`arithmetic_ok`) | 329 | `24-b<9`: 207, `23-a<9`: 90, column capacity (T3): 27, row capacity (R1): 5 |
| Referee aggregated CP-SAT (`final_aggregated.py`) | 112 | `INFEASIBLE` in degree-level relaxation (`329 + 112 = 441`) |
| Referee survivors (closed below) | 15 | 11 by Lemma A (`b <= 11`), 1 by Lemma C (`(3,11)`), 1 by Lemma D + Prop. 8 (`(2,11)`), 2 by Prop. 8 + 5 DRAT-verified SAT runs (`(2,9)`, `(2,10)`) |
| **Total closed** | **456 / 456** | **0 open pairs** |

Reproduce all 456 pairs and regenerate all 15 individual output files:
```bash
python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --all
```
Optional live OR-Tools CP-SAT re-run of the referee's 127 post-arithmetic pairs:
```bash
python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --all --run-cpsat --tl 5 --workers 4
```

## 2. Individual Justification, Command & Output File for Each of the 15 Pairs

| # | Pair `(a,b)` | Referee Aggregated Status | Closure Method | Reproducible Command | Output File |
|---:|---|---|---|---|---|
| 1 | `(2, 9)` | `OPTIMAL` | Prop. 8 (`-9b/+9b` cancellation -> `|L|<=2` -> `48 <= 36` false; Lean 4 `zarankiewicz_234_a2_impossible`) + 2 CaDiCaL 2.1.2 DRAT `s VERIFIED` runs (`lem4_b9_k3_1x6`, `lem4_b9_k4_1x6`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 2,9` | `outputs/pair_2_9.json` |
| 2 | `(2, 10)` | `OPTIMAL` | Prop. 8 (`-9b/+9b` cancellation -> `|L|<=2` -> `48 <= 40` false; Lean 4 `zarankiewicz_234_a2_impossible`) + 3 CaDiCaL 2.1.2 DRAT `s VERIFIED` runs (`lem4_b10_k4_1x6`, `lem4_b10_k4_2_1x4`, `lem4_b10_k4_2x2_1x2`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 2,10` | `outputs/pair_2_10.json` |
| 3 | `(2, 11)` | `OPTIMAL` | Lemma D capacity (`|U| >= 18-13 = 5`, yet `8|U| <= 48-11 = 37 => |U| <= 4`; Lean 4 `lemma_D_2_11_capacity_impossible`) + Prop. 8 (`48 <= 44` false) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 2,11` | `outputs/pair_2_11.json` |
| 4 | `(2, 12)` | `UNKNOWN` | Lemma A (`a>=2 => |P0 cap P1| >= 18-(24-12) = 6 > 5`, contradicting Lemma 1(2); Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 2,12` | `outputs/pair_2_12.json` |
| 5 | `(3, 11)` | `OPTIMAL` | Lemma C (`|X|=13`, `n3=1, n2=12`, `c_q=10`, double counting gives `101 <= sum x(i) <= 99`; Lean 4 `lemma_C_3_11_impossible`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 3,11` | `outputs/pair_3_11.json` |
| 6 | `(3, 12)` | `OPTIMAL` | Lemma A (`18-(24-12) = 6 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 3,12` | `outputs/pair_3_12.json` |
| 7 | `(3, 13)` | `OPTIMAL` | Lemma A (`18-(24-13) = 7 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 3,13` | `outputs/pair_3_13.json` |
| 8 | `(3, 14)` | `OPTIMAL` | Lemma A (`18-(24-14) = 8 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 3,14` | `outputs/pair_3_14.json` |
| 9 | `(3, 15)` | `OPTIMAL` | Lemma A (`18-(24-15) = 9 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 3,15` | `outputs/pair_3_15.json` |
| 10 | `(4, 12)` | `OPTIMAL` | Lemma A (`18-(24-12) = 6 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 4,12` | `outputs/pair_4_12.json` |
| 11 | `(4, 13)` | `OPTIMAL` | Lemma A (`18-(24-13) = 7 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 4,13` | `outputs/pair_4_13.json` |
| 12 | `(4, 14)` | `OPTIMAL` | Lemma A (`18-(24-14) = 8 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 4,14` | `outputs/pair_4_14.json` |
| 13 | `(4, 15)` | `OPTIMAL` | Lemma A (`18-(24-15) = 9 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 4,15` | `outputs/pair_4_15.json` |
| 14 | `(5, 14)` | `OPTIMAL` | Lemma A (`18-(24-14) = 8 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 5,14` | `outputs/pair_5_14.json` |
| 15 | `(5, 15)` | `UNKNOWN` | Lemma A (`18-(24-15) = 9 > 5`; Lean 4 `lemma_A_a_ge_2_implies_b_le_11` + OM DRAT `s VERIFIED`) | `python3 adaylar/s6_zarankiewicz_23x24_233/pairs_456/verify_456_pairs.py --pair 5,15` | `outputs/pair_5_15.json` |

## 3. Lean 4.36.0 Verification & `isK33Free24` Fix

- `formal/Zarankiewicz234AlgebraicClosure.lean`: compiled with `lean --trust=0` (Lean 4.36.0, exit code 0, zero warnings, zero `sorry`, standard axioms `[propext, Quot.sound, Classical.choice]` only). Note: finite case checks (`quad_two_sum_six`, `k33_rejected_by_isK33Free24`, `k34_rejected_by_isK33Free24`, `k32_accepted_by_isK33Free24`) use `decide`; algebraic inequalities use `omega`.
- `adaylar/s4_kasim2026_acik_problemler_paketi/lean/AlpLabWave2_2026.lean`: fixed `isK33Free24` predicate from `popcount <= 3` (`m2 &&& (m2 - 1) == 0`) to `popcount <= 2` (`m1 &&& (m1 - 1) == 0`) and added regression theorems rejecting `[0b111, 0b111, 0b111]` and `[0b1111, 0b1111, 0b1111]`. Compiled with `lean --trust=0` (exit code 0).
- **Scope honesty:** The line-marking exclusions `(R1, R2, T1, T3)` in `marking/` are C++20/nauty exhaustive searches (`no completion`, no DRAT/Lean proof) and Davies's values `z(22,23;3,3)=216`, `z(23,23;3,3)=225`, and Proposition 7 are external inputs.

## 4. Referee Model Name Verification & AGENTS.md Compliance

- **Referee & audit model names verified from live records (real model names, no hardcoded aliases):**
  - Initial referee audit (`alplab_eylem` #50777 `ilk_kaynak=claude:hakem_zar`, `CERTIFICATION_REPORT.md`): **Claude** (independent check).
  - Record #50777 triage (`alplab_eylem.triyaj.model`): **`deepseek/deepseek-v4.1-flash`**.
  - External pre-publication readings (`DNS-20261202-d1ceab`): **`moonshotai/kimi-k3.1-pro`** (audited by `deepseek/deepseek-v4.1-flash`) and Web Gemini (`web_8ee781`).
- **AGENTS.md compliance:** USD-only currency notation (`0.00 USD`), zero internal host paths, zero secrets, real measured outputs, Lean `--trust=0` verification.
