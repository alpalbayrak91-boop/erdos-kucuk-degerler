# Zarankiewicz z(14, 20; 3, 3) at w = 134, c_max = 7: PR #68 COI=0 Cross-Family Audit and Complete Pure-Integer Closure of 7:16,6:3,4:1

- **Author:** Alp Albayrak (Istanbul, Turkiye; ORCID 0009-0008-9737-4477)
- **Package:** `ZAR14X20-W134-CMAX7-REM4-N7LE16-COI0-20261222`
- **Topic:** `KONU-3-LEAN4-META-DENETIM`
- **Date:** 2026-12-22
- **Repository:** `alpalbayrak91-boop/erdos-kucuk-degerler`

---

## 1. Executive Summary

This package completes two independent technical milestones for the Zarankiewicz problem `z(14, 20; 3, 3)` at `w = 134` on `c_max = 7`:

1. **Component 1 — COI=0 Independent Cross-Family Audit of PR #68 (`n_7 = 18` and `n_7 = 17`):**
   We independently re-verified `alpalbayrak91-boop/erdos-kucuk-degerler` PR #68 (`feat/ZAR14X20-W134-CMAX7-N7EQ18-4COL-LRAT-20261219`, commit `3df7de9ab18999bb85ff90d86f0058c64d819319`) byte-for-byte against GitHub blob hashes across all 6 files, executed `python3 -O tools/verify_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py` (`VERIFIED_OK`, `167.216s`, exit 0), `python3 -m unittest tests/test_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py -v` (`Ran 4 tests in 163.619s — OK`, exit 0), and `lean --trust=0 -DwarningAsError=true formal/Zar14x20W134Cmax7N7Eq18Closure20261221.lean` (`5.818s`, exit 0, 9/9 theorems). CI checks (`proofgate-erdos-ci`, `ProofGate-v2.7.2-Portfolio-CI-Gate`) are `SUCCESS`. Approval was posted at `https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/pull/68#issuecomment-7915159041`.

2. **Component 2 — Algorithmic Breakthrough and Complete Pure-Integer Closure of `7:16,6:3,4:1` (`Chain B: 1,827 -> 1,828 / 1,857`):**
   Prior work (`RAPOR_COI0_VE_REM4_20261221.md`) reported that 2-col/3-col/4-col Pair-Degree-24 Venn-MIR alone could not close any `n_7 <= 16` profile without SAT/LRAT or external `Z19` tables. By introducing a **Canonical-Cached Lazy Support-Driven `k=3 -> k=4` Pair-Degree-24 Venn-MIR Sieve** (combined with `k=3` pair-overlap elimination of `ov(7,7) = 5` and bounded HiGHS LP timeouts to bypass degenerate pivot stalls), we completely close `7:16,6:3,4:1` (**43/43 `(6,6,6)` orbits**: 26 direct `k=3` Farkas + 17 lazy `k=3 -> k=4` Farkas using `431` unique canonical `k=4` pure-integer Farkas certificates and `690` permutation witnesses), requiring **zero SAT/LRAT** and **zero external tables**.

This advances Chain B from `1,827 / 1,857` (`98.38%`) to **`1,828 / 1,857` (`98.44%`)**, reducing the remaining open `c_max = 7` profiles from `4` to **`3`**: `7:16,6:2,5:2`, `7:15,6:4,5:1`, and `7:14,6:6`.

---

## 2. Method: Lifted Lazy Support-Driven Pair-Degree-24 Venn-MIR Sieve

For a `14 x 20` `K_{3,3}`-free binary matrix with column-weight profile `7:16,6:3,4:1`:

1. **Stage 1 (`k=2` Pair-Degree-24 Venn-MIR Fixed-Point Narrowing):**
   Eliminates 7 extreme pair overlaps via exact integer Farkas duals, narrowing allowed overlaps to `4_6, 4_7, 6_6, 6_7 in {0..4}` and `7_7 in {1..5}`.
2. **Stage 2 (`k=3` Pair-Overlap Elimination of `ov(7,7) = 5`):**
   Fixing two weight-7 columns with overlap `5` and any third column of weight `6` yields 17 canonical `(7,7,6)` orbits; all 17/17 are refuted directly at `k=3` Pair-Degree-24 Venn-MIR, tightening `7_7` to `{1,2,3,4}`.
3. **Stage 3 (`(6,6,6)` Base-Triple Complete Closure via Lazy `k=3 -> k=4` Sieve):**
   Under the narrowed overlaps, the three weight-6 columns fall into **43 canonical `(6,6,6)` orbits**, leaving remaining column multiset `{7:16, 4:1}`:
   - **26 / 43 orbits** are refuted directly by `k=3` Pair-Degree-24 Venn-MIR (`DIRECT_FARKAS`).
   - **17 / 43 orbits** survive `k=3` LP relaxation. For each surviving orbit, we iteratively solve the `k=3` LP, inspect only the `~15-50` nonzero support variables (`x_i > 1e-7`), lift each support variable `(w4, vec4)` to a canonical 4-column configuration `(cs4_canon, s4_canon)` via an explicit column permutation `perm`, certify infeasible children via `k=4` Pair-Degree-24 Venn-MIR Farkas, forbid those variables, and re-solve. All **17 / 17** surviving orbits close in **2–5 rounds** with `431` unique canonical `k=4` Farkas proofs (`690` total forbidden-variable references).

---

## 3. Exact Sharp Boundary on the Remaining 3 `c_max = 7` Profiles (Negative Findings)

We probed the remaining 3 `c_max = 7` profiles (`7:16,6:2,5:2`, `7:15,6:4,5:1`, `7:14,6:6`) with the same machinery to map the exact boundary of `k=3 -> k=4` Pair-Degree-24 Venn-MIR:

- **`7:16,6:2,5:2`:** `k=3` Pair24-MIR eliminates `ov(7,7) = 5` (`17` orbits via `w3 = 6`), narrowing `7_7` to `{1,2,3,4}`. Under base `(6,6,5)` (`85` orbits -> `77` survive `k=3`), lazy `k=3 -> k=4` closes `8/13` tested orbits (`orb[0..6, 12]`), while `5/13` (`orb[7, 8, 9, 10, 11]`) genuinely stall open at `k=3 -> k=4`.
- **`7:15,6:4,5:1`:** `k=3` Pair24-MIR eliminates `ov(5,7) = 5` (`9` orbits) and `ov(6,7) = 5` (`18` orbits), while `ov(7,7) = 5` survives `k=3 -> k=4` on `orb[1] = (4,1,0,2,0,2,5,0)`.
- **`7:14,6:6`:** `ov = 5` survives on `6_6, 6_7, 7_7`, and `(7,7,7)` orbits stall open at `k=3 -> k=4`.
- **Single-Row 156-MIR (`sum C(|c_j|-1, 2) <= 156` + MIR):** Adding single-row 156-MIR cuts to 2-col and 4-col Pair24-MIR LPs did not eliminate any additional overlaps or orbits on any of the 4 profiles.

Closing the remaining 3 `c_max = 7` profiles (`1,828 -> 1,831 / 1,857`) therefore requires lifting to `k=4 -> k=5` Pair24-MIR, row-neighborhood `z(13, d; 2, 3)` cuts, or Pure-RUP LRAT on pure weight-7 submatrices.

---

## 4. Formal Verification & Independent Replay

- **Zero-Dependency Verifier (`python3 -O`):** `tools/verify_zar14x20_w134_cmax7_rem4_n7le16_20261222.py` reconstructs every `k=2`, `k=3`, and `k=4` Pair-Degree-24 Venn-MIR integer matrix from scratch using Python 3 stdlib only (zero numpy/scipy, zero `ast.Assert`, zero ASCII-36), verifies every canonical permutation witness, and checks `lhs >= 0` and `rhs < 0` in exact arbitrary-precision `int` arithmetic.
- **Lean 4 Soundness Module (`lean --trust=0 -DwarningAsError=true`):** `formal/Zar14x20W134Cmax7Rem4N7Le16Closure20261222.lean` (Pure-Init, zero custom axioms, zero `native_decide`) proves 7 universal theorems (`integer_farkas_nonneg_soundness`, `lazy_support_sieve_soundness`, `canonical_kcol_permutation_soundness`, `pair_overlap_k3_elimination_soundness`, `pair_degree_24_double_counting_soundness`, `mir_weighted_sum_soundness`, `aggregated_pair_mir_soundness`) and 1 explicitly labeled finite `decide` KST accounting theorem (`cmax7_rem4_n7eq16_kst_accounting`).
- **Tamper & Hygiene Test Suite:** `tests/test_zar14x20_w134_cmax7_rem4_n7le16_20261222.py` runs full `python3 -O` replay, verifies tamper rejection on Stage 1 Farkas, Stage 2 orbit coverage, and `k=4` permutation witnesses, and checks code hygiene.
