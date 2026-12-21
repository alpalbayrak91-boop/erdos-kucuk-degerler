<!-- SPDX-License-Identifier: MIT -->
# COI=0 Audit, Multi-Engine Verification, and Constructive Lean 4.36.0 Extension: OEIS A092243, WOWII Conjecture 184 (Delta(G^2) = n - 2), and Zarankiewicz z(14, 20; 3, 3) <= 136

- **Author**: Alp Albayrak (Istanbul, Turkiye)
- **Package**: `FLEX-202612150021-64821B` (`KONU-4-ONCU-ARGE-VITRIN`)
- **Audited Source Handoff**: `V15-TUR-20261215002104-C1506D` (`DVR-64E1BFDFBBD9`, COI = 0)

## 1. Executive Summary of Findings

1. **Pillar 1 — OEIS A092243 & `FormalConjectures/OEIS/92243.lean`**:
   - Upstream `FormalConjectures/OEIS/92243.lean` (9 declarations: `a_0..a_3`, `conjecture1..5`) has zero formalization defects against [OEIS A092243](https://oeis.org/A092243). Upstream GitHub already has open Issue `#8403` and open PR `#8626`, so no duplicate PR is opened.
   - **Strong/Weak/Balanced Prime Race Theorem**: `2 * p_{k-1} < p_{k-2} + p_k` iff `g(k) > g(k-1)` (`+1` step, weak primes `OEIS A051635`), `2 * p_{k-1} > p_{k-2} + p_k` iff `g(k) < g(k-1)` (`-1` step, strong primes `OEIS A051634`), and `2 * p_{k-1} = p_{k-2} + p_k` iff `g(k) = g(k-1)` (`0` step, balanced primes `OEIS A006562`). Hence `A092243(n)` equals the cumulative excess of weak primes over strong primes in `p_1..p_{n-1}`, its zero-set is `OEIS A175102`, its record-high indices form `OEIS A269739`, and its record-low indices form `OEIS A269738`.
   - **33x Segmented-Sieve Extension (`1 <= n <= 10,000,000`, `p_{10,000,000} = 179,424,691`)**: Cross-verified across three independent engines and two compute zones up to `n = 2,000,000` (`a(2,000,000) = -383`, `zeros = 1,921`). Across `1 <= n <= 10,000,000`: `a(10,000,000) = 1,531`, global minimum `-993` at `n = 2,438,928`, global maximum `1,933` at `n = 9,170,820`, `4,784` zeros, `7,997,901` positive terms, `1,997,315` negative terms, and `1,526` strict sign flips. Minimal witness for `conjecture1` (`n > 250,000` with `a(n) > 0`) is `n = 261,150` (`a(261,149) = 0`, `a(261,150) = 1`).

2. **Pillar 2 — WOWII Conjecture 184 in the `Delta(G^2) = n - 2` Regime**:
   - Audited `Wowii184DeltaNm2Obstruction.lean` under `Lean 4.36.0 --trust=0` (`rc = 0`). Identified three forensic gaps in the audited monograph: (a) its Python script only evaluated 5 rational `Fraction` expressions without running SAT; (b) `kc = 5` cells across `n = 8..14` sum to `1 + 2 + 3 + 4 + 5 + 6 + 7 = 28` rather than `27`; and (c) upstream `google-deepmind/formal-conjectures` already merged `WrittenOnTheWallII/GraphConjecture184.lean` (`PR #9791` and `PR #10520`, citing Mattia Calzavara 2026 [Zenodo 24658843](https://doi.org/10.5281/zenodo.24658843) and [Zenodo 24659187](https://doi.org/10.5281/zenodo.24659187)).
   - **Complete `n = 8..14` CEGAR-SAT Closure (`50/50` Cells UNSAT)**: Re-executed all `28` `kc = 5` cells (`6,273` connectivity-cut iterations) and all `22` `kc >= 6` cells (`76,286` iterations), closing all `50/50` residual `(n, kc, s)` cells (`82,559` total iterations, `0` counterexamples).
   - **Complete `n = 4..10` Connected-Graph Census (`11,989,760` Graphs) & Two OEIS-Absent Sequences**:
     - `|H_n|` (`n = 1..10`, connected graphs with `Delta(G^2) = n - 2`): `0, 0, 0, 0, 0, 2, 13, 187, 2864, 68099`.
     - `E_n` (`n = 1..10`, connected graphs with `Delta(G^2) = n - 2` and `b(G) = gamma_c(G) + 2`): `0, 0, 0, 0, 0, 2, 7, 45, 199, 945`.
   - **Asymptotically Sharp Infinite Extremal Family `W_n` (`n >= 6`)**: Blowing up the central edge of `P_6` into `K_{n-4}` yields `Delta((W_n)^2) = n - 2`, `gamma_c = 4`, `L_s = n - 4`, `b = 6`, `|B((W_n)^2)| = 2`, and exact slack `2 / (n - 1) -> 0+` for every `n >= 6`.

3. **Pillar 3 — Zarankiewicz `z(14, 20; 3, 3) <= 136` Residual Pure-RUP & Constructive Lean 4 Closure**:
   - Compiled `Zarankiewicz14x20W137Upper136SoundnessFast.lean` under `Lean 4.36.0 --trust=0` (`rc = 0`, 34 `#print axioms` checks) and verified `Core_P1_4x14.lrat` (`57` RUP steps), `Core_P4_8x15.lrat` (`257` RUP steps), and `Core_P5_8x5.lrat` (`248` RUP steps) with zero RAT steps via an independent C++17 LRAT checker, symmetry-free cardinality SAT, and Roman (1975) DOI `10.1016/0097-3165(75)90007-2`.
   - Eliminated external SAT reliance on all three cores via constructive Pure-Init Lean 4 proofs (`core_p1_4x14_unsat_constructive`: `13 <= 12 -> False`; `core_p5_8x5_unsat_constructive`: `20 <= 16 -> False`; `core_p4_8x15_unsat_constructive`: `60 <= 56 -> False`).

## 2. Reproducibility

- Pure-stdlib Python verifier (`python3 -O` safe): `python3 -O konu4_coi0_oeis92243_wowii184_zar14x20_20261221/verify_coi0_three_pillars_20261221.py`
- Unit tests: `python3 -W error::DeprecationWarning -m unittest tests/test_coi0_oeis92243_wowii184_zar14x20_20261221.py -v`
- Pure-Init Lean 4.36.0 soundness suite (20 constructive theorems): `lean --trust=0 -DwarningAsError=true formal/Coi0Oeis92243Wowii184Zar14x20Soundness20261221.lean`
