# Erdos Problem 1052: Unitary Perfect Numbers and Primitive Unitary Non-Deficient Sequences

Reproducible exact-arithmetic verification suite for Erdos Problem 1052 (unitary perfect numbers, UPNs) and primitive unitary non-deficient (PUND) counting sequences.

## Verified Results

1. **3-Free Unitary Perfect Number Lower Bound (`erdos1052_audit.py`)**
   - Exact rational `Fraction` dynamic programming over odd primes `p <= 100,000` (`q_cut = 7477`, 478 primes).
   - `a = 240` is strictly infeasible (`dp[241] ~= 1.999251 < 2^241 / (2^240 + 1)`).
   - First feasible even 2-adic valuation: **`v_2(n) >= 242`** (`dp[243] ~= 2.000566`).
   - Exact component count bound: `prod_{i=1}^{142} (1 + 1/q_i) < 2^243 / (2^242 + 1)`, proving `r >= 143` odd prime-power components and **`n > 10^466`** (467 decimal digits).

2. **Exact Primitive Unitary Non-Deficient Count `P_unit(7)` (`pund_k7_exact.cpp`)**
   - Exact Meissel-Lehmer `pi(x)` + prime-power counter `Pi_pp(x)` in C++17.
   - `P_unit(1..7) = [0, 1, 3, 30, 916, 261941, 12779469173]`.
   - `UPN(1..7) = [0, 1, 2, 0, 1, 0, 0]`.
   - Cross-validated identically at two sieve cutoffs (`5,000,000` and `1,000,000`; `325,264` 6-prefixes, zero overflow, max upper bound `20,661,006,182`).

3. **Five OEIS-Absent Sequences (`OEIS_SUBMISSION_DRAFTS.txt`)**
   - **Seq-1**: Number of primitive unitary non-deficient numbers with `omega(m) = n`: `0, 1, 3, 30, 916, 261941, 12779469173`.
   - **Seq-2**: Number of primitive unitary abundant numbers (A302573) with `omega(m) = n`: `0, 0, 1, 30, 915, 261941, 12779469173`.
   - **Seq-3**: Primitive unitary non-deficient numbers (union of A002827 and A302573): `6, 60, 70, 90, 840, 924, 1092, 1386, 1428, 1430, 1596, 1638, 1870, 2002, 2090, 2142, 2210, 2394, 2470, 2530, 2970, 2990, 3190, 3230, 3410, ...`.
   - **Seq-4**: `prime(n)`-smooth primitive unitary non-deficient counts (`n = 1..12`): `0, 1, 3, 5, 17, 48, 115, 289, 859, 2399, 6868, 20671`.
   - **Seq-5**: Primitive unitary non-deficient numbers with greatest prime factor `gpf(m) = prime(n)` (`n = 1..12`): `0, 1, 2, 2, 12, 31, 67, 174, 570, 1540, 4469, 13803`.

4. **Negative Branching Diagnostic for `v_2(n) = 18` (`v2_18_audit.cpp`, `v2_18_exact_tree.cpp`)**
   - Without fixing `5^4`, naive saturated-budget branching produces `2,447` open branches exceeding `opp_limit = 200,000` (max `qmax = 48,263,826`) in the first `50,001` nodes (`75.8%` with `free_slots = 1` and 4-7 unfixed forced primes).
   - Binary `opens/excl` tree closes `a in {1,2,6,15,17}` in `< 2 ms`, reaches `856,837` nodes at `a = 12`, and stalls at `2,000,001` nodes on `a = 14`.
   - Closing `v_2(n) in {18, 20, 22, 24}` requires forced-prime-first branching combined with Simon factoring / segmented scan for the last two components.

## Quick Reproduction

```bash
cd erdos1052
g++ -O3 -std=c++17 pund_k7_exact.cpp -o pund_k7_exact
./pund_k7_exact
python3 -O erdos1052_audit.py
```
