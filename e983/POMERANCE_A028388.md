# Erdos Problem #983: Pomerance N=5 (n=120) & N=7 (n=288) Certificates and OEIS A028388

## Overview

This package extends the `e983/` exact Z3 computations (`n = 2..46`) with formal Lean 4.36.0 and dual-method Python certificates for the Pomerance good-prime counterexample thresholds `N = 5` (`p_5 = 11`, `n = 120`) and `N = 7` (`p_7 = 17`, `n = 288`), together with local OEIS 2026-01 verification of `A028388` and its divergence from `A046869` at `p_22 = 79`.

## Primary References

- Erdos Problem #983: https://www.erdosproblems.com/983
- Google DeepMind `formal-conjectures`: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/983.lean
- OEIS A028388 (Good primes, version 2): https://oeis.org/A028388
- C. Pomerance, *The prime number graph*, Math. Comp. 33 (1979), 399-408: https://math.dartmouth.edu/~carlp/PDF/paper19.pdf
- P. Erdos, *Some applications of graph theory to number theory* (1970), 136-145: https://www.renyi.hu/~p_erdos/1970-20.pdf

## Exact Threshold Table (OEIS A028388)

| N | p_N (A028388) | n = p_N^2 - 1 | pi(n) | isqrt(n) | pi(isqrt(n)) | |A| = pi(n)+1 | f(pi(n)+1, n) | 2*pi(sqrt(n)) - f | 2*pi(n) - f | GF(2) Rank / Nullity | Subset Verification |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
| 3 | 5 | 24 | 9 | 4 | 2 | 10 | 5 | -1 | 13 | 9 / 1 | 2^5 = 32 (exhaustive) |
| 5 | 11 | 120 | 30 | 10 | 4 | 31 | 9 | -1 | 51 | 30 / 1 | 2^9 = 512 (exhaustive) |
| 7 | 17 | 288 | 61 | 16 | 6 | 62 | 13 | -1 | 109 | 61 / 1 | 2^13 = 8192 (exhaustive) |
| 10 | 29 | 840 | 146 | 28 | 9 | 147 | 19 | -1 | 273 | 146 / 1 | Analytic + GF(2) |
| 12 | 37 | 1368 | 219 | 36 | 11 | 220 | 23 | -1 | 415 | 219 / 1 | Analytic + GF(2) |
| 13 | 41 | 1680 | 263 | 40 | 12 | 264 | 25 | -1 | 501 | 263 / 1 | Analytic + GF(2) |

## Lean 4.36.0 Certificate Breakdown

File: `formal/Erdos983PomeranceA028388Soundness.lean` (Pure Init Lean 4.36.0, 34 theorems, no `sorry`, no custom axioms, no `set_option`, no Mathlib).

- **General inductive path proofs (`thm27`..`thm31`):** Proved by induction on `k : Nat` for ALL path lengths `k`, establishing `totalSmooth f k <= vCount f k` for every proper subset of path vertices and `vCount f k < totalSmooth f k` for the full path.
- **Linear arithmetic (`omega`) proofs (`thm22`..`thm26`, `thm34`):** Pomerance good-prime inequalities for `N = 3, 5, 7`, non-good counterexamples `N = 4, 6`, `A046869` vs `A028388` divergence at `p_22 = 79`, and outside-prime additive bound.
- **Finite computational checks (`decide`) (`thm01`..`thm21`, plus numeric evaluation inside `thm32`..`thm33`):** Exact `primePi`, `natSqrt`, path primality/distinctness, edge bounds `<= 120` and `<= 288`, witness cardinalities `31` and `62`, and combined lower/upper pinch for `n = 120` (`f = 9`) and `n = 288` (`f = 13`).

## Reproduction

```bash
lean --trust=0 -DwarningAsError=true formal/Erdos983PomeranceA028388Soundness.lean
python3 tools/erdos983_pomerance_a028388_audit.py
python3 -W error::DeprecationWarning -m unittest discover -s tests -p "test_erdos983_pomerance_a028388_audit.py" -v
```
