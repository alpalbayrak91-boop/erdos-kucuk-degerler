# Erdős Problem #864 ("Sets with at most one repeated sum"): Exact Sequences, Counterexamples, Large-N Constructions, and Lean 4 Universal Bounds

**Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID `0009-0008-9737-4477`  
**Package:** `KOMUTAN-DALGA-20261220-06-alchengtang7` (`KONU-4-ONCU-ARGE-VITRIN`, model: `Neon`)  
**Date:** 2026-12-20  

## 1. Problem Definition & Upstream Audit

Erdős Problem #864 (Erdős–Freud 1991) asks for the maximum size $f(N)$ of a subset $A \subseteq \{1, \dots, N\}$ such that at most one integer $n$ has more than one representation $n = a + b$ with $a, b \in A$ and $a \le b$.

- **Upstream formalization:** `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/864.lean` (commit `7db2ea3b91`, 2026-10-14, 132 lines). Both `erdos_864` (`research open`) and `erdos_864.variants.lower_bound` (`research solved`) remain open with `sorry` on `main`.
  - PR #8281 (open since 2026-11-25, author `laughingbear`) adds an external `formal_proof` link only for `erdos_864.variants.lower_bound`, not `erdos_864`.
- **OEIS A389182:** `https://oeis.org/A389182` (David Spencer 2025-10-23; Alper Ferudun 2026-07-12; last modified 2026-09-27). Published $f(1..80)$ agrees 100% with our jump points $g_{\le}(1..14)$.
- **7-Day Novelty Scan (2026-12-13 to 2026-12-20):**
  - Zenodo (`2026-12-18`): Reid Ryo Kawane, *Asymmetric Fejér Bounds, Mirror-Core Pairing, Complete Fourier Pseudouniformity, and Semidefinite Barriers for Erdős Problem 864* (v5, DOI `10.5281/zenodo.25365480`).
  - erdosproblemaday.com (`2026-12-15`): Reid Ryo Kawane `PARTIAL` submission (`https://erdosproblemaday.com/submissions`); problem status remains `OPEN` (`https://erdosproblemaday.com/problem/864`).
  - arXiv (`2026-12-13..2026-12-20`): 0 hits for `"at most one repeated sum"`, `"almost Sidon"`, or `"Erdős" + "864"`.
- **Known asymptotic bounds:** Lower bound $(2/\sqrt{3} + o(1))\sqrt{N} \approx 1.1547\sqrt{N}$ (Erdős–Freud 1991); elementary upper bound $(\sqrt{2} + o(1))\sqrt{N} \approx 1.4142\sqrt{N}$ (central repeated sum $s^* \sim N$ breaking $\sqrt{2}$ remains open).

## 2. Exact Sequences & OEIS Candidates (0 Hits in Local 392,167-Seq OEIS & Live `site:oeis.org`)

All sequences below were computed via exact branch-and-bound, cross-checked against brute force on small $N$, and independently verified by dual engines (`hub_sandbox_python` and `pari_gp`).

| Sequence | Definition | Exact Terms | Verification |
| :--- | :--- | :--- | :--- |
| $g_{\le}(1..14)$ | Minimal $N$ for size-$k$ subset of $\{1..N\}$ with at most one repeated sum ($a \le b$) | `1, 2, 3, 5, 7, 11, 15, 20, 25, 31, 39, 49, 59, 69` | Python + PARI/GP + A389182 jump match |
| $c_{\le}(1..25)$ | Number of subsets $A \subseteq \{1..N\}$ with at most one repeated sum ($a \le b$) | `2, 4, 8, 15, 27, 50, 89, 150, 244, 394, 631, 999, 1539, 2335, 3469, 5101, 7390, 10625, 15170, 21536, 30204, 42174, 58258, 79932, 108715` | Brute-force $N \le 15$ (Python), $N \le 14$ (PARI/GP) |
| $g_{\text{diff}}(1..11)$ | Minimal $N$ for size-$k$ subset of $\{1..N\}$ with at most one repeated positive difference $b-a$ ($a<b$) | `1, 2, 3, 6, 10, 17, 24, 32, 43, 55, 70` | Python + PARI/GP; beats Golomb $G(k)+1$ by `0,0,1,1,2,1,2,3,2,1,3` |
| $c_{\text{diff}}(1..20)$ | Number of subsets $A \subseteq \{1..N\}$ with at most one repeated positive difference | `2, 4, 8, 15, 26, 46, 80, 133, 210, 324, 494, 751, 1120, 1656, 2408, 3455, 4868, 6812, 9448, 13041` | Brute-force $N \le 15$ (Python), $N \le 14$ (PARI/GP) |
| $g_{<}(1..10)$ | Minimal $N$ under strict distinct-element sum rule ($a < b$) | `1, 2, 3, 4, 7, 9, 13, 18, 25, 30` | First diverges from $g_{\le}$ at $k=4$ (`[1,2,3,4]`) |
| $g_{m2}(1..10)$ | Minimal $N$ under multiplicity $\le 2$ cap on the single repeated sum | `1, 2, 3, 5, 9, 14, 22, 29, 41, 51` | First diverges from $g_{\le}$ at $k=5$ (`9` vs `7`) |

### Structural Findings
1. **100% Palindromicity for $k = 1..14$:** Across all 34 reflection-equivalence classes of optimal witnesses for $g_{\le}(1..14)$ (counts `1, 1, 1, 1, 1, 3, 2, 3, 1, 1, 1, 8, 6, 3`), every single optimal set is palindromic ($A = (g(k)+1) - A$) with repeated sum $s^* = g(k) + 1$ and multiplicity $m(s^*) = \lceil k/2 \rceil$ for $k \ge 3$.
   - $k = 14$ witness ($N = 69$): `[1, 2, 8, 10, 13, 23, 27, 43, 47, 57, 60, 62, 68, 69]`.
2. **Difference Analogue Multiplicity:** For $g_{\text{diff}}(3..11)$, every optimal witness has repeated-difference multiplicity $m(d^*) = 2$.
   - $k = 11$ witness ($N = 70$): `[1, 3, 10, 14, 20, 32, 46, 47, 62, 67, 70]` ($d^* = 15, m = 2$).

## 3. Specification Sensitivity & Reflection Counterexamples

- **Strict ($a < b$) vs. Inclusive ($a \le b$):** First diverges at $k = 4$: $A = \{1,2,3,4\}$ has only one repeated strict sum ($5 = 1+4 = 2+3$), but three repeated inclusive sums ($4, 5, 6$).
- **Multiplicity Cap ($m \le 2$) vs. Uncapped:** First diverges at $k = 5$: the unique optimal $k=5, N=7$ witness $\{1,2,4,6,7\}$ has $m(8) = 3$, forcing $g_{m2}(5) = 9$.
- **Naive Reflection Failure (`C = 2M + 1` or `2M`):**
  - Smallest counterexample ($a \le b$): $M = 4, S = \{1,3\}, C = 8 \implies A = \{1,3,5,7\}$ has 3 repeated sums (`6, 8, 10`).
  - Smallest counterexample ($a < b$): $M = 5, S = \{1,3,4\}, C = 10 \implies A = \{1,3,4,6,7,9\}$ has 3 repeated sums (`7, 10, 13`).
- **Exact Necessary & Sufficient Algebraic Condition:** For a Sidon set $S$ with $2s < C$ for all $s \in S$ ($|S| \ge 2$), $S \cup (C - S)$ satisfies `HasAtMostOneRepeatedSum` if and only if no $a+b+c+d = 2C$ ($a+b \neq C$) and $C \notin \{a+b+d-c : a,b,c,d \in S, c \neq d\}$ (verified with 0/369 mismatches; sufficient condition $3s < C$ is formally proved in Lean 4).

## 4. Large-N Constructions (Singer / Bose–Chowla / SA)

- **Full Singer reflection ($q = 199$):** $N = 106{,}765$, $|A| = 400$, $|A|/\sqrt{N} = 1.224181$ ($C_{\min}/M \approx 2.765 < 3$, showing the $3M$ threshold is not tight for Singer sets).
- **Target-$N$ Bose–Chowla ($q = 193$):** $N = 100{,}000$, $|A| = 372$, $|A|/\sqrt{N} = 1.176367$ ($101.88\%$ of $2/\sqrt{3}$).
- **Singer($q=61$) + extension ($N = 10{,}000$):** $|A| = 123$ (61 reflected pairs + 1 unpaired element), $|A|/\sqrt{N} = 1.230000$.
- **Simulated Annealing vs. Algebraic Reflection:** SA beats simple reflection at $N = 50$ ($|A| = 12, 1.697056$), ties at $N = 100$ ($16$) and $N = 200$ ($20$), and falls behind Singer+extension at $N = 500$ ($29$ vs. $30$) and $N = 1000$ ($36$ vs. $42$).

## 5. Formal Verification & Dual-Engine Receipts

- **Lean 4 (`Erdos864UniversalBounds.lean`):** Quantified universal theorems over all `A : Finset ℕ` and `N : ℕ` (no `decide`), matching `864.lean` definitions verbatim: subset heredity, translation invariance, Sidon embedding, universal bound `#A * #A ≤ 4 * N` and `(#A : ℝ) ≤ 2 * Real.sqrt N`, and exact algebraic reflection sufficiency + cardinality `2 * #S`.
- **Engine 1 (`verify_erdos864.py` via `hub_sandbox_python`):** `job_id=k4_erdos864_verify_20261220`, `exit_code=0`, `ALL_HUB_PYTHON_CHECKS_PASSED`.
- **Engine 2 (`pari_gp` via `math_motor_calistir`):** `returncode=0`, `sure_ms=1510`, `kod_sha256_16=71290897b2d61f2f`, `cikti_sha256_16=e755e346a8fa7985`, independently confirming $c_{\le}(1..14)$, $c_{\text{diff}}(1..14)$, $k=14$ witness, $k=11$ difference witness, and `ce1_le` failure.
