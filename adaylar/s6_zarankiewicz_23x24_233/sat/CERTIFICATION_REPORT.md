# z(23,24;3,3) ≤ 233, the pairs (2,9), (2,10), (2,11): referee check and DRAT certificates

Referee: Claude (independent check), 2 December 2026. Working directory: `(local working directory)/`.
What I checked: `eg_f6/zar/INDIRGEME_A2.md`, `zar_a2.py`, `zar_a2.log`, Lemma 3.1 of the paper, the earlier referee report, and `zar_15cift_SONUC_v2.md`.
I did not reuse any of the author's code.

## 1. Hand reduction (Steps 1–3): CORRECT

I re-derived every step from the stated facts and checked each lemma's hypothesis against the wording of Lemma 3.1 (`albayrak_zarankiewicz_233_242.tex`, l. 106–115).

- **Step 1.** T3: "Every long column (c_j ≥ 11) meets at most 9 high rows …, and if h_j ∈ {8,9} then W_j ≤ 9."
  - With a = 2 a column meets at most 9 high rows and at most 2 nine-rows, so a long column has c_j = 11, contains both 9-rows (so it lies in U) and has h_j = 9.
  - Then W_j ≤ 9. Each of the nine high rows contributes at least 1 to W_j, so all nine have degree exactly 10. ✓ (point i)
  - D5 then gives exactly b − 6 eleven-columns, all in U. Every other column of X has degree 10. ✓
- **Consequence 3 (capacity of U).** Rows 0 and 1 have supports P0, P1 ⊆ X (D2), so their common set is exactly U. D3 gives 10k + (b − 6) ≤ 2k + 42, i.e. 8k ≤ 48 − b.
  - D3 is just K33-freeness plus the column degrees: every third row has at most 2 ones in S. ✓
- **Lemma D, b = 11.** k ≥ 18 − 13 = 5, and also k ≥ b − 6 = 5. Capacity gives k ≤ 37/8, i.e. k ≤ 4. Contradiction ✓ (point ii)
- **b = 10:** k = 4, U = the four 11-columns, P0 ∪ P1 = X. **b = 9:** k ∈ {3, 4}. For k = 4 there is one 10-column in U and one column outside P0 ∪ P1. ✓
- **Row profile.** The 21 high rows have total degree 216, so their total excess is 6.
  - R1 ("every long row meets at most 5 high columns") means a row of degree 10 + e has at least e + 5 ones in C9.
  - T1 (W_j ≤ 13): a 9-column contains no 9-row (D2), so all nine of its rows are high and W_j = 9 + (long excess), hence long excess ≤ 4.
  - Double counting over the 9-columns gives Σ e_i(e_i + 5) ≤ 4b ✓ (point iv).
  - I listed all 11 partitions of 6. Only (1^6) survives for b = 9; (1^6), (2,1^4), (2^2,1^2) survive for b = 10. **Exactly five cases remain** ✓ (point iii)
- **T2 for 10-columns.** h = 10 − (number of 9-rows in the column) ∈ {8, 9, 10}, which is inside T2's hypothesis {7,…,10}. W = h + long excess ≤ 12 ✓
- **R2.** It is used only for high rows with at least 5 ones in X, which is exactly its hypothesis ✓

Gaps: none of substance. Two presentation remarks:
- (a) The note's fact list is missing the paper's caveat that R1/R2 completions were only counted by the earlier referee. The coordinator reports that these completions have now been re-run (`eg_f6/zar/rerun_R1.log`). I did not see that run myself.
- (b) Step 1 silently uses c_j ≤ h_j + (number of 9-rows). This is trivial but worth one sentence.

## 2. The author's model `zar_a2.py`: every constraint is sound (none too strong)

| constraint | verdict |
|---|---|
| rows 0, 1 fixed to U11∪U10∪A0 and U11∪U10∪A1 | WLOG: free column permutation inside X; the classes are dictated by Steps 1–3 ✓ |
| exact row degrees (2×9, profile, rest 10) and column degrees per class | follows from Steps 1–3 ✓ |
| long rows: x = 0 on U11 (T3) | ✓ |
| long rows: ≤ 5 ones in X (R1) | ✓ |
| T1: long excess ≤ 4 in each 9-column | ✓ |
| T2: long excess ≤ 12 − h in each 10-column, h computed from rows 0, 1 | ✓ |
| R2: reified s ≥ 5 ⇒ Σ_X (c_j − 9) x ≤ 8, applied to rows 2..22 (all of them high) | ✓ |
| pair capacity Σ (c_j − 2)·[both rows] ≤ 42 | redundant consequence of K33 + column degrees ✓ |
| K33: each row triple shares at most 2 columns | ✓, but **weaker than intended**: `if i1==0 and i2==1: continue` also skips every triple (0,1,i3). This is a harmless relaxation; it can only make UNSAT harder to reach, never produce a false UNSAT |
| `lex_leq` | implementation checked: the eq/neq chain means exactly "A ≤lex B" ✓ |
| double-lex symmetry breaking (rows inside degree classes, columns inside the 6 classes) | sound, see the argument in §3 ✓ |

The author's verdicts are CP-SAT outputs without proofs. My certificates in §3 replace them.

## 3. Independent CNF encoding and certificates

**Encoder** (`enc.py`, written from scratch).
- Variables: x_ij for rows 2..22 × 24 columns. Rows 0 and 1 are boolean constants.
- Cardinality: my own totalizer with both directions (o_t ⇔ sum ≥ t), truncated at K. It encodes the exact row and column degrees.
- K33: for every row triple and every column, an auxiliary y ≥ AND(three cells), and at most 2 of the 24 y's are true. y occurs only in that AND clause and inside the at-most-2, so the CNF is equisatisfiable with "no three rows share three columns". All 1771 triples are encoded, including those containing rows 0 and 1.
- Lemma families (each can be switched off):
  - T3: unit clauses;
  - R1: totalizer;
  - T1, T2: clauses forbidding every minimal over-weight set of long rows;
  - R2: totalizers on s (ones in X) and t (ones in 11-columns), forbidding s ≥ s′ together with t ≥ 9 − s′ for s′ = 5..9.
- Symmetry breaking: double-lex. For rows i < i′ of the same degree, row i ≤lex row i′. For columns j < j′ of the same class (C9, U11, U10, A0, A1, Y), column j ≤lex column j′, comparing top to bottom.
  - **Soundness argument.** Every constraint is invariant under G = ∏Sym(row degree classes) × ∏Sym(column classes). Rows 0 and 1 are constant on each column class. Take the lexicographically smallest member of an orbit, flattened row by row.
    - If row i >lex row i′, swapping them gives a smaller member.
    - If column j >lex column j′ (j < j′), let r be the first row where they differ. Swapping the two columns leaves rows above r unchanged and changes entry (r, j) from 1 to 0, so the result is smaller.
    - So the minimum satisfies both families of constraints.
  - The lex encoding is equisatisfiable with exact A ≤lex B: the prefix-equal variable is forced only when the prefix is equal, and it occurs only negatively elsewhere.

**Solver and checker.**
- CaDiCaL 2.1.2: `(local path)`, binary DRAT output.
- drat-trim built from github.com/marijnheule/drat-trim, commit 2e3b2dc.
- Driver: `run.py` and `main_run.py`. Each run ran single-threaded under `nice -n 10` on a machine with load 45–160.

**Five cases, full model** (all families T3, R1, T1, T2, R2, plus symmetry breaking):

| case (b, k, profile) | vars / clauses | result | solve wall | proof (binary DRAT) | drat-trim | CNF sha256 | proof sha256 |
|---|---|---|---|---|---|---|---|
| (9, 3, 11^6) `full_b9_k3_1x6` | 132278 / 477169 | UNSAT | 126.1 s | 20.0 MB | **s VERIFIED** (80.5 s) | 9dc5f4b9…9539e0 | 4c4ed95e…32cbc9 |
| (9, 4, 11^6) `full_b9_k4_1x6` | 132273 / 477233 | UNSAT | 47.8 s | 15.5 MB | **s VERIFIED** (20.8 s) | e5c139e3…f40850 | 75417424…1577b |
| (10, 4, 11^6) `full_b10_k4_1x6` | 132281 / 476869 | UNSAT | 24.5 s | 13.5 MB | **s VERIFIED** (11.4 s) | 2441cc80…84419e | 321f4a0b…484419e |
| (10, 4, 12·11^4) `full_b10_k4_2_1x4` | 132211 / 476435 | UNSAT | 49.6 s | 13.9 MB | **s VERIFIED** (21.6 s) | 39a666ae…3210bf | da61bbdc…3cbc9 |
| (10, 4, 12²·11²) `full_b10_k4_2x2_1x2` | 132165 / 476113 | UNSAT | 7.7 s | 2.3 MB | **s VERIFIED** (8.8 s) | ed5e016b…d8be5be | 9949b8ef…70699 |

- The full hashes are in `logs/full_<case>.json`.
- CNFs: `cnf/full_<case>.cnf` and `.cnf.gz`. Each can be regenerated with `python3 enc.py <case> out.cnf`.
- Proofs: `proofs/full_<case>.drat`. Re-check with `tools/drat-trim/drat-trim cnf/X.cnf proofs/X.drat`.
- Clause families per CNF: deg ≈ 26.3k, k33 ≈ 439.9k, T3 16–24, R1 920–1494, T1 20–60, T2 30–180, R2 6.4–6.7k, sb 2.5–2.7k (`enc.py` prints them).

## 4. Controls (all passed; `logs/tests.log`, `logs/controls.log`)

- **Unit tests** (`tests.py`): 648,136 checks, 0 failures. They cover:
  - the totalizer and `card` for every n ≤ 8, every (lo, hi) and every assignment, including the forced output values; `card` with constants mixed in;
  - `lex_leq` for n ≤ 5 with constants;
  - weighted at-most for n ≤ 6;
  - K33 on 3000 random small matrices against brute force;
  - each lemma family on 400 random 23×24 matrices per case: the CNF with x fixed is SAT exactly when an independent evaluator says the matrix satisfies the constraint. Both outcomes occurred, except T3, which is a set of unit clauses.
- **Small squares.** My own brute force (`bf/zbf.c`, no SAT solver) gives z(3)=8, z(4)=13, z(5)=20, z(6)=26.
  - The encoder is SAT at 13, 20 and 26; each model passes the separate checker `check_matrix.py`.
  - It is UNSAT at 14, 21 and 27, with drat-trim "s VERIFIED".
  - Both results hold with and without full double-lex.
- **The 230-one 23×24 matrix** (circulant with support {0,1,2,3,5,8,11,13,17,18}, row 0 or row 7 deleted), using its own degrees and no lemmas:
  - injected: SAT;
  - a double-lex-sorted copy injected with symmetry breaking on: SAT;
  - only 12 rows fixed, solver completes the rest with symmetry breaking on: SAT (38 s and 4 s);
  - **case-like test** — two witness rows as constant rows 0 and 1, columns classed by (degree, row 0, row 1), symmetry breaking on, 12 rows fixed: SAT (83 s and 32 s). All models passed the brute-force checker.
- **Mutation:** the witness plus one extra one that creates a K33 is UNSAT, drat-trim VERIFIED.
- **Not completed:** "case CNF without the K33 clauses must be SAT".
  - The direct solver run did not finish within its time limit under the machine load.
  - The replacement test `noK33_control.py` is written but was not run (thread budget). It finds a semantic solution with CP-SAT, sorts it to a double-lex representative and injects it.
  - So it is **not shown** that the non-K33 part of each case CNF is satisfiable. This does not affect soundness: every family was tested semantically and the symmetry breaking is proved sound. It only affects how informative the ablation is.

## 5. Ablation

- "none" = degrees + rows 0, 1 + K33 + symmetry breaking, with **no** T3/R1/T1/T2/R2 clauses.
- The three cases b9_k3, b9_k4 and b10_k4_1x6 are running **unattended**:
  - logs `logs/none_<case>.out` and `.json`, proofs `proofs/none_<case>.drat`;
  - at the time of writing: about 14 CPU-min each and still UNKNOWN; proofs about 0.43 GB each and growing;
  - 30000 s wall limit; `disk_guard.sh` kills them if free disk on / falls below 4 GB;
  - `main_run.py` runs drat-trim automatically if a result is UNSAT.
- The "T3,R1,T1" variant (no T2, no R2) is being run by the coordinator in `zar24/sat3`. I did not repeat it.
- What is known so far: with all five families, every case is UNSAT within minutes. Without them, none of these runs has finished after 14 CPU-min. So **the lemma families are load-bearing for speed**; it is not yet known whether they are needed for the result itself.

## 6. What remains unverified / taken on trust

- Davies's values z(22,23) = 216 and z(23,23) = 225 (used in D1 and D2), and Davies's Proposition 7.
- R1, R2, T1, T2, T3 themselves. I re-ran none of them: T1–T3 were re-run by the earlier referee, and R1/R2 completions by the coordinator according to its message. All are program outputs, not certificates.
- The elimination of the other 453 pairs, and Lemma A and Lemma C (not part of this task).
- The binaries: CaDiCaL comes from the Lean toolchain. drat-trim was built from source, but the checker itself is trusted.
- The ablation runs (§5) and the no-K33 consistency control (§4).

A2 CASES CERTIFIED-UNSAT (given R1,R2,T1,T2,T3)
