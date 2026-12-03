# N_sym_diff(14) = 80: Reflection-Symmetric Cyclic Difference Bases vs OEIS A004132

- **Package**: `STRAT-1E5A08489A` | **Topic**: `KONU-4-ONCU-ARGE-VITRIN` | **Account**: `alchengtang7`
- **Date**: `2026-12-03` | **Compute Cost**: `0.0000 USD` (sandbox VM CPU; `alp-bulut` CPU untouched)
- **OEIS References**: [OEIS A004132](https://oeis.org/A004132) (Modular postage stamp problem), [OEIS A102508](https://oeis.org/A102508) (`floor(m^2/2) + 1`)

## 1. Definition of `N_sym_diff(m)` and Relationship with OEIS A004132

For an integer `m >= 1` and modulus `N >= 1`:

1. A subset `M subseteq Z_N` of cardinality `|M| = m` is **reflection-symmetric** (mirror-symmetric) if there exists a shift `s in Z_N` such that `M = s - M (mod N)`, i.e., `x in M <=> (s - x) mod N in M` for all `x in Z_N`.
2. `M` is a **cyclic difference basis** (difference cover) of `Z_N` if `M - M = Z_N`.
3. `M` is a **modular 2-additive basis** (sum cover) of `Z_N` if `M + M = Z_N` (allowing `a + a`).
4. **`N_sym_diff(m)`** is the maximum integer `N >= 1` for which there exists a reflection-symmetric `m`-subset `M subseteq Z_N` satisfying `M - M = Z_N`.
5. **`A004132(m)`** ([OEIS A004132](https://oeis.org/A004132)) is the maximum integer `N >= 1` for which there exists an arbitrary (not necessarily symmetric) `m`-subset `M subseteq Z_N` satisfying `M + M = Z_N`.

### Exact Structural Equivalence on Reflection-Symmetric Sets

If `M = s - M (mod N)`, then:

`M - M = M - (s - M) = (M + M) - s (mod N)`.

Hence `M - M = Z_N` if and only if `M + M = Z_N`. This universally implies:

`N_sym_diff(m) <= A004132(m)` for all `m >= 1` (**KANITLI**, Lean 4 `mirror_sym_diff_cover_iff_add_basis`).

Furthermore, decomposing a reflection-symmetric `m`-subset into `f in {0, 1, 2}` fixed points and `p` conjugate pairs (`m = f + 2p`), all `f + p` unordered pairs `{x, s - x}` sum to `s (mod N)`, forcing at least `f + p - 1` collisions out of `C(m+1, 2)` unordered pair sums:

`N_sym_diff(m) <= C(m+1, 2) - (f + p) + 1 <= floor(m^2 / 2) + 1` (**KANITLI**, Lean 4 `sym_diff_upper_bound_arith`).

For `m = 14`, this gives the universal upper bound `N_sym_diff(14) <= floor(196 / 2) + 1 = 99`.

## 2. Exact Computation for `m = 14` (Three Independent Paths)

To avoid straining `alp-bulut` CPU, all heavy searches ran on the isolated sandbox VM CPU (`0.0000 USD`; Colab Pro/Ultra was not needed because exact unpruned verification completed in `0.692s`):

1. **Exact 128-bit Bitmask Unpruned Exhaustive Search (modulo exact unit-orbit symmetry)**:
   - Enumerated all reflection-symmetry classes for even `m = 14`:
     - Odd `N`: `(s=0, f=0, k=7)`.
     - Even `N`: `(s=0, f=2, base={0, N/2}, k=6)`, `(s=0, f=0, k=7)`, and `(s=1, f=0, k=7)`.
   - Symmetry reduction: Under `u in Z_N^*` (for `s = 0`) and `<x -> u*x + (1-u)/2, x -> x + N/2>` (for `s = 1`), the minimum pair-gcd `g = gcd(a, N)` (or `gcd(b-a, N)`) maps onto a single canonical representative per divisor `g | N`.
   - **Result**: All `19` moduli `N = 99, 98, ..., 81` are **UNSAT** (`31,861,902` internal nodes, `0.692s` total without cardinality pruning). At `N = 80`, **SAT** is found in `0.000066s` (`921` nodes):
     - Canonical witness (`s = 0, f = 2`): `[0, 1, 3, 9, 20, 25, 33, 40, 47, 55, 60, 71, 77, 79]`.
   - Cross-check: The same C++ solver reproduces all known values `m = 2..13` (`[3, 5, 9, 13, 19, 21, 30, 35, 43, 51, 63, 67]`) identically.
2. **Independent OR-Tools CP-SAT (`tools/nsymdiff_a004132_m14_solver.py`)**:
   - At `N = 80`: **SAT** in `0.349s`, finding an independent reflection-symmetric witness (`s = 0, f = 2`): `[0, 11, 15, 20, 23, 33, 39, 40, 41, 47, 57, 60, 65, 69]`.
   - At `N = 81..85` (without unit-orbit symmetry breaking): `UNKNOWN` under `15s` timeout per modulus.
3. **Independent Unrestricted (Non-Symmetric) C++ Tabu Search for General `A004132(14)`**:
   - Searched arbitrary `14`-subsets `M subseteq Z_N` with `M + M = Z_N` (no symmetry constraint).
   - At `N = 80`: **SAT** in `0.237s`, automatically converging to a reflection-symmetric witness (`s = 34, f = 2`): `[0, 4, 6, 12, 17, 22, 28, 30, 34, 36, 37, 57, 77, 78]`.
   - At `N = 81..85` (`60` restarts x `4000` steps each): `0` solutions found (`best_miss = 2` for `N = 81, 82, 83, 85`; `best_miss = 3` for `N = 84`).

## 3. Comparison with OEIS A004132

| `m` | `N_sym_diff(m)` | OEIS A004132 | `floor(m^2/2)+1` | Gap (`UB - N`) | Status |
|---:|---:|---:|---:|---:|---|
| 2 | 3 | 3 | 3 | 0 | Match (KANITLI) |
| 3 | 5 | 5 | 5 | 0 | Match (KANITLI) |
| 4 | 9 | 9 | 9 | 0 | Match (KANITLI) |
| 5 | 13 | 13 | 13 | 0 | Match (KANITLI) |
| 6 | 19 | 19 | 19 | 0 | Match (KANITLI) |
| 7 | 21 | 21 | 25 | 4 | Match (KANITLI) |
| 8 | 30 | 30 | 33 | 3 | Match (KANITLI) |
| 9 | 35 | 35 | 41 | 6 | Match (KANITLI) |
| 10 | 43 | 43 | 51 | 8 | Match (KANITLI) |
| 11 | 51 | 51 | 61 | 10 | Match (KANITLI) |
| 12 | 63 | 63 | 73 | 10 | Match (KANITLI) |
| 13 | 67 | 67 | 85 | 18 | Match (KANITLI) |
| **14** | **80** | **Not yet listed (`>= 80`)** | **99** | **19** | **`N_sym_diff(14)=80` KANITLI; `A004132(14)=80` ACIK** |

OEIS A004132 (checked live on `https://oeis.org/A004132`, last modified Oct 4, 2026, and local OEIS 2026-01 snapshot) currently ends at `a(13) = 67`. Thus `N_sym_diff(14) = 80` gives a new verified lower bound `A004132(14) >= 80`.

## 4. Proof Draft & Lean 4 Formalization for Both Directions

File: `formal/NSymDiffA004132M14Soundness.lean` (pure-Init Lean 4, compiled with `exit_code = 0`, zero warnings, no `sorry`, no `native_decide`).

- **Forward Direction (`N_sym_diff(m) <= A004132(m)`) — KANITLI (universal)**:
  Proved structurally in `mirror_sym_diff_cover_iff_add_basis` (axioms: `[propext, Classical.choice, Quot.sound]`).
- **Reverse Direction (`A004132(m) <= N_sym_diff(m)`) — Partial Analytic Proofs + Open Conjecture**:
  - `m = 2`: **KANITLI** universally via `pair_always_reflection_symmetric`: every 2-element subset `{a, b} subseteq Z_N` is reflection-symmetric with shift `s = (a + b) mod N`, so `A004132(2) <= N_sym_diff(2)`.
  - `m = 3`: **KANITLI** universally via `mod6_triple_sum_parity_obstruction`: for any `{a, b, c} subseteq Z_6`, the sum of all 6 unordered pair sums is `4(a+b+c) = 0 (mod 2)`, whereas `0+1+2+3+4+5 = 15 = 1 (mod 2)` (`!= 3 mod 6`), so no 3-subset covers `Z_6`; combined with `N_sym_diff(3) >= 5`, this proves `A004132(3) <= 5 = N_sym_diff(3)`.
  - General `m >= 4`: **ACIK**. A general proof of `A004132(m) <= N_sym_diff(m)` would require showing that every optimal modular 2-additive basis modulus can be realized by a reflection-symmetric set (or finding a counterexample `m` where an asymmetric basis beats `N_sym_diff(m)`).
- **Finite Witness Certificates (explicitly `decide` only, NOT general proofs)**:
  `witness_m14_N80_canon`, `witness_m14_N80_cpsat`, and `witness_m14_N80_tabu` (0 axioms) verify all three independent `m = 14, N = 80` witnesses.

## 5. Final Verdicts

- **`N_sym_diff(14) = 80`**: **KANITLI** (verified witnesses at `N = 80` + unpruned exhaustive UNSAT proof for all `N in [81, 99]` + universal Lean bound `N <= 99`).
- **`A004132(14) >= 80`**: **KANITLI** (corollary of `N_sym_diff(14) = 80` and universal theorem `N_sym_diff(m) <= A004132(m)`).
- **Reverse inequality `A004132(m) <= N_sym_diff(m)` (general `m`) and `A004132(14) = 80`**: **ACIK** (unrestricted `m = 14, N in [81, 105]` space has not been exhaustively ruled out; Tabu search found 0 solutions for `N = 81..85` with `best_miss >= 2`).
