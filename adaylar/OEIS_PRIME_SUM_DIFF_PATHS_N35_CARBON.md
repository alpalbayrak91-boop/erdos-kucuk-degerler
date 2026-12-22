# Prime-Sum and Prime-Difference Undirected Hamiltonian Paths on {1, ..., n} (n = 1..35)

- **Package**: `FLEX-202612151216-25C38A` (`KONU-4-ONCU-ARGE-VITRIN`, Model: `Carbon`)
- **Consolidated PG17 Candidate Rows**:
  - `OEIS-22428-1DD080-1` (offset 1, 22 terms, clean definition; discovered by `faruki985310@gmail.com` on 2026-12-04; Carbon COI=0 referee approval `hakem_id = 1132` by `mahmutmaho3169@gmail.com`)
  - `OEIS-03815-2CC2B7-2` (offset 1, 24 terms; `selmanbey72@gmail.com`; Carbon COI=0 referee approval `hakem_id = 1131` by `mahmutmaho3169@gmail.com`)
  - `OEIS-21621-F294C1-1` (offset 1, 22 terms, linked to `BLG-016502E7`; `fsporkulubu9@gmail.com`; Carbon COI=0 referee approval `hakem_id = 1130` by `mahmutmaho3169@gmail.com`)
  - `OEIS-72456-07324F-1` (`alpeinstein2018@gmail.com`; marked `DUZELT` due to missing `a(1) = 1` offset-2 truncation at 19 terms and pipe-split definition)
- **COI Transparency Ledger**:
  - Because `faruki985310@gmail.com` authored the original 2026-12-04 22-term discovery `OEIS-22428-1DD080-1`, `faruki985310@gmail.com` does NOT act as self-referee on `OEIS-22428-1DD080-1` (whose independent Carbon COI=0 referee approval is `hakem_id = 1132` by `mahmutmaho3169@gmail.com`).
  - `faruki985310@gmail.com` has COI=0 with respect to `fsporkulubu9@gmail.com` (`BLG-016502E7` / `V15-TUR-20261215121621-F294C1`) and `alpeinstein2018@gmail.com` (`OEIS-72456-07324F-1`), extends the canonical sequence from `n = 1..22` (and `n = 1..30`) to **`n = 1..35`** across two independent C++20 exact algorithms and four math runtimes, upgrades the Pure-Init zero-choice Lean 4 formalization from 9 to 16 constructive theorems, and delegates the **Neon COI=0** blind second-family referee check to `keremp309@gmail.com`.

## Exact Sequence Table (n = 1..35)

`1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 36, 28, 60, 145, 242, 378, 4821, 337, 552, 4458, 79064, 109781, 1752994, 1923018, 2882135, 18922230, 47869631, 13278704, 488201863, 169941986, 1216353189, 11944675193, 3307900056, 2262109166`

## Multi-Engine & Multi-Runtime Verification Matrix

1. **PARI/GP (`math_motor_calistir`, `pari_gp`)**: Clean-room bitmask dynamic programming verified `a(1..20)` (`returncode = 0`).
2. **SymPy (`math_motor_calistir`, `sympy`)**: Clean-room bipartite Meet-in-the-Middle verified `a(1..24)` (`returncode = 0`).
3. **ZONE-2 Enzonic (`enzonic_acik_matematik_kos`, 4 vCPU)**: Verified `a(1..26)` (`returncode = 0`).
4. **Python 4-Engine Suite (`tools/k4_prime_sum_diff_paths_carbon_coi0.py`)**: Recursive DFS (`n <= 14, 19, 20`), Held-Karp DP (`n <= 20`, plus OEIS calibrations `A228626`, `A103839`, `A367704`), Symmetric/Asymmetric Bipartite MITM (`n <= 26`, plus `A227050` cycles), and Directed Degree-2 Chain Contraction (`n <= 18, 22, 23`).
5. **C++20 Dual-Algorithm Exact Solver (`tools/k4_prime_sum_diff_mitm_n35.cpp`)**:
   - **Engine 3 (Pruned 3-Pass Radix Middle-Edge Bipartite MITM)**: Computed `a(1..34)` and exact cycle counts `C(2..34)` matching OEIS `A227050(1..17)` (`0, 0, 0, 0, 0, 2, 1, 4, 88, 0, 976, 22277, 22365, 376002, 3172018, 5821944, 10222624`) to the last digit.
   - **Engine 4 (Directed Bipartite Degree-2 Chain Contraction & Endpoint Decomposition)**: Cross-verified `a(31) = 169941986`, `a(32) = 1216353189`, `a(33) = 11944675193`, `a(34) = 3307900056`, and computed `a(35) = 2262109166` across both independent pivot orders (`Pivot(34) -> Pivot(31)` and `Pivot(31) -> Pivot(34)`, exact match `2262109166 == 2262109166`).

## Structural & Formal Findings (`formal/Konu4PrimeSumDiffPathParityAndObstructions.lean`, 16 Zero-Choice Pure-Init Lean 4 Theorems)

- **Universal Bipartiteness & Odd-Prime Edge Law**: Every edge `{u, v}` flips vertex parity, satisfies `u + v >= 5` (odd prime) and `abs(u - v) >= 3` (odd prime, never `2`).
- **Initial Zero Plateau `a(2..9) = 0` (Constructive Proofs Without `decide`)**:
  - `n = 2`: `no_adjPM_G2` (empty edge set).
  - `n = 3..7`: `vertex3_isolated_G7` (vertex `3` has zero neighbors in `{1..7}`).
  - `n = 8`: `component_1467_closed_G8` and `pmWalk_trapped_in_1467_G8` (`G_8^{+-}` splits into two disconnected 4-vertex paths `6-1-4-7` and `2-5-8-3`).
  - `n = 9`: `vertex6_unique_neighbor_G9` combined with `even_vertex_two_distinct_neighbors_in_odd_simple_walk` (even leaf `6` cannot lie in the interior of an odd-order simple alternating walk).
- **Non-Monotonic Bottleneck Drops (`n = 13, 19, 29, 31, 34, 35`)**:
  - `n = 18 -> 19` (`4821 -> 337`): `vertex19_unique_neighbor_G21` proves `N(19) = {12}` across `n = 19..21`.
  - `n = 28 -> 29` (`47869631 -> 13278704`): four odd vertices `{11, 19, 23, 29}` simultaneously have degree `3` with compressed even neighborhoods `N(19) U N(29) = {12, 18, 22, 24}` and `N(11) U N(23) = {6, 8, 18, 20}`.
  - `n = 30 -> 31` (`488201863 -> 169941986`): `vertex31_only_12_or_28_G35` proves `N(31) subseteq {12, 28}` across `n = 31..35`.
  - `n = 33 -> 34` (`11944675193 -> 3307900056`, first even-index drop): `vertex34_only_3_or_27_G36` proves even vertex `34` enters with `N(34) subseteq {3, 27}` across `n = 34..36`.
  - `n = 34 -> 35` (`3307900056 -> 2262109166`): `even_deg2_forced_both_neighbors_in_odd_simple_walk` combined with `vertex34_only_3_or_27_G36` proves that at odd `n = 35`, even vertex `34` cannot serve as an endpoint and forces the contiguous 3-vertex chain `3 - 34 - 27` in every Hamiltonian path.

## OEIS Submission Draft (Human-Submission Ready, No Pipe Delimiters in Definition)

```text
%I A000000
%S A000000 1,0,0,0,0,0,0,0,0,2,6,36,28,60,145,242,378,4821,337,552,4458,79064,109781,1752994,1923018,2882135,18922230,47869631,13278704,488201863,169941986,1216353189,11944675193,3307900056,2262109166
%N A000000 Number of undirected Hamiltonian paths in the graph on {1, ..., n} where two vertices u and v are adjacent iff both u + v and abs(u - v) are prime.
%C A000000 Because u + v = 2 forces u = v = 1, every edge connects vertices of opposite parity, so the graph is bipartite with both u + v >= 5 and abs(u - v) >= 3 odd primes.
%C A000000 For n = 2..7 the graph has at least one isolated vertex (vertex 3 is isolated for n = 3..7); at n = 8 it consists of two disjoint 4-vertex paths (6-1-4-7 and 2-5-8-3); at n = 9 every Hamiltonian path would have to start and end at odd vertices, forcing even vertex 6 into the interior, which is impossible since 6 has only one neighbor (1).
%C A000000 For n = 10 the two undirected Hamiltonian paths are 6-1-4-9-2-5-8-3-10-7 and 6-1-4-7-10-3-8-5-2-9.
%C A000000 Sharp non-monotonic drops occur when new vertices enter with degree 1 or 2, notably at n = 19 (vertex 19 has sole neighbor 12 for n = 19..21), n = 31 (vertex 31 has only neighbors {12, 28} for n = 31..35), and n = 34..35 (even vertex 34 has only neighbors {3, 27} for n = 34..36, forcing the contiguous block 3-34-27 at odd n = 35).
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">erdos-kucuk-degerler</a> (tools/k4_prime_sum_diff_paths_carbon_coi0.py, tools/k4_prime_sum_diff_mitm_n35.cpp, formal/Konu4PrimeSumDiffPathParityAndObstructions.lean, and data/b_prime_sum_diff_undir_paths_n1_35.txt), GitHub (2026).
%F A000000 For n >= 2, the number of directed Hamiltonian paths is 2*a(n).
%e A000000 a(1) = 1 (the trivial 1-vertex path); a(10) = 2.
%o A000000 (Python)
%o A000000 from sympy import isprime
%o A000000 def a(n):
%o A000000     if n == 1: return 1
%o A000000     adj = [[j for j in range(n) if i != j and isprime(i + j + 2) and isprime(abs(i - j))] for i in range(n)]
%o A000000     if any(not nb for nb in adj): return 0
%o A000000     dp = {1 << i: {i: 1} for i in range(n)}
%o A000000     for _ in range(n - 1):
%o A000000         nxt = {}
%o A000000         for mask, ends in dp.items():
%o A000000             for u, w in ends.items():
%o A000000                 for v in adj[u]:
%o A000000                     if not (mask & (1 << v)):
%o A000000                         b = nxt.setdefault(mask | (1 << v), {})
%o A000000                         b[v] = b.get(v, 0) + w
%o A000000         dp = nxt
%o A000000     return sum(dp.get((1 << n) - 1, {}).values()) // 2
%Y A000000 Cf. A227050 (undirected Hamiltonian cycles on {1..2n}), A051237, A103839 (prime-sum paths), A228626, A367704 (prime-difference paths), A242527, A242528.
%K A000000 nonn,hard
%O A000000 1,10
%A A000000 _Alp Albayrak_, Dec 22 2026
```

## Extension to n = 36 and 20-Theorem Zero-Choice Pure-Init Lean 4 Upgrade
- `a(36) = 123805710764` (`P_dir(36) = 247611421528`, 66-subproblem general degree-<=3 bipartite chain-contraction decomposition via `tools/k4_prime_sum_diff_elim_n36.cpp`), calibrated at `n = 36` against `C(36) = 424452210 = OEIS A227050(18)`.
- Corrected `G_29` neighborhood union typo (`N(11) = {6, 8, 18}`, `N(23) = {6, 18, 20}`, so `N(11) U N(23) = {6, 8, 18, 20}`).
- Upgraded `formal/Konu4PrimeSumDiffPathParityAndObstructions.lean` from 16 to 20 Zero-Choice Pure-Init Lean 4 theorems (`vertex19_neighbors_G38`, `vertex31_neighbors_G38`, `vertex34_neighbors_G38`, `even_deg3_forced_pair_in_odd_simple_walk`), verified clean on both Lean 4.36.0 and Lean 4.37.1 (`[propext]` only).
