# Erdos Problem #614: Exact k = 4 Extension (n = 11, 12) & New k = 5 Slice (n = 1..11)

- **Author**: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Packet**: `SAAT-keremp309-202612100720` (`KONU-4-ONCU-ARGE-VITRIN`)
- **Problem**: [erdosproblems.com/614](https://www.erdosproblems.com/614), [`FormalConjectures/ErdosProblems/614.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/614.lean), [erdosproblemaday.com/day/614-induced-min-degree-turan](https://erdosproblemaday.com/day/614-induced-min-degree-turan)

## 1. Universal Characterization of Minimal Forbidden Families F_k

By complement duality `Delta(G[S]) + delta(G_bar[S]) = k + 1` on every `(k+2)`-subset `S`, `f(n, k) = C(n, 2) - g(n, k)` where `g(n, k) = ex(n, F_k)` and `F_k` is the family of edge-minimal `(k+2)`-vertex graphs with `delta(H) >= 2`.

**Universal Structural Theorem (proved constructively in Lean 4):** A `(k+2)`-vertex graph `H` with `delta(H) >= 2` is edge-minimal (`H in F_k`) if and only if every edge has an endpoint of degree `2` (equivalently, `{v : deg(v) >= 3}` is an independent set).

Applying this to `k = 5` (`1,044` unlabeled 7-vertex graphs, `510` with `delta >= 2`) yields **exactly 11 isomorphism classes** (`6,471` labeled copies out of `2^21`):
`C_3 u C_4` (105), `C_7` (360), `C_3 vee_1 C_5` (1260), `C_4 vee_1 C_4` (630, bip), `Theta(2,3,3)` (1260), `C_3-P_3-C_3` (630), `Theta(2,2,4)` (1260, bip), `F_3` (105), `K_{2,3} vee_1 C_3` (420), `Theta(2,2,2,3)` (420), `K_{2,5}` (21, bip).

## 2. Exact k = 4 Extension (Closing Open n = 11 and n = 12)

Previous work (`k4_erdos614_k4`) established `g(1..10, 4) = [0, 1, 3, 6, 10, 11, 12, 13, 15, 17]` and left `n = 11` open (`g(11, 4) >= 18`). Using inductive minimum-degree cuts (`delta >= m - g(n-1, 4)`), handshaking (`Delta >= 4`), and 11-class `H_4` neighborhood decomposition:

| n | g(n, 4) | f(n, 4) = C(n,2) - g(n, 4) | Certification |
|---:|---:|---:|---|
| 11 | **18** | **37** | Exact UNSAT (`m=19`): CaDiCaL195 (19.85s) + Glucose42 (26.83s), 27/27 exhaustive cases; Lean `rfl` witness |
| 12 | **20** | **46** | Exact UNSAT (`m=21`): CaDiCaL195 (34.03s), 18/18 exhaustive cases (`delta>=3`); Lean `rfl` witness |
| 13 | >= 22 | <= 56 | SAT witness verified (all 1,716 6-subsets); UNSAT for `m=23` open |

Full exact sequence `g(1..12, 4) = [0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18, 20]` and `f(1..12, 4) = [0, 0, 0, 0, 0, 4, 9, 15, 21, 28, 37, 46]`.

## 3. New Exact k = 5 Slice (n = 1..11) and Delayed Bridge-Jump

Because `C_3 u C_4 in F_5`, `K_6 --bridge-- C_4` (20 edges on 10 vertices) is forbidden, forcing `g(10, 5) = 19` (`K_6 + 4 leaves`) and delaying the first `+2` bridge-jump to `n = 11` (`K_6 --bridge-- C_5`, 21 edges):

| n | g(n, 5) | f(n, 5) | Extremal Structure | Certification |
|---:|---:|---:|---|---|
| 1..6 | 0,1,3,6,10,15 | 0,0,0,0,0,0 | `K_n` | Trivial (`n < 7`) |
| 7 | **16** | **5** | `K_6 + 1 leaf` | CP-SAT OPTIMAL (0.02s) + Lean `rfl` |
| 8 | **17** | **11** | `K_6 + 2 leaves` | CP-SAT OPTIMAL (0.12s) + Lean `rfl` |
| 9 | **18** | **18** | `K_6 + 3 leaves` | CP-SAT OPTIMAL (0.83s) + Lean `rfl` |
| 10 | **19** | **26** | `K_6 + 4 leaves` | CaDiCaL195 (2.57s) + Glucose42 (3.70s) UNSAT (`m=20`) + Lean `rfl` |
| 11 | **21** | **34** | `K_6 --bridge-- C_5` | CaDiCaL195 (7.13s) + Glucose42 (6.23s) UNSAT (`m=22`) + Lean `rfl` |
| 12 | >= 22 | <= 44 | `K_6 --bridge-- C_6` (22e) | SAT witness verified + Lean `rfl` (`m=23` open) |

## 4. OEIS Novelty Audit (2026-12-10)

- Local OEIS 2026-01 dump (392,167 sequences) + `+1` shifts + live Google/arXiv/erdosproblemaday search: **0 matches** for all four sequences (`g(n,4)`, `f(n,4)`, `g(n,5)`, `f(n,5)`).

## 5. Reproduction

```bash
python3 k4_erdos614_k4_k5/verify_erdos614_k4_k5.py
python3 k4_erdos614_k4_k5/solve_erdos614_k4_k5_sat.py cadical195
python3 k4_erdos614_k4_k5/solve_erdos614_k4_k5_sat.py glucose42
lean k4_erdos614_k4_k5/Erdos614K4K5Extension.lean
```
