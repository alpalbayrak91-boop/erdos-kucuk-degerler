# Erdos Problem #810 (n = 12): Short Proof Note for M(12) = 40

- **Package**: `STRAT-3181EF3BC9` (merges `EYLEM-59799` and Erdos #810 `M(12)` upper-bound closing)
- **Account**: `mahokardas1` (Neon / Gemini independent cross-verification & formalization)
- **Cost**: `0.0000 USD` (Modal serverless token not configured on `alp-bulut`; full local verification executed)
- **Problem reference**: Burr-Erdos-Graham-Sos (1989), Erdos Problem #810 (`https://www.erdosproblems.com/810`)

## Theorem

Let `M(n)` be the maximum number of edges in an `n`-vertex simple graph `G` whose edges can be colored with `n` colors so that every `4`-cycle (`C_4`) is rainbow (all `4` edges receive distinct colors). Then:

`M(12) = 40`.

Consequently, the exact sequence `M(1..12)` is:

`0, 1, 3, 5, 7, 11, 14, 17, 23, 30, 34, 40`.

## Proof Outline

### 1. Lower Bound (`M(12) >= 40`)

The explicit `40`-edge, `12`-colored graph `CERT_12_M40` in `data/erdos810_m12_exact40_witnesses.json` (and `tools/erdos810_m12_cpsat_nauty_bound.py`) has degree sequence `[7^10, 6, 4]`, maximum codegree `5 <= 6`, `max_{|S|=6} |E(G[S])| = 13`, and `164` `C_4` subgraphs, every one of which is rainbow. This witness is independently verified by:
- Python verifier (`tools/erdos810_m12_cpsat_nauty_bound.py`),
- Pure-Init Lean 4 certificate (`formal/Erdos810M12Exact40Soundness.lean`: `cert12M40_length`, `cert12M40_distinct`, `cert12M40_bounds`, `cert12M40_all_c4_rainbow`, finite witness checked by `decide`, standard axioms only).

### 2. Hereditary Extremal Cascade `f_12(k)` for `k = 6..11`

Let `f_12(k)` denote the maximum number of edges in a `k`-vertex graph admitting a `12`-edge-coloring with all `C_4` rainbow (equivalently, `chi(Q(G)) <= 12`, where `Q(G)` is the `C_4`-conflict graph on `E(G)`). Since a `12`-coloring is hereditary under vertex deletion:
- `f_12(6) = 13`, `f_12(7) = 16`, `f_12(8) = 20` (exhaustive `nauty-geng` scan).
- `f_12(9) = 25`: for `m >= 26`, deleting a minimum-degree vertex leaves `m - floor(2m/9) >= 21 > f_12(8)` edges (`handshaking_f12_8_to_9` in Lean 4 via `omega`).
- `f_12(10) = 30`: for `m >= 32`, `m - floor(2m/10) >= 26 > f_12(9)` (`handshaking_f12_9_to_10`). At `m = 31`, `d_min >= 6` is forced; exhaustive `nauty-geng -q -d6 10 31:31` (`140` graphs) yields `0` `12`-colorable graphs.
- `f_12(11) = 36`: for `m >= 37`, `m - floor(2m/11) >= 31 > f_12(10)` (`handshaking_f12_10_to_11`). At `m = 36`, `d_min >= 6` is forced; exhaustive `nauty-geng -q -d6 11 36:36` (`88,102` non-isomorphic graphs -> `71,927` with `codeg <= 6` -> `2` with `omega(Q(H)) <= 12`) yields a **unique** `12`-colorable graph `H* = JEhvTv{vr|?}` (independently confirmed by PySAT `Cadical195`).

### 3. Impossibility of `m >= 41` on `n = 12`

- **Case `m >= 44`**: `m - floor(2m/12) >= 37 > f_12(11)` (`handshaking_f12_11_to_12`, proved via `omega`).
- **Case `m = 43`**: `d_min <= 6` deletes to `>= 37 > f_12(11)`. For `d_min >= 7`, `nauty-geng -q -d7 12 43:43` (`40,413` graphs -> `27,929` with `codeg <= 6`) has `0` `12`-colorable graphs (PySAT `Cadical195`, `21.24 s`).
- **Case `m = 42`**: `d_min <= 5` deletes to `>= 37 > f_12(11)`. For `d_min = 6`, deleting a degree-`6` vertex must leave the unique `H*`, and all `C(11, 6) = 462` degree-`6` extensions of `H*` fail `12`-colorability (`0/462`). For `d_min = 7` (`7`-regular), `nauty-geng -q -d7 -D7 12 42:42` (`1,547` graphs) has `0` `12`-colorable graphs (`1.12 s`).
- **Case `m = 41`**:
  1. `d_min <= 4` deletes to `>= 37 > f_12(11)`.
  2. `d_min = 5` deletes a degree-`5` vertex to the unique `H*`, and all `C(11, 5) = 462` degree-`5` extensions of `H*` fail `12`-colorability (`0/462`).
  3. `d_min >= 6`: since `6 * 1 + 7 * 11 = 83 > 82 = 2 * 41`, any such graph has at least two vertices of degree `6` (`m41_dmin6_at_least_two_deg6` in Lean 4 via `omega`). Deleting a degree-`6` vertex `u` yields an `11`-vertex, `35`-edge `12`-colorable graph `H = G - u` with `d_min(H) >= 5` and at most `6` vertices of degree `5` (all of which must be neighbors of `u`).
     - Exhaustive `nauty-geng -q -d5 11 35:35` (`3,884,721` non-isomorphic graphs) filtered by `deg5 <= 6` and `codeg <= 6` (`2,657,585` graphs) and `omega(Q(H)) <= 12` (`913` graphs) yields exactly `183` `12`-colorable bases (PySAT `Cadical195`, `5.89 s`).
     - Extending all `183` bases by a degree-`6` vertex covering every degree-`5` vertex produces `66,990` raw extensions (`66,878` with `codeg <= 6`), of which `537` raw (`354` non-isomorphic via `nauty-shortg`) satisfy `omega(Q(G)) <= 12` (`32.95 s`).
     - Every single one of the `354` non-isomorphic `omega(Q(G)) <= 12` extensions is proved UNSAT (`0/354` `12`-colorable) independently by **both** PySAT `Cadical195` **and** full OR-Tools `CP-SAT` (`11.32 s`, zero sampling).

Hence no `12`-vertex `41`-edge graph admits a `12`-coloring with all `C_4` rainbow, so `M(12) = 40`. Q.E.D.

## Note on Modal Serverless Execution

`check_modal_token_preflight()` on `alp-bulut` returned `has_modal_toml=False` and `has_env_modal=False` (`ALP_GEREKLI_MISSING_MODAL_TOKEN`). No remote Modal containers were invoked (`0.0000 USD` spend); all CP-SAT and PySAT verifications ran deterministically in local sandbox compute.
