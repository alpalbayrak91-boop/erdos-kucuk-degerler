# Erdos Problem #643 (`g_3(12) = 58`) & `5-GDD(2^15)` Reproducible Package

- **Claim (`g_3(12)`):** `g_3(12) = 58` (`|F| >= 59` UNSAT for admissible 3-uniform hypergraphs on 12 vertices with no 6-vertex subset containing two complementary pairs of triples).
- **Certificate Status:** `BNB_COMPLETE_PARTIAL_LRAT` (`full_lrat_coverage: false`).
  - **Scope notice:** This is **not** a full-leaf DRAT/LRAT certificate. All `296,463` canonical link-deficit leaves (`delta in {11, 12, 13, 14}`) are closed UNSAT (`0 SAT`, `0 ABORT`) by the C++17 MCQ-BnB solver (`solve_g3_12_v2.cpp`), with `14` leaves (`452,560,124` bytes) additionally certified by CaDiCaL + `drat-trim -L` (including `delta=11` `1/1`, `J?ABB?WEF??`, and `7/10` of the hardest `delta=12` leaves). The remaining `296,449` leaves are BnB-only.

## Contents

- `solve_g3_12_v2.cpp`: C++17 MCQ-BnB solver for `delta in {12, 13, 14}` canonical link graphs (`nauty/geng -u 11 e:e`).
- `manifest.json`: Full integrity equations (`296,463 = 1 + 28,259 + 75,415 + 192,788`), 58-edge `S(12)` witness, `deg=11, target=47` SAT positive control, SHA-256 inventory of all verified LRAT files, and explicit list of uncertified BnB-only leaves.
- `s11_ext_ge11.cnf`, `s11_ext_ge11.drat`, `s11_ext_ge11.lrat`: Complete `delta=11` UNSAT certificate (`60,284` bytes, `sha256=da09db0bcb5b76f2e803d193f407e5b4530f39cc970b7d40fe3af99d631ae58c`).
- `bench_drat_vs_lrat.py`, `bench_dvl_d14.jsonl` (and `bench_dvl_d13.jsonl` / `bench_drat_vs_lrat_100.json` if present): Head-to-head DRAT vs LRAT timing and compressed-size benchmark.
- `gdd_f2_summary.json`: `5-GDD(2^15)` / `A(30,8,5)=42` coupled `2-(15,5,4)` BIBD `F_2`-lifting search (`Z_7 + Z_7 + inf` exhaustively closed: `9,055` BIBDs, `0 SAT`, plus `1,850` `Z_5`/`Z_3` samples; general asymmetric space remains open).

## 1. Smoke Test (~0.03s — Does NOT Rerun Exhaustive BnB)

```bash
python3 -W error::DeprecationWarning -W error::SyntaxWarning -m unittest tests/test_e643_g3_12_us3_261222.py -v
```

**What this verifies:**
- `S(12)` 58-edge lower-bound witness admissibility across all `C(12,6) = 924` 6-subsets.
- `manifest.json` canonical count equations (`296,463 = 1 + 28,259 + 75,415 + 192,788`) and `full_lrat_coverage == false`.
- `s11_ext_ge11.lrat` SHA-256 integrity and empty-clause termination.
- `bench_dvl_d14.jsonl` (50/50 valid records) and `gdd_f2_summary.json` totals.

**What this does NOT verify:** It does **not** re-run the exhaustive C++ MCQ-BnB search over the `296,462` canonical graphs (`delta in {12, 13, 14}`) and does **not** invoke `drat-trim` on external proof files.

## 2. Full Independent Reproduction (External Tools Required: `g++`, `nauty/geng`, `drat-trim`, `cadical`)

```bash
# (a) Live-verify the delta=11 UNSAT proof (requires drat-trim):
drat-trim e643/g3_12_us3_261222/s11_ext_ge11.cnf e643/g3_12_us3_261222/s11_ext_ge11.drat

# (b) Verify canonical graph counts (requires nauty/geng):
geng -u 11 12:12   # 28,259
geng -u 11 13:13   # 75,415
geng -u 11 14:14   # 192,788

# (c) Compile and rerun the exhaustive MCQ-BnB solver over delta in {12, 13, 14}:
g++ -O3 -std=c++17 e643/g3_12_us3_261222/solve_g3_12_v2.cpp -o /tmp/solve_g3_12_v2
geng -q 11 14:14 | /tmp/solve_g3_12_v2 45 200000
geng -q 11 13:13 | /tmp/solve_g3_12_v2 46 200000
geng -q 11 12:12 | /tmp/solve_g3_12_v2 47 200000
# (Survivors from capped passes are re-run with higher/unlimited node caps; see manifest.json.)
```
