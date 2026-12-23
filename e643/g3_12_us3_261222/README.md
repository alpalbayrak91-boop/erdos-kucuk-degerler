# Erdos Problem #643 (`g_3(12) = 58`) & `5-GDD(2^15)` Reproducible Package

- **Claim (`g_3(12)`):** `g_3(12) = 58` (`|F| >= 59` UNSAT for admissible 3-uniform hypergraphs on 12 vertices with no 6-vertex subset containing two complementary pairs of triples).
- **Certificate Status:** `BNB_COMPLETE_PARTIAL_LRAT` (`full_lrat_coverage: false`).
  - **Important scope note:** This is **not** a full-leaf DRAT/LRAT certificate and is **not** claimed ready for formal external publication without either full-leaf proof logging or independent replication. All `296,463` canonical link-deficit leaves (`delta in {11, 12, 13, 14}`) are closed UNSAT (`0 SAT`, `0 ABORT`) by the C++ MCQ-BnB solver (`solve_g3_12_v2.cpp`), with `14` leaves (`452,560,124` bytes) additionally certified by CaDiCaL + `drat-trim -L` (including `delta=11` `1/1`, `J?ABB?WEF??`, and `7/10` of the hardest `delta=12` leaves). The remaining `296,449` leaves are BnB-only.

## Contents

- `solve_g3_12_v2.cpp`: C++17 MCQ-BnB solver for `delta in {12, 13, 14}` canonical link graphs (`nauty/geng -u 11 e:e`).
- `manifest.json`: Full integrity equations (`296,463 = 1 + 28,259 + 75,415 + 192,788`), 58-edge `S(12)` witness, `deg=11, target=47` SAT positive control, SHA-256 inventory of all `14` verified LRAT files, and explicit list of uncertified BnB-only leaves.
- `s11_ext_ge11.cnf`, `s11_ext_ge11.drat`, `s11_ext_ge11.lrat`: Complete `delta=11` UNSAT certificate (`60,284` bytes, `sha256=da09db0bcb5b76f2e803d193f407e5b4530f39cc970b7d40fe3af99d631ae58c`).
- `bench_drat_vs_lrat.py`, `bench_dvl_d14.jsonl`: 50-leaf `delta=14` head-to-head DRAT vs LRAT benchmark (`drat.gz` mean `882.9 KB` vs `lrat.gz` `1,346.6 KB`, ratio `1.53x`; `delta=14` alone projects `197.99 GB` for `.drat.gz + .cnf.gz` and `307.77 h` at 8 workers).
- `gdd_f2_summary.json`: `5-GDD(2^15)` / `A(30,8,5)=42` coupled `2-(15,5,4)` BIBD `F_2`-lifting search: `Z_7 + Z_7 + inf` exhaustively closed (`9,055` BIBDs, `0 SAT`) plus `1,850` `Z_5`/`Z_3` samples (`+10,905` BIBDs, `0 SAT`); general asymmetric space remains open.

## Quick Verification

```bash
python3 -m unittest tests/test_e643_g3_12_us3_261222.py -v
g++ -O3 -std=c++17 e643/g3_12_us3_261222/solve_g3_12_v2.cpp -o /tmp/solve_g3_12_v2
```
