# z(23,24;3,3) ≤ 233 and z(24,24;3,3) ≤ 242

> **Superseded the same day (2 December 2026).** J. Davies published z(23,24;3,3) ≤ 232 and z(24,24;3,3) = 240 in
> revision 021ba59 of [zarankiewicz-numbers](https://github.com/jasondavies/zarankiewicz-numbers) (directory `z24-k33`),
> about fifty minutes before the first version of this note appeared. The bounds below are therefore not the best
> known and no priority is claimed. This directory remains as an independent derivation of the exclusion of weight
> 234 on 23 × 24, by a route that does not use z(22,24;3,3) ≤ 224. Preprint:
> [doi:10.5281/zenodo.24734360](https://doi.org/10.5281/zenodo.24734360) (all versions).

Material for the note `paper/zar_v3.pdf`: no 23 × 24 zero-one matrix with 234 ones avoids a 3 × 3 all-ones
submatrix. With Davies's values z(22,23;3,3) = 216, z(23,23;3,3) = 225 and his Proposition 7
(Hexagon preprint 2611.01224v1) this gives 230 ≤ z(23,24;3,3) ≤ 233 and 240 ≤ z(24,24;3,3) ≤ 242.

The proof has three parts.

1. Elementary facts (deletion bounds, the zero block: a row and a column of degree 9 never meet).
2. Four exclusions obtained with Davies's line-marking programs (`marking/`): R1, R2, T1, T3 of the note.
3. A counting argument by hand (Section 4 of the note). Its last step, the case of two rows of degree 9, is
   confirmed independently by SAT with checked DRAT proofs (`sat/`).

## marking/

| exclusion | block systems (raw / retained) | completion search | executions |
|---|---|---|---|
| R1 | 1,696 / 389 | none completes | original run; `logs/rerun_R1.log` |
| R2 | 1,391 / 1,390 | none completes | original run; `logs/rerun_R1.log` |
| T1 | 276 / 276 | none completes | original run; `logs/T1_T2.log` |
| T3 | 1,193 / 489 | none completes | original run; `logs/T3.log` |

* `build.sh` compiles the programs in `third_party_davies/` (Apache-2.0, see `NOTICE.md`); it needs a C++20
  compiler and nauty.
* `run_lemmas.py` runs the controls and the four exclusions in one go and exits with status 0 only if every count
  matches and every retained block system is excluded. On an 8-core machine this takes a few hours; the completion
  program needs about 1.4 GB (R1, R2) or 3 GB (T1, T3) of memory per process (`ZJOBS` sets the number of processes).
* `zarlib.py`, `run_T1_T2.py`, `run_T3.py`, `run_row_counts.py`, `rerun_R1.py` are the drivers that produced the
  logs in `logs/` (second executions, written independently of the first ones).
* Controls: counts published by Davies (21 families of at least seven five-blocks on eleven points; 98 block
  systems for 10 points, 22 blocks, total at least 89, loads 8 or 9; 338 for 11 points, 21 blocks, total at least
  90), his 137-one completion control, and a circulant 20 × 20 matrix with 180 ones (completion found at 180, none
  at 181).

These searches report "no completion"; they do not produce machine-checkable certificates.

## sat/

The five cases left by the hand reduction when (R2) is not used in the counting (Section 5 of the note).

* `enc.py` writes the DIMACS formulas (`python3 enc.py CASE out.cnf T3,R1,T1,R2`; cases `b9_k3_1x6`, `b9_k4_1x6`,
  `b10_k4_1x6`, `b10_k4_2_1x4`, `b10_k4_2x2_1x2`); `main_run.py` solves with CaDiCaL (binary DRAT proof) and checks
  the proof with drat-trim (`CADICAL` and `DRATTRIM` environment variables give the two binaries).
* `logs/lem4_*.json`: the five runs behind the table in the note (all UNSATISFIABLE, all `s VERIFIED`), with the
  SHA-256 of formula and proof; `SHA256SUMS_cnf_and_proofs.txt` lists them. The proofs (2 to 23 MB each) are
  archived with the Zenodo record of the note, not in this repository.
* `logs/full_*.json`: the same five cases with one more constraint family (T2); also UNSATISFIABLE and verified.
* `tests.py`, `controls.py`, `logs/tests.log`, `logs/controls.log`: tests of the encoder (648,136 unit checks; the
  values z(4,4;3,3) = 13, z(5,5;3,3) = 20, z(6,6;3,3) = 26; the known 230-one 23 × 24 matrices are accepted; a
  planted 3 × 3 block is rejected).
* `zar_a2_cpsat.py`, `logs/zar_a2_cpsat.log`: an independently written CP-SAT model of the same cases (run with `NO_T2=1`, i.e. with the same constraints as the formulas above; all five infeasible).
* `CERTIFICATION_REPORT.md`: report of the independent check of the reduction and of the encoding.

## colab/

`calistir.py` is the job file of an additional run on a different machine (the sources are expected in `kaynak/`, i.e. the contents of `marking/`; the file is kept as a record) (it also contains a further computation,
weight 225 on 22 × 24, which is not part of the note).

## What is taken on trust

Davies's two values and his Proposition 7; the correctness of his programs (which are used unchanged apart from
one array bound); CaDiCaL is not trusted (its proofs are checked), drat-trim is.

The work was carried out with substantial use of AI systems under the direction of the author; see the statement
at the end of the note.
