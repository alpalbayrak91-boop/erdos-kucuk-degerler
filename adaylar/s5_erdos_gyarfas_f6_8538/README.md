# S5. Erdős–Gyárfás (Erdős problem #64): vertex-replacement constructions, f(6) ≤ 8,514

**Status: candidate. Computer-assisted; not peer reviewed.** Preprint: [doi:10.5281/zenodo.24734250](https://doi.org/10.5281/zenodo.24734250) (all versions). Computed 1–2 December 2026.
Problem page: [erdosproblems.com/64](https://www.erdosproblems.com/64). Manuscript: [`paper/eg_v3.pdf`](paper/eg_v3.pdf)
(source `paper/eg_v3.tex`). Author: Alp Albayrak. The programs were written with the help of AI systems
(see the "Author's role and use of AI systems" paragraph of the manuscript).

**Version 1.2 of the manuscript (2 December 2026) corrects the account of earlier work; designs, theorems and data are
unchanged.** Versions 1.0 and 1.1 named 8,660 (Pillon) as the best previous bound. In fact de Vallibus had published
f(6) ≤ 8,644 on 1 December 2026 ([doi:10.5281/zenodo.24731318](https://doi.org/10.5281/zenodo.24731318); design on S(31)
with 82 copies of H7), together with obstruction results for girth-14 bases that overlap with Theorem 6 of the
manuscript; and the failure of the 272-vertex graph is already in Garcia's paper (arXiv:2609.04686, Section 5).
Remark 7 of the manuscript states exactly which statements are theirs and which are new here. The optimality of 370
on the Tutte–Coxeter graph had also been proved before, by A. Marszałek
([doi:10.5281/zenodo.24588312](https://doi.org/10.5281/zenodo.24588312), release 1.2.0; larger gadget library, DRAT
certificates). Version 1.2 also repairs two statements after an external reading: the window lemma (Lemma 4) now
records the one exception for the target 64 (a base 9-cycle all of whose vertices carry H7 is admissible when
33 ≤ W ≤ 36; `src/window_cases.py`), and the lower bound 2,167 of Theorem 6(5) is stated for bases of girth at
least 10, which its proof needs.

**This package supersedes the earlier manuscript**
[`adaylar/s4_kasim2026_acik_problemler_paketi/makaleler/albayrak_erdos_gyarfas_370_11568.tex`](../s4_kasim2026_acik_problemler_paketi/makaleler/albayrak_erdos_gyarfas_370_11568.tex)
(1 December 2026), which presented f(5) ≤ 370 and f(6) ≤ 11,568 as new. Neither is new:
f(5) ≤ 370 is due to K. Henry
([Zenodo, doi:10.5281/zenodo.23886386](https://doi.org/10.5281/zenodo.23886386)), and better f(6) bounds than 11,568
had already been published by B. Pillon
([Zenodo, doi:10.5281/zenodo.24604702](https://doi.org/10.5281/zenodo.24604702); f(6) ≤ 8,660). That
manuscript should not be cited. (The Erdős–Gyárfás parts of the s4 README and the weaker f(6) ≤ 8,546 record in
`papers/erdos_gyarfas_8546/` are likewise superseded by the f(6) ≤ 8,514 design here, on the same 702-vertex base graph;
those directories were not modified.)

## What is claimed

Let f(k) be the least order of a cubic graph with no cycle of length 4, 8, …, 2^k.

1. **f(6) ≤ 8,514.** Take the 702-vertex cubic graph of girth 16 (Poláček, House of Graphs), replace 252 vertices
   by the gadget H7 and 450 by H15 (Exoo's gadgets, in Garcia's notation). The result is a cubic graph on
   15·702 − 8·252 = 8,514 vertices with no cycle of length 4, 8, 16, 32, 64. The best previously published bounds were 8,660 (Pillon, 26 November 2026) and 8,644 (de Vallibus, 1 December 2026, doi:10.5281/zenodo.24731318), both on S(31).
   (The package also contains the earlier designs with 249 and 250 copies of H7, orders 8,538 and 8,530; the first was
   found by annealing alone, the others by a large-neighbourhood search started from it, `src/lns.py`.)
   **No design on this base has more than 318 copies of H7** (order at least 7,986): `certificates/floor_certificate_b702.json`,
   checked by `src/floor_check.py`.
2. The Biggs–Hoare graph S(31) (620 vertices, girth 15) admits a design with 88 copies of H7 and 532 of H15
   (order 8,596; an earlier design with 87 copies, order 8,604, is also included); Pillon's placement uses 80 copies of H7 and that of de Vallibus 82.
3. **H15 is unique** among connected graphs on at most 23 vertices with three attachments (degree 2), all other
   vertices of degree 3, no cycle of length 4, 8 or 16, and attachments pairwise at distance at least 3.
4. On the Tutte–Coxeter graph, the order 370 is optimal for the library {H7, H15} (target 32) — an independent
   confirmation of a result of Marszałek (doi:10.5281/zenodo.24588312), also announced by de Vallibus — and no cubic graph on
   at most 22 vertices supports an {H7, H15} design for target 32.
5. Obstructions for target 64 on bases of girth below 15. See Theorem 6 and Remark 7 of the paper. **Not new:** the
   failure of the record graphs on 272 vertices (Garcia, arXiv:2609.04686) and on 372 and 384 vertices (de Vallibus,
   doi:10.5281/zenodo.24731318, found independently here), the exclusion of translation-invariant orientations of the
   Cayley graphs of AGL(1,29) and AGL(1,31) and the 19,980-vertex graph from AGL(1,37) (de Vallibus). **New here:** the
   orbit inequality, the non-existence of any valid orientation (invariant or not) for both classes of AGL(1,29), three
   of the four classes of AGL(1,31) and the two girth-14 Cayley graphs on 602 vertices, and the scan of all Cayley graphs
   Cay(Z_p ⋊ Z_m; t, g, g⁻¹) on at most 720 vertices.

## Exact status of each claim

| Claim | Status | Evidence in this package |
| --- | --- | --- |
| Explicit graphs `graphs/F6_8514.g6.gz` (8,514 vertices), `graphs/S31_8596.g6.gz` (8,596 vertices) and the earlier `F6_8530`, `F6_8538`, `S31_8604` are cubic, simple, connected, with no cycle of length 4, 8, 16 | **Verified by two independently written programs.** (a) `src/referee/decomp.py` + `enumcyc`: recovers the block partition from the explicit graph, checks every block against H7/H15, the quotient against the base graph, recomputes all path sets inside blocks and the exact set of lifted lengths of every base cycle of length ≤ 21 (84,708 cycles for F6; 100,037 for S31). (b) `src/referee/cyc_mitm`: direct meet-in-the-middle count of cycles of length 3, 4, 8, 16 on the explicit graph (no gadget theory). | `reproduce.sh` step 2, `logs/verify_*.log`, `logs/reproduce_output.txt` |
| No cycle of length **32 or 64** in those graphs | Follows from the window lemma (Garcia, Lemma 3.2; paper Lemma 2) as evaluated by (a): every lifted length of every base cycle of length ≤ 21 avoids 32 and 64, and longer base cycles lift to length ≥ 66. **Lengths 32 and 64 were not counted directly on the explicit graph** (program (b) was run for 3, 4, 8, 16 only). | `logs/verify_*.log` |
| Minimum lift 65, attained by 950 base cycles, and triangle count 2,304 (F6_8514; for F6_8530: 907 and 2,308; for F6_8538: 868 and 2,310; for S31_8596: 380 and 2,304) | Reproduced by (a) and (b) | `logs/verify_F6_8514.log`, `logs/verify_S31_8596.log`, `logs/verify_F6_8530.log`, `logs/verify_F6_8538.log` |
| At most 318 copies of H7 in any design on the 702-vertex base; at most 155 on S(31) (paper Proposition 3) | **Exact integer certificate.** Multipliers on 1,053 (resp. 930) cycles; `src/floor_check.py` checks that the listed cycles are cycles of the base and recomputes the bound in integer arithmetic. The multipliers were found with an LP solver (`src/floor_bound.py`), which is not trusted. | `certificates/`, `logs/floor_check_*.log`, `logs/floor_b702.log`, `logs/floor_s31.log` |
| H15 uniqueness (item 3) | **Exhaustive search** (nauty `geng` + `src/gadget_scan.c`) over squarefree connected cubic graphs on 10..24 vertices. The 24-vertex census (9,467,449 graphs, no gadget) was run in 96 parts on GitHub Actions (`src/census24_workflow.yml`, public run linked in `logs/gad_24_chunks.txt`); 68 parts were repeated on a second machine with identical graph counts. `reproduce.sh` re-runs the census for 10..18 vertices and diffs it against `logs/`; the 20- and 22-vertex rows are from the logs only (not re-run in the packaging session). The `geng` options used for the original runs were not recorded; `-f` (4-cycle-free) reproduces the logged graph counts and outputs byte for byte for 10..18. | `logs/gad_*.{txt,err}`, `logs/gad2_*.{txt,err}`, `logs/gad_24_chunks.txt` |
| No composite gadget on small bases (paper Section 4, last paragraph) | Search by CP-SAT over all connected cubic graphs on 4 to 12 vertices, all marked vertices, all block assignments and all orders of the distance triple, order bound 63; every instance was proved infeasible (a non-infeasible status would be printed). The patterns (3,4,5) and (4,4,4) of the paper are covered directly; the logs for (3,5,5), (4,4,5), (5,5,5) on 10 and 12 vertices are implied by (3,4,5). | `logs/gadsearch_*.log` |
| Tutte–Coxeter, order 370 optimal for {H7, H15}, k = 5 | **Solver verdict without certificate** (CP-SAT). The 300 s run of `reproduce.sh` finds 370 but does *not* prove optimality on a heavily loaded machine (bound 362 at the limit); a 1,100 s run proves OPTIMAL with bound 370 in 349 s. An independently written model solved with HiGHS (`src/referee/f5_opt_milp.py`) also returns the optimum 10 copies of H7 (202 s). | `logs/f5_tutte_coxeter_300s.log`, `logs/audit_f5_tutte_coxeter_1100s.log`, `logs/f5_opt_milp_highs.log` |
| No {H7, H15} design for k = 5 on cubic graphs of girth ≥ 6 with 14..22 vertices and on McGee; no design for k = 4 below 78 vertices on the 112 cubic graphs with at most 12 vertices | **Solver verdicts without certificates** (CP-SAT). `logs/res_k*.json` only record the (empty) result lists of the original runs. In the packaging session the k = 5 runs were repeated for the graphs of girth ≥ 6 on 14, 16, 18, 20, 22 vertices (1, 1, 5, 32, 385 graphs, counts also confirmed with `geng` + `nauty-pickg`) and for McGee: all infeasible. The k = 4 runs were not repeated. | `logs/res_k4_*.json`, `logs/res_k5_*.json`, `logs/audit_k5_n*.log`, `logs/audit_f5_mcgee.log`, `logs/audit_girth6_counts.log` |
| Counting obstruction for the 272-, 372-, 384-vertex graphs (paper Thm 6(1); known: Garcia for 272, de Vallibus for 372 and 384) | The inequalities (4,352 > 3,264; 21,120 > 20,736; 26,112 > 25,488) are exact arithmetic on cycle counts computed by `src/cyc.c`; the CP-SAT infeasibility of the orientation problem is a solver verdict | `logs/audit_orient6_*.log` |
| Orbit inequality, n_t sets on the 406-, 506-, 602-vertex Cayley graphs (Thm 6(2),(3)) | The inequality is a hand proof (not machine checked); the n_t sets are computed by `src/caynt.py`. The CP-SAT scan over all Cayley graphs with at most 720 vertices (`src/cayscan.py`, 120 s per graph) was re-run on 2 December: 23 graphs of girth at least 11, of which 17 are infeasible by CP-SAT and 6 (on 406, 506, 602 vertices) are undecided by CP-SAT and infeasible by the orbit inequality (`src/orbit_ineq.py`). The cycle types of the AGL(1,29), AGL(1,31), AGL(1,37) graphs are in `logs/agl_types.log`; the constant orientation on AGL(1,37), a = 17, is checked by `src/agl37_check.py`. | `logs/audit_caynt.log`, `logs/cayscan_720.log`, `logs/cay_orbit_ineq.log`, `logs/agl_types.log`, `logs/agl37_check.log` |
| Thm 6(4),(5) (contraction bound 322; lower bound 193 for H15-only designs; lower bound 2,167 for {H7, H15} on bases of girth at least 10) | Hand proofs; the two recurrences were evaluated numerically (s(26) = 64, 1 + 3·64 = 193; F(26) = 720, 7 + 3·720 = 2,167). The girth hypothesis in the second bound was missing in versions 1.0 and 1.1 | paper |
| Window lemma (Lemma 4), finite case check | Enumeration of all (length, number of H7, orientation counts): no exception for target 32; for target 64 only 9-cycles carrying H7 everywhere with 33 ≤ W ≤ 36 | `src/window_cases.py`, `logs/window_cases.log` |

Nothing here is a formal (Lean) proof. Solver verdicts (CP-SAT) come without machine-checkable certificates.

## Reproduce

Requirements: `gcc`, `g++` (C++20, OpenMP), nauty (`nauty-geng`), and a `python3` with `networkx` and `ortools`
(`pip install networkx ortools`; tested with Python 3.11, networkx 3.6, OR-Tools 9.15). Then, from this directory:

```bash
bash reproduce.sh          # about 10 minutes on a loaded machine; prints a PASS/FAIL table
```

Steps: (1) compile `src/cyc.c`, `src/gadget_scan.c`, `src/anneal2.c`, `src/referee/{enumcyc,cyc_mitm}.cpp`
into `src/bin/`; (2) `src/verify_design.py designs/<name>.json` for the five designs; (3) gadget census for cubic graphs on
10..18 vertices, diffed against `logs/`; (4) `src/egopt.py bases/base_tutte_coxeter.g6 --k 5 --lib H7,H15 --time 300`.
Environment variables: `PY` (python), `OMP_NUM_THREADS` (default 2), `F5_TIME` (step 4 time limit, default 300; on a
loaded machine use `F5_TIME=900` to get a proved optimum), `NICE` (default `nice -n 10`). Scratch files go to `work/`
(git-ignored). The output of the run that produced the committed log is `logs/reproduce_output.txt`.

Individual numbers:

| Number | Command |
| --- | --- |
| design orders, gadget counts, 84,708 / 100,037 base cycles, min lift 65, triangles | `python3 src/verify_design.py designs/F6_8514.json` (same for `S31_8596`, `F6_8530`, `F6_8538`, `S31_8604`); the script rebuilds the graph and compares it with `graphs/*.g6.gz` |
| census (squarefree, attachment distance ≥ 3) | `nauty-geng -q -c -d3 -D3 -f 16 \| src/bin/gadget_scan 3` |
| census (all connected cubic graphs, no distance condition) | `nauty-geng -q -c -d3 -D3 16 \| src/bin/gadget_scan 2` |
| f(5) on Tutte–Coxeter | `python3 src/egopt.py bases/base_tutte_coxeter.g6 --k 5 --lib H7,H15 --time 900` |
| counting obstruction and orientation (pure H15, target 64) | `python3 src/orient6.py bases/k3_g14_n372.g6 120 2` (likewise `k3_g13_n272`, `k3_g14_n384`) |
| n_t sets of the Cayley graphs | `python3 src/caynt.py` |
| gadget path sets and cycle lengths (H7, H15) | `python3 src/gadgets.py` |
| cross-check of `cyc_mitm` against brute force | `python3 src/referee/brute_validate.py` (needs `src/bin/cyc_mitm`; writes to `./work/`) |

`src/anneal2.c` (the annealer that found the designs) is included but not run by `reproduce.sh`; its logs are
`logs/b702_ann2_*.log` and `logs/b620_ann2_*.log`. The logs `b702_ann2_31.log`, `b702_ann2_32.log` and
`b620_ann2_41.log` were copied while those runs were still in progress (the 249 result is the best value of
`b702_ann2_32.log` at the time of copying). `src/tc_full.py` (all four gadget types on Tutte–Coxeter) is included
but its log is not: that run had not finished when the package was assembled.

## Layout

```
README.md  reproduce.sh
paper/     eg_v3.tex, eg_v3.pdf
designs/   F6_8514.json, S31_8596.json (current), F6_8530.json, F6_8538.json, S31_8604.json (earlier)   (gadget type and u-neighbour of every base vertex; "base" is a relative path)
bases/     base graphs in graph6
graphs/    the five expanded graphs, graph6, gzip
certificates/  integer certificates for the upper bounds on the number of H7 gadgets (Proposition 3)
src/       programs; src/referee/ is the second, independently written verifier
logs/      logs of the original runs, of the reproduction runs, and of the audit runs (audit_*.log)
```

Programs: `egopt.py` (exact optimiser, CP-SAT; also the graph expander), `egverify.py` (naive DFS cycle counter for small graphs),
`egadget.py` (composite gadget search), `gadget_scan.c` (gadget census), `cyc.c` (cycle lister), `anneal2.c`
(annealer), `orient6.py` (pure-H15 orientation feasibility and counting obstruction), `cayscan.py`, `caynt.py`
(Cayley graph scan and n_t profiles), `tc_full.py`, `gadgets.py`, `mk_lcf.py` (LCF-notation base graphs),
`verify_design.py` (driver for the two verifiers). All paths inside the programs are relative to the program
location; the programs were copied from the working directory with only path changes (`cyc` is looked up in
`src/bin/`, `orient6.py` writes its optional output file to the current directory, `verify_design.py` was rewritten to
read the design JSON and to build the C++ tools when missing).

## Provenance of the base graphs

| File | Source |
| --- | --- |
| `bases/k3_g16_n702.g6` | House of Graphs, cages: `https://houseofgraphs.org/data/cages/k3_g16_n702.g6` (credited there to Poláček) |
| `bases/k3_g15_n620.g6` | same URL pattern, `k3_g15_n620.g6` (the Biggs–Hoare graph S(31)) |
| `bases/k3_g14_n384.g6`, `bases/k3_g14_n372.g6`, `bases/k3_g13_n272.g6` | same URL pattern; the 372-vertex graph is credited there to Exoo and Kolokolnikov |
| `bases/base_tutte_coxeter.g6`, `bases/base_mcgee.g6` | generated from LCF notation by `src/mk_lcf.py` (Tutte–Coxeter `[-13,-9,7,-7,9,13]^5`, McGee `[12,7,-7]^8`) |

The five House of Graphs files were re-downloaded while packaging and are byte-identical to the copies here.
House of Graphs lists each graph as it was submitted; vertex numbering in `designs/*.json` refers to the numbering of these exact files.

## Audit notes (paper against logs and reproduction)

The manuscript was audited against the logs on 1 December (see the pull request description). The points raised
then were dealt with on 2 December:

- composite gadgets: the paper now states exactly what the logs cover (bases on at most 12 vertices, order bound 63,
  patterns (3,4,5) and (4,4,4)); the missing runs on 4, 6, 8 vertices were added;
- the HiGHS model for the Tutte–Coxeter optimum and its log are now in the package;
- the Cayley scan was re-run and its log added; the undecided graphs are settled by the orbit inequality;
- the sentence of the abstract about two independent programs now refers to the record graphs only, and the paper
  has a "Scope of verification" paragraph.

Not re-run in any audit: the census for 20 and 22 vertices (logs of the original runs only) and the k = 4 runs.

See the pull request description for the line-by-line audit.
