# Erdős Problem #585: small values and explicit constructions (research note)

Author: Alp Albayrak (independent researcher). Contact: through this GitHub repository (issues).

`main.tex` / `main.pdf`: the note "Small values and explicit constructions for Erdős Problem #585: graphs
without two edge-disjoint cycles on the same vertex set". It records the exact values a(1..14) (a(1..10) were
reported earlier by others and are only reproduced here), 48 <= a(15) <= 49, a proved family with 4n - 10 / 4n - 11
edges, a computer-assisted family with 4.25 n - 13 edges, a computer-assisted family T(m) giving 4.5 n - 11.5 edges
for n = 3 mod 10, n >= 73 (version 1.1), and a table of lower bounds for n <= 80. Every
statement in the note is labelled as proved [P], computer-certified [C], solver-verified [S] or observed [O].
The note does not improve the asymptotic bounds.

Status: preprint, not peer reviewed. Version 1.0 (1 December 2026): Zenodo, doi:10.5281/zenodo.24729898.
Version 1.1 (2 December 2026): the T(m) family for all m >= 21 divisible by 3 (was a conjecture) and two
corrections (see the paragraph "Version 1.1" in the introduction of `main.tex`).

## Files

- `main.tex`, `references.bib`, `table.tex` (generated), `main.pdf` (compiled).
- `data/lower_bounds.csv`: one witness graph (graph6) per n <= 80, with its construction and the file in
  `adaylar/s3_e585_ayni_koseli_iki_cevrim/tanik/` that contains it (snapshot of the record table, 1 Dec 2026).
- `data/table.csv`: the table after closing it under vertex deletion and adding a vertex of degree 3 (written by
  `make_table.py`; derived rows carry their own graph6 witness).
- `scripts/make_table.py`: builds `data/table.csv` and `table.tex` from `data/lower_bounds.csv`. No number in the
  table is typed by hand.
- `scripts/verify_witnesses.py`: re-checks witnesses with two solvers (HiGHS via SciPy, CP-SAT via OR-Tools) and
  checks that each witness is isomorphic to a graph in the named file.
- `scripts/check_derivations.py`: shows that the witnesses for 41 <= n <= 80 are base graphs, members of the
  hyperedge template with vertices deleted, or obtained by adding a vertex of degree 3.
- `scripts/families.py`: independent re-implementation of the cycle, cubic and hyperedge families from the
  definitions in the note; checks vertex and edge counts and the conditions (N0)-(N3), and compares with the
  stored witnesses.
- `scripts/triple_bounds.py`: arithmetic of the triple-packing bound (thresholds, explicit form of the bound;
  since version 1.1 also compared with the actual values of the cubic family).
- `scripts/hyper_bounds.py` (v1.1): edge counts of T(m) (and the degenerate case m = 9), the bound of the T(m)
  family at every n >= 73, thresholds against the other families, and `hyper_table.tex`.
- `scripts/finite_check_table.py` (v1.1): checks the two solver logs of the finite check for T(m)
  (`adaylar/s3_e585_ayni_koseli_iki_cevrim/tum_m/out/kontrol_*.jsonl`) and writes `finite_check_table.tex`.
- The scripts and logs of the T(m) theorem are in `adaylar/s3_e585_ayni_koseli_iki_cevrim/tum_m/`.
- `scripts/necessary_configs.py`: the configurations (N0)-(N3) are 4-regular and split into two edge-disjoint
  Hamiltonian cycles.
- `scripts/second_checker.c`: a second exhaustive checker, written independently of `e585.c` (n <= 16).
- `logs/`: outputs of the checks run while preparing the note.

## Reproduce

From the repository root (needs nauty, Python 3 with scipy and ortools, a LaTeX installation):

```
python3 papers/e585/scripts/make_table.py
python3 papers/e585/scripts/families.py
python3 papers/e585/scripts/check_derivations.py
python3 papers/e585/scripts/verify_witnesses.py --csv papers/e585/data/lower_bounds.csv --nmax 50   # minutes per graph for n > 45
python3 papers/e585/scripts/triple_bounds.py
python3 papers/e585/scripts/hyper_bounds.py
python3 papers/e585/scripts/finite_check_table.py
(cd adaylar/s3_e585_ayni_koseli_iki_cevrim/tum_m && python3 kume_agirlik_dp.py && python3 hakem/hakem_sina.py)
python3 papers/e585/scripts/necessary_configs.py
gcc -O2 -o second_checker papers/e585/scripts/second_checker.c && ./second_checker -s < graphs.g6
cd papers/e585 && pdflatex main && bibtex main && pdflatex main && pdflatex main
```

The exact values are reproduced with the programs in `adaylar/s3_e585_ayni_koseli_iki_cevrim/` (see its README,
sections "Methods" and "a(14) = 44").

## Use of AI tools

The author started and directed the project, set its goals, set up and supervised the workflow of AI systems,
and is responsible for the content and for the decision to publish. AI assistants and agents based on large
language models contributed substantially to the search for proofs and constructions, to writing and running
programs, and to drafting. All computational results were checked with independent programs, and the proofs were
re-checked by AI agents in a separate context; no independent human referee has checked them yet.
