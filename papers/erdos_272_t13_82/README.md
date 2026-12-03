# t(13) = 82 in Erdős Problem #272: code and logs

Archive accompanying the note

> Alp Albayrak, *The value t(13) = 82 in Erdős Problem #272 and families with no common element*, version 1.0, 3 December 2026.

`t(N)` is the largest size of a family of distinct subsets of {1,…,N} in which any two members intersect in a
nonempty arithmetic progression. The note shows `t(13) = 82` and `t_ns(N) = C(N,2)+1` for `3 ≤ N ≤ 13`, where
`t_ns` is the maximum over families with no common element, and proves for every N that in such a family each
element lies in at most C(N,2) members.

Every file is listed with its SHA-256 digest in `SHA256SUMS` (`sha256sum -c SHA256SUMS`).

## Contents

| Path | What it is |
|---|---|
| `source/` | LaTeX source of the note |
| `code/e272_hizli.c` | Implementation 2 (C, OpenMP). Usage: `./e272 ns\|all N T logfile` |
| `code/erdos272_bn_fast.cpp` | Implementation 1 (C++, OpenMP), unmodified; its `main` runs a fixed list of cases |
| `code/impl1_driver.cpp` | includes Implementation 1 unchanged and replaces `main` by one taking `N T` |
| `code/check_small_claims.py` | checks the N = 3 example, Proposition 2.1 for N ≤ 14, brute-force t and t_ns for N ≤ 5, and the family W_82, from the definition |
| `code/cpsat_capraz.py` | OR-Tools CP-SAT model used as a cross-check for N ≤ 9 |
| `code/verify_e272_independent.py` | plain Python branch and bound used as a cross-check for N ≤ 9 |
| `code/denetle_tanik.py` | checker for families returned by Implementation 2 |
| `code/birlestir.py` | merges the per-shard logs of the x86-64 runs and checks that every root occurs exactly once |
| `code/verify_fz_fast_3_14.cpp`, `code/e272_bagimsiz.c` | the two programs behind Section 6 of the note |
| `data/W82.txt` | the 82-set family on {1,…,13}, one set per line |
| `data/max_nonstarred/` | all non-starred families of size C(N,2)+1 for N = 4,…,10 (both mirror images listed) |
| `code/enumeration/` | the enumerator behind `data/max_nonstarred/` and a brute-force check for small N |
| `code/degree_theorem_tests/`, `logs/cross/degree_theorem_tests/` | exact and step-by-step tests of the degree theorem (Section 6), N ≤ 12 |
| `logs/impl2_arm64/` | Implementation 2 on a 24-core ARM64 machine: per-root logs for `ns 13 82`, `all 13 83`, `ns 13 80`; `small_N/` has all runs for N ≤ 12 |
| `logs/impl2_x86_64/` | Implementation 2 on x86-64 (two shards, merged): `ns 13 82` and `all 13 83` |
| `logs/impl2_variants/` | 120 runs for N = 8, 9, 10 with reflection, bounds, re-indexing and orderings switched off or changed |
| `logs/impl1/` | Implementation 1: the original run (x86-64, 6 threads) and the runs through the driver (ARM64, 24 threads) |
| `logs/cross/` | outputs of the cross-check programs |

## Reading a log of Implementation 2

One line per canonical root:

```
ROOT idx=630 mask=2115 cand=5183 nodes=591472 res=UNSAT sec=34.588
```

`mask` is the bitmask of the root set (bit i ↔ element i+1), `cand` the number of candidates at the root, `nodes` the
number of search nodes below it, `res` the verdict. The header line carries an `orderhash` of the mode, `N`, `T` and
the vertex order; the program refuses to resume from a log whose hash does not match.

## Reproducing

```
gcc -O3 -fopenmp code/e272_hizli.c -o e272
./e272 ns  13 82 n13_ns_T82.log     # 4152 roots, about 18 minutes on 24 ARM64 cores
./e272 all 13 83 all13_T83.log      # 4159 roots, about 19 minutes
./e272 ns  13 80 ns13_T80.log

g++ -O3 -fopenmp -std=c++17 code/impl1_driver.cpp -I code -o impl1
./impl1 13 82
./impl1 13 80

python3 code/check_small_claims.py data/W82.txt
```

For a "no" answer the node count of every root is deterministic, so a rerun should reproduce the logs line by line
(up to the timing field and the order of lines).

## What this archive does and does not establish

The upper bounds are results of exhaustive search by programs; there is no proof certificate that a small trusted
checker could verify, and nothing has been formalized. See the section "Scope of verification" of the note.

## Caveats about the archived files

The sources and logs are archived unchanged, so that their digests match the runs. Some strings in them say more
than the runs establish; the note, not these strings, states the results.

- `logs/impl1/e272_bn_fast_original_x86_64.log` prints "PROVED t(13)=82 & STRONG KERNEL" after a search over
  non-starred families only. What that run shows is `t_ns(13) <= 81`; `t(13) <= 82` then needs the bound for starred
  families (Yang's Theorem 1.4) or the `all`-mode run of Implementation 2.
- The header comment of `code/erdos272_bn_fast.cpp` mentions N = 14; no N = 14 run is part of this archive.
- The header comment of `code/e272_hizli.c` describes the default vertex order and the default order of avoider
  branches inaccurately; the defaults in the code are the ones described in the note (order key
  (size, -degree, min(m, rho m), m); avoiders in decreasing local degree).
- `data/W82.txt` is the family called `t13_tanik_82.txt` in earlier working notes.

## Licence

Text and data: CC BY 4.0. Code: MIT.

## AI use

The author initiated and directed the project, decided what to check and release, and is responsible for the content.
AI systems (Gemini and Claude models) wrote and ran the programs, carried out the searches and drafted the text.
