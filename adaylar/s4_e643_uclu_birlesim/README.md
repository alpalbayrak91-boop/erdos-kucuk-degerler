# S4. Erdős #643, triples: small values of g3(n)

**Status: candidate. To our knowledge new for n = 9 and n = 10; not peer reviewed.** Computed
2026-11-28 and 2026-11-29. Problem page: [erdosproblems.com/643](https://www.erdosproblems.com/643)
(open). Not submitted to the OEIS.

## Definition

g3(n) is the maximum size of a family of 3-subsets of [n] that contains no four distinct triples
A, B, C, D with A ∩ B = C ∩ D = ∅ and A ∪ B = C ∪ D. Equivalently: for every 6-set S, at most one of
the ten splittings of S into two disjoint triples lies entirely in the family; or: the map
{A, B} -> A ∪ B is injective on disjoint pairs of the family. In Erdős's notation f(n; 3) = g3(n) + 1,
and in Füredi's and Zhang's notation f_3(n) = g3(n). The property is closed under taking subfamilies,
so "no family of size T" implies "no family of size larger than T".

## Results

| n | g3(n) | lower bound: witness (verified by `dogrula.py`) | upper bound: where it comes from |
|---|---|---|---|
| 6 | 11 | `tanik/n06_t11.txt` | known; recomputed here (`out/yeniden_kosu_n_le_8.log`, `out/sat643_kucuk_sina.log`) |
| 7 | 17 | `tanik/n07_t17.txt` | known; recomputed here (same logs) |
| 8 | 23 | `tanik/n08_t23.txt` | known; recomputed here (same logs; 801 and 293 link graphs) |
| 9 | **30** | `tanik/n09_t30.txt`, `tanik/n09_t30_v2.txt` | `out/kosu_gunlukleri.txt` (sections `n9_T31_*`) and `out/hakem_gunlugu.txt` |
| 10 | **39** | `tanik/n10_t39.txt` | `out/kosu_gunlukleri.txt` (sections `n10_T40_*`) and `out/hakem_gunlugu.txt` |

g3(9) = 30 and g3(10) = 39 are the only new values; each is the formula value of the construction
below, so the new content is the upper bound. The values for n <= 8 were already given in the working
report [erdosproblemaday.com/report/643](https://erdosproblemaday.com/report/643) (2026-07-28, which
also lists the star-plus-matching witnesses and EKR-based symmetry breaking for n = 8); we recomputed
them with our own code and they agree.

**Lower bound (all n).** The family "all triples through vertex 0, plus ⌊(n-1)/3⌋ pairwise disjoint
triples in {1..n-1}" has C(n-1, 2) + ⌊(n-1)/3⌋ triples and no forbidden configuration (Füredi,
Combinatorica 4 (1984) 161-168; the same construction is checked in the report above). For
n = 6..10 these are 11, 17, 23, 30, 39.

## Upper bounds g3(9) <= 30 and g3(10) <= 39: method

Suppose a family F of T triples exists on [n] (T = 31 for n = 9, T = 40 for n = 10). Let L(v) be the
link graph of v, the graph on [n] \ {v} with an edge ab whenever {v, a, b} is in F.

1. **Choice of the vertex.** Rename the vertices so that vertex 0 has the *smallest* degree
   δ = deg(0) (script option `--kip min`) or the *largest* degree d (`--kip maks`, the default).
   - Smallest degree: δ <= ⌊3T/n⌋ (the average is 3T/n), and deleting vertex 0 leaves a valid family
     on n - 1 vertices, so T - δ <= g3(n-1). For n = 9, T = 31 this gives δ in {8, 9, 10}; for n = 10,
     T = 40 (using g3(9) = 30) it gives δ in {10, 11, 12}.
   - Largest degree: d >= ⌈3T/n⌉; for n = 9, d runs from 11 to C(8, 2) = 28.
2. **Link graphs.** The link graph L(0) has δ (or d) edges on the n - 1 remaining vertices. After
   renaming those vertices it is equal to the representative of its isomorphism class produced by
   `nauty-geng`, so only one graph per isomorphism class is tried: 1 286 graphs for n = 9 (smallest
   degree), 10 845 for n = 9 (largest degree), 10 884 for n = 10 (smallest degree).
3. **Satisfiability.** For each link graph, decide whether the other triples (those not through 0)
   can be chosen so that the whole family is valid, has T triples in total, and every vertex has
   degree >= δ (resp. <= d). Every link graph gave "no" (UNSAT / INFEASIBLE), hence g3(n) < T.

Three programs implement step 3. They share the decomposition argument of steps 1-2 and the use of
`nauty-geng`, so they do not test that argument; the n <= 8 re-runs below do, since they reproduce
known values.

| program | solver | how validity is encoded |
|---|---|---|
| `dal643.py` | PySAT (CaDiCaL 1.5.3 by default, Glucose with `--coz`) | via 5-sets: for every 5-set R, at most one of the splittings (e, R \ e) with e in L(0) and R \ e in F; plus validity of the triples avoiding 0 |
| `capraz_cpsat.py` | OR-Tools CP-SAT | straight from the definition: for every 6-set, product variables for its splittings, sum <= 1 (no 5-set reduction) |
| `hakem643.py` | OR-Tools CP-SAT | straight from the definition, with a separately written AND/OR encoding; smallest-degree method only |

`sat643.py` is a plain SAT feasibility check of the definition on all n(n-1)(n-2)/6 triples (no
decomposition). No claim here depends on it; it was only re-run for n <= 7 (`out/sat643_kucuk_sina.log`).
Dependencies: `python-sat`, `ortools`, `nauty-geng` (nauty).

## Which log carries which claim

All logs are in `out/`. Times are wall-clock on a shared machine. The log files `out/kosu_gunlukleri.txt`
and `out/hakem_gunlugu.txt` are the raw outputs of the 28 November runs; the exact command lines were
not saved, so the program and the options are read off the section names and the last line of each
section (`kip=`, `gn1=`).

| section / file | program | n, T | vertex 0 | uses g3(n-1)? | link graphs | result | time |
|---|---|---|---|---|---|---|---|
| `n9_T31_gn1.log` | `dal643.py` (CaDiCaL) | 9, 31 | largest degree | yes (g3(8) = 23) | 10 845 | OLURSUZ (no family) | 164.0 s |
| `n9_T31_nogn1.log` | `dal643.py` (CaDiCaL) | 9, 31 | largest degree | no | 10 845 | OLURSUZ | 258.8 s |
| `n9_T31_glucose.log` | `dal643.py` (Glucose) | 9, 31 | largest degree | yes (23) | 10 845 | OLURSUZ | 158.2 s |
| `n9_T31_cpsat.log` | `capraz_cpsat.py` | 9, 31 | largest degree | no | 10 845 | OLURSUZ | 1381 s |
| `n9_T31_min.log` | `dal643.py` (CaDiCaL) | 9, 31 | smallest degree | yes (23) | 1 286 | OLURSUZ | 39.1 s |
| `hakem_gunlugu.txt`, n = 9 | `hakem643.py` | 9, 31 | smallest degree | yes (23) | 1 286 (221 + 402 + 663) | 0 feasible, 0 unknown | 50 s |
| `n10_T40_min.log` | `dal643.py` (CaDiCaL) | 10, 40 | smallest degree | yes (g3(9) = 30) | 10 884 | OLURSUZ | 643.1 s |
| `n10_T40_cpsat.log` | `capraz_cpsat.py` | 10, 40 | smallest degree | yes (30) | 10 884 | OLURSUZ | 3232 s |
| `hakem_gunlugu.txt`, n = 10 | `hakem643.py` | 10, 40 | smallest degree | yes (30) | 10 884 (1637 + 3252 + 5995) | 0 feasible, 0 unknown | 2160 s |

- **g3(9) <= 30** is supported by six runs of three programs, two decompositions (largest and
  smallest degree) and two SAT solvers. The runs `n9_T31_nogn1.log` and `n9_T31_cpsat.log` do not use
  g3(8) = 23 at all.
- **g3(10) <= 39** is supported by three runs of three programs, all with the smallest-degree
  decomposition and all using g3(9) = 30. The largest-degree decomposition was **not** run for
  n = 10.
- The CP-SAT runs of `hakem643.py` set a time limit per link graph and count "unknown" results;
  the log shows 0 unknown, so no link graph was left undecided.

## Checks run for this write-up

- **Witnesses** (`out/tanik_dogrulama.log`): `dogrula.py --sina` passes its four built-in tests, and
  all 18 witness files in `tanik/` are valid (`gecerli=1`, triple counts as in the file names).
  This covers: n = 6..10 (six files: the five values above and the second n = 9 witness), n = 20 and
  21 (two files, below), and n = 11..19 (ten files, lower bounds only, see below).
- **Small cases re-run** (`out/yeniden_kosu_n_le_8.log`, `out/sat643_kucuk_sina.log`; single process,
  `nice -n 19`, a few seconds): no family of 12 triples for n = 6, 18 for n = 7, 24 for n = 8
  (`dal643.py`, both decompositions; n = 8: 801 and 293 link graphs; `hakem643.py`, n = 8: 293 graphs,
  0 feasible; `capraz_cpsat.py`, n = 7: 78 graphs, none feasible; `sat643.py`: n = 6 and n = 7 give
  SAT at 11 and 17, UNSAT at 12 and 18). Together with the witnesses this gives g3(6..8) = 11, 17, 23
  again. The n = 9 and n = 10 runs were **not** repeated for this write-up.

## Beyond the star: n = 20 and n = 21

The star-plus-matching formula is not optimal for larger n. Füredi's design construction: take a
2-(n, 5, 1) design (every pair of points in exactly one block of size 5) and take all 10 triples of
every block. Two triples from different blocks then never give a forbidden configuration. For
n = 21 this is the projective plane PG(2, 4): 21 blocks, 210 triples, against the formula value
C(20, 2) + 6 = 196. Deleting one point gives n = 20 with 16 blocks of size 5 and 5 of size 4, and
16 · 10 + 5 · 4 = 180 triples, against C(19, 2) + 6 = 177.

- `tanik/pg24_n21_t210.txt` and `tanik/pg24_n20_t180.txt` are valid (`out/tanik_dogrulama.log`).
- `pg24_kontrol.py` finds the blocks inside each witness and checks the structure
  (`out/pg24_kontrol.log`): n = 21: 21 blocks, all of size 5; n = 20: 21 blocks, sizes 4 and 5; in both
  cases blocks meet pairwise in at most one point, every triple of the family lies in exactly one
  block, and every pair of points lies in exactly one block.
- For n = 19 we did not find a design-based family above the formula value 159.

Füredi conjectured f_3(n) <= C(n, 2) for large n. Zhang
([arXiv:2610.34038](https://arxiv.org/abs/2610.34038), October 2026, preprint) states that g3(n) <= C(n, 2)
for every n, sharp when n >= 5 and n ≡ 1, 5 (mod 20); n = 21 is such a case, and the 210-triple
witness above attains it. We have not checked Zhang's proof. The abstract is the source for this
paragraph.

## Open: where does the formula first fail?

Lower bounds from the star-plus-matching family, with verified witnesses
(`tanik/altsinir_n*.txt`): n = 11..19: 48, 58, 70, 82, 95, 110, 125, 141, 159. These are **lower
bounds only**. For n = 11 the elementary bound g3(n) <= ⌊n · g3(n-1) / (n-3)⌋ (delete a vertex: the
remaining family is valid, so T - deg(v) <= g3(n-1) for each v; summing over v gives (n-3)T <= n · g3(n-1))
gives 11 · 39 / 8, i.e. g3(11) <= 53 (Zhang's bound C(11, 2) = 55 is weaker). So
48 <= g3(11) <= 53; the n = 11 exact computation is not done (the same method would need 60 963 link
graphs; this count comes from our working notes and was not recomputed here).

The smallest n at which some family beats C(n-1, 2) + ⌊(n-1)/3⌋ lies in 11..20, since n = 20 already
does. We searched for such a family for 11 <= n <= 19 and found none; this is a negative search
result, **not a proof** that the formula holds there.

## Files

- `dogrula.py`: family validator (standard library only). `python3 dogrula.py --sina` runs its tests;
  `python3 dogrula.py < tanik/n10_t39.txt` validates a witness. Input format: `n: a b c; a b c; ...`
  with vertices 0..n-1.
- `dal643.py`, `capraz_cpsat.py`, `hakem643.py`: the three upper-bound programs; `sat643.py`:
  plain SAT feasibility; `pg24_kontrol.py`: structure check of the n = 20, 21 witnesses.
- `tanik/n<NN>_t<T>.txt`: extremal families for n = 6..10 (two for n = 9);
  `tanik/pg24_n<NN>_t<T>.txt`: n = 20, 21; `tanik/altsinir_n<NN>_t<T>.txt`: lower-bound families for
  n = 11..19 (the second n = 12 file is a different family with the same size).
- `out/`: `kosu_gunlukleri.txt`, `hakem_gunlugu.txt` (upper-bound runs, 28 Nov), `tanik_dogrulama.log`,
  `pg24_kontrol.log`, `yeniden_kosu_n_le_8.log`, `sat643_kucuk_sina.log`.

## Reproduce

```
pip install python-sat ortools     # and nauty (nauty-geng) from your package manager
python3 dogrula.py --sina
for f in tanik/*.txt; do python3 dogrula.py < $f; done
python3 pg24_kontrol.py tanik/pg24_n21_t210.txt tanik/pg24_n20_t180.txt
python3 dal643.py 8 24                      # seconds: no family of 24 triples on 8 points
python3 dal643.py 9 31 --kip min --gn1 23   # about 40 s
python3 hakem643.py 9 31 23 300             # about 1 min
python3 dal643.py 10 40 --kip min --gn1 30  # about 11 min
python3 capraz_cpsat.py 9 31                # about 23 min (largest-degree decomposition, no g3(8) input)
```

The n = 10 runs of `hakem643.py` and `capraz_cpsat.py` take 36 and 54 minutes respectively.

## AI use

These results were produced with AI agents (search and program writing). Every upper bound was
checked with three separately written programs and the witnesses with a separate validator, but no
human referee has reviewed the programs, the decomposition argument or this text.
