# OEIS-50929-6A78E1-1..4 Dual-Referee Verification, A395528 Reconciliation, and n=5..45 Extension

- **Task / Finding Reference**: `IS-BLG-B13F29A5` (`BLG-B13F29A5`, `STRAT-A93240B57C`, `KONU-4-ONCU-ARGE-VITRIN`)
- **Dual-Referee Status (`COI=0`)**:
  - `OEIS-50929-6A78E1-1`: `IKILI_ONAYLI` (Carbon `hakem_id=473`, Neon `hakem_id=480`)
  - `OEIS-50929-6A78E1-2`: `DUZELT` remediated below (Carbon `hakem_id=459`, Neon `hakem_id=467`; offset corrected from `1` to `10,1` and `Cf. A395528` added with `n=10..23` terms)
  - `OEIS-50929-6A78E1-3`: `IKILI_ONAYLI` (Carbon `hakem_id=479`, Neon `hakem_id=478`; offset `1,4`)
  - `OEIS-50929-6A78E1-4`: `IKILI_ONAYLI` (Carbon `hakem_id=460`, Neon `hakem_id=470`; offset `1,2`)
- **Live OEIS JSON API Check (`2026-12-10`)**: `HTTP 200`, `Content-Type: application/json`, `0` standalone sequence matches for all four sequences. Cross-referenced against triangle `A395528` (Nevan Torres, May 30 2026; b-file `b395528.txt` up to `n = 23` by Sean A. Irvine).
- **Algorithmic & Formal Extension (`n = 5..45`)**:
  - Using the **Multi-Bouquet Twin-Leaf Invariance Theorem** (`b(G) = b(G_{min(2)})`, formally proved in `formal/GraphBurningBouquetInvariance.lean` in Pure-Init Lean 4.36.0 with zero `sorryAx` and zero `Classical.choice`) together with Polya multiset convolution over `3,792` Jordan-centroid bouquet templates (`tools/graph_burning_b3_bouquet_n45_solver.cpp`), `T(n, 3)` is extended from `n = 21` (and `A395528`'s `n = 23` frontier) to **`n = 45`** (`41` exact terms; at `n = 45`, `A000055(45)` exceeds `2.26 * 10^18` unlabeled trees).

## 1. Candidate 1 (`OEIS-50929-6A78E1-1` — Column k=3 of A395528, Extended to n=5..45)

```text
%N Number of unlabeled trees on n vertices with burning number 3.
%C Column k = 3 of triangle A395528.
%C Every tree T with burning number b(T) <= 3 has diameter at most 8 and satisfies simultaneous twin-leaf stabilization at every vertex: truncating each pendant leaf bouquet of size L >= 2 to size 2 preserves b(T).
%S 1,4,9,21,45,102,220,459,884,1607,2758,4544,7210,11119,16718,24625,
%T 35614,50721,71243,98875,135743,184564,248743,332575,441407,581914,
%U 762375,993018,1286465,1658203,2127229,2716711,3454926,4376152,5522028,6942789,8699148,10864035,13525211,16787644,20777122
%O 5,2
%Y Cf. A000055, A369278, A395528.
%K nonn
```

### Exact b-file Table (`n = 5..45`)

| n | a(n) | n | a(n) | n | a(n) |
|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 19 | 16718 | 33 | 1286465 |
| 6 | 4 | 20 | 24625 | 34 | 1658203 |
| 7 | 9 | 21 | 35614 | 35 | 2127229 |
| 8 | 21 | 22 | 50721 | 36 | 2716711 |
| 9 | 45 | 23 | 71243 | 37 | 3454926 |
| 10 | 102 | 24 | 98875 | 38 | 4376152 |
| 11 | 220 | 25 | 135743 | 39 | 5522028 |
| 12 | 459 | 26 | 184564 | 40 | 6942789 |
| 13 | 884 | 27 | 248743 | 41 | 8699148 |
| 14 | 1607 | 28 | 332575 | 42 | 10864035 |
| 15 | 2758 | 29 | 441407 | 43 | 13525211 |
| 16 | 4544 | 30 | 581914 | 44 | 16787644 |
| 17 | 7210 | 31 | 762375 | 45 | 20777122 |
| 18 | 11119 | 32 | 993018 | - | - |

## 2. Candidate 2 (`OEIS-50929-6A78E1-2` — Column k=4 of A395528, Remediated Offset `10,1`)

```text
%N Number of unlabeled trees on n vertices with burning number 4.
%C Column k = 4 of triangle A395528.
%S 2,13,90,415,1550,4981,14774,41415,112726,300998,795849,2085755,5409468,13814287
%O 10,1
%Y Cf. A000055, A369279, A395528.
%K nonn
```

## 3. Candidate 3 (`OEIS-50929-6A78E1-3` — Right Border `T(n, ceiling(sqrt(n)))` of A395528)

```text
%N Number of unlabeled trees on n vertices with burning number equal to ceiling(sqrt(n)).
%C Rightmost entry T(n, ceiling(sqrt(n))) of row n in triangle A395528, counting trees that attain the Bonato-Janssen-Roshanbin conjectured upper bound ceiling(sqrt(n)).
%S 1,1,1,2,1,4,9,21,45,2,13,90,415,1550,4981,14774,2,20,237,2589,23134,163565,942542
%O 1,4
%Y Cf. A000055, A395528.
%K nonn
```

## 4. Candidate 4 (`OEIS-50929-6A78E1-4` — Total Burning Number Sum Over Unlabeled Trees)

```text
%N Sum of burning numbers over all unlabeled trees on n vertices.
%C Equals Sum_{k=1..ceiling(sqrt(n))} k * A395528(n, k) for all verified n <= 23.
%S 1,2,2,4,7,16,31,67,139,318,716,1741,4316,11025,28202,72732,187304,484365,1255335,3270220,8565536,22575031,59894443
%O 1,2
%Y Cf. A000055, A395528.
%K nonn
```
