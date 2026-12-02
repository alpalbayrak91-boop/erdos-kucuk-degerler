# S3. Erdős #585: no two edge-disjoint cycles on the same vertex set

**Status: candidate (ADAY_YENI).** Computed 2026-11-28 and 2026-11-29. Reported in
[teorth/erdosproblems issue #563](https://github.com/teorth/erdosproblems/issues/563); not submitted to the OEIS.

**Credit.** The values a(1)..a(10) = 0, 1, 3, 6, 9, 12, 16, 19, 23, 27 were already published in
the working report "Erdős Problem #585: Same-vertex-set cycles — working report"
(https://erdosproblemaday.com/report/585, 2026-07-28; built by Patrick White with Claude). That
report also gives the lower bound a(11) >= 30. Here those ten values were recomputed with
independent code. **New in this work:**
- a(11) = 31, computed by two methods;
- a(12) = 36, from the certified ladder (method (c));
- a(13) = 39: the upper bound is method (d), the lower bound is the construction below;
- **a(14) = 44, with exactly 3 extremal graphs, and 164 extremal graphs for n = 13: full certified
  ladder to n = 14 (section "a(14) = 44", folder `a14_merdiven/`);**
- the number of extremal graphs (isomorphism classes) for n <= 14;
- the structure of the extremal graphs: for 2 <= n <= 13, a(n) = 2n - 3 + A006856(n - 2), and the
  join of K_2 with an extremal graph of girth >= 5 is extremal (section "Structure");
- lower bounds from that construction: a(14) >= 43, a(15) >= 48, a(16) >= 52, a(17) >= 56,
  a(18) >= 61, and a(n) >= 4n - 12 for every n >= 17;
- these graphs have no 4-regular subgraph at all, so the same values and bounds hold for the
  maximum number of edges of a graph with no 4-regular subgraph (equal to a(n) for n <= 14);
- **search results (28 Nov, section "Search"): a(14) >= 44, a(16) >= 53, a(17) >= 58, a(18) >= 62,
  a(n) >= 66, 71, 75, 80, 84, 89 for n = 19..24, and a(n) >= 94, 99, 103, 108, 112, 117, 122, 126
  for n = 25..32, and a(n) >= 130, 135, 140, 145, 149, 154, 158, 163 for n = 33..40 (from the fourth
  round, with a(41) >= 166, a(42) >= 169, a(43) >= 172 by the +3 step). So the identity above fails at n = 14;**
- **a third construction, the cycle family G(C_b, F) (section "Theorem (cycle family)"), with a
  proof: a(n) >= 4n - 10 for odd n >= 17 and a(n) >= 4n - 11 for even n >= 16;**
- **a fourth construction, the cubic family (section "Theorem (cubic family)"), with a
  computer-assisted proof for every m >= 9: a(4m + 3) >= 17m + 2, so a(n) >= 4.25 n - 13 for
  n >= 36; for example a(39) >= 155 and a(59) >= 240;**
- **a fifth construction, the hyperedge template (29 November, section "Hyperedge template (29 November 2026)"):
  the family T(m) for m divisible by 3 has n = 10m/3 + 3 vertices and 15m + 2 = 4.5 n - 11.5 edges and no 4-regular
  subgraph for m = 15, 21, 24, 27, 30 (two solvers, no certificates; for every m >= 21 divisible by 3 this is now a
  computer-assisted theorem, 2 December 2026, see the section "Hyperedge template" and `tum_m/`), so
  a(53) >= 227, a(73) >= 317, a(83) >= 362, a(93) >= 407, a(103) >= 452 (and a(63) >= 272 from a different base for m = 18); with a three-orbit partial system, a pair
  merge, and vertex deletion, the table of lower bounds now runs to n = 80 and is no smaller than any earlier
  bound in this README for 14 <= n <= 80. To our knowledge new; not peer reviewed;**
- a second construction, K_2 joined with the incidence graph of a linear triple system, gives
  a(n) >= 5n - O(sqrt(n)), for example a(41) >= 157 (useful for moderate n only: for large n the
  known bound c n log log n is larger).

## Definition

Problem [585](https://www.erdosproblems.com/585) (open) asks for the maximum number of edges in a
graph on n vertices that contains no two edge-disjoint cycles with the same vertex set. Call a
simple graph G *good* if no vertex set S (|S| >= 3) spans two edge-disjoint Hamiltonian cycles of
G[S]. Then a(n) is the maximum number of edges of a good graph on n vertices. Goodness is preserved
when edges or vertices are deleted.

Because of this closure, two facts determine a(n) = F: (i) some good graph has F edges, and
(ii) no good graph has exactly F + 1 edges.

Some easy facts:
- The union of the two cycles is 4-regular on S, so |S| >= 5.
- a(n) = C(n,2) for n <= 4.
- K5 has two edge-disjoint Hamiltonian cycles, so it is bad, and a(5) = 9.

## Terms

| n | a(n) | (a) geng scan: graphs with a(n) edges / good | (a) graphs with a(n)+1 edges / good | (b) extension ladder: max edges | extremal classes (a) = (b) |
|---|---|---|---|---|---|
| 1 | 0 | 1 / 1 | – | 0 | 1 |
| 2 | 1 | 1 / 1 | – | 1 | 1 |
| 3 | 3 | 1 / 1 | – | 3 | 1 |
| 4 | 6 | 1 / 1 | – | 6 | 1 |
| 5 | 9 | 1 / 1 | 1 / 0 | 9 | 1 |
| 6 | 12 | 5 / 3 | 2 / 0 | 12 | 3 |
| 7 | 16 | 21 / 1 | 10 / 0 | 16 | 1 |
| 8 | 19 | 402 / 12 | 221 / 0 | 19 | 12 |
| 9 | 23 | 10120 / 8 | 5995 / 0 | 23 | 8 |
| 10 | 27 | 596191 / 7 | 395166 / 0 | 27 | 7 |
| 11 | **31** | 27749332 (min degree >= 4) / 8 | 2173681 (min degree >= 5) / 0 | 31 | 8 |
| 12 | **36** | – | – | 36 (method (c)) | 1 (method (c)) |
| 13 | **39** | – | – | 39: reached by K_2 v H (section "Structure"); 40 edges excluded by method (d) and again by the ladder to n = 14 | 164 (ladder to n = 14) |
| 14 | **44** | – | – | 44 (ladder to n = 14, section "a(14) = 44") | 3 (ladder to n = 14) |

The n = 12 row comes from method (c). The n = 13 row comes from method (d), the join construction
and the ladder to n = 14; the n = 14 row comes only from that ladder.

- Method (a) scans every graph with the given number of edges.
- Method (b) builds every good graph above a threshold, so it gives the maximum edge count directly.
- For every n <= 11, the two methods give the same graph6 list of extremal graphs after canonical
  labelling with `nauty-labelg`. The lists are in `tanik/uc_n<n>_m<a(n)>.g6`.
- For 4 <= n <= 10, a(n) - a(n-1) is 3 or 4.
- a(11) = 31 is one more than the bound a(11) >= 30 in the report.
- Good 11-vertex graphs with exactly 30 edges: 1780 classes, by both methods. Method (a) uses
  `geng -d3 11 30:30`, 68718688 graphs; minimum degree >= 30 - 27 = 3 by the argument below. The
  two lists are identical (`tanik/n11_m30_iyi.g6`).
- Running times on this machine (8 cores, shared, 3 parallel parts): n <= 10 takes seconds. At
  n = 11 the 32-edge scan takes 25 s, the 31-edge scan 4 min and the 30-edge scan 7 min. The
  ladder takes about 70 s.

## Structure: two universal vertices plus a graph of girth at least 5

Write K_2 v H for the join: two new adjacent vertices, each joined to every vertex of H. Write
A006856(k) for the maximum number of edges of a graph on k vertices with no 3-cycle and no 4-cycle
([OEIS A006856](https://oeis.org/A006856); set A006856(0) = 0).

**Observation.** For 2 <= n <= 13,

    a(n) = 2n - 3 + A006856(n - 2).

- For 2 <= n <= 12, `yapi.py` reads the extremal graphs in `tanik/` and finds graphs of the form
  K_2 v H, with H free of 3-cycles and 4-cycles, among them: 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1 classes
  for n = 2..12. These are the numbers of extremal graphs of girth >= 5 on 0..10 vertices
  ([OEIS A159847](https://oeis.org/A159847)). So for these n, K_2 v H is extremal for every
  extremal H.
- At n = 7 the extremal graph is K_2 v C_5. The report describes it as K_7 minus a 5-cycle, which
  is the same graph.
- At n = 12 the only extremal graph is K_2 v Petersen. The check is by canonical labelling:
  `nauty-geng -tf 10 15:15 | python3 yapi.py --join | nauty-labelg` gives `tanik/uc_n12_m36.g6`.
- For 6 <= n <= 11 there are also extremal graphs that are not of this form (1, 0, 10, 7, 6, 7
  classes).
- At n = 13 the value 39 = 23 + 16 is reached by K_2 v H for the 3 extremal graphs H on 11
  vertices (`tanik/birlesim_n13_m39.g6`).

**Lemma.** Let H be a triangle-free graph in which every set of t >= 4 vertices spans at most
2t - 5 edges. Then K_2 v H is good.

*Proof.* Let u, v be the two joined vertices. Suppose two edge-disjoint cycles have the same vertex
set S, and let U be their union. U is 4-regular on S, so it has 2|S| edges and |S| >= 5. Put
T = S \ {u, v}, t = |T| and j = |S ∩ {u, v}|. At most 4j edges of U meet {u, v}. So at least
2(t + j) - 4j = 2t - 2j >= 2t - 4 edges of U lie inside T, and these are edges of H. If t >= 4,
this contradicts the hypothesis. If t <= 3, then |S| = 5, so U = K_5 and T spans a triangle of H. ∎

The Lemma (in the form "K_2 v H has no 4-regular subgraph", see below) is also proved in Lean 4 with
Mathlib: [`formal/e585_lemma.lean`](../../formal/e585_lemma.lean); `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`.

**Consequences.**
- The case t = 4 of the hypothesis says that H has no 4-cycle. For 4 <= t <= 14 the values
  A006856(t) = 3, 5, 6, 8, 10, 12, 15, 16, 18, 21, 23 are all at most 2t - 5. So every graph of
  girth >= 5 on at most 14 vertices satisfies the hypothesis, and for 3 <= n <= 16

      a(n) >= 2n - 3 + A006856(n - 2).

  This gives a(13) >= 39, a(14) >= 43, a(15) >= 48 and a(16) >= 52.
- K_2 v K_3 = K_5 and K_2 v C_4 are bad. So on at most 16 vertices, the good graphs with two
  adjacent universal vertices are exactly the graphs K_2 v H with H of girth >= 5.
- **n >= 17.** For every k >= 15 there is a graph H_k on k vertices with 2k - 5 edges that satisfies
  the hypothesis. So a(n) >= 2n - 3 + 2(n - 2) - 5 = 4n - 12 for n >= 17.
  - H_15 is the extremal graph of girth >= 5 on 15 vertices (26 edges) minus one edge.
  - H_{k+1} is H_k plus a new vertex joined to two vertices at distance >= 3 (or in different
    components). By induction H_k has no 3-cycle and no 4-cycle. So such a pair exists unless H_k
    is connected with diameter <= 2, and a graph of diameter <= 2 with no 3-cycle and no 4-cycle
    is a star or a Moore graph (C_5, Petersen, Hoffman–Singleton, or a 57-regular graph on 3250
    vertices). A star has k - 1 edges, and the Moore graphs with 2k - 5 edges are C_5 and Petersen
    only, so none of these has k >= 15 vertices and 2k - 5 edges.
  - The new vertex creates no 3-cycle and no 4-cycle, and a set of t >= 5 vertices containing it
    spans at most 2(t - 1) - 5 + 2 = 2t - 5 edges. So H_{k+1} satisfies the hypothesis.
  - For comparison, adding vertices of degree 3 gives only 3n - 6 (the lower bound in the report).
- **The hypothesis cannot be weakened to 2t - 4 at t = 15.** A006856(15) = 26 = 2 * 15 - 4, and the join of K_2 with
  the unique extremal graph on 15 vertices is bad: all 17 vertices carry two edge-disjoint
  Hamiltonian cycles (`tanik/birlesim_n17_m57_kotu.txt`, checked by `sertifika_dogrula.py`). So
  this construction gives a(17) >= 56, not 57.
- **n = 18.** A006856(16) = 28 = 2 * 16 - 4, and there are 22 extremal graphs. Let H be one of them
  with minimum degree 3 and a vertex x of degree >= 5 (3 of the 22). Then K_2 v H has no 4-regular
  subgraph, so a(18) >= 33 + 28 = 61. Follow the proof of the Lemma:
  - a set T of at most 14 vertices spans at most 2t - 5 edges;
  - a set of 15 vertices spans at most 28 - 3 = 25 = 2t - 5 edges;
  - if T is all of H, at least 2t - 2j = 32 - 2j edges of U lie inside T, and H has only 28 edges.
    So j = 2 and U contains all 28 edges of H. Then x has degree >= 5 in U.
- The equality cannot continue for large n: A006856(k) grows like k^(3/2), while
  a(n) <= n (log n)^O(1) by Chakraborti, Janzer, Methuku and Montgomery. The equality already
  fails at n = 14: a search found good graphs with 44 edges (section "Search").

**No 4-regular subgraph.** The proof of the Lemma uses only that U is 4-regular. So under the
hypothesis of the Lemma, K_2 v H has no 4-regular subgraph at all. Write r(n) for the maximum number
of edges of a graph on n vertices with no 4-regular subgraph. Then:
- r(n) <= a(n) for every n, because the union of two edge-disjoint cycles on the same vertex set
  is 4-regular;
- every lower bound in this section is a lower bound for r(n);
- r(n) = a(n) for n <= 14 (for n = 14: the three extremal graphs have no 4-regular subgraph).

`dort_duzenli.py` looks for a 4-regular subgraph by integer programming. It shares nothing with
`e585.c`. Results (`out/dort_duzenli.log`):
- none in the 45 extremal graphs for n <= 12 (so for n <= 12 the two problems have the same
  extremal graphs);
- none in the joins behind the bounds for n = 13..18;
- one in the 57-edge join at n = 17 (all 17 vertices).

**Proposition (triple systems).** Let H be a bipartite graph with parts A and B and no 4-cycle, in
which every vertex of B has degree at most 3. The degrees in A are arbitrary. (H is the incidence
graph of a linear hypergraph with edges of size at most 3: A is the set of points, B the set of
edges.) Then K_2 v H has no 4-regular subgraph. In particular it is good.

*Proof.* Let U be a 4-regular subgraph with vertex set S. Put T = S \ {u, v}, a = |T ∩ A|,
b = |T ∩ B| and j = |S ∩ {u, v}|, and let m be the number of edges of U inside T. As in the Lemma,
m >= 2(a + b) - 2j >= 2a + 2b - 4. Every edge of U inside T joins A to B.
1. Every vertex of T ∩ A has degree 4 in U, so m <= 4a. Hence b <= a + 2.
2. For x in T ∩ B let d(x) <= 3 be the number of its U-neighbours in A. Let p be the number of x
   with d(x) = 3 and r the number of x with d(x) <= 1. Then m <= 3p + 2(b - p - r) + r, so
   p >= 2a - 4 + r.
3. m <= 3b gives b >= 2a - 4. With step 1, a <= 6.
4. The p vertices with d(x) = 3 give p triples of points of T ∩ A, and two of them share at most
   one point, because H has no 4-cycle. On a = 3, 4, 5, 6 points there are at most 1, 1, 2, 4 such
   triples, fewer than 2a - 4 = 2, 4, 6, 8. So a <= 2 and p = 0.
5. a = 2: by step 2, r = 0, so every x in T ∩ B is joined to both points of T ∩ A. There is at
   most one such x, as H has no 4-cycle. So |S| <= 5, U = K_5, and the two points of T ∩ A would be
   adjacent. a = 1: every x has d(x) <= 1, so b = r <= 2 by step 2; then |S| <= 5, U = K_5, and two
   vertices of B would be adjacent. a = 0: m = 0, so b <= j <= 2 and |S| <= 4. Each case is
   impossible. ∎

**Consequences.**
- If there is a linear triple system with a points and b triples, then for n = a + b + 2

      a(n) >= r(n) >= 2a + 5b + 1.

  The largest b is the packing number D(a) = 0, 0, 0, 1, 1, 2, 4, 7, 8, 12, 13, 17, 20, 26, ...
  for a = 0, 1, 2, ... ([OEIS A001839](https://oeis.org/A001839)); for a Steiner triple system
  b = a(a - 1)/6.
- For every n, taking the least a with a + D(a) >= n - 2 gives a(n) >= 5n - 9 - 3a, which is
  5n - O(sqrt(n)).
- This is a statement for small and moderate n. For large n the graphs of Pyber, Rödl and
  Szemerédi have no 4-regular subgraph and c n log log n edges, which is more.
- This is better than 4n - 12 for n = 34 and for every n >= 37 (equal for n = 30, 33, 36).
  Examples: a(41) >= 157 from STS(13) and a(78) >= 324 from STS(19).
- Checks: `e585` finds the joins good for the largest packings on 3..7 points (n <= 16) and for 75
  random linear systems with edges of size 2 and 3; `dort_duzenli.py` finds no 4-regular subgraph
  in the joins of the Fano plane, STS(9), STS(13) and STS(19) (`tanik/uclu_*.g6`).
- Leaves of degree 4 do not work in general: for the projective plane of order 3 minus two lines,
  the join has a 4-regular subgraph.

## Theorem (cycle family)

The family below and a proof sketch were found by an automated LLM agent search. The proof
was checked line by line by an AI assistant, and the statement was confirmed for b = 7..20 by integer
programming. The full proof is in [`aile_kaniti.md`](aile_kaniti.md).

**Definition.** Let B = {b_0, ..., b_{b-1}} (indices mod b), let C_b be the cycle b_0 b_1 ... b_{b-1}
and C_b(3) the graph of 3-step chords {b_i, b_{i+3}}. For a subgraph F of C_b(3), the graph
G(C_b, F) has vertices u1, u2, w, the set B, and a set A with one vertex a_e for each edge e of F:
- u1 is adjacent to every other vertex;
- u2 is adjacent to every other vertex except w;
- w is adjacent only to A and to u1;
- B carries the cycle C_b;
- A is independent, and a_e is adjacent to the two ends of e (and to w, u1, u2).

It has n = |E(F)| + b + 3 vertices and 5|E(F)| + 3b + 2 edges.

**Theorem.** If b >= 7 and F ⊆ C_b(3), then G(C_b, F) has no nonempty 4-regular subgraph. In
particular it is good. With F = C_b(3) and with F = C_b(3) minus one edge,

    a(2b + 3) >= 8b + 2   (4n - 10 for odd n >= 17),
    a(2b + 2) >= 8b - 3   (4n - 11 for even n >= 16).

The same bounds hold for r(n). They improve 4n - 12 by 2 (odd n) and 1 (even n).

*Proof sketch.* Let H be 4-regular on a vertex set S, and put S_A = S ∩ A, S_B = S ∩ B. In
R = G - {u1, u2} every vertex of A has degree 3, w is adjacent only to A, and B induces C_b.
1. S ∩ {u1, u2} = ∅: the vertices of A have degree 3, then w and B lose all their neighbours.
2. S ∩ {u1, u2} = {u}: S_A ≠ ∅, and each a ∈ S_A uses all four of its edges (u, w, two vertices of
   B). Counting at w and at u gives |S_A| <= 4 and no H-edge from u to S_B. Counting at S_B gives
   2|S_B| - e(S_B) = |S_A|. S_B = B would give b <= 4; otherwise H[S_B] is a forest of paths,
   |S_B| <= 3, and the vertices of S_A are distinct edges of F inside S_B, too few.
3. u1, u2 ∈ S: a handshake count on S \ {u1, u2} gives an exact identity (E0) between the number t_1
   of vertices of S_A with one neighbour in {u1, u2}, the number t_2 with two, and e(S_B).
   - w ∉ S: then 2|S_B| - e(S_B) = 4 - [u1 u2 ∈ H], which leaves three small configurations of S_B
     (an edge, two non-adjacent vertices, three consecutive vertices of C_b). An edge or three
     consecutive vertices span no 3-step chord, two vertices span at most one, and in each case
     the 8 - 2 [u1 u2 ∈ H] edges to {u1, u2} cannot be placed.
   - w ∈ S: identities (E1)–(E5) follow from counting at w and at {u1, u2}. S_B = B would give
     b <= 6. Otherwise H[S_B] is a forest of paths with c components, and since F has maximum
     degree 2, the vertices of S_B need at least 2c edges to {u1, u2} (E6); together with (E4)
     this gives c <= 2 (E7). For c = 1, S_B is a run of at most 5 consecutive vertices, which spans
     too few 3-step chords. For c = 2, all inequalities are tight and the vertices of S_A would form
     a 3-cycle or a 4-cycle of C_b(3) on S_B; this needs b = 9 or b = 12, and then S_B is
     independent in C_b, so c = 3 or 4.

Notes on the hypotheses (details in `aile_kaniti.md`):
- Cases 1 and 2 hold for every simple graph F on B and every b >= 5.
- In Case 3 with w ∉ S, the configuration of three consecutive vertices needs 2 ≢ ±3 (mod b),
  that is b ≠ 5.
- The bound b >= 7 is used in Case 3 with w ∈ S and S_B = B (b <= 6 there).
- The maximum degree 2 of F is used only in (E6).
- In the subcase c = 2, b = 9 and b = 12 are treated separately: C_9(3) and C_12(3) have 3-cycles
  and 4-cycles as components, but these are independent sets in C_b.

**Checks (`aile.py`, `out/aile.log`).** `aile.py B_MIN B_MAX` prints, for each b, the graph6 of
G(C_b, C_b(3)) and of G(C_b, C_b(3) minus the edge {b_0, b_3}).
- b = 7..20: `dort_duzenli.py` finds no 4-regular subgraph in any of the 28 graphs (n = 16..43).
  For n = 17, 19, 21, 23 the graphs have 58, 66, 74, 82 edges.
- b = 5: both graphs have a 4-regular subgraph (n = 13 with 42 edges, n = 12 with 37 edges). So
  the conclusion fails at b = 5.
- b = 6: C_6(3) is a perfect matching (3 edges). Both graphs (n = 12 with 35 edges, n = 11 with 30
  edges) have no 4-regular subgraph; they have 3 edges fewer than 4n - 10 and 4n - 11.
- After canonical labelling, the search witnesses for n = 17 and n = 19..24 and one of the two for
  n = 16 are members of this family.

## Theorem (cubic family)

In the search witness for n = 31 (121 edges) the graph R = G - {u1, u2} has the same shape as in
the cycle family, except that B carries a cubic graph of girth 5 instead of a cycle. The following
explicit family was obtained by an AI assistant from that observation. The proof is computer-assisted: two
lemmas proved by hand and a finite computation. It is in [`kubik_kaniti.md`](kubik_kaniti.md).

**Definition.** Let B = GP(m, 2) be the generalized Petersen graph: outer vertices x_i with the
cycle x_i x_{i+1}, inner vertices y_i with the edges y_i y_{i+2}, and the spokes x_i y_i (indices
mod m). Let F_k = { x_i y_{i+k}, x_i y_{i-k} }, a 2-regular graph on V(B) with 2m edges. G(B, F_k)
is built as in the cycle family: one vertex a_e for each edge e of F_k, adjacent to the two ends of
e and to w, u1, u2; w adjacent only to the a_e and to u1; u1 universal; u2 adjacent to everything
except w. It has n = 4m + 3 vertices and 17m + 2 edges, that is 4.25 n - 10.75.

**Theorem.** For m = 7 and for every m >= 9, G(GP(m, 2), F_3) has no nonempty 4-regular subgraph.
Hence a(4m + 3) >= r(4m + 3) >= 17m + 2 for these m, and a(n) >= 4.25 n - 13 for every n >= 36
(delete vertices a_e; each deletion removes 5 edges).

*Proof idea.* (1) Counting at w, u1, u2 shows that a 4-regular subgraph H would be small: the
vertices of H in B, and the ends of the chords belonging to its vertices a_e, use at most 12
different indices. (2) The family is invariant under shifting the indices, and every edge of B or
F joins indices that differ by at most 3. So H can be moved, piece by piece, into any member with
at least 34 indices: gaps of size at most 3 between the indices used are kept and larger gaps are
shrunk. (3) So a 4-regular subgraph in some member with m >= 37 would give one in the member
m = 34, and it is enough to check m = 7 and 9 <= m <= 36 by computer.

**Computation.**
- `out/kubik_tam.log` (0/1 program, HiGHS): no 4-regular subgraph for m = 7 and for every m with
  9 <= m <= 70 except m = 59, where the run reached its 1500 s limit without an answer (m >= 37 is
  not needed for the proof).
- `out/kubik_cpsat.log` (CP-SAT): no 4-regular subgraph for m = 7 and for every m with
  9 <= m <= 36, and for m = 40. For m = 52 CP-SAT reached its 900 s limit without an answer.
- CBC agrees for m = 7, 9, 10, 11, 12, 14, 15 (`out/capraz_kubik.log`).
- `kubik_tasima_sina.py`, `out/kubik_tasima.log`: a randomized test of the map in step (2)
  (21,000 index sets, about 1.2 million edges, 0 errors).
- The solvers give no machine-checkable certificate of infeasibility; the statement rests on two
  independent solvers agreeing on the whole range that the proof uses.

**Formal check of the counting.** The arithmetic core of Lemma 1 (from the three counting
identities to |Q| <= 12, and the bounds |S_B| <= 8 in Cases 2 and 3a) is proved in Lean 4 without
Mathlib: [`formal/e585_kubik_sayma.lean`](../../formal/e585_kubik_sayma.lean) (`lean --trust=0`;
axioms: propext, Quot.sound). This covers the arithmetic only, not the graph-theoretic steps.

**Review.** The proof was read by a second model instructed to look for errors (no mathematical
error found; two corrections to the text were made) and tested numerically on graphs where
4-regular subgraphs exist. A council of open-weight models was also asked to find errors; the one
objection raised turned out to be a step that was correct but too terse, and it is now written out.

**What fails, and the limit of this template.**
- k = 2: every member has a 4-regular subgraph on six vertices (u1, u2, one a_e, x_i, y_i, y_{i+2}).
  k = 4: no 4-regular subgraph for 9 <= m <= 14 (computation only).
- m = 6 and m = 8 fail for k = 3: GP(6, 2) has triangles and GP(8, 2) has 4-cycles on the inner
  vertices, and a 4-cycle in R - w together with u1, u2 is a 4-regular subgraph on 6 vertices.
- If a vertex b of B lies on three chords e1, e2, e3, then u1, u2, w, b and the three vertices
  a_{ei} carry a 4-regular subgraph (edges w a_{ei}, u1 a_{ei}, u2 a_{ei}, b a_{ei}, u1 w, u2 b).
  So in this template F has maximum degree at most 2, and with a cubic B the family above has the
  largest possible number of edges, 4.25 n - 10.75. The search graphs with more edges
  (n = 26, 30, 32) are not of this form.

At n = 31 the family gives 121 (the search later found 122). For n <= 43 the search values in the
table below are at least as large as the family. Until 29 November the cubic family together with the two simple steps
below the table was the best bound known here for 44 <= n <= 71; that is no longer true: the hyperedge template
(next sections) gives more for 44 <= n <= 71, see the table.
Witnesses: `tanik/kubik_m<m>_n<n>_e<edges>.g6`.

**Open.** A proof without computation; which cubic graphs B and which 2-regular F work; an
explicit family with more than 4.25 n edges (done on 29 November, section "Hyperedge template"; computer-assisted
proof for all m on 2 December 2026, `tum_m/`).

**Best lower bounds known here (updated 29 November 2026).**

| n | a(n) >= | witness (in `tanik/`) | how obtained |
|---|---|---|---|
| 14 | **44** | `arama_n14_m44.g6` | search (exact value) |
| 15 | 48 | `arama_n15_m48.g6` | search (also K_2 v H, `birlesim_n15_m48.g6`) |
| 16 | 53 | `arama_n16_m53.g6` | search |
| 17 | 58 | `arama_n17_m58.g6` | search |
| 18 | 62 | `arama_n18_m62.g6` | search |
| 19 | 66 | `arama_n19_m66.g6` | search |
| 20 | 71 | `arama_n20_m71.g6` | search |
| 21 | 75 | `arama_n21_m75.g6` | search |
| 22 | 80 | `arama_n22_m80.g6` | search |
| 23 | 84 | `arama_n23_m84.g6` | search |
| 24 | 89 | `arama_n24_m89.g6` | search |
| 25 | 94 | `arama_n25_m94.g6` | search |
| 26 | 99 | `arama_n26_m99.g6` | search |
| 27 | 103 | `arama_n27_m103.g6` | search |
| 28 | 108 | `arama_n28_m108.g6` | search |
| 29 | 112 | `arama_n29_m112.g6` | search |
| 30 | 117 | `arama_n30_m117.g6` | search |
| 31 | 122 | `arama_n31_m122.g6` | search |
| 32 | 126 | `arama_n32_m126.g6` | search |
| 33 | 130 | `arama_n33_m130.g6` | search |
| 34 | 135 | `arama_n34_m135.g6` | search |
| 35 | 140 | `arama_n35_m140.g6` | search |
| 36 | 145 | `arama_n36_m145.g6` | search |
| 37 | 149 | `arama_n37_m149.g6` | search |
| 38 | 154 | `arama_n38_m154.g6` | search |
| 39 | 158 | `arama_n39_m158.g6` | search |
| 40 | 163 | `arama_n40_m163.g6` | search |
| 41 | 166 | `tablo_n41_e166.g6` | +3 step from the n = 40 witness |
| 42 | 169 | `tablo_n42_e169.g6` | pair merge (also +3 from n = 41) |
| 43 | 172 | `tablo_n43_e172.g6` | cubic family, m = 10 (also +3 from n = 42) |
| 44 | 178 | `tablo_n44_e178.g6` | pair-merge graph of n = 45 minus one vertex a of degree 5 |
| 45 | 183 | `tablo_n45_e183.g6` | pair merge |
| 46 | 186 | `tablo_n46_e186.g6` | pair merge |
| 47 | 190 | `tablo_n47_e190.g6` | pair-merge graph of n = 49 minus two vertices a of degree 5 |
| 48 | 197 | `tablo_n48_e197.g6` | three-orbit system, m = 15 (T(15) minus 5 vertices a has as many edges) |
| 49 | 203 | `tablo_n49_e203.g6` | T(15) minus 4 vertices a |
| 50 | 209 | `tablo_n50_e209.g6` | T(15) minus 3 vertices a |
| 51 | 215 | `tablo_n51_e215.g6` | T(15) minus 2 vertices a |
| 52 | 221 | `tablo_n52_e221.g6` | T(15) minus 1 vertex a |
| 53 | 227 | `tablo_n53_e227.g6` | T(15) |
| 54 | 230 | `tablo_n54_e230.g6` | +3 step from n = 53 |
| 55 | 233 | `tablo_n55_e233.g6` | +3 step from n = 54 |
| 56 | 236 | `tablo_n56_e236.g6` | +3 step from n = 55 |
| 57 | 239 | `tablo_n57_e239.g6` | +3 step from n = 56 |
| 58 | 242 | `tablo_n58_e242.g6` | +3 step from n = 57 |
| 59 | 248 | `tablo_n59_e248.g6` | m = 18 base minus 4 vertices a |
| 60 | 254 | `tablo_n60_e254.g6` | m = 18 base minus 3 vertices a |
| 61 | 260 | `tablo_n61_e260.g6` | m = 18 base minus 2 vertices a |
| 62 | 266 | `tablo_n62_e266.g6` | m = 18 base minus 1 vertex a |
| 63 | 272 | `tablo_n63_e272.g6` | T'(18), the different base for m = 18 (`hiper_aile.py tam18 18`) |
| 64 | 275 | `tablo_n64_e275.g6` | +3 step from n = 63 |
| 65 | 278 | `tablo_n65_e278.g6` | +3 step from n = 64 |
| 66 | 281 | `tablo_n66_e281.g6` | +3 step from n = 65 |
| 67 | 284 | `tablo_n67_e284.g6` | +3 step from n = 66 |
| 68 | 287 | `tablo_n68_e287.g6` | T(21) minus 5 vertices a |
| 69 | 293 | `tablo_n69_e293.g6` | T(21) minus 4 vertices a |
| 70 | 299 | `tablo_n70_e299.g6` | T(21) minus 3 vertices a |
| 71 | 305 | `tablo_n71_e305.g6` | T(21) minus 2 vertices a |
| 72 | 311 | `tablo_n72_e311.g6` | T(21) minus 1 vertex a |
| 73 | 317 | `tablo_n73_e317.g6` | T(21) |
| 74 | 320 | `tablo_n74_e320.g6` | +3 step from n = 73 |
| 75 | 323 | `tablo_n75_e323.g6` | +3 step from n = 74 |
| 76 | 326 | `tablo_n76_e326.g6` | +3 step from n = 75 |
| 77 | 329 | `tablo_n77_e329.g6` | +3 step from n = 76 |
| 78 | 332 | `tablo_n78_e332.g6` | T(24) minus 5 vertices a |
| 79 | 338 | `tablo_n79_e338.g6` | T(24) minus 4 vertices a |
| 80 | 344 | `tablo_n80_e344.g6` | T(24) minus 3 vertices a |

The value for n = 14 is exact (section "a(14) = 44"). The values for n = 15..40 come from the search below
(n = 15 is also given by the join construction): n = 15..32 from the first three rounds, n = 33..40 from the
fourth round. The values for n = 41..80 are explained in the last column; they come from the hyperedge template
(section "Hyperedge template (29 November 2026)": T(m), the three-orbit system and the pair merge, with deleted
vertices a) and from the two steps
- a(n + 1) >= a(n) + 3 (adding a vertex of degree 3 to a good graph keeps it good, since a vertex on two edge-disjoint
  cycles has degree at least 4);
- deleting a vertex a of the template removes |N(a)| + 3 edges.

Rows with several sources (n = 42, 43, 48) have the same value by each route; the file is the one named. The
witnesses for n = 41..80 are `tanik/tablo_n<n>_e<edges>.g6`; the "how obtained" column was checked by comparing the graph6 strings
(n = 49..53, 68..73 and 78..80 are `hiper_aile.py tam M J` with J vertices deleted, n = 59..63 are `hiper_aile.py tam18 18 J` (J = 4..0), n = 48 is `hiper_aile.py uc 15`; `out/hiper_bayt_esitlik.log`).
Larger n: T(24), T(27), T(30) give a(83) >= 362, a(93) >= 407, a(103) >= 452
(`tanik/hiper_tam_m24_n83_e362.g6`, `hiper_tam_m27_n93_e407.g6`, `hiper_tam_m30_n103_e452.g6`); the older
triple-system bound (Proposition) gives 343, 393, 437 at these n.

For every n = 14..80 the value is at least as large as each earlier construction of this README (the joins,
the cycle family, the cubic family with deleted vertices, the triple-system bound, and the +3 step):
`hiper_tablo_kontrol.py`, `out/hiper_tablo_kontrol.log`. The sentence of earlier versions that the cubic family is the
best bound known here for 44 <= n <= 71 is therefore no longer true. None of these is known to be the
exact value, except a(14) = 44 (below); for n = 15 the value is 48 or 49.

## Hyperedge template (29 November 2026)

**Status.** To our knowledge new; not peer reviewed; computer-assisted (two solvers), no certificates.
The collision check of 28 November (section below) was not repeated for this section. What is proved
here: the edge count, the conditions N1-N3 and the locality lemma. What is only computed: the
statements about T(m) and the other witnesses, each for the listed values of m only. The statement
for all m was a conjecture until 2 December 2026; it is now a computer-assisted theorem (below and `tum_m/`).

**Definition.** Let B = GP(m, 2) as in the cubic family (outer vertices x_i with the cycle x_i x_{i+1},
inner vertices y_i with the edges y_i y_{i+2}, spokes x_i y_i, indices mod m). For a family of
subsets N(a) of V(B), indexed by a set A of new vertices a (the "hyperedges"), let G(B; N) be the
graph with the vertices u1, u2, w, the vertices a and V(B), and the edges
- u1 to every other vertex; u2 to every vertex except w; w to u1 and to every a;
- every a to its set N(a); B keeps its edges; no edge inside A.

Every a is adjacent to w, u1, u2 and N(a). In the cubic family |N(a)| = 2 (the ends of a chord of
F_3). Here |N(a)| = 3 or 4.

**Edge count.** G has n = 3 + |A| + |V(B)| vertices and

    e(G) = e(B) + sum over a of (|N(a)| + 1) + 2n - 4.

(u1 has n - 1 edges, u2 has n - 3 more, w has |A| more; add the edges of B and the edges from A to B.)
So a vertex a with |N(a)| = k brings k + 3 edges: 5 for a chord, 6 for a triple, 7 for a quadruple.

**Necessary conditions.** Each of the following gives a small 4-regular subgraph (checked edge by
edge, and with the integer program, in `out/hiper_karsi_ornekler.log`, produced by `hiper_karsi.py`):
- **(N0)** If two vertices b, b' of N(a) are adjacent in B, then {u1, u2, a, b, b'} spans a K5, which is
  4-regular on 5 vertices (10 edges: u1 u2, u1 and u2 to a, b, b', a b, a b', b b').
- **(N1)** If two vertices b, b' of N(a) have a common neighbour c in B (so their distance in B is 2),
  then {u1, u2, a, b, b', c} has 6 vertices and the 12 edges u1 and u2 to a, b, b', c, and a b, a b',
  c b, c b' form a 4-regular subgraph (an octahedron).
- **(N2)** If a vertex b of B is adjacent to three vertices a1, a2, a3, then {u1, u2, w, b, a1, a2, a3}
  carries the 4-regular subgraph with the edges w a_i, u1 a_i, u2 a_i, b a_i, u1 w, u2 b (7 vertices,
  14 edges).
- **(N3)** If two vertices a, a' have two common neighbours b, b' in B, then {u1, u2, a, a', b, b'}
  carries the octahedron with the edges u1 and u2 to a, a', b, b', and a, a' to b, b' (6 vertices, 12
  edges).

So in a graph of this shape without a 4-regular subgraph, any two vertices of the same set N(a) are at distance at
least 3 in B (N0 excludes distance 1, N1 distance 2), every vertex of B lies in at most two sets N(a), and two sets
share at most one vertex.

**Lemma (locality).** Let B have maximum degree at most 3 (for example B = GP(m, 2)) and let every a
have at most 3 neighbours in B (for example exactly 3). Then every 4-regular subgraph H of G(B; N)
has at most 12 vertices a and at most 36 vertices of B, so |V(H)| <= 51.

*Proof.* Let k and s be the numbers of vertices a and of vertices of B in H, and let e' be the number
of edges of H inside B. Write I for the number of edges of H between A and B, and Γ_A, Γ_B for the
numbers of edges of H from {w, u1, u2} to A and to B.
1. Every vertex a of H has degree 4 in H but at most 3 neighbours in B, so at least one H-edge goes
   to {w, u1, u2}. Since A is independent, k <= Γ_A.
2. Each of w, u1, u2 has degree at most 4 in H, so at most 12 edges of H leave {w, u1, u2}:
   Γ_A + Γ_B <= 12. In particular k <= 12.
3. Counting the edges at the vertices a of H: 4k = Γ_A + I, so I = 4k - Γ_A.
4. Counting the edges at the vertices of B in H: 4s = 2e' + I + Γ_B. Since B has maximum degree 3,
   e' <= 3s/2, so s <= I + Γ_B = 4k - Γ_A + Γ_B.
5. With Γ_B <= 12 - Γ_A and Γ_A >= k: s <= 4k - 2Γ_A + 12 <= 2k + 12 <= 36.
Hence |V(H)| <= 3 + 12 + 36 = 51. ∎

The lemma confines a 4-regular subgraph to at most 51 vertices. It does not by itself reduce the
statements about T(m) below to a finite computation: that needs, in addition, a shifting argument
like Lemma 2 of [`kubik_kaniti.md`](kubik_kaniti.md), which was not done for triples.

**The family T(m), m = 0 mod 3.** The vertices a are the shifts i -> i + 3 for the triples of four
base triples (indices mod m; j = 0, ..., m/3 - 1):

    {x_1, x_11, y_6}, {x_8, y_2, y_5}, {x_7, y_1, y_10}, {x_0, x_3, y_9},    each shifted by i -> i + 3j.

There are 4m/3 vertices a, each vertex of B lies in exactly two triples, and n = 10m/3 + 3,
e(G) = 15m + 2 = 4.5 n - 11.5 (edge count above). `hiper_aile.py tam M` prints the graph (graph6).

| m | n | edges | HiGHS (`dort_duzenli.py`) | CP-SAT (`cpsat_tek.py 900`) | witness |
|---|---|---|---|---|---|
| 15 | 53 | 227 | none (55 s) | none (27 s) | `hiper_tam_m15_n53_e227.g6` |
| 21 | 73 | 317 | none (57 s) | none (40 s) | `hiper_tam_m21_n73_e317.g6` |
| 24 | 83 | 362 | none (37 s) | none (46 s) | `hiper_tam_m24_n83_e362.g6` |
| 27 | 93 | 407 | none (38 s) | none (80 s) | `hiper_tam_m27_n93_e407.g6` |
| 30 | 103 | 452 | none (50 s) | none (112 s) | `hiper_tam_m30_n103_e452.g6` |

- **m = 12 and m = 18 are bad for these base triples** (`out/hiper_karsi_ornekler.log`): T(12) violates N1 (x_1 and x_11 have the
  common neighbour x_0), and T(18) violates N3 (the triples {x_7, y_1, y_10} and its shift by 9 share y_1
  and y_10). Both contain a 4-regular subgraph on 6 vertices.
- **Theorem (computer-assisted, 2 December 2026):** T(m) has no 4-regular subgraph for every m >= 21 divisible
  by 3 (and m = 15, separately by two solvers). Proof: a compression lemma (a 4-regular subgraph whose index set
  has a cyclic gap >= 14 maps into T(m - 3)), a counting lemma and a weight lemma (proved by hand), a small table
  computed exactly by dynamic programming without solvers (two independent programs), which together reduce
  everything to m <= 54, and a check of m = 21, 24, ..., 54 by two solvers (HiGHS, CP-SAT; no certificates).
  Full proofs: `papers/e585/main.tex` (version 1.1, section "All members of T(m)"); scripts and logs:
  `tum_m/` (`denetim.py`, `kume_agirlik_dp.py`, `onsav_sina.py`, `kume_agirlik.py`, `out/kontrol_*.jsonl`,
  referee checks in `tum_m/hakem/` and, for the text of version 1.1, `tum_m/hakem_v11/`, including a test of the
  cuts C1-C5 on a bad variant with a large 4-regular subgraph). Hence a(n) >= 4.5 n - 11.5 for n = 3 mod 10, n >= 73, and
  a(n) >= 4.5 n - 19 for all n >= 73. (Earlier text: "Conjecture: T(m) has no 4-regular subgraph for every
  m >= 21 divisible by 3 (and m = 15). It is verified for m = 15, 21, 24, 27, 30 only.") For m = 15, 21, 24, 27,
  30 no triple violates N1, N2 or N3 (`out/hiper_karsi_ornekler.log`). The definition needs m >= 12: for m = 9
  the shifted triple {x_7, y_1, y_10} has only two elements (y_10 = y_1).
- Values: a(53) >= 227, a(73) >= 317, a(83) >= 362, a(93) >= 407, a(103) >= 452. The older bounds in this
  README (triple systems, cubic family, cycle family) are lower at these n (`out/hiper_tablo_kontrol.log`),
  and e(G)/n tends to 4.5 against 4.25 for the cubic family.

**m = 18: a different base.** For m = 18 the base triples above fail (N3), but another choice of four base triples
(each shifted by i -> i + 3j, indices mod 18) works. `hiper_aile.py tam18 18` uses

    {x_14, y_1, y_11}, {x_13, y_1, y_8}, {x_6, x_9, y_0}, {x_1, x_5, y_9},

and `hiper_aile.py tam18b 18` uses a second base:

    {y_1, y_6, y_9}, {x_0, x_4, y_14}, {x_0, y_10, y_11}, {x_2, x_10, x_14}.

Both give n = 63 and 272 edges (n = 10m/3 + 3 and 15m + 2 at m = 18), and no violation of
N0-N3 (`out/hiper_karsi_ornekler.log`). Both were tested for m = 18 only; nothing is claimed for other m.
The output of `hiper_aile.py` is byte-identical to the stored witnesses.

| n | edges | HiGHS | CP-SAT | witness |
|---|---|---|---|---|
| 63 | 272 | none (26 s) | none (40 s) | `hiper_tam18_m18_n63_e272.g6` |
| 63 | 272 | none (36 s) | none (38 s) | `hiper_tam18b_m18_n63_e272.g6` |

So a(63) >= 272, and deleting vertices a gives a(59..62) >= 248, 254, 260, 266 (table). These bases were found by a
limited search; the search is not exhaustive.

**A partial system (three orbits).** The base triples {x_11, y_0, y_7}, {x_1, x_5, x_10}, {y_2, y_3, y_11}, each
shifted by i -> i + 3j, give m vertices a, n = 3m + 3 and e(G) = 13m + 2.
`hiper_aile.py uc M` prints it.

| m | n | edges | HiGHS | CP-SAT | witness |
|---|---|---|---|---|---|
| 15 | 48 | 197 | none (12 s) | none (10 s) | `hiper_uc_m15_n48_e197.g6` |
| 21 | 66 | 275 | none (9 s) | none (18 s) | `hiper_uc_m21_n66_e275.g6` |
| 24 | 75 | 314 | none (12 s) | none (26 s) | `hiper_uc_m24_n75_e314.g6` |
| 27 | 84 | 353 | none (16 s) | none (31 s) | `hiper_uc_m27_n84_e353.g6` |
| 30 | 93 | 392 | none (17 s) | none (43 s) | `hiper_uc_m30_n93_e392.g6` |

m = 12 and m = 18 are bad (N1 and N3 again, `out/hiper_karsi_ornekler.log`).

**Pair merge (|N(a)| = 4).** In the cubic family G(GP(m, 2), F_3) take two chords with four distinct,
pairwise non-adjacent ends, and replace their two vertices a by one vertex adjacent to the four ends. This
removes 10 edges and adds 7, and removes one vertex. The witnesses (`tanik/hiper_cift_*.g6`) are
m = 10 with one merge (n = 42, 169 edges), m = 11 with two merges (n = 45, 183) and one merge (n = 46, 186),
m = 12 with two merges (n = 49, 200) and one merge (n = 50, 203); in each of them every chord of F_3 is
covered, and every vertex of B lies in exactly two sets N(a).

| n | edges | HiGHS | CP-SAT | witness |
|---|---|---|---|---|
| 42 | 169 | none (9 s) | none (7 s) | `hiper_cift_n42_e169.g6` |
| 45 | 183 | none (11 s) | none (9 s) | `hiper_cift_n45_e183.g6` |
| 46 | 186 | none (5 s) | none (9 s) | `hiper_cift_n46_e186.g6` |
| 49 | 200 | none (19 s) | none (9 s) | `hiper_cift_n49_e200.g6` |
| 50 | 203 | none (8 s) | none (10 s) | `hiper_cift_n50_e203.g6` |

A limit: if sets N(a) of size 4 cover every vertex of B exactly once, then B together with these
vertices a is 4-regular (every vertex of B has 3 neighbours in B and one in A; every a has 4). The merges
above have only one or two sets of size 4, all other sets are chords, and every vertex of B lies in exactly two sets. Merging all chords in pairs (every vertex of B in two sets of size 4)
was bad in the two pairings tried (s = 7 and s = 9) for m = 14 and m = 16 (`out/hiper_karsi_ornekler.log`, part 3).

**Derived values.** Both steps keep goodness, because a subgraph of a graph without a 4-regular
subgraph has none either, and a vertex of degree at most 3 lies on no 4-regular subgraph:
- deleting a vertex a with |N(a)| = k removes k + 3 edges and one vertex;
- adding a vertex of degree 3 adds 3 edges (the +3 step).

**Open questions.**
- A proof, for every m >= 21 divisible by 3, that T(m) has no 4-regular subgraph (a finite computation
  after the Lemma, plus a shifting argument; neither is done).
- Extra edges inside B: the Lemma needs maximum degree 3 in B, and with |N(a)| = 3 every vertex a
  adds 6 edges. Whether B with some vertices of degree 4 or a different B works is open.
- n <= 40: the table rests on the search; no member of the family with n <= 40 is known to be good (the
  smallest verified member has n = 48), so no construction explains or beats those values. See the negative results below.
- Other base triples and other m (not divisible by 3, or other shifts).

**Negative results (limited searches, not exhaustive unless stated).**
- One extra edge inside B for T(15): 40 pairs of vertices of B at distance at least 4 in R - w, chosen at random, were
  tried; every one of them gave a graph with a 4-regular subgraph (0 of 40 good; `out/hiper_ek_kenar.log`).
- B = GP(12, 2): a greedy search (4 rounds) found at most two orbits of triples that are good together, and no
  full system (`out/hiper_m12_arama.log`).
- B = GP(9, 2) with orbits under i -> i + 3: 39 orbits pass the distance and linearity filters, each is good alone, and
  no pair of them is good together (`out/hiper_m9_arama.log`, `iyi_cift=0`). This is exhaustive for those 39 orbits.

**AI use.** The merging idea came from the answer of a council of AI models with open weights. The
verification, the triple template, the Lemma and the search were done with AI agents. No human referee has
checked any of this.

## Search (28 Nov 2026)

After the table of lower bounds from the two constructions was fixed, it was given to AI agents
(LLM-based coding agents) as a target: find a graph with no 4-regular subgraph and more
edges. Two sessions each started 10 subagents (local search, annealing, genetic search, constraint
solving), about 10 minutes of computation each, with `dort_duzenli.py` as the acceptance test.
Every submitted graph was checked again here: 37 graphs were submitted, 36 are valid and 1 has a
4-regular subgraph. The valid ones were checked by `dort_duzenli.py` (all) and by `e585 check`
(all with n <= 17).

| n | 14 | 16 | 17 | 19 | 20 | 21 | 22 | 23 | 24 |
|---|---|---|---|---|---|---|---|---|---|
| bound from the join and triple-system constructions | 43 | 52 | 56 | 64 | 68 | 72 | 76 | 80 | 84 |
| found by search | 44 | 53 | 58 | 66 | 69 | 74 | 77 | 82 | 85 |
| classes submitted (after canonical labelling) | 2 | 2 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

A later round of the same search submitted graphs for n = 18 and n = 25..32. All 20 were checked
here by `dort_duzenli.py` (`out/dort_duzenli.log`); none has a 4-regular subgraph, and they are 20
classes after canonical labelling.

| n | 18 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
|---|---|---|---|---|---|---|---|---|---|
| bound from the join and triple-system constructions | 61 | 88 | 92 | 96 | 100 | 104 | 108 | 112 | 116 |
| cycle family (Theorem) | 61 | 90 | 93 | 98 | 101 | 106 | 109 | 114 | 117 |
| found by search | 62 | 94 | 98 | 103 | 107 | 112 | 116 | 121 | 125 |
| classes submitted (after canonical labelling) | 5 | 1 | 1 | 1 | 1 | 2 | 3 | 3 | 3 |

Witnesses: `tanik/arama_n<n>_m<m>.g6`.

**Third round (28 Nov, evening).** The search kept running against the table. New values:
n = 20: 70, n = 24: 88, n = 26: 99, n = 28: 108, n = 30: 117, n = 31: 122, n = 32: 126. The eleven
new witness graphs (these, and five classes with 48 edges for n = 15) were checked with
`dort_duzenli.py` and with `capraz_denetim.py` (CP-SAT: all; CBC: all but one, which reached the
time limit); none has a 4-regular subgraph. The tables above show the first two rounds; the table
"Best lower bounds known here" has the current values.

**Fourth round (28 Nov, night).** The search kept running against the table. New values:
n = 20: 71, n = 21: 75, n = 22: 80, n = 23: 84, n = 24: 89, and for n = 33..40 the first search
witnesses: n = 33: 130, n = 34: 135, n = 35: 140, n = 36: 145, n = 37: 149, n = 38: 154, n = 39: 158,
n = 40: 163 (before: 129, 132, 135, 140, 145, 150, 155, 158 from the cubic family and the +3 step).
The 23 new witness graphs (13 values of n; for n = 20, 23, 24, 36..39 several graphs per value, not necessarily non-isomorphic) were
checked with `dort_duzenli.py` (all: no 4-regular subgraph) and with `capraz_denetim.py` (CP-SAT: all
`YOK`; CBC: `YOK` for n <= 34 and `BILINMIYOR` at the 120 s limit for n = 35..40). Logs:
`out/dort_duzenli.log`, `out/capraz_arama4.log`. The values for n = 41, 42, 43 follow by the +3 step.

- **The identity a(n) = 2n - 3 + A006856(n - 2) fails at n = 14.** It holds for 2 <= n <= 13.
- **a(14) = 44** (section "a(14) = 44" below). The averaging bound alone gives a(14) <= 45: every
  13 vertices span at most a(13) = 39 edges, and every edge lies in 12 of the 14 such sets, so
  12 a(14) <= 14 * 39. The certified ladder then shows that no good graph on 14 vertices has 45
  edges, and that the graphs with 44 edges form exactly 3 isomorphism classes; these are the 3
  classes that the search had submitted for n = 14.
- The independent runs converged: the 8 valid graphs submitted for n = 14 fall into 2 classes,
  the 9 for n = 16 into 2 classes, the 5 for n = 17 into 1 class.
- **Structure of the new graphs.** One universal vertex u1; one vertex u2 joined to everything
  except a single vertex w; u1 and u2 adjacent. The rest of the graph is triangle-free, has 2 more
  edges than A006856 allows (20, 25, 28 edges on 12, 14, 15 vertices) and contains a few 4-cycles
  (4 to 7). So giving up the single edge u2 w buys two edges elsewhere.
- For n = 17..24 the searchers reported a family with 4n - 10 edges for odd n and 4n - 11 for even
  n. This is the cycle family G(C_b, F); it is now proved for every b >= 7 (section "Theorem
  (cycle family)").
- No graph beating 48 at n = 15 was submitted. At n = 18 the later round gave 62, one more than the
  joins and the cycle family.
- **n = 25..32 (observation, not a proof).** In this range the witnesses of the second round have
  4n - 8 + floor((n - 21)/2) edges, which is 4 to 8 more than the cycle family (the third round
  added one more edge for n = 26, 28, 30, 31, 32). They have the same
  skeleton as the graphs above: u1 universal, u2 adjacent to everything except one vertex, and
  R = G - {u1, u2} triangle-free with e(R) = 2|R| + 2, ..., 2|R| + 5 (it contains 11 to 15
  4-cycles). The n = 18 witnesses have the same skeleton with e(R) = 2|R| - 2. No general
  construction behind these values is known.

**Computer checks of the lemma (`birlesim.sh`, `out/birlesim.log`).**
- k = 3..11: K_2 v H is good for every graph H of girth >= 5 (3, 6, 11, 23, 48, 114, 293, 869 and
  2963 graphs).
- k = 12, 13, 14: K_2 v H is good for every extremal H (7, 1 and 4 graphs).
- k = 15: K_2 v H is bad for the extremal H (see above). K_2 v (H - e) is good for every edge e
  (9 classes, `tanik/birlesim_n17_m56.g6`).
- k = 16: the 3 joins with 61 edges are good (`tanik/birlesim_n18_m61.g6`, about 3 minutes per
  graph).

## Methods

**Checker `e585.c`.**
- For each graph it takes the 4-core of G and goes through every subset S of the core with
  |S| >= 5. In such an S every vertex has at least 4 neighbours in S and G[S] has at least 2|S|
  edges.
- It enumerates the Hamiltonian cycles C1 of G[S], each undirected cycle once. For each C1 it runs
  a depth-first search for a Hamiltonian cycle of G[S] - E(C1).
- For a bad graph it prints a witness (S, C1, C2).
- Leak tests:
  - n = 0, the 1-vertex graph, a single edge, the empty graph on 5 vertices, K4 and K5 - e are all
    good.
  - K5 is bad, with witness `C1=0-1-2-3-4-0 C2=0-2-4-1-3-0`.

**Reference checker `e585_ref.py` (pure Python).** It shares no code with `e585.c`. For every S it
lists all Hamiltonian cycles by permutations, stores them as edge sets, and looks for two disjoint
ones.
- It agrees with `e585.c` on every graph with n <= 8: 1 + 2 + 4 + 11 + 34 + 156 + 1044 + 12346
  graphs, of which 0, 0, 0, 0, 1, 8, 90 and 1834 are bad.
- At n = 11 it was compared on a **sample** of 20000 graphs drawn at random from `geng -d4 11 31:31`
  (seeded `shuf`), plus the 8 extremal graphs (`out/orneklem_n11.txt`). This is a sample, not an
  exhaustive second check.

**Method (a): exhaustive `nauty-geng` scan (`yontem_a.sh`, `f11_tarama.sh`).**
- For n <= 10, every graph with a(n) edges and every graph with a(n) + 1 edges is checked.
- For n = 11 the scan is restricted by minimum degree. Suppose G is good on 11 vertices with M edges
  and v has degree d. Then G - v is good on 10 vertices with M - d edges, so M - d <= a(10) = 27,
  which gives d >= M - 27.
  - M = 32: every good graph has minimum degree >= 5, so `geng -d5 11 32:32` is complete. It
    contains no good graph, so a(11) <= 31.
  - M = 31: `geng -d4 11 31:31` is complete and contains 8 good classes, so a(11) >= 31.
  - M = 30: `geng -d3 11 30:30` is complete and contains 1780 good classes.

**Method (b): vertex-extension ladder (`yontem_b.sh`, `e585 extend`).** This method does not use
geng.
- L_n is the set of all good graphs on n vertices with at least t_n edges, up to isomorphism
  (`nauty-labelg | sort -u`). The thresholds satisfy t_{n-1} = t_n - floor(2 t_n / n).
- Completeness: a good graph with m >= t_n edges has a vertex of minimum degree d <= floor(2m/n).
  Deleting it leaves a good graph with m - d >= t_{n-1} edges, because m - floor(2m/n) is
  nondecreasing in m. So every member of L_n is obtained from L_{n-1} by adding a vertex of minimum
  degree.
- When a vertex is added, only the sets S containing the new vertex are tested (`check -l`). This is
  sound because the parent graph is good.
- Run with t_11 = 30. The class counts are 1, 1, 2, 4, 13, 46, 287, 2115, 25398, 29979, 1788 for
  n = 1..11. The largest edge count in L_n is a(n) for every n.

**Certified upper bounds (`e585 check -c`, `sertifika_dogrula.py`).**
- For every bad graph, `check -c` prints one line `graph6 S C1 C2`, where C1 and C2 are vertex
  sequences.
- `sertifika_dogrula.py` is about 40 lines and imports nothing from `e585.c`. It checks three
  things:
  1. C1 and C2 are cycles whose edges are all in the graph.
  2. C1 and C2 have the same vertex set S.
  3. C1 and C2 have no common edge.
- With the graph6 file passed as an argument, it also checks that every generated graph has a
  certificate.
- Results (`out/sertifika.log`):
  - n = 10, 28 edges: 395166 graphs, 395166 valid certificates, 0 errors.
  - n = 11, `-d5 11 32:32`: 2173681 graphs, 2173681 valid certificates, 0 errors.
  - The two runs took 33 s and 154 s.
- So a(10) <= 27 and a(11) <= 31 depend only on three things: the completeness of nauty-geng, the
  minimum-degree argument, and this short verifier. The certificates are not stored, because they
  can be regenerated in a few minutes.
- The lower bounds rest on explicit good graphs in `tanik/`. Their goodness is confirmed by
  `e585_ref.py`.

## a(14) = 44

**Result.** a(14) = 44. There are exactly 3 good graphs with 44 edges on 14 vertices up to
isomorphism (`a14_merdiven/L14.g6`), and none with 45 or more. For n = 13 there are 164 good graphs
with 39 edges and 36,779 with 38 edges (`a14_merdiven/L13.g6.gz`); this also proves a(13) <= 39
again, without nauty-geng.

**Method.** The certified ladder of method (c), run to n = 14 with the thresholds
t_n = 0, 1, 2, 4, 6, 9, 12, 15, 19, 23, 28, 33, 38, 44 (n = 1..14). Level L_n is the list of all good
graphs on n vertices with at least t_n edges, up to isomorphism. L_n is obtained from L_{n-1} by
adding a vertex v with every neighbourhood for which the new graph has at least t_n edges and v has
minimum degree in it (no upper limit on the number of edges). Every rejected candidate comes with
two edge-disjoint cycles on the same vertex set, checked by `sertifika_dogrula.py`.

*Why the thresholds are enough.* Let G be good on n vertices with e >= t_n edges and let v have
minimum degree, so deg(v) <= floor(2e/n). G - v is good and has at least e - floor(2e/n) edges. The
function e - floor(2e/n) does not decrease when e grows by 1, so G - v has at least
t_n - floor(2 t_n / n) edges. The thresholds satisfy t_{n-1} <= t_n - floor(2 t_n / n) for every
n = 2..14 (with equality each time), so G - v is in L_{n-1} and G is among the candidates.

**Run** (`a14_merdiven/yontem_c.log`; 8 cores, 10,798 s).

| n | t_n | candidates | certificates (all valid) | classes kept | edges: classes |
|---|---|---|---|---|---|
| 11 | 28 | 22,009,718 | 16,459,377 | 2,531,034 | 28..31; 31: 8 |
| 12 | 33 | 21,404,966 | 19,958,694 | 476,615 | 33..36; 36: 1 |
| 13 | 38 | 5,557,097 | 5,443,659 | 36,943 | 38: 36,779; 39: 164 |
| 14 | 44 | 88,395 | 88,382 | 3 | 44: 3 |

**Review of the run** (`a14_merdiven/hakem.log`). The run script does not check the exit status of
its parallel parts, so a part that died would have lost candidates silently. This was checked
afterwards, on another machine, from the level files:
- for every n = 2..14 the number of candidates printed by `e585 extend t_n -a` on L_{n-1} was
  counted again; it equals the number in the log (good + certificates) at every level;
- level 14 was run again in one process with the exit status of every stage checked: 88,395
  candidates, 88,382 certificates (all valid), 13 good graphs, 3 classes, identical to `L14.g6`;
- closure under deleting a vertex: every graph G - v with G in L_n and at least t_{n-1} edges must
  be in L_{n-1}. All 36 such graphs for n = 14, all 333,258 for n = 13 and all 3,932,147 for
  n = 12 are in the lists;
- the 3 graphs of L14 are the 3 classes found independently by the search, and each has no
  4-regular subgraph (`dort_duzenli.py`);
- the numbers of extremal graphs for n <= 12 agree with methods (a), (b), (c).

**Consequence for n = 15: 48 <= a(15) <= 49** (`out/a15_ust_sinir.log`). Each of the three extremal
graphs for n = 14 has degree sequence 13, 12, 6, 6, 6, 5 (nine times).
- A good graph G with 50 edges on 15 vertices would have a vertex v of degree at most 6, and G - v
  has at most a(14) = 44 edges, so deg(v) = 6, every vertex of G has degree at least 6, and G - v is
  one of the three graphs. Then v would be adjacent to all nine vertices of degree 5. So
  a(15) <= 49 (the averaging bound gives only 50).
- If a good graph with 49 edges on 15 vertices has minimum degree 5, deleting such a vertex leaves
  one of the three graphs. All 3 * C(14,5) = 6006 such extensions were tested: each contains two
  edge-disjoint cycles on a common vertex set (6006 certificates, all valid). So a good graph with
  49 edges on 15 vertices, if there is one, has minimum degree 6.

**Method (c): certified ladder, n <= 13 (`yontem_c.sh`).** This is method (b) run in a form in
which no "bad" verdict is trusted.
- Every candidate is generated with `e585 extend -a`, which outputs all candidates and does no test.
- Every candidate is then classified with `check -C -l`.
  - A good candidate goes into L_n.
  - A bad candidate gets a certificate: two edge-disjoint cycles on one vertex set. Each certificate
    is checked by `sertifika_dogrula.py`.
  - So L_n is complete given L_{n-1}.
  - A wrong "good" verdict can only make L_n larger. It cannot break an upper bound.
- **n = 12.** The chain uses the thresholds t = 0, 1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 35 for
  n = 1..12 (`out/yontem_c_n12_t35.log`).
  - Each step satisfies t_{n-1} <= t_n - floor(2 t_n / n); the script checks this.
  - All 445150 certificates are valid and there are 0 errors.
  - L_11(30) is reproduced (1780 + 8 classes). This classification is now certified as well, and no
    longer depends on the 68M-graph `-d3` scan.
  - L_12(35) has 28 classes with 35 edges and 1 class with 36 edges. So **a(12) = 36**, with one
    extremal graph, `tanik/uc_n12_m36.g6`.
- **n = 13.** Extending L_12(35) with t_13 = 41 (41 - floor(82/13) = 35) gives 792 candidates.
  All 792 are certified bad, so a(13) <= 40 (`out/yontem_c_n13_t41.log`).
  - Lower bound: extending L_12 to 39 edges gives 126 good classes,
    `tanik/n13_m39_iyi_altsinir.g6`. These are witnesses only, not a classification.
  - The ladder alone would need the full L_12(34) to decide 40. Method (d) below decides it in
    another way.
- **Independent check of the lower bounds.** `e585_ref2.py` is pure Python: it does a DFS
  enumeration of all Hamiltonian cycles per vertex set and tests every pair.
  - It agrees with `e585.c` on all graphs with n <= 8.
  - It confirms the 8 extremal graphs at n = 11, the extremal graph at n = 12 and all 126 39-edge
    witnesses at n = 13 (`out/ref2.txt`).

**Method (d): no good graph on 13 vertices has 40 edges (`yontem_d.sh`).** Let G be good on 13
vertices with 40 edges, and let v be a vertex of minimum degree d. Then d <= floor(80/13) = 6, and
G - v is good on 12 vertices with 40 - d <= a(12) = 36 edges. So d is 4, 5 or 6.
- **d = 4 or 5.** G - v has 36 or 35 edges, so it is one of the 29 graphs of L_12(35) from
  method (c). G is obtained from it by adding a vertex of minimum degree (`e585 extend 40 -a`).
  This gives 10093 candidates: 9301 with 40 edges and 792 with 41 edges. All 10093 have a valid
  certificate.
- **d = 6.** Every degree is at least 6 and the degree sum is 80, so every degree is at most 8.
  These graphs are generated by `nauty-geng -d6 -D8 13 40:40`, in 256 parts: 23489426 graphs.
  All have a valid certificate (0 errors, 0 missing).
- So a(13) <= 39 (`out/yontem_d.log`). With the lower bound from K_2 v H this gives **a(13) = 39**.
- The d = 6 part depends on the completeness of nauty-geng, as method (a) does. The d = 4, 5 part
  depends on L_12(35) from the certified ladder.
- Check of the generator: `nauty-geng -d6 -D6 13 39:39` gives 367860 graphs, the known number of
  6-regular graphs on 13 vertices ([OEIS A165627](https://oeis.org/A165627)).
- The extremal graphs at n = 13 are not classified here. 126 classes are known
  (`tanik/n13_m39_iyi_altsinir.g6`); 3 of them are the joins K_2 v H
  (`tanik/birlesim_n13_m39.g6`).

**Shared parts.** Methods (a) and (b) share the Hamiltonian-cycle routine of `e585.c`. For n <= 8,
that routine is checked against `e585_ref.py`.

## Collision check (K1, 2026-11-28)

| source | query | result |
|---|---|---|
| erdosproblems.com/585 + forum thread | page and comments | open; 0 comments; no small values; "OEIS: possible" |
| teorth/erdosproblems `data/problems.yaml` | entry 585 | open, `oeis: possible`, unformalized |
| google-deepmind/formal-conjectures | local clone, `gh search prs 585` | no 585.lean on main; open PR #6774 adds one (bounds only, no small values) |
| OpenAlex / arXiv 2404.07190 full text | "edge-disjoint cycles with the same vertex set" | Chakraborti–Janzer–Methuku–Montgomery bounds; no small-n table |
| OpenAlex | "dense graphs without 3-regular subgraphs" | Pyber–Rödl–Szemerédi (1995); no small-n table |
| local OEIS snapshot (2026-01, 392167 sequences) | 0,1,3,6,9,12,16,19,23,27 and sub-windows; 9,...,27,31; 1,3,1,12,8,7,8 | no match (A053096 and A072567 share only short windows) |
| live OEIS (browser, 2026-11-28) | 0,1,3,6,9,12,16,19,23,27 | no match; closest A220657 differs in one term |
| web (Exa) | "Erdős 585 small values" | **erdosproblemaday.com/report/585: a(1..10) published, a(11) >= 30** |
| erdosproblems.ai/problems/585 | page | no exact values |
| erdosproblemaday.com/report/585 | structure: "Petersen", "girth", "join", "universal", "A006856", general constructions | none of these; the only general bound is 3n - 6 (add vertices of degree 3); G_7 is described as K_7 minus a 5-cycle |
| arXiv 2404.07190, arXiv 2410.02437 (Janzer–Steiner–Sudakov) | small cases, join constructions | asymptotic results only |
| web (Exa) | "two universal vertices joined to a girth five graph", "K_2 join Petersen", same-vertex-set cycles | no match |
| local OEIS snapshot | 0,1,2,3,5,6,8,10,12,15,16,18,21,23 and 1,1,1,2,1,2,1,1,1,1,3,7,1,4,1,22 | A006856 and A159847 (used above) |

## Known bounds

- Lower bound: Pyber, Rödl and Szemerédi (J. Combin. Theory Ser. B 63 (1995) 41–54) give graphs
  with about c n log log n edges and no 4-regular subgraph.
- Upper bound: Chakraborti, Janzer, Methuku and Montgomery (Adv. Math. 469 (2025) 110228,
  arXiv:2404.07190) show that n (log n)^{O(1)} edges force such a pair of cycles.

## Reproduce

```
./run.sh        # compiles, runs every check; about 15 minutes on a shared 8-core machine
```

Single checks:

```
gcc -O3 -o e585 e585.c
nauty-geng -q 10 28:28 | ./e585 check -q            # graphs=395166 good=0 -> a(10) <= 27
nauty-geng -q -d5 11 32:32 | ./e585 check -q        # graphs=2173681 good=0 -> a(11) <= 31
./e585 check < tanik/uc_n11_m31.g6                  # 8 lines iyi=1 kenar=31
python3 e585_ref.py < tanik/uc_n11_m31.g6           # same, independent checker (about 1 min per graph)
nauty-geng -q -d5 11 32:32 > m32.g6 && ./e585 check -c < m32.g6 | python3 sertifika_dogrula.py m32.g6   # valid=2173681 errors=0 missing=0
./yontem_b.sh /tmp/ladder 11 30 && cat /tmp/ladder/yontem_b.log
./yontem_c.sh /tmp/c12 "1:0 2:1 3:2 4:4 5:6 6:9 7:12 8:16 9:20 10:25 11:30 12:35"   # a(12) = 36, about 3 min
./yontem_d.sh /tmp/d13 /tmp/c12/L12.g6        # a(13) <= 39, about 20 min with 3 jobs
python3 yapi.py tanik/uc_n*_m*.g6             # join form and 2n - 3 + A006856(n - 2)
./birlesim.sh /tmp/join                       # joins K_2 v H for k <= 14, about 2 min
python3 dort_duzenli.py < tanik/uclu_sts13_n41_m157.g6   # four_regular_subgraph=0 (needs scipy)
python3 aile.py 5 20 | grep -v '^#' | python3 dort_duzenli.py   # cycle family: 1 for b = 5, 0 for b = 6..20
python3 kubik_aile.py 6 18 | grep -v '^#' | python3 dort_duzenli.py   # cubic family, k = 3: 1 for m = 6, 8; 0 for m = 7, 9..18
python3 hiper_aile.py tam 21 | cmp - tanik/hiper_tam_m21_n73_e317.g6   # identical (hyperedge template, T(21))
python3 hiper_aile.py tam18 18 | cmp - tanik/hiper_tam18_m18_n63_e272.g6  # identical (different base, m = 18)
python3 hiper_aile.py tam 21 | python3 dort_duzenli.py                  # four_regular_subgraph=0
PY=python3 PYCP=python3 ./hiper_sina.sh                                  # all new witnesses, both solvers (hours; needs scipy, ortools)
python3 hiper_karsi.py                                                   # N1-N3 examples, T(12), T(18), full pairings
python3 hiper_tablo_kontrol.py                                           # table versus the older constructions
```

## Files

- `e585.c`: checker and extension (`check`, `extend`).
- `e585_ref.py`: independent reference checker.
- `sertifika_dogrula.py`: independent certificate verifier.
- `e585_ref2.py`: second independent checker (DFS enumeration of Hamiltonian cycles).
- `yontem_c.sh`: method (c), the certified ladder.
- `yontem_d.sh`: method (d), a(13) <= 39.
- `yapi.py`: join form of the extremal graphs; `--join` builds K_2 v H.
- `birlesim.sh`: computer checks of the lemma.
- `dort_duzenli.py`: looks for a 4-regular subgraph by integer programming (needs scipy; the reading loop is in `main()`, so the module can be imported).
- `cpsat_tek.py`: the same test with CP-SAT (ortools), one thread, time limit as argument.
- `hiper_aile.py`: the hyperedge template, T(m) (`tam`) and the three-orbit system (`uc`), with optional vertex deletion (graph6).
- `hiper_karsi.py`: examples for N1-N3, the bad members T(12), T(18), full pairings; `hiper_sina.sh`: retests all new witnesses with both solvers; `hiper_tablo_kontrol.py`: checks the table.
- `aile.py`: the cycle family G(C_b, F) (graph6).
- `kubik_aile.py`: the cubic family G(GP(m,2), F_k) (graph6); logs `out/kubik_aile.log`, `out/kubik_tam.log`.
- `kubik_kaniti.md`: proof of the Theorem (cubic family); `kubik_tasima_sina.py`: test of its Lemma 2.
- `capraz_denetim.py`: the same test with CP-SAT and CBC (independent of scipy/HiGHS).
- `aile_kaniti.md`: full proof of the Theorem (cycle family).
- `yontem_a.sh`: method (a) for n <= 10.
- `f11_tarama.sh`: method (a) for n = 11.
- `yontem_b.sh`: method (b).
- `run.sh`: runs everything.
- `tanik/uc_n<n>_m<a(n)>.g6`: all extremal graphs (canonical graph6), n <= 12.
- `tanik/birlesim_n<n>_m<m>.g6`: the joins K_2 v H for the extremal H on n - 2 vertices, n = 13..16
  (and n = 18: the 3 joins with 61 edges).
- `tanik/birlesim_n17_m56.g6`: K_2 v (H - e) for the extremal H on 15 vertices, one graph per edge orbit.
- `tanik/birlesim_n17_m57_kotu.txt`: certificate that the 57-edge join at n = 17 is bad.
- `tanik/arama_n<n>_m<m>.g6`: graphs found by search on 28 Nov (canonical graph6).
- `tanik/uclu_*.g6`: K_2 v (incidence graph) for the Fano plane, STS(9), STS(13) and STS(19).
- `tanik/hiper_tam_m<m>_n<n>_e<edges>.g6`: T(m), m = 15, 21, 24, 27, 30; `tanik/hiper_uc_*.g6`: three-orbit systems; `tanik/hiper_cift_*.g6`: pair merges.
- `tanik/hiper_tam18_*.g6`, `tanik/hiper_tam18b_*.g6`: the two bases for m = 18.
- `tanik/tablo_n<n>_e<edges>.g6`: the table witnesses for n = 41..80.
- `out/`: logs (`out/aile.log`: the cycle family; `out/dort_duzenli.log`: integer-programming checks; `out/hiper_highs.log`, `out/hiper_cpsat.log`, `out/hiper_karsi_ornekler.log`, `out/hiper_bayt_esitlik.log`, `out/hiper_tablo_kontrol.log`, `out/hiper_ek_kenar.log`, `out/hiper_m12_arama.log`, `out/hiper_m9_arama.log`: the hyperedge template).
- `oeis_draft.txt`: OEIS draft.
