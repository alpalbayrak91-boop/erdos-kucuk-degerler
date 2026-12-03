# Erdős Problem #810: Exact Determination of M(12) = 40 via Hereditary nauty-geng Cascade and Sharded CP-SAT

**Package:** `STRAT-3181EF3BC9` (merges `EYLEM-59799` & `Erdos #810 M(12) upper-bound closing`)  
**Topic:** `KONU-4-ONCU-ARGE-VITRIN` | **Account:** `parska97` | **Cost:** `0.0000 USD`  
**Primary References:** Burr, Erdős, Graham & Sós (1989), *J. Graph Theory* 13(3):263–282 (`https://doi.org/10.1002/jgt.3190130302`); Thomas F. Bloom, [Erdős Problem #810](https://www.erdosproblems.com/810); [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## 1. Problem Definition & Main Theorem

Let $M(n)$ denote the maximum number of edges in a simple $n$-vertex graph $G = (V, E)$ admitting an $n$-edge-coloring $c : E(G) \to \{0, 1, \dots, n - 1\}$ such that every 4-cycle $C_4$ in $G$ is rainbow (all four edges of every $C_4$ receive four distinct colors). Equivalently, $G$ is valid if and only if the chromatic number of its $C_4$-conflict graph $Q(G)$ satisfies $\chi(Q(G)) \le n$, where $V(Q(G)) = E(G)$ and two edges of $G$ are adjacent in $Q(G)$ whenever they lie on a common 4-cycle in $G$.

For $k \le 12$, define the fixed-palette hereditary extremal function
$$f_{12}(k) = \max\bigl\{|E(H)| : |V(H)| = k,\ \chi(Q(H)) \le 12\bigr\}.$$
By hereditary subgraph restriction, any $k$-vertex subgraph $H$ with $m = |E(H)|$ edges and $\chi(Q(H)) \le 12$ must satisfy $m - d_{\min}(H) \le f_{12}(k - 1)$, where $d_{\min}(H) \le \lfloor 2m / k \rfloor$ by the Handshaking Lemma, hence
$$m - \lfloor 2m / k \rfloor = \lceil (k - 2)m / k \rceil \le f_{12}(k - 1).$$

**Theorem 1 (`M(12) = 40`).** *The exact 12-colorable extremal sequence for $k = 6, \dots, 12$ is*
$$(f_{12}(6), f_{12}(7), f_{12}(8), f_{12}(9), f_{12}(10), f_{12}(11), f_{12}(12)) = (13, 16, 20, 25, 30, 36, 40).$$
*In particular, $M(12) = f_{12}(12) = 40$, and the exact values of $M(n)$ for $n = 1, \dots, 12$ are*
$$(M(1), \dots, M(12)) = (0, 1, 3, 5, 7, 11, 14, 17, 23, 30, 34, 40).$$

## 2. Explicit Lower-Bound Certificate (`M(12) >= 40`)

Starting from the unique 11-vertex, 36-edge 12-colorable graph $H^* = \texttt{JEhvTv\{vr|?}$ (with degree sequence $[7^6, 6^5]$) and adjoining a 12th vertex $v_{11}$ of degree 4 adjacent to $\{0, 1, 2, 5\}$ yields a 40-edge graph $G_{40}$ with degree sequence $[7^{10}, 6, 4]$, maximum codegree $5 \le 6$, maximum 6-vertex induced edge count $13 < 15$ ($K_6$-free), and $164$ copies of $C_4$. The explicit 12-edge-coloring certificate `CERT_12_M40` in `tools/erdos810_m12_cpsat_nauty_bound.py` and `data/erdos810_m12_exact40_witnesses.json` colors all 40 edges with palette $\{0, \dots, 11\}$ so that all 164 copies of $C_4$ are rainbow.

## 3. Upper-Bound Proof (`M(12) <= 40`)

### Step 3.1: Exact Hereditary Base Cases $f_{12}(6), \dots, f_{12}(11)$
1. **$k = 6, f_{12}(6) = 13$:** Exhaustive `nauty-geng 6` enumeration shows $K_6$ ($m=15$, $\omega(Q)=15$), $K_6 - e$ ($m=14$, $\omega(Q)=14$), and $K_6 - P_3$ ($m=13$, $\omega(Q)=13$) are not 12-colorable, while $K_6 - 2K_2$ (the octahedron $K_{2,2,2}$, $m=13$) is the unique 12-colorable 6-vertex graph with 13 edges.
2. **$k = 7, f_{12}(7) = 16$:** All 21 non-isomorphic 7-vertex graphs with $m \ge 17$ fail $\chi(Q(H)) \le 12$, while 5 non-isomorphic witnesses exist at $m = 16$.
3. **$k = 8, f_{12}(8) = 20$:** All 657 non-isomorphic 8-vertex graphs with $m \ge 21$ fail $\chi(Q(H)) \le 12$, while 10 non-isomorphic witnesses exist at $m = 20$.
4. **$k = 9, f_{12}(9) = 25$:** For $m \ge 26$, $m - \lfloor 2m/9 \rfloor \ge 21 > f_{12}(8) = 20$, so Handshaking rules out $m \ge 26$. At $m = 25, d_{\min} \ge 5$, `nauty-geng -d5 9 25:25` yields 4 valid 12-colorable witnesses out of 18.
5. **$k = 10, f_{12}(10) = 30$:** For $m \ge 32$, $m - \lfloor 2m/10 \rfloor \ge 26 > f_{12}(9) = 25$. At $m = 31$, any valid graph must have $d_{\min} \ge 31 - 25 = 6$; `nauty-geng -d6 10 31:31` produces 140 non-isomorphic graphs, and 0/140 are 12-colorable.
6. **$k = 11, f_{12}(11) = 36$:** For $m \ge 37$, $m - \lfloor 2m/11 \rfloor \ge 31 > f_{12}(10) = 30$. At $m = 36$, any valid graph must have $d_{\min} \ge 36 - 30 = 6$; out of all 88,102 non-isomorphic graphs in `nauty-geng -d6 11 36:36`, $H^* = \texttt{JEhvTv\{vr|?}$ is the unique 12-colorable graph.

### Step 3.2: Elimination of $m \ge 42$ at $n = 12$
- **$m \ge 44$:** $m - \lfloor 2m/12 \rfloor \ge 44 - 7 = 37 > f_{12}(11) = 36$, impossible by Handshaking.
- **$m = 43$:** Requires $d_{\min}(G) \ge 43 - 36 = 7$. Exhaustive `nauty-geng -d7 12 43:43` generates 40,413 non-isomorphic graphs; 0/40,413 are 12-colorable.
- **$m = 42$:** Requires $d_{\min}(G) \ge 42 - 36 = 6$.
  - *Subcase $d_{\min}(G) = 7$ (7-regular):* Exhaustive `nauty-geng -d7 -D7 12 42:42` generates 1,547 graphs; 0/1,547 are 12-colorable.
  - *Subcase $d_{\min}(G) = 6$:* Deleting a degree-6 vertex $v$ leaves an 11-vertex, 36-edge 12-colorable graph $G - v$, which must be isomorphic to the unique $H^*$. Testing all $\binom{11}{6} = 462$ degree-6 extensions of $H^*$ yields 0/462 12-colorable graphs.

### Step 3.3: Complete Elimination of $m = 41$ at $n = 12$
Suppose $G$ is a 12-vertex, 41-edge graph with $\chi(Q(G)) \le 12$. Since $41 - d_{\min}(G) \le f_{12}(11) = 36$, we have $d_{\min}(G) \ge 5$. Moreover, $\lfloor 2 \cdot 41 / 12 \rfloor = 6$, so $d_{\min}(G) \in \{5, 6\}$.

- **Case A ($d_{\min}(G) = 5$):** Deleting a degree-5 vertex $v$ yields an 11-vertex, 36-edge 12-colorable graph $G - v \cong H^*$. Testing all $\binom{11}{5} = 462$ degree-5 extensions of $H^*$ proves 0/462 are 12-colorable.
- **Case B ($d_{\min}(G) = 6$):** Since $\sum_{v \in V(G)} \deg_G(v) = 82 = 12 \cdot 7 - 2$, at least two vertices of $G$ have degree 6. For every degree-6 vertex $u \in V(G)$, the 11-vertex induced subgraph $H = G - u$ has:
  1. $|E(H)| = 41 - 6 = 35$ edges;
  2. $d_{\min}(H) \ge d_{\min}(G) - 1 = 5$;
  3. At most $\deg_G(u) = 6$ vertices of degree 5 in $H$ (since only neighbors of $u$ in $G$ can have degree 5 in $H$);
  4. Maximum codegree at most 6 and $\chi(Q(H)) \le 12$ (in particular $\omega(Q(H)) \le 12$).

  An exhaustive sweep of `nauty-geng -d5 11 35:35` across all $3,884,721$ non-isomorphic 11-vertex, 35-edge graphs with $d_{\min} \ge 5$ yields:
  - $2,657,585$ graphs with at most 6 degree-5 vertices and maximum codegree $\le 6$;
  - $913$ graphs with conflict clique number $\omega(Q(H)) \le 12$;
  - Exactly **$183$ non-isomorphic 12-colorable graphs** (`bases_11_35_colorable_183_g6` in `data/erdos810_m12_exact40_witnesses.json`, SHA-256 of sorted list `48feffb4a0fcde11817fac2e3111516f248872cb7856357ad364c3a61dbdba30`).

  Consequently, for any 12-colorable 12-vertex, 41-edge graph $G$ with $d_{\min}(G) = 6$, every degree-6 vertex deletion $G - u$ must belong to this exact 183-graph family $\mathcal{B}_{183}$, and $G$ itself must be obtained from some $H \in \mathcal{B}_{183}$ by adding a degree-6 vertex $v_{11}$ adjacent to all degree-5 vertices of $H$ (so that $d_{\min}(G) = 6$):
  - Testing all $66,990$ such degree-6 extensions across all $H \in \mathcal{B}_{183}$ yields $66,878$ extensions with maximum codegree $\le 6$ ($56,880$ non-isomorphic canonical graphs via `nauty-shortg`);
  - Exactly $537$ raw extensions ($354$ non-isomorphic canonical graphs) satisfy $\omega(Q(G)) \le 12$;
  - Filtering the $354$ canonical graphs by requiring every degree-6 vertex deletion $G - u$ to lie in $\mathcal{B}_{183}$ via `nauty-labelg` leaves **$37$ canonical graphs** (`m41_canon_37_deg6_hereditary_g6`), and requiring all 12 single-vertex deletions $G - w$ to be 12-colorable leaves **$14$ canonical graphs** (`m41_canon_14_all12_hereditary_g6`);
  - Both exact DSATUR backtracking and sharded OR-Tools CP-SAT verify that **$0 / 37$ (and $0 / 354$) are 12-colorable** (`INFEASIBLE`).

This completes the proof that $M(12) = 40$. $\square$
