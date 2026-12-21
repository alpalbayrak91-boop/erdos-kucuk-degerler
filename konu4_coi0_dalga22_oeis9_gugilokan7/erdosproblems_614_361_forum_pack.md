# External Forum Contribution Packages for erdosproblems.com (#614 and #361)

**Author:** Alp Albayrak (Istanbul, Turkiye)  
**Date:** 2026-12-21  
**AI Disclosure:** Computational searches, SAT/C++17 verifiers, and double-checks were conducted with AI assistance (Gemini) and independently verified across distinct implementations.

---

## 1. Ready-to-Post Comment for https://www.erdosproblems.com/614

**Subject / Opening:** Exact values of f(n, 4) and g(n, 4) for n <= 15 (closing n = 15: g(15, 4) = 25, f(15, 4) = 80)

Building on the complement reduction of Tang and Ma (2026), where f(n, 4) = C(n, 2) - g(n, 4) and g(n, 4) = ex(n, F_4) is the maximum number of edges in an n-vertex graph with no 6-vertex subgraph of minimum degree >= 2 (minimal forbidden family F_4 = {2K_3, C_6, B(3,4), Theta(2,2,3), K_{2,4}}, 445 labeled graphs on 6 vertices), we have computed and independently cross-checked the exact values of g(n, 4), f(n, 4), and the triangle-free auxiliary sequence g_tf(n, 4) = ex(n, {K_3, C_6, Theta(2,2,3), K_{2,4}}):

- **g(1..15, 4):** `0, 1, 3, 6, 10, 11, 12, 13, 15, 17, 18, 20, 22, 24, 25`
- **f(6..15, 4):** `4, 9, 15, 21, 28, 37, 46, 56, 67, 80` (cf. A400627 / A400628 for k = 3)
- **g_tf(0..14, 4):** `0, 0, 1, 2, 4, 6, 7, 8, 10, 12, 13, 15, 17, 19, 21`

**New exact closure at n = 15: g(15, 4) = 25, f(15, 4) = 80.**
1. *Lower bound g(15, 4) >= 25:* Achieved by an explicit 15-vertex, 25-edge F_4-free graph (extending the multi-bridged K_5 + K_{2,3}-windmill family, which gives g(n, 4) >= floor((7n - 2)/4) for 8 <= n <= 26 and matches exact g(n, 4) for all 8 <= n <= 15).
2. *Upper bound g(15, 4) <= 25 (m = 26 UNSAT):*
   - Since g(14, 4) = 24, any 15-vertex 26-edge F_4-free graph H has delta(H) >= 2 and Delta(H) >= 4.
   - **Delta(H) in {6..14}:** Exhaustive lazy-cut SAT (PySAT CaDiCaL195) across all 124 canonical neighborhood templates H[N(v_0)] proves UNSAT (70.06s, 109,708 F_4 cuts).
   - **Delta(H) = 5 with a degree-5 vertex in a triangle (e_0 >= 1):** All 10 non-empty 4-vertex neighborhood templates prove UNSAT via PySAT CaDiCaL195 (116.88s, 62,824 F_4 cuts).
   - **Delta(H) <= 5 with no degree-5 vertex in a triangle (covers both Delta = 4 and Delta = 5, e_0 = 0):** By double counting from g_tf(14, 4) = 21, we have g_tf(15, 4) <= floor(15 * 21 / 13) = 24 < 26, so H must contain a triangle T = {a, b, c}. All three vertices of T have degree <= 4, giving <= 6 cross-edges to H_12 = H \ T, which is triangle-free (no 2K_3) and F_4-free, hence e(H_12) <= g_tf(12, 4) = 17. Equality 3 + 6 + 17 = 26 is forced. Exhaustive `nauty-geng -t -D5 12 17:17` (151,207 graphs) yields exactly 10 non-isomorphic F_4-free graphs H_12, and brute-force checking of all valid 2-edge-per-vertex triangle attachments confirms 0 valid 15-vertex extensions (0.40s in C++17; cross-checked by brute force in Python).

Code and reproducible witnesses are available in our open repository (`erdos-kucuk-degerler`, branch `feat/FLEX-202612150040-D1272F`).

---

## 2. Ready-to-Post Comment for https://www.erdosproblems.com/361

**Subject / Opening:** Exact values a(1..90) at c = 1/2 and exact 3-regime identity on 1 <= n <= 90

For the canonical case c = 1/2 of Erdős Problem #361 — defining a(n) = max |A| over A subset {1, ..., floor(n/2)} with no subset summing to n — we have independently computed and cross-checked all exact values for 1 <= n <= 90 across multiple independent engines (Python/PySAT RC2 + CaDiCaL153 Totalizer + Z3 Optimize + 128-bit C++17 branch-and-bound, 0.296s):

- **a(1..90):** `0, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 7, 8, 7, 9, 8, 9, 8, 10, 8, 10, 9, 11, 9, 11, 9, 12, 10, 12, 10, 13, 10, 13, 11, 14, 11, 14, 11, 15, 12, 15, 12, 16, 12, 16, 13, 17, 13, 17, 13, 18, 14, 18, 14, 19, 14, 19, 15, 20, 15, 20, 15, 21, 16, 21, 16, 22, 16`

**Exact 3-regime identity for all 1 <= n <= 90:**
a(n) = max(L_tri(n), O_even(n), U_opt(n)), where:
1. L_tri(n) = max {k <= floor(n/2) : k(k+1)/2 < n} (matches A003056(n-1) for 1 <= n <= 32, then diverges at n = 33 where a(33) = 8 > 7);
2. O_even(n) = floor(n/4) for odd n (achieved by {2, 4, ..., 2*floor(n/4)}, strictly beating L_tri for all odd n >= 33);
3. U_opt(n) = floor(n/2) - floor(n/3) + 1 for n >= 4 (achieved by {floor(n/3), ..., floor(n/2)}, matching exact a(n) = floor((n+10)/6) for all even n in 32..90).

This finite exact profile illustrates cleanly the parity oscillation between limit points 1/4 (odd n) and 1/6 (even n) established in recent preprints (Matijasevick, arXiv:2611.17205v1; Zhuang-Li-Cai-Yang, arXiv:2612.28414v1). Code and witnesses are in `erdos-kucuk-degerler`, branch `feat/FLEX-202612150040-D1272F`.
