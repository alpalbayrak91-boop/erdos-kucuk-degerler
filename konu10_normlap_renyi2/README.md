# Normalized Laplacian Renyi-2 Quantum Entropy Chord-Drop Trees (n = 1..18)

## Overview
For a connected simple graph $G = (V, E)$ of order $n \ge 2$ with symmetric normalized Laplacian $\mathcal{L}(G) = I - D^{-1/2} A D^{-1/2}$ and density matrix $\tilde{\rho}_G = \frac{1}{n}\mathcal{L}(G)$, Cavers-Fallat-Kirkland (2010) establish $\mathrm{Tr}(\mathcal{L}(G)^2) = n + 2 R_{-1}(G)$, where $R_{-1}(G) = \sum_{xy \in E} \frac{1}{d_x d_y}$ is the inverse Randic index. Consequently, the linear (Tsallis-2) and Renyi-2 quantum entropies $S_2(\tilde{\rho}_G) = 1 - \mathrm{Tr}(\tilde{\rho}_G^2) = \frac{n-1}{n} - \frac{2}{n^2} R_{-1}(G)$ strictly decrease under adding a chord $e = (u, v)$ to a tree $T$ if and only if $\Delta R_{-1}(T, e) > 0$, and are preserved (iso-entropic chord) if and only if $\Delta R_{-1}(T, e) = 0$.

## Exact Sequences (n = 1..18, offset 1, 0 matches in OEIS 2026-01 & live oeis.org)
- `a_drop(1..18)` (`b_norm_drop_1_18.txt`): `0, 0, 0, 0, 0, 1, 2, 5, 12, 30, 73, 187, 473, 1229, 3203, 8450, 22383, 59772`
- `a_iso(1..18)` (`b_norm_iso_1_18.txt`): `0, 0, 0, 0, 1, 1, 3, 6, 16, 37, 96, 236, 607, 1549, 4034, 10538, 27795, 73618`
- `a_nl(1..18)` (`b_norm_nl_1_18.txt`): `0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8, 27, 80, 242, 699, 2040, 5870`

## Universal Formal Theorems (Lean 4 Init)
`NormLapRenyi2ChordTheorems.lean` formally proves (pure Lean 4 Init, zero sorry, zero native_decide):
1. Leaf-leaf chord criterion: $\Delta R_{-1}(u,v) > 0 \iff (p-2)(q-2) > 4$.
2. Leaf-leaf iso-entropic Diophantine classification: $(p-2)(q-2) = 4 \iff \{p,q\} \in \{\{4,4\}, \{3,6\}\}$.
3. Star threshold $K_{1,k}$: $k < 4$ increases entropy, $k = 4$ ($n=5$) is iso-entropic, $k \ge 5$ ($n \ge 6$) drops entropy.
4. Non-leaf degree-2 bridge + leaf criterion: $(a-4)(b-1) > 4 \implies a+b+1 \ge 11$, with equality iff $(a,b) \in \{(6,4), (7,3)\}$ (explaining `a_nl(11) = 2`).
5. Entropy monotonicity in $R_{-1}$.
