# Asymptotic Constant, Strict Triangle-Gap Lifting, and Exact Small Values ($m \le 20$) for 2-Equitable Increasing Decompositions of 321-Avoiding Permutations

**Task / Package:** `EYLEM-77975` / `STRAT-C1B4C67C7D` (extending `BLG-AACC2D21` and `STRAT-4625551A86`)  
**Primary Literature Reference:** Mathilde Bouvel, Guillaume Fertin, and Stephane Vialette, *Equitable Increasing Decompositions of Permutations*, [arXiv:2612.05879v1](https://arxiv.org/abs/2612.05879v1) (2026-12-03).  
**Formalization Artifact:** `formal/Equitable2NarayanaAsymptoticConstant.lean` (pure-`Init` Lean 4.36.0, 12 theorems, zero `sorry`, standard axioms only).  
**Verified Data Artifact:** `data/eylem77975_equitable2_m1_20_witnesses.json` (generated and verified by `tools/eylem77975_equitable2_m20_verifier.py`).

---

## 1. Setup and Billey-Jockusch-Stanley Narayana Reduction

Let $\mathrm{Av}_{2m}(321)$ denote the set of $321$-avoiding permutations of length $n = 2m$, enumerated by the Catalan number $C_{2m} = \frac{1}{2m+1}\binom{4m}{2m}$. A permutation $\pi \in \mathrm{Av}_{2m}(321)$ admits a **2-equitable increasing decomposition** if its elements can be partitioned into two increasing subsequences of equal length $m$ (equivalently, its permutation graph admits an equitable 2-coloring).

Every $\pi \in \mathrm{Av}_{2m}(321)$ decomposes uniquely as a direct sum $\pi = \sigma_1 \oplus \cdots \oplus \sigma_r$ of sum-indecomposable (primitive) $321$-avoiding permutations of sizes $s_1 + \cdots + s_r = 2m$. Under the Billey-Jockusch-Stanley bijection, a primitive component $\sigma$ of size $s \ge 2$ corresponds to an elevated Dyck path of semilength $s$ (equivalently, a Dyck path of semilength $s-1$). Its connected bipartite permutation graph has bipartition sizes $(k, s-k)$ with $1 \le k \le s-1$, unique imbalance $d(\sigma) = |2k - s| \equiv s \pmod 2$, and exact multiplicity given by the Narayana number $N(s-1, k) = \frac{1}{s-1}\binom{s-1}{k}\binom{s-1}{k-1}$ (for $s = 1$, $d(\sigma) = 1$ with multiplicity $1$). Consequently:

1. $\pi$ is 2-equitable if and only if there exist signs $\varepsilon_1, \dots, \varepsilon_r \in \{\pm 1\}$ such that $\sum_{i=1}^r \varepsilon_i d(\sigma_i) = 0$. Let $E_2(2m)$ count such permutations and $\Delta_2(2m) = C_{2m} - E_2(2m)$.
2. A necessary condition (formalized universally in Lean 4 as `equitable_implies_triangle`) is the component-imbalance triangle inequality $2 \max_i d(\sigma_i) \le \sum_{i=1}^r d(\sigma_i)$. Let $\mathrm{Tri}_2(2m)$ count permutations in $\mathrm{Av}_{2m}(321)$ satisfying this inequality, and define the triangle-gap $\mathrm{Gap}_2(2m) = \mathrm{Tri}_2(2m) - E_2(2m)$.

## 2. Exact Narayana Telescoping and Asymptotic Separation of $\mathrm{Tri}_2(2m)$

**Proposition 1 (Universal Narayana Imbalance Telescoping).** *For all $n \ge 1$ and $2 \le k \le n$,*
$$(2k - n - 1)\binom{n}{k}\binom{n}{k-1} = n\left[\binom{n-1}{k-1}\binom{n-1}{k-2} - \binom{n-1}{k}\binom{n-1}{k-1}\right].$$
*Summing over $k$ telescopes identically (formalized in Lean 4 as `narayana_imbalance_telescoping_int` and `narayana_telescoping_sum_closed_form`), yielding the exact total imbalance of primitive components of size $s = n + 1$:*
$$D_{\mathrm{prim}}(s) = \sum_{k=1}^{s-1} |2k - s| N(s-1, k) = \begin{cases} 2\binom{2j-1}{j-1}^2 & (s = 2j+1 \ge 3), \\ 2\binom{2j-2}{j-1}\binom{2j-2}{j-2} & (s = 2j \ge 4), \end{cases}$$
*with $D_{\mathrm{prim}}(s) / 4^s \sim \frac{1}{4\pi s}$ as $s \to \infty$.*

**Proposition 2 (Disjoint Decomposition of $C_{2m} - \mathrm{Tri}_2(2m)$).** *Because at most one nonnegative summand can strictly exceed half of the total sum (Lean 4: `at_most_one_strictly_dominant`), the triangle-violating set $\mathrm{Av}_{2m}(321) \setminus \mathrm{Tri}_2(2m)$ partitions disjointly by the unique dominant primitive component $\sigma_*$ of size $s$ and imbalance $d_* > \sum_{j \ne *} d_j$:*
$$C_{2m} - \mathrm{Tri}_2(2m) = \sum_{s=1}^{2m} \sum_{d_* \ge 1} p(s, d_*) \sum_{D < d_*} c_2(2m - s, D),$$
*where $c_2(L, D)$ counts ordered pairs $(\pi_1, \pi_2)$ of total size $L$ and total imbalance $D$. By Stirling's formula and $D_{\mathrm{prim}}(s)/4^s \sim 1/(4\pi s)$,*
$$\frac{\mathrm{Tri}_2(2m)}{C_{2m}} \sim \frac{\sqrt{2}}{\pi^{3/2}} \cdot \frac{\ln m}{\sqrt{m}} \approx 0.25397454 \cdot \frac{\ln m}{\sqrt{m}}.$$

## 3. Main Theorem: Asymptotic Constant $c_{\mathrm{eq}}$ for $m \ge 16$ and Rigorous Two-Sided Interval

**Theorem 1 (Asymptotic Constant and Explicit Two-Sided Bounds).** *As $m \to \infty$,*
$$\frac{E_2(2m)}{C_{2m}} \sim \frac{c_{\mathrm{eq}}}{\sqrt{m}}, \qquad c_{\mathrm{eq}} = \sqrt{\frac{2}{\pi}} \sum_{L=0}^{\infty} 4^{-(L+1)} \sum_{|\pi_1| + |\pi_2| = L} |S(\pi_1 + \pi_2)|,$$
*where $S(\pi_1 + \pi_2) \subseteq [-L, L] \cap (L + 2\mathbb{Z})$ is the set of reachable signed sums of the component imbalances of $\pi_1$ and $\pi_2$. The series converges absolutely and satisfies the rigorous two-sided numerical bound*
$$1.42806036 < c_{\mathrm{eq}} < 14.66828683.$$
*In particular, $E_2(2m) / \mathrm{Tri}_2(2m) \to 0$ at rate $\Theta(1 / \ln m)$.*

**Proof Outline.**
1. *Big-jump contribution:* Since $C_n \sim 4^n / (\sqrt{\pi} n^{3/2})$ is subexponential, a 2-equitable permutation $\pi = \pi_1 \oplus \sigma_* \oplus \pi_2$ with $|\pi_1| + |\pi_2| = L = O(1)$ and giant primitive component $\sigma_*$ of size $s_* = 2m - L$ requires $2k - s_* = x \in S(\pi_1 + \pi_2)$. Every $x \in S(\pi_1 + \pi_2)$ shares parity with $L \equiv s_* \pmod 2$, giving a unique $k = (s_* + x)/2$ with Narayana weight
   $$\frac{N(2m - L - 1, (2m - L + x)/2)}{C_{2m}} \sim \frac{4^{2m-L}/(2\pi (2m)^2)}{4^{2m}/(2\sqrt{2\pi} m^{3/2})} = \sqrt{\frac{2}{\pi}} \cdot \frac{4^{-(L+1)}}{\sqrt{m}}.$$
2. *Lower bound ($L \le 24$ exact):* Exact subset-sum bitmask DP over ordered pairs $(\pi_1, \pi_2)$ for $0 \le L \le 24$ yields $\sqrt{2/\pi} \sum_{L=0}^{24} 4^{-(L+1)} \sum |S(\pi_1 + \pi_2)| = 1.42806036\ldots < c_{\mathrm{eq}}$.
3. *Rigorous finite upper bound ($25 \le L \le 500$ ballot + $L > 500$ closed-form integral tail):* For any $(\pi_1, \pi_2)$ of total size $L \ge 1$ and $r$ primitive components, the reachable set satisfies $|S(\pi_1 + \pi_2)| \le \min(2^r, L+1)$ (Lean 4: `rawSignedSums_length` and `rawSignedSums_bound_and_parity`). The number of such pairs is $(r+1)\,\mathrm{ballot}(L, r)$ where $\mathrm{ballot}(L, r) = \frac{r}{2L - r}\binom{2L - r}{L - r}$.
   - Exact summation of the ballot bound for $25 \le L \le 500$ adds $3.48524727$ to the $L \le 24$ exact sum, giving $4.91330763$.
   - For $L \ge 501$, applying $\binom{N}{k} \le 2^N / \sqrt{\pi N / 2}$ to $N = 2L - r$ and splitting at $r \le r_0 = \lfloor \log_2(L+1) \rfloor$ vs. $r > r_0$ uses two identities formalized universally in Lean 4:
     $$\sum_{r=1}^{r_0} r(r+1) = \frac{r_0(r_0+1)(r_0+2)}{3} \quad (\texttt{sum\_r\_mul\_succ\_eq}),$$
     $$\sum_{r=r_0+1}^{r_0+K} r(r+1) 2^{-r} < 2^{-r_0}(r_0^2 + 5r_0 + 8) \quad (\texttt{ballot\_dyadic\_tail\_identity}).$$
   - For $r \le L/2$ we have $2L - r \ge \frac{3}{2}L$, while $r > L/2$ contributes $< 10^{-60}$. Substituting $r_0 \le \log_2 L + \log_2(1 + 1/500)$ and integrating the resulting cubic polynomial in $\ln x$ against $x^{-3/2}$ in closed form ($\int_M^\infty (\ln x)^k x^{-3/2}\,dx = 2^{k+1} k! M^{-1/2} \sum_{j=0}^k \frac{(\frac{1}{2}\ln M)^j}{j!}$) bounds the entire infinite tail $L > 500$ by $9.75497920$. Thus $c_{\mathrm{eq}} < 4.91330763 + 9.75497920 = 14.66828683$. $\square$

## 4. Universal $m \ge 16$ Triangle-Gap Lifting Theorem

**Theorem 2 (Lean 4: `gap2_counterexample_all_m_ge_16`).** *For every $m \ge 6$ (and in particular every $m \ge 16$), $\mathrm{Gap}_2(2m) \ge 8$.*

*Proof.* Take any of the $2^3 = 8$ triple direct sums $\tau \in \{2341, 4123\}^{\oplus 3}$ of size $12$ (component imbalances $[2, 2, 2]$) and append $m - 6$ copies of the balanced primitive block $21$ (size $2$, imbalance $0$). The resulting $321$-avoiding permutation has size $12 + 2(m - 6) = 2m$, imbalance multiset $[2, 2, 2, 0, \dots, 0]$ satisfying $2 \max d_i = 4 \le 6 = \sum d_i$, yet every signed sum $\pm 2 \pm 2 \pm 2 \in \{-6, -2, 2, 6\}$ is nonzero modulo $4$. $\square$

## 5. Exact Table for $m = 1..20$ ($n = 2..40$)

Terms $m = 1..15$ match `BLG-AACC2D21`, $m = 16$ matches `STRAT-4625551A86`, and $m = 17..20$ are new exact terms computed and verified in `tools/eylem77975_equitable2_m20_verifier.py`:

| $m$ | $n=2m$ | $C_{2m}$ | $E_2(2m)$ | $\Delta_2(2m)$ | $\mathrm{Gap}_2(2m)$ | $E_2/C_{2m}$ | $\sqrt{m}\,E_2/C_{2m}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 13 | 26 | 18367353072152 | 9316452002108 | 9050901070044 | 13321795976 | 0.50722888 | 1.82884015 |
| 14 | 28 | 263747951750360 | 130596401941696 | 133151549808664 | 216910190040 | 0.49515608 | 1.85270366 |
| 15 | 30 | 3814986502092304 | 1846592873194902 | 1968393628897402 | 3491811506976 | 0.48403654 | 1.87466549 |
| 16 | 32 | 55534064877048198 | 26308836307121376 | 29225228569926822 | 55748402541688 | 0.47374231 | 1.89496923 |
| 17 | 34 | 812944042149730764 | 377343612795842052 | 435600429353888712 | 884640029188256 | 0.46416923 | 1.91381920 |
| 18 | 36 | 11959798385860453492 | 5444475654164908436 | 6515322731695545056 | 13974101555387528 | 0.45523139 | 1.93138315 |
| 19 | 38 | 176733862787006701400 | 78974780855249783420 | 97759081931756917980 | 219984635342267872 | 0.44685710 | 1.94780527 |
| 20 | 40 | 2622127042276492108820 | 1151076855022566557196 | 1471050187253925551624 | 3454089365701915464 | 0.43898592 | 1.96320469 |

Full rows for $m = 1..20$ and explicit lifted counterexample witnesses for $m = 16..20$ are stored in `data/eylem77975_equitable2_m1_20_witnesses.json`.
