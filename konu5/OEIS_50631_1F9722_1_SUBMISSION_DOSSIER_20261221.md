# OEIS Submission Dossier — OEIS-50631-1F9722-1 (BLG-92A807BE)

- **Internal Candidate ID**: `OEIS-50631-1F9722-1` (`bulgu:BLG-92A807BE`)
- **Status**: `IKILI_ONAYLI` (Neon `hakem_id=553`, Carbon `hakem_id=823` & `hakem_id=946`) + Universal Lean 4 & Minimal GF Proof (`FLEX-202612141643-B87C84`, 2026-12-21)
- **Novelty Check**: 0 matches in local OEIS mirror (392,167 sequences, Jan 2026) and 0 matches on live `site:oeis.org` web search (2026-12-21).
- **OEIS Channel Rule**: Human submission required by OEIS policy (Alp Albayrak submits at `https://oeis.org/Submit.html` with transparent AI-assisted verification note).

---

## OEIS Entry Fields (Ready to Paste)

### NAME
Minimum number of edge-disjoint copies of K_3^3 and K_4^3 needed to partition the edge set of the complete 3-uniform hypergraph K_n^3.

### DATA
0, 0, 1, 1, 7, 11, 14, 14, 30, 30, 60, 67, 91, 91, 140, 140, 209, 222, 285, 285, 385, 385, 514, 530, 650, 650, 819, 819, 1023, 1045, 1240, 1240, 1496, 1496, 1796, 1821, 2109, 2109, 2470, 2470, 2881, 2912, 3311, 3311, 3795, 3795, 4338, 4372, 4900, 4900

### OFFSET
1,5

### COMMENTS
Each K_4^3 hypergraph covers 4 edges of K_n^3, while each K_3^3 covers 1 edge. Partitioning all C(n, 3) edges of K_n^3 into k copies of K_4^3 and C(n, 3) - 4*k copies of K_3^3 uses C(n, 3) - 3*k hypergraphs in total. Minimizing this count is therefore equivalent to maximizing k, which is the exact 3-(n, 4, 1) packing number D(n, 4, 3) = A001843(n).

Hence a(n) = c_3(K_n^3) = C(n, 3) - 3 * A001843(n) for all n >= 1.

When n == 2 or 4 (mod 6), a Steiner quadruple system S(3, 4, n) exists (Hanani 1960), so D(n, 4, 3) = C(n, 3) / 4 and a(n) = C(n, 3) / 4.

For all k >= 0, a(6*k + 1) = a(6*k + 2) and a(6*k + 3) = a(6*k + 4).

### REFERENCES
- J. Bao and L. Ji, "The completion of determination of maximum packings of triples with quadruples", Journal of Combinatorial Designs, Vol. 24, No. 1 (2016), pp. 28-40 (early view 2015).
- A. E. Brouwer, "On the packing of quadruples without common triples", Ars Combinatoria, Vol. 5 (1978), pp. 3-6.
- H. Hanani, "On quadruple systems", Canadian Journal of Mathematics, Vol. 12 (1960), pp. 145-157.

### LINKS
- AlpLab Bulut Lean 4 Universal Formalization (`konu5/OEIS50631UniversalProof_20261221.lean`, repo `alpalbayrak91-boop/erdos-kucuk-degerler`, branch `feat/FLEX-202612141643-B87C84`).
- Python GF & b-file Verifier (`konu5/oeis_50631_gf_and_bfile_verifier_20261221.py`, `n = 1..1000`, `a(100) = 40425`, `a(1000) = 41541750`).

### FORMULA
- `a(n) = binomial(n, 3) - 3 * A001843(n)` for all `n >= 1`.
- Closed form via Bao-Ji (2015): for `n >= 4`,
  `D(n, 4, 3) = floor(n * (floor((n - 1) * floor((n - 2)/2) / 3) - [n == 0 (mod 6)]) / 4)`,
  and `a(n) = binomial(n, 3) - 3 * D(n, 4, 3)`.
- Exact reduced rational generating function (minimal order 21, `gcd(P, Q) = 1` over Q[x]):
  `G(x) = sum_{n>=1} a(n) x^n = P(x) / ((1 - x)*(1 - x^2)*(1 - x^6)*(1 - x^12))`, where
  `P(x) = x^3 * (1 + 5*x^2 + 4*x^3 - 3*x^4 - 4*x^5 + 12*x^6 + 9*x^8 + 3*x^9 - 3*x^10 - 3*x^11 + 11*x^12 + x^14 + 2*x^15 + 3*x^16 - 2*x^17)`.
- Minimal linear recurrence (holds for all `n >= 0`, with `a(0) = 0`):
  `a(n+21) = a(n+20) + a(n+19) - a(n+18) + a(n+15) - a(n+14) - a(n+13) + a(n+12) + a(n+9) - a(n+8) - a(n+7) + a(n+6) - a(n+3) + a(n+2) + a(n+1) - a(n)`.
- Universal mod-6 identities (all `k >= 0`):
  `a(6*k + 1) = a(6*k + 2) = binomial(6*k + 2, 3) / 4`,
  `a(6*k + 3) = a(6*k + 4) = binomial(6*k + 4, 3) / 4`.
- Asymptotics: `a(n) = n^3 / 24 + O(n^2)`.

### EXAMPLE
- For `n = 5`: `K_5^3` has `C(5, 3) = 10` edges and `D(5, 4, 3) = 1` copy of `K_4^3` (covering 4 edges), leaving 6 single edges (`K_3^3`), so `a(5) = 1 + 6 = 7`.
- For `n = 6`: `C(6, 3) = 20` edges and `D(6, 4, 3) = 3` (Bao-Ji / Brouwer correction lowers the Johnson bound from 4 to 3), leaving `20 - 12 = 8` single edges, so `a(6) = 3 + 8 = 11`.

### PARI/GP
```pari
D43(n) = if(n<4, 0, (n * ((((n-1)*((n-2)\2))\3) - (n%6==0)))\4);
a(n) = binomial(n, 3) - 3*D43(n);
vector(50, n, a(n))
```

### PYTHON
```python
from math import comb

def D43(n: int) -> int:
    if n < 4:
        return 0
    inner = ((n - 1) * ((n - 2) // 2)) // 3 - (1 if n % 6 == 0 else 0)
    return (n * inner) // 4

def a(n: int) -> int:
    return comb(n, 3) - 3 * D43(n)
```

### CROSSREFS
Cf. A001843 (D(n, 4, 3)), A000292 (binomial(n, 3)).

### AUTHOR
Alp Albayrak (Istanbul, Turkiye)

### AI ASSISTANCE DISCLOSURE (FOR OEIS EDITORS)
The sequence definition, closed-form verification, exact rational generating function, and Lean 4 formal proofs were verified with assistance from AI tools (Gemini) under human authorship and review by Alp Albayrak. All formulas and Lean 4 proofs are independently machine-checked.
