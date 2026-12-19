# COI=0 Carbon Verification & Extension: 4-Regular Circulant Dual-Lattice Norm Sequence M(p), Hexagonal Equilateral Shielding, and Pure-Init Lean 4.36.0 Proofs

- **Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye (`ORCID: 0009-0008-9737-4477`)
- **Package / Subject:** `COI0-OEIS-CAYLEY-MP-LEAN-20261215` | `KONU-9-MIKRO-URUN-KREDI`
- **Referee Account & Model:** `mahmutmaho3169@gmail.com` (`Gemini 4 Carbon`, `COI=0 != veira8897@gmail.com`)
- **License & Cost:** `MIT` | `0.0000 USD`

## Overview

For every prime `p >= 5` and simple 4-regular circulant jump `2 <= g <= p - 2`, the algebraic connectivity (Laplacian spectral gap) of `Cay(Z_p, {+-1, +-g})` is governed by the dual lattice `Lambda_{p,g} = {(x, y) in Z^2 : y = g*x (mod p)}` of covolume `p`. Define

    s_1(p, g) = min_{(x, y) in Lambda_{p,g} \ {0}} (x^2 + y^2),
    M(p)      = max_{2 <= g <= p - 2} s_1(p, g).

This self-contained package (`standalone_closed = true`) provides:

1. **Independent Multi-Engine Carbon COI=0 Verification of `OEIS-05134-C5A721-1` (`M(p)`):**
   - Verified the first 30 and 40 terms of `M(p)` across clean-room Python, PARI/GP, and 4-vCPU Enzonic compute, and extended `M(p)` to **120 canonical b-file terms** (`b_cayley_mp_120.txt`, primes `5 <= p <= 673`) plus a complete **3,243-prime (`22,833,065`-pair) exact sweep** for `5 <= p <= 30,000`.
2. **Discovery of Two New Quartic Anisotropy Reversals (`p = 15,031` and `p = 22,303`) & Hexagonal Equilateral Shielding Law:**
   - Beyond the 7 reversals in `5 <= p <= 5,000` (`293, 769, 1307, 1601, 3061, 3739, 3967`), zero reversals occur in `5,001 <= p <= 15,000` (`1,085` primes) and exactly **2 new reversals** occur in `15,001 <= p <= 30,000` (`p = 15,031` and `p = 22,303`), all 9/9 having `Delta s_1 = 1` and `s_2(p, g*_spec) - s_1(p, g*_spec) >= 9`.
   - Explains why reversal density decays sharply near the hexagonal ceiling `gamma_2 = 2/sqrt(3)`: by Lagrange-Minkowski `3*s_1*s_2 <= 4*p^2`, `s_1 -> (2/sqrt(3))*p` forces `s_2 - s_1 -> 0`, locking the three shortest vectors `w_1 + w_2 + w_3 = (0, 0)` into an equilateral 60-degree triad whose worst quartic moment satisfies `max_j q_4(w_j) >= (7/8)*s_1^2` (universal pigeonhole `>= (1/12)*(s_1+s_2+s_3)^2`), capping the available quartic swing at `(1/6)*p^2 < (3/pi^2)*p^2`.
3. **Choice-Free (`0 Classical.choice`, `0 decide`, `0 sorryAx`) Pure-Init Lean 4.36.0 Formalization (`Konu9CayleyCirculantCoi0CarbonAudit20261219.lean`):**
   - Audits the original `TASLAK_ONERI` (identifying that `omega` on nonlinear conjunctions synthesized `Classical.choice`) and proves **19 Pure-Init Lean 4.36.0 theorems** verified under `lean --trust=0`, `leanchecker`, and `nanoda_bin` Rust kernel with **zero `Classical.choice`**.
4. **Upgraded KONU-9 Two-Stage Adaptive Hexagonal Selector (`cayley_circulant_gossip_selector_v2.py` + `test_cayley_circulant_gossip_selector_v2.py`):**
   - Adds primitive-coprime filtering (`gcd(a, b) == 1`) and adaptive inward shell fallback (`gamma_2*p - s_1 > 1.5*sqrt(p)`), recovering the exact global optimum on downward-fluctuation primes such as `p = 7187` (**1,203 / 1,203 = 100.000% exact global optima** across `103 <= p <= 10,000`).

## Reproduction

```bash
python3 -O -m unittest discover -s . -p "test_*.py" -v
python3 -O cayley_circulant_gossip_selector_v2.py
lean --trust=0 -DwarningAsError=true Konu9CayleyCirculantCoi0CarbonAudit20261219.lean
```

## AI Assistance Disclosure

Developed and machine-verified within the AlpLab multi-agent research workflow (`Gemini 4 Carbon` COI=0 referee verification backed by Lean 4.36.0 `--trust=0` / `leanchecker` / `nanoda_bin`, PARI/GP, SymPy, and Python unit tests).
