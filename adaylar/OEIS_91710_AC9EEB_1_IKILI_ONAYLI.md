# OEIS-91710-AC9EEB-1 (`IKILI_ONAYLI`, Ofset `3,1`)

- **Durum**: `IKILI_ONAYLI` (Neon COI=0 `hakem_id=327`, `veira8897` + Carbon COI=0 `hakem_id=344`, `fsporkulubu9`; `uyusmazlik_ozeti={}`).
- **Kaynak Paket**: `FLEX-202612051720-DBC767` / `FLEX-202612052107-C1F543` (`terimler_sha256=402aa5d4efe8a742819673255c3d8d1b14f273ac3de2d423362baa68d250facb`).
- **Maliyet**: `0.0000 USD` (`chr(36)=0`).
- **Bagimsiz Dogrulama Betikleri**:
  - Neon COI=0: `tools/k10_mobius_prism_kemeny_neon_coi0_verifier.py` (`exit_code=0`)
  - Carbon COI=0: `tools/k10_mobius_kemeny_carbon_coi0_verifier.py` (`exit_code=0`, Faddeev-LeVerrier `n=3..16`, Bareiss 2-orman minorleri `n=3..13`, Bolum-halkasi polinom XGCD `n=3..30`)
  - Lean 4.36.0 Kanitlari: `formal/Konu10Kesif01MobiusPrismKemeny.lean` ve `formal/Konu10MobiusKemenyParityReduction.lean` (`--trust=0 -DwarningAsError=true`, `0 sorry`)
- **OEIS Tarama**: Yerel OEIS 2026-01 (392,167 dizi) ve canli `oeis.org` aramasi: `0` eslesme.

```text
%I A000000
%S A000000 9,201,227,725,1481,8799,945,24189,45139,249353,226987,613857,365787,5841279,5148017,13530929,23584139,122730633
%N A000000 Numerators of Kemeny's constant K(M_{2n}) for the 3-regular Mobius ladder graph M_{2n} on 2n vertices (n >= 3).
%C A000000 Let M_{2n} be the 3-regular Mobius ladder graph on 2n vertices (isomorphic to the circulant graph C_{2n}(1, n)), and let Y_n = C_n X K_2 be the untwisted 3-regular prism graph. For n >= 4, M_{2n} and Y_n share the same normalized random-walk spectral gap (4/3)*sin^2(Pi/n), while K(M_{2n}) - K(Y_n) = -n / A001353(n) strictly favors M_{2n} for all n >= 3. Verified independently via Faddeev-LeVerrier Laplacian trace identities (n=3..16), Bareiss spanning-tree and 2-forest minors (n=3..13), quotient-ring polynomial XGCD (n=3..30), direct MFPT linear systems (n=3..15), and Lean 4.36.0 parity-factored reduction proofs.
%F A000000 a(n) = numerator((n^2 - 1)/4 + 3*n*U_{n-1}(2)/(2*(T_n(2) + 1))), where T_n(x) and U_n(x) are Chebyshev polynomials of the first and second kind (U_{n-1}(2) = A001353(n)).
%F A000000 For even n = 2*m, K(M_{4*m}) = (4*m^2 - 1)/4 + 3*m*U_{m-1}(2)/T_m(2); for odd n = 2*m + 1, K(M_{4*m+2}) = m*(m + 1) + (2*m + 1)*(U_m(2) + U_{m-1}(2))/(2*(U_m(2) - U_{m-1}(2))).
%e A000000 Fractions K(M_{2n}) for n = 3..9 are 9/2, 201/28, 227/22, 725/52, 1481/82, 8799/388, 945/34.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler">Verification scripts and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 A. Azimi and M. Farrokhi D. G., <a href="https://arxiv.org/abs/2306.10497">Resistance distance in ladder-like graphs</a>, arXiv:2306.10497 [math.CO], 2023.
%H A000000 S. Faught, M. Kempton, and A. Knudson, <a href="https://arxiv.org/abs/2108.01061">Resistance distance, Kirchhoff index, and Kemeny's constant in flower graphs</a>, arXiv:2108.01061 [math.CO], 2021.
%Y A000000 Cf. A001075, A001353 (Chebyshev U_{n-1}(2)).
%K A000000 nonn,frac
%O A000000 3,1
%A A000000 _Alp Albayrak_, Dec 05 2026
```
