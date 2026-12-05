# OEIS-70931-3A544A-1 (`IKILI_ONAYLI`, Ofset `3,1`)

- **Durum**: `IKILI_ONAYLI` (Carbon COI=0 `hakem_id=258`, `hortazork` + Neon COI=0 `hakem_id=271`, `veira8897`; `uyusmazlik_ozeti={}`).
- **Maliyet**: `0.0000 USD`.
- **Notion Kaydi**: https://app.notion.com/p/42dce2543cc58151a0aec472e4b8ef06?pvs=204
- **Bagimsiz Neon Dogrulama Betigi**: `tools/verify_oeis_70931_3a544a_1_neon_veira8897.py` (`kod_sha256=25f20891a4507ce2b5a77bb123d76316658f15c83b64f14b5f0a73472547d9a1`, `exit_code=0`).
- **OEIS Tarama**: Yerel OEIS 2026-01 (392,167 dizi) ve canli `oeis.org` JSON API (2026-12-05, 5 sorgu): `0` eslesme.

```text
%I A000000
%S A000000 8,22,53,129,298,684,1535,3415,7508,16386,35497,76461,163838,349528,742739,1572867,3320488,6990510
%N A000000 Sum of ground-state minimum frustration cuts (frustration index) over all 2^n switching-equivalence (Toulouse syndrome) classes of signed wheel graphs W_n (n >= 3).
%C A000000 Let W_n be the wheel graph on n+1 vertices (1 hub and an n-cycle rim) with 2n edges. Its cycle space has dimension beta_1(W_n) = n, yielding 2^n Toulouse frustration syndrome classes. Verified independently by brute force (n=3..9), O(n*2^n) cyclic DP (n=3..15), and an exact 13-state DP-profile transfer automaton (n=3..25).
%F A000000 a(n) = n*(2^(n+1)+1)/6 for even n >= 4; a(n) = (n*(2^(n+1)-1)+3)/6 for odd n >= 3.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/temporal-gaba-memory">temporal-gaba-memory</a> (PR #6, commit 607133c), GitHub (2026).
%H A000000 Gerard Toulouse, Theory of the frustration effect in spin glasses: I, Communications on Physics 2(4) (1977), 115-119.
%K A000000 nonn,easy
%O A000000 3,1
%A A000000 _Alp Albayrak_, Dec 05 2026
```
