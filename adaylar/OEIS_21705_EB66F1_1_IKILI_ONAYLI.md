# OEIS-21705-EB66F1-1 — IKILI_ONAYLI Gönderim Paketi (`Erdős Problem #600`, `e(n, 13)`)

- **Aday ID**: `OEIS-21705-EB66F1-1`
- **Durum**: `IKILI_ONAYLI` (`neon_hakem_id=43`, `carbon_hakem_id=540`, `uyusmazlik_ozeti={}`)
- **Kanonik Ofset**: `3` (`a(3) = 4`)
- **İkili Onaylı 19 Terim (`n = 3..21`)**:
  `4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 99, 113, 121, 136, 145, 161, 171`
  (`SHA-256 = 86d070fc89b27523daa0d79a2d4606b7d9eb14a296b9d362a9535550c6e89371`)
- **Carbon Turunda Kanıtlanan 22 Terimli Uzatım (`n = 3..24`)**:
  `4, 7, 11, 16, 22, 29, 37, 46, 56, 67, 79, 92, 99, 113, 121, 136, 145, 161, 171, 183, 199, 217`
  (`SHA-256 = 807f8818591b3e117d7a6f3cba3145eeb2960ff78c669faf9f72026aa15511ba`)
- **Çift-Kâhin OEIS Kontrolü**:
  - Yerel `OEIS 2026-01` (`392.167` dizi): `0` eşleşme
  - Canlı `https://oeis.org/search?q=4,7,11,16,22,29,37,46,56,67,79,92,99,113,121,136,145,161,171&fmt=json` (`HTTP 200`, `application/json`): `0` eşleşme

## OEIS Style Sheet Uyumlu Taslak (`n = 3..21` İkili Onaylı Çekirdek)

```text
%I A000000
%S A000000 4,7,11,16,22,29,37,46,56,67,79,92,99,113,121,136,145,161,171
%N A000000 Least m such that every n-vertex simple graph with at least m edges, in which every edge lies in at least one triangle, contains an edge lying in at least 13 triangles.
%C A000000 Erdos Problem #600 for r = 13. Equivalently, a(n) = M(n, 13) + 1 where M(n, 13) = 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 98, 112, 120, 135, 144, 160, 170 is the maximum number of edges in an n-vertex simple graph in which every edge belongs to between 1 and 12 triangles.
%C A000000 For 3 <= n <= 14, a(n) = binomial(n, 2) + 1 (witness K_n). For n = 15..20, extremal complements H_n are disjoint unions of cliques: K_1 + 7*K_2, 8*K_2, K_2 + 5*K_3, 6*K_3, K_3 + 4*K_4, and 5*K_4. At n = 21, H_21 = K_4 + H_17 (40 edges, where H_17 is a 4-regular 17-vertex graph in which non-adjacent vertices share at most one neighbor) achieves M(21, 13) = 170, beating 3*K_5 + K_6 (165) by 5 edges.
%H A000000 Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/tools/oeis_carbon_21705_erdos600_r13_verifier.py">Verification script and Lean 4.36.0 proofs</a>, GitHub (2026).
%H A000000 Thomas F. Bloom, <a href="https://www.erdosproblems.com/600">Erdos Problem #600</a>.
%Y A000000 Cf. A400028 (r = 2).
%K A000000 nonn,more,hard
%O A000000 3,1
%A A000000 Alp Albayrak, Dec 06 2026
```
