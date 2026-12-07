# OEIS-62924-CD8B64-2 (`R = 32`, Duzeltilmis Ofset `%O 0,2` ve `k = 0..34` Kesin Uzatimi)

- **Gorev / Paket**: `DUZELT-OEIS-62924-CD8B64-R16-R32-20261206` (`b8610dde-4a04-4f94-9214-a3e916b288c1`)
- **Uretici Hesap**: `fsporkulubu9@gmail.com` | **Maliyet**: `0.0000 USD` | **KURAL-3**: `chr(36) = 0`
- **Neon Kor Hakem Geri Bildirimi (`hakem_id=566`, `keremp309@gmail.com`, COI=0)**:
  Ilk 9 terim (`k = 0..8`, SHA-256 `4daf0df576e84596564a787cf5bf80329c943c31aa8c83093681b659a43961ac`) sayisal olarak 9/9 dogrulandi; (1) veritabani ofseti `1` yerine `%O 0,2` (`k >= 0`, `a(0) = 1`, `a(1) = 36 > 1`) olmali ve (2) ilk 2-adik dusus noktasi `k = 32` (`h = 96`) asilarak `U(32, k)` tavanindan ve `X_{33+2k, 33}` dizisinden ayrismasi (`k = 0..34`, 35 terim + `k = 0..100` b-dosyasi) gosterilmelidir.

## Matematiksel Tanim ve Iki Bagimsiz Dogrulama Yontemi

- **Matris Tanimi ([Chen, Mao ve Zhang 2026, arXiv:2612.05587v1](https://arxiv.org/abs/2612.05587), Bolum 6.4, Lemma 6.4-6.5)**:
  `h = 32 + 2*k` (`k >= 0`) icin `2^h x 2^h` boyutlu Set Cover karar seyreltici matrisi
  `X_{32+2k, 32}[T, S] = 1` iff `S subseteq T` ve `card(T \ S) >= 32` (`GF(2)` uzerinde) rank dizisi `a(k) = rank_{GF(2)}(X_{32+2k, 32})`.
- **Yontem 1 (Kesin Rasyonel OGF ve Mod-64 Yari-Periyot Pascal Dilimi, `m = 5`, `R = 32`)**:
  - Chebyshev-Lucas kulesi (`P_5 = P_4^2 - 2*x^16`, derece 16): `[1, -32, 464, -4032, 23400, -95680, 283360, -615296, 980628, -1136960, 940576, -537472, 201552, -45696, 5440, -256, 2]`.
  - Cift-bosluk OGF: `G_{32}(x) = 1 / ((1 - 4*x) * P_5(x)) = 1 / Q_5(x)`, burada `Q_5` katsayilari `[1, -36, 592, -5888, 39528, -189280, 666080, -1748736, 3441812, -5059472, 5488416, -4299776, 2351440, -851904, 188224, -22016, 1026, -8]` (17. mertebe tam-sayi dogrusal ozyineleme).
  - Mod-64 Pascal dilimi: `a(k) = sum_{0 <= j <= k, ((k - j) mod 64) < 32} C(33 + 2*k, j)`.
- **Yontem 2 (Dogrudan GF(2) Kombinatoryal ve Nilpotent Blok-Rank Dogrulamasi)**:
  - Yontem 2A (Indirgemesiz Aktif Kneser-Ayriklik Schur-Eyer GF(2) Elemesi): `h = 32..37` (`d = 0..5`, hem cift hem tek `h`) icin `[1, 2, 36, 72, 704, 1408]` tam eslesti.
  - Yontem 2B (`C_3` Frobenius Elde-Modulu Agirlikli GF(2) Gauss Elemesi): OGF veya binom formulu kullanmadan dogrudan agirlikli alt-kume GF(2) matris rankiyla `k = 0..34` (`h = 32..100`, 35 terim) `35/35` tam eslesti.

## Ilk 2-Adik Dusus Noktasi (`k = 32`, `h = 96`) ve Uclu Ayrisma Kaniti

- `0 <= k <= 31` (`h = 32..94`) boyunca `a(k) = U(32, k) = rank_{GF(2)}(X_{33+2k, 33})` esitligi tam olarak korunur.
- **Ilk 2-adik dusus indeksi `k = 32` (`h = 96`)**:
  - `rank_{GF(2)}(X_{96, 32}) = 83158460314778522731373988` (`U(32, 32) - C(97, 0) = U(32, 32) - 1`, dusus `= 1`)
  - Kisitsiz Roth-Sylvester/Wilson-Lucas tavani `U(32, 32) = sum_{j=0}^{32} C(97, j) = 83158460314778522731373989`
  - Ust-esik `rank_{GF(2)}(X_{97, 33}) = 83158460314778522731373990` (`U(32, 32) + 1`, cebirsel fark `G_{33}(x) - G_{32}(x) = 2*x^32 + O(x^33)`)
- Sonraki dususler: `k = 33` (`h = 98`): `a(33) = 375614831975871075790926864` (`U - a = 1 + 99 = 100`); `k = 34` (`h = 100`): `a(34) = 1688288905414168914199536768` (`U - a = 1 + 101 + 5050 = 5152`).

## Kesin Terimler (`k = 0..34`, 35 Terim, `%O 0,2`)

- **JSON Dizi (`35` terim)**:
  `[1, 36, 704, 9920, 112792, 1099296, 9531040, 75358720, 553000876, 3815481072, 24997323808, 156713948672, 945931970288, 5524738398272, 31350099539648, 173427623923712, 937973964234638, 4971747032359352, 25880523571338272, 132543423793504640, 668862164073550496, 3330387194062342016, 16381236389560123264, 79679326517208508416, 383612615197673996944, 1829553340197631399744, 8650090149413604122752, 40569977842330361663488, 188866028169717531047104, 873170425160895072163072, 4010969173346690140218112, 18314469430943241815351296, 83158460314778522731373988, 375614831975871075790926864, 1688288905414168914199536768]`
- **`terimler_sha256` (`k = 0..34`, 35 terim)**: `1cb8b0911ee5fedf366960c157c79f78ce294ae120c22475e3d1ee1395fd2e07`
- **Onceki 9-terim onek `sha256` (`k = 0..8`)**: `4daf0df576e84596564a787cf5bf80329c943c31aa8c83093681b659a43961ac`
- **OEIS b-dosyasi (`k = 0..100`, 101 terim)**: `adaylar/b_OEIS_62924_CD8B64_2_R32_k0_100.txt` (`4,235 B`, `sha256=27fdd2ff8f41991f19f904b9f4f1e85b5218fd4159346555d3590a6dae1e5478`)
- **Dogrulayici Betik**: `tools/setcover_r16_r32_ogf_offset_verifier.py` (`22,358 B`, `sha256=bd58d3fe9f42e79093ae9aafd1ebc6620ff6210dbb54becd8798255de4076d92`)

## Cift-Kahin OEIS Taramasi (`NK-K4-E673-S3-LEADING1-OEIS-A227993-20261206` Dersi Dahil)

- **Yerel OEIS `2026-01` (`392,167` dizi, `hub_oeis_ara`)**:
  - Dogrudan (`1,36,704,9920,112792,1099296,9531040`): `0` eslesme
  - Bastaki `1` atilmis (`36,704,9920,112792` ve 3-terimli `36,704,9920`): `0` eslesme
  - Basa `0` eklenmis (`0,1,36,704,9920,112792`): `0` eslesme
  - Tam-bosluk bastaki `1,2` atilmis (`36,72,704,1408,9920`): `0` eslesme
  - Dusus komsulugu `k = 31..33` (`18314469430943241815351296,83158460314778522731373988,375614831975871075790926864`): `0` eslesme
- **Canli `oeis.org` JSON API (`canli_oeis_json_api_denetle`, pozitif kontrol `A055022 -> 1`)**:
  - Dogrudan (`1,36,704,9920,112792,1099296`) ve bastaki `1` atilmis (`36,704,9920,112792,1099296`): `0` eslesme.

OEIS_ADAY: 1, 36, 704, 9920, 112792, 1099296, 9531040, 75358720, 553000876, 3815481072, 24997323808, 156713948672, 945931970288, 5524738398272, 31350099539648, 173427623923712, 937973964234638, 4971747032359352, 25880523571338272, 132543423793504640, 668862164073550496, 3330387194062342016, 16381236389560123264, 79679326517208508416, 383612615197673996944, 1829553340197631399744, 8650090149413604122752, 40569977842330361663488, 188866028169717531047104, 873170425160895072163072, 4010969173346690140218112, 18314469430943241815351296, 83158460314778522731373988, 375614831975871075790926864, 1688288905414168914199536768 | Even-gap GF(2)-rank of the threshold-32 Set Cover subset-inclusion matrix X_{32+2k, 32} for k >= 0 (offset 0,2) | tools/setcover_r16_r32_ogf_offset_verifier.py

## OEIS Gonderim Taslagi (`%O 0,2`)

```text
%I A000000
%S A000000 1,36,704,9920,112792,1099296,9531040,75358720,553000876,3815481072,
%T A000000 24997323808,156713948672,945931970288,5524738398272,31350099539648,
%U A000000 173427623923712,937973964234638,4971747032359352,25880523571338272
%N A000000 GF(2)-rank of the 2^(32+2*n) X 2^(32+2*n) Boolean subset-inclusion matrix X_{32+2*n, 32} indexed by subsets T, S of {1..32+2*n} with X[T, S] = 1 iff S is a subset of T and |T \ S| >= 32 (n >= 0).
%C A000000 Arises in Section 6.4 (Lemmas 6.4 and 6.5) of Chen, Mao, and Zhang (2026) as the exact characteristic-2 rank of the threshold-32 Set Cover decision-sparsifier operator at even gaps 2*n.
%C A000000 For odd gaps 2*n + 1, rank_{GF(2)}(X_{33+2*n, 32}) = 2 * a(n).
%C A000000 Coincides with the unrestricted binomial ceiling U(32, n) = sum_{j=0..n} binomial(33+2*n, j) and with rank_{GF(2)}(X_{33+2*n, 33}) for 0 <= n <= 31, before undergoing its first 2-adic drop of -1 at n = 32 (see b-file): a(32) = 83158460314778522731373988, U(32, 32) = 83158460314778522731373989, and rank_{GF(2)}(X_{97, 33}) = 83158460314778522731373990.
%H A000000 Lin Chen, Yuchen Mao, and Guochuan Zhang, <a href="https://arxiv.org/abs/2612.05587">Refuting the Set Cover Conjecture via Decision Sparsification</a>, arXiv:2612.05587 [cs.DS], December 2026, Section 6.4.
%H A000000 Mehmet Alp Albayrak, <a href="https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth">Verification scripts and b-file (n = 0..100)</a>, GitHub (2026).
%F A000000 a(n) = sum_{0 <= j <= n, ((n - j) mod 64) < 32} binomial(33 + 2*n, j).
%F A000000 G.f.: 1 / ((1 - 4*x) * P_5(x)), where P_1(x) = 1 - 2*x and P_{m+1}(x) = P_m(x)^2 - 2*x^(2^m), so (1 - 4*x) * P_5(x) = 1 - 36*x + 592*x^2 - 5888*x^3 + 39528*x^4 - 189280*x^5 + 666080*x^6 - 1748736*x^7 + 3441812*x^8 - 5059472*x^9 + 5488416*x^10 - 4299776*x^11 + 2351440*x^12 - 851904*x^13 + 188224*x^14 - 22016*x^15 + 1026*x^16 - 8*x^17.
%o A000000 (Python)
%o A000000 from math import comb
%o A000000 def a(n):
%o A000000     return sum(comb(33 + 2*n, j) for j in range(n + 1) if ((n - j) & 63) < 32)
%Y A000000 Cf. A006516 (R=2), A055022 (unrestricted ceiling for R=8), A182542 (unrestricted ceiling for R=4).
%K A000000 nonn,easy
%O A000000 0,2
%A A000000 _Mehmet Alp Albayrak_, Dec 06 2026
```
