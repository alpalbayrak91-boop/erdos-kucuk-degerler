# ALLEAN Denetim Geri Bildirimi Kapanisi: KOTA-K10-hortazork-202611291835

- **Paket Kodu:** `ALLEAN-DZ-KOTA-K10-hortazork-202611291835`
- **Denetlenen Teslim:** `KOTA-K10-hortazork-202611291835` (`alplab_episodes.id=16135` / `V15-TUR-20261129185210-D730DE`, 2026-11-29)
- **Denetim Tarihi:** 2026-12-08
- **Konu / Hesap:** `KONU-4-ONCU-ARGE-VITRIN` / `mulayimabi98`
- **Maliyet:** 0.0000 USD

## 1. ALLEAN Sorusu ve Kesin Yanit

**Soru:** *Su commit(ler) hicbir yerel depoda yok: `8bf54d33`, `4b1dd7c8`, `749f434f`. Hangi depoya, hangi dala itildi?*

**Yanit (Yanlis Pozitif — Yerel Commit Degil, Upstream GitHub Git Blob SHA):**
Bu uc 8-karakterlik karma degeri hicbir yerel AlpLab deposuna itilmis commit degildir. Uc deger de `google-deepmind/formal-conjectures` upstream GitHub deposunun `main` dalindaki ilgili `.lean` dosyalarinin **Git blob SHA-1** degerleridir. 2026-12-08 tarihinde canli GitHub REST API uzerinden birebir yeniden dogrulanmistir:

| Kisa Hash | Tam 40-Karakter Git Blob SHA | Upstream Depo & Dal | Dosya Yolu | Canli Dogrulama URL |
|---|---|---|---|---|
| `8bf54d33` | `8bf54d338ce698892379cac20cec50c8daa6f5c0` | `google-deepmind/formal-conjectures` (`main`) | `FormalConjectures/ErdosProblems/1052.lean` | https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean |
| `4b1dd7c8` | `4b1dd7c8375cddd86bbe7bb11745b5297d48838c` | `google-deepmind/formal-conjectures` (`main`) | `FormalConjectures/ErdosProblems/1056.lean` | https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1056.lean |
| `749f434f` | `749f434f61211482e8606e26eccba003a65cc1fd` | `google-deepmind/formal-conjectures` (`main`) | `FormalConjectures/ErdosProblems/1081.lean` | https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1081.lean |

## 2. Orijinal Teslimdeki Diger Kanitlarin Canli Yeniden Dogrulamasi (2026-12-08)

- **Yerel dogrulama betigi:** `tools/k10_hakem_b282b3_verify.py` diskte mevcuttur ve `hub_sandbox_python` (`job_id=allean_dz_hortazork_1835_reverify`) ile yeniden calistirildiginda `RC: 0` (`ALL_CHECKS_PASSED: Erdos #1052 (5/5) & Erdos #1058 (n<20 -> [1,2,3,4,5])`) vermistir.
- **Upstream PR durumu (Erdos #1052):** PR #4360 (`Sanexxxx777`) ve PR #4405 (`Mnehmos`) 2026-12-08 itibariyla halen `state=open`, `merged=false` durumundadir.
- **OEIS A060427 (30 Ekim 2026 genisletmesi):** Onceki teslimde yerel OEIS (2026-01) nedeniyle dogrulanamayan genisletme canli OEIS (`https://oeis.org/A060427`, Last modified Nov 16 2026) uzerinden teyit edilmistir: `2, 11, 17, 23, 71, 71, 599, 599, 3011, 27901, 52163, 778699, 2374649, 10428007, 34614961, 169916011` (`a(15)-a(16)` from Paul J. Lee, Oct 30 2026).

## 3. Erdos #1056 Ek Ar-Ge Katkisi (KONU-4-ONCU-ARGE-VITRIN)

- `tools/erdos1056_factorial_bridge_and_a060427.py` ve `tests/test_erdos1056_bridge_and_allean_hortazork.py` ile:
  1. Her asal `p` icin `K_int(p) = max(mult_p(1), M_fact(p) - 1)` ve `K_int_ge2(p) = M_fact(p) - 1` cebirsel koprusu, bagimsiz `O(p^2)` DP ile `p <= 250` (53 asal) uzerinde sifir sapmayla dogrulandi.
  2. `p <= 300000` (25.997 asal) taramasiyla `A060427` (`n=2..11`) terimleri birebir yeniden uretildi ve tum taniklar (`p = 11, 17, 23, 71, 599, 3011, 27901, 52163`) faktoriyel kullanmadan dogrudan aralik carpimiyla dogrulandi.
  3. `1056.lean` (`AllModProdEqualsOne`, `a_0 >= 1`) ile `A060427` (`a_0 >= 2`) arasindaki sistematik fark (`a_0 >= 1` rekor dizisi: `2, 5, 17, 17, 23, 71, 599, 599, 3011, 3011, 52163, 52163`) ve Wilson palindrom simetrisi (`p=71`, `p=3011`, `p=52163`) belgelendi.
