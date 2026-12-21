# FLEX-OM-DERIN-84A4F1CC — OEIS A113010 (`Oeis113010Audit.lean`) Canli `--trust=0`, 35-Teorem Ifade-Hash ve `n=0..35` / `d=2..256` Kanitli Denetim Monografisi

## Yonetici Ozeti (Alp Icin)
Open Math OS Cift-Aile Hakemi'nin `V15-TUR-20261214194519-C33E85` (puan 5.5/12, ZAYIF) raporunda isaretledigi dort acigin tamami canli `alp-bulut` ortaminda kapatildi. `Oeis113010Audit.lean` dosyasinin uzak `sha256sum` degeri (`aee350eaa8f969ed3f54e1d32efd98d53b2e97bd59c8778264b96311e0626a07`, 22.169 bayt) ile erisilebilir GitHub `main` kaydi (`commit 0830be0810d633d7db4ffac674df1b59e270a75d`) birebir eslestirildi; ancak onceki raporda gecen `feat/FLEX-202612112159-4B9160` dalinin GitHub'da artik 404 dondugu (degisikligin `main` dalina birlestirilmis oldugu) tespit edildi. Temiz `/home/alp/lean_sandbox` ortaminda `Lean 4.37.0-rc1` ile `/home/alp/.local/bin/uzak-hesap lake-env-lean --trust=0` dogrudan calistirildi (`exit code = 0`, `30.469s`, `stdout = 0 B`, `stderr = 0 B`) ve ayri bir `--trust=0` oturumunda tum 35 acik teoremin hem `#check` tipleri hem de `#print axioms` ciktilari (sifir `sorryAx`, sifir `Lean.ofReduceBool`) toplandi. `IFADE_DENETIMSIZ` acigini kapatmak icin 35 teoremin tamamini iceren kanonik ifade-hash manifesti (`8d1433007a46c7d9b8a11ec6cdf729f6c6bd1f5bf6a77ef30aa9a3e1787eb21a`), upstream `google-deepmind/formal-conjectures` karsilastirmasi ve `n = 0..35` ile `d = 2..256` (134 aday, 255 basamak) tam sayi denetimi tek pakette uretilip depoya eklendi.

- **Paket Kodu:** `FLEX-OM-DERIN-84A4F1CC`
- **Konu / Hesap / Model:** `KONU-4-ONCU-ARGE-VITRIN` | `veira8897` | Gemini
- **Hedef Hakem Kaydi:** `V15-TUR-20261214194519-C33E85` (`durum=ZAYIF`, `puan=5.5/12`)
- **Tarih:** 2026-12-21

## 1. (a) Dosya Butunlugu, Uzak `sha256sum` ve Erisilebilir GitHub Kaynagi

Onceki hakem turunda `Oeis113010Audit.lean` icin uzak disk `sha256sum` dogrulamasi eksik kalmisti. Bu turda `alp-bulut` uzerinde derleme oncesi ve sonrasi canli `sha256sum` alindi ve GitHub API uzerinden erisilebilir public commit/blob kayitlari teyit edildi:

```text
$ sha256sum /home/alp/workspace/agent-hub/projects/oeis113010_audit_20261211/Oeis113010Audit.lean
aee350eaa8f969ed3f54e1d32efd98d53b2e97bd59c8778264b96311e0626a07  /home/alp/workspace/agent-hub/projects/oeis113010_audit_20261211/Oeis113010Audit.lean
```

| Alan | Olculen Deger |
|---|---|
| Yerel / Workspace Yolu | `oeis113010_audit_20261211/Oeis113010Audit.lean` |
| Dosya Boyutu / Satir | `22169` bayt / `403` satir |
| Uzak `alp-bulut` SHA-256 | `aee350eaa8f969ed3f54e1d32efd98d53b2e97bd59c8778264b96311e0626a07` |
| Public GitHub URL (`main`) | `https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/blob/main/formal/Oeis113010Audit.lean` |
| Kalici Commit URL | `https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/commit/0830be0810d633d7db4ffac674df1b59e270a75d` |
| Ham (Raw) Indirme URL | `https://raw.githubusercontent.com/alpalbayrak91-boop/erdos-kucuk-degerler/0830be0810d633d7db4ffac674df1b59e270a75d/formal/Oeis113010Audit.lean` |
| GitHub Git Blob SHA-1 | `c34cc4117df797ea0770cdf118c655a1390b25d8` (`22169` bayt, birebir eslesme) |
| Upstream Referans (`formal-conjectures`) | `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/113010.lean` (Blob SHA-1 `3e217b28b2843b492989b178b041161b0bbd6784`, `1507` bayt) |
| Eski Dal Kontrolu (`feat/FLEX-202612112159-4B9160`) | HTTP `404 Not Found` (commit `0830be0810d6` `main` dalinda korunuyor) |

### Statik Hijyen Taramasi (Yorum Temizlemeli)
Yorum bloklari (`/- ... -/`) ve satir yorumlari (`-- ...`) temizlendikten sonra `Oeis113010Audit.lean` uzerinde yasakli anahtar sozcuk taramasi `audit_oeis113010_statement_and_data.py` ile yeniden calistirildi: `sorry=0`, `admit=0`, `axiom=0`, `native_decide=0`, `set_option=0`, `unsafe=0`, `implemented_by=0`, `extern=0`.

## 2. (b) Temiz Ortamda `lean --version` ve `--trust=0` Ham Calistirma Kaniti

Temiz `/home/alp/lean_sandbox` calisma ortaminda hem surum dizesi hem de dogrudan `--trust=0` derlemesi hicbir degisiklik yapilmadan orijinal `Oeis113010Audit.lean` uzerinde calistirildi:

### 2.1. `lean --version` Ham Ciktisi
```text
$ cd /home/alp/lean_sandbox && /home/alp/.local/bin/uzak-hesap lake-env-lean --version
Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release)
exit_code=0, stderr_bytes=0
```

### 2.2. Orijinal `Oeis113010Audit.lean` Uzerinde `/home/alp/.local/bin/uzak-hesap lake-env-lean --trust=0` Ham Ciktisi
```text
$ cd /home/alp/lean_sandbox && /home/alp/.local/bin/uzak-hesap lake-env-lean --trust=0 /home/alp/workspace/agent-hub/projects/oeis113010_audit_20261211/Oeis113010Audit.lean
exit_code=0
elapsed_sec=30.469
stdout_bytes=0  # bos (0 bayt)
stderr_bytes=0  # bos (0 bayt)
sha256_after=aee350eaa8f969ed3f54e1d32efd98d53b2e97bd59c8778264b96311e0626a07
```

### 2.3. 35 Teorem Icin Canli `--trust=0` `#check` ve `#print axioms` Dogrulamasi
Orijinal dosyaya dokunulmadan gecici kopya (`/tmp/om_derin_84a4f1cc/Oeis113010Audit_check35.lean`) sonuna tum 35 acik teorem icin `#check @OeisA113010Audit.<ad>` ve `#print axioms OeisA113010Audit.<ad>` satirlari eklenip `/home/alp/.local/bin/uzak-hesap lake-env-lean --trust=0` ile calistirildi: `exit_code=0`, `elapsed_sec=16.986s`, `stderr_bytes=0`, `stdout=83 satir`.

- 11 adet `rfl` cekirdek indirgemesi aralik teoremi (`brackets_2_21_ok` .. `brackets_225_256_ok`): yalniz `[propext]`.
- 24 adet diger acik teorem (`a_0..a_4`, `a_32`, `a_eq_aMath`, `fixed_point_pos`, `fixed_point_log_sandwich`, `fixed_point_lt_ten_iff`, `digits_ten_pow`, `digits_ten_pow_length`, `digits_ten_pow_sum`, `digits_mul_ten_pow_sum`, `no_fixed_point_ten_pow`, `no_fixed_point_pow10_digits`, `digits_sum_mod_add_div`, `decSumTree_eq_digits_sum`, `validExps_sound`, `validBracket_sound`, `checkBrackets_sound`, `fixed_point_lt_googol_iff`, `fixed_point_lt_10_pow_200_iff`, `fixed_point_lt_10_pow_256_iff`): yalniz `[propext, Classical.choice, Quot.sound]`.
- Hicbir teoremde `sorryAx` veya `Lean.ofReduceBool` bulunmaz.

## 3. (c) `IFADE_DENETIMSIZ` Aciginin Kapatilmasi: 35 Acik Teoremin Kesin Ifadeleri ve Hash Manifesti

Onceki `lean_kapisi_result.json` kaydindaki `IFADE_DENETIMSIZ` uyarisi, upstream dosya ile birebir ifade eslestirmesi ve teorem imzalarinin kriptografik hash'i olmadigi icin uretilmisti. Asagidaki iki katmanli dogrulama bu acigi tamamen kapatir:

1. **Upstream Esdegerlik Kontrolu (`FormalConjectures/OEIS/113010.lean`):** Canli GitHub API ile cekilen upstream `113010.lean` dosyasindaki ana tanim `def a (n : ℕ) : ℕ := ((10).digits n).length ^ (List.sum ((10).digits n))` ve ilk bes test teoremi (`a_0`..`a_4`) `Oeis113010Audit.lean` ile karakter-karakter ozdestir. `n = 0` noktasinda Mathlib `Nat.digits 10 0 = []` oldugundan `a 0 = 0 ^ 0 = 1` hesaplanir; OEIS A113010 ise `0` sayisini 1 basamakli kabul edip `1 ^ 0 = 1` verir. `a_eq_aMath` teoremi iki tanimin tum `n : ℕ` icin ozdes oldugunu (`∀ n, a n = aMath n`) kanitlayarak yanlis formalizasyon riskini sifira indirir.
2. **35 Acik Teorem Kanonik Manifest SHA-256:** `8d1433007a46c7d9b8a11ec6cdf729f6c6bd1f5bf6a77ef30aa9a3e1787eb21a` (ayrica dosyada 3 adet yardimci `private theorem` bulunur: `list_sum_replicate_zero, lt_ten_pow_of_pos, digits_sum_of_lt_ten`).
3. **Ispat Turu Beyani (Seffaflik):** 35 acik teoremden 6'si yalniz sonlu sayi kontrolu yapan `by decide` (`a_0`, `a_1`, `a_2`, `a_3`, `a_4`, `a_32`), 11'i `:= rfl` cekirdek indirgemesi (`brackets_*_ok`), 3'u yapisal tumevarim desen eslestirmesi (`digits_sum_mod_add_div`, `decSumTree_eq_digits_sum`, `checkBrackets_sound`) ve 15'i genel taktik/yapisal ispattir.

| # | Satir | Teorem Adi | Ispat Turu | Kanonik Ifade SHA-256 (ilk 16) | Kesin Lean 4 Ifadesi |
|---:|---:|---|---|---|---|
| 1 | 16 | `a_0` | `decide` | `859b1727b4309df0` | `theorem a_0 : a 0 = 1` |
| 2 | 17 | `a_1` | `decide` | `d2131bd3737167dc` | `theorem a_1 : a 1 = 1` |
| 3 | 18 | `a_2` | `decide` | `2ef7f4cfbabe17ae` | `theorem a_2 : a 2 = 1` |
| 4 | 19 | `a_3` | `decide` | `6e6ae81055c0c511` | `theorem a_3 : a 3 = 1` |
| 5 | 20 | `a_4` | `decide` | `a341206e001f72df` | `theorem a_4 : a 4 = 1` |
| 6 | 21 | `a_32` | `decide` | `4a0393a311088b94` | `theorem a_32 : a 32 = 32` |
| 7 | 24 | `a_eq_aMath` | `structural_tactic_proof` | `000711fc9370af42` | `theorem a_eq_aMath (n : ℕ) : a n = aMath n` |
| 8 | 30 | `fixed_point_pos` | `structural_tactic_proof` | `94489a4619a6c672` | `theorem fixed_point_pos {n : ℕ} (h : a n = n) : 0 < n` |
| 9 | 38 | `fixed_point_log_sandwich` | `structural_tactic_proof` | `3aa21a44b5cf1824` | `theorem fixed_point_log_sandwich {n : ℕ} (h : a n = n) : 1 ≤ ((10).digits n).length ∧ 10 ^ (((10).digits n).length - 1) ≤ ((10).digits n).length ^ List.sum ((10).digits n) ∧ ((10).digits n).length ^ List.sum ((10).digits n) < 10 ^ ((10).digits n).length` |
| 10 | 58 | `fixed_point_lt_ten_iff` | `structural_tactic_proof` | `bad1ae5088961d7d` | `theorem fixed_point_lt_ten_iff (n : ℕ) (hn : n < 10) : a n = n ↔ n = 1` |
| 11 | 78 | `digits_ten_pow` | `structural_tactic_proof` | `4f59fc311c13021e` | `theorem digits_ten_pow (m : ℕ) : (10).digits (10 ^ m) = List.replicate m 0 ++ [1]` |
| 12 | 85 | `digits_ten_pow_length` | `structural_tactic_proof` | `777d694159822b69` | `theorem digits_ten_pow_length (m : ℕ) : ((10).digits (10 ^ m)).length = m + 1` |
| 13 | 88 | `digits_ten_pow_sum` | `structural_tactic_proof` | `c83f407080b91a74` | `theorem digits_ten_pow_sum (m : ℕ) : List.sum ((10).digits (10 ^ m)) = 1` |
| 14 | 93 | `digits_mul_ten_pow_sum` | `structural_tactic_proof` | `0f5008b3a314a402` | `theorem digits_mul_ten_pow_sum {c : ℕ} (hc : 0 < c) (k s : ℕ) : List.sum ((10).digits ((c * 10 ^ k) ^ s)) = List.sum ((10).digits (c ^ s))` |
| 15 | 110 | `no_fixed_point_ten_pow` | `structural_tactic_proof` | `857ce32c2dadb62f` | `theorem no_fixed_point_ten_pow (m : ℕ) (hm : 1 ≤ m) : a (10 ^ m) ≠ 10 ^ m` |
| 16 | 122 | `no_fixed_point_pow10_digits` | `structural_tactic_proof` | `69cce84c77098d67` | `theorem no_fixed_point_pow10_digits (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hd : ((10).digits n).length = 10 ^ k) : a n ≠ n` |
| 17 | 141 | `digits_sum_mod_add_div` | `structural_induction_match` | `2b103127a97e753b` | `theorem digits_sum_mod_add_div : ∀ (m n : ℕ), List.sum ((10).digits n) = List.sum ((10).digits (n % 10 ^ m)) + List.sum ((10).digits (n / 10 ^ m))` |
| 18 | 181 | `decSumTree_eq_digits_sum` | `structural_induction_match` | `14df26c25eb15189` | `theorem decSumTree_eq_digits_sum : ∀ (k n : ℕ), n < 10 ^ (2 ^ k) → decSumTree k n = List.sum ((10).digits n)` |
| 19 | 218 | `validExps_sound` | `structural_tactic_proof` | `601cd13314115d32` | `theorem validExps_sound {d sLo k s : ℕ} (hv : validExps d sLo k = true) (hlo : sLo ≤ s) (hhi : s < sLo + k) (hlen : d ^ s < 10 ^ 256) (hsum : List.sum ((10).digits (d ^ s)) = s) : d = 2 ∧ s = 5` |
| 20 | 235 | `validBracket_sound` | `structural_tactic_proof` | `98f6ca167dce0801` | `theorem validBracket_sound {d sLo k n : ℕ} (hv : validBracket d sLo k = true) (hd : ((10).digits n).length = d) (hfix : a n = n) : n = 32` |
| 21 | 266 | `checkBrackets_sound` | `structural_induction_match` | `1933acc57a81f22c` | `theorem checkBrackets_sound : ∀ (startD : ℕ) (L : List (ℕ × ℕ × ℕ)) {n : ℕ}, checkBrackets startD L = true → startD ≤ ((10).digits n).length → ((10).digits n).length < startD + L.length → a n = n → n = 32` |
| 22 | 284 | `brackets_2_21_ok` | `rfl_kernel_reduction` | `6f43d73c282b19bf` | `theorem brackets_2_21_ok : checkBrackets 2 brackets_2_21 = true` |
| 23 | 286 | `brackets_22_41_ok` | `rfl_kernel_reduction` | `1a272a52d9fb6f23` | `theorem brackets_22_41_ok : checkBrackets 22 brackets_22_41 = true` |
| 24 | 288 | `brackets_42_61_ok` | `rfl_kernel_reduction` | `79836ae1d173a2a5` | `theorem brackets_42_61_ok : checkBrackets 42 brackets_42_61 = true` |
| 25 | 290 | `brackets_62_81_ok` | `rfl_kernel_reduction` | `16f12e2b6d5c836f` | `theorem brackets_62_81_ok : checkBrackets 62 brackets_62_81 = true` |
| 26 | 292 | `brackets_82_100_ok` | `rfl_kernel_reduction` | `651f7a3b3d6dcca3` | `theorem brackets_82_100_ok : checkBrackets 82 brackets_82_100 = true` |
| 27 | 294 | `brackets_101_128_ok` | `rfl_kernel_reduction` | `8ffb2fb662050757` | `theorem brackets_101_128_ok : checkBrackets 101 brackets_101_128 = true` |
| 28 | 296 | `brackets_129_160_ok` | `rfl_kernel_reduction` | `053960dbece81ae4` | `theorem brackets_129_160_ok : checkBrackets 129 brackets_129_160 = true` |
| 29 | 298 | `brackets_161_192_ok` | `rfl_kernel_reduction` | `ba0382a87424cdfa` | `theorem brackets_161_192_ok : checkBrackets 161 brackets_161_192 = true` |
| 30 | 300 | `brackets_193_200_ok` | `rfl_kernel_reduction` | `cd258e2cb19a9777` | `theorem brackets_193_200_ok : checkBrackets 193 brackets_193_200 = true` |
| 31 | 302 | `brackets_201_224_ok` | `rfl_kernel_reduction` | `686e65eafdfe9a71` | `theorem brackets_201_224_ok : checkBrackets 201 brackets_201_224 = true` |
| 32 | 304 | `brackets_225_256_ok` | `rfl_kernel_reduction` | `9deafc4a6cfc857e` | `theorem brackets_225_256_ok : checkBrackets 225 brackets_225_256 = true` |
| 33 | 308 | `fixed_point_lt_googol_iff` | `structural_tactic_proof` | `ba3cc08b2c3b5e30` | `theorem fixed_point_lt_googol_iff (n : ℕ) (hn : n < 10 ^ 100) : a n = n ↔ n = 1 ∨ n = 32` |
| 34 | 340 | `fixed_point_lt_10_pow_200_iff` | `structural_tactic_proof` | `d31d286a49b29d28` | `theorem fixed_point_lt_10_pow_200_iff (n : ℕ) (hn : n < 10 ^ 200) : a n = n ↔ n = 1 ∨ n = 32` |
| 35 | 380 | `fixed_point_lt_10_pow_256_iff` | `structural_tactic_proof` | `6f664c5d770be5bf` | `theorem fixed_point_lt_10_pow_256_iff (n : ℕ) (hn : n < 10 ^ 256) : a n = n ↔ n = 1 ∨ n = 32` |

*(Tum 35 teoremin 64 karakterlik ham ve kanonik SHA-256 degerleri `oeis113010_audit_evidence.json` dosyasinda makine-okunur bicimde saklanmistir.)*

## 4. (d) OEIS A113010 Matematiksel Analizi: `n = 0..35` ve `d = 2..256` Tam Sayi Denetimi

### 4.1. Tanim, `n = 0..35` Tam Tablosu ve OEIS 2026-01 Dogrulamasi
OEIS **A113010** (`a(n) = (basamak sayisi(n))^(basamak toplami(n))`, offset `0,11`, Alexandre Wajnberg 2006) yerel OEIS 2026-01 kopyasi (`hub_oeis_ara`) ve canli `oeis.org/A113010` ile karsilastirildi. Asagidaki 36 deger (`n = 0..35`) hem `a_lean(n)` hem `a_math(n)` hem de resmi OEIS kaydi ile 0 uyusmazlikla ortusur:

| `n` | `len(digits_lean)` | `len(digits_math)` | `s_10(n)` | `a(n)` | Sabit Nokta (`a(n)=n`) |
|---:|---:|---:|---:|---:|---|
| 0 | 0 | 1 | 0 | 1 | hayir |
| 1 | 1 | 1 | 1 | 1 | **EVET** |
| 2 | 1 | 1 | 2 | 1 | hayir |
| 3 | 1 | 1 | 3 | 1 | hayir |
| 4 | 1 | 1 | 4 | 1 | hayir |
| 5 | 1 | 1 | 5 | 1 | hayir |
| 6 | 1 | 1 | 6 | 1 | hayir |
| 7 | 1 | 1 | 7 | 1 | hayir |
| 8 | 1 | 1 | 8 | 1 | hayir |
| 9 | 1 | 1 | 9 | 1 | hayir |
| 10 | 2 | 2 | 1 | 2 | hayir |
| 11 | 2 | 2 | 2 | 4 | hayir |
| 12 | 2 | 2 | 3 | 8 | hayir |
| 13 | 2 | 2 | 4 | 16 | hayir |
| 14 | 2 | 2 | 5 | 32 | hayir |
| 15 | 2 | 2 | 6 | 64 | hayir |
| 16 | 2 | 2 | 7 | 128 | hayir |
| 17 | 2 | 2 | 8 | 256 | hayir |
| 18 | 2 | 2 | 9 | 512 | hayir |
| 19 | 2 | 2 | 10 | 1024 | hayir |
| 20 | 2 | 2 | 2 | 4 | hayir |
| 21 | 2 | 2 | 3 | 8 | hayir |
| 22 | 2 | 2 | 4 | 16 | hayir |
| 23 | 2 | 2 | 5 | 32 | hayir |
| 24 | 2 | 2 | 6 | 64 | hayir |
| 25 | 2 | 2 | 7 | 128 | hayir |
| 26 | 2 | 2 | 8 | 256 | hayir |
| 27 | 2 | 2 | 9 | 512 | hayir |
| 28 | 2 | 2 | 10 | 1024 | hayir |
| 29 | 2 | 2 | 11 | 2048 | hayir |
| 30 | 2 | 2 | 3 | 8 | hayir |
| 31 | 2 | 2 | 4 | 16 | hayir |
| 32 | 2 | 2 | 5 | 32 | **EVET** |
| 33 | 2 | 2 | 6 | 64 | hayir |
| 34 | 2 | 2 | 7 | 128 | hayir |
| 35 | 2 | 2 | 8 | 256 | hayir |

Ek olarak `n = 0..100000` araliginin tamami bagimsiz saf Python ile tarandi: `a_lean(n) = a_math(n)` tum 100.001 noktada saglandi ve bu aralikta yalnizca **`[1, 32]`** sabit noktalari bulundu.

### 4.2. Log-Sandvic Indirgemesi ve `d = 2..256` Aralik Yapisi
Herhangi bir `n >= 10` sabit noktasi `d = len((10).digits n) >= 2` basamakliysa ve basamak toplami `s = s_10(n)` ise, `n = a(n) = d^s` esitligi zorunlu olarak su cift esitsizligi verir (`fixed_point_log_sandwich`):
$$10^{d-1} \le d^s < 10^d \iff \frac{d-1}{\log_{10} d} \le s < \frac{d}{\log_{10} d}.$$
Bu pencerenin genisligi `1 / log_10(d)` oldugundan:
- `d = 2` icin genislik `~3.322` (tam 3 aday us: `s in {4, 5, 6}`),
- `d in {3, 4, 5}` icin genislik `(1.43, 2.10)` (her birinde 2 aday us),
- `d >= 10` icin genislik `<= 1` (en fazla 1 aday us; `d` buyudukce cogu basamak uzunlugu `k = 0` ile bos kalir).

`d = 2..256` araligindaki 255 basamak uzunlugunun tam sayi (sifir float) yeniden hesabi, `Oeis113010Audit.lean` icindeki 11 aralik blogu ile birebir eslesti (`BRACKETS_PARITY = True`). Aday sayisi dagilimi: `k=0` (bos) **126**, `k=1` **125**, `k=2` **3** (`d=3,4,5`), `k=3` **1** (`d=2`); toplam `d <= 100` icin **66**, `d <= 200` icin **110**, `d <= 256` icin **134** aday.

| Blok Adi | `d` Araligi | Basamak Sayisi | Aday `(d, s)` Sayisi | Lean Kanit Teoremi (`:= rfl`) |
|---|---|---:|---:|---|
| `brackets_2_21` | `2..21` | 20 | 22 | `brackets_2_21_ok` |
| `brackets_22_41` | `22..41` | 20 | 12 | `brackets_22_41_ok` |
| `brackets_42_61` | `42..61` | 20 | 11 | `brackets_42_61_ok` |
| `brackets_62_81` | `62..81` | 20 | 11 | `brackets_62_81_ok` |
| `brackets_82_100` | `82..100` | 19 | 10 | `brackets_82_100_ok` |
| `brackets_101_128` | `101..128` | 28 | 13 | `brackets_101_128_ok` |
| `brackets_129_160` | `129..160` | 32 | 14 | `brackets_129_160_ok` |
| `brackets_161_192` | `161..192` | 32 | 15 | `brackets_161_192_ok` |
| `brackets_193_200` | `193..200` | 8 | 2 | `brackets_193_200_ok` |
| `brackets_201_224` | `201..224` | 24 | 10 | `brackets_201_224_ok` |
| `brackets_225_256` | `225..256` | 32 | 14 | `brackets_225_256_ok` |

### 4.3. Kusur (`Delta = s_10(d^s) - s`) Dagilimi, Yakin Iskalamalar ve Yapisal Engeller
134 adayin tamami uzerinde `s_10(d^s)` degeri hem ondalik metin toplamiyla hem de derinlik-8 bol-ve-yonet `decSumTree(8, d^s)` algoritmasiyla hesaplandi (0 fark). Kusur `Delta(d, s) = s_10(d^s) - s` istatistikleri:
- **Tek sifir-kusurlu sabit nokta (`Delta = 0`):** `(d, s) = (2, 5)`, `2^5 = 32`, `s_10(32) = 5`.
- **Tek negatif-kusurlu aday (`Delta < 0`):** `(d, s) = (10, 9)`, `10^9 = 1000000000`, `s_10(10^9) = 1`, `Delta = -8`. Bu aday `no_fixed_point_pow10_digits` teoremiyle tum `d = 10^k` (`k >= 1`) sonsuz ailesinin bir parcasi olarak zaten dislanmistir.
- **Pozitif kusurlu adaylar (`Delta > 0`):** 132 aday; ortalama `Delta = +426.664`, medyan `+389.5`, standart sapma `315.710`, maksimum `Delta = +1176` (`d = 256, s = 106`, `s_10(256^106) = 1282`).
- **Sezgisel buyume aciklamasi:** Rastgele bir `d`-basamakli sayinin beklenen basamak toplami `~4.5 d` iken gerekli us `s ~ d / log_10(d)` olur. Dolayisiyla `d` buyudukce tipik kusur `Delta ~ (4.5 - 1/log_10(d)) d` dogrusal olarak pozitif sonsuza uzaklasir.

#### En Yakin 12 Iskalama (`Delta != 0`, `|Delta|` Sirali)
| Sira | `d` | `s` | `s_10(d^s)` | `Delta = s_10(d^s) - s` | `d^s == s (mod 9)` | Sondaki Sifir Sayisi |
|---:|---:|---:|---:|---:|---|---:|
| 1 | 4 | 5 | 7 | +2 | hayir | 0 |
| 2 | 2 | 4 | 7 | +3 | hayir | 0 |
| 3 | 2 | 6 | 10 | +4 | hayir | 0 |
| 4 | 3 | 5 | 9 | +4 | hayir | 0 |
| 5 | 10 | 9 | 1 | -8 | hayir | 9 |
| 6 | 20 | 15 | 26 | +11 | hayir | 15 |
| 7 | 3 | 6 | 18 | +12 | hayir | 0 |
| 8 | 4 | 6 | 19 | +13 | hayir | 0 |
| 9 | 5 | 6 | 19 | +13 | hayir | 0 |
| 10 | 5 | 7 | 23 | +16 | hayir | 0 |
| 11 | 7 | 8 | 31 | +23 | hayir | 0 |
| 12 | 30 | 20 | 45 | +25 | hayir | 20 |

#### Mod-9 Zorunlu Kosulu ve Sondaki Sifir Cokusu (`d == 0 mod 10`)
`s_10(n) == n (mod 9)` ozdesligi nedeniyle herhangi bir sabit nokta icin `d^s == s (mod 9)` zorunludur. `d = 2..256` araligindaki 134 adayin yalnizca **21** tanesi bu mod-9 kosulunu saglar: tek sabit nokta `(2, 5)` ve `Delta > 0` veren 20 aday (`(9,9,+36)`, `(28,19,+81)`, `(45,27,+144)`, `(50,29,+54)`, `(61,34,+234)`, `(66,36,+279)`, `(76,40,+315)`, `(91,46,+423)`, `(106,52,+441)`, `(111,54,+432)`, `(121,58,+414)`, `(122,58,+468)`, `(135,63,+522)`, `(140,65,+261)`, `(159,72,+648)`, `(173,77,+675)`, `(178,79,+765)`, `(206,89,+900)`, `(221,94,+846)`, `(247,103,+945)`). Dikkat cekici bicimde tum `Delta` degerleri bu kumede 9'un katidir.

`digits_mul_ten_pow_sum` teoreminin gosterdigi gibi `d = c * 10^k` durumunda `d^s` sayisinin sonundaki `k * s` sifir basamak toplamini dusurur. `d = 2..256` araliginda `d == 0 (mod 10)` kosulunu saglayan **11** aday vardir; `d = 10` (`Delta = -8`) disindaki 10 adayin tamaminda `Delta > 0` korunur:

| `d` | `s` | `s_10(d^s)` | `Delta` | Sondaki Sifir (`k*s`) |
|---:|---:|---:|---:|---:|
| 10 | 9 | 1 | -8 | 9 |
| 20 | 15 | 26 | +11 | 15 |
| 30 | 20 | 45 | +25 | 20 |
| 50 | 29 | 83 | +54 | 29 |
| 80 | 42 | 172 | +130 | 42 |
| 90 | 46 | 171 | +125 | 46 |
| 140 | 65 | 326 | +261 | 65 |
| 170 | 76 | 424 | +348 | 76 |
| 190 | 83 | 505 | +422 | 83 |
| 230 | 97 | 563 | +466 | 97 |
| 250 | 104 | 625 | +521 | 104 |

## 5. Dogrulama Komutlari, Test Sonuclari ve Sinirlar
1. `cd /home/alp/lean_sandbox && /home/alp/.local/bin/uzak-hesap lake-env-lean --version` -> `exit_code=0`, `Lean 4.37.0-rc1` (`commit 0b77e12952ad39077d80d8bd6b66d601f225c321`).
2. `cd /home/alp/lean_sandbox && /home/alp/.local/bin/uzak-hesap lake-env-lean --trust=0 /home/alp/workspace/agent-hub/projects/oeis113010_audit_20261211/Oeis113010Audit.lean` -> `exit_code=0`, `30.469s`, `stdout=0 B`, `stderr=0 B`.
3. `cd /home/alp/lean_sandbox && /home/alp/.local/bin/uzak-hesap lake-env-lean --trust=0 /tmp/om_derin_84a4f1cc/Oeis113010Audit_check35.lean` -> `exit_code=0`, `16.986s`, `stderr=0 B`, 35/35 `#check` + `#print axioms` standart aksiyomlarla gecti.
4. `python3 -m unittest /home/alp/workspace/agent-hub/projects/oeis113010_audit_20261211/test_oeis113010_depth8.py -v` -> `Ran 4 tests in 0.045s`, `OK`, `exit_code=0`.
5. `python3 /home/alp/workspace/agent-hub/projects/oeis113010_audit_20261211/om_derin_84a4f1cc/audit_oeis113010_statement_and_data.py --test` -> `Ran 4 tests in 0.693s`, `OK`, `exit_code=0`.

**Sinir Beyani:** `Oeis113010Audit.lean` `n < 10^256` araligindaki tum sabit noktalari cekirdek duzeyinde siniflandirir (`fixed_point_lt_10_pow_256_iff`) ve `d = 10^k` sonsuz ailesini dislar (`no_fixed_point_pow10_digits`); ancak tum `n : ℕ` icin `a n = n <-> n = 1 \/ n = 32` sanisi (OEIS A113010) acik problem olarak kalmaya devam eder.

## 6. Ek: 35 Teorem `#check` ve `#print axioms` Ham Lean 4.37.0-rc1 `--trust=0` Ciktisi
```text
OeisA113010Audit.a_0 : OeisA113010Audit.a 0 = 1
'OeisA113010Audit.a_0' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.a_1 : OeisA113010Audit.a 1 = 1
'OeisA113010Audit.a_1' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.a_2 : OeisA113010Audit.a 2 = 1
'OeisA113010Audit.a_2' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.a_3 : OeisA113010Audit.a 3 = 1
'OeisA113010Audit.a_3' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.a_4 : OeisA113010Audit.a 4 = 1
'OeisA113010Audit.a_4' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.a_32 : OeisA113010Audit.a 32 = 32
'OeisA113010Audit.a_32' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.a_eq_aMath : ∀ (n : ℕ), OeisA113010Audit.a n = OeisA113010Audit.aMath n
'OeisA113010Audit.a_eq_aMath' depends on axioms: [propext, Classical.choice, Quot.sound]
@OeisA113010Audit.fixed_point_pos : ∀ {n : ℕ}, OeisA113010Audit.a n = n → 0 < n
'OeisA113010Audit.fixed_point_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
@OeisA113010Audit.fixed_point_log_sandwich : ∀ {n : ℕ},
  OeisA113010Audit.a n = n →
    1 ≤ (Nat.digits 10 n).length ∧
      10 ^ ((Nat.digits 10 n).length - 1) ≤ (Nat.digits 10 n).length ^ (Nat.digits 10 n).sum ∧
        (Nat.digits 10 n).length ^ (Nat.digits 10 n).sum < 10 ^ (Nat.digits 10 n).length
'OeisA113010Audit.fixed_point_log_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.fixed_point_lt_ten_iff : ∀ n < 10, OeisA113010Audit.a n = n ↔ n = 1
'OeisA113010Audit.fixed_point_lt_ten_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.digits_ten_pow : ∀ (m : ℕ), Nat.digits 10 (10 ^ m) = List.replicate m 0 ++ [1]
'OeisA113010Audit.digits_ten_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.digits_ten_pow_length : ∀ (m : ℕ), (Nat.digits 10 (10 ^ m)).length = m + 1
'OeisA113010Audit.digits_ten_pow_length' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.digits_ten_pow_sum : ∀ (m : ℕ), (Nat.digits 10 (10 ^ m)).sum = 1
'OeisA113010Audit.digits_ten_pow_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@OeisA113010Audit.digits_mul_ten_pow_sum : ∀ {c : ℕ},
  0 < c → ∀ (k s : ℕ), (Nat.digits 10 ((c * 10 ^ k) ^ s)).sum = (Nat.digits 10 (c ^ s)).sum
'OeisA113010Audit.digits_mul_ten_pow_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.no_fixed_point_ten_pow : ∀ (m : ℕ), 1 ≤ m → OeisA113010Audit.a (10 ^ m) ≠ 10 ^ m
'OeisA113010Audit.no_fixed_point_ten_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.no_fixed_point_pow10_digits : ∀ (k : ℕ),
  1 ≤ k → ∀ (n : ℕ), (Nat.digits 10 n).length = 10 ^ k → OeisA113010Audit.a n ≠ n
'OeisA113010Audit.no_fixed_point_pow10_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.digits_sum_mod_add_div : ∀ (m n : ℕ),
  (Nat.digits 10 n).sum = (Nat.digits 10 (n % 10 ^ m)).sum + (Nat.digits 10 (n / 10 ^ m)).sum
'OeisA113010Audit.digits_sum_mod_add_div' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.decSumTree_eq_digits_sum : ∀ (k n : ℕ),
  n < 10 ^ 2 ^ k → OeisA113010Audit.decSumTree k n = (Nat.digits 10 n).sum
'OeisA113010Audit.decSumTree_eq_digits_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@OeisA113010Audit.validExps_sound : ∀ {d sLo k s : ℕ},
  OeisA113010Audit.validExps d sLo k = true →
    sLo ≤ s → s < sLo + k → d ^ s < 10 ^ 256 → (Nat.digits 10 (d ^ s)).sum = s → d = 2 ∧ s = 5
'OeisA113010Audit.validExps_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
@OeisA113010Audit.validBracket_sound : ∀ {d sLo k n : ℕ},
  OeisA113010Audit.validBracket d sLo k = true → (Nat.digits 10 n).length = d → OeisA113010Audit.a n = n → n = 32
'OeisA113010Audit.validBracket_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.checkBrackets_sound : ∀ (startD : ℕ) (L : List (ℕ × ℕ × ℕ)) {n : ℕ},
  OeisA113010Audit.checkBrackets startD L = true →
    startD ≤ (Nat.digits 10 n).length → (Nat.digits 10 n).length < startD + L.length → OeisA113010Audit.a n = n → n = 32
'OeisA113010Audit.checkBrackets_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.brackets_2_21_ok : OeisA113010Audit.checkBrackets 2 OeisA113010Audit.brackets_2_21 = true
'OeisA113010Audit.brackets_2_21_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_22_41_ok : OeisA113010Audit.checkBrackets 22 OeisA113010Audit.brackets_22_41 = true
'OeisA113010Audit.brackets_22_41_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_42_61_ok : OeisA113010Audit.checkBrackets 42 OeisA113010Audit.brackets_42_61 = true
'OeisA113010Audit.brackets_42_61_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_62_81_ok : OeisA113010Audit.checkBrackets 62 OeisA113010Audit.brackets_62_81 = true
'OeisA113010Audit.brackets_62_81_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_82_100_ok : OeisA113010Audit.checkBrackets 82 OeisA113010Audit.brackets_82_100 = true
'OeisA113010Audit.brackets_82_100_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_101_128_ok : OeisA113010Audit.checkBrackets 101 OeisA113010Audit.brackets_101_128 = true
'OeisA113010Audit.brackets_101_128_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_129_160_ok : OeisA113010Audit.checkBrackets 129 OeisA113010Audit.brackets_129_160 = true
'OeisA113010Audit.brackets_129_160_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_161_192_ok : OeisA113010Audit.checkBrackets 161 OeisA113010Audit.brackets_161_192 = true
'OeisA113010Audit.brackets_161_192_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_193_200_ok : OeisA113010Audit.checkBrackets 193 OeisA113010Audit.brackets_193_200 = true
'OeisA113010Audit.brackets_193_200_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_201_224_ok : OeisA113010Audit.checkBrackets 201 OeisA113010Audit.brackets_201_224 = true
'OeisA113010Audit.brackets_201_224_ok' depends on axioms: [propext]
OeisA113010Audit.brackets_225_256_ok : OeisA113010Audit.checkBrackets 225 OeisA113010Audit.brackets_225_256 = true
'OeisA113010Audit.brackets_225_256_ok' depends on axioms: [propext]
OeisA113010Audit.fixed_point_lt_googol_iff : ∀ n < 10 ^ 100, OeisA113010Audit.a n = n ↔ n = 1 ∨ n = 32
'OeisA113010Audit.fixed_point_lt_googol_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.fixed_point_lt_10_pow_200_iff : ∀ n < 10 ^ 200, OeisA113010Audit.a n = n ↔ n = 1 ∨ n = 32
'OeisA113010Audit.fixed_point_lt_10_pow_200_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
OeisA113010Audit.fixed_point_lt_10_pow_256_iff : ∀ n < 10 ^ 256, OeisA113010Audit.a n = n ↔ n = 1 ∨ n = 32
'OeisA113010Audit.fixed_point_lt_10_pow_256_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```
