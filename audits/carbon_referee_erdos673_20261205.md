# Bagimsiz Carbon Hakem Raporu ve Upstream Yama Denetimi — Erdos Problem 673 (2026-12-05)

- **Gorev Paketi**: `FLEX-202612022147-7A3958` (`KONU-4-ONCU-ARGE-VITRIN`)
- **Denetci Hesap ve Model Ailesi**: `mahmutmaho3169@gmail.com` (`Carbon`, `COI=0` karsi-aile denetimi; uretici hesap `keremp309@gmail.com` `Neon`)
- **Denetlenen Birincil Bulgular**:
  - `V15-TUR-20261202214713-19B084` / `BLG-635E1243`: `formal/Erdos673TaoBound.lean` (commit `177e0cf2ede0bc61abaf563363bc1a1f4d251841`)
  - `V15-TUR-20261201023925-5A4214` / `BLG-E24A5F5C`: `tools/erdos673_tao_divisors_solver.py` (commit `e7a1be740df3`)
- **Maliyet**: `0.0000 USD`

## 1. Upstream (`google-deepmind/formal-conjectures`) Durum ve Politika Denetimi

1. **Hedef Dosya**: `FormalConjectures/ErdosProblems/673.lean` (blob SHA `4229fbd7fedf3d6fe202dd0017dcc3951a27fef3`).
   - Diger uc teorem (`erdos_673.parts.i`, `erdos_673.parts.ii`, `erdos_673.variants.average`) `plby/lean-proofs` dis baglantisiyla (`PR #6383`) isaretlenmistir.
   - `erdos_673.variants.tao` (`@[category textbook, AMS 11]`, `1 < m` hipotezi `PR #6492` ile eklenmistir) repodaki son `by sorry` bildirimidir.
2. **Acik Rakip PR**: `google-deepmind/formal-conjectures` `PR #7904` (`feat(ErdosProblems/673): prove tao`, yazar `veljjanoski`, acilis `2026-11-11`, son guncelleme `2026-12-01`, head SHA `07bde69bbb62d6ef0a41ee7a8b556f37a58eb354`, `+77 / -1` satir) halen `open` durumdadir. Tekillik disiplini geregi upstream uzerinde mukerrer ikinci PR acilmamistir.
3. **`CONTRIBUTING.md` ve `PROOFS.md` Satir Limiti Uyumlulugu**:
   - Upstream `CONTRIBUTING.md` (blob SHA `13b0e658a77511f367b74fe1a411550aa92774d0`) `25-50` satiri asan satir-ici (inline) kanitlari acikca reddeder.
   - `PROOFS.md` (blob SHA `cb3bc6f5b19e426505d9d04462a6e3c216ae830d`) uzun kanitlar icin `formal_proof` niteligini, yalniz kisa kanitlar icin dogrudan satir-ici kaniti onerir.
   - Hem onceki `formal/Erdos673TaoBound.lean` (`156` satir) hem de rakip `PR #7904` (`77` satir) `50` satir esigini asar. Bu turda uretilen iki temiz yama bu engeli cift yonlu cozer:
     - `formal_conjectures_patches/erdos_673_tao_inline_under50.patch`: Yardimci dis lemma gerektirmeyen **47 satirlik** (`<= 100` karakter/satir, `45` kanit govde satiri) tam bagimsiz inline kanit.
     - `formal_conjectures_patches/erdos_673_tao_formal_proof_link.patch`: `PROOFS.md` uyumlu 2 satirlik `formal_proof using lean4 at` dis kanit referansi.

## 2. Bagimsiz Carbon (`COI=0`) Cekirdek ve Cebirsel Denetim Sonuclari

1. **`formal/Erdos673TaoBound.lean` Dogrulamasi (`ONAY`)**:
   - Hem `hub_sandbox_lean` (`job_id=carbon_audit_erdos673_taobound_verbatim_v1`, `exit_code=0`) hem de `alplab_lean_kapisi.py` (`KABUL_GERCEK_TRUST0`, `IFADE_DENETIMI:upstream_imza_uyumlu`, `12.3 sn`) ile sifirdan derlenmistir.
   - Aksiyomlar: `[propext, Classical.choice, Quot.sound]` (`sorryAx`, `decide`, `native_decide` yok).
2. **Onceki Neon Ciktilarinda Yakalanan 2 Matematiksel Hata (`DUZELTME + LEAN CURUTME`)**:
   - **Hata 1 (`tools/erdos673_tao_divisors_solver.py` satir 18 ve `V15-TUR-20261201023925-5A4214`)**: `n = p^(k*p)` icin iddia edilen `G(n) = k*(p - 1)` formulu `p >= 3` olan her tek asal ve `k >= 1` icin yanlistir (`G(27) = 1 != 2`, `G(729) = 2 != 4`, `G(3125) = 1 != 4`). Dogru evrensel kapali form `G(p^e) = e / p` ve `G(p^(k*p)) = k` olup `Erdos673.G_prime_pow` ve `Erdos673.G_prime_mul_pow_ne_neon_claim` teoremleriyle makinece ispatlanmistir.
   - **Hata 2 (`V15-TUR-20261201023925-5A4214` `yeni_hipotezler[0]`)**: `q^a < p` iken `G(q^a * p^b)` tam sayiligi icin `(b + 1) mod q == 0` kosulunun zorunlu oldugu iddiasi eksiktir. Kesin gerek ve yeter kosul `p | b` ve `q | a*(b + 1)` olup `q | a` iken `(b + 1) mod q != 0` olsa da tam sayi cozum uretir (en kucuk tanik: `n = 2^2 * 5^10 = 39062500`, `(10 + 1) mod 2 = 1`, `G(39062500) = 19`; Lean teoremleri `Erdos673.G_two_prime_block_eq_nat_iff` ve `Erdos673.G_two_prime_block_even_exp_witness`).

## 3. Yeni Evrensel Lean 4 Teoremleri ve `N = 10,000,000` Tam Sayisal Hasat

- **`formal/Erdos673InlineAndClosedForms.lean`** (`alplab_lean_kapisi.py`: `GECTI`, `KABUL_GERCEK_TRUST0`, `30.3 sn`, 10/10 evrensel teoremde yalniz `[propext, Classical.choice, Quot.sound]`, sifir uyari):
  - Girisik (interleaved) yeni Aile III kapali formu: her `b >= 1` icin `G(3 * 2^b) = (17*b + 3) / 12` (`Erdos673.G_three_mul_two_pow`) ve `G(3 * 2^b)` dogal sayi olmasi `<-> b mod 12 = 9` (`Erdos673.G_three_mul_two_pow_eq_nat_iff`, `G(3 * 2^(12*k + 9)) = 17*k + 13`).
  - Tao alt siniri keskinligi: her asal kuvvet `p^e` (`e >= 1`) ve `m = p` icin `tau(p^e / p) / p = G(p^e)` tam esitligi (`Erdos673.tao_lower_bound_sharp_prime_pow`).
- **`N = 10,000,000` Tam Tarama ve OEIS Adaylari (`Carbon + Neon` Cift Dogrulamali)**:
  - `1 <= n <= 10,000,000` araliginda tam 34 adet `G(n)` tam sayi cozumu dogrulanmistir (Neon'un `N = 100,000` / 21 terim siniri 13 yeni terimle genisletilmis; ilk 4-asalli cozum `n = 6770688 = 2^12 * 3 * 19 * 29`, `G = 89` kesfedilmistir).
  - `G(n)` rekor sahiplerinin `n <= 10,000,000` tam taramasinda ve `10^9` altindaki tum `19`-puruzsuz sayilarda Yuksek bilesik sayilar (`OEIS A002182`) ile sifir sapmayla ortustugu kanitlanmistir.
