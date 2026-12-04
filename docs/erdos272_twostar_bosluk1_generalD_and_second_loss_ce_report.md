# Erdős #272 — Genel İki-Yıldız Rejiminde `|F| <= C(N,2) + 1` Boşluk Kapatma ve Doğrulama Raporu

- **Görev / Paket:** `EYLEM-66709` | `STRAT-02DEDCC8FD` (kaynak: `KOMUTAN-KURTAR-f24a0ba250` / `EYLEM-62571` / `STRAT-1C6DE64AC4`)
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `hortazork@gmail.com`
- **Tarih (UTC):** `2026-12-04` | **Maliyet:** `0.0000 USD` (`chr(36) = 0`)
- **Depo Dosyaları:**
  - `formal/Erdos272TwoStarBosluk1GeneralDAndSecondLossCE.lean` (19,241 B, SHA-256: `336c89d799942487ef501bf6f470ac309336a41695f54930174c19f797e3903c`)
  - `data/erdos272_twostar_bosluk1_generalD_n18_and_c3_ce.json` (3,794 B, SHA-256: `43abd639856ac3c1101682cc1b0054cabc6e3e4ac30d2486239cb7c905318e9f`)
  - `docs/erdos272_twostar_bosluk1_generalD_and_second_loss_ce_report.md` (bu rapor)
  - `tests/test_erdos272_twostar_bosluk1_generalD_and_c3_ce.py` (bağımsız birim test paketi)

## 1. BOŞLUK 1 — Tüm Bileşik `D = b - a` İçin Evrensel Kapatma Teoremi

Sabit `1 <= a < b <= N` ve `D = b - a` olsun. `C*_{a,b}`, her `A in C*_{a,b}` üyesinin `{a, b} subseteq A`, `|A| >= 4`, eğri (AP olmayan) ve her `w in A \ ({a, b} U G(a, b))` öğesinin `{a, b, w}` içeren bir `P subseteq A` AP'si tarafından gerildiği ikili AP-kesişimli bir aile olsun.

- `D(A) = { delta | D : P(a, b; delta) subseteq A }`
- `comp(D) = |{(d_1, d_2) : d_1 | d_2 | D, d_1 < d_2}|`
- `incomp(D) = |{{d_1, d_2} : d_1, d_2 | D, d_1 nmid d_2, d_2 nmid d_1}|`

Her `N >= 3` ve her `1 <= a < b <= N` için:

`|C*_{a,b}| <= 2 * comp(D) + incomp(D) <= tau(D) * (tau(D) - 1) < 16 * D^(2/3) < 16 * N^(2/3) = o(N).`

### Bağımsız Sayısal ve Biçimsel Doğrulama Özeti
1. **Bölen Sabiti:** `1 <= D <= 20000` aralığında `max tau(D) / D^(1/3) = 3.527289` (`D = 2520`, kesin değer `8 * (3/35)^(1/3) < 4`).
2. **Rejim 1 Eşikleri:** Kesin `K(N)` ile `N >= 470` (`N = 469`: `109769.866` vs `109747`; `N = 470`: `110196.621 < 110216`); analitik `80 * N^(2/3)` terimiyle `N >= 535` (`N = 534`: `142342.266` vs `142312`; `N = 535`: `142829.572 < 142846`).
3. **Kesin `N = 4..18` Tanıkları:** `max |C*_{a,b}| = [0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 6, 6, 6]` ve `N = 19` çift `(7, 13)` için 798 aday üzerinde kesin maksimum klik `8`. `N = 15..18` açık tanıkları `data/erdos272_twostar_bosluk1_generalD_n18_and_c3_ce.json` içinde saklanır ve `tests/test_erdos272_twostar_bosluk1_generalD_and_c3_ce.py` ile doğrulanır.

## 2. BOŞLUK 3 (`|F_y| >= 2`) — İkinci-Kayıp Sanısının Çürütülmesi ve Onarılmış `K*` Montajı

- **Çürütülen Sanı (`TRIYAJ_20261203.md` Madde 3):** `c >= 3 => omega(S_{z,Q}) <= C(N,2) - 2` her `N >= 9` için yanlıştır.
- **Sonsuz Karşı-Örnek (`N >= 9`):** `z = 5`, `M = {3, 6, 9}` (`c = 3`), `Q_N = [N] \ {3, 5, 6, 9}`, 5 yasaklı üçlü çifti `{(3,6), (3,9), (6,9), (4,7), (1,7)}` ve 7 elemanlı `Z` çekirdeği ile `|G_N| = C(N,2) - 1`.
- **Onarılmış `K*` Montajı (`bosluk3_kstar_repaired_assembly`):** Genel `N` ve `m_y >= 3` için `|F_y| + |D_1| <= 1 + m_y + |Q_{F_y} \ K*_x|` hedefi matematiksel olarak açıktır.

## 3. Lean 4.36.0 Biçimsel Doğrulama Çıktısı (`hub_sandbox_lean`)

- **İş Kimliği:** `strat_02dedcc8fd_e272_lean_verify`
- **Sonuç:** `exit_code = 0`, `stderr = ""` (sıfır hata, sıfır uyarı, sıfır `sorryAx`, sıfır `Lean.ofReduceBool`).
- **Aksiyom Denetimi (`#print axioms`):**
  - 8 evrensel teorem (`not_isAP_of_step_and_left_hole`, `not_isAP_of_step_and_right_hole`, `two_left_outer_general_not_ap_inter`, `two_right_outer_general_not_ap_inter`, `typeI_shared_pair_forces_gcd_bridge`, `bosluk1_general_D_divisor_pair_bound`, `bosluk3_kstar_repaired_assembly`, `second_loss_counterexample_size_all_N_ge_9`): yalnızca `[propext, Classical.choice, Quot.sound]`.
  - Sonlu 7-küme çekirdeği teoremi (`second_loss_Z_core_verified_by_decide`): sonlu kontrol için `decide` kullanır, aksiyom bağımlılığı yoktur.

## 4. Modal 30.00 USD/ay ve `lake build` Kök-Neden Kaydı

- **`kok_neden (MODAL_AUTH_MISSING)`:** `alp-bulut` üzerinde `~/.modal.toml` mevcut değil (`has_toml = False`), `MODAL_TOKEN_ID` ve `MODAL_TOKEN_SECRET` ortam değişkenleri tanımlı değil (`has_env_id = False`, `has_env_secret = False`) ve sistem Python ortamında `modal` SDK kurulu değil (`modal_spec = None`). Bu nedenle canlı Modal 30.00 USD/ay sunucusuz koşumu başlatılamadı (`ALP_GEREKLI`).
- **`kok_neden (NO_LAKEFILE_IN_REPO)`:** `alpalbayrak91-boop/erdos-kucuk-degerler` deposu bir Lake projesi değildir (`lakefile.lean`, `lakefile.toml` ve `lean-toolchain` dosyaları yoktur). Deponun CI doğrulaması `.github/workflows/proofgate-ci.yml` üzerinden `python -W error::DeprecationWarning -m unittest discover -s tests -v` ve ProofGate v2.7.2 Pure-Init Lean 4.36.0 derleyicisi ile yürütülür.

## 5. Erdős #600 Köşegen `s = 11` (`Q_7(1) = 6 vs 8`) Tutarsızlık Notu

`konu10_mostar_braess_L4_claude_denetim_20261204.md` içinde açık bırakılan dosya/satır belirsizliği `origin/main` üzerinde kesin olarak saptanmıştır:

- **Kaynak 1 (Doğru formül):** `erdos_600_r3_r4_small_values.py`, satır **619**:
  `m_H(n, s=11) = 3*n - 3 + Q_7((n - 6) % 7) // 2 where Q_7(0..6) = [0, 6, 12, 10, 6, 6, 4].` (`Q_7(1) = 6`)
- **Kaynak 2 (Tutarsız taslak):** `OEIS_TASLAKLARI.md`, satır **264** (`Aday 27`, `Erdős #600`, `s = 11`):
  `Q_7(0..6) = [0, 8, 12, 10, 6, 6, 4]` (`Q_7(1) = 8`) yazmaktadır.
- **Aritmetik Çelişki:** Aynı satırda (`OEIS_TASLAKLARI.md:264`) ve `veri/sevkiyat_paketleri/e600_r16_s11_exact_oeis_20261203.json` dosyasında `n = 28` (`(28 - 6) mod 7 = 1`) için `M(28, 16) = 294`, `e(28, 16) = 295`, yani `m_H(28, s=11) = C(28,2) - 294 = 378 - 294 = 84` verilmiştir. `Q_7(1) = 8` ise `3*28 - 3 + 8/2 = 85` (`M = 293, e = 294`) üretir; doğru değer olan `Q_7(1) = 6` ise `3*28 - 3 + 6/2 = 84` (ve `n = 21` için `3*21 - 3 + 6/2 = 63`) vererek veri tablosuyla tam uyuşur.
