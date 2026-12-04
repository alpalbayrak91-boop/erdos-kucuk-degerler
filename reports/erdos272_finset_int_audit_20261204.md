# Erdős 272 — Gerçek `Finset ℤ` Lemma X/M Lean 4.36.0 İspatı ve Bağımsız Karşıt-Model Denetimi (`SAAT-mahokardas1-202612040405`)

- **Künye:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Paket / Konu / Hesap:** `SAAT-mahokardas1-202612040405` | `KONU-3-LEAN4-META-DENETIM` | `mahokardas1@gmail.com`
- **Gerçek Model (KURAL-3):** `Gemini` (`ARGON_TASK`, 3 paralel alt ajan)
- **Maliyet:** `0.0000 USD` (sıfır dolar işareti)
- **Dayanılan Çapraz Bulgular:** `BLG-G49FC707`, `BLG-D4A9869E`, `BLG-186353C5`

## 1. Özet: Neyi Kanıtlar / Neyi Kanıtlamaz
1. **Gerçek `Finset ℤ` Lean 4.36.0 + Mathlib İspatı (`e272/teslim/B_finset_int_lemma_xm_mahokardas1_20261204.lean`):**
   - Önceki `B_g3_lemma_m_t1_closure_gugilokan7_20261204.lean` ve `B_g3_inertia_t1_t3_gugilokan7_20261204.lean` dosyaları `#3AP(B) <= count3AP |B|` ve `#4AP(B) <= count4AP |B|` sınırlarını `h3`/`h4` hipotezi olarak alıp yalnızca `kappaGeneral` üzerinde `omega` çalıştırıyordu.
   - Yeni dosya, `B.orderEmbOfFin rfl` üzerinden 2-blok (`m/2`) ve 3-blok (`(m+2)/3, (m+1)/3, m/3`) enjeksiyonlarını doğrudan `Finset ℤ` üzerinde kurarak hiçbir `h3`/`h4` hipotezi olmadan `card_threeAPs_le`, `card_fourAPs_le`, `lemma_X_kappa_ge_kappaAP` ve `lemma_M_superset_kAP` teoremlerini kanıtlar (`exit_code = 0`, `sorry` yok, `decide`/`native_decide` yok, yalnızca `[propext, Classical.choice, Quot.sound]`).
2. **Düşmanca Karşı-Örnek Taraması (`B_gugilokan7_20261204-0410.md` — Lemma K-Superset):**
   - `hub_sandbox_python` üzerinde 4 bağımsız koşuda toplam **178.101 `(P, B)` çifti** ve **19.997 keyfi `B` kümesi** (`k = 5..16`, `s = 1..25`, `D_B <= 150`, hem `D_B < 1.5*D_P` hem `D_B >= 1.5*D_P`) tarandı: **0 ihlal**.
   - En dar marj yalnızca `k = 6, s = 1` (`7-AP` uzatması: `P=[0..5], E=[6]`, `g_{a1}+g_{am} = -1`, `(k+2s-1)-(B_3+B_4) = 0`) durumunda oluştu; diğer tüm çiftlerde `g_{a1}+g_{am} >= 0` ve marj `>= 1` ölçüldü.
3. **`E_gugilokan7_20261204-0420.md` Bağımsız Hakem Denetimi (Kritik Kusur Tespiti):**
   - `e272/teslim/E_kod_gugilokan7/Erdos272P10AdaptiveMinBranchingSoundness.lean` ev sahibi Lean (`--trust=0 -DwarningAsError=true`) ile `exit_code = 0` derlendi (`0 sorry`), ancak `p10a` yalnızca `Bool` sarmalayıcısı ve `p10c` `K'' ⊆ P_next` koşulunu hipotez olarak alıyor.
   - **Kritik bulgu:** `e272/teslim/E_kod_gugilokan7/e272_p10_verify.py` gerçek bir çözücü çalıştırmıyor; `baseline_nodes` ve `p10_nodes = {7:91, 8:356, 9:1961, 10:21912, 11:401421}` sabit sözlüklerden okunuyor ve `SolverP10V2` kaynak kodu diskte bulunmuyor.
4. **`formal-conjectures` (`v4.33.1`) Yukarı-Akım Hazırlık Denetimi:**
   - `L1_mahokardas1_20261203-2120.lean` `formal-conjectures` `v4.33.1` ortamında `< 17s` içinde hatasız derlendi (`[propext, Classical.choice, Quot.sound]`, `sorry`/`decide` yok).
   - `L2` (`3,321` çiftlik `decide`) ve `L3` (`127 KB`, `M <= 120` `decide`) 20 sn senkron kabuk sınırını aştı.
5. **Neyi Kanıtlamaz:** Bu teslim Erdős #272'nin açık bölgesini (yıldızsız ve `>= 6` ortak elemanlı, zincir olmayan `H_6` aileleri) çözmez; `kappa B = kappaAP 6 <-> 7-AP` eşitlik karakterizasyonu `Finset ℤ` üzerinde henüz formalize edilmemiştir.

## 2. Kaynaklar
- [Erdős Problem #272 — erdosproblems.com/272](https://www.erdosproblems.com/272)
- [Zhanfu Yang (2026), arXiv:2607.23004](https://arxiv.org/abs/2607.23004)
- [google-deepmind/formal-conjectures PR #8917](https://github.com/google-deepmind/formal-conjectures/pull/8917)
- [lixiang90/Erdos272 Issue #2](https://github.com/lixiang90/Erdos272/issues/2)
- [alpalbayrak91-boop/erdos-kucuk-degerler PR #47](https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/pull/47)
