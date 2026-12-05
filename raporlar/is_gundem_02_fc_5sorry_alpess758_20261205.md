# IS-GUNDEM-02 — `google-deepmind/formal-conjectures` 5 Upstream `sorry` Analizi ve Lean 4 Kanitlari

- **Kunye**: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
- **Paket**: `KOTA-K3-alpess758-202612050150`
- **Konu**: `KONU-3-LEAN4-META-DENETIM`
- **Hesap / Model**: `alpess758@gmail.com` / `Gemini`
- **Tarih**: 2026-12-05
- **Upstream Referans**: `google-deepmind/formal-conjectures` `main` (HEAD `2e9a436c2d4d8eda08b3ff28dfe73a61ac7549fd`), 5 hedefin tamaminda acik PR sayisi `0` ve onceki AlpLab teslimlerinde `0` tekrar.

## Ozet Tablo

| # | Upstream Teorem | Kaynak Dosya ve Blob SHA | Durum | Makine Dogrulamasi | `#print axioms` | Dosya ve SHA-256 |
|---|---|---|---|---|---|---|
| 1 | `QuadraticAlgebra.discr_rat_of_modEq_one` | [WallSunSun.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/WallSunSun.lean) (`def3c3d803c685901f6dbb38fecb6f772d9c0e57`) | Kapandi (evrensel, 0 `decide`) | `lake env lean` (Lean 4.37.0-rc1), `EXIT=0` | `[propext, Classical.choice, Quot.sound]` | `formal/FcWallSunSunDiscr_K3_alpess758_20261205.lean` (`2339ed1d6b2a105506883d8be968a0165e5c05e91a1d8f913ba257424e0c9a3c`) |
| 2 | `QuadraticAlgebra.discr_rat_of_not_modEq_one` | [WallSunSun.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/WallSunSun.lean) (`def3c3d803c685901f6dbb38fecb6f772d9c0e57`) | Kapandi (evrensel, 0 `decide`) | `lake env lean` (Lean 4.37.0-rc1), `EXIT=0` | `[propext, Classical.choice, Quot.sound]` | `formal/FcWallSunSunDiscr_K3_alpess758_20261205.lean` (`2339ed1d6b2a105506883d8be968a0165e5c05e91a1d8f913ba257424e0c9a3c`) |
| 3 | `Erdos282.erdos_282.variants.fibonacci` | [282.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/282.lean) (`1016bbcc97b9c44b08f7b401189114ddaaf479ab`) | Kapandi (evrensel, 0 `decide`) | `hub_sandbox_lean` (`k3_fc_erdos282_v3_20261205`), `exit_code=0` | `[propext, Classical.choice, Quot.sound]` | `formal/FcErdos282Fibonacci_K3_alpess758_20261205.lean` (`de369bc8f28a81ac14c22d436102fbb0e4019baadbfeca13d2cb9bbd4f583063`) |
| 4 | `Arxiv.«2607.27197».maxwell_conjecture.variants.two_charges` | [MaxwellConjecture.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2607.27197/MaxwellConjecture.lean) (`34d487824feddbbe8a9e29ef1f06bdd9d1427ecc`) | Kapandi (evrensel, 0 `decide`) | `lake env lean` (Lean 4.37.0-rc1), `EXIT=0` | `[propext, Classical.choice, Quot.sound]` | `formal/FcMaxwellTwoCharges_K3_alpess758_20261205.lean` (`6ee770f489d4a291792b034fc1d3b3a4bfc41406497450f550dfc1c19bfea9ae`) |
| 5 | `Arxiv.«2607.05739».x_succ` | [TanArctanSum.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2607.05739/TanArctanSum.lean) (`208c270deee7e8fe27b13b4dbdac16043ba22236`) | Eksik hipotez engeli kanitlandi (`x_succ_iff_A_ne_zero`) | `hub_sandbox_lean` (`k3_fc_tanarctan_v2_20261205`), `exit_code=0` | `[propext, Classical.choice, Quot.sound]` | `formal/FcTanArctanSumObstruction_K3_alpess758_20261205.lean` (`d624e98d9ed21147206a18ba6521875bd4aea4afe04856ce1460263be1835893`) |

## Teknik Bulgular

1. **Karesel Sayi Cisimlerinin Diskriminanti (`WallSunSun.lean`)**: `d : ℤ` karesiz ve `d ≠ 1` icin `QuadraticAlgebra ℚ (d : ℚ) 0` tamsayi halkasinin `ℤ`-tabani acikca kurularak (`d ≡ 1 [ZMOD 4]` icin `{1, (1 + ω)/2}`, aksi halde `{1, ω}`) `NumberField.discr_eq_discr` ve `Algebra.discr_localizationLocalization` uzerinden `d` ve `4 * d` esitlikleri evrensel olarak kanitlandi.
2. **Fibonacci Acgozlu Misir Kesri (`ErdosProblems/282.lean`)**: `greedyUnitFractionRem` tanimi birebir alinarak `x.num.toNat` uzerinden tumevarimla her `x ∈ (0, 1) ∩ ℚ` icin `t ≥ x.num.toNat` adiminda kalanin `0` oldugu gosterildi.
3. **Iki Yuklu Maxwell Varsayimi (`MaxwellConjecture.lean`)**: `potential` ve `equilibria` tanimlari birebir alinarak `HasGradientAt` zincir kurali ve norm orani sabitlemesiyle `(equilibria q a).encard ≤ 1` (`Set.encard_le_one_iff_subsingleton`) kanitlandi.
4. **Resmi Engel — `TanArctanSum.x_succ` Eksik Hipotezi**: `x n = (B n : ℚ) / (A n : ℚ)` tanimiyla `x_succ_iff_A_ne_zero` teoremi, `x (n + 1) = (x n + (n + 1)) / (1 - (n + 1) * x n) ↔ A n ≠ 0` biciminde cift yonlu kanitlandi. `A n = 0` halinde `A n ^ 2 + B n ^ 2 > 0` nedeniyle `B n ≠ 0` olur; sol taraf `-1 / (n + 1) < 0`, sag taraf `n + 1 > 0` cikarak celiski verir. Dolayisiyla upstream `x_succ` ifadesi `hA : A n ≠ 0` hipotezi eklenmeden kapatilamaz (kapatilmasi acik problem olan `∀ n ≥ 1, A n ≠ 0` kanitina denktir).
