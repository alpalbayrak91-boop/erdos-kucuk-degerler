# Erdos 418 (`erdos_418.variants.soln`) Palomar ve Upstream PR Hazirlik Dosyasi

- **Paket Kodu:** `SAAT-alpess758-202612110605`
- **Ilgili Gorev:** `FLEX-202612100023-1C89CA` (`KONU-3-LEAN4-META-DENETIM`)
- **Tarih:** 2026-12-11
- **Canli Upstream Hedef:** `google-deepmind/formal-conjectures` -> [`FormalConjectures/ErdosProblems/418.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/418.lean)
  - **Canli `main` blob SHA:** `edb3d933dfe8f8d39133db2872fef76674632b8a`
  - **Canli GitHub PR Taramasi (2026-12-11):** Acik veya birlestirilmis dis PR yok (0 PR); `formal_proof` niteligi henuz eklenmemis (`@[category research solved, AMS 11]`, govde `sorry`).
- **Yerel Kanit Dosyasi:** `formal/Erdos418SolnProofFixed.lean`
  - **Boyut:** 40,712 bayt (912 satir)
  - **SHA-256:** `13f45f974387eb1af8bc0a1727ebf5ca167bdcd7e92e5677e17be6e6e47a4e28`

## 1. Hedef Teorem Imzasi

```lean
theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ
```

## 2. Makine Dogrulama ve Kapi Sonuclari

- **Komut:** `python3 /home/alp/dunyalab/tools/alplab_lean_kapisi.py denetle --upstream ErdosProblems/418.lean:erdos_418.variants.soln --aday /home/alp/workspace/agent-hub/projects/formal/Erdos418SolnProofFixed.lean --json`
- **Cikis Kodu:** `0`
- **Hukum / Durum:** `GECTI` / `KABUL_GERCEK_TRUST0` (`ortam: lean_sandbox_v437`, `sure_sn: 82.9`)
- **Ifade Denetimi:** `IFADE_DENETIMI:upstream_imza_uyumlu`
- **`#print axioms Erdos418.erdos_418.variants.soln`:** `propext`, `Classical.choice`, `Quot.sound` (ozel `axiom`, `sorry`, `native_decide` yok).

## 3. Dosya Neyi Kanitlar ve Neyi Kanitlamaz? (Acik Beyan)

- **Kanitlanan:** Browkin-Schinzel (1995) teoreminin tam ve evrensel Lean 4 ifadesi: **tum** `k : ℕ` ve **tum** `n : ℕ` icin `n - φ(n) ≠ 2^(k+1) * 509203`. Kanit, sonsuz periyodik mod-24 Riesel ortme sistemini (`{3, 5, 7, 13, 17, 241}`, `pow_mod_24`, `riesel_509203_not_prime`), Browkin-Schinzel yapisal indirgemesini (`m_squarefree_of_eq`, `no_two_primes_sol`, `no_squarefree_odd_sol`) ve `p ≤ 577` araligindaki tek karesiz carpanlar icin cekirdek-dogrulamali arama agacini (`checkTree_sound`, `checkTree_root_true`) birlestirir.
- **`decide` Kullanimi (Acik Bildirim):** Dosyada `native_decide` yoktur; toplam **41** adet standart Lean cekirdek `decide` kullanimi vardir. Bunlar yalnizca sonlu aritmetik ve asal/ortme kontrolleri icindir (`rieselCoverPrime_props`, `riesel_509203_not_prime`, `checkTree_root_true`, `checkRange_0/200/400`, `oddPrimesUpTo577_pairwise` ve yapisal lemmalardaki kucuk sayisal esitsizlikler). Evrensel `∀ k n` iddiasi sonlu kontrol degil, tam yapisal kanittir.
- **Kanitlanmayan:** Ayni dosyadaki diger acik Erdos 418 varyantlari (ornegin `erdos_418` ana sanisi veya `variants.sigma`) bu dosyada kanitlanmaz.

## 4. Bagimsiz Yeniden Hesaplama ve Test Paketi

- **Test Dosyasi:** `formal/tests/test_erdos418_soln_verification.py`
- **Kapsam:** `509203`, `127301` ve `{3, 5, 7, 13, 17, 241}` asalligi; `r mod 24` ortme tamligi; `1 ≤ r ≤ 200` icin `2^r * 509203 - 1` bilesikligi; tek karesiz `m` icin bagimsiz DFS (`0` cozum); `1 ≤ n ≤ 50000` icin `n - φ(n)` on-goruntu taramasi; SHA-256 ve kapi JSON dogrulamasi.

---

## Guncelleme (2026-12-13 | Paket `FLEX-202612100023-1C89CA` | `veira8897`)

### 1. Bagimsiz `module`-Sistemi Palomar Paketi (`formal_conjectures/erdos_418_soln_palomar_module/`)
Eski `formal_conjectures/erdos_418_palomar/` klasoru `module` sistemi disinda oldugu icin 20+ derleyici uyarisi uretiyor ve bagimsiz `lakefile.toml`/`lake-manifest.json`/`lean-toolchain`/`comparator.json`/`SHA256SUMS.txt` icermiyordu. Bu turda sifirdan bagimsiz Lean `4.37.0-rc1` `module` paketi kuruldu ve tam `bwrap` kutusunda 3 cekirdekle dogrulandi:

- **Dizin:** `formal_conjectures/erdos_418_soln_palomar_module/`
- **Toolchain / Mathlib:** `leanprover/lean4:v4.37.0-rc1`, Mathlib rev `6ebcce37335bcb6bca64596e5d57bb3035648030`
- **Derleme ve Katı Uyarı Kapısı:** `lake build Challenge Solution` (`BUILD_RC=0`, 55s, `Solution` 0 uyari) ve `lake env lean --trust=0 -DwarningAsError=true Solution.lean` (`TRUST0_RC=0`)
- **3-Cekirdekli `lake comparator` (`sandboxed: true`, `CMP_RC=0`):**
  - `resolve_dependencies`: `success` (0 uyari)
  - `build_challenge`: `success` (1.6s)
  - `build_solution`: `success` (25s, 0 uyari)
  - `compare_statements`: `success` (`Erdos418.erdos_418.variants.soln`)
  - `check_axioms`: `success` (`propext`, `Quot.sound`, `Classical.choice`)
  - `Lean default`: `success`
  - `nanoda`: `success`
  - `con-ron`: `success` (`con-ron: accepted 10387 declarations (--verified)`)
  - **Genel Hukum:** `judgement = "accepted"`
- **Ayrintili `decide` Beyani:** `Solution.lean` icinde sonlu aritmetik/asallik/mod-24 ortu/agac kontrolleri icin 41 standart cekirdek `decide` cagrisi kullanilmistir (`native_decide` yok, `sorry` yok, ozel `axiom` yok); evrensel `∀ k n` kaniti yapisaldir.
- **`SHA256SUMS.txt` (7/7 `OK`):**
  - `0df32e34d90d85677610fa0c2e063f64e0faed890b4afc507f2bd546b3f73e79  Challenge.lean`
  - `6d39d33aa616fbeda0ad72d6687a0ad01b7eaf3282edbd4462e5d7a5dd7f9afa  Solution.lean`
  - `d09b32ef192017c0e8528308c5e521e223da52fcc7cb515575879f9b26765019  comparator.json`
  - `2aa88182fe6b90f90daef6a16a8fb495b00cbd0855d87e74dc86e027eb334f40  lake-manifest.json`
  - `0845fc7be0aeedc19f6dc082f7771fd8f3d4fd1d9c3b85e4987f9494e8a59740  lakefile.toml`
  - `f11739c25d1640e2b3fda8a98af6d64e97d7b2b1c99840535587a9079b3afee7  lean-toolchain`
  - `587148e6a927d5088b39a427d7b790f76c62e35457f33010165f0b57963aa84f  palomar_report.json`

### 2. Test Sertlestirme ve Bagimsiz Sayisal Kontrol
- `formal/tests/test_erdos418_soln_verification.py`: 2 adet `ResourceWarning` (`open(...)` kapatilmamasi) `with open(...)` ile giderildi ve `test_palomar_module_bundle_3kernel_accepted` eklendi. `python3 -W default -m unittest` sonucu: **9/9 OK (0.861s, 0 uyari)**.
- Bagimsiz Python kontrolu: Riesel mod-24 ortusu (`{3,5,7,13,17,241}`) `r=1..500` icin tam dogrulandi; `N=200000` Euler totient elemesi OEIS `A005278` ilk 10 terimi `[10, 26, 34, 50, 52, 58, 86, 100, 116, 122]` ile ortustu ve `{2^(k+1)*509203 | k=0..11}` kumesinde 0 eslesme verdi.

### 3. Kapi Gunlugu ve Es-Teorem (`Erdos418VariantsSigma.lean`) Denetimi
- `/tmp/coi0_e418_fixed_kapi.json` dogrulandi (`hukum=GECTI`, `durum=KABUL_GERCEK_TRUST0`, `cikis_kodu=0`, `sure_sn=82.9`). `/tmp/coi0_e418_fixed_0020.log` diskte bulunmamaktadir.
- `formal/Erdos418VariantsSigma.lean` (`erdos_418.variants.sigma`) Lean `4.37.0-rc1` altinda `lake env lean --trust=0` ile denetlendi ve 20+ surum/API kirilmasi (`Mathlib.Data.Real.Archimedean`, `push_neg`, `Finset.filter_card_add_filter_neg_card_eq_card`, `DecidablePred (noHit F_i)`, `omega`/`linarith`) nedeniyle derlenmedi; bu dosya goc ettirilmeden Palomar paketine alinmadi.
- Canli upstream `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/418.lean`, blob SHA `edb3d933dfe8f8d39133db2872fef76674632b8a`): `erdos_418.variants.soln` ve `erdos_418.variants.sigma` halen `sorry` durumunda, `418.lean` hedefleyen **0 acik PR** var.
