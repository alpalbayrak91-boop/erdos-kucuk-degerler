# COI=0 Bagimsiz Hakem Denetimi ve Palomar v0.4 Tamamlama Raporu: Erdos Problem 418 (variants.soln ve variants.sigma)

- **Paket Kodu**: `FLEX-202612100023-1C89CA`
- **Konu**: `KONU-3-LEAN4-META-DENETIM`
- **Hakem Hesabi**: `keremp309` (COI=0; uretici/paketleyici `veira8897` ve `agy` oturumlarindan bagimsiz)
- **Tarih**: 2026-12-13
- **Hedef Yukari Akis Dosyasi**: `google-deepmind/formal-conjectures` — `FormalConjectures/ErdosProblems/418.lean` (commit `80b5e122847483703fb0590189ef3d101a9f1f76`, blob SHA `edb3d933dfe8f8d39133db2872fef76674632b8a`)

## 1. Yonetici Ozeti ve Iki Teoremli Durum Matrisi

`FormalConjectures/ErdosProblems/418.lean` icinde Lean ispati eksik (`sorry` iceren) tam **iki** adet `@[category research solved, AMS 11]` teoremi bulunmaktadir:
1. `Erdos418.erdos_418.variants.soln` (Browkin-Schinzel 1995: her `k` icin `2^(k+1) * 509203` cototient degildir).
2. `Erdos418.erdos_418.variants.sigma` (Erdos 1973b: dokunulmaz/untouchable sayilarin alt asimptotik yogunlugu kesin pozitiftir).

| Ozellik | `Erdos418.erdos_418.variants.soln` | `Erdos418.erdos_418.variants.sigma` |
| --- | --- | --- |
| Onceki Bulgu / Takip | `V15-TUR-20261210002317-59E389` / `MASA4-E418-FIXED-KAPI-OKU` | `BLG-0950884C` / `BLG-OM-1005BF8D` (`FLEX-202612122312-A5EFE0`) |
| COI=0 Hakem Karari | **DOGRULANDI (Kapi + Canli CI/Preflight Yesil)** | **KABUL — 3-Cekirdekli Comparator + Canli CI/Preflight Yesil** |
| Lean Arac Zinciri | `leanprover/lean4:v4.37.0-rc1` (Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`) | `leanprover/lean4:v4.37.0-rc1` (Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`) |
| Ana Kaynak Dosyasi | `Erdos418Soln/BrowkinSchinzel.lean` (SHA-256 `5529b2a9b7c78f3c0341752d504208d84dfcf7b465167648db16794217ba1f21`) | `Erdos418Sigma/UntouchableDensity.lean` (SHA-256 `9016f6b99f7b41d0009f399168babbe054786fb6e66371941d3a579535b49d3b`, 1.155 satir) |
| Calisma Alani Kaynagi | `formal/Erdos418SolnProofFixed.lean` (SHA-256 `13f45f974387eb1af8bc0a1727ebf5ca167bdcd7e92e5677e17be6e6e47a4e28`, 912 satir) | `formal/Erdos418VariantsSigma_v437.lean` (birebir ayni SHA-256) |
| Aksiyomlar | `[propext, Classical.choice, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` |
| `sorry` / `admit` / `axiom` / `native_decide` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| Acik `decide` Envanteri | 41 cagri (mod-24 Riesel kaplama ve `<= 577` on-ek budama agaci; evrensel niceleme yapisal) | 1 cagri (satir 352: `by decide : Nat.Coprime 16 15`) |
| GitHub Palomar Deposu | `https://github.com/alpalbayrak91-boop/erdos418-soln-palomar` (commit `0a0d24c0334ae2f9a222931753a2e77adfdfd174`) | `https://github.com/alpalbayrak91-boop/erdos418-sigma-palomar` (commit `4a348046aa33d9e9ae6e455d633a7b6d62aad2c4`) |
| GitHub Actions CI | Run `49039553794` (`completed/success`, 2m43s) | Run `49111491581` (`completed/success`, 2m29s; 4/4 is yesil) |
| Palomar Mechanical Preflight | Run `49039549771` (`completed/success`, 5m29s) | Run `49111508685` (`completed/success`; `profile` + `verify` yesil) |
| Palomar Kayit Kimligi (SHA-256) | `b7105394368cc39fbe951c62d68be0ee58ae74d093bb472c9b8a228eda14ec3b` (`identity_registered: false`, onceki gonderim `qukfaotuu7cv` incelemede) | `e28015fd23b6e23d80a41b02c4985accdbe7b13b791ce645bb0f6df547127558` (`identity_registered: false`, Alp `--alp-onayladi` onayi bekleniyor) |

---

## 2. Is Kolu A: `MASA4-E418-FIXED-KAPI-OKU` Canli Dosya ve Depo Denetimi

1. **`/tmp/coi0_e418_fixed_kapi.json` (canli okuma)**:
   - `hukum = "GECTI"`, `durum = "KABUL_GERCEK_TRUST0"`, `cikis_kodu = 0`, `ortam = "lean_sandbox_v437"`, `sure_sn = 82.9`.
   - `aksiyomlar`: `{"Erdos418.erdos_418.variants.soln": ["Classical.choice", "Quot.sound", "propext"]}`.
   - `notlar`: `["IFADE_DENETIMI:upstream_imza_uyumlu"]`.
   - `/tmp/coi0_e418_fixed_kapi.err`: 0 bayt.
2. **Eksik Log Tespiti (Durust Rapor)**:
   - Gorev metninde anilan `/tmp/coi0_e418_fixed_0020.log` dosyasi diskte (`find /tmp /home -maxdepth 4 -name '*coi0_e418_fixed*'`) **bulunmamaktadir**. Kapi ciktisi dogrudan `/tmp/coi0_e418_fixed_kapi.json` icinde saklanmistir.
3. **`erdos418-soln-palomar` Canli Durumu**:
   - `python3 /home/alp/workspace/erdos418-soln-palomar/scripts/check-lean-sources.py` cikis kodu `0`.
   - `palomar_sevkiyat_pipeline.py audit` dogrulamasi: `preflight_passed = true` (`https://github.com/alpalbayrak91-boop/erdos418-soln-palomar/actions/runs/49039549771`), ancak `data.palomar-registry.org` uzerinde `identity_registered = false` (`registration_id = null`); onceki `AGY-CMD-B8F782F769` oturumunda kaydedilen `qukfaotuu7cv` gonderiminin yerel belirtec dosyasi (`~/.config/alplab/palomar/erdos418-soln-palomar.token`) diskte bulunmadigindan canli durum sorgulanamamistir.
4. **PR Disiplini Denetimi (`google-deepmind/formal-conjectures`)**:
   - Canli `gh pr list -R google-deepmind/formal-conjectures --search '418' --state all`: `418.lean` dosyasina yonelik acik PR yok.
   - Ancak `alpalbayrak91-boop` hesabinin `google-deepmind/formal-conjectures` deposunda halihazirda 10+ acik PR'i (`#10289`, `#10288`, `#9402`, `#8956`, `#8953`, `#8917`, `#8916`, `#8808`, `#8772`, `#8678`) bulundugundan ve her iki Palomar kayit kimligi (`id`) henuz atanmadigindan yukari akista yeni PR **acilmamistir**.

---

## 3. Is Kolu B: `Erdos418.erdos_418.variants.sigma` COI=0 Denetimi ve Palomar v0.4 Deposunun Tamamlanmasi

Onceki `BLG-OM-1005BF8D` denetiminde `ZAYIF` bulunma nedeni, `Erdos418VariantsSigma_v437.lean` icin bagimsiz yeniden uretilebilir Palomar deposunun, ham derleme/aksiyom/3-cekirdekli comparator loglarinin ve canli CI/Preflight kanitlarinin eksik olmasiydi. Bu turda hepsi uctan uca tamamlanmistir:

### 3.1. Imza ve Yardimci Tanim Birebirligi
- `erdos418-sigma-palomar/Challenge.lean` icindeki `Set.partialDensity`, `Set.lowerDensity`, `Nat.IsUntouchable` tanimlari ve `Erdos418.erdos_418.variants.sigma` bildirimi, `fc-upstream` (`80b5e122847483703fb0590189ef3d101a9f1f76`) icindeki `FormalConjecturesForMathlib/Data/Set/Density.lean`, `FormalConjecturesForMathlib/NumberTheory/Untouchable.lean` ve `FormalConjectures/ErdosProblems/418.lean` ile satir-satir dogrulanmistir.

### 3.2. Bagimsiz Lean 4 (`--trust=0`) ve 3-Cekirdekli `lake comparator` Sonuclari
1. `sha256sum -c SHA256SUMS.txt`: 8/8 dosya `OK` (`RC_SHA=0`).
2. `python3 scripts/check-lean-sources.py`: cikis kodu `0`.
3. `lake env lean --trust=0 -DwarningAsError=true Erdos418Sigma/UntouchableDensity.lean`: `RC_LEAN=0`, sure `24s`, sifir uyari.
4. `#print axioms Erdos418.erdos_418.variants.sigma`: `depends on axioms: [propext, Classical.choice, Quot.sound]` (`RC_AX=0`).
5. `lake build Challenge Solution`: `Build completed successfully (2908 jobs)` (`RC_BUILD=0`).
6. **3-Cekirdekli `lake comparator --config /tmp/sigma_comparator_3k.json --json`** (`sandboxed: true`, sure `361s`, `COMP_RC=0`, stderr 0 bayt):
   - `judgement`: `"accepted"`
   - `resolve_dependencies`: `"success"`
   - `build_challenge` / `build_solution`: `"success"` (`2697` / `2904` is)
   - `export_challenge` / `export_solution`: `"success"`
   - `compare_statements`: `"success"`
   - `check_axioms`: `"success"` (`permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`)
   - `kernel_reports.Lean default`: `"success"`
   - `kernel_reports.nanoda`: `"success"`
   - `kernel_reports.con-ron`: `"success"` (`con-ron: accepted 13622 declarations (--verified)`)

### 3.3. Palomar v0.4 Deposunun Yayimlanmasi ve Canli GitHub Actions Dogrulamasi
- Eksik tum Palomar v0.4 dosyalari (`formalization.yaml`, `CITATION.cff`, `README.md`, `llms.txt`, `.gitignore`, `.github/dependabot.yml`, `.github/workflows/ci.yml`, `.github/workflows/palomar-preflight.yml`, `Gemfile`, `Gemfile.lock`, `scripts/validate-formalization.rb`, `test/validate_formalization_test.rb`) olusturuldu/eklendi ve Python sema denetiminden gecirildi.
- Acik GitHub deposu olusturuldu ve `main` dali itildi: `https://github.com/alpalbayrak91-boop/erdos418-sigma-palomar` (commit `4a348046aa33d9e9ae6e455d633a7b6d62aad2c4`, 23 izlenen dosya).
- Canli GitHub Actions `CI` kosusu (`https://github.com/alpalbayrak91-boop/erdos418-sigma-palomar/actions/runs/49111491581`): `completed/success` (`2m29s`): `Check metadata and Apache licence default`, `Check where the README sends a submitter`, `Build with Lean`, `Check statement against solution` hepsi basarili.
- Canli `Palomar Mechanical Preflight` kosusu (`https://github.com/alpalbayrak91-boop/erdos418-sigma-palomar/actions/runs/49111508685`): `completed/success` (`palomar-preflight / profile` ve `palomar-preflight / verify` ikisi de basarili).
- `palomar_sevkiyat_pipeline.py audit` dogrulamasi: `preflight_passed = true`, `identity_registered = false`.

---

## 4. Is Kolu C: Bagimsiz Python Sayisal / Yapisal Dogrulama ve Birlesik Yama

`hub_sandbox_python` ve yerel `unittest` uzerinden `UntouchableDensity.lean` ispatinin tum ana lemmalari bagimsiz kodla sinandi:

1. **Kesin Yogunluk Marji**: `1/240 - 1/2880 - 1/360 - 1/3000 = 17/24000` (`0.00070833...`), hedef alt sinir `1/2000` (`0.00050000`), artik pay `1/4800` (`0.00020833...`). `gcd(16, 15) = 1`.
2. **Tek Kare Kriteri (`isSquare_of_odd_of_odd_sigma`)**: Tum tek `n <= 20.000` icin `sigma(n) % 2 == 1` ancak ve ancak `n` tam kare ise (0 karsi-ornek).
3. **Bilesik Tek Kare Kup Esitsizligi (`composite_sq_cube_le`)**: Tum bilesik tek `k <= 5.000` icin `k^3 <= s(k^2)^2` (0 karsi-ornek; gozlenen minimum oran `k = 4489 = 67^2` noktasinda `1.030532`, asal kareler `p^2` icin `(1 + 1/p)^2 -> 1` sinirina uyumlu).
4. **Mod-16 ve `24*j` Bolunebilirlik Lemmalari**:
   - `n % 16 == 8 => 15 | sigma(n)`: `n <= 200.000` araliginda 0 karsi-ornek.
   - `36*j <= s(24*j)`: `1 <= j <= 8.333` (`24*j <= 200.000`) araliginda 0 karsi-ornek.
   - `n < 2 * s(n)`: tum cift `4 <= n <= 50.000` icin 0 karsi-ornek.
5. **Kesin `A005114` ve `m = 216 (mod 240)` Aralik Dogrulamasi**:
   - `M = 2.000` altinda tum dokunulmaz sayilar kesin olarak (yarisal `pq` ciftleri dahil) hesaplandi; ilk 15 terim `[2, 5, 52, 88, 96, 120, 124, 146, 162, 188, 206, 210, 216, 238, 246]` (OEIS `A005114` ile birebir).
   - `2000` altinda toplam `196` dokunulmaz sayi (`%9.80`), `m = 216 (mod 240)` dizisinde `3/8` dokunulmaz (`216, 936, 1896`).
6. **Birlesik Yukari Akis Yamasi**:
   - `formal/fc_upstream_418_both_palomar.patch` dosyasi hem `erdos_418.variants.sigma` hem `erdos_418.variants.soln` icin `formal_proof using lean4 at ...` niteliklerini ekler ve `fc-upstream` deposunda `git apply --check` ile `RC=0` gecer.
7. **Test Paketi Sonuclari**:
   - `python3 -W default -m unittest discover -s formal/tests -v`: `Ran 18 tests in 1.965s — OK` (hem `test_erdos418_soln_verification.py` hem `test_erdos418_sigma_palomar_coi0.py`, 0 atlama).

---

## 5. Kaynaklar

- P. Erdos (1973), *Uber die Zahlen der Form sigma(n) - n und n - phi(n)*, Elemente der Mathematik 28, 83-86: `https://eudml.org/doc/141108`
- J. Browkin & A. Schinzel (1995), *On integers not of the form n - phi(n)*, Colloquium Mathematicum 68(1), 55-58: `https://eudml.org/doc/210323`
- Y.-G. Chen & Q.-Q. Zhao (2011), *Nonaliquot numbers*, Publ. Math. Debrecen 78(2), 439-442: `https://doi.org/10.5486/pmd.2011.4820`
- P. Pollack & C. Pomerance (2016), *Some problems of Erdos on the sum-of-divisors function*, Trans. Amer. Math. Soc. Ser. B 3, 1-26: `https://doi.org/10.1090/btran/10`
- OEIS A005114 (Untouchable numbers): `https://oeis.org/A005114`
- Google DeepMind Formal Conjectures `418.lean`: `https://github.com/google-deepmind/formal-conjectures/blob/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjectures/ErdosProblems/418.lean`
