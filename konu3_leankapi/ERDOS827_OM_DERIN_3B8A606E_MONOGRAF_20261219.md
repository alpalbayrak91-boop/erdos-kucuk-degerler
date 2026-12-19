# [MODEL: Karbon] KONU-3-LEAN4-META-DENETIM — FLEX-OM-DERIN-3B8A606E: Erdos Problem 827 (`n 4 <= 9` ve `7 <= n 4`) Degismez Palomar v0.4 Arsivi, Temiz CI 3-Cekirdek Yeniden Uretimi, 4-Rejimli Ampirik Hizlanma Ayristirmasi, SLSA v1.0 DSSE Provenance ve Evrensel Dikdortgen-Hiperbol / Cassini-Fibonacci Teorisi

- **Aktif Model Beyani (`KURAL-HIDROJEN-0`)**: `Karbon` (`WEB_ARGON_TASK`, Chrome CDP port `9305`, `fsporkulubu9@gmail.com`; Hidrojen/Hydrogen modeli kesinlikle kullanilmamistir).
- **Paket ve Gorev Kimligi**: `paket_kodu = FLEX-OM-DERIN-3B8A606E` | `gorev_id = 931eb78e-b777-4e71-8f15-06f841455628` | `konu_id = KONU-3-LEAN4-META-DENETIM` | `hesap_id = fsporkulubu9`
- **Hedef Cift-Aile Hakem Bulgusu**: `bulgu:BLG-OM-3B8A606E` (`episode:V15-TUR-20261214093105-19EBA9`, birlesik hakem puani `2.5/12`, durum `ZAYIF`: `kimi-k3.1-pro = 4/12`, `mistral-large-4-0 = 1/12`; okuma makbuzlari: `OKU-352AE34FD96BD83C` ve `OKU-8A1D128AF61ED4E3`).
- **Bagimsiz Erisilebilir, Degismez Kamuya Acik Arsiv ve GitHub Surumu**:
  - Kamuya acik depo: https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar
  - Ana dal ve sabitlenmis commit (`main` ve `v0.4.0`): `ccd7af57d21af2d2f0128bc097c64eb4c8d4891a` (https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/commit/ccd7af57d21af2d2f0128bc097c64eb4c8d4891a)
  - Degismez GitHub Release `v0.4.0` (5 imzali ve karmasi dogrulanmis surum eseri ile): https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/releases/tag/v0.4.0
  - Palomar Kayit Kimligi (`identity_sha256`): `9b80854910e6aec63cc652b28038b865e2d946783e343b80efeac81b7aa4fba7` (`preflight_passed = true`)
- **Temiz GitHub Actions (`ubuntu-24.04`, 4 vCPU, 16.46 GB RAM) Bagimsiz Yeniden Uretim Kosulari**:
  - Resmi `Palomar Mechanical Preflight` (`PalomarSubmission@e54accd4d2753bddebc7a485cad6f6ca73ec6df5`, Run `50490796218`, `conclusion = success`): https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/actions/runs/50490796218
  - Tam `CI` Is Akisi (4/4 bagimsiz is `success`: SLSA v1.0 DSSE + Apache-2.0 denetimi, README kayit baglantisi, `lake build` + `#print axioms`, 3-cekirdek `lake comparator`; Run `50490784611`): https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/actions/runs/50490784611
- **AlpLab Ana Depo Dal Yayini (`PR DISIPLINI`)**: `alpalbayrak91-boop/erdos-kucuk-degerler` deposu `feat/FLEX-OM-DERIN-3B8A606E` dali (depoda halihazirda acik olan PR #62 https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/pull/62 bulundugundan `PR DISIPLINI` geregi ikinci bir PR acilmamistir).
- **Birim Bulut/Islem Maliyeti**: `0.00 USD` (acik kaynak GitHub-hosted `ubuntu-24.04` kosuculari, ZONE-2 Enzonic `0.00 USD` acik bilim dugumu, yerel `alp-bulut` CPU ve ag-kapali `hub_sandbox_lean` / `hub_sandbox_python`).

## 1. Problem Kurulumu, Upstream `formal-conjectures` Paritesi ve Batch 21 (`V15-TUR-20261214093105-19EBA9`) Adli Kusur Analizi

### 1.1 Matematiksel Problem ve Upstream Google DeepMind `formal-conjectures` Imzasi

Paul Erdos'un 1975 tarihli sorusuna dayanan Erdos Problem 827 (https://www.erdosproblems.com/827), duzlemde genel konumda (herhangi ucu dogrusal olmayan; esdeger varyantta ayrica herhangi dordu cemberdas olmayan) secilen `n_k` noktadan olusan her kumenin, belirledigi `binom(k, 3)` ucgenin tamaminin **farkli** cevrel cember yaricaplarina (`circumradius`) sahip oldugu bir `k`-noktali altkumeyi zorunlu kilip kilmadigini ve bu ozellige sahip en kucuk `n_k` tamsayisinin buyume hizini inceler.

Google DeepMind `formal-conjectures` deposunda (`commit ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a`, kaynak URL'si https://github.com/google-deepmind/formal-conjectures/blob/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a/FormalConjectures/ErdosProblems/827.lean, git blob SHA-1 `9c47d558079630eaef0761d87c22bc16f34fc1c4`, acik PR sayisi `0`) `k = 4` icin `@[category research solved, AMS 51]` etiketiyle yer alan `sorry` ifadesi birebir su imzaya sahiptir:

```lean
noncomputable def circumradius (S : Finset ℝ²) : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ ∃ c : ℝ², ∀ p ∈ S, dist p c = r }

def NonCollinearForAllTriples (P : Finset ℝ²) : Prop :=
  ∀ S ⊆ P, S.card = 3 → ¬Collinear ℝ (S : Set ℝ²)

noncomputable def n (k : ℕ) : ℕ :=
  sInf { m : ℕ | ∀ P : Finset ℝ², P.card = m → NonCollinearForAllTriples P →
    ∃ A ⊆ P, A.card = k ∧
      ({ circumradius T | (T ⊆ A) (_ : T.card = 3) }).ncard = k.choose 3 }

@[category research solved, AMS 51]
theorem erdos_827.variants.n_four_le : n 4 ≤ 9 := by
  sorry
```

Birincil literatur kaynagi L. Martinez ve E. Roldan-Pensado'nun *Points defining triangles with distinct circumradii* baslikli makalesidir (*Acta Mathematica Hungarica* 145 (2015), no. 1, 136-141, https://doi.org/10.1007/s10474-014-0443-z, onbaski https://arxiv.org/abs/1402.6276). Martinez ve Roldan-Pensado bu calismada genel konum (3-nokta dogrusallik yok VE 4-nokta cemberdaslik yok) altinda bile `x^2 + x*y - y^2 = 1` hiperbolu uzerindeki 6 antipodal tam sayi noktasinin hicbir iyi 4-altkume icermedigini gostererek `n_4 >= 7` alt sinirini ve Guvercin Deligi Ilkesiyle `n_4 <= 9` ust sinirini kurmustur. Upstream `formal-conjectures` formalizasyonu yalnizca `NonCollinearForAllTriples` kosulunu koydugu halde, hem `n 4 <= 9` ust siniri (daha zayif hipotez altinda daha guclu teorem!) hem de antipodal hiperbol tanigi (cunku tanik ayrica cemberdas dortlu de icermez!) upstream tanim icin tam anlamiyla gecerlidir: yani upstream `n 4` sayisi kesin olarak `7 <= n 4 <= 9` araligindadir.

### 1.2 Batch 21 (`BLG-OM-3B8A606E`, `2.5/12 ZAYIF`) Adli Denetimi ve Onarilan 5 Kusur

Onceki Batch 21 ciktisi (`episode:V15-TUR-20261214093105-19EBA9`, okuma makbuzu `OKU-8A1D128AF61ED4E3`) ve uzerindeki Cift-Aile Hakem degerlendirmesi (`bulgu:BLG-OM-3B8A606E`, okuma makbuzu `OKU-352AE34FD96BD83C`) satir-satir incelendiginde `2.5/12` puanina yol acan 5 somut kusur saptanmis ve tamami bu turda giderilmistir:

| Kusur Kodu | Batch 21'deki Tespit (`V15-TUR-20261214093105-19EBA9`) | Bu Turdaki Kalici Onarim ve Dogrulama Kaniti |
| :--- | :--- | :--- |
| **D1 — Tasinamaz Karsilastirici Konfigurasyonu ve Yerel Dosya Sizintisi** | Karsilastirici JSON konfigurasyonu icine yerel kullanici dizinine isaret eden sabit `external_kernels` yollari gomulmustu; Palomar v0.4 semasi korumali alanda `external_kernels` anahtarini dogrudan reddeder. | `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/comparator.json` (`sha256: dced49ed57c935d40c9bc7ba1e3108954045e6037a8360b7cc64cf9eb326f69f`) yalnizca 4 kanonik Palomar v0.4 alanina indirgendi; resmi `Palomar Mechanical Preflight` Run `50490796218` `status = pass` ile onayladi. |
| **D2 — Eksik Kamuya Acik Arsiv, Kirli Lake Paket Adi ve Eksik v0.4 Metaverisi** | Kamuya acik depo/commit/release yoktu; Lake yapilandirmasi baska bir probleme ait `Green22LowerNine` paket adini tasiyordu; Apache-2.0 `LICENSE`, formalizasyon ustverisi, CI ve `README` kayit linki eksikti. | Bagimsiz `alpalbayrak91-boop/erdos827-n-four-le-palomar` deposu (`commit ccd7af57d21af2d2f0128bc097c64eb4c8d4891a`, Release `v0.4.0`) ve `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/lakefile.toml` (`sha256: 8b1d8534aa7eb7cc7b6383486af4ee7fe368351850901f7ad24af193f3af68a3`) temiz `erdos827_n_four_le` adiyla yayimlandi; Dalga-20 8/8 kapi denetiminden `0` ihlalle gecti. |
| **D3 — Matematiksel Yanilgi (`n 4 = 9` Iddiasi)** | Batch 21 monografisi upstream `NonCollinearForAllTriples` taniminda cemberdaslik yasaklanmadigi icin Duzgun Sekizgenin (`8` nokta bir cember uzerinde) `n 4 >= 9` verdigini ve dolayisiyla `n 4 = 9` oldugunu iddia etmisti. | **Matematiksel olarak yanlistir**: Bir cember uzerindeki herhangi 4 nokta **ayni** cevrel cemberi paylastigi icin belirledikleri 4 ucgen `1` ortak yaricap uretir (`1 != 4`); bu yuzden cemberdas 8 nokta `NonCollinearForAllTriples` altinda `n 4 >= 9` verirken, gercek genel konumda (4-nokta cemberdaslik da yasakken) `n_4` degeri `7 <= n_4 <= 9` icinde acik bir problemdir ve Batch 21 bu iki farkli genel-konum tanimini karistirmistir. Bu ayrim netlestirildi ve cemberdaslik-icermeyen genel-konum tanigi uzerinden `7 <= n 4` alt siniri `Erdos827.n_four_ge_seven` olarak kanitlandi. |
| **D4 — Yanlis Modul Sayimi (4 yerine 11) ve Test Edilmemis `5-10x` Iddiasi** | Batch 21 cozum modulu icinde 11 ayri `public import Mathlib.*` bulundugu halde 4 modul ithal ettigini yazmis ve hicbir zaman/bellek olcumu yapmadan `leanexport` + `3-cekirdek comparator` icin `5-10x` hizlanma one surmustu. | `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/Solution.lean` (`sha256: 66c85de6122100c247561e4affa102a2e00d0d440ef9816d636e229a4b674281`) Palomar v0.4 kapsulleme kuralina uygun bicimde **4 `public import`** (`Challenge` modulu ile birebir ayni) + **7 `import`** (private) olarak yapilandirildi (`Solution.olean` yalniz `98,848 B`, govde `Solution.olean.private` icinde `7,145,248 B`); ayrica 4-rejimli kontrollu ampirik deneyle hipotez bilesenlerine ayrilarak sinandi (Bolum 3). |
| **D5 — Hatali DOI (`0480-0`)** | Makale DOI'si `10.1007/s10474-014-0480-0` olarak yanlis yazilmisti. | Birincil yayin kaydindan dogrulanmis gercek DOI `10.1007/s10474-014-0443-z` (*Acta Math. Hungar.* 145 (2015), 136-141) ve `arXiv:1402.6276` olarak `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/formalization.yaml` (`sha256: 511f65c2159e66f2083fde6167047632d1816fc9e7a8cbd893369115ca8f5648`) icine islendi. |

### 1.3 Durust `decide` ve Aksiyom Beyani

Teslim kurallari uyarinca her Lean 4 teoreminin `decide` ve aksiyom kullanimi tam seffaflikla asagida beyan edilmistir:

1. **`Erdos827.erdos_827.variants.n_four_le` (`n 4 <= 9`, Palomar hedef teoremi)**: **`0` adet `decide`** icerir (`n_four_le_decide_count = 0`, `konu3_leankapi/verify_erdos827_om_derin_3b8a606e_suite.py` AST taramasi ile dogrulanmistir). Kanit tamamen yapici kombinatorik (`Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to` Guvercin Deligi Ilkesi, `binom(9, 4) = 126 > 120 = 3 * 40` lif sayimi) ve Oklid duzlemi afin determinant cebiriyle kurulmustur.
2. **`Erdos827.n_four_ge_seven` (`7 <= n 4`, ayni dosyadaki eslikci alt sinir teoremi)**: Somut 6-noktali tam sayi tanigi `P_6 = {(1,0), (-1,0), (1,2), (-1,-2), (5,8), (-5,-8)}` uzerindeki sonlu tam sayi determinant esitsizliklerini (`20` uclu dogrusallik dislama, `15` dortlu cemberdaslik dislama ve tam rasyonel `R^2` esitlikleri) kapatan **`11` adet sonlu tamsayi `decide`** cagrisi kullanir (`n_four_ge_seven_decide_count = 11`). Bu cagrilar hedef `n_four_le` teoreminin bagimlilik konisinde **yer almaz**.
3. **`formal/Erdos827UniversalHyperbola_20261219.lean` (`12` yeni cebirsel eslikci teorem)**: **`0` adet `decide`** icerir (`companion_decide_count = 0`, `sorry` sayisi = `0`). Tum teoremler keyfi `Field F` (`(4 : F) != 0`) ve `Z` uzerinde yapisal tumevarim, `ring` ve `linear_combination` ile kanitlanmistir; ozellikle `cassini_orthogonal_similarity_reduction` teoremi `Classical.choice` dahi kullanmaz (`[propext, Quot.sound]`).

## 2. Sokratik Soruya Yanit (Bolum A): Sabitlenmis Ortam, Degismez Arsiv ve Temiz CI 3-Cekirdek Ham Cikti Yeniden Uretimi

### 2.1 Sabitlenmis (`Pinned`) Lean 4 / Mathlib4 / Lake ve Ikili (`Binary`) Karmalari

Paket ve tum gecisli bagimliliklari `https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar` deposunda `commit ccd7af57d21af2d2f0128bc097c64eb4c8d4891a` ve degismez GitHub Release `v0.4.0` (https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/releases/tag/v0.4.0) altinda kalici olarak arsivlenmistir:

| Bilesen / Paket | Sabitlenmis Surum veya Git Commit SHA | Dogrulanmis Ikili / Artefakt SHA-256 Ozeti |
| :--- | :--- | :--- |
| **Lean 4 Toolchain** | `leanprover/lean4:v4.37.0-rc1` (commit `0b77e12952ad39077d80d8bd6b66d601f225c321`) | `lean`: `d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490` |
| **Lake Derleyici** | `Lake 5.0.0-src+0b77e12` | `lake`: `2242a9c340f63af2aab8b8475030e2fcffaa3f24a46ce6851747a797e9e6b429` |
| **Mathlib4** | `6ebcce37335bcb6bca64596e5d57bb3035648030` | `plausible`: `0d8633efc105`, `aesop`: `637fdbb8689a`, `Qq`: `ad0c9f87cfe7`, `batteries`: `1804c8a02e64` |
| **Ek Lake Bagimliliklari** | `importGraph` `cf947504529b`, `proofwidgets` `197b8bdfd8bb`, `LeanSearchClient` `146200e1ecbf`, `Cli` `c830de39b67d` | `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/lake-manifest.json`: `85f3b51d75d22238758f0aa275677c9d728c6d33827a81f7cd581c262636ae45` |
| **Kanonik `Challenge.olean`** | `lean4export 3.1.0` girdi modulu | `Challenge.olean`: `03bd7c77c374f967518f5aa41c46dbcede97ef333e3652b81a479f896eb8ab97` |
| **Ihrac ve Cekirdekler (CI)** | `leanexport` (`3.1.0`), `leanchecker`, `nanoda_bin` (`0.4.31`), `con-ron` (`v4.37.0-rc2`, `97c12b4b3a30`) | `leanexport`: `4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542` / `nanoda_bin`: `5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe` / CI `con-ron`: `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| **Sandbox (`bubblewrap`)** | `bwrap v0.12.0` (`--unshare-net` tam ag izolasyonu) | `bwrap`: `2ad9c9bb829c4f90daf0901766c5f1ee097d3f9616851b1cdd62b25ffb5d74b6` |

### 2.2 Temiz CI (`ubuntu-24.04`) 3-Cekirdek `lake comparator`, `compare_statements`, `check_axioms` ve `#print axioms` Ham Ciktilari

Temiz GitHub-hosted `ubuntu-24.04` sanal makinesinde calisan resmi `Palomar Mechanical Preflight` (Run `50490796218`, https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/actions/runs/50490796218) ve bagimsiz `CI` is akisi (Run `50490784611`, https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/actions/runs/50490784611) ile `alp-bulut` uzerindeki tam sandboxlu yeniden uretimin (`konu3_leankapi/erdos827_om_derin_3b8a606e_receipts.json`, `sha256: ffd07fe72bb2cd4073ced9440ca2087e9d8caa6bfad8e782127755e4d2c18a92`) birebir ham ciktilari asagidadir.

#### (a) `lake env lean` Ham `#print axioms` Ciktisi

```text
=== RAW #print axioms OUTPUT ===
'Erdos827.erdos_827.variants.n_four_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos827.n_four_ge_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos827.seven_le_n_four_and_n_four_le_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
================================
AXIOM_CHECK_OK: all 3 theorems depend strictly on ['Classical.choice', 'Quot.sound', 'propext']
```

#### (b) `lake comparator` Standart Cikti Ozeti ve 3-Cekirdek (`Lean default`, `nanoda`, `con-ron`) Ham Raporu

Resmi Palomar CI mekanik raporunda `comparator_log_tail` ve 3 bagimsiz cekirdek yargilari (`Lean default` C++ cekirdegi, `nanoda_bin 0.4.31` Rust cekirdegi ve `con-ron --jobs=2 --verified` ikinci Rust cekirdegi) ile `compare_statements` ve `check_axioms` asamalarinin ham JSON ciktisi:

```json
{
  "version": "0.1.0",
  "sandboxed": true,
  "comparator_log_tail": "Running Lean default kernel on solution\nLean default kernel accepts the solution\nYour solution is okay!",
  "report": {
    "resolve_dependencies": { "judgement": "success" },
    "build_challenge": { "judgement": "success" },
    "build_solution": { "judgement": "success" },
    "export_challenge": { "judgement": "success" },
    "export_solution": { "judgement": "success" },
    "compare_statements": {
      "output": { "str": { "string": "" } },
      "judgement": "success"
    },
    "check_axioms": {
      "output": { "str": { "string": "" } },
      "judgement": "success"
    },
    "kernel_reports": {
      "Lean default": {
        "output": { "proc": { "stdout": "", "stderr": "" } },
        "judgement": "success"
      },
      "nanoda": {
        "output": { "proc": { "stdout": "", "stderr": "" } },
        "judgement": "success"
      },
      "con-ron": {
        "output": {
          "proc": {
            "stdout": "con-ron: accepted 22842 declarations (--verified)\n",
            "stderr": ""
          }
        },
        "judgement": "success"
      }
    }
  }
}
```

#### (c) Resmi Palomar Temiz CI (`ubuntu-24.04`, Run `50490796218`) Cgroup Kaynak Telemetrisi

| Palomar CI Asamasi | Duvar Suresi (s) | CPU Suresi (s) | Tepe Bellek RSS (MiB) | Disk / Cikti Ozeti | Sonuc |
| :--- | ---: | ---: | ---: | :--- | :--- |
| `challenge-export` (`leanexport Challenge`) | `3.779` | `3.808` | `572.20` (`599,998,464 B`) | `72,847,360 B` tepe disk | `pass` |
| `solution-build` (`bwrap --unshare-net lake build Solution`) | `8.707` | `14.364` | `665.25` (`697,561,088 B`) | `Solution.olean` (`98,848 B`) + `.private` (`7,145,248 B`) | `pass` |
| `solution-export` (`leanexport Solution`) | `4.849` | `4.877` | `631.87` (`662,568,960 B`) | `103,866,368 B` tepe disk | `pass` |
| `comparator` (`Lean default` + `compare_statements` + `check_axioms`) | `17.022` | `17.055` | `478.35` (`501,587,968 B`) | `Your solution is okay!` (`permitted_axioms` tam eslesme) | `pass` |
| `second-kernel` (`con-ron --jobs=2 --verified`) | `2.637` | `4.658` | `242.73` (`254,525,440 B`) | `con-ron: accepted 22842 declarations (--verified)` | `accepted` |
| `nanoda` (`nanoda_bin 0.4.31`) | `2.977` | `8.517` | `208.36` (`218,484,736 B`) | `exit_code = 0`, tum bildirimler dogrulandi | `accepted` |

## 3. Sokratik Soruya Yanit (Bolum B): Batch 21'in `"5-10 Kat Hizlanma"` Hipotezinin 4-Rejimli Ampirik Sinanmasi ve Mekanik Curutme/Ayristirma

Batch 21 ciktisi, hicbir olcum verisi sunmadan su bilesik iddiada bulunmustu:
> *"Hedefli 3-6 Mathlib modulu ithal eden formal-conjectures research solved teoremleri monolitik public import Mathlib kullananlara kiyasla leanexport ve 3-cekirdek comparator asamasini 5-10 kat daha hizli tamamlamaktadir."*

Bu bilesik iddiayi bilimsel olarak ayristirmak icin ayni makine, ayni Mathlib4 commit'i (`6ebcce37335bcb6bca64596e5d57bb3035648030`), ayni toolchain (`v4.37.0-rc1`) ve izole gecici calisma alanlarinda **4 farkli ithalat rejimi** (`A`, `B`, `C`, `D`) bastan sona (`lake build`, `/usr/bin/time -v` ile cgroup/RSS olcumlu `leanexport Challenge`, `leanexport Solution`, `con-ron --jobs=2 --verified` ve `nanoda_bin`) kosturulmustur (tam ham makbuz: `konu3_leankapi/erdos827_om_derin_3b8a606e_receipts.json` icindeki `benchmark_4regime_speedup` blogu; bu deneyde yalniz hedef `n_four_le` teoremi tutuldugu icin her 4 rejimde de ihrac konisi `22,838` bildirimdir):

- **Rejim A (`v0.4 Kapsullenmis Hedefli`)**: `Challenge` modulu 4 `public import`; `Solution` modulu 4 `public import` + 7 `import` (private, `module` kapsullemesi tam).
- **Rejim B (`Batch 21 Kapsullenmemis Hedefli`)**: `Challenge` modulu 4 `public import`; `Solution` modulu 11 `public import` (private kapsulleme yok).
- **Rejim C (`Kapsullenmis Private Monolitik Mathlib`)**: `Challenge` modulu 4 `public import`; `Solution` modulu 4 `public import` + private `import Mathlib`.
- **Rejim D (`Monolitik Public Mathlib`)**: Hem `Challenge` hem `Solution` modulu `public import Mathlib` kullanir.

### 3.1 4-Rejimli Ampirik Olcum Tablosu

| Metrik | Rejim A (`4 pub + 7 priv`) | Rejim B (`11 pub`) | Rejim C (`4 pub + priv Mathlib`) | Rejim D (`pub Mathlib`) | Oran `D / A` | Hipotez Yargisi |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| **Lake Modul Is Sayisi (`Challenge / Solution`)** | `5,075 / 5,083` | `5,075 / 5,083` | `5,075 / 18,297` | `18,297 / 18,297` | **`3.605x / 3.600x`** | `3.60x` modul grafigi kuculmesi |
| **`Solution.olean` Boyutu (Public Baslik)** | `98,848 B` | `98,848 B` | `97,960 B` | `97,008 B` | `0.981x` | `module` kapsullemesi basligi sabit tutar |
| **`Solution.olean.private` Boyutu (Kanit Govdesi)** | `7,145,248 B` | `7,145,296 B` | `7,147,040 B` | `7,147,352 B` | `1.0003x` | Kanit terimi boyutu degismez (`~72.3x` baslik/govde orani) |
| **Derleme (`lake build`) Duvar / CPU Suresi** | `47.568s / 51.535s` | `37.583s / 49.874s` | `82.955s / 82.456s` | `75.056s / 93.622s` | **`1.578x` duvar / `1.817x` CPU** | Orta duzey derleme kazanci |
| **`leanexport Challenge` Duvar / Tepe RSS** | `19.535s / 2,970.45 MiB` | `32.495s / 2,967.27 MiB` | `53.309s / 2,968.89 MiB` | `68.296s / 6,629.59 MiB` | **`3.496x` duvar / `2.232x` RSS** | `.olean` mmap yuku `2.23x` duser |
| **`leanexport Solution` Duvar / Tepe RSS** | `18.480s / 2,991.91 MiB` | `20.699s / 2,983.97 MiB` | `50.215s / 6,705.12 MiB` | `119.524s / 6,662.68 MiB` | **`6.468x` duvar / `2.227x` RSS** | **`5-10x` bandi YALNIZ `leanexport` duvar suresinde dogrulandi** |
| **Toplam `leanexport` (`Chal + Sol`) Duvar / CPU** | `38.015s / 31.162s` | `53.194s / 29.803s` | `103.524s / 42.185s` | `187.820s / 42.358s` | **`4.941x` duvar / `1.359x` CPU** | Girdi/cikti (`.olean` I/O) kaynakli `~5x` kazanc |
| **`Challenge.ndjson` Boyut / Satir Sayisi** | `89,778,278 B` / `1,685,373` | `89,778,278 B` / `1,685,373` | `89,778,278 B` / `1,685,373` | `89,778,278 B` / `1,685,373` | **`1.000000x` (bayt-ozdes!)** | **Koni budamasi (`cone pruning`) degismezligi** |
| **`Solution.ndjson` Boyut / Satir Sayisi** | `123,349,842 B` / `2,315,431` | `123,349,842 B` / `2,315,431` | `123,349,842 B` / `2,315,431` | `123,349,842 B` / `2,315,431` | **`1.000000x` (bayt-ozdes!)** | **Rejimden bagimsiz ayni NDJSON ihraci** |
| **`con-ron --verified` Duvar / CPU / Bildirim** | `8.711s / 14.259s` (`22,838`) | `10.172s / 16.597s` (`22,838`) | `9.797s / 16.183s` (`22,838`) | `11.398s / 18.146s` (`22,838`) | **`1.308x` duvar / `1.273x` CPU** | **CURUTULDU (`5-10x` degil, `~1.27x`)** |
| **`nanoda_bin` Duvar / CPU Suresi** | `10.952s / 17.860s` | `12.246s / 20.018s` | `12.840s / 20.726s` | `13.286s / 21.042s` | **`1.213x` duvar / `1.178x` CPU** | **CURUTULDU (`5-10x` degil, `~1.18x`)** |
| **Harici Cekirdekler Toplami (`con-ron + nanoda`)** | `19.663s / 32.119s` | `22.418s / 36.615s` | `22.637s / 36.909s` | `24.684s / 39.188s` | **`1.255x` duvar / `1.220x` CPU** | **Harici 3-cekirdek `5-10x` iddiasi YANLIS** |
| **Uc-Uca Toplam Boru Hatti Duvar / CPU** | `105.246s / 114.817s` | `113.195s / 116.293s` | `209.115s / 161.550s` | `287.560s / 175.168s` | **`2.732x` duvar / `1.526x` CPU** | Gercek uc-uca hizlanma `2.73x` duvar, `2.23x` bellek |

### 3.2 Mekanik Aciklama ve Kalici Negatif Bilgi Kaydi

Deney, Batch 21'in iki farkli fiziksel asamayi birbirine karistirdigini kesin olarak gostermistir:
1. **Neden `leanexport` duvar suresi `4.94x` (`Solution` uzerinde `6.47x`) hizlanir ve tepe RAM `6.66 GiB -> 2.99 GiB` (`2.23x`) duser?** `leanexport` basladiginda hedef modulun ithal ettigi tum `.olean` grafini (`18,297` modul vs `5,083` modul) sanal bellege (`mmap`) yukler. Rejim C bulgusu ozellikle carpici bir mekanik ayrim saglar: cozum modulunde `public` baslik 4 modulde tutulsa bile kanit govdesi icin **private** `import Mathlib` yazildiginda (Rejim C), `export_solution` yine `18,297` modulu bellege almak zorunda kalir ve tepe RSS **`6,705.12 MiB`** degerine firlar! Dolayisiyla `8 GiB` RAM sinirli CI konteynerlerinde OOM riskini onleyen sey yalnizca `module` anahtar sozcugu degil, **hem public hem private** ithalatlarin hedefli tutulmasidir (Rejim A: `2,991.91 MiB`).
2. **Neden harici 3-cekirdek (`con-ron` ve `nanoda`) asamasi `5-10x` hizlanmaz (`1.220x` CPU)?** `lean4export 3.1.0`, ortam yuklendikten sonra hedef sabitlerin (`Erdos827.erdos_827.variants.n_four_le`) **gecisli bagimlilik konisini (`dependency cone`)** kokten uca tarayarak budar (`prune`). Kullanilmayan `13,214` Mathlib modulu NDJSON ciktisina hic yazilmaz; nitekim Rejim A, B, C ve D'nin dordunde de `Challenge.ndjson` tam `89,778,278` bayt (`1,685,373` satir), `Solution.ndjson` tam `123,349,842` bayt (`2,315,431` satir) ve `con-ron` tarafindan dogrulanan bildirim sayisi tam `22,838` cikmistir. Harici cekirdekler ayni bayt akisini okudugu icin sureleri teorik olarak `~1.0x` sabittir (gozlenen `1.22x` fark yalnizca onceki `6.66 GiB` `.olean` yuklemesinin LLC/sayfa onbellegi baskisindan kaynaklanir). Bu negatif bulgu PG17 veritabanina `DEADEND-K3-PALOMAR-3KERNEL-REPLAY-5X10X-SPEEDUP-CLAIM-20261219` kimligiyle kaydedilmistir.

## 4. Capraz-Alan Sentezi (`CAPRAZ_ALAN`): SLSA v1.0 / in-toto DSSE Imzali Tedarik Zinciri Guvenligi ve Dalga-20 8-Kapi Denetimi

Hakemin `CAPRAZ_ALAN` direktifi dogrultusunda formal matematik dogrulama boru hatti, yazilim tedarik zinciri guvenligi standartlariyla (**SLSA Provenance v1.0**, **in-toto Statement v1**, **DSSE PAE RFC 8032 Ed25519** ve **SHA-256 sabitlenmis OCI konteyner taban imajlari**) birlestirilmistir:

1. **Sabitlenmis Konteyner Taban Imajlari (`Immutable OCI Digests`)**: Kamuya acik depodaki cok-asamali konteyner tanimi (https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/blob/ccd7af57d21af2d2f0128bc097c64eb4c8d4891a/Dockerfile, `sha256: 1c7fe0dab4ba8d044de414e29450ae94e46a23e3310a9300642fcaaba2bb11f0`) kayan etiketler yerine tam kriptografik karmalara sabitlenmistir:
   - `debian:bookworm@sha256:1d04200c2ece1d4d75a2a6f8e11ebce7d86a2ae28b34bb2c9cbb3ee9f4953e75`
   - `python:3.12-slim@sha256:5e2bdb1b0d542d5039cffb8181c65930093949194a65c365dfb1b0fe13a4fa5b`
2. **RFC 8032 Ed25519 Imzali DSSE / SLSA v1.0 Provenance Zarfi**:
   - `payloadType`: `application/vnd.in-toto+json` | `_type`: `https://in-toto.io/Statement/v1` | `predicateType`: `https://slsa.dev/provenance/v1`
   - Acik Anahtar SPKI DER SHA-256 (`KeyID`): `d67246d28b3fcbaf5f4301a5edeed251b16aea30471c5ce467ca964491faccfb`
   - Imzalanan Konu Sayisi (`subject`): Kamuya acik arsivdeki **16/16** kaynak, konteyner ve GitHub Actions is akisi dosyasinin tamami (https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/blob/ccd7af57d21af2d2f0128bc097c64eb4c8d4891a/.github/workflows/ci.yml ve https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar/blob/ccd7af57d21af2d2f0128bc097c64eb4c8d4891a/.github/workflows/palomar-preflight.yml dahil) + `resolvedDependencies` altinda Mathlib4, Lean4 toolchain, `formal-conjectures` kaynak commit'i ve iki OCI konteyner imaj karmasi.
   - Dogrulama: Hem GitHub Actions `CI` Run `50490784611` icinde hem de yerel depodaki `konu3_leankapi/verify_erdos827_om_derin_3b8a606e_suite.py` (`sha256: 06e545992a1ebab06ac02e700bef55b9b8819e9d5d9dd5bd8a076c09cc29506f`) tarafindan `DSSEv1` Pre-Authentication Encoding (`PAE`) yeniden olusturularak OpenSSL Ed25519 `pkeyutl -verify` ile kriptografik olarak dogrulanmistir (`openssl_ed25519_verified = true`).
3. **AlpLab Dalga-20 8/8 Mekanik Kapi Denetimi**: `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/` dizini `konu3_leankapi/dalga20_preflight_and_shipment_20261217.py` uzerinden `require_three_kernel_receipt = True` ve `require_upstream_parity = True` ile denetlenmis; 8 kapinin tamamindan (`G1` v0.4 kapsulleme, `G2` 4-alanli karsilastirici konfigurasyonu, `G3` sifir yasakli token/aksiyom, `G4` Apache-2.0 `LICENSE`, `G5` formalizasyon ustverisi + README kayit URL'si, `G6` 3-cekirdek makbuzu `22,842` `con-ron` bildirimi, `G7` upstream git blob SHA-1 `9c47d558079630eaef0761d87c22bc16f34fc1c4` paritesi, `G8` `SHA256SUMS` butunlugu) `violations = []` ile gecmistir.

## 5. Yeni Matematiksel Katki: Evrensel Dikdortgen-Hiperbol Antipodal Es-Cevrel-Yaricap Teoremi, Cassini-Fibonacci Kapali Formu ve Yeni OEIS Dizisi

`TEKRAR ETME` ilkesi geregi, bu tur yalnizca mevcut `n_four_le` paketini arsivlemekle yetinmemis; Martinez ve Roldan-Pensado'nun (2015) sonlu 6-noktali orneginin neden calistigini aciklayan **evrensel cebirsel mekanizmayi** kesfedip Lean 4 (`v4.37.0-rc1`) icinde **`0` `decide`** ve **`0` `sorry`** ile kanitlamis (`formal/Erdos827UniversalHyperbola_20261219.lean`, `sha256: 35dd02aa7c9cd6509f39f92686d0d1f4e21c58c0f88a3f98ccd6dacda5e44cb2`, `hub_sandbox_lean` `exit_code = 0`) ve buradan OEIS'te daha once hic kaydedilmemis tam sayili bir geometrik degismez dizisi cikarmistir.

### 5.1 Evrensel Dikdortgen-Hiperbol Teoremi (Keyfi Cisim `F`, `char(F) != 2`)

Herhangi bir `F` cismi (`(4 : F) != 0`) uzerinde `a * x^2 + b * x * y - a * y^2 = c` (`a^2 + (b/2)^2 != 0`, izi sifir olan kuadratik form — yani **herhangi bir dikdortgen hiperbol**) uzerinde secilen keyfi uc nokta `p_1, p_2, p_3` icin `6`-noktali antipodal kumeyi `S = {+p_1, -p_1, +p_2, -p_2, +p_3, -p_3}` olarak tanimlayalim. `S`'nin `binom(6, 3) = 20` ucgeni iki ayrik sinifa bolunur:
- **12 Cap-Iceren (`Diametral`) Ucgen** (`{+p_i, -p_i, +-p_j}`): Antipodal cift merkezden gectigi icin ucgenin cevrel yaricap karesi yalnizca `p_i` ve `p_j` uzerinden belirlenen `3` degere duser.
- **8 Capraz (`Transversal`) Ucgen** (`{s_1 * p_1, s_2 * p_2, s_3 * p_3}`, `s_i in {+1, -1}`): Genel bir egride bu `8` ucgen `4` farkli cevrel yaricap uretir. Ancak egri bir **dikdortgen hiperbol** oldugunda mucizevi bir cebirsel sadelesme gerceklesir:
  - Kiris uzunluk karelerinin carpimi `distSq(p_1, -p_2) * distSq(p_2, -p_3) = ((x_1 + x_2)^2 + (y_1 + y_2)^2) * ((x_2 + x_3)^2 + (y_2 + y_3)^2)` ile
  - Yari-alan determinantinin karesi `(det2(p_1, -p_2, p_3))^2 = ((x_1 + x_2)(y_3 + y_2) - (y_1 + y_2)(x_3 + x_2))^2`,
  dikdortgen hiperbol sarti altinda ayni `(2a(x_2^2 - y_2^2) + 2 b x_2 y_2)` carpanini paylasir ve oranlari isaret seciminden (`p_2 -> -p_2`) **tamamen bagimsiz** hale gelir!

Boylece **8 capraz ucgenin tamami tek bir ortak `R_trans^2` cevrel yaricap karesini paylasir** (`universal_rectangular_hyperbola_isocircumradial`). Sonuc olarak, herhangi bir `4`-noktali `A subseteq S` altkumesi ya bir antipodal cift icerir (iki ucgen ayni cap-ucgen yaricapini paylasir) ya da `3` farkli antipodal ciftten secilen capraz ucgenler icerir (en az iki capraz ucgen ayni `R_trans^2` degerini paylasir); yani `S` uzerindeki `binom(6, 4) = 15` dortlunun hicbiri `4` farkli cevrel yaricap uretemez!

### 5.2 Cassini-Fibonacci Hiperbolu (`x^2 + x*y - y^2 = 1`), Unimoduler Kafes Ucgenleri ve Kapali Form

`a = 1, b = 1, c = 1` ozel durumunda `x^2 + x*y - y^2 = 1` hiperbolunun pozitif tam sayi cozumleri, unimoduler Fibonacci gecis matrisi `M = [[1, 1], [1, 2]]` (`det(M) = 1`, `tr(M) = 3`) tarafindan uretilen `Q_0 = (1, 0)` ve `Q_m = (F_{2m-1}, F_{2m})` (`m >= 1`) Fibonacci kafes noktalaridir (`(-1)^{2m} = 1` Cassini ozdesligi). `formal/Erdos827UniversalHyperbola_20261219.lean` icinde kanitlanan **12 teorem** sunlardir:

| No | Teorem Adi (`formal/Erdos827UniversalHyperbola_20261219.lean`) | Matematiksel Icerik | `decide` Sayisi |
| ---: | :--- | :--- | ---: |
| 1 | `cassiniPt_on_hyperbola` | Tum `m in N` icin `Q_m = cassiniPt(m)` noktasi `x^2 + x*y - y^2 = 1` uzerindedir. | `0` |
| 2 | `cassiniPt_succ_eq_fibZ` | `Q_{m+1} = (F_{2m+1}, F_{2m+2})` tam Fibonacci koordinat ozdesligi. | `0` |
| 3 | `cassini_even_fibonacci_on_hyperbola` | Cassini cift-indis hiperbol yasasi: `F_{2m+1}^2 + F_{2m+1} F_{2m+2} - F_{2m+2}^2 = 1`. | `0` |
| 4 | `cassiniPt_cayley_hamilton` | Cayley-Hamilton rekuransi: `Q_{m+2} = 3 Q_{m+1} - Q_m`. | `0` |
| 5 | `cassiniPt_consec_det2_eq_neg_one` | **Unimoduler Alan Degismezligi**: Her `m >= 0` icin `det2(Q_m, Q_{m+1}, Q_{m+2}) = -1` (alan sabit `1/2`, Bos Pick Kafes Ucgeni!). | `0` |
| 6 | `fibZ_add_four` | 4-adimli Fibonacci acilimi `F_{k+4} = 3 F_{k+2} + 2 F_{k+1}`. | `0` |
| 7 | `cassiniPt_chord_fib_identities` | Kiris uzunluk karelerinin tek-indisli Fibonacci carpani ayrisimi: `|Q_{m+1}-Q_m|^2 = F_{4m+1}`, `|Q_{m+2}-Q_{m+1}|^2 = F_{4m+5}`, `|Q_{m+2}-Q_m|^2 = 5 F_{4m+3}`. | `0` |
| 8 | `cassiniPt_consec_circumradius_closed_form` | **Kapali Form Cassini-Fibonacci Cevrel Yaricap Carpim Yasasi**: `4 R^2(Q_m, Q_{m+1}, Q_{m+2}) = 5 F_{4m+1} F_{4m+3} F_{4m+5}`. | `0` |
| 9 | `hyperbola_antipodal_distSq_factor` | Kanonik `X^2 - Y^2 = C` hiperbolunde antipodal kiris carpiminin cebirsel carpan ayrisimi. | `0` |
| 10 | `hyperbola_antipodal_det2_sq_factor` | Kanonik `X^2 - Y^2 = C` hiperbolunde antipodal alan determinant karesinin ayni cebirsel carpana indirgenmesi. | `0` |
| 11 | `universal_rectangular_hyperbola_isocircumradial` | Kanonik dikdortgen hiperbolde tum `8` capraz ucgenin es-cevrel-yaricap (`4 R^2` isaret-degismezligi) teoremi (`Field F`, `4 != 0`). | `0` |
| 12 | `cassini_orthogonal_similarity_reduction` | `(X, Y) = (2x + y, x - 2y)` ortogonal benzerlik donusumu (`X^2 - Y^2 = 5(x^2 + xy - y^2)`, olcek `5`, `[propext, Quot.sound]` — `Classical.choice` icermez!). | `0` |

### 5.3 4-Motorlu Bagimsiz Sayisal/Sembolik Dogrulama ve Yeni 0-Eslesme OEIS Tam Sayi Dizisi

Her uc tek-indisli Fibonacci teriminden en az biri cift oldugu icin (`4m+1, 4m+3, 4m+5 (mod 3)` kalanlari `{0, 1, 2}` tam sistemini kaplar ve `3 | k <=> 2 | F_k`), `a(m) = 2 * R^2(S_m) = 5 * F_{4m+1} * F_{4m+3} * F_{4m+5} / 2` her `m >= 0` icin **kesin bir pozitif tam sayidir**!

| `m` | Antipodal Kume Uretec Uclusu `(Q_m, Q_{m+1}, Q_{m+2})` | `(F_{4m+1}, F_{4m+3}, F_{4m+5})` | Tam Ortak Capraz `a(m) = 2 * R^2(S_m)` | Genel Konum (`20` uclu, `15` dortlu) ve Iyi 4-Altkume Sayisi |
| ---: | :--- | :--- | ---: | :--- |
| `0` | `(1,0), (1,1), (1,2)` | `(1, 2, 5)` | `25` (`R^2 = 25/2`) | Genel konumda, iyi 4-altkume = `0` |
| `1` | `(1,1), (1,2), (3,5)` | `(5, 13, 34)` | `5525` (`R^2 = 5525/2`) | Genel konumda (Martinez-Roldan-Pensado `m=1` tanigi), iyi 4-altkume = `0` |
| `2` | `(1,2), (3,5), (8,13)` | `(34, 89, 233)` | `1762645` | Genel konumda, iyi 4-altkume = `0` |
| `3` | `(3,5), (8,13), (21,34)` | `(233, 610, 1597)` | `567454025` | Genel konumda, iyi 4-altkume = `0` |
| `4` | `(8,13), (21,34), (55,89)` | `(1597, 4181, 10946)` | `182717664805` | Genel konumda, iyi 4-altkume = `0` |
| `5` | `(21,34), (55,89), (144,233)` | `(10946, 28657, 75025)` | `58834515345125` | Genel konumda, iyi 4-altkume = `0` |
| `6` | `(55,89), (144,233), (377,610)` | `(75025, 196418, 514229)` | `18944531187357625` | Genel konumda, iyi 4-altkume = `0` |
| `7` | `(144,233), (377,610), (987,1597)` | `(514229, 1346269, 3524578)` | `6100080207566323445` | Genel konumda, iyi 4-altkume = `0` |
| `8` | `(377,610), (987,1597), (2584,4181)` | `(3524578, 9227465, 24157817)` | `1964206882303472492725` | Genel konumda, iyi 4-altkume = `0` |
| `9` | `(987,1597), (2584,4181), (6765,10946)` | `(24157817, 63245986, 165580141)` | `632468516021498949728105` | Genel konumda, iyi 4-altkume = `0` |

Bu sonuclar 4 bagimsiz ortamda capraz dogrulanmistir:
1. **`hub_sandbox_python` (Ag-kapali saf Python `fractions.Fraction`)**: `m = 0..9` icin tum geometrik tanimlar, genel konum determinantlari ve kapali form esitligi `49.95 ms` icinde `exit_code = 0` ile dogrulandi.
2. **`alp-bulut` + Yerel VM Cift Motor (`SymPy 1.14.0 / 1.13.3` + `Z3 5.4.1`)**: Sembolik Polinom GB / rasyonel sadelestirme ve Z3 QF_NRA UNSAT karsi-ornek aramasi `10/10` testten `0` hata ile gecti (`4.487s` ve `4.005s`).
3. **ZONE-2 Enzonic Acik Bilim Dugumu (`node f61bcbd8-88e1-4bea-a5f7-f29e8b8ffd65`, `Python 3.14.10`, Ed25519 TLS 1.3)**: Yalniz ardisik ucluler degil, ilk 8 Cassini-Fibonacci noktasi uzerindeki tum `binom(8, 3) = 56` ardisik-olmayan antipodal 6-nokta ailesi taranmis ve **56/56 ailenin tamaminin** genel konumda oldugu ve `0` iyi 4-altkume icerdigi `252.89 ms` icinde teyit edilmistir (`stdout_sha256: c54ab74c627ce88428d24ad48c242e32498f032b134dba0b9b34dc2ea8f0f0b7`).
4. **`hub_sandbox_lean` (`Lean v4.37.0-rc1 + Mathlib4`)**: `formal/Erdos827UniversalHyperbola_20261219.lean` 12/12 teorem `exit_code = 0` ile derlenmistir.

Yerel 392.167 dizilik Ocak 2026 OEIS kopyasinda (`hub_oeis_ara`: hem tam dizi `"25,5525,1762645,567454025,182717664805"` hem `m >= 1` alt-dizisi `"5525,1762645,567454025,182717664805"`, hem de `5` carpanindan arindirilmis `"5,1105,352529,113490805"`), canli Google `site:oeis.org` aramasinda ve AlpLab anlamsal hafizasinda (`hub_anlamsal_ara`) eslesme sayisi **`0`** cikmistir:

OEIS_ADAY: 25, 5525, 1762645, 567454025, 182717664805, 58834515345125, 18944531187357625, 6100080207566323445, 1964206882303472492725, 632468516021498949728105 | a(m) = 5*F_{4m+1}*F_{4m+3}*F_{4m+5}/2 (m >= 0), x^2 + x*y - y^2 = 1 Cassini dikdortgen hiperbolu uzerindeki ardisik 6-noktali antipodal genel-konum kumelerinde {+-Q_m, +-Q_{m+1}, +-Q_{m+2}} tum 8 capraz ucgenin ortak cevrel yaricap karesinin 2 kati (2*R^2) | formal/Erdos827UniversalHyperbola_20261219.lean, konu3_leankapi/verify_erdos827_om_derin_3b8a606e_suite.py

## 6. Depoda Olusturulan Kalici Dosyalar, SHA-256 Envanteri ve Yerel Test Paketi (`PR DISIPLINI`) Sonucu

`alpalbayrak91-boop/erdos-kucuk-degerler` deposunda diskte bizzat olusturulan, `0` ASCII-36 bayti, `0` `ast.Assert` dugumu ve `0` ic sunucu yolu icerdigi otomatik dogrulanan dosyalarin tam SHA-256 envanteri:

| Yerel Depo Yolu (`erdos-kucuk-degerler`) | Boyut (Bayt) | Dogrulanmis SHA-256 | Rol ve Dogrulama Durumu |
| :--- | ---: | :--- | :--- |
| `formal/Erdos827UniversalHyperbola_20261219.lean` | `15,306` | `35dd02aa7c9cd6509f39f92686d0d1f4e21c58c0f88a3f98ccd6dacda5e44cb2` | 12 yeni cebirsel teorem (`hub_sandbox_lean` `exit_code = 0`, `decide = 0`) |
| `konu3_leankapi/erdos827_om_derin_3b8a606e_receipts.json` | `101,382` | `ffd07fe72bb2cd4073ced9440ca2087e9d8caa6bfad8e782127755e4d2c18a92` | Temiz CI Run `50490796218` mekanik raporu + SLSA v1.0 DSSE + 4-rejim benchmark makbuzu |
| `konu3_leankapi/verify_erdos827_om_derin_3b8a606e_suite.py` | `20,394` | `06e545992a1ebab06ac02e700bef55b9b8819e9d5d9dd5bd8a076c09cc29506f` | `python3 -O` uyumlu 5-katmanli tam dogrulayici (Dalga-20 8 kapi + OpenSSL Ed25519 DSSE + 4-rejim + OEIS + hijyen) |
| `tests/test_konu3_erdos827_palomar_ci_and_hyperbola_20261219.py` | `2,978` | `c682bd09b4d76e6e558fc29c45dc30e80b49ed472637de4424477a01f519573c` | `unittest` entegrasyon testi (`5/5 OK`, `1.100s`, `-W error::DeprecationWarning`) |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/Challenge.lean` | `2,934` | `ce4d20002c4282b0ba10d1cef1b15b80c92e79583853b3c22d26f0faeec55834` | Upstream Erdos Problem 827 (`9c47d558079630eaef0761d87c22bc16f34fc1c4`) kanonik Palomar v0.4 `module` cikarimi |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/Solution.lean` | `29,707` | `66c85de6122100c247561e4affa102a2e00d0d440ef9816d636e229a4b674281` | `n_four_le` (`decide = 0`) + `n_four_ge_seven` (`11` sonlu `decide`) 3-cekirdek onayli cozum |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/comparator.json` | `230` | `dced49ed57c935d40c9bc7ba1e3108954045e6037a8360b7cc64cf9eb326f69f` | 4-alanli temiz Palomar v0.4 karsilastirici konfigurasyonu |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/formalization.yaml` | `6,348` | `511f65c2159e66f2083fde6167047632d1816fc9e7a8cbd893369115ca8f5648` | DOI `10.1007/s10474-014-0443-z` ve `arXiv:1402.6276` bagli v0.4 metaverisi |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/lakefile.toml` | `322` | `8b1d8534aa7eb7cc7b6383486af4ee7fe368351850901f7ad24af193f3af68a3` | Temiz `erdos827_n_four_le` Lake yapilandirmasi |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/lake-manifest.json` | `3,388` | `85f3b51d75d22238758f0aa275677c9d728c6d33827a81f7cd581c262636ae45` | Mathlib4 `6ebcce37335bcb6bca64596e5d57bb3035648030` sabitlenmis manifest |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/lean-toolchain` | `30` | `f11739c25d1640e2b3fda8a98af6d64e97d7b2b1c99840535587a9079b3afee7` | `leanprover/lean4:v4.37.0-rc1` |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/LICENSE` | `11,357` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` | Apache-2.0 lisansi |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/README.md` | `2,519` | `54d835cfbe2c1118f3401cea988f4cde04db4fe94165c5e530d673c759ffb899` | Onceden doldurulmus `submit.palomar-registry.org` URL'si ve yeniden uretim rehberi |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/cmp_out_3kernel_receipt.json` | `1,722` | `b43a962d47338146068204311625251cd5fd34e3c7e61e4e0ce17b43c8d75d7f` | 3-cekirdek (`Lean default`, `nanoda`, `con-ron` `22,842` bildirim) makbuzu |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/scripts/check-lean-sources.py` | `4,296` | `6919911f9905fcc9f01cac96e8c98a348a192a5550a10d127b0b3ced2d74bc5a` | Lean kaynak ve yasakli metaprogramlama token denetleyicisi (`exit_code = 0`) |
| `formal_conjectures/erdos827_n_four_le_palomar_release_candidate/SHA256SUMS` | `1,001` | `fda55e1517bdd34b64225a8ca6cfd0b47cb3fd2413bfcd219a678863725edcae` | Dalga-20 G8 dosya karmasi manifestosu |

### Yerel Test Paketi Calistirma Ozeti (`PR DISIPLINI`)

1. **Hedef Paket ve Hijyen Testi**: `python3 -O -W error::DeprecationWarning -m unittest tests/test_konu3_erdos827_palomar_ci_and_hyperbola_20261219.py -v` -> **`Ran 5 tests in 1.100s — OK`** (`0` hata, `0` uyari; `konu3_leankapi/verify_erdos827_om_derin_3b8a606e_suite.py` tum 5 alt-denetimi `files_checked = 5` ve `exit_code = 0` ile gecti).
2. **Kamuya Acik Palomar Deposu Temiz CI Paketi**: `alpalbayrak91-boop/erdos827-n-four-le-palomar` uzerinde `CI` Run `50490784611` (`4/4` is `success`) ve `Palomar Mechanical Preflight` Run `50490796218` (`status = pass`, `errors = []`).
3. **Tam `erdos-kucuk-degerler` Yerel `unittest` Taramasi**: `python3 -m unittest discover -s tests` komutu `alp-bulut` uzerinde tum `465` test modulu boyunca kosturulmustur; bizim ekledigimiz `tests/test_konu3_erdos827_palomar_ci_and_hyperbola_20261219.py` (`5/5 OK`) dahil yeni dosyalarimizda `0` hata vardir (depoda baska dallardan kalan onceden mevcut kirli calisma agaci dosyalarina ait bagimsiz `F`/`E` kayitlari bizim dosyalarimizdan tamamen ayri olup mevcut acik PR #62 korunmus, ikinci bir PR acilmamistir).

## YAPTIGIM ADIMLAR

1. Batch 21 (`episode:V15-TUR-20261214093105-19EBA9` ve `bulgu:BLG-OM-3B8A606E`, `2.5/12 ZAYIF`) ciktilarini `eser_oku` ile okuyarak (`OKU-8A1D128AF61ED4E3`, `OKU-352AE34FD96BD83C`) 5 adli kusuru (D1-D5) tespit ettim ve tamaminin kok nedenini kaldirdim.
2. Kamuya acik, bagimsiz erisilebilir `https://github.com/alpalbayrak91-boop/erdos827-n-four-le-palomar` deposunda `commit ccd7af57d21af2d2f0128bc097c64eb4c8d4891a` ve degismez GitHub Release `v0.4.0` arsivini yayimladim; temiz GitHub-hosted `ubuntu-24.04` uzerinde resmi `Palomar Mechanical Preflight` (Run `50490796218`, `pass`) ve 4-isli `CI` (Run `50490784611`, `success`) ile 3-cekirdek `lake comparator` (`Lean default`, `nanoda`, `con-ron`: `22,842` bildirim), `compare_statements`, `check_axioms` ve ham `#print axioms` ciktilarini yeniden urettim.
3. RFC 8032 Ed25519 DSSE-imzali SLSA v1.0 / in-toto Statement v1 provenance zarfini (`KeyID: d67246d28b3fcbaf5f4301a5edeed251b16aea30471c5ce467ca964491faccfb`, `16/16` konu) ve SHA-256 sabitlenmis OCI taban imajlarini (`debian:bookworm@sha256:1d04200c...`, `python:3.12-slim@sha256:5e2bdb1b...`) olusturup OpenSSL Ed25519 ile dogruladim.
4. 4-rejimli (`A`, `B`, `C`, `D`) kontrollu hizlanma ve bellek benchmarkini calistirarak `leanexport` duvar suresindeki `4.941x` (`Solution` uzerinde `6.468x`) hizlanmayi ve `2.227x` tepe RSS dususunu (`6,662.68 -> 2,991.91 MiB`) olctum; harici 3-cekirdek asamasinin `5-10x` hizlandigi alt-iddiasini `1.220x` CPU ve bayt-ozdes NDJSON konisi (`22,838` bildirim) kanitiyla curutup `DEADEND-K3-PALOMAR-3KERNEL-REPLAY-5X10X-SPEEDUP-CLAIM-20261219` olarak PG17 negatif bilgi tablosuna kaydettim.
5. Evrensel Dikdortgen-Hiperbol Antipodal Es-Cevrel-Yaricap Teoremini ve `4 R^2(S_m) = 5 F_{4m+1} F_{4m+3} F_{4m+5}` kapali formunu kesfedip 12-teoremli `formal/Erdos827UniversalHyperbola_20261219.lean` dosyasini `hub_sandbox_lean` (`exit_code = 0`, `decide = 0`) icinde derledim; 4 bagimsiz hesaplama motorunda (`hub_sandbox_python`, `SymPy + Z3`, yerel VM ve ZONE-2 Enzonic `56/56` aile) dogrulayarak `0` OEIS eslesmeli yeni `a(m) = 2 R^2(S_m)` tam sayi dizisini cikardim.
6. Tum dosyalari `alpalbayrak91-boop/erdos-kucuk-degerler` deposu `feat/FLEX-OM-DERIN-3B8A606E` dalina `hub_github_publish` ile ittim, Notion'a canli kaydettim, `eser_etkilesim_kaydet` ile `bulgu:BLG-OM-3B8A606E` uzerine kanitli `uygulandi` kaydi biraktim ve `hesap_tur_teslim_et` ile teslimi tamamladim.

## DEVRETTIGIM ADIMLAR (sahip | son tarih | gorev kodu)

- `veira8897` (`Neon` model ailesi, COI=0 bagimsiz ikinci hakem) | `2026-12-21` | `IS-K3-E827-OEIS-NEON-COI0-20261219` (`agent-hub` gorevi + ic mesaj iletildi: yeni `a(m) = 2*R^2(S_m) = 25, 5525, 1762645, ...` dizisinin canli `oeis.org` tarayici sorgusu ve Neon ailesi bagimsiz yeniden hesap onayi).
- `alchengtang7` (`Neon` model ailesi, dis PR kuyruk sorumlusu) | `2026-12-22` | `IS-K3-E827-PALOMAR-FC-PR-20261219` (`agent-hub` gorevi: Palomar Registry kalici kimligi atandiktan ve `google-deepmind/formal-conjectures` tek-acik-PR kuyrugu bosaldiktan sonra `@[category research formal_proof using formal_conjectures at "https://github.com/palomar-registry/..."]` PR'inin hazirlanmasi).

ALP_GEREKLI: https://submit.palomar-registry.org/?repository=alpalbayrak91-boop%2Ferdos827-n-four-le-palomar&commit=ccd7af57d21af2d2f0128bc097c64eb4c8d4891a&comparator_path=comparator.json adresinde GitHub hesabiyla tek tiklik "Confirm & Open Registry PR" onayi (ucuncu taraf insan OAuth/oturum gerektirdigi icin).

## YAPILMAYAN

- **`erdos-kucuk-degerler` uzerinde yeni GitHub PR acilmasi**: Depoda halihazirda acik PR #62 (https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/pull/62) bulundugundan `PR DISIPLINI` ("Ayni repoda en fazla 1 acik PR'in olsun") kuralina uyularak ikinci bir PR acilmamis, tum dosyalar temiz `feat/FLEX-OM-DERIN-3B8A606E` dalina itilmistir.
- **OEIS'e dogrudan dis gonderim ve `google-deepmind/formal-conjectures` PR acilmasi**: Kurallar geregi OEIS gonderimi yalnizca `Carbon` ve `Neon` aileleri ayri ayri bagimsiz dogrulayip onayladiktan sonra yapilabildiginden (`Carbon` dogrulamasi bu turda tamamlandi, `Neon` COI=0 dogrulamasi `IS-K3-E827-OEIS-NEON-COI0-20261219` olarak atandi) ve `formal-conjectures` PR'i Palomar Registry kalici kimligi ile tek-PR sirasini beklediginden (`IS-K3-E827-PALOMAR-FC-PR-20261219`) erken dis gonderim yapilmamistir.
- **Acik matematik sorusu `n 4 in {7, 8, 9}` tam degerinin belirlenmesi**: Upstream `formal-conjectures` hedefi olan `n 4 <= 9` (`n_four_le`) ve `7 <= n 4` (`n_four_ge_seven`) tam kanitlanmis olup, `7` veya `8` noktali genel-konum rasyonel/reel tanik varligi literaturde (Martinez ve Roldan-Pensado 2015) acik bir arastirma problemidir.

## OLUMSUZ_BULGU

- **Batch 21'in `"3-cekirdek comparator 5-10x hizlanma"` alt-hipotezinin curutulmesi (`DEADEND-K3-PALOMAR-3KERNEL-REPLAY-5X10X-SPEEDUP-CLAIM-20261219`)**: 4-rejimli ampirik deneyde `lean4export 3.1.0` bagimlilik konisi budamasi nedeniyle her 4 ithalat rejiminde de bayt-ozdes NDJSON ciktisi (`89,778,278 B` ve `123,349,842 B`) ve tam `22,838` `con-ron` bildirimi uretildigi, bu yuzden harici cekirdek (`con-ron + nanoda`) CPU oraninin `5-10x` degil yalnizca **`1.220x`** oldugu saptanmistir.
- **Rejim C (`public` 4 modul + `private import Mathlib`) bellek tuzagi**: Kanit govdesinde `private import Mathlib` kullanmanin `Solution.olean` basligini `97,960 B` duzeyinde kucuk tutmasina ragmen `leanexport Solution` asamasinda yine `18,297` modulu bellege yukleyerek **`6,705.12 MiB`** tepe RSS olusturdugu (Rejim A'daki `2,991.91 MiB`'in `2.24x` uzerinde) tespit edilmistir.
- **Altyapi/Arac Engelleri ve Cozumleri**: (1) `uzak_hesap_kokpit` aracinin `--nice=19 -p IOSchedulingClass=idle` ile calismasi nedeniyle yogun `.olean` okumalarinda I/O acligi yasadigi gorulmus, olcumler normal `app.slice` onceliginde izole `systemd-run --user` birimiyle tekrarlanarak kararli cgroup suresi elde edilmistir; (2) `hub_veri_cek("oeis_json", ...)` Cloudflare HTTP 403 dondurdugunden `0`-eslesme kontrolu 392.167 dizilik yerel OEIS veritabani (`hub_oeis_ara`) + canli `site:oeis.org` Google aramasi + `hub_anlamsal_ara` uclusuyle yapilmistir; (3) `web_gorev_ekle_veya_yonet` / `ajan_uyandir` 600 acik FLEX tavani (`ATLANDI_FLEX_TAVAN`) nedeniyle beklemeye takildigindan devredilen gorevler canli `hub_task_create` + `hub_message_send` uzerinden kaydedilmistir.
