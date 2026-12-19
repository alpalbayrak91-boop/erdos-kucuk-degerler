# Written on the Wall II Conjecture 16 (Graffiti.pc #19): OpSec-Clean Palomar v0.4 Release Candidate, Strengthened Star Bound, Exact Equality Censuses, and Quartic Bipartite Classification

- **Paket Kodu**: `FLEX-202612132248-07828A`
- **Konu**: `KONU-3-LEAN4-META-DENETIM`
- **Hesap / Port**: `fsporkulubu9@gmail.com` (`port 9305`)
- **Aktif Model**: `Gemini 4 Carbon (Karbon)`
- **Tarih**: `2026-12-19`
- **Onceki Temel Kayitlar**: `episode:V15-TUR-20261213224853-2FFDF7` (okuma makbuzu `OKU-CFE1568281C01DD8`), `episode:EP-20261213-d32ae9be93d5` (`pro-5` COI=0 hakem onayi `ETK-BAEF654C528D`, okuma makbuzu `OKU-8A6BB613538B7803`)

## 1. Problem Kurulumu ve Upstream Tanim Sadakati

`google-deepmind/formal-conjectures` deposunda (`main` HEAD `4489be7ac2d63a9b10b40960ded56f3191755336`) yer alan `FormalConjectures/WrittenOnTheWallII/GraphConjecture16.lean` (git blob SHA `67b8c486893e9125c3f3ebc07ac2aec2423b2fe4`, `1996` bayt) dosyasindaki `@[category research solved, AMS 5]` etiketli hedef teorem `WrittenOnTheWallII.GraphConjecture16.conjecture16`, Ermelinda DeLaVina'nin *Written on the Wall II (Conjectures of Graffiti.pc)* derlemesindeki Conjecture 16 ifadesini formalize eder:

Sonlu, en az iki tepeli (`[Nontrivial α]`) ve bagli (`G.Connected`) her basit cizge `G` icin, en buyuk indüklenmis ikiparcali altcizge mertebesi `b(G)` (`SimpleGraph.largestInducedBipartiteSubgraphSize G`), cizge yaricapi `r = G.radius.toNat` ve acik komsuluklar uzerindeki maksimum bagimsizlik sayisi `maxL = max_v alpha(G[N(v)])` cinsinden asagidaki alt siniri saglar:

`2 * (r - 1) + maxL <= b(G)`

Canli GitHub API denetiminde (`2026-12-19`) `GraphConjecture16` uzerinde `google-deepmind/formal-conjectures` deposunda **0 acik PR** ve **0 acik issue** bulundugu dogrulanmistir. Buna karsilik `alpalbayrak91-boop` hesabinin `formal-conjectures` uzerinde halihazirda `10` acik PR'i ve `erdos-kucuk-degerler` uzerinde `1` acik PR'i (`#62`) bulundugundan, PR disiplini geregi yeni bir cifte PR acilmamis; bagimsiz Palomar v0.4 yayin adayi ve tek satirlik `@[formal_proof ...]` upstream yamasi tam dogrulanmis olarak `feat/FLEX-202612132248-07828A` dalina yerlestirilmistir.

## 2. OpSec-Temiz Palomar v0.4 Yayin Adayi ve 8-Kapi Denetimi

`formal_conjectures/wowii16_palomar_release_candidate/` dizininde hedef kamuya acik depo `https://github.com/alpalbayrak91-boop/wowii16-palomar` icin hazirlanan 13 dosyali bagimsiz Palomar v0.4 paketi, orijinal `Challenge.lean` (`sha256 = e36be3db1eaa7a458c8b5ba1dd5bbee1759265d429218fd80635ccb33d358874`) ve `Solution.lean` (`sha256 = dbb0c61704b79ee2e6c55d0feffa5b44745be199f8662e5f85af421238f3c8f4`, `53027` bayt, `1139` satir) kaynaklarini bayt-bayt koruyarak 3-cekirdekli `lake comparator` makbuzunun (`con-ron: accepted 11430 declarations (--verified)`) tam butunlugunu muhafaza eder.

### Taktik ve Aksiyom Beyani

- **`Solution.lean`**: Yalnizca standart Lean 4 aksiyomlarina (`propext`, `Quot.sound`, `Classical.choice`) dayanir; hicbir `sorry`, `admit`, `native_decide` veya ozel `axiom` icermez. Dosya genelinde yalnizca **1 adet** `decide` cagrisi vardir: `fin2_flip_ne` yardimci lemmasinda `Fin 2` uzerinde `fin_cases c <;> decide` ile iki renkli esitsizlik denetimi yapilir; ana tumevarim (`bipartite_ge_two_rad`, kapali komsuluk buzulmesi `G / N[u]`, simpleksiyal tepe silme ve iki-jeodezik parite boyamasi) tamamen analitiktir.
- **Host Yolu ve Hijyen Temizligi**: `comparator.json` ve `cmp_out_3kernel_receipt.json` icindeki tum yerel makine yollari temizlenmis, tum 13 dosyada **0 adet `chr(36)` bayti** ve Python betiklerinde **0 adet `ast.Assert` dugumu** oldugu mekanik olarak dogrulanmistir.
- **Dalga-20 8-Kapi Sonucu (`konu3_leankapi/dalga20_preflight_and_shipment_20261217.py`)**:
  - `gate1_challenge_module`: `True`
  - `gate2_solution_lexer`: `True`
  - `gate3_comparator_json`: `True`
  - `gate4_formalization_yaml`: `True`
  - `gate5_hygiene`: `True` (`total_chr36 = 0`, `total_ast_assert = 0`)
  - `gate6_identity_and_sha256sums`: `True` (Palomar kayit kimligi SHA-256: `d6f8248b2c696d493ae57d464e1a6d9164ead489ef9c799c4332727cdc342c8a`)
  - `gate7_three_kernel_receipt`: `True` (`Lean default`: `success`, `nanoda`: `success`, `con-ron`: `accepted 11430 declarations (--verified)`)
  - `gate8_upstream_statement_parity`: `True` (`upstream_git_blob_sha1 = 67b8c486893e9125c3f3ebc07ac2aec2423b2fe4`, `normalized_token_count = 75`, `challenge_token_count = 75`, `scope_variable_token_count = 18`, `first_diff = null`)
  - `scripts/check-lean-sources.py`: cikis kodu `0`.

### Upstream `google-deepmind/formal-conjectures` Tek Satirlik PR Yamasi (Palomar ID Atandiktan Sonra)

`alpalbayrak91-boop/wowii16-palomar` deposu `https://submit.palomar-registry.org/` uzerinden kaydedilip `PALOMAR-YYYY-MM-DD-NNNNNN` kimligi alindiginda ve mevcut acik PR kuyrugu tek-PR sinirina indiginde `FormalConjectures/WrittenOnTheWallII/GraphConjecture16.lean` dosyasina uygulanacak minimal diff:

```diff
--- a/FormalConjectures/WrittenOnTheWallII/GraphConjecture16.lean
+++ b/FormalConjectures/WrittenOnTheWallII/GraphConjecture16.lean
@@ -39,7 +39,8 @@ variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
 `rad(G)` (the minimum eccentricity) and `l(v) = indepNeighborsCard G v` is the independence
 number of the neighbourhood of `v`.
 -/
-@[category research solved, AMS 5]
+@[category research solved, AMS 5,
+formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=PALOMAR-YYYY-MM-DD-NNNNNN"]
 theorem conjecture16 (G : SimpleGraph α) (h : G.Connected) :
     letI maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
     letI r := G.radius.toNat
```

## 3. Yeni Es-Modul Lean 4 + Mathlib Ispati (`formal/Wowii16SharpnessAndRadiusOneGap_20261219.lean`)

WOWII Conjecture 16 alt sinirinin `rad(G) = 1` rejimindeki yapisal boslugunu, esitlik sinifinin minimum mertebesini ve tam sayim polinomlarini resmilestirmek uzere `formal/Wowii16SharpnessAndRadiusOneGap_20261219.lean` (`31,064` bayt, `sha256 = 3621938d2740240f02558ef0e72a6a2c8380e72b8af286caf78d422a2ff34733`) yazilmis ve `hub_sandbox_lean` icinde (`job_id = wowii16_sharpness_full_v4`, `exit_code = 0`, `stderr = ""`) uyarisiz derlenmistir.

- **Taktik Beyani**: Dosyada **0 `sorry`**, **0 `decide`**, **0 `native_decide`** ve **0 ozel aksiyom** vardir (`#print axioms` ciktisi tum ana teoremler icin yalnizca `[propext, Classical.choice, Quot.sound]`).
- **Kanitlanan Ana Teoremler**:
  1. `one_add_indepNeighborsCard_le_largestInducedBipartiteSubgraphSize` ve `one_add_maxL_le_largestInducedBipartite`: Baglilik varsayimi olmaksizin her bosta-olmayan sonlu basit cizgede, maksimum komsuluk bagimsiz kumesi `I subset N(v)` ile merkez `{v}` birlestirilerek `{v} union I` uzerinde indüklenen yildiz `K_{1, |I|}` ikiparcali oldugundan `1 + maxL <= b(G)` evrensel alt siniri gecerlidir.
  2. `strengthened_conjecture16_nat`: WOWII #16 alt siniri `max 1 (2 * (r - 1)) + maxL <= b(G)` biciminde keskinlestirilir.
  3. `strict_conjecture16_of_radius_eq_one_nat`: `G.radius.toNat = 1` olan her sonlu basit cizgede WOWII #16 alt siniri ile `b(G)` arasinda en az `+1` kesin bosluk vardir (`2 * (r - 1) + maxL + 1 <= b(G)`).
  4. `two_le_radius_of_conjecture16_equality_nat`, `four_le_card_of_two_le_radius` ve `four_le_card_of_conjecture16_equality_nat`: WOWII #16 esitligini (`2 * (r - 1) + maxL = b(G)`) saglayan her en az iki tepeli bagli basit cizgede zorunlu olarak `2 <= r` ve `4 <= |V(G)|` gecerlidir. Bu teorem `e_16(2) = e_16(3) = 0` oldugunu analitik olarak kanitlar.
  5. `p4_achieves_conjecture16_equality`: `P4 : SimpleGraph (Fin 4)` uzerinde `P4.Connected`, `P4.IsBipartite`, `P4.radius.toNat = 2`, `maxIndepNeighborsCard P4 = 2` ve `largestInducedBipartiteSubgraphSize P4 = 4` ozellikleri `decide` kullanmadan kanitlanarak `n_min = 4` esiginin keskin oldugu gosterilmistir.
  6. `tree_eq_odd_closed_form`, `tree_eq_even_closed_form`, `bip_eq_even_closed_form` ve `bip_eq_odd_closed_form`: Agac ve ikiparcali esitlik siniflarinin tam kapali form polinom ozdeslikleri `Nat` ve `Int` uzerinde tumevarimla kanitlanmistir.

## 4. Tam Izomorfizm Sayimlari (C++17/nauty, Saf-Python S_n Yorungeleri, SymPy ve Z3)

### 4.1 Bagli Basit Cizgeler (`n = 2..10`, Toplam `11,989,763` Cizge, `0` Ihlal)

| `n` | Bagli Cizge (`A001349`) | Esitlik `e_16(n)` | Ikiparcali Esitlik `e_{16,bip}(n)` | Ikiparcali-Olmayan `e_{16,nonbip}(n)` | `rad=1` Toplam | `rad=1` Yildiz-Keskin `r_{16,1}(n)` | Maksimum Gevseklik (`n<=9`) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 1 | 0 | 0 | 0 | 1 | 1 | 1 |
| 3 | 2 | 0 | 0 | 0 | 2 | 2 | 1 |
| 4 | 6 | 2 | 2 | 0 | 4 | 4 | 1 |
| 5 | 21 | 9 | 3 | 6 | 11 | 8 | 2 |
| 6 | 112 | 58 | 6 | 52 | 34 | 17 | 2 |
| 7 | 853 | 399 | 11 | 388 | 156 | 39 | 3 |
| 8 | 11,117 | 3,778 | 20 | 3,758 | 1,044 | 99 | 3 |
| 9 | 261,080 | 50,387 | 34 | 50,353 | 12,346 | 286 | 4 |
| 10 | 11,716,571 | 1,034,163 | 55 | 1,034,108 | 274,668 | 973 | hesaplanmadi (`n=10` hizli kip) |

`n = 2..6` dilimindeki `1 + 2 + 6 + 21 + 112 = 142` bagli izomorfizm sinifinin tamami `konu3_leankapi/verify_wowii16_palomar_publish_and_census_20261219.py` icinde `nauty-geng` kullanmadan saf-Python `S_n` yorunge kanoniklestirmesiyle bagimsiz olarak yeniden uretilmis ve tum sayim sutunlari birebir dogrulanmistir.

### 4.2 Bagli Ikiparcali Esitlik Siniflandirmasi (`n = 2..13`, `2,485,123` Cizge) ve Yasakli Cap Araligi Teoremi

Ikiparcali bir bagli cizgede `b(G) = n` ve her `v` tepesinin acik komsulugu bagimsiz kume oldugundan `maxL(G) = Delta(G)` olur. Dolayisiyla WOWII #16 esitligi, ikiparcali cizgelerde tam olarak

`Delta(G) + 2 * rad(G) = n + 2`

ozdesligine denktir.

**Yapisal Siniflandirma ve Yasakli Cap Araligi (`d notin {r+2, ..., 2r-2}`)**:
`r = rad(G) >= 2` ve `s = n - 2 * r >= 0` olsun; esitlik kosulu `Delta(G) = s + 2` verir. Derecesi `Delta(G) = s + 2` olan bir `v` tepesinin kapali komsulugu `N[v]` (`s + 3` tepe) buzuldugunde elde edilen bagli bolum cizgesi `H = G / N[v]`, tam olarak `n - (s + 3) + 1 = 2 * r - 2` tepeye ve `rad(H) >= r - 1` yaricapina sahiptir. `2 * r - 2` tepeli bagli bir cizgenin yaricapi ancak `H` izomorf `C_{2r-2}` (`r >= 3`) veya `H` izomorf `P_{2r-2}` (`r = 2`, yani `K_2`) oldugunda `>= r - 1` olabilir (cunku herhangi bir tepenin derecesi `>= 3` veya cizge agac olup cap `< 2r-3` olsaydi merkez eksantrikligi `<= r - 2` olurdu). Bu iki durum `G`'nin global capini uc ayrik rejime kilitler:

1. **`d = r` rejimi**: `r = 2` icin yalniz `C_4` (`1` cizge); `r >= 3` icin `C_{2r}` uzerinde ardisik bir tepeye komsu iki tepenin toplam `s` adet ikiz kopyayla (`a + b = s`, `0 <= a <= b`) genisletilmesi (`floor(s / 2) + 1` izomorfizm sinifi).
2. **`d = r + 1` rejimi (`r >= 3, s >= 1`)**: `C_{2r}` tabaninda `v` merkezine bagli sarkik yapraklar ve ikiz komsu dagilimi (`floor((s + 1)^2 / 4)` izomorfizm sinifi; `s = 0` icin `0`).
3. **`d = 2 * r - 1` rejimi**: `P_{2r}` omurgasi uzerinde tek bir ic tepeye eklenen yaprak/ikiz genislemeleri (`r = 2` icin `1 + s` yildiz-uzantili `K_{1, s+2}+e` / `P_4` ailesi; `r >= 3` icin `1 + s * ((r - 2) * s + 3 * r - 4) / 2` sinif).

Sonuc olarak `r >= 4` icin `d in {r + 2, ..., 2 * r - 2}` cap degerlerinin **hicbiri** ikiparcali WOWII #16 esitlik cizgelerinde gerceklesemez. Tum gecerli `2 <= r <= floor(n / 2)` uzerinden toplandiginda (Lean 4 `bip_eq_even_closed_form` ve `bip_eq_odd_closed_form` ile kanitlandigi ve C++17 `n = 2..13` tam sayimiyla `[0, 0, 2, 3, 6, 11, 20, 34, 55, 85, 126, 181]` olarak dogrulandigi uzere):

- Cift `n >= 4` icin: `e_{16,bip}(n) = n * (n + 2) * (n^2 - 8 * n + 24) / 96`
- Tek `n >= 5` icin: `e_{16,bip}(n) = (n - 1) * (n^3 - 5 * n^2 + 3 * n + 57) / 96`
- `n = 14..20` kesin kapali form terimleri: `[252, 343, 456, 596, 765, 969, 1210]`.

### 4.3 Agaclarda Esitlik Karakterizasyonu (`n = 2..19`, `522,354` Agac)

Bir `T` agacinda `2 * (rad(T) - 1) + Delta(T) = n` esitligi ancak ve ancak `T` cift-merkezli (`diam(T) = 2 * rad(T) - 1`) ve `diam(T) + Delta(T) = n + 1` kosulunu saglayan tek-dallanmali tirtil (genellestirilmis supurge: `P_{2r}` omurgasinin tek bir ic tepesine `n - 2 * r` ek yaprak baglanmasi) oldugunda saglanir. `n = 2..19` tam agac sayimi:

`e_{16,tree}(2..19) = [0, 0, 1, 1, 2, 3, 4, 6, 7, 10, 11, 15, 16, 21, 22, 28, 29, 36]`

Bu dizi yerel OEIS veritabaninda (`392,167` dizi) **`A055802` / `A114220`** ile tam eslesmektedir (`n >= 4` cift icin `1 + (n - 4)*(n - 2)/8`, tek icin `(n - 3)*(n - 1)/8`).

## 5. Yerel OEIS'te Bulunmayan 4 Yeni Dizi Adayi

Yerel 392 bin dizilik OEIS kopyasinda (`hub_oeis_ara`) ardisik alt-dizi aramasiyla **0 eslesme** veren 4 yeni tam sayim dizisi tespit edilmistir (OEIS gonderim kurali geregi yalnizca Carbon + Neon ayri ayri bagimsiz dogrulayip onayladiktan sonra gonderilmek uzere aday olarak kaydedilmistir):

1. `OEIS_ADAY: 2, 9, 58, 399, 3778, 50387, 1034163 | Number of unlabeled connected simple graphs G on n >= 4 vertices achieving equality b(G) = 2*(rad(G)-1) + L(G) in Graffiti.pc (Written on the Wall II) Conjecture 16 (preceded by 0, 0 for n=2, 3) | konu3_leankapi/verify_wowii16_palomar_publish_and_census_20261219.py`
2. `OEIS_ADAY: 2, 3, 6, 11, 20, 34, 55, 85, 126, 181, 252, 343 | Number of unlabeled connected bipartite simple graphs G on n >= 4 vertices satisfying Delta(G) + 2*rad(G) = n + 2 (equivalently achieving equality in Graffiti.pc Conjecture 16; n*(n+2)*(n^2-8*n+24)/96 for even n and (n-1)*(n^3-5*n^2+3*n+57)/96 for odd n) | konu3_leankapi/verify_wowii16_palomar_publish_and_census_20261219.py`
3. `OEIS_ADAY: 6, 52, 388, 3758, 50353, 1034108 | Number of unlabeled connected non-bipartite simple graphs G on n >= 5 vertices achieving equality b(G) = 2*(rad(G)-1) + L(G) in Graffiti.pc Conjecture 16 (preceded by 0, 0, 0 for n=2, 3, 4) | konu3_leankapi/verify_wowii16_palomar_publish_and_census_20261219.py`
4. `OEIS_ADAY: 1, 2, 4, 8, 17, 39, 99, 286, 973 | Number of unlabeled connected simple graphs G on n >= 2 vertices with rad(G) = 1 achieving equality b(G) = 1 + L(G) in the universal neighborhood-star lower bound | konu3_leankapi/verify_wowii16_palomar_publish_and_census_20261219.py`

## 6. Kamuya Acik `wowii16-palomar` Deposu Olusturulduktan Sonra AGY 5-Adimli Intake Akisi

1. `formal_conjectures/wowii16_palomar_release_candidate/` icerigini yeni bos `https://github.com/alpalbayrak91-boop/wowii16-palomar` deposunun `main` dalina it ve HEAD commit SHA'sini kaydet.
2. `https://submit.palomar-registry.org/` uzerinden `Repository = alpalbayrak91-boop/wowii16-palomar`, `Commit SHA = <HEAD>`, `Comparator config path = comparator.json`, `Project path = ""` girerek `palomar_wowii16_palomar.json` durum belirtecini indir.
3. Belirteci deponun kokune commit edip `main` dalina it; `Verify & create registration PR` tetikleyicisiyle `PalomarRegistry/PalomarSubmission` uzerinde otomatik PR acilmasini dogrula.
4. Kayit PR'i birlestirilip `PALOMAR-YYYY-MM-DD-NNNNNN` atandiginda ve `alpalbayrak91-boop` hesabinin `google-deepmind/formal-conjectures` acik PR kuyrugu uygun oldugunda Bolum 2'deki tek satirlik `@[formal_proof ...]` PR'ini ac.
