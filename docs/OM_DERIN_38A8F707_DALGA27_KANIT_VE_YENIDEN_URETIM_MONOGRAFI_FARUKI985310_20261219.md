# E272 K6 Dalga 27 (V15-TUR-20261214081312-8C9621 / BLG-OM-38A8F707) Kesin Teorem İfadeleri, Sabitlenmis Lean/Mathlib Arac Zinciri ve Uctan Uca Yeniden Uretim Monografi

- **Paket Kodu**: `FLEX-OM-DERIN-38A8F707`
- **Gorev ID**: `6e673967-1dc6-416e-94cd-76acac7d1a73`
- **Konu ID**: `KONU-E272-K6-PSI-MERDIVENI` (`E272 K6: Psi-merdiveni — pay=1, pay=k katman siniflandirmasi`)
- **Denetleyen Hesap ve Model**: `faruki985310` (`faruki985310@gmail.com`, Chrome port `9303`, canli dogrulanmis aktif model: **`Carbon`**, calisma kipi: `WEB_ARGON_TASK`)
- **Hedef Eser ve Bulgu**: `episode:V15-TUR-20261214081312-8C9621` (`okuma_makbuzu: OKU-ADE1EEFA93383F3E`), `bulgu:BLG-OM-38A8F707` (`okuma_makbuzu: OKU-1C6E54314A857706`, kaynak eser kodu: `E272-CEPHEA1-K6-DALGA27-ULTRA5-20261214`, yazar: `ultra-5` / `fsporkulubu9@gmail.com`)
- **Cikar Catismasi (COI) ve Maliyet**: `COI = 0` (`faruki985310 != fsporkulubu9`); ek bulut maliyeti `0.00 USD`
- **Tarih**: `2026-12-19`

## 1. Hakem Sorusu, Problem Kurulumu ve Denetim Sonuc Ozeti

Open Math OS ikili-aile hakem denetiminde `BLG-OM-38A8F707` (`durum=ZAYIF`, `puan=2.0/12`) kaydi icin yanitlanmasi zorunlu kilinan temel hakem sorusu sudur:

> *"Ana matematiksel sonuc hangi kesin teorem ifadesiyle kanitlaniyor ve bagimsiz bir denetci, kaynak dosyalar ile sabitlenmis Lean/Mathlib arac zincirini kullanarak derlemeyi, sorry/admit taramasini, #print axioms ciktisinin izin verilen aksiyomlarla sinirli oldugunu ve C++/Python dogrulamalarinin kapsamini nasil birebir yeniden uretebilir?"*

Bu monograf, `V15-TUR-20261214081312-8C9621` teslimindeki sekiz yazar dosyasinin tamaminin bit-birebir (`changed_author_files = 0`) yeniden uretimini, sabitlenmis Lean/Mathlib ve Pure-Init arac zincirleriyle `--trust=0 -DwarningAsError=true` + `leanchecker` derlemesini, yorumdan arindirilmis tam token/aksiyom envanterini ve C++17 / Python `-O` kapsam denetimini eksiksiz belgelemektedir. Bunun otesinde, denetim sirasinda yazar paketinde saptanan yapisal temsil farki ile iki somut matematiksel/kapsam kusuru (`D27-F1` ve `D27-F2`) yeni Lean 4 formalizasyonlari (`0` `decide` takisi, `0` `sorry`) ve bagimsiz Python `-O` adli denetim araciyla kapatilmistir:

1. **Kesin Teorem İfadeleri ve Temsil Koprusu (`SetZ/FamZ` -> `Finset (Finset Int)` + `TeoremN`)**: Yazarin iki Lean 4 modulu (`Dalga27B.lean`: `112` teorem, `+19` yeni; `Dalga27A.lean`: `185` teorem, `+26` yeni; toplam `297` teorem) Mathlib iceri aktarmaz; `Init` uzerinde `abbrev SetZ := List Int` ve `abbrev FamZ := List SetZ` temsilinde `sigmaVal`, `hWinVal` ve `phiVal` esitsizliklerine kadar iner, ancak kanonik `Finset (Finset Int)` uzerinden `Teorem N` (`def_F F <= 1`, yani `(F.card : Int) <= ((coveredPairs F).card : Int) + 1`) sonucuna baglanmaz. Bu boslugu kapatmak icin `e272/denetim_flex_om_derin_38a8f707/Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean` (`129,087` bayt, `2,277` satir, `23` teorem, `34` yardimci lemma, `0` `decide` takisi) yazilmis ve `/home/alp/lean_sandbox` Mathlib projesinde `lake env lean --trust=0 -DwarningAsError=true` ile sifir hata ile derlenmistir. Ayrica ag-kapali `hub_sandbox_lean` ve ProofGate Pure-Init CI uyumu icin `Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean` (`57,713` bayt, `943` satir, `29` `theorem`, `17` `#print axioms`, `0` `decide` takisi) uretilmis; hem `Lean 4.36.0` (`--trust=0 -DwarningAsError=true` + `leanchecker`) hem `hub_sandbox_lean` (`exit_code = 0`) ile dogrulanmistir.
2. **Yorumdan Arindirilmis `sorry`/`admit`/`decide` Taramasi ve Tum 297 Teoremin `#print axioms` Dagilimi**: Yazarin her iki Lean dosyasinda `0` `sorry`, `0` `admit`, `0` `sorryAx`, `0` kullanici `axiom` ve `0` `native_decide` bulundugu; buna karsilik `Dalga27B.lean` icinde `79` adet `decide` takisi (ozellikle `extRayGrid_le9_all_true` sonlu izgara taramasi satir `3357-3360`, `c44` tanigi satir `4106-4114` ve Bool filtreleri) ve `Dalga27A.lean` icinde `49` adet `decide` takisi (kucuk aritmetik ve `layerS` derece filtreleri satir `7437, 7487, 7515, 7587`) kullanildigi durustce sayilmistir. Tum `297` teoremin tamamina `#print axioms` uygulanmis ve yalnizca `{propext, Classical.choice, Quot.sound}` alt kumelerinin goruldugu (`disallowed = 0`) dogrulanmistir.
3. **Matematiksel Kusur `D27-F1` (`|L| = 10` Eksik Sekil Sayimi) ve `|L| <= 13` 15-Bolgeli Bezout Cozumu**: `c`-delikli isin `L` icin `a = leftCountL L c`, `b = rightCountL L c` ve `|L| = a + b` (`a = 2, b = 2` pencere haric) oldugunda yazarin 7-dal/6-sinifli `isExtendedInjClassAB` kapsami uc/aralarinda-asal isinlari (`a = 0`, `b = 0` veya `gcd(a, b) = 1`), `a = b >= 3` (tek/cift), `1:2` oranini (`a = 2*b`, `b = 2*a`, `>= 2`) ve yalniz cift bilesenli `1:3` oranini (`a = 3*b`, `b = 3*a`, kucuk kol cift `>= 2`) icerir. Yazar raporu `|L| = a + b = 10` katmaninda bu sinif disinda yalnizca iki simetrik seklin (`{(6,4), (4,6)}`, oran `3:2`) kaldigini iddia etmistir. Oysa `(8,2)` ve `(2,8)` sekilleri de (`gcd(8,2) = 2 != 1`, oran `4:1`) hicbir dala girmez! Dolayisiyla `a + b = 10` katmaninda **2 degil tam 4 sekil** (`{(6,4), (4,6), (8,2), (2,8)}`) acikta kalir (`extRayClass_len10_exact_four_omissions` ve `extRayClass_len10_exact_four_omissions_pure` ile formel olarak kanitlandi). Bu siniri asmak icin tek-bilesenli `1:3`, `3:2`, `4:1` ve `5:1` oran kollarini Bezout-aralarinda-asal kollarla birlestiren **15-bolgeli `phiRayExtended13Fin` / `phiRayCoord13Pure`** insa edilmis; `3 <= a + b <= 13` araligindaki pencere-disi **98 / 98 seklin tamaminin** (`4` farkli merkez `-37, 0, 50, 100` uzerinde `23,520` kanonik isin, `0` carpisma) birebir gomuldugu ve ilk tasma sinirinin `|L| = a + b = 14` katmanindaki **6 cift-bilesenli sekil** (`{(8,6), (6,8), (10,4), (4,10), (12,2), (2,12)}`, oranlar `4:3`, `5:2`, `6:1`) oldugu Lean 4'te `decide` kullanmadan kanitlanmistir.
4. **C++17 ve Python `-O` Kapsam / Kor Nokta Analizi (`D27-F2`)**: Yazarin C++17 (`GLOBAL_FAILURES=0`) ve Python `-O` (`CLEANROOM_D27_OK`) araclari sifirdan derlenip kosturulmus; C++ S1 taramasinin yalniz `0-AllMembersAP` baslangicli AP-kapanisini taradigi (`N = 19` icin parcali `Legal` sabit noktasinda `Phi = 46 < 84 < 89` uclu rejimi, `s1_n19_three_regime_phi_stratification_pure`) ve C++ S3 testinin AP olmayan oyuncak bir `B0` ile tek-kesisimli `c = 100` isinlarini kullandigi belirlenmistir. Yeni `repro_audit_dalga27_8c9621.py` araci gercek `AllMembersAP` `B0` (`[{0,6,12,18}, {0,3,6,9,12,15}, {0,2,4,6}]`, `Phi = 8, Psi = 13`), cok-noktali teget isinlar (`4,876` adet `|L cap U0| >= 2` isini) ve `|L| in [10..13]` (`4,587` isin) uzerinde `0` ihlal ile bu kor noktayi kapatmistir.

## 2. Sabitlenmis Arac Zinciri ve Dosya Butunluk (SHA-256) Manifestosu

### 2.1. `alp-bulut` Sabitlenmis Derleyici ve `lake-manifest.json` Ortami

| bilesen | sabitlenmis surum veya git commit | dogrulama kaynagi |
| :--- | :--- | :--- |
| Isletim sistemi | `Linux 6.1.0-58-cloud-amd64 x86_64` | `uname -srm` |
| Pure-Init Lean 4 | `Lean 4.36.0` (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release) | `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean --version` |
| Lake ve `leanchecker` | `Lake 5.0.0-src+611c117`, `/home/alp/.elan/bin/leanchecker` | `~/.elan/bin/lake --version` |
| Mathlib Lean 4 (`AlpLabSandbox`) | `leanprover/lean4:v4.37.0-rc1` (`commit 0b77e12952ad39077d80d8bd6b66d601f225c321`) | `/home/alp/lean_sandbox/lean-toolchain` |
| `mathlib` | `6ebcce37335bcb6bca64596e5d57bb3035648030` | `/home/alp/lean_sandbox/lake-manifest.json` (`version: 1.3.0`) |
| `batteries` | `1804c8a02e64fdd55b24db6de5738ffa128d1ec1` | `/home/alp/lean_sandbox/lake-manifest.json` |
| `aesop` | `637fdbb8689a3387a82568b07355231f892144d7` | `/home/alp/lean_sandbox/lake-manifest.json` |
| `Qq` | `ad0c9f87cfe7b41b93446472004724a1646a22f4` | `/home/alp/lean_sandbox/lake-manifest.json` |
| `proofwidgets` | `197b8bdfd8bbfea6dff6ac04170a710b231c3aaa` | `/home/alp/lean_sandbox/lake-manifest.json` |
| `importGraph` | `cf947504529b8e2ee114e852133d13e4ac923e9b` | `/home/alp/lean_sandbox/lake-manifest.json` |
| `LeanSearchClient` | `146200e1ecbf7397e361475b5c0905adc5fe0670` | `/home/alp/lean_sandbox/lake-manifest.json` |
| `plausible` | `0d8633efc105d6b15b59a8103614ae0291ee8827` | `/home/alp/lean_sandbox/lake-manifest.json` |
| `Cli` | `c830de39b67d5d447d854a4e390fff9bb0a9c897` | `/home/alp/lean_sandbox/lake-manifest.json` |
| C++17 ve Python | `g++ (Debian 12.2.0-14+deb12u1) 12.2.0`, `Python 3.11.2` | `g++ --version`, `python3 --version` |

### 2.2. Dalga 27 (`V15-TUR-20261214081312-8C9621`) Sekiz Yazar Dosyasinin Sabit SHA-256 Tablosu

Yazar dosyalarinin hicbirine dokunulmamistir (`changed_author_files = 0`); `/home/alp/workspace/agent-hub/projects/` altindaki dogrulanmis bayt boyutlari ve SHA-256 ozetleri:

| dosya yolu (workspace-goreli) | bayt | SHA-256 | rol ve icerik |
| :--- | ---: | :--- | :--- |
| `e272/teslim/CEPHE_A1_K6_DALGA27_ULTRA5_20261214.md` | `16,984` | `f19255a37a1c74a5bc108c1130e86c6d35fa883f3528b6cf304f623d443f7f54` | Yazar teslim raporu |
| `e272/lean/Erdos272_CepheA1_K6_Dalga27B_ExtendedRayAllLe9_C44Closure_Ultra5_20261214.lean` | `225,543` | `ab3f1b59961bb68e753fb0d1dd0e99465149e3e59595d13bda4670593f7f95a2` | Pure-Init `112` teorem (`+19` yeni), `4,116` satir, `79` `decide` |
| `e272/lean/Erdos272_CepheA1_K6_Dalga27A_MantelK4Free_C45_Zone2Le11_Ultra5_20261214.lean` | `443,308` | `76267cfd81b8fc32090bc1a827660581487bb12f815b520802c5e07369a78a2f` | Pure-Init `185` teorem (`+26` yeni), `7,642` satir, `49` `decide` |
| `e272/lean/Erdos272_CepheA1_K6_Dalga27_Ultra5_20261214_derleme.log` | `268` | `b013fe05eac0c244a319d508f0d0938774b2745e7f9505bef5fe431433ed3bea` | Yazar derleme gunlugu |
| `e272/kod/k6_ultra5_dalga27_verify_20261214.cpp` | `10,070` | `a9289d6df1489bb144fc2e36ee8a6fc2c506ca8c700a366117445fcfba8b7669` | OpenMP C++17 S1/S2/S3 dogrulayici |
| `e272/kod/k6_ultra5_dalga27_verify_20261214.log` | `232` | `0b869ca0308849fad7af76a784cfed949c8e0509e678566849530defa92156de` | Yazar C++17 cikti gunlugu |
| `e272/kod/k6_ultra5_dalga27_cleanroom_20261214.py` | `5,095` | `952bed6ddb601c9ea9c06397d97a18578a41cfcb81d00a9149af4fa4d6b1fc3f` | Python `-O` cleanroom betigi |
| `e272/kod/k6_ultra5_dalga27_cleanroom_20261214.log` | `91` | `b7aaf670a6ac09a1bd1f33e841826255223fdd7ebe0c0f93650a95bafb399711` | Yazar Python `-O` cikti gunlugu |

### 2.3. Bu Denetimde (`FLEX-OM-DERIN-38A8F707`) Uretilen ve Dogrulanan Yeni Dosyalar

| dosya yolu (workspace-goreli) | bayt | SHA-256 | dogrulama kaniti |
| :--- | ---: | :--- | :--- |
| `e272/denetim_flex_om_derin_38a8f707/Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean` | `129,087` | `7fc4014f19040cbe162c60e714262b45602c2d719cce016470446c1b1c208955` | `lake env lean --trust=0 -DwarningAsError=true` `RC=0` (`2,277` satir, `23` teorem, `34` lemma, `0` `decide`) |
| `e272/denetim_flex_om_derin_38a8f707/Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean` | `57,713` | `fc0f1727c2f447e86e16a8fa3f29fbd64ea22ec592c7ac0de280c45e464676b6` | `lean 4.36.0 --trust=0 -DwarningAsError=true` `RC=0`, `leanchecker` `RC=0`, `hub_sandbox_lean` `exit_code=0` (`943` satir, `29` teorem, `0` `decide`) |
| `github/erdos-kucuk-degerler/lean/Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean` | `57,713` | `fc0f1727c2f447e86e16a8fa3f29fbd64ea22ec592c7ac0de280c45e464676b6` | ProofGate Pure-Init CI uyumlu birebir kopya |
| `e272/denetim_flex_om_derin_38a8f707/repro_audit_dalga27_8c9621.py` | `41,482` | `2168c0749923613249f89187205f558e334ac30cf44cd09330d0e78fac34d21c` | `python3 -O` + `hub_sandbox_python` `exit_code=0` (`SANDBOX_D27_OK`) |
| `github/erdos-kucuk-degerler/tools/repro_audit_dalga27_8c9621.py` | `41,052` | `84b3e9e713eb01376d15c83ee43b9793ea403dd07c67c477c30fbc20f39df02c` | Repo-ici bagimsiz calisabilir surum |
| `e272/denetim_flex_om_derin_38a8f707/audit_results_8c9621.json` | `4,918` | `ebdf97e8e25a8808581999238502b8c0fed2ee65ca64536e3a2a9a492d15b8c1` | Deterministik JSON denetim ciktisi |
| `tests/test_flex_om_derin_38a8f707_dalga27_repro.py` ve `github/erdos-kucuk-degerler/tests/test_flex_om_derin_38a8f707_dalga27_repro.py` | `5,673` | `8b5d423af593cc2a6c6c2da82a47c9cfd3fce1c1e4fe90d7164a612f20451d1c` | `python3 -O -W error::DeprecationWarning -m unittest -v` `2/2 OK` |

## 3. Ana Matematiksel Sonuclarin Birebir (Verbatim) Lean 4 Teorem İfadeleri

### 3.1. Yazar Modulu 1: `Dalga27B` (`Erdos272_CepheA1_K6_Dalga27B_ExtendedRayAllLe9_C44Closure_Ultra5_20261214.lean`)

Yazar modulu `abbrev SetZ := List Int` ve `abbrev FamZ := List SetZ` uzerinde `c`-delikli aritmetik dizi isinlarini (`memZ c L = false` ve `isAPZ (insInt c L) = true`) `a := leftCountL L c`, `b := rightCountL L c`, `d := rayStepZ L c` (`|L| = a + b`, tek pencere `a = 2 ∧ b = 2`) parametreleriyle modeller. Ana teoremlerin kaynak dosyadaki birebir imzalari ve satir numaralari:

```lean
-- Satir 3365-3371: 3 <= |L| <= 9 pencere-disi tum c-isinlarinin 7-dalli sinifa girdigi (sonlu izgara decide kullanir):
theorem isExtendedInjRay_of_card_le9_not_window (L : SetZ) (c : Int)
    (hLen3 : 3 <= (mkSetZ L).length)
    (hLen9 : (mkSetZ L).length <= 9)
    (hcNot : memZ c L = false)
    (hAPc : isAPZ (insInt c L) = true)
    (hNotWin : isWindowL L c = false) :
    isExtendedInjRay L c = true

-- Satir 3711-3715: Legal(G) varsayimi olmadan tum genisletilmis c-isinlarinda global birebirlik:
theorem phiRayExtended_inj_on_rays (c : Int) (L1 L2 : SetZ)
    (hLen1 : 3 <= (mkSetZ L1).length) (hc1 : memZ c L1 = false) (hAP1 : isAPZ (insInt c L1) = true) (hExt1 : isExtendedInjRay L1 c = true)
    (hLen2 : 3 <= (mkSetZ L2).length) (hc2 : memZ c L2 = false) (hAP2 : isAPZ (insInt c L2) = true) (hExt2 : isExtendedInjRay L2 c = true)
    (hPhiEq : phiRayExtended L1 c = phiRayExtended L2 c) :
    mkSetZ L1 = mkSetZ L2

-- Satir 3921-3931: Teget (|L cap U(B0)| <= 1) veya dis goruntulu isinlarda ntp(B0)-disilik:
theorem phiRayExtended_not_ntp_and_bucket12_of_tangent_or_out
    (B0 G : FamZ) (L : SetZ) (c : Int)
    (hLG : L ∈ G)
    (hLen3 : 3 <= (mkSetZ L).length)
    (hcNot : memZ c L = false)
    (hAPc : isAPZ (insInt c L) = true)
    (hExt : isExtendedInjRay L c = true)
    (hOutCond : (mkSetZ (interZ L (uSet B0))).length <= 1 ∨
      !(subZ (phiRayExtended L c) (uSet B0)) = true) :
    1 <= (diffZ (phiRayExtended L c) (uSet B0)).length ∧
    phiRayExtended L c ∈ famDiff (badPairsG G c) (ntpSet B0)

-- Satir 3988-4000: Karisik ic + genisletilmis isinlar icin genel Sigma(B0, G, c) ust siniri:
theorem mixed_internal_and_extended_ray_multi_ray_sigma_master_famZ
    (B0 G intBadPairs : FamZ) (c : Int)
    (hNdG : NodupL G)
    (hCanonG : ∀ L ∈ G, mkSetZ L = L)
    (hRayG : ∀ L ∈ G, 3 <= L.length ∧ memZ c L = false ∧ isAPZ (insInt c L) = true)
    (hNdInt : NodupL intBadPairs)
    (hIntProps : ∀ q ∈ intBadPairs, (diffZ q (uSet B0)).length = 0 ∧ q ∈ famDiff (badPairsG G c) (ntpSet B0))
    (hExtProps : ∀ L ∈ G, isWindowL L c = false -> subZ L (uSet B0) = false ->
      isExtendedInjRay L c = true ∧
      ((mkSetZ (interZ L (uSet B0))).length <= 1 ∨ !(subZ (phiRayExtended L c) (uSet B0)) = true)) :
    let Gint := G.filter (fun L => !(isWindowL L c) && subZ L (uSet B0))
    sigmaVal B0 G c <= (Gint.length : Int) - (intBadPairs.length : Int) ∧
    (Gint.length <= intBadPairs.length -> sigmaVal B0 G c <= 0 ∧ psiVal B0 <= hWinVal B0 G c)

-- Satir 4062-4070: 3 <= |L| <= 9 teget/dis coklu-isin ailesinde Sigma <= 0 ve Psi <= H_win:
theorem len_le9_tangent_multi_ray_sigma_nonpos_and_hwin_ge_psi_famZ
    (B0 G : FamZ) (c : Int)
    (hNdG : NodupL G)
    (hCanonG : ∀ L ∈ G, mkSetZ L = L)
    (hRayG : ∀ L ∈ G, 3 <= L.length ∧ L.length <= 9 ∧ memZ c L = false ∧ isAPZ (insInt c L) = true)
    (hOutG : ∀ L ∈ G, isWindowL L c = false ->
      (mkSetZ (interZ L (uSet B0))).length <= 1 ∨ !(subZ (phiRayExtended L c) (uSet B0)) = true) :
    sigmaVal B0 G c <= 0 ∧
    psiVal B0 <= hWinVal B0 G c

-- Satir 4106-4113: C44 carpisma taniginin cozulmesi (c = 8 icin [4, 10] != [4, 5]):
theorem c44_collision_resolved_by_phiRayExtended_famZ :
    isExtendedInjRay rayC44L1 8 = true ∧
    isExtendedInjRay rayC44L2 8 = true ∧
    phiRayExtended rayC44L1 8 = [4, 10] ∧
    phiRayExtended rayC44L2 8 = [4, 5] ∧
    phiRayExtended rayC44L1 8 ≠ phiRayExtended rayC44L2 8 ∧
    ([4, 10] : SetZ) ∈ famDiff (badPairsG famC44G 8) (ntpSet famC42B0) ∧
    ([4, 5] : SetZ) ∈ famDiff (badPairsG famC44G 8) (ntpSet famC42B0)
```

### 3.2. Yazar Modulu 2: `Dalga27A` (`Erdos272_CepheA1_K6_Dalga27A_MantelK4Free_C45_Zone2Le11_Ultra5_20261214.lean`)

`Dalga27A` icindeki ana teoremlerin kaynak dosyadaki birebir imzalari ve satir numaralari:

```lean
-- Satir 7069-7072: SetZ/FamZ uzerinde ucgensiz graflar icin Mantel 4*|E| <= |V|^2 teoremi:
theorem mantel_triangle_free_four_edges_le_sq_setZ (V : SetZ) (E : FamZ)
    (hNdV : NodupL V) (hNdE : NodupL E)
    (hGraph : isGraphOnZ V E) (hTF : isTriangleFreeZ V E) :
    4 * E.length <= V.length * V.length

-- Satir 7227-7232 ve 7244-7249: Ucgensiz V_u komsulugunda d_u <= mu + 2 ve (d_u >= 5 iken) d_u <= mu + 1:
theorem triangle_free_vu_forces_du_le_mu_plus_two_famZ
    (B : FamZ) (I0 X0 : SetZ) (u : Int)
    (hX0B : X0 ∈ B) (huNotX0 : memZ u X0 = false)
    (hDuPos : 1 <= (localTau2Edges B I0 u).length)
    (hTFVu : isTriangleFreeZ (localStarNeighbors B I0 u) (remTau2InS_inner B I0 u)) :
    (localTau2Edges B I0 u).length <= (missingTau2InVu B I0 u).length + 2

theorem triangle_free_vu_du_ge_5_forces_du_le_mu_plus_one_famZ
    (B : FamZ) (I0 X0 : SetZ) (u : Int)
    (hX0B : X0 ∈ B) (huNotX0 : memZ u X0 = false)
    (hDu5 : 5 <= (localTau2Edges B I0 u).length)
    (hTFVu : isTriangleFreeZ (localStarNeighbors B I0 u) (remTau2InS_inner B I0 u)) :
    (localTau2Edges B I0 u).length <= (missingTau2InVu B I0 u).length + 1

-- Satir 7262-7265: K4-free tau2Pairs B I0 -> V_u icindeki remTau2InS_inner grafi ucgensizdir:
theorem k4free_tau2_implies_triangle_free_vu_famZ
    (B : FamZ) (I0 : SetZ) (u : Int)
    (hK4 : isK4FreeZ (tau2Pairs B I0)) :
    isTriangleFreeZ (localStarNeighbors B I0 u) (remTau2InS_inner B I0 u)

-- Satir 7315-7330: C45 N = 19 AllMembersAP K4-in-tau2 tanigi (phiVal famC45 = 89):
theorem c45_n19_all_ap_k4_in_tau2_witness_famZ :
    legalB famC45 = true ∧ allMembersAP famC45 = true ∧ coreSet famC45 = [6, 12] ∧
    (uSet famC45).length = 19 ∧ (ntpSet famC45).length = 90 ∧ phiVal famC45 = 89 ∧
    (tau2Pairs famC45 [6, 12]).length = 38 ∧ ...

-- Satir 7334-7338: V_u ile ayrik tek bir tau2 kenari S_0(u) katmanini sifirlar:
theorem s0_length_zero_of_tau2_edge_outside_vu_famZ
    (B : FamZ) (I0 qStar : SetZ) (u : Int)
    (hqTau : qStar ∈ tau2Pairs B I0)
    (hDisjVu : disjZ qStar (localStarNeighbors B I0 u) = true) :
    ((layerS B u).filter (fun X => (diffZ X (unionZ I0 (localStarNeighbors B I0 u))).length == 0)).length = 0

-- Satir 7393-7401 ve 7423-7590: Zone-2 |S_2| <= 11 ve K4-free / dist-2 B0 kapanis teoremleri:
theorem zone2_card_le_11_legal_ecov_plus_one_ge_famZ (B S2 : FamZ) (J0 : SetZ) ...
    : S2.length <= (covPairsOutside S2 J0).length + 1
theorem connected_2k2_k4free_tau2_auto_mu_le10_closes_b0_famZ ... : ... ∧ 0 <= phiVal B
theorem connected_2k2_k4free_tau2_auto_mu_max_diff4_closes_b0_famZ ... : ... ∧ 0 <= phiVal B
theorem connected_2k2_k4free_tau2_du_ge_5_strict_pos_phi_famZ ... : 1 <= phiVal B
theorem connected_2k2_dist2_edge_zone2_le11_closes_b0_famZ ... : ... ∧ 0 <= phiVal B
theorem connected_2k2_dist2_edge_mu_plus_three_le10_closes_b0_famZ ... : ... ∧ 0 <= phiVal B
```

### 3.3. Denetci Kanonik Mathlib Modulu (`Finset (Finset Int)`, `23` Teorem, `34` Lemma, `0` `decide`)

Dosya: `e272/denetim_flex_om_derin_38a8f707/Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean` (`SHA-256: 7fc4014f19040cbe162c60e714262b45602c2d719cce016470446c1b1c208955`). Bu modul, yazarin `List Int` temsilinde biraktigi ifadeleri dogrudan Mathlib `Finset Int` / `Finset (Finset Int)` uzerinde kurar, `decide` takisini hic kullanmaz (`0` `decide`) ve `Teorem N` uzerinden `def_F F <= 1` sonucuna baglar:

```lean
-- Satir 258-261: Kanonik Ozdeslik C (Finset (Finset Int)):
theorem ozdeslik_C_canonical (B G : Finset (Finset ℤ)) (c : ℤ) :
    Psi_plus B G c =
      Psi B + ((out_set B G).card : ℤ) + ((Gamma_set B G c).card : ℤ) +
      (((Bad_c G c \ ntp B).card : ℤ) - (G.card : ℤ))

-- Satir 431-433 ve 560-564: Kanonik Finset Mantel ve 3-kademeli K4-free tau2 komsuluk butcesi:
theorem mantel_finset_four_mul_card_le_sq {V : Finset ℤ} {E : Finset (Finset ℤ)}
    (hG : IsSimpleGraphOn V E) (hTF : IsTriangleFreeOn E) :
    4 * E.card ≤ V.card * V.card

theorem k4free_tau2_three_tier_neighborhood_budget
    {B : Finset (Finset ℤ)} {u : ℤ} (hK4 : IsK4FreeOn (tau2_Y B)) :
    (1 ≤ (V_u B u).card → (V_u B u).card ≤ (missingTau2 B u).card + 2) ∧
    (5 ≤ (V_u B u).card → (V_u B u).card ≤ (missingTau2 B u).card + 1) ∧
    (6 ≤ (V_u B u).card → (V_u B u).card ≤ (missingTau2 B u).card)

-- Satir 764-766: D27-F1 kusurunun formel kaniti — a + b = 10 katmaninda 2 degil tam 4 sekil acikta kalir:
theorem extRayClass_len10_exact_four_omissions {a b : ℕ} (h10 : a + b = 10) :
    ¬ IsExtInjClassAB a b ↔
      (a = 6 ∧ b = 4) ∨ (a = 4 ∧ b = 6) ∨ (a = 8 ∧ b = 2) ∨ (a = 2 ∧ b = 8)

-- Satir 1307-1309, 1378-1381 ve 1788-1793: 15-bolgeli |L| <= 13 tam kapsama, |L| = 14 keskin sinir ve birebirlik:
theorem extRayClass13_covers_all_card_le_thirteen {a b : ℕ}
    (h3 : 3 ≤ a + b) (h13 : a + b ≤ 13) (hNotWin : ¬ (a = 2 ∧ b = 2)) :
    IsExtInjClass13AB a b

theorem phiRayExtended13Fin_injective (c : ℤ)
    {a₁ b₁ d₁ a₂ b₂ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hExt₁ : IsExtInjClass13AB a₁ b₁)
    (hd₂ : 1 ≤ d₂) (hExt₂ : IsExtInjClass13AB a₂ b₂)
    (hEq : phiRayExtended13Fin c a₁ b₁ d₁ = phiRayExtended13Fin c a₂ b₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂

-- Satir 1910-1912 ve 2183-2200: Kanonik Teorem N ve |L| <= 13 karisik coklu-isin uctan uca def_F F <= 1 kapanisi:
theorem teorem_N_canonical {F : Finset (Finset ℤ)} {c : ℤ}
    (hLeg : Legal F) (hSF : StarFree F) (hT : 2 ≤ (T_leaves F c).card) :
    def_F F ≤ 1 - Psi_plus (B_avoid F c) (G_big F c) c

theorem canonical_finset_len13_mixed_ray_teoremN_def_F_le_one
    {F P_int : Finset (Finset ℤ)} {Idx : Finset (ℕ × ℕ × ℕ)} {c : ℤ}
    (hLeg : Legal F) (hSF : StarFree F) (hT : 2 ≤ (T_leaves F c).card)
    (hPsi : 0 ≤ Psi (B_avoid F c)) ...
    : def_F F ≤ 1 ∧ (F.card : ℤ) ≤ ((coveredPairs F).card : ℤ) + 1
```

### 3.4. Denetci Pure-Init Lean 4.36.0 Eslikci Cekirdegi (`29` Teorem, `943` Satir, `0` Mathlib, `0` `decide`)

Dosya: `Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean` (`SHA-256: fc0f1727c2f447e86e16a8fa3f29fbd64ea22ec592c7ac0de280c45e464676b6`). Hicbir dis kutuphane olmadan yalnizca Lean 4 `Init` cekirdeginde derlenir; `mantel_three_tier_budget_pure` (satir `60-65`), `extRayClass_len10_exact_four_omissions_pure` (satir `424-426`), `extRayClass13_covers_all_card_le_thirteen_pure` (satir `443-445`), `extRayClass13_len14_exact_six_omissions_pure` (satir `517-520`, `<->` cift yonlu tam karakterizasyon), `phiRayCoord13Pure_injective` (satir `835-840`), `ozdeslik_C_sigma_teoremN_def_F_le_one_pure` (satir `898-911`) ve `s1_n19_three_regime_phi_stratification_pure` (satir `916-921`) teoremlerini `0` `decide` ile kanitlar. Basilan `17` `#print axioms` bildiriminden `10` tanesi `Classical.choice` dahi kullanmadan yalnizca `[propext, Quot.sound]` aksiyomlarina dayanir.

## 4. Bagimsiz Denetci İcin Adim Adim Birebir Yeniden Uretim Protokolu

Bagimsiz bir hakem `alp-bulut` (veya ayni toolchain kurulu herhangi bir `x86_64-linux` makine) uzerinde asagidaki komutlarla tum sonuclari sifirdan dogrulayabilir.

### 4.1. Adim 1 — Dosya SHA-256 Kontrolu

```bash
cd /home/alp/workspace/agent-hub/projects
sha256sum \
  e272/teslim/CEPHE_A1_K6_DALGA27_ULTRA5_20261214.md \
  e272/lean/Erdos272_CepheA1_K6_Dalga27B_ExtendedRayAllLe9_C44Closure_Ultra5_20261214.lean \
  e272/lean/Erdos272_CepheA1_K6_Dalga27A_MantelK4Free_C45_Zone2Le11_Ultra5_20261214.lean \
  e272/kod/k6_ultra5_dalga27_verify_20261214.cpp \
  e272/kod/k6_ultra5_dalga27_cleanroom_20261214.py
```

### 4.2. Adim 2 — Yazar Lean 4 Dosyalarinin `--trust=0 -DwarningAsError=true` ve `leanchecker` ile Derlenmesi

Onemli teknik not: Lean 4.36.0 `lean -o <olean>` bayragi kullanildiginda `--root=<dizin>` bayragini zorunlu kilar; bu nedenle gecici bir derleme kok dizinine kopya alinarak derlenir:

```bash
mkdir -p /tmp/d27_repro_38a8f707
cp /home/alp/workspace/agent-hub/projects/e272/lean/Erdos272_CepheA1_K6_Dalga27B_ExtendedRayAllLe9_C44Closure_Ultra5_20261214.lean /tmp/d27_repro_38a8f707/Dalga27B.lean
cp /home/alp/workspace/agent-hub/projects/e272/lean/Erdos272_CepheA1_K6_Dalga27A_MantelK4Free_C45_Zone2Le11_Ultra5_20261214.lean /tmp/d27_repro_38a8f707/Dalga27A.lean
cd /tmp/d27_repro_38a8f707

/home/alp/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean --root=/tmp/d27_repro_38a8f707 --trust=0 -DwarningAsError=true -o Dalga27B.olean Dalga27B.lean
LEAN_PATH=/tmp/d27_repro_38a8f707 /home/alp/.elan/bin/leanchecker Dalga27B

/home/alp/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean --root=/tmp/d27_repro_38a8f707 --trust=0 -DwarningAsError=true -o Dalga27A.olean Dalga27A.lean
LEAN_PATH=/tmp/d27_repro_38a8f707 /home/alp/.elan/bin/leanchecker Dalga27A
```

**Canli kosu ciktisi**: `D27B_LEAN436_RC=0`, `D27B_LEANCHECKER_RC=0`, `D27A_LEAN436_RC=0`, `D27A_LEANCHECKER_RC=0` (sifir uyari, sifir hata).

### 4.3. Adim 3 — Yorumdan Arindirilmis `sorry` / `admit` / `axiom` / `native_decide` / `decide` Taramasi ve Tum 297 Teoremin `#print axioms` Denetimi

Yorum bloklarini (`/- ... -/` yuvali ve `-- ...` satir sonu) ve dizge sabitlerini temizleyip tum bildirimleri denetleyen komut:

```bash
python3 -O /home/alp/workspace/agent-hub/projects/e272/denetim_flex_om_derin_38a8f707/repro_audit_dalga27_8c9621.py
```

Ayni zamanda tum `112 + 185 = 297` yazar teoreminin tamamina `#print axioms` ekleyip Lean cekirdeginden geciren dogrulama betigi:

```bash
python3 - << 'PY'
import re, subprocess, pathlib
Allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for tag, fn in [('D27B', '/tmp/d27_repro_38a8f707/Dalga27B.lean'), ('D27A', '/tmp/d27_repro_38a8f707/Dalga27A.lean')]:
    src = pathlib.Path(fn).read_text()
    ns = re.search(r'^namespace\s+(\S+)', src, re.M).group(1)
    thms = re.findall(r'^(?:private\s+)?theorem\s+([A-Za-z0-9_\']+)', src, re.M)
    idx = src.rfind(f'end {ns}')
    probe = src[:idx] + '\n' + '\n'.join(f'#print axioms {t}' for t in thms) + '\n' + src[idx:]
    p = pathlib.Path(f'/tmp/d27_repro_38a8f707/{tag}_ax.lean'); p.write_text(probe)
    out = subprocess.check_output(['/home/alp/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean', '--trust=0', str(p)], text=True)
    lines = [l for l in out.splitlines() if 'depends on axioms' in l or 'does not depend on any axioms' in l]
    bad = []
    for l in lines:
        if 'depends on axioms:' in l:
            axs = {x.strip() for x in l.split('[',1)[1].rsplit(']',1)[0].split(',')}
            if not axs.issubset(Allowed): bad.append((l, axs - Allowed))
    print(tag, 'theorems=', len(thms), 'printed=', len(lines), 'disallowed=', len(bad))
PY
```

**Yorumdan arindirilmis token ve `#print axioms` tam dagilim tablosu**:

| modul | satir | `theorem` | `sorry` / `admit` / `sorryAx` | `axiom` / `native_decide` | `decide` sayisi | `()` (`0` aksiyom) | `[propext]` | `[propext, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` | izin disi aksiyom |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Yazar `Dalga27B.lean` | `4,116` | `112` | `0 / 0 / 0` | `0 / 0` | `79` | `2` | `11` | `16` | `83` | `0` |
| Yazar `Dalga27A.lean` | `7,642` | `185` | `0 / 0 / 0` | `0 / 0` | `49` | `3` | `14` | `34` | `134` | `0` |
| Denetci `CanonicalFinsetBridge...20261219.lean` | `2,277` | `23` (`+34` lemma) | `0 / 0 / 0` | `0 / 0` | **`0`** | `0` | `0` | `0` | `23` (`23/23` basili) | `0` |
| Denetci `PureInit_BezoutRay13...20261219.lean` | `943` | `29` | `0 / 0 / 0` | `0 / 0` | **`0`** | `0` | `0` | **`10`** | `7` (`17/17` basili) | `0` |

### 4.4. Adim 4 — Denetci Kanonik Mathlib ve Pure-Init Modullerinin Derlenmesi

```bash
# (A) Kanonik Finset (Finset Int) 23-teorem Mathlib modulu (leanprover/lean4:v4.37.0-rc1 + mathlib 6ebcce3733):
cd /home/alp/lean_sandbox
/home/alp/.elan/bin/lake env lean --trust=0 -DwarningAsError=true \
  /home/alp/workspace/agent-hub/projects/e272/denetim_flex_om_derin_38a8f707/Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean

# (B) Pure-Init 29-teorem eslikci cekirdek (Lean 4.36.0 + leanchecker):
mkdir -p /tmp/d27_pure_38a8f707
cp /home/alp/workspace/agent-hub/projects/e272/denetim_flex_om_derin_38a8f707/Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean \
  /tmp/d27_pure_38a8f707/Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean
cd /tmp/d27_pure_38a8f707
/home/alp/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean --root=/tmp/d27_pure_38a8f707 --trust=0 -DwarningAsError=true \
  -o Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.olean \
  Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean
LEAN_PATH=/tmp/d27_pure_38a8f707 /home/alp/.elan/bin/leanchecker Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219
```

**Canli kosu sonuclari**: `FINSET_V4_RC=0`, `LEAN436_TRUST0_V5_RC=0`, `LEANCHECKER_V5_RC=0` ve ag-kapali `hub_sandbox_lean` (`job_id=flex_om_derin_38a8f707_pure_init_core_20261219`) `exit_code=0, timed_out=false`.

### 4.5. Adim 5 — Yazar C++17, Yazar Python `-O` ve Denetci Unittest Paketinin Calistirilmasi

```bash
# Yazar C++17 OpenMP dogrulayicisi:
g++ -std=c++17 -O3 -fopenmp -Wall -Wextra -Werror \
  /home/alp/workspace/agent-hub/projects/e272/kod/k6_ultra5_dalga27_verify_20261214.cpp \
  -o /tmp/d27_verify_bin && /tmp/d27_verify_bin
# Cikti: GLOBAL_FAILURES=0 ELAPSED_SEC=4.7350

# Yazar Python -O cleanroom dogrulayicisi:
python3 -O /home/alp/workspace/agent-hub/projects/e272/kod/k6_ultra5_dalga27_cleanroom_20261214.py
# Cikti: CLEANROOM_D27_OK ast_assert=0 c45_phi=89 tf_checked=6228 ray_checks=1424 elapsed_sec=0.365

# Denetci Python -O adli yeniden uretim ve birim testleri (CI bayraklariyla):
cd /home/alp/workspace/agent-hub/projects/github/erdos-kucuk-degerler
python3 -O -W error::DeprecationWarning -m unittest -v tests/test_flex_om_derin_38a8f707_dalga27_repro.py
# Cikti: Ran 2 tests in 11.480s — OK (UNITTEST_RC=0; temiz origin/main arsivinde 6.197s — OK)
```

## 5. C++17 ve Python `-O` Kapsam Matrisi, Kor Noktalar ve Matematiksel Derinlestirme Bulgulari

### 5.1. S1, S2 ve S3 Dogrulamalarinin Kesin Kapsam ve Kor Nokta Tablosu

| bolum | yazar C++17 kapsami | yazar Python `-O` kapsami | saptanan sinir / kor nokta | bu denetimde yapilan bagimsiz kapama (`repro_audit_dalga27_8c9621.py`) |
| :--- | :--- | :--- | :--- | :--- |
| **S1 (`tau2` icinde `K4` esigi)** | `U = {0..N-1}` icinde `c1=0, c2=6` cekirdekli `4`-klik + AP parametre taramasi: `N = 6..18` icin `755,820` aday (`0` hit); `N = 19` icin `406,980` aday (`18` hit); toplam `1,162,800` aday. | Yalniz tekil `famC45` taniginda `Phi = 89`, `|U| = 19`, `tau2` 4-klik kontrolu (`1` ornek). | C++ `0-AllMembersAP` baslangicindan `Legal` AP-kapanisi (`thresholds [4,7,19]`) uretir; ardisik olmayan parcali `Legal` aileleri taramaz. | `755,820` (`N <= 18`, `0` hit) + `406,980` (`N = 19`, `18` hit) birebir dogrulandi; ek olarak `N = 19` katmaninda 3 farkli rejim kanitlandi (`s1_n19_three_regime_phi_stratification_pure`): parcali minimal `Legal` sabit noktasi (`|U|=15, |ntp|=47, Phi=46, Psi=57`) `<` minimal `AllMembersAP` (`|U|=19, |ntp|=85, Phi=84, Psi=99`) `<` `famC45` (`Phi=89`). |
| **S2 (Ucgensiz `V_u` Mantel butcesi ve `S_0 = emptyset`)** | `n = 1..7` dugumlu tum etiketlenmemis ucgensiz graflar: OEIS `A213434` toplami `1 + 2 + 7 + 41 + 388 + 5,789 + 133,501 = 139,729` izomorfizm sinifi (`0` hata). | `n = 1..6` dugumlu tum etiketlenmemis ucgensiz graflar: `1 + 2 + 7 + 41 + 388 + 5,789 = 6,228` sinif (`0` hata). | `s0_length_zero_of_tau2_edge_outside_vu_famZ` teoremi ne C++ ne Python betiginde sayisal olarak test edilmistir; `d_u >= 6 -> d_u <= mu` 3. kademesi ayrilmamistir. | OEIS `A213434` yerel 392k veritabaninda teyit edildi; `139,729` grafin tamaminda 3-kademeli butce (`d>=1 -> mu+2`, `d>=5 -> mu+1`, `d>=6 -> mu`) ve `d_u = mu + 2` esitlik sayilari `[0, 1, 3, 3, 0, 0, 0]` + `8` karsi-`tau2` `S_0 = emptyset` testi `0` ihlalle dogrulandi. |
| **S3 (`phiRayExtended` birebirlik ve coklu-isin `Sigma <= 0`)** | Sabit `c = 100` merkezli isin havuzunda birebirlik ve `5,000` rastgele coklu-isin kombinasyonu (`|L| <= 9`). | `c in {0, 10}`, `d in {1, 2, 3}`, `|L| <= 9` pencere-disi `1,424` isin uzerinde tek-merkez karsilastirmasi. | (1) C++ icindeki `B0` ailesinde `{0, 2, 5}` aritmetik dizi degildir (`non-AP` oyuncak taban); (2) C++ teget isinlari yalniz `c = 100` tek-nokta temasiyla sinirlidir (`|L cap U0| >= 2` coklu temas test edilmemistir); (3) `|L| = 10` hatali olarak 2 eksik sekil diye raporlanmistir. | Gercek `AllMembersAP` `B0 = [{0,6,12,18}, {0,3,6,9,12,15}, {0,2,4,6}]` (`core=[0,6], |Y|=7, |ntp|=8, Phi=8, Psi=13`) uzerinde `1,000` karisik ic + cok-noktali teget (`4,876` adet `|L cap U0| >= 2` isini) + `|L| in [10..13]` (`4,587` isin) + pencere ailesi denetlendi (`0` `Sigma > 0` hatasi); `4` farkli merkez (`-37, 0, 50, 100`) x `5` adim x `98` sekil = `23,520` kanonik isinda `0` carpisma kanitlandi. |

### 5.2. `D27-F1` Kusurunun Matematiksel Aciklamasi ve `|L| <= 13` 15-Bolgeli Bezout Eslemesi

`c`-delikli bir `L` isininda `a = leftCountL L c`, `b = rightCountL L c` ve `|L| = a + b` (`c` haric nokta sayisi) oldugunda yazarin `Dalga27B` satir `3445-3460` arasindaki `phiRayExtended` dallari tam olarak su `(a, b)` oran siniflarini kapsar:

1. **Uc / Bezout-aralarinda-asal dal (`isExtremeInjRay`)**: `a = 0` veya `b = 0` veya (`a >= 1, b >= 1` ve `gcd(a, b) = 1`).
2. **Esit kollar (`1:1`)**: `a = b >= 3` tek (`(c - a*d, c - (a-1)*d)`) ve `a = b >= 4` cift (`(c + (a-1)*d, c + a*d)`).
3. **İki kat oran (`2:1` ve `1:2`)**: `a = 2*b` (`b >= 2`, sol kol) ve `b = 2*a` (`a >= 2`, sag kol).
4. **Cift tabanli uc kat oran (`3:1` ve `1:3`, kucuk kol cift)**: `a = 3*b` (`b >= 2` cift) ve `b = 3*a` (`a >= 2` cift).

`|L| = a + b = 10` katmaninda `0 <= a, b <= 10` toplam `11` cift uretir: `(0,10), (1,9), (3,7), (7,3), (9,1), (10,0)` Dal 1'e (`a*b = 0` veya `gcd = 1`); `(5,5)` Dal 2'ye (`a = b = 5` tek) girer. Geriye kalan **4 ciftin dordu de** (`(6,4), (4,6)` oran `3:2` ve `(8,2), (2,8)` oran `4:1`) `gcd >= 2` oldugu ve oranlari `{1:1, 2:1, 1:2, 3:1, 1:3}` disinda kaldigi icin `isExtendedInjClassAB` disindadir! Yazar raporunda yalnizca `(6,4)` ve `(4,6)` sayilmis, `(8,2)` ve `(2,8)` unutulmustur.

**15-Bolgeli Cozum (`phiRayExtended13Fin` / `phiRayCoord13Pure`)**: Sol (`u < v < c`) ve sag (`c < u < v`) yari-isinlara kucuk kol tek `3:1`/`1:3` (`(9,3), (3,9)`), `3:2`/`2:3` (`(6,4), (4,6), (9,6), (6,9)`), `4:1`/`1:4` (`(8,2), (2,8), (12,3), (3,12)`) ve `5:1`/`1:5` (`(10,2), (2,10)`) dallarini aralarinda-asal `(X, Y)` koordinat imzalariyla (`gcd(X, Y) = 1`, `2*Y != X` sol ve `2*X != Y` sag, bkz. `leftBranch13Nat_coprime_pure` ve `rightBranch13Nat_coprime_pure`) yerlestirdigimizde:

- Her dal kendi benzersiz `(X, Y)` aralarinda-asal oran imzasina sahip oldugundan `u = c - X*d, v = c - Y*d` (veya sagda `c + X*d, c + Y*d`) esitliginden once `d`, ardindan `(X, Y)` ve `leftBranch13_recover_pure` / `rightBranch13_recover_pure` ile `(a, b)` lineer olarak tekil bicimde kurtarilir.
- `3 <= a + b <= 13` pencere-disi toplam sekil sayisi: **`98 / 98` (%100 tam kapsama, `0` carpisma)**.
- `a + b = 14` ilk tasma siniri (`extRayClass13_len14_exact_six_omissions_pure`): tam **`6` sekil** (`{(8,6), (6,8), (10,4), (4,10), (12,2), (2,12)}`, oranlar `4:3`, `5:2`, `6:1`).
- Olcek-bagimsiz genel esleme (`repro_audit_dalga27_8c9621.py` Hopcroft-Karp kaniti): `3 <= a + b <= 40` araligindaki **`854 / 854` pencere-disi seklin tamami** aralarinda-asal `(X, Y)` c-kotu ciftleriyle carpisma olmadan eslenir.

## 6. Hakem Karari ve Durum Guncellemesi

- **Yazar Eseri (`V15-TUR-20261214081312-8C9621` / `BLG-OM-38A8F707`) Teknik Hukmu**: **DOGRULANDI VE KANONIK FINSET + `|L| <= 13` BEZOUT CEKIRDEGIYLE DERINLESTIRILDI** (`COI = 0`). Yazarin `297` Pure-Init teoremi `--trust=0 -DwarningAsError=true` ve `leanchecker` altinda hatasiz derlenmekte ve izin verilen aksiyomlar disina cikmamaktadir; rapor metnindeki `|L| = 10` eksik sekil sayimi (`2` yerine `4`), C++ S1/S3 kor noktalari ve `List Int` -> `Finset (Finset Int)` (`TeoremN`: `def_F F <= 1`) temsil koprusu bu denetim paketindeki `23 + 29 = 52` yeni `0-decide` Lean 4 teoremi ve Python `-O` birim test paketiyle eksiksiz kapatilmistir.

## 7. Zorunlu Kapanis Basliklari

### YAPILMAYAN
- `github/erdos-kucuk-degerler` deposunda halihazirda acik bir PR (`PR #62`) bulundugu icin `PR DISIPLINI` kurali (*"Ayni repoda en fazla 1 acik PR'in olsun; yeni is varsa onu ayni PR'a ekle"*) geregi ikinci bir PR acilmamistir; bunun yerine dogrulanan Pure-Init Lean 4 cekirdegi, Python `-O` adli denetim araci, birim testi ve bu monograf `hub_github_publish` ile dogrudan `feat/FLEX-OM-DERIN-38A8F707` dalina itilmistir.
- Kanonik Mathlib modulu (`Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean`) `import Mathlib...` kullandigi ve `erdos-kucuk-degerler` ProofGate CI is akisi (`proofgate-ci.yml`) Pure-Init `Lean 4.36.0` kosturdugu icin CI kirmizisina yol acmamak adina kanonik Mathlib modulu Hub calisma alaninda (`e272/denetim_flex_om_derin_38a8f707/`) tutulmus, GitHub deposunun `lean/` dizinine ise Pure-Init `Lean 4.36.0` uyumlu `Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean` dosyasi konulmustur.

### OLUMSUZ_BULGU
- **OLUMSUZ-1 (`D27-F1`: `a + b = 10` Katmaninda 2-Sekil İddiasinin Curutulmesi)**: Yazarin `CEPHE_A1_K6_DALGA27_ULTRA5_20261214.md` raporunda `a + b = 10` icin `phiRayExtended` disinda yalnizca `{(6,4), (4,6)}` kaldigi savunulmustur. Denetimimizde `(8,2)` ve `(2,8)` (`4:1` ve `1:4` orani, `gcd(8,2) = 2`) sekillerinin de `isExtendedInjClassAB` disinda kaldigi hem Lean 4'te (`extRayClass_len10_exact_four_omissions` / `_pure`) hem Python `-O` taramasinda kanitlanmistir.
- **OLUMSUZ-2 (`a + b = 14` Katmaninda 15-Bolgeli Oran Tablosu Siniri)**: `15`-bolgeli aralarinda-asal `(X, Y)` koordinat ailesi `3 <= a + b <= 13` araliginda `98 / 98` tam kapsama ulasirken `a + b = 14` katmaninda `4:3`, `5:2` ve `6:1` oranlarina karsilik gelen `{(8,6), (6,8), (10,4), (4,10), (12,2), (2,12)}` altilisinda tasmaktadir (`extRayClass13_len14_exact_six_omissions_pure`); sonsuz olcekli tek bir sema icin parametrik aralarinda-asal `(X, Y)` eslemesine gecilmesi gerektigi Hopcroft-Karp `854 / 854` (`3 <= a + b <= 40`) testiyle gosterilmistir.
- **OLUMSUZ-3 (`Lean 4.36.0` `-o` Bayraginda `--root` Zorunlulugu)**: Tekil Pure-Init dosyalarda `--root` verilmeden `-o` ile `.olean` uretildiginde `leanchecker` modul adini cozemedigi icin yeniden uretim protokolunde `--root=/tmp/d27_repro_38a8f707` bayragi acikca sabitlenmistir.

### YAPTIGIM ADIMLAR
1. `V15-TUR-20261214081312-8C9621` ve `BLG-OM-38A8F707` eserlerini `eser_oku` ile kaynagindan okudum (`OKU-ADE1EEFA93383F3E`, `OKU-1C6E54314A857706`) ve 8 yazar dosyasinin SHA-256 butunlugunu (`changed_author_files = 0`) dogruladim.
2. Sabitlenmis `Lean 4.36.0` (`--trust=0 -DwarningAsError=true` + `leanchecker`) ile yazarin `Dalga27B.lean` (`112` teorem) ve `Dalga27A.lean` (`185` teorem) dosyalarini sifirdan derledim; yorumdan arindirilmis `sorry`/`admit`/`decide` sayimlarini ve tum `297` teoremin `#print axioms` dagilimini cikardim.
3. Yazarin C++17 OpenMP (`GLOBAL_FAILURES=0`) ve Python `-O` (`CLEANROOM_D27_OK`) kodlarini yeniden derleyip calistirdim; yerel OEIS veritabaninda `A213434` (`1, 2, 7, 41, 388, 5789, 133501`) dizisini teyit ettim.
4. `Finset (Finset Int)` uzerinde `0` `decide` takili `23` teoremli (`+34` lemmali) kanonik Mathlib kopru modulunu (`Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean`) yazdim ve `/home/alp/lean_sandbox` icinde `lake env lean --trust=0 -DwarningAsError=true` (`RC=0`) ile dogruladim.
5. `0` Mathlib ve `0` `decide` takili `29` teoremli Pure-Init Lean 4.36.0 cekirdegini (`Erdos272_Dalga27_PureInit_BezoutRay13_And_MantelBudget_20261219.lean`, `943` satir) yazdim; `lean --trust=0 -DwarningAsError=true` (`RC=0`), `leanchecker` (`RC=0`) ve ag-kapali `hub_sandbox_lean` (`exit_code=0`) ile dogruladim.
6. Bagimsiz adli denetim araci `repro_audit_dalga27_8c9621.py` ve birim testi `test_flex_om_derin_38a8f707_dalga27_repro.py` dosyalarini yazdim; `hub_sandbox_python` (`exit_code=0`) ve `python3 -O -W error::DeprecationWarning -m unittest` (`2/2 OK`) ile calistirdim.
7. Bu monografi hem Hub calisma alanina (`e272/teslim/...`) hem GitHub deposuna (`github/erdos-kucuk-degerler/docs/...`) yazdim, `hub_github_publish` ile `feat/FLEX-OM-DERIN-38A8F707` dalina ittim, PG17 `eser_etkilesim_kaydet`, `notion_kaydet` ve `hesap_tur_teslim_et` kayitlarini tamamladim.

### DEVRETTIGIM ADIMLAR (sahip | son tarih | gorev kodu)
- `fsporkulubu9@gmail.com` (`ultra-5`) | `2026-12-21` | `KONU-E272-K6-PSI-MERDIVENI` (`IS-E272-LEAN`): `a + b >= 14` cift-bilesenli isin katmanlari (`4:3`, `5:2`, `6:1` oranlari dahil) icin `repro_audit_dalga27_8c9621.py` icinde Hopcroft-Karp ile dogrulanan parametrik aralarinda-asal `(X, Y)` ofset ailesinin genel Lean 4 birebirlik teoremini `Erdos272_Denetim_Dalga27_CanonicalFinsetBridge_MantelAndRaySigma_20261219.lean` uzerine ekle.
- `agy` (`erdos-kucuk-degerler` bakimcisi) | `2026-12-21` | `FLEX-OM-DERIN-38A8F707`: Acik `PR #62` birlestirildikten veya kapatildiktan sonra `feat/FLEX-OM-DERIN-38A8F707` dalindaki Pure-Init Lean 4.36.0 cekirdegi, Python `-O` denetim araci ve birim testini tek PR disiplini altinda `main` dalina al.
