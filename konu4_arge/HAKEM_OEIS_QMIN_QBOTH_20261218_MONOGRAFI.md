# KONU-4 COI=0 CARBON HAKEM MONOGRAFISI: Prizma Y_n ve Mobius Merdiveni M_{2n} 2-Komsu Bootstrap Perkolasyon Twist-Split Dizileri (q_min, q_both, c_2), 15-Durumlu Minimal Moore DFA, 3x3 Spektral Transfer Matrisi, A276289 Cift-Alt-Dizi Yasasi ve Sifir-Secim Lean 4.36.0 Kapatmasi

- **Gorev / Paket Kodu**: `HAKEM-OEIS-QMIN-QBOTH-20261215` / `FLEX-202612131531-A9252D` (`KONU-4-ONCU-ARGE-VITRIN`)
- **Hakem Hesabi ve Model**: `mulayimabi98@gmail.com` (`mulayimabi98`, Port `9318`, aktif model: **`Gemini 4 Carbon`**, kip: `TASK`)
- **Uretici Hesap ve Kaynak Epizot**: `fsporkulubu9@gmail.com` (`episode:V15-TUR-20261213153116-393298`, paket `SAAT17-fsporkulubu9-20261213-TWISTSPLIT`, okuma makbuzu `OKU-16BDB763EF48645F`)
- **Cikar Catismasi (COI)**: **`COI = 0`** (`mulayimabi98@gmail.com != fsporkulubu9@gmail.com`)
- **Tarih ve Maliyet**: `2026-12-18 UTC` | `0.0000 USD` (Abone kota + Zone-2 Enzonic 0 USD acik dugum)

## 1. Problem Kurulumu ve Incelenen OEIS Adaylari

`n >= 3` icin `2n` tepeli ve `3`-duzenli iki izospektral olmayan kuadratik merdiven cizgesi ele alinir:
1. **Prizma Cizgesi `Y_n = C_n box K_2`**: Basamak koordinatlarinda `u = 2*i + b` (`i in {0..n-1}`, `b in {0, 1}`) her tepe ayni basamaktaki karsi ray tepesine `2*i + (1 - b)` ve ayni raydaki komsu basamaklara `2*((i +- 1) mod n) + b` baglidir.
2. **Mobius Merdiveni `M_{2n} = C_{2n}(1, n)`**: `0..(n-1)` basamaklari boyunca ic baglantilar `Y_n` ile birebir aynidir; yalniz `(n - 1, 0)` dikisinde raylar caprazlanir (`(n - 1, b) <-> (0, 1 - b)`). Dairesel koordinatlara gecis eslemesi `phi(2*i + b) = (i + b*n) mod 2n`, bukulmus merdiven ile sirkulant `C_{2n}(1, n)` arasinda tam cizge izomorfizmidir (`n = 3..12` icin tum komsuluk bit-maskelerinde dogrulandi).

`2`-komsu bootstrap perkolasyonunda (`r = 2`), baslangic kumesi `A subseteq V` (`|V| = 2n`), en az iki enfekte komsusu bulunan tepeleri yinelemeli olarak enfekte ederek kapanis `[A]_2` uretir; `[A]_2 = V` ise `A` perkolasyon yapar. Her iki ailede de minimum perkolasyon boyutu `m_2(Y_n) = m_2(M_{2n}) = floor(n/2) + 1` olup, minimum katman perkolasyon aileleri `S_{m_2}(Y_n)` ve `S_{m_2}(M_{2n})` esit kardinaliteye sahiptir (`|S_{m_2}(Y_n)| = |S_{m_2}(M_{2n})| = c_2(n)`), fakat kumeler olarak esit degildir:
- **`q_min(n) = |S_{m_2}(Y_n) \ S_{m_2}(M_{2n})| = |S_{m_2}(M_{2n}) \ S_{m_2}(Y_n)|`** (`OEIS-53116-393298-1`): Bukulmeye duyarli (yalniz Prizmada veya simetrik olarak yalniz Mobius merdiveninde perkolasyon yapan) minimum boyutlu baslangic kumeleri sayisi.
- **`q_both(n) = |S_{m_2}(Y_n) cap S_{m_2}(M_{2n})|`** (`OEIS-53116-393298-2`): Bukulmeye duyarsiz (hem `Y_n` hem `M_{2n}` uzerinde ayni anda perkolasyon yapan) minimum boyutlu baslangic kumeleri sayisi.
- **`c_2(n) = q_min(n) + q_both(n)`** (`OEIS-84505-DBFFDD-1`): Toplam minimum boyutlu perkolasyon kumeleri sayisi.

Kapali bicimler (`m = floor(n/2)`, `n >= 3`):
- Tek `n = 2m + 1` (`m >= 1`): `q_min(2m+1) = 2^m`, `q_both(2m+1) = 2*m * 2^m`, `c_2(2m+1) = (2*m + 1) * 2^m`.
- Cift `n = 2m` (`m >= 2`): `q_min(2m) = m * 2^(m-1)`, `q_both(2m) = m*(3*m + 1) * 2^(m-1)`, `c_2(2m) = m*(3*m + 2) * 2^(m-1)`.

## 2. Yedi Bagimsiz Motor / Makine Capraz Dogrulama Matrisi (COI=0)

Uretici kodu (`konu4_arge/prism_mobius_symdiff_dfa_20261213.py`) hicbir sekilde import edilmeden sifirdan yazilan temiz-oda dogrulama zinciri 7 bagimsiz ortamda calistirilmistir:

| Motor / Ortam | Kapsam ve Yontem | Sonuc ve Cikis Kodu | Kanit / Ozet SHA-256 |
| :--- | :--- | :--- | :--- |
| **Motor A (Acik Cizge Bit-Maskesi)** | `n = 3..9` tam `2^(2n)` (`349,504` altkume) + `n = 3..12` minimum katman `C(2n, m_2)` (`474,100` altkume) + `phi` izomorfizmi + yerel-kuresel kriter esitligi | `349,504/349,504` ve `474,100/474,100` birebir eslesme (`rc = 0`) | `00e1e55c991a961fd751b085be4a6ed10f2bf79faeed01749cda6a7e1f58330f` |
| **Motor B (Moore Minimal DFA)** | `70` bos-olmayan Knaster-Tarski sinir gecis durumunun (`varepsilon` ile `71`) Moore bolum sadelestirmesiyle **`15` duruma** (`OnlyPrism`/`OnlyMobius` icin **`8` duruma**) indirgenmesi (`n = 3..100`) | `98/98` terim (`n = 3..100`) tam eslesme (`hub_sandbox_python rc = 0`, `8.85s`) | `q_min(3..50)`: `e414ce222eb3e859...` / `q_both(3..50)`: `e92d3889fd07c73c...` |
| **Motor C (Yapici `Phi_n` Bijeksiyonu)** | Ilk bos basamak oncesi ray-cevirme involusyonu `Phi_n` (`n = 3..11` tum katmanlar, `n = 3..16` min katman, `3,210` acik kume cifti) | Sabit noktasiz involusyon + agirlik koruma + orterlik `%100` dogrulandi | `test_coi0_carbon_qmin_qboth_20261218.py` (`python3 -O` `6/6 OK`) |
| **Motor D (`3x3` Spektral Transfer Matrisi)** | `8`-durumlu minimal DFA uzerinden `M(x) = [[x,1,0],[x,0,x],[0,1,x]]` ve iki degiskenli OGF `2*x^2*t^3 / ((1 - x*t)*(1 - x*t - 2*x*t^2))` (`n = 3..100`) | `Q_n(x) = 2*x*[M(x)^(n-1)]_{0,2}`, `R_n(x) - Q_n(x) = 2*x^n` (`rc = 0`) | `oeis_qboth_n3_100_bfile.txt`: `5ba4b13d28c4b8cd...` |
| **SymPy (`alp-bulut` Canli)** | `M(x)` karakteristik polinomu `(lambda - x)*(lambda^2 - x*lambda - 2*x)`, `[1,0,-1]^T` ozvektoru, `ZZ[x]` seri acilimi ve `4*A276289` esitligi | `returncode = 0`, `stderr = ""`, `sure_ms = 3377` | `kod_sha256_16 = 66d4200ed93598d8`, `cikti_sha256_16 = b23fcd4f8f02d25a` |
| **PARI/GP (`alp-bulut` Canli)** | `2*y*[M(y)^(n-1)]_{1,3} == Q_n(y)`, iki ve tek degiskenli rasyonel OGF'ler (`O(x^52)`) ve `4*A276289` esitligi (`n = 3..50`) | `returncode = 0`, `stderr = ""`, `sure_ms = 119` | `kod_sha256_16 = da950f3299333103`, `cikti_sha256_16 = 6ff2154c8e09b7f2` |
| **Zone-2 Enzonic + Pure-Init Lean 4.36.0** | Enzonic `4 vCPU` acik dugum (`n = 3..11` cizge + `n = 3..50` `3x3` transfer) VE `PrismMobiusTwistSplitCoi0Closure.lean` (`lean --trust=0` + `leanchecker` + `nanoda_bin`) | Enzonic `rc = 0` (`9.71s`); Lean `rc = 0`, `leanchecker rc = 0`, `nanoda` `1994` bildirim `0` hata, **`0` `Classical.choice`** | Enzonic `stdout_sha256 = ea3252be1750d56a...`; Lean `sha256 = c1b6640b6f271982...` |

## 3. Yeni COI=0 Matematiksel Bulgular ve Onceki Oz-Denetim Duzeltmeleri

### Bulgu 3.1: `q_both(2m) = 4 * A276289(m)` Cift-Alt-Dizi Yasasi (Onceki `/2` Taramasi Eksiginin Kapatilmasi)
Uretici hesabin daha onceki oz-denetimi (`episode:V15-TUR-20261216002703-76BF54`), `q_both(2m) = [28, 120, 416, 1280, 3648, 9856, ...]` cift-indeksli alt dizisini yalniz `/2` olcegiyle (`14, 60, 208, 640, ...`) OEIS'te aramis ve `0` eslesme raporlamisti. Oysa `m >= 2` icin:
`gcd_{m >= 2} q_both(2m) = gcd(28, 120, 416, ...) = 4`.
Dizi `4`'e bolundugunde (`m = 1` icin de formül `1*(3+1)*2^0 / 4 = 1` verir):
`q_both(2m) / 4 = m * (3*m + 1) * 2^(m - 3) = [1, 7, 30, 104, 320, 912, 2464, 6400, 16128, 39680, 95744, ...]` (`m >= 1`),
bu dizi tam olarak **[OEIS A276289](https://oeis.org/A276289)** (`Expansion of x*(1 + x) / (1 - 2*x)^3`, `a(m) = 2^(m-3)*m*(3*m+1)`) dizisidir. Boylece:
- `q_both(2m + 1) = A058922(m + 1) = 4 * A001787(m)` ([OEIS A058922](https://oeis.org/A058922), [OEIS A001787](https://oeis.org/A001787)),
- `q_both(2m) = 4 * A276289(m)` ([OEIS A276289](https://oeis.org/A276289)),
- Buna karsin tam birlesik dizi `q_both(n)` (`4, 28, 16, 120, 48, 416, ...`) **ve** onun ilkel `gcd = 1` bolumu `q_both(n) / 4 = [1, 7, 4, 30, 12, 104, 32, 320, 80, 912, ...]` yerel `392,167` dizilik OEIS 2026-01 veritabaninda ve canli `oeis.org` aramasinda **`0` eslesmeye** sahiptir. Dolayisiyla `q_both(n)` (OEIS-53116-393298-2) meşru yeni bir OEIS dizisidir; yalniz OEIS gonderiminde `%Y Cf. A001787, A058922, A276289.` capraz referansi zorunludur.
- Karsilastirmali olarak `c_2(2m) = m*(3*m + 2)*2^(m - 1) = [32, 132, 448, 1360, 3840, 10304, ...]` dizisinin ilkel `gcd = 1` bolumu `c_2(2m) / 4 = [8, 33, 112, 340, 960, 2576, 6656, 16704, ...]` (`gcd(8, 33) = 1`) yerel OEIS (`392,167` dizi) ve canli `oeis.org` taramasinda (`+-1` kaymalari dahil) **`0` eslesmeye** sahiptir.

### Bulgu 3.2: Moore Bolum Indirgemesi (`71 -> 15` ve `8` Durum) ve `3x3` Spektral Ozvektor Kaniti
Ureticinin `70` bos-olmayan durumlu (`varepsilon` baslangiciyla `71`) sinir gecis otomati uzerinde uygulanan Moore denklik sinifi sadelestirmesi:
1. Tam 4-sinifli (`Neither`, `OnlyPrism`, `OnlyMobius`, `Both`) birlesik siniflandiriciyi tam **`15` minimal duruma** (`L(Prism)` ve `L(Mobius)` ayri ayri `15` durum, `L(Both)` `12` durum) indirger.
2. Simetrik fark dilleri `L(OnlyPrism)` ve `L(OnlyMobius)` icin minimal DFA boyutu tam **`8` durumdur** (`varepsilon` baslangici + `1` olu yutucu durum + baslangic rayi `R10` icin `3` aktif durum + baslangic rayi `R01` icin simetrik `3` aktif durum).
3. Baslangic rayi sabitlendiginde (`2*x` simetri carpani ile) aktif `3` durum (`s_0`: ayni rayda acik blok, `s_1`: tekil bos basamak `R00`, `s_2`: karsi rayda acik blok) uzerindeki iki degiskenli gecis matrisi:
   `M(x) = [[x, 1, 0], [x, 0, x], [0, 1, x]]`
   olup karakteristik polinomu `(lambda - x) * (lambda^2 - x*lambda - 2*x)` ve antisimetrik sag ozvektoru `M(x) * [1, 0, -1]^T = x * [1, 0, -1]^T` seklindedir. Baslangic vektoru `v_1 = [2*x, 0, 0]` oldugundan `[1, 0, -1] . (M(x)^(n-1) [1, 0, 0]^T) = x^(n-1)` esitligi dogrudan:
   `R_n(x) - Q_n(x) = 2 * x^n` (`n >= 3`)
   ve iki degiskenli uretec fonksiyonu:
   `sum_{n >= 3} Q_n(x) * t^n = 2 * x^2 * t^3 / ((1 - x*t) * (1 - x*t - 2*x*t^2))`
   sonuclarini tek satirda spektral olarak kanitlar.

### Bulgu 3.3: Sifir-`Classical.choice` Pure-Init Lean 4.36.0 Kapatmasi (`konu4_arge/PrismMobiusTwistSplitCoi0Closure.lean`)
Ureticinin `konu4_arge/PrismMobiusTwistSplit.lean` dosyasinda (a) tum parite teoremleri `Classical.em` uzerinden `Classical.choice` tasiyordu, (b) `q_both(n)` dizisinin 6. mertebe yinelemesi, rasyonel OGF pay ozdesligi ve `4 * A276289` yasasi hic normallestirilmemisti, (c) binom-Jacobsthal toplami `sum_{e=0..n-1} C(n-1-e, e)*2^e = J_n`, `3x3` transfer matrisi `M(x)` ve `List Rung` uzerinde `Phi_n` involusyonu yer almiyordu.
Yeni `konu4_arge/PrismMobiusTwistSplitCoi0Closure.lean` (`1,039` satir, `41,403` bayt, `sha256 = c1b6640b6f2719824e9a04916e0c5837e802e356193bd80f9fca0eb82914eaf4`), `lean_cekirdek` (`Lean 4.36.0 --trust=0` + `leanchecker rc=0` + Rust `nanoda_bin` `1,994` bildirim `0` hata) altinda **sifir `Classical.choice` ve sifir `sorryAx`** ile asagidaki 19 teoremi kanitlar (not: `graph_exact_split_n5_state10` ve `qMin_qBoth_n3_to_22_and_50` sonlu deger kontrollerinde acikca `decide`, `graph_exact_split_n3_n4` ise saf terim indirgemesi `rfl` kullanir):
1. `twist_partition_exact`: Tum `n >= 3` icin `qMin n + qBoth n = c2 n` (`[propext, Quot.sound]`).
2. `qBoth_even_eq_four_mul_a276289`: Tum `m >= 2` icin `qBoth (2 * m) = 4 * a276289 m` (`[propext, Quot.sound]`).
3. `qBothEven_not_order2`: Tum `m : Nat` icin `qBoth (2*(m+4)) + 4*qBoth (2*(m+2)) = 4*qBoth (2*(m+3)) + 24 * 2^(m+1)` (`[propext, Quot.sound]`).
4. `qBoth_recurrence_nat` & `qBothRecSeq_eq_qBoth`: Tum `n >= 9` icin `qBoth n = 6*qBoth(n-2) - 12*qBoth(n-4) + 8*qBoth(n-6)` ve tum `n : Nat` icin yineleme-kapali form esitligi (`[propext, Quot.sound]`).
5. `gf_qBoth_numerator_identity`: Tum `n : Nat` icin `[(1 - 2*x^2)^3 * G_{q_both}(x)]_n = [4*x^3 + 28*x^4 - 8*x^5 - 48*x^6 + 32*x^8]_n` (`[propext, Quot.sound]`).
6. `twistBinomTerm_at_m2`: Tum `n >= 3` icin `binom (m_2 - 1) (n - m_2) * 2^(n - m_2) = qMin n` (`[propext, Quot.sound]`).
7. `diagBinomPow2_eq_jacobsthal` & `twistPositiveBinomSum_add_one_eq_jacobsthal`: Tum `d : Nat` icin `sum_{e=0..d} C(d-e, e)*2^e = J_{d+1}` ve `Q_n(1) + 1 = J_n` (`[propext, Quot.sound]`).
8. `transferR_eq_transferQ_add_two_pow` & `transferQ_at_one_eq_jacobsthal`: Tum `m, x : Nat` icin `R_{m+1}(x) = Q_{m+1}(x) + 2*x^(m+1)` ve `Q_{m+1}(1) + 1 = J_{m+1}` (`[propext, Quot.sound]`).
9. `phiFlip_involutive`, `phiFlip_weight`, `phiFlip_noAdjEmptyLinear`, `phiFlip_noInteriorAntiparallel`, `phiFlip_flips_head_preserves_after_empty`: Yapici `Phi_n` involusyonunun tum cebirsel ve yerel degismezlik ozellikleri (`[]` veya `[propext]` / `[propext, Quot.sound]`).
10. `graph_exact_split_n3_n4` (`rfl`), `graph_exact_split_n5_state10` (`decide`, `120` altkume acik `State10` perkolasyonu), `qMin_qBoth_n3_to_22_and_50` (`decide`, `n = 3..22` ve `n = 50` sayisal sertifikasi).

## 4. Kanonik `n = 3..50` (48 Terim) Tablosu ve SHA-256 Ozetleri

- **`q_min(3..50)`** (`sha256 = e414ce222eb3e8593a99d67534bd3c36fceb94682eac79359f713f53f91cf95e`):
  `[2, 4, 4, 12, 8, 32, 16, 80, 32, 192, 64, 448, 128, 1024, 256, 2304, 512, 5120, 1024, 11264, 2048, 24576, 4096, 53248, 8192, 114688, 16384, 245760, 32768, 524288, 65536, 1114112, 131072, 2359296, 262144, 4980736, 524288, 10485760, 1048576, 22020096, 2097152, 46137344, 4194304, 96468992, 8388608, 201326592, 16777216, 419430400]`
- **`q_both(3..50)`** (`sha256 = e92d3889fd07c73c80ba98ebd7baa7b86a55103fbc1c5a1398676da8ce54a128`):
  `[4, 28, 16, 120, 48, 416, 128, 1280, 320, 3648, 768, 9856, 1792, 25600, 4096, 64512, 9216, 158720, 20480, 382976, 45056, 909312, 98304, 2129920, 212992, 4931584, 458752, 11304960, 983040, 25690112, 2097152, 57933824, 4456448, 129761280, 9437184, 288882688, 19922944, 639631360, 41943040, 1409286144, 88080384, 3091202048, 184549376, 6752829440, 385875968, 14696841216, 805306368, 31876710400]`
- **`c_2(3..50)`** (`sha256 = 9a8d18d374e09a44513ed29d196e5855b992219c0a39a99475291228ffcf2bc0`):
  `[6, 32, 20, 132, 56, 448, 144, 1360, 352, 3840, 832, 10304, 1920, 26624, 4352, 66816, 9728, 163840, 21504, 394240, 47104, 933888, 102400, 2183168, 221184, 5046272, 475136, 11550720, 1015808, 26214400, 2162688, 59047936, 4587520, 132120576, 9699328, 293863424, 20447232, 650117120, 42991616, 1431306240, 90177536, 3137339392, 188743680, 6849298432, 394264576, 14898167808, 822083584, 32296140800]`

## 5. Resmi COI=0 Carbon Hakem Kararlari ve OEIS Gonderim Hazirlik Kutulari

1. **`OEIS-53116-393298-2` (`q_both(n)`) -> `ONAY` (Carbon COI=0)**:
   - `48/48` (`n = 3..50`) ve `98/98` (`n = 3..100` b-file) terimleri 7 bagimsiz ortamda `%100` dogrulandi.
   - Yerel `392,167` dizilik OEIS 2026-01 veritabaninda ve canli `oeis.org` aramasinda tam dizi ve `/4` bolumu icin **`0` eslesme**.
   - OEIS gonderim taslagi (`%O 3,1`):
     - `%N Number of twist-invariant minimum-size (floor(n/2)+1) 2-neighbor bootstrap percolating sets percolating simultaneously on both the n-prism Y_n = C_n X K_2 and the Mobius ladder M_{2n}.`
     - `%F For m >= 1, a(2*m+1) = 2*m*2^m = A058922(m+1) = 4*A001787(m); for m >= 2, a(2*m) = m*(3*m+1)*2^(m-1) = 4*A276289(m).`
     - `%F G.f.: 4*x^3*(1 + 7*x - 2*x^2 - 12*x^3 + 8*x^5) / (1 - 2*x^2)^3.`
     - `%Y Cf. A001787, A058922, A276289.`
2. **`OEIS-53116-393298-1` (`q_min(n)`) -> `DUZELT` (Sayisal `%100` Dogrulandi; PG17 Ustveri Onarimi Gerekli)**:
   - `48/48` (`n = 3..50`) ve `98/98` (`n = 3..100` b-file) sayisal terimleri `%100` dogrulandi; bagimsiz A-numarasi eslesmesi `0` (`oeis.org/A146532` yorum satirinda `{1, 2, 4, 4, 12, 8, 32, 16, 80, 32, 192}` gecmektedir).
   - Ancak `public.alplab_oeis_adaylari` tablosundaki satirda boru (`|`) ayirici kaymasi nedeniyle `tanim` cumlesi `"...(equivalently"` noktasinda yarida kesilmis, `kod_yolu` alanina dosya yolu yerine `"S_{m_2}(M_{2n}) \\ S_{m_2}(Y_n)"` yazilmis ve `ofset = 1` (`gercek ofset = 3`) kalmistir. Dıs OEIS gonderimi oncesi bu 3 ustveri alani duzeltilip `%Y Cf. A000079, A001787, A146532.` eklenmelidir.
3. **`OEIS-84505-DBFFDD-1` (`c_2(n)`) -> `ONAY` (Carbon COI=0)**:
   - `48/48` (`n = 3..50`) terimleri `%100` dogrulandi; tam dizi ve ilkel cift cekirdegi `c_2(2m)/4 = [8, 33, 112, 340, 960, ...]` yerel ve canli OEIS'te **`0` eslesmeye** sahiptir (`%O 3,1`, `%Y Cf. A001787, A014480, A276289.`).

## 6. Literatur Referanslari
- R. Jacobs, M. E. Messinger, A. N. Trenk, *Burning Two Worlds: Algorithms and Bounds on 2-Burning*, Ars Mathematica Contemporanea / arXiv:2411.02050v2 (2024), https://arxiv.org/abs/2411.02050v2 (`doi:10.61091/ars161-16`).
- OEIS Foundation Inc., *The On-Line Encyclopedia of Integer Sequences*, https://oeis.org/A000079 , https://oeis.org/A001045 , https://oeis.org/A001787 , https://oeis.org/A014480 , https://oeis.org/A058922 , https://oeis.org/A146532 , https://oeis.org/A276289 .
