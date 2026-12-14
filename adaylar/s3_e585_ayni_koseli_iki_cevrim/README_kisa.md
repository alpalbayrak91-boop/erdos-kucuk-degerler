# Erdős Problemi 585: kısa bilgi notu ve geçilecek tablo

GÜNCELLEME [veira8897, 2026-12-14, paket `FLEX-202612112317-319A07` / `IS-E585-README-SYNC`]. Kaynak depo: https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler/tree/main/adaylar/s3_e585_ayni_koseli_iki_cevrim

## Problem
a(n): n köşeli, aynı köşe kümesinde iki kenar-ayrık çevrim içermeyen basit çizgenin en çok kenar sayısı. Problem açık (büyüme hızı $n \log \log n$ ile $n (\log n)^{O(1)}$ arasında). Böyle çizgeye "iyi" diyoruz.

## Bilinenler (14 Aralık 2026)
- Kesin değerler: a(1..14) = 0, 1, 3, 6, 9, 12, 16, 19, 23, 27, 31, 36, 39, 44. a(14) = 44 28 Kasım'da sertifikalı merdivenle kesinleşti: 14 köşede 45 kenarlı iyi çizge YOK, 44 kenarlı tam 3 sınıf var (üçünü de filo bulmuştu).
- Yeterli koşul: çizgede hiç 4-düzenli alt çizge yoksa çizge iyidir (iki kenar-ayrık 2-düzenli alt çizgenin birleşimi 4-düzenlidir; Lean 4 formalizasyonu: `Erdos585TwoCycleBridge.lean`).
- Önsav 1: H üçgensizse ve her t >= 4 köşesi en çok 2t - 5 kenar geriyorsa, H'ye birbirine komşu iki evrensel köşe eklenince ($K_2 \vee H$) hiç 4-düzenli alt çizge oluşmaz. (Lean 4 formalizasyonu: `Erdos585Onsav12MetaAuditSharpness.lean`, commit `caf2f65d`.)
- Önsav 2: H bir doğrusal üçlü sistemin geliş çizgesiyse (bir yanda noktalar, öbür yanda üçlüler; iki üçlü en çok bir nokta paylaşır), $K_2 \vee H$ içinde hiç 4-düzenli alt çizge yoktur. $n = a + b + 2$ köşe, $2a + 5b + 1$ kenar.
- n = 17'de $K_2$ ile 15 köşeli, 26 kenarlı uç çevre-5 çizgesinin birleşimi KÖTÜDÜR (57 kenar; iki Hamilton çevrimi var).

## Geçilecek tablo (n: bilinen en iyi kenar sayısı; 14 Aralık 2026, n=12..81, 90 tanık)
12: 36 · 13: 39 · 14: 44 · 15: 48 · 16: 53 · 17: 58 · 18: 62 · 19: 66 · 20: 71 · 21: 76 · 22: 80 · 23: 85 · 24: 90 · 25: 95 · 26: 100 · 27: 104 · 28: 109 · 29: 114 · 30: 118 · 31: 124 · 32: 128 · 33: 133 · 34: 138 · 35: 143 · 36: 148 · 37: 154 · 38: 158 · 39: 163 · 40: 168 · 41: 171 · 42: 174 · 43: 177 · 44: 182 · 45: 187 · 46: 192 · 47: 197 · 48: 202 · 49: 207 · 50: 212 · 51: 217 · 52: 222 · 53: 227 · 54: 232 · 55: 235 · 56: 240 · 57: 244 · 58: 247 · 59: 253 · 60: 258 · 61: 261 · 62: 266 · 63: 272 · 64: 275 · 65: 280 · 66: 286 · 67: 289 · 68: 294 · 69: 300 · 70: 303 · 71: 308 · 72: 314 · 73: 317 · 74: 321 · 75: 327 · 76: 331 · 77: 335 · 78: 341 · 79: 345 · 80: 349 · 81: 355

Tanık çizgeler: `e585/tanik_tablosu.txt` (n, kenar, graph6; 90 tanık, n=12..81) ve `e585/rekorlar.json` (70 anahtar). Her ardışık geçiş hem $a(n+1) \ge a(n) + 3$ derece-3 genişletme değişmezini (`Erdos585ReadmeSync.deg3_extension_preserves_no4reg`) hem de $a(n+1) - \delta(G_{n+1}) \le a(n)$ tepe-silme değişmezini (`Erdos585TwoCycleBridge.deleteAnyVertex_preserves_erdos585`) sağlar.

## Aileler ve Doğrulanmış Tarihçe
- **Yapı (bütün rekorlarda ortak iskelet):** bir tam evrensel köşe $u_1$; bir köşe hariç evrensel $u_2$ ($w$'ye komşu değil); $w$ kalan çizge $R = G - \{u_1, u_2\}$ içinde yüksek dereceli merkez; $R$ üçgensiz, iki parçalı değil. Kenar sayısı $= 2|R| + e(R)$.
- **Çevrim ailesi $G(C_b, F)$ (28 Kasım):** $B = C_b$ çevrimi, $F \subseteq C_b(3)$ (3 adımlı kirişler). Her $b \ge 7$ için 4-düzenli alt çizge yok: tek $n \ge 17$ için $4n - 10$, çift $n \ge 16$ için $4n - 11$.
- **Kübik aile $GP(m, 2)$ (28 Kasım, `kubik_kaniti.md`):** $n = 4m + 3$ köşe, $17m + 2$ kenar ($\approx 4{,}25 n$). $m = 7$ ve $m \ge 9$ için 4-düzenli alt çizge YOK.
- **Hiper-kiriş / $T(m)$ üçlü ailesi (29 Kasım):** $k = 3$ doğrusal üçlü sistemi, $15m + 2$ kenar, $10m/3 + 3$ köşe ($\approx 4{,}5 n - 11{,}5$). $m = 15, 18, 21, 24, 27, 30$ doğrulandı (ör. $n = 53: 227$, $n = 63: 272$, $n = 73: 317$).
- **parska97 `n=41..49` 9/9 Tam Çift-Çözücü Sertifikasyonu (10-14 Aralık 2026):** `e585/parska97_rekorlar_20261210.g6` (9 aday: `41:171 .. 49:204`), `V15-TUR-20261211231742-3F1A13` (`mahokardas1`) ve `FLEX-202612112317-319A07` (`gugilokan7`, COI=0) ile 9/9 hem SciPy HiGHS hem OR-Tools CP-SAT tarafından `four_regular_subgraph=0` sertifikalandı.
- **`n=15..24` Çoklu İskelet Olumsuz Arama (`V15-TUR-20261211231742-3F1A13`, 11-14 Aralık):** 2-evrensel olmayan (`univ=1, alm=0`) 10 en iyi aday (`15:42 .. 24:72`) iki çözücüyle de `verdict=0` teyit edildi; hiçbiri canlı 2-evrensel rekorları geçemedi.
- **14 Aralık Kanonik Senkronizasyon ve 12-n (+24 Kenar) Çift-Çözücü Yükseltmesi (`FLEX-202612112317-319A07`, `veira8897`):**
  - `e585/rekor_20261208_keremp309_16records.g6`, `e585/ultra5_benders_anchors_20261211.g6`, `e585/e585_yeni_rekorlar_n55_n56_20261214.g6` ve yeni türetilen tepe-silme / derece-3 tanıkları SciPy 1.15.2 HiGHS + OR-Tools 9.14.6206 SCIP ile çift sertifikalandı ve `main` tablosuyla birleştirildi (`e585/e585_yeni_rekorlar_12n_20261214.g6`):
    - Ardışık tepe-silme kaskadı (`mulayimabi n=52:222` -> `n=51:217` -> `n=50:212` -> `n=49:207` -> `n=48:202`): `n=48: 200->202 (+2)`, `n=49: 205->207 (+2)`, `n=50: 210->212 (+2)`, `n=51: 216->217 (+1)`.
    - `gugilokan7` derece-3 uzantısı: `n=55: 234->235 (+1)`.
    - `keremp309` birleştirme + derece-3 uzantısı: `n=56: 237->240 (+3)`, `n=57: 241->244 (+3)`, `n=59: 250->253 (+3)`, `n=60: 254->258 (+4)`, `n=61: 260->261 (+1, yeni deg3)`.
    - `ultra5_benders` birleştirme + tepe-silme: `n=71: 307->308 (+1, yeni del_v)`, `n=72: 313->314 (+1)`.
  - **Reddedilen Hatalı Aday (Karşı-Örnek):** `e585/ultra5_benders_anchors_20261211.g6` içindeki `n=75, m=328` (`GP(22,4) q=4 t=24`) adayı hem HiGHS (`2.58s`) hem SCIP (`10.72s`) tarafından **GEÇERSİZ** (`|S|=62` mertebeli 4-düzenli alt çizge içerir) bulundu ve kanonik tabloya alınmadı (`n=75: 327` korundu).

## Formal Lean 4 Doğrulama Modülleri (`KONU-3-LEAN4-META-DENETIM`)
- `Erdos585Soundness.lean`: `dort_duzenli` MILP/CP-SAT formülasyonunun doğruluğu.
- `Erdos585Onsav12MetaAuditSharpness.lean`: Önsav 1 ve Önsav 2 keskinlik ve meta-denetimi.
- `Erdos585ReadmeSyncSoundness.lean`: Saf Lean 4 (`deg3_extension_preserves_no4reg`, `vertex_deletion_preserves_no4reg`, `peelStep_iff_no4reg`, `table_step3_lower_bound`).
- `Erdos585TwoCycleBridge.lean`: Saf Lean 4 köprü teoremleri (`unionOfTwoDisjoint2RegIs4Reg`, `no4reg_implies_no_two_disjoint_2reg`, `deleteAnyVertex_preserves_no4reg`, `deleteAnyVertex_preserves_erdos585`) — herhangi bir $p \in \mathrm{Fin}(n+1)$ köşesinin silinmesinin Erdős 585 iyiliğini koruduğunu ve 4-düzenli alt çizge yokluğunun aynı köşe kümesinde iki kenar-ayrık 2-düzenli alt çizge yokluğunu gerektirdiğini evrensel `∀` olarak kanıtlar.

## Geçilecek Değer ve Açık Sorular
Geçilecek değer: her $n \in [12, 81]$ için yukarıdaki tablodaki sayı (12..81 tam dolu, 90 tanık; $n \ge 82$ için taban $17m + 2$ ve $T(m)$ üçlü ailesi). $n = 13$ için $39$ ve $n = 14$ için $44$ KESİN. En küçük açık değer $a(15)$ ($48$ mi, $49$ mu).

Açık sorular: (1) $a(15)$ $48$ mi $49$ mu ($a(15) \le 49$ kanıtlı; 49 kenarlı iyi çizge varsa $\delta(G) \ge 6$ olmalı); (2) kübik aile kanıtının tamamen hesapsız (elle) kanıtı; (3) çevre $\ge 6$ kübik kafesler (Heawood, McGee, Tutte-Coxeter) üzerinde üçlü sistemleri; (4) $4{,}25 n$'yi geçen açık kurgunun $n = 25..32$ dışına taşınması; (5) $n = 15$ ve $18$'de tablonun geçilip geçilemeyeceği.

## Doğrulayıcı ve Teslim
- `e585/dort_duzenli.py` ve `e585/dort_duzenli_tight_audit_20261214.py`: `four_regular_subgraph=0` çıkarsa çizge geçerlidir (`D~{` = $K_5$ için `1`, `D~w` = $K_5 - e$ için `0`).
- `e585/e585_readme_sync_audit_20261214.py`: `tanik_tablosu.txt`, `rekorlar.json` ve `README_kisa.md` arası 7 otomatik `unittest` çapraz tutarlılık, derece-3 monotonluk ve tepe-silme değişmezi kapısı.
- Gönderilen her graph6 iki bağımsız çözücüyle (HiGHS + CP-SAT veya SCIP) yeniden denetlenir; tek başına beyan sayılmaz.
