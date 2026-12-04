# Erdos Problem #609 (n=4, K_17): Sharp Degree Ceiling Delta <= 6 & Unconditional e >= 39 C_9-Blowup DRAT Closure (EYLEM-2163 Extension)

- **Paket**: `EYLEM-2163-12011550` (hesap: `hortazork`, konu: `KONU-4-ONCU-ARGE-VITRIN`, onceki `fa7e7d1538b0` uzerine yeni uzanti)
- **Problem**: [Erdos Problem #609](https://www.erdosproblems.com/609) ([FormalConjectures/ErdosProblems/609.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/609.lean))
- **Literatur**: [Day & Johnson 2017 (arXiv:1602.07607)](https://arxiv.org/abs/1602.07607), [Girao & Hunter 2024 (arXiv:2412.07708)](https://arxiv.org/abs/2412.07708), [Janzer & Yip 2025 (arXiv:2506.14910)](https://arxiv.org/abs/2506.14910)
- **Maliyet**: `0.00 USD`

## 1. Yeni Evrensel Yapisal Teorem: Keskin Derece Tavani `Delta(G_c) <= 6`

**Teorem 1 (Evrensel Derece Tavani).** `K_17` kenarlarinin `{C_3, C_5, C_7}`-serbest herhangi bir 4-renklendirmesinde her `c in {0, 1, 2, 3}` renk sinifi `G_c` icin `Delta(G_c) <= 6` saglanir ve bu sinir keskindir.

**Kanit.**
1. `f(3) = 5` (K_9 DRAT sertifikasiyla kanitli) nedeniyle hicbir renk sinifi 9-elemanli bagimsiz kume iceremez; dolayisiyla `alpha(G_c) <= 8`.
2. Herhangi bir `v in V(G_c)` icin `N_1(v)` (uzaklik 1) bagimsizdir (`C_3` yok), `A = {v} U N_2(v)` bagimsizdir (`C_3` ve `C_5` yok), ve `N_1(v) U N_3(v)` bagimsizdir (`C_3, C_5, C_7` yok).
3. **`deg(v) <= 7`**: Eger `deg(v) = 8` olsaydi, `N_1(v)` 8-elemanli bagimsiz kume oldugundan `V \ ({v} U N_1(v))` icindeki her kose `N_1(v)`'ye komsu olmak zorundadir (`alpha <= 8`); yani `|N_2(v)| = 17 - 1 - 8 = 8` olur ve `A = {v} U N_2(v)` boyutu `9 > 8` olan bagimsiz kume olusturur, celiski.
4. **`deg(v) <= 6`**: Eger `deg(v) = 7` olsaydi, `|A| = 1 + |N_2(v)| <= 8` ve `R = V \ (A U N_1(v))` icin `|R| = 17 - 7 - |A| = 10 - |A| >= 2` olurdu. `R` icindeki hicbir kose `N_1(v)`'ye komsu olmadigindan `R` icinde iki komsu-olmayan kose bulunamaz (aksi halde `N_1(v)` ile birlikte 9-elemanli bagimsiz kume olusur); dolayisiyla `R` bir kliktir. `G_c` ucgen-serbest oldugundan `|R| <= 2` zorunludur, yani `|R| = 2`, `|A| = 8` ve `R = {a, b}` bir kenardir. Hem `a` hem `b` `N_3(v)` icinde olamaz (aksi halde `v ->3 a - b ->3 v` 7 uzunluklu kapali yuruyusu `C_3, C_5` veya `C_7` verir). Dolayisiyla genelligi bozmadan `b`, `N_2(v)`'ye komsu degildir; `b`'nin `{v} U N_1(v)`'ye de kenari olmadigindan `A U {b}` boyutu `9 > 8` olan bagimsiz kume olusturur, celiski.
5. **Keskinlik**: `A41 = (1,1,1,1,1,1,1,5,5)` `C_9`-sisirmesi katman 6 ve katman 7'de derece 6'ya ulasir.
6. **Sonuc**: Her kosede 4-renk derece dagilimi `d_0 + d_1 + d_2 + d_3 = 16`, `0 <= d_c <= 6` kosulunu saglar; bu yalnizca **13** sirasiz boluntuye izin verir.

## 2. Lovasz Theta Notu (`omega(C_9^{*3}) = 8` vs `omega(C_9^{*4})`)

Es-normal carpimda bir klik, tumleyenin guclu carpiminda bir bagimsiz kumedir. `C_9` kose-gecisli oldugundan:
- `theta(bar(C_9)) = 1 + sec(pi / 9) = 2.0641777725...`
- `theta(bar(C_9))^3 = 8.795079... < 9` -> `omega(C_9^{*3}) = 8` icin analitik kanit (onceki CP-SAT sonucunu bagimsiz teyit eder).
- `theta(bar(C_9))^4 = 18.154607... > 17` -> Lovasz theta sandvic siniri tek basina `omega(C_9^{*4}) <= 16` icin yetmez; tam SAT/DRAT kapatimi gereklidir.

## 3. Yeni Kompakt `inS` Kodlamasi ve Kosulsuz `e >= 39` `C_9`-Blowup DRAT Kapanisi (15/15 Cift)

Onceki `fa7e7d1538b0` tesliminde yalnizca `e = 41` sinifindaki 3 yorungenin (`A41, B41, C41`) 6 cifti kapatilmis, `<= 40` kenarli yorungeler acik birakilmisti. Bu uzantida:
- `CardEnc.atmost` icinde 32-literallik acik toplamlar yerine 9 yardimci `inS(v, si)` degiskeniyle `<= 8`-literallik kompakt kodlama kullanildi (degisken sayisi ~9,550 -> **2,763..2,823**, yantumce sayisi ~33,540 -> **18,561..18,649**).
- `e = 40` (`D40 = (1,1,1,1,1,2,4,4,2)`, tek yorunge) ve `e = 39` (`E39 = (1,1,1,1,1,2,3,4,3)`, tek yorunge) icin **9/9 yeni kanonik ciftin tamami** `CaDiCaL 1.9.5` ile sifir ortusme varsayimi (`ov >= 0`) ve keyfi `{C_3, C_5}`-serbest tumleyen altinda **UNSAT + DRAT** olarak kapatildi.
- Onceki 6 `2x41` cifti ile birlestirildiginde, `e >= 39` olan tum 5 `C_9`-sisirme yorungesi uzerindeki **15/15 kanonik ciftin tamami** toplam **17,647,924 DRAT adimiyla** (yeni 9 cift: **10,624,036 DRAT adimi**) kosulsuz kapatilmistir.

| Yeni Kanonik Cift | Degisken | Yantumce | Sonuc | Sure (s) | Catisma | DRAT Adimi | DRAT SHA-256 |
|---|---:|---:|---|---:|---:|---:|---|
| `(A41,D40)` | 2819 | 18641 | **UNSAT** | 13.506 | 326849 | 736689 | `036ab70655ad7b61138d091c3fc2a4dcd3258b9596100d1e656fba3dda010cf2` |
| `(B41,D40)` | 2783 | 18569 | **UNSAT** | 21.444 | 460910 | 1006072 | `bffc61bdc3de96c38d88845203f5c59d6184d8db2d39c78dff3fe216eeeda09a` |
| `(C41,D40)` | 2819 | 18605 | **UNSAT** | 21.670 | 469653 | 1051269 | `2d6eec7dd5a2abeaeb2eef9ef944d3cac6f5856554d0c788a8bc93288f0fc1fa` |
| `(D40,D40)` | 2819 | 18614 | **UNSAT** | 41.940 | 783722 | 1690381 | `d7a84ad1c0082e625a3d271c83b97f4853fbb39d1c3e5dfb84f58ca53161243d` |
| `(A41,E39)` | 2823 | 18649 | **UNSAT** | 13.716 | 315428 | 734744 | `c257c3a6715173e26af114baa51e8872e476f4755c444e61ea0d39ceb8f39e8d` |
| `(B41,E39)` | 2787 | 18577 | **UNSAT** | 21.056 | 476686 | 1027572 | `bb7ecf4b159457d7e9593c603a86cabcc6a7c0558944fcd1255e97c6a9371cef` |
| `(C41,E39)` | 2823 | 18613 | **UNSAT** | 21.600 | 457937 | 1039596 | `743ec425a5abc55bcae13766ffc26a453ba64bc72228679fec251ec66d3f9cd1` |
| `(D40,E39)` | 2823 | 18622 | **UNSAT** | 37.945 | 763849 | 1573077 | `fea5fc0616bcf74198d5debafe5ae87ed4675b937d3223cada6ae332e60b1253` |
| `(E39,E39)` | 2823 | 18631 | **UNSAT** | 36.805 | 817205 | 1764636 | `6c1eb57ab7520a0a06520af58c1ffe8242738716fa244bb1ef5765bcf97551c3` |

## 4. Durust Sinir ve Kalan Aciklar

- Genel (kisitsiz) `K_17` `{C_3, C_5, C_7}`-serbest 4-boyama icin `f(4) = 7` kesin ust siniri hala aciktir (`e <= 38` `C_9`-sisirme ciftleri ve `omega(C_9^{*4}) <= 16` tam kapanisi henuz tamamlanmamistir).
- `f(4) >= 7` kesin olarak dogrulanmis, `Delta(G_c) <= 6` evrensel derece siniri kanitlanmis ve `e >= 39` olan tum `15/15` `C_9`-sisirme cifti DRAT sertifikasiyla kapatilmistir.

## 5. Yeniden Uretim Komutlari

```bash
python3 -m unittest tests/test_erdos609_k17_e39_e40_deg6_eylem2163.py -v
python3 tools/erdos609_k17_e39_e40_deg6_verifier.py --verify-pair A41 D40
```
