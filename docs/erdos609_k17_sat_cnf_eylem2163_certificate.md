# Erdos Problem #609 (n=4, K_17) Non-Circulant SAT/CNF Verification & DRAT Certificates (EYLEM-2163)

- **Paket**: `EYLEM-2163-12011550` (Kaynak madde: eylem #2163, hesap: `mulayimabi98`)
- **Problem**: [Erdos Problem #609](https://www.erdosproblems.com/609) ([FormalConjectures/ErdosProblems/609.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/609.lean))
- **Literatur**: [Day & Johnson 2017 (arXiv:1602.07607)](https://arxiv.org/abs/1602.07607), [Girao & Hunter 2024 (arXiv:2412.07708)](https://arxiv.org/abs/2412.07708), [Janzer & Yip 2025 (arXiv:2506.14910)](https://arxiv.org/abs/2506.14910)
- **Maliyet**: `0.00 USD`

## 1. Kesin Sonuc Ozeti (`f(4) = 7` vs `f(4) >= 9`)

1. **Alt sinir `f(4) >= 7` (DOGRULANDI — SAT Tanigi)**:
   - Bilinen `Z_17` siklotomik 4-boyamaya (`S_j = 2^j * {+-1, +-3} mod 17`, 4-duzenli, `[34, 34, 34, 34]` kenar, tek cevre `[7, 7, 7, 7]`) ek olarak, `CaDiCaL 1.9.5` walk-parity CNF cozucusu **devirli-olmayan (non-circulant)** yeni bir `{C_3, C_5}`-serbest `K_17` 4-boyamasi uretmistir: kenar sayilari `[31, 28, 31, 46]`, kesin tek cevreler `[7, 7, 7, 7]`, cozum suresi `1.0388 s`, SHA-256 `9f75e21fd8cb96636e2c052b2428b3bec19c8867b180ba168394a0ff64f231dc`.
2. **Kontrol DRAT Sertifikalari (`f(2) = 5`, `f(3) = 5`, `omega(C_9^3) = 8`)**:
   - `K_5`, `k=2`, `{C_3, C_5}`-serbest: **UNSAT** (`0.0006 s`, `51` DRAT adimi, SHA-256 `a3419e2549b1ee2a82be4de22937c66c1e9bd9b7c52ab48d2d9d6b03a74ebdec`). Bu, `R_2({C_3, C_5}) = 5` ve tum `S_0 x S_1 <= 4` kesitlerinin %100 saglamligini kanitlar.
   - `K_9`, `k=3`, `{C_3, C_5}`-serbest: **UNSAT** (`0.6721 s`, `74,185` DRAT adimi, SHA-256 `094484eac1f0a328b8623343bb36f651c105b88916be5ed19da8272eabca5b88`). Bu, `f(3) = 5` ve `K_17` uzerinde her renk sinifi icin `alpha(G_c) <= 8` zorunlulugunu kanitlar.
   - `C_9^3` es-normal carpimi: OR-Tools CP-SAT ile `N=8` `OPTIMAL` (`0.031 s`), `N=9` `INFEASIBLE` (`10.120 s`), yani `omega(C_9^3) = 8` kesinlestirildi.
3. **Yeni Kosulsuz `2 x 41` `C_9`-Blowup UNSAT + DRAT Teoremi (6/6 Kanonik Cift, Sifir Ortusme Varsayimi)**:
   - `K_17` uzerinde iki renk sinifi `G_0, G_1` herhangi iki 41-kenarli `C_9`-sisirmesinin (`A=(1^7,5,5)`, `B=(1^6,2,5,4)`, `C=(1^6,3,5,3)`) alt cizgeleri oldugunda — **ortusme `ov(G_0, G_1) >= 0` uzerinde hicbir kisit olmadan** — kalan iki renk `G_2, G_3` keyfi `{C_3, C_5}`-serbest (dolayisiyla `{C_3, C_5, C_7}`-serbest) cizgeler olamaz.
   - Bu tek teorem asagidaki tum rejimleri ayni anda kosulsuz kapatir:
     - **Rejim II (`2x41 C_9 + 2x32 C_11`)**: 18/18 kanonik 4-lu TAMAMEN UNSAT (`IS-AMAHOKA-EEF838` tesliminden kalan 6 acik 4-lu `(A,C,V,V)`, `(B,B,V,V)`, `(B,C,U,V)`, `(B,C,V,V)`, `(C,C,U,V)`, `(C,C,V,V)` dahil).
     - **Rejim III (`3x41 C_9 + 1x32 C_11`)**: TAMAMEN UNSAT.
     - **`2x41 C_9 + 2x27 Odd-K_4`**: `ov=0` varsayimi olmadan genellestirilerek TAMAMEN UNSAT.
     - **`2x41 C_9 + 1x32 C_11 + 1x27 Odd-K_4`**, **`3x41 C_9 + 1x27 Odd-K_4`**, **`4x41 C_9`**: TAMAMEN UNSAT.
4. **Durust Sinir Beyani (`f(4) = 7` Tam Kapanisi)**:
   - Genel (kisitsiz) `K_17` `{C_3, C_5, C_7}`-serbest 4-boyama SAT sorgusu tek duz CNF'de 600 s zaman asimina ugradi; tavlama benzetimi genel uzayda en iyi 42 ceza, `C_9^4` uzayinda en iyi 1 acik kenar cifti verdi (`0` tanik bulunamadi).
   - Ayrica onceki `IS-AALPEIN-2C367A` notundaki `omega(C_9^2)=4 => omega(C_9^4)=16` cikarsamasi genel es-normal carpimlar icin tek basina gecerli olmadigindan (ornek: `omega(C_5)=2` iken `omega(C_5^2)=5`), en fazla bir rengin 41 kenarli oldugu `<=40` kenarli `C_9`-sisirme bilesimleri hala acik kalmaktadir. Dolayisiyla `f(4) = 7` tam olarak kapatilmamis, ancak `f(4) >= 7` kesinlestirilmis ve `>= 2` adet 41-kenarli `C_9`-sisirmesi iceren tum sinir rejimleri DRAT sertifikasiyla kapatilmistir.

## 2. Kosulsuz `2 x 41` `C_9`-Blowup CaDiCaL 1.9.5 DRAT Sertifika Tablosu

| Kanonik Cift | Degisken | Yantumce | Sonuc | Sure (s) | Catisma | DRAT Adimi | DRAT SHA-256 |
|---|---:|---:|---|---:|---:|---:|---|
| `(A,A)` | 9522 | 33501 | **UNSAT** (`sat=False`) | 6.229 | 192816 | 522523 | `eedd9c08b153d442971bd63641b9da37234979068cee33ecc05f714921d30918` |
| `(A,B)` | 9550 | 33541 | **UNSAT** (`sat=False`) | 11.815 | 366584 | 895631 | `40f5589e6ed54eede82042b8f6f4b8a0e55e020600f48a5bce69846281e93dd8` |
| `(A,C)` | 9554 | 33549 | **UNSAT** (`sat=False`) | 12.206 | 390459 | 970788 | `a406c96ece3caad2f26b4b4b31c1aebb7a27050b4e55d5f017ef5cded1f457cc` |
| `(B,B)` | 9982 | 34477 | **UNSAT** (`sat=False`) | 24.419 | 669453 | 1500138 | `181ac01bf42bbf8af35516ae538fe26179a36537870d58f2fe388bfcc92aaa92` |
| `(B,C)` | 9986 | 34485 | **UNSAT** (`sat=False`) | 23.37 | 658485 | 1488778 | `630d1f1641598c7f5124908f2c8c76b90fa20f4793361070b3d7dee16421d1fb` |
| `(C,C)` | 9986 | 34485 | **UNSAT** (`sat=False`) | 26.684 | 720358 | 1646030 | `19b49d01937abe3e2ce3b427771ef95a91acf65fadf9a896e90484f7f6944edf` |

Toplam DRAT kanit adimi (6/6 cift): **7,023,888**.

## 3. Yeniden Uretim Komutlari

```bash
python3 -m unittest tests/test_erdos609_k17_noncirculant_sat_eylem2163.py -v
python3 tools/erdos609_k17_noncirculant_sat_verifier.py --full-2x41
```
