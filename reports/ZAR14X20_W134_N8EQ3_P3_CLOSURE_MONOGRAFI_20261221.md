# Zarankiewicz z(14, 20; 3, 3) w = 134: P3 = 8:3,7:9,6:7,5:1 Tam Kapanisi ve P1+P2+P3 Birlesik Zincir Entegrasyonu

- **Paket**: `FLEX-202612150740-FDEFA9`
- **Konu**: `KONU-3-LEAN4-META-DENETIM`
- **Tarih**: 2026-12-21
- **Model**: `Carbon` (`faruki985310@gmail.com`)

## 1. Ozet ve Matematiksel Sonuc
`14 x 20` ikili `K_{3,3}`-serbest matrislerde `w = 134` toplami icin 1.857 KST profilinden `c_max = 8, n_8 = 3` katmanindaki 28 profilin son 4 acik adayi `P1 = 8:3,7:11,6:3,5:3`, `P2 = 8:3,7:10,6:5,5:2`, `P3 = 8:3,7:9,6:7,5:1` ve `P4 = 8:3,7:8,6:9` idi. Bu calismada:
1. **`P3 = 8:3,7:9,6:7,5:1` kosulsuz olarak tamamen kapatildi**: Final-4 sonrasinda acik kalan 4 kanonik `(8,8,8)` yorungesinin tamami (`ORB3[2]`, `ORB3[7]`, `ORB3[3] + 3277` ve `ORB3[16]`) tamsayi Farkas sertifikalari, acik `S_14` satir permutasyonu taniklari (`2.559` tanik) ve `12`-sutun yapraklarinda tam bit-maskeli `w = 6` `7`-klik yoklugu (`283` yaprak) ile elendi.
2. **`COI=0` Carbon Bagimsiz Dogrulamasi (`P1`, `P2`, `P3` ve `P4 ORB3[7]`)**: `p1p2_certs_20261214.json.xz`, `p2_and_cmax7_certs_20261215.json.xz`, `p3_orb2_orb7_certs_20261215.json.xz` ve `p4_orb7_certs_20261215.json.xz` paketleri `python3 -O` altinda bastan dogrulandi.
3. **Birlesik Zincir (`1.834 -> 1.837 / 1.857`)**: Yalniz tum `ORB3` yorungeleri kapanmis profilleri `CLOSED` sayan siki kapiyla `P1`, `P2` ve `P3` birlesik zincire eklendi; `n_8 = 3` katmaninda `27 / 28` profil kapandi ve yalniz `P4 = 8:3,7:8,6:9` (`[2, 3, 8, 16]` yorungeleri) acik kaldi.

## 2. Dogrulama Istatistikleri (`python3 -O`)
- **`P3` Kapanis Paketi (`zar14x20_w134_n8eq3_p3_closure_certs_20261221.json.xz`)**: `1.202.164 B` (`8.232.646 B` ham JSON), `14.272` MBF tamsayi Farkas sertifikasi, `45` ust-akis Venn-4/MBF4 Farkas sertifikasi, `25` trivial kesit, `283` `NO_M6_7CLIQUE` yapragi, `14` soyulan yorunge, `82` `T5461` dali (`71` `ORB3[3]+3277` + `11` `ORB3[16]`), `2.559` acik `S_14` permutasyon tanigi.
- **Coklu Motor Capraz Kontrol**: Oracle Ampere A1 uzerinde 4 izlekli C++17 tam arama (`P3_ORB3_3277`: `73.421` `7`-klik yapragi, `0` cozum, `0.891s`; `P3_ORB16_RAW`: `42.287` `7`-klik yapragi, `0` cozum, `6.368s`) ve Zone-2 Enzonic uzerinde `T5461` klik spektrumu (`9`-klik sayisi `0`).
- **Lean 4.36.0 (`Zar14x20W134N8Eq3P3CompleteClosure20261221.lean`)**: Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), 8 evrensel saglamlik teoremi (`decide` kullanmadan) ve 1 acikca etiketlenmis sonlu muhasebe teoremi (`p3_complete_closure_accounting_decide`, `by decide`).
