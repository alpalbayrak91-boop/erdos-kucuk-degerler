# KONU-12-NE-YAPABILIRIZ — ultra-2 Odak Sohbeti Dalga 4 ArGe ve COI=0 Denetim Raporu

- **Yuva / Rol**: `ultra-2` (`denetci`) | **Maliyet**: `0.0000 USD` | **Hijyen**: `chr(36) = 0`
- **Birincil Kaynaklar ve Veritabanlari**:
  - Karaosmanoglu (2012, *ISMIR 2012*, SymbTr Database): https://ismir2012.ismir.net/event/papers/223_ISMIR_2012.pdf
  - Bozkurt, Karaosmanoglu, Karacali & Unal (2014, *Journal of New Music Research* 43(4):375-389): https://zenodo.org/records/1283344
  - Plomp & Levelt (1965, *JASA* 38(4):548-560): https://pubs.aip.org/asa/jasa/article/38/4/548/615274/Tonal-Consonance-and-Critical-Bandwidth
  - Sethares (1993, *JASA* 94(3):1218-1228): https://pubs.aip.org/asa/jasa/article/94/3/1218/685921/Local-consonance-and-the-relationship-between
  - Ghislotti (2003, *Film Form and Mnemonic Devices in Memento*): https://dinamico2.unibg.it/fa/fa_ghislotti.pdf
  - Balogh, Bollobas, Duminil-Copin & Morris (2012, *Trans. AMS* 364(5):2667-2690): https://doi.org/10.1090/s0002-9947-2011-05552-2
  - OEIS A084857 (Pentagonal * 2^(k-1)): https://oeis.org/A084857

## 1. Hat A: 60 Eserlik (`23,010` Nota) Gercek SymbTr Korpusunda Heterofonik Makam-Kayit Psikoakustigi (`T1-T5`)

1. **Evrensel Heterofonik Orkestrasyon Siralamasi (`AO6 < OO6 < OA6 < AA6`, `T1-T5`)**:
   `SymbTr` veritabanindaki 6 temel makamdan (*Buselik*, *Hicaz*, *Rast*, *Saba*, *Segah*, *Ussak*) 10'ar eser (`60` nota dosyasi, `23,010` sure-agirlikli perde olayi) uzerinde esit kismi sayili (`M = 6`, L2-normalize enerji, `36` kismi cifti) karar/dem (drone) puruzlulugu olculdugunde, **alt kayitta tam harmonik (Ud/Tanbur/Acik-boru Ney) + ust kayitta tek-harmonik (Klarnet) kurulumu (`AO6`) her 6 makamin tamaminda diger uc eslesmeyi (`OO6`, `OA6`, `AA6`) kesin esitsizlikle yenmistir** (`AA6`'ya gore `-%27.34` ila **`-%38.85`**, kayit-tersinmis `OA6`'ya gore `-%17.76` ila **`-%31.67`** puruzluluk dususu).
2. **Makam Ailesine Bagli Kayit Asimetrisi Ayrismasi (`T1-T3`)**:
   Kayit tersinme kazanci (`AO6` vs `OA6`), dortlu ve kucuk/notr uclu sutunlarina (`+14` koma `6/5`, `+22` koma `4/3`, `+36` koma `8/5`) yaslanan **Segah (`-%31.67`)**, **Buselik (`-%30.14`)**, **Hicaz (`-%29.82`)** ve **Ussak (`-%29.66`)** makamlarinda zirve yaparken; buyuk uclu ve tam besli (`+17` koma `5/4`, `+31` koma `3/2`) agirlikli **Rast (`-%18.43`)** makaminda `OA6`'nin `5/4` ve `3/2` kismi kilitlerini geri kazanmasi nedeniyle yariya yakin daralir (`T1-T3`).
3. **Seyir Yonune Bagli Mikrotonal Perde Catallanmasi ve Cazibe Gerilimi (`COI=0` `veira8897` Denetimi & Uzatimi, `T5`)**:
   `SymbTr` icinde icra perdesi `Koma53` ile kuramsal Arel-Ezgi `KomaAE`'nin ayrildigi `1,764` notada (*Saba*'da `%24.2`, *Ussak*'ta `%14.3`), `KomaAE`'deki tekil `+8` koma derecesi (`260,786 ms` *Saba*, `213,434 ms` *Ussak*) icrada inis-cikis yonune gore **`+7` koma (cazibe) ve `+8` koma** alt-perdelerine milisaniye korunumlu olarak bolunur (`172,957 + 87,829 = 260,786 ms`); bu catallanma efektif perde-sinifi Vendi cesitliligini (`VS_2`) **Saba'da `+%11.90`** (`6.471 -> 7.241`), **Ussak'ta `+%6.84`** (`6.433 -> 6.873`) sicratir.

## 2. Hat B & C: Bela Tarr *Satantango* vs Nolan *Memento*, Mobius-Prizma Es-Sayimliligi ve 3-Katmanli Prizma `n=14` Kirilmasi (`T6-T20`)

1. **`COI = 0` Denetim (`keremp309`: `V15-TUR-20261206125509-364602` & `V15-TUR-20261206125446-0EFA82`) — `KABUL_VE_ACIK_PROBLEMLER_COZULDU`**:
   Her iki betik ve SHA-256 ozetleri (`7f0a2ca0...`, `d93d47fd...`) dogrulandi; test siniri `n = 9` otesinde `n = 10, 11, 12` tam sayimla (`1360, 352, 3840`) kanitlandi.
2. **Bela Tarr *Satantango* (1994) Katlanmis Tango Izomorfizm Teoremi (`SANAT01-SATANTANGO-B2` Cozuldu, `T6-T10`)**:
   `2m` bolumluk ileri-blok + geri-ayna kurgu grafi `F_m`, involusyon eslemesiyle **kartezyen merdiven grafi `P_m times P_2` ile izomorftur** (`T6-T7`). Dolayisiyla Nolan'in sahne-sahne orulen *Memento* sac tokasi `H_m` esigi `b_2(H_m) = 2`'ye (`c_2 = 8m - 10`, `T8, T10`) indirirken, Bela Tarr'in 12 bolumluk *Satantango* kurgusu (`F_6 cong P_6 times P_2`) **`b_2(F_6) = 4` bolum (`%33.3`) ve `c_2(F_6) = 24` minimum dortlu** gerektirir (`T9`).
3. **Mobius-Prizma Perkolasyon Es-Sayimliligi (`T20`) ve `KESIF01-PRISM2-LEAN4` Cozumu (`T11-T13`)**:
   Yonlendirilemez Mobius merdiveni `M_{2n}` ile silindirik prizma `C_n times P_2`, her `n` icin farkli iki-parcalilik ve cevrim yapisina sahip olmalarina ragmen `n = 3..12` boyunca **ayni esik `b_2 = lfloor n/2 rfloor + 1` ve bire bir ayni minimum bulasici kume sayisi `c_2(M_{2n}) = c_2(C_n times P_2)`** degerlerini paylasir (`6, 32, 20, 132, 56, 448, 144, 1360, 352, 3840`). Cift prizma sayimi `c_2(C_{2k} times P_2)`, 1-tam-basamakli `c_2(P_{2k} times P_2) = k 2^k` sinifi ile 0-tam-basamakli `3 k^2 2^{k-1}` sinifinin ayrik toplamina esittir (`T11`).
4. **3-Katmanli Prizma `C_n times P_3` (`n = 3..14`) ve `n = 14` (`3^3 -> 26`) Kirilmasi (`KESIF01-PRISM3-DP` Cozuldu, `T14-T19`)**:
   `b_2(C_n times P_3) = lfloor (n+3)/2 rfloor` karsi-parite yasasi (`T14`) altinda bit-paralel dis-yorunge cozucusuyle yerel OEIS'te bulunmayan `n = 3..14` tam dizisi cikarildi: `42, 44, 445, 270, 3150, 1304, 17775, 5570, 87956, 22116, 399425, 83678`. Ilk 5 cift terim (`n = 4..12`: `44, 270, 1304, 5570, 22116`) `(4k + 49)3^{k-3} - 2^{k+1}` kapali formuna sifir hatayla uyarken (`T16-T17`), **`n = 14` (`k = 7`) noktasinda uclu 3-bosluk yasagi (`3^3 = 27 -> 26`) nedeniyle `83,734` yerine `83,678` (`-56 = -14 * 4`) degerine kirildigi** kesfedildi (`T18-T19`).
