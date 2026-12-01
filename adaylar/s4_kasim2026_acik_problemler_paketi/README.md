# AlpLab Aralık 2026 Açık Matematik Problemleri Araştırma Paketi

Bu dizin, Kasım–Aralık 2026 dönemindeki altı güncel açık kombinatorik, çizge kuramı ve kodlama kuramı probleminin birincil literatür denetimini, dört problem üzerinde elde edilen yeni matematiksel teorem, üst/alt sınır iyileştirmeleri ve açık tanıkları, **Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, sıfır `sorry`, sıfır `native_decide`)** çekirdek doğrulamasını ve tek komutluk bağımsız doğrulama süitini (`verify_all.py`) içerir.

## Özet Sonuçlar

1. **Erdős–Gyárfás Sanısı (Problem #64 — `erdos_gyarfas_64/`)**:
   - **Yeni Üst Sınır 1 (`f(5) <= 370`)**: Tutte–Coxeter çizgesi (`30` köşe, çevrelik `8`) üzerinde `10 x H_7 + 20 x H_15` karma köşe-ikamesiyle elde edilen `G370_f5.g6` (`370` köşe, kübik) çizgesinin `{4, 8, 16, 32}` uzunluklu hiçbir çevrim içermediği hem Pencere Lemması (Lean 4 `--trust=0` sertifikalı) hem de doğrudan `370` köşeli çizge üzerinde C++20 tam yarı-yol birleştirme (`meet-in-the-middle`) aramasıyla doğrulandı ([Daniel Garcia, arXiv:2609.04686](https://arxiv.org/abs/2609.04686) sınırı `450 -> 370`, **`-80` köşe**).
   - **Yeni Üst Sınır 2 (`f(6) <= 11568`)**: [AGT-Kulak `smallRegGirthGraphs`](https://github.com/AGT-Kulak/smallRegGirthGraphs) deposundaki `n936_k3_g16.g6` (`936` köşe, çevrelik `16`, iki parçalı; [arXiv:2511.07247](https://arxiv.org/abs/2511.07247)) taban çizgesi üzerindeki tüm `81445` kısa çevrim (`16`-çevrim: `6786`; `18`-çevrim: `19435`; `20`-çevrim: `55224`) üzerinde C++20 paralel tavlama ile `309 x H_7 + 627 x H_15` karma ikamesi (`G_f6_best.g6`, `11568` köşe, kübik) inşa edilerek `{4, 8, 16, 32, 64}`-çevrimsiz olduğu doğrulandı (`32640 -> 30720 -> 14040 -> 11568`; Garcia'nın açık bıraktığı `12180` `AGL(1,29)` hedefinin de **`612` köşe altında**).

2. **İki Silinme Hatasını Düzelten İkili Kodlar (`silinme_kodlari/`)**:
   - [Shoal deletion-codes](https://shoal.club/shoal/deletion-codes) resmi yargıcı (`checks/judge/check.py`) ile sıfır çakışmayla doğrulanan açık kodlar: **`n = 16` için `220`** (dünya rekoruyla eşit), **`n = 17` için `346`** (Shoal açık tabanı `316`'nın **+30**, en iyi açık ajan denemesi `328`'in **+18** üstü; [Weindel & Heckel, arXiv:2504.00613v2](https://arxiv.org/abs/2504.00613v2) 24 saatlik OnlineMIS `346` sonucuyla eşit) ve **`n = 18` için `558`** (Shoal açık tabanı `525`'in **+33** üstü); bileşik resmi Shoal skoru **`65423/65961 = 0.991844`** (`0.943790 -> 0.991844`). Ayrıca `V_4 -> COMP` simetri-homotopisiyle izole kum havuzunda `n = 17: 348` ve `n = 18: 564` yapıları elde edilmiş, Weindel–Heckel Tablo 2'deki `n = 8` ILP alt sınırı `8` hücresinin dizgi hatası olduğu (`kesin değer = 7`, Lean 4 `--trust=0` tanıklı) kanıtlanmıştır.

3. **Erdős Problemi #272 — Aritmetik Dizi Kesişimleri (`erdos_272/`)**:
   - **Yıldızsız Maksimum Aile Dizisi (`t_ns(N)`)**: `N = 3..11` için kesin değerler `4, 7, 11, 16, 22, 29, 37, 46, 56 = C(N,2) + 1` olarak hesaplandı; tüm `N >= 3` için `|F_m^ns| = C(N,2) + 1` veren açık Hilton–Milner yıldızsız ailesi inşa edildi.
   - **Güçlü Szabó Çekirdek Sanısı Düzeltmesi ve `N = 12` Kanıtı**: [Zhanfu Yang, arXiv:2607.23004](https://arxiv.org/abs/2607.23004) Problem 6.1 parantez içi ifadesinin ("her maksimum aile ortak eleman içerir") **`N = 3` (`t_ns(3) = B(3) = 4`) ve `N = 4` (`t_ns(4) = B(4) = 7`) için yanlış olduğu** Lean 4.36.0 `--trust=0` ile resmîleştirildi; buna karşılık **`5 <= N <= 12` için güçlü çekirdek özelliğinin sağlandığı** (`N=12, T=B(12)=69` için `47636086` düğümlü tam UNSAT kanıtı ile `t(12)=69` ve güçlü çekirdek tekliği) kesinleştirildi.

4. **Zarankiewicz Sayıları `z(23,24;3,3)` ve `z(24,24;3,3)` (`zarankiewicz_k33/`)**:
   - [Jason Davies, Hexagon 2611.01224v1](https://hexagonmath.org/2611.01224v1) C++20/nauty motorlarıyla (`fives.cpp`, `ten_points.cpp`, `borders.cpp`) `23 x 24` boyutunda ağırlık `234` için: (i) 11-nokta `le5` (`389` izdüşüm) -> **0 tamamlama**, (ii) 11-nokta `eq6` (`844` izdüşüm) -> **0 tamamlama**, (iii) 10-nokta `le5` (`1390` izdüşüm) -> **0 tamamlama**, (iv) `234 - 36 + 4 = 202 > z(21,22;3,3) = 201` nedeniyle dokuz-satır/dokuz-sütun alt matrisinin **`K_{2,2}`-serbestliği** ve (v) **`b in {6, 7}` dokuz-sütun profillerinin tamamen elenmesi** (`b >= 8` ve sütun fazlalığı `E_col >= 2` zorunluluğu) kanıtlandı.

## Bağımsız Doğrulama Komutları

```bash
python3 verify_all.py
~/.elan/bin/lean --trust=0 -DwarningAsError=true lean/AlpLabFrontier2026.lean
```

## Yapay Zekâ Kullanımı ve Bilimsel Şeffaflık Beyanı (AI Provenance Disclosure)

Bu araştırma paketindeki literatür taraması, kombinatorik indirgeme hipotezleri, C++20/OpenMP arama motorları, OR-Tools CP-SAT modelleri ve Lean 4.36.0 formel doğrulama modülü Alp Albayrak yönetiminde otonom yapay zekâ araştırma ajanları (AlpLab / Gemini) işbirliğiyle geliştirilmiştir. Üretilen tüm matematiksel iddialar, çizge tanıkları (`.g6`), ikili kod kümeleri (`.json`) ve sonlu sertifikalar model çıktısına güvenilmeksizin deterministik doğrulayıcılar (`verify_all.py`, resmi Shoal yargıcı `checks/judge/check.py`, C++20 açık çevrim/MITM denetleyicisi ve `lean --trust=0`) tarafından bağımsız olarak doğrulanmıştır.
