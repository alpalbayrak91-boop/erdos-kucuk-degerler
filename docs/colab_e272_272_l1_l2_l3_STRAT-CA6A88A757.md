# STRAT-CA6A88A757 — Google Colab Birlesik `272.olean` + L1/L2/L3 Mathlib Derleme Kaniti

- **Paket / Konu / Hesap:** `STRAT-CA6A88A757` | `KONU-4-ONCU-ARGE-VITRIN` | `gugilokan7`
- **Durum:** `BASARILI` (`bosluk_e1_hatalar = []`)
- **Maliyet:** `0.0000 USD` (Colab Ultra bakiye: `1764.78 -> 1764.07 CU`, toplam `0.71 CU`; oturumlar kapatildi; `alp-bulut` konaginda agir derleme baslatilmadi)
- **Ortam:** Google Colab Standard CPU (`2 vCPU`, `12 GiB RAM`, `Linux 6.6.159+`), `leanprover/lean4:v4.33.1`, `Lake 5.0.0-src+819816b`, `google-deepmind/formal-conjectures @ 9eff2f0c9a99a20a3509096edee655025c1c44f1`
- **Oturum:** `e272_colab_ca6a88a75-1204145623` (`2026-12-04T11:56:32Z` – `2026-12-04T12:24:37Z`, toplam `1685.54s`, `lake exe cache get`: `8690/8690`, `241.23s`)
- **Tekrarlanabilir Defter:** `notebooks/colab_erdos_272_lean_l1_l2_l3_build.ipynb`
- **Log ve Manifest:** `docs/colab_e272_272_l1_l2_l3_STRAT-CA6A88A757.log`, `data/colab_e272_272_l1_l2_l3_STRAT-CA6A88A757.json`

## 1. Birlesik Colab Derleme ve SHA-256 Ozeti

| Hedef | Kaynak Dosya | Exit | Sure (s) | `.olean` Boyut (B) | `.olean` SHA-256 | Aksiyomlar / `decide` Notu |
|---|---|---:|---:|---:|---|---|
| **272** | `FormalConjectures/ErdosProblems/272.lean` | `0` | `646.91` | `29536` | `94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144` | Upstream acik sani sablonu (8987 is); onceki Colab/Sandbox/Host ciktilariyla birebir eslesir |
| **L1** | `L1_mahokardas1_20261203-2120.lean` | `0` | `207.33` | `347392` | `621fda6e9997ace88b7942275e072c3806e0dbb809b9de2d682bdc0b29d05489` | `[propext, Classical.choice, Quot.sound]`, `sorryAx` yok, `decide` kullanilmaz; `STRAT-3506CD4FB1` ile birebir eslesir |
| **L2** | `L2_mahokardas1_20261203-2120.lean` | `0` | `171.22` | `772360` | `82cbe6155c8912c1873003d9f0712b3ed8426fb6c52c0228abc0fe7e77837d8e` | `[propext, Classical.choice, Quot.sound]`, `sorryAx` yok; sonlu 82-kumeli tanik kontrolu `decide` ile, genel kopru lemmasi yapisal; `STRAT-3506CD4FB1` ile birebir eslesir |
| **L3** | `E272_L3_DegreeTheorem.lean` | `0` | `393.17` | `10318376` | `ea7d40bcfaa2e9f4617c04a9ceec9b4e16010a82a23b2f2161467be18b76b33c` | `[propext, Classical.choice, Quot.sound]`, `sorryAx` yok; sonlu `M in [2, 179]` taban araligi `decide` ile, `M >= 180` kuyrugu yapisal |

## 2. Ilk Deneme (`BOSLUK-E1`) ve Duzeltme

- Ilk Colab kosusunda (`e272_colab_ca6a88a75-1204143746`, `0.28 CU`) `272.olean` `rc=0` ile uretildi (`94bceea9d558bc63637be30e555e2f909bf3586d3389ebdd0e2b13b5f3930144`), ancak L1/L2/L3 `/content/is/` altindan dogrudan verildigi icin Lean `-o` kok dizin kurali (`input file ... must be contained in root directory (/content/fc/)`) nedeniyle `rc=1` verdi ve `BOSLUK-E1` olarak kaydedildi.
- Ikinci kosuda (`e272_colab_ca6a88a75-1204145623`, `0.43 CU`) L1/L2/L3 dosyalari `/content/fc/` kok dizinine kopyalanarak derlendi ve 4 hedefin tamami `rc=0` ile tamamlandi.
