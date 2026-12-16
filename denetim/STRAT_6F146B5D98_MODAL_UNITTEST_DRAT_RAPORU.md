# STRAT-6F146B5D98 (EYLEM-173022 & EYLEM-173021) Modal 30 USD/ay Sunucusuz Paralel Unittest ve Harici drat-trim Denetim Raporu

- **Paket Kodu**: `STRAT-6F146B5D98`
- **Kapatilan Eylemler**: `EYLEM-173022` (tam `unittest discover -s tests` + `g++` C++ test paketi), `EYLEM-173021` (`.drat` sertifikalarinin harici `drat-trim` ikilisiyle tekrar kontrolu)
- **Hesap / Model**: `mahmutmaho3169` / `[MODEL: CARBON]`
- **Konu**: `KONU-4-ONCU-ARGE-VITRIN`
- **Hedef Depo / Ana Dal**: `alpalbayrak91-boop/erdos-kucuk-degerler` (`origin/main` commit `e5901dcc012e103d8182e611e0ac6c398c0c4484`)
- **Modal Canli Kosu Kimligi**: `ap-0GzlBQGJAOw3gv7M7O5mk1` (`alplab-strat-6f146b5d98-unittest-drat`)
- **alp-bulut CPU Kullanimi**: `alp_bulut_compute_used = false` (yalnizca ince gRPC istemcisi: `1.6777 s` CPU / `110.409 s` duvar suresi = `%1.52`)
- **Maliyet ve Butce Korumasi**: `FreeTierBudgetGuard` (`30.00 USD/ay` ucretsiz sunucusuz havuz, `28.50 USD` guvenli ust sinir, `0.50 USD` gunluk alarm). Aylik faturalanan net tutar: `0.00 USD` (`3.543198 USD` havuz kullanim bakiyesi, kosu tahmini hesap maliyeti `0.013017 USD` ucretsiz havuz icinde).

## 1. Modal 30 USD/ay Sunucusuz Konteyner Imaji (`g++` + `drat-trim` + CI Esdegerligi)

`tools/modal_strat_6f146b5d98_unittest_drat_runner.py` icinde tanimlanan ve canli prob ile dogrulanan konteyner ortami:

- **Taban Imaj**: `modal.Image.debian_slim(python_version='3.12')` (`Python 3.12.16`)
- **C/C++ Derleyicileri**: `g++ (Debian 14.2.0-19) 14.2.0`, `gcc (Debian 14.2.0-19) 14.2.0`
- **Harici `drat-trim` Ikilisi**: `/usr/local/bin/drat-trim` (`https://github.com/marijnheule/drat-trim.git` commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` kaynagindan `gcc -O3` ile derlendi; ikili SHA-256: `7c79217eb9356725829b6cecada8fdfee594b095836c3aa2641a6b3738cf0609`)
- **Bagimsiz C++17 LRAT RUP Capraz Denetleyici**: `/usr/local/bin/lrat_rup_audit` (`g++ -O3 -std=c++17` ile derlendi; ikili SHA-256: `9cb681e59fbf87b3ed17493bce94d00cd313cfbab953c683ec76c9cd8478a92e`)
- **Ek CI Araclari**: `Lean 4.36.0` (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), `nauty` (`geng` / `nauty-geng`), `kissat`, `cadical`, `ortools`, `networkx`, `z3-solver`, `pytest`, `python-sat`, `numpy`, `scipy`, `sympy`

## 2. Paralel Tam `unittest discover -s tests` Sonuclari (16 Modal Shard)

`origin/main` (`e5901dcc012e103d8182e611e0ac6c398c0c4484`) uzerinde CI bayraklariyla (`python -W error::DeprecationWarning -m unittest discover -s tests -v` esdegeri) 16 paralel Modal konteynerinde calistirildi:

| Metrik | Deger |
| --- | --- |
| Kesfedilen Test Modulu (`tests/test*.py`) | `252` |
| Toplam Calistirilan Birim Testi (`tests_run`) | `1222` |
| Basarili Test (`passed_count`) | `1220` |
| Basarisiz Test (`failed_count`) | `0` |
| Hata Veren Test (`error_count`) | `0` |
| Atlanan Test (`skipped_count`) | `2` |
| `g++`/`gcc` Kullanan C++ Test Modulu / Test Sayisi | `9` modul / `49` test (`49/49` BASARILI, `0` hata) |
| Paralel Modal Duvar Suresi / Toplam Isci Suresi | `64.8129 s` / `371.6914 s` |

Ek olarak `EYLEM-173022` kaynak dali `4950a1140c1759e476419a8dbe59a24cdf8a3598` uzerindeki `tests/test_blg_om_881bd40e_cylinder_b2.py` (`5/5` normal ve `5/5` `python -O`) ile bu paketin yeni test modulu `tests/test_modal_strat_6f146b5d98_unittest_drat.py` (`5/5` normal ve `5/5` `python -O`) Modal uzerinde eksiksiz gecti.

## 3. Basarisiz, Hata Veren ve Atlanan Testlerin Tam Listesi

- **Basarisiz Testler (`failed_tests`)**: `0` adet (`[]`)
- **Hata Veren Testler (`errored_tests`)**: `0` adet (`[]`)
- **Atlanan Testler (`skipped_tests`)**: `2` adet:
  1. `test_eqth_issue499_axiom_audit.TestEqthIssue499AxiomAudit.test_choice_free_completeness_lean_file_clean` (`test_eqth_issue499_axiom_audit.py`) — Neden: `BLG-E5AE9AFF Lean file not present` (ilgili opsiyonel dis Lean dosyasi depoda yer almadigindan test tasarimi geregi `skipTest` cagiriyor).
  2. `test_hp_fold_switch_neon_u128_20261205.TestHPFoldSwitchNeonU128.test_rust_u128_binary_l4_to_l15` (`test_hp_fold_switch_neon_u128_20261205.py`) — Neden: `rustc not installed in environment` (opsiyonel Rust `u128` capraz testi `rustc` olmadiginda tasarimi geregi `skipTest` cagiriyor; Python referans testleri ayni modulde geciyor).

## 4. Harici `drat-trim` ile `.drat` Sertifikalarinin Yeniden Dogrulanmasi (`EYLEM-173021`)

Calisma alaninda kesfedilen toplam `24` adet `.cnf` + `.drat` cifti Modal Volume (`alplab-strat-6f146b5d98-certs`) uzerinden paralel konteynerlerde harici `/usr/local/bin/drat-trim <cnf> <drat> -L <emitted.lrat>` ve ardindan C++17 `/usr/local/bin/lrat_rup_audit` ile denetlendi:

1. **`EYLEM-173021` Birincil Silindir `b_2(P_m x C_n)` Sertifikalari (`data/certs_b2_cyl_p3_p4_20261209/`, `7/7` `%100 s VERIFIED`)**:
   - `p3xc9_t7`: `drat_sha256=b5c44344b1bd...`, `s VERIFIED` (`0.516 s`), uretilen LRAT `11435` adim + C++17 RUP bos cumle dogrulandi.
   - `p4xc3_t4`: `drat_sha256=bb815642f6a0...`, `s VERIFIED` (`0.101 s`), uretilen LRAT `77` adim + C++17 RUP bos cumle dogrulandi.
   - `p4xc4_t5`: `drat_sha256=35a0f06df390...`, `s VERIFIED` (`0.108 s`), uretilen LRAT `641` adim + C++17 RUP bos cumle dogrulandi.
   - `p4xc5_t6`: `drat_sha256=e7f8e83b4bb4...`, `s VERIFIED` (`0.169 s`), uretilen LRAT `1642` adim + C++17 RUP bos cumle dogrulandi.
   - `p4xc6_t6`: `drat_sha256=dc5269b8f866...`, `s VERIFIED` (`0.123 s`), uretilen LRAT `1362` adim + C++17 RUP bos cumle dogrulandi.
   - `p4xc7_t7`: `drat_sha256=e303aeb19fcf...`, `s VERIFIED` (`0.722 s`), uretilen LRAT `15269` adim + C++17 RUP bos cumle dogrulandi.
   - `p4xc8_t7`: `drat_sha256=29d4a7b84ec1...`, `s VERIFIED` (`0.629 s`), uretilen LRAT `14636` adim + C++17 RUP bos cumle dogrulandi.
2. **Ek Calisma Alani `.drat` Sertifikalari (`16/17` `s VERIFIED` + `1` Tamamlanmamis Iz Tespiti)**:
   - `data/certs_b2_saat12_20261209/` (`4/4` `s VERIFIED`: `b2_p5xp14_t12`, `b2_p6xp10_t10`, `b2_p6xp11_t11`, `b2_p6xp9_t10`)
   - `k4_kneser_b2_20261212/` (`1/1` `s VERIFIED`: `kg83_t4_unsat`)
   - `konu4/certs_20261209/` (`4/4` `s VERIFIED`: `c3xc13_t8_sym`, `gp10_2_t7`, `gp11_2_t7`, `p2xp3xp4_t6`)
   - `modal-paralel-dogrulayici/outputs/eylem_66327_certificates_20261204/` (`2/2` `s VERIFIED`: `n6_E503_not_E359`, `n7_E854_not_E413`)
   - `oeis_95053_upper_20261214/` (`2/2` `s VERIFIED`: `sym_k2`, `sym_k3`)
   - `zarankiewicz_14x20_w136_d1d4_fix_20261214/certs/` (`3/3` `s VERIFIED`: `Core_P1_4x14`, `Core_P4_8x15`, `Core_P5_8x5`)
   - **Olumsuz / Adli Bulgu (`1` adet)**: `data/erdos609_k17_c357/k9_nosym_c3c5.drat` (`34758656` bayt = `8486 * 4096` tam stdio tampon siniri) harici `drat-trim` tarafindan `s DERIVATION` (bos cumleye ulasmadan kesilmis kismi gecerli RUP turetme izi; tam UNSAT kaniti degil) olarak siniflandirildi.

## 5. Depo Dosyalari ve SHA-256 Ozeti

- `tools/modal_strat_6f146b5d98_unittest_drat_runner.py`: `71105` bayt, SHA-256 `f7b6eab46f976ac93afd1a2a714fb039f872b05ecb3ec1ac500fd0ba0225ec1d`
- `tests/test_modal_strat_6f146b5d98_unittest_drat.py`: `9498` bayt, SHA-256 `4aeed6c839c000d117f2b8c9e24814926fa97b6318ce3e07439339b98b37b9e8`
- `results/strat_6f146b5d98_modal_unittest_drat_teslim.json`: `47413` bayt, SHA-256 `439aa50434c5b52fb91417b9f58e39600626f29674dcf7703adf5bef17ff5793`
- `results/strat_6f146b5d98_modal_unittest_drat_teslim.json.sha256`: `115` bayt, SHA-256 `c1b6dd509b369fe5d1620a0ae0dbfbbe257e20814ae730c532f1a50add300d65`

```teslim-json
{
  "alp_bulut_cpu_kullanildi": false,
  "alp_bulut_istemci_cpu_sn": 1.6777,
  "basarisiz_testler": [],
  "cozulen_eylemler": [
    "EYLEM-173022",
    "EYLEM-173021"
  ],
  "depo": "alpalbayrak91-boop/erdos-kucuk-degerler",
  "depo_ana_dal_commit": "e5901dcc012e103d8182e611e0ac6c398c0c4484",
  "dosyalar": [
    {
      "bayt": 71105,
      "sha256": "f7b6eab46f976ac93afd1a2a714fb039f872b05ecb3ec1ac500fd0ba0225ec1d",
      "yol": "tools/modal_strat_6f146b5d98_unittest_drat_runner.py"
    },
    {
      "bayt": 9498,
      "sha256": "4aeed6c839c000d117f2b8c9e24814926fa97b6318ce3e07439339b98b37b9e8",
      "yol": "tests/test_modal_strat_6f146b5d98_unittest_drat.py"
    },
    {
      "bayt": 47413,
      "sha256": "439aa50434c5b52fb91417b9f58e39600626f29674dcf7703adf5bef17ff5793",
      "yol": "results/strat_6f146b5d98_modal_unittest_drat_teslim.json"
    },
    {
      "bayt": 115,
      "sha256": "c1b6dd509b369fe5d1620a0ae0dbfbbe257e20814ae730c532f1a50add300d65",
      "yol": "results/strat_6f146b5d98_modal_unittest_drat_teslim.json.sha256"
    }
  ],
  "drat_trim_ozeti": {
    "drat_trim_ikili_sha256": "7c79217eb9356725829b6cecada8fdfee594b095836c3aa2641a6b3738cf0609",
    "drat_trim_kaynak_commit": "2e3b2dc0ecf938addbd779d42877b6ed69d9a985",
    "eylem173021_silindir_b2_dogrulanan": 7,
    "eylem173021_silindir_b2_toplam": 7,
    "kismi_turetme_s_derivation": [
      "data/erdos609_k17_c357/k9_nosym_c3c5.drat"
    ],
    "lrat_cpp_capraz_dogrulanan": 23,
    "s_verified_toplam": 23,
    "toplam_incelenen_cift": 24
  },
  "hata_veren_testler": [],
  "atlanan_testler": [
    {
      "modul": "test_eqth_issue499_axiom_audit.py",
      "neden": "BLG-E5AE9AFF Lean file not present",
      "test_id": "test_eqth_issue499_axiom_audit.TestEqthIssue499AxiomAudit.test_choice_free_completeness_lean_file_clean"
    },
    {
      "modul": "test_hp_fold_switch_neon_u128_20261205.py",
      "neden": "rustc not installed in environment",
      "test_id": "test_hp_fold_switch_neon_u128_20261205.TestHPFoldSwitchNeonU128.test_rust_u128_binary_l4_to_l15"
    }
  ],
  "hesap": "mahmutmaho3169",
  "konu_id": "KONU-4-ONCU-ARGE-VITRIN",
  "maliyet_usd": {
    "aylik_ucretsiz_havuz_usd": 30.0,
    "guvenli_ust_sinir_usd": 28.5,
    "net_faturalanan_usd": 0.0,
    "para_birimi": "USD",
    "tahmini_havuz_tuketimi_usd": 0.013017
  },
  "modal_app_id": "ap-0GzlBQGJAOw3gv7M7O5mk1",
  "model": "Carbon",
  "paket_kodu": "STRAT-6F146B5D98",
  "unittest_ozeti": {
    "atlanan": 2,
    "basarili": 1220,
    "basarisiz": 0,
    "cpp_gpp_hata_veya_basarisiz": 0,
    "cpp_gpp_modul_sayisi": 9,
    "cpp_gpp_test_sayisi": 49,
    "hata": 0,
    "kesfedilen_modul_sayisi": 252,
    "modal_paralel_duvar_sn": 64.8129,
    "paralel_shard_sayisi": 16,
    "toplam_test": 1222
  }
}
```
