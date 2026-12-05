# EYLEM-81526 (Tekrar 2) — Colab Pro/Ultra Tek Kosum 81/81 Test Kaniti (STRAT-44CFA9A8F5)

- **Paket Kodu**: `STRAT-44CFA9A8F5`
- **Eylem ID**: `EYLEM-81526` (tekrar 2, sahip: `agy`, teslim: `gugilokan7`)
- **Konu**: `KONU-4-ONCU-ARGE-VITRIN`
- **Butce Kalemi**: `MATEMATIK_REKOR` (maliyet: `0.00 USD`, Colab CU: `1759.69 -> 1759.68`, tuketim `0.01 CU`, oturum kapatildi)
- **Hedef Depo**: `github/alplab-vendi-ast-synth` (HEAD `7afff7b` + calisma agacindaki tum `tests/test_*.py` dosyalari, toplam **81 dosya** — EYLEM-81526 kapsamindaki 80 dosya + yeni `test_schur_conditional_kdpp_ast_operator.py`)
- **Donanim**: Google Colab Pro/Ultra High-RAM CPU (`8 vCPU`, `50.99 GiB RAM`, `Linux-6.6.159+-x86_64-with-glibc2.39`, Python `3.13.18`, `pytest 8.4.2`)
- **Tek Kosum Komutu**: `PYTHONPATH=src python3 -m pytest tests/ --continue-on-collection-errors -v --tb=short --durations=25`
- **Zaman**: `2026-12-05T03:42:06Z` -> `2026-12-05T03:46:22Z` (`248.78s` pytest / `255.61s` toplam, **0 timeout**)
- **Ham Log**: `docs/colab_vendi_ast_synth_81tests_STRAT-44CFA9A8F5.log` (`99609` bayt, `744` satir)
- **Log SHA-256**: `5a1c379a92b3f5f6c4a5983711c9cb52ab916f93ba4220bab7ccce64d3ce6328`
- **JSON Ozet**: `data/colab_vendi_ast_synth_81tests_STRAT-44CFA9A8F5.json` (`sha256=c0c106aab3a3dfcd71abd53c25b75d382ac9c56bf57a59f64d669d22c76679cf`)

## Genel Sonuc Ozeti (Tek Kosum)

| Metrik | Deger |
| --- | --- |
| Toplam test dosyasi | 81 |
| Gecen dosya (PASS) | 74 |
| Kalan dosya (FAIL) | 4 |
| Derleme/Toplama hatasi (ERROR) | 3 |
| Zaman asimi (TIMEOUT) | 0 |
| Gecen test vakasi (passed) | 637 |
| Kalan test vakasi (failed) | 5 |
| Hata (errors) | 3 |
| Atlanan (skipped) | 4 |
| Pytest cikis kodu | 1 |

> Pytest ozet satiri: `======== 5 failed, 637 passed, 4 skipped, 3 errors in 248.78s (0:04:08) ========`

## Kapsam Ayirimi: STRAT-8A19771CCF + LPT v74 vs. Disindaki 78 Dosya

| Kapsam | Dosya | PASS | FAIL | ERROR | Gecen Vaka | Kalan Vaka | Hata | Atlanan |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| STRAT-8A19771CCF + LPT v74 | 3 | 2 | 1 | 0 | 14 | 1 | 0 | 4 |
| **STRAT-8A19771CCF + LPT v74 Disi** | **78** | **72** | **3** | **3** | **623** | **4** | **3** | **0** |
| **Toplam** | **81** | **74** | **4** | **3** | **637** | **5** | **3** | **4** |

### Onceki STRAT-7412F2429D Kosumuna Gore Fark
- `STRAT-7412F2429D` kosumunda 60 sn limitiyle zaman asimina ugrayan **7 dosyanin tamami** (`test_aws_oss_nov30_v32_bridge.py`, `test_evomem_vas_eqsat_v32.py`, `test_konu4_mobius_fts_g83v20.py`, `test_odessy_narcissus_conjunctive_ast_vitrin.py`, `test_proofgate_live_tvg_v622_conformal_router.py`, `test_shiftscreen_ohsf_bn_ebh_vendi_v20.py`, `test_shiftscreen_ohsf_delayed_ebh_odessy_v68.py`) Colab tek kosumunda **0 timeout ile PASS** verdi.
- Yeni 81. dosya `tests/test_schur_conditional_kdpp_ast_operator.py` tam kosumda PASS verdi.

## Basarisiz ve Hatali 7 Dosyanin Kok Nedenleri

| Dosya | Durum | Vaka (P/F/E/S) | Kok Neden |
| --- | --- | --- | --- |
| `tests/test_k4_box4_conesplit_benders_and_patch_v710.py` | FAIL | 4/2/0/0 | `test_03` `cert["certified"]` False; `test_06` `reports/box_filter_4_1635_conesplit_1643leaf_certificate.json` eksik |
| `tests/test_lpt_ast_chunked_verifier_v74.py` | FAIL | 6/1/0/0 | `test_lpt_scheduler_exact_partition_and_bulkhead_guard`: ilk LPT parcasindaki alt pytest kosumu `exit_code=1` dondu |
| `tests/test_modal_vendi_serverless_sat_ast_offloader.py` | FAIL | 9/1/0/0 | `compound_trap_monthly_batches`: `64 != 53` |
| `tests/test_v630_g70_eg_residue_lev_dissent_sarif_router.py` | FAIL | 3/1/0/0 | `pyproject.toml` `[project.scripts]` icinde `proofgate-g70-v70-baseline-sarif` anahtari eksik (`KeyError`) |
| `tests/test_proofgate_g69_cli_router.py` | ERROR | 0/0/1/0 | `ImportError: cannot import name 'G69_ADAPTER_VERSION' from 'alplab_vendi_ast_synth'` |
| `tests/test_proofgate_g70_cli_router.py` | ERROR | 0/0/1/0 | `ImportError: cannot import name 'G70_ADAPTER_VERSION' from 'alplab_vendi_ast_synth'` |
| `tests/test_vendi_triad_3simplex_v3v4_hypergraph_pruner.py` | ERROR | 0/0/1/0 | `ModuleNotFoundError: No module named 'alplab_vendi_ast_synth.vendi_triad_3simplex_v3v4_hypergraph_pruner'` |
