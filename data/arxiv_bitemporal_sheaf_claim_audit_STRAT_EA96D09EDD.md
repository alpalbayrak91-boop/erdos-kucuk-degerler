# arXiv Cok-Ajanli Hafiza Makalesi (Bitemporal AGM/Sheaf) Iddia Denetimi ve Dogrulama Taniklari

- **Paket:** `STRAT-EA96D09EDD` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Tarih:** 2026-12-02
- **Denetlenen Taslak:** `reports/arxiv_bitemporal_agm_sheaf_paper_draft.md` (2026-11-26)
- **Kural:** Makale iddialari yalnizca dogrulanmis olcumlerle desteklenir; dogrulanmamis iddialar acikca `DOGRULANMAMIS` olarak isaretlenir. Para birimi yalnizca USD.

## 1. Dogrulanmis Olcumler ve Taniklar (`DOGRULANDI`)

| ID | Iddia / Bilesen | Durum | Dogrulanmis Kanit ve Olcum |
| :--- | :--- | :--- | :--- |
| C1 | Curry-Ghrist-Nanda (arXiv:1312.6454) ayrik Morse kapsul derleme Lean 4.36.0 aynasi | **DOGRULANDI** | `formal/BitemporalSheafMorseSync.lean` (`hub_sandbox_lean` exit_code=0, 0 sorryAx, 7/7 `#print axioms`: `chain3_euler`, `chain3_h1_vanishes`, `twistedCycle3_euler`, `twistedCycle3_not_h1_vanishes`, `twistedCycle3_only_zero_global_section`, `untwistedCycle3_euler`, `untwistedCycle3_not_h1_vanishes`). |
| C2 | Lean-Python senkron dogrulamasi ve `H^1 != 0` -> `CohomologyObstructionError` yakalama | **DOGRULANDI** | `tools/bitemporal_sheaf_morse_and_arena_audit.py`: `chain3Sheaf` (H^1=0, chi=1, kayipsiz provenance lift), `untwistedCycle3Sheaf` (`dim_Q H^1 = 1`), `twistedCycle3Sheaf` (`|H^1_tor(Z)| = 2`, Z/2Z burulma engeli), `frustrated_diamond5_O2` (`dim_Q H^1 = 2`) — 3/3 engelli durumda `CohomologyObstructionError` yakalandi. |
| C3 | Sheaf Laplacian O(d) Orthogonal Procrustes olcumu (yerel CPU/NumPy tanigi) | **DOGRULANDI (YEREL)** | `tools/sheaf_laplacian_procrustes_eval.py` (`deterministic_sha256=3cbc30abda3e1657`, 12 senaryo, d in {2,4,8,16,32}): `acyclic_chain4` lambda_0=0, dim H^0=d, ortho_err <= 1e-14; `twisted_cycle3_negI` lambda_0=1.0, holonomy_defect=2*sqrt(d); `frustrated_diamond5_d4` lambda_0=0.7639320225, dim H^1=4; `noisy_ring6_d16` sigma 0.0 -> 0.05 -> 0.25 ile holonomy_defect 0.0 -> 0.1686 -> 0.9601 ve lambda_0 0.0 -> 2.61e-7 -> 7.65e-6 monoton artis. |
| C4 | MemoryArena + BeliefShift 100-sorguluk deterministik retrieval-only kiyaslamasi | **DOGRULANDI (RETRIEVAL-ONLY)** | `benchmarks/memory_arena_bitemporal_eval.py --assert-gates` (`deterministic_sha256=eebd7012822bca5d`, 436 epizot, 360 kenar, 100 sorgu): T1 celiski sizmasi 1.0 -> 0.0 (BRA 0.2 -> 1.0, CRR 0.0 -> 1.0); T2 deadend terslenmesi 1.0 -> 0.0; T3 2-hop recall@5 0.0 -> 1.0; T4 FOCUS jeton azaltimi %74.96 (genel %45.99), P0/P1 ve kanit koruma %100. |
| C5 | Canli PG17 tablo hacimleri (2026-12-02 guncellemesi) | **DOGRULANDI** | Canli PG17 sorgusu (2026-12-02): `alplab_episodes=14360`, `alplab_memories=241`, `alplab_chunks=283` (2026-11-26 taslagindaki `7513` epizot artik tarihsel anlik goruntudur). |

## 2. Dogrulanmamis / Eksik Iddialar (`DOGRULANMAMIS` — Makalede Isaretlenmeli)

| ID | Taslaktaki Iddia / Eksik | Durum | Gerekce ve Kapatma Yolu |
| :--- | :--- | :--- | :--- |
| U1 | Modal 30 USD/ay sunucusuz bulut havuzunda uzaktan Sheaf Laplacian O(d) Procrustes calistirmasi | **DOGRULANMAMIS** | `alp-bulut` uzerinde `modal` SDK ve `MODAL_TOKEN_ID` / `MODAL_TOKEN_SECRET` kimlik bilgileri bulunmuyor. Kod Modal giris noktasiyla hazir (`tools/sheaf_laplacian_procrustes_eval.py`), ancak uzaktan Modal calistirmasi icin Alp tarafindan Modal hesabi/tokeni tanimlanmali (`ALP_GEREKLI`). |
| U2 | MemoryArena (arXiv:2602.16313) canli kapali-dongu LLM-cevre uretimi (TSR, GRR, 100 epizot basi USD maliyet) | **DOGRULANMAMIS** | Mevcut dogrulama yalnizca 100-sorguluk retrieval-only simulasyondur. Token butcesi nedeniyle tam kapali-dongu LLM calistirmasi 4 alan x 3 yorunge = **N=12** orneklem (azami 4,000 jeton/yorunge, toplam <=48,000 jeton, 0.00 USD ucretli API) ile sinirlandirildi (`tools/bitemporal_sheaf_morse_and_arena_audit.py`). Canli LLM sonuclari elde edilene kadar makalede `PLANLI / DOGRULANMAMIS` olarak isaretlenmelidir. |
| U3 | Taslaktaki 2026-11-26 tarihli `96.6 ms` PPR gecikmesi ve `5,673/5,673` FalkorDB outbox paritesi | **TARIHSEL_ANLIK_GORUNTU** | 2026-11-26 tarihli anlik goruntudur; bu turda yalnizca PG17 satir sayilari (`14360` epizot) yeniden dogrulandi, FalkorDB paritesi ve canli PPR gecikmesi yeniden olculmedi. |
