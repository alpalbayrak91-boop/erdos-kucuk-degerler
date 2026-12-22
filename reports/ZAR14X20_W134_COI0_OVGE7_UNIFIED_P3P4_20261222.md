# Zarankiewicz z(14, 20; 3, 3) (w = 134): COI=0 Audit, Complete ov >= 7 Certificate Soundness, Portable Unified Chain, and Fast Pre-Indexed n_8 = 3 P3/P4 Verification

- **Package**: `FLEX-202612150740-FDEFA9`
- **Topic**: `KONU-3-LEAN4-META-DENETIM`
- **Author**: Alp Albayrak (Istanbul, Turkiye; AI contribution disclosed per repository policy)
- **Date**: 2026-12-22

## 1. Executive Summary & COI=0 Audit Findings

Independent COI=0 audit of `ZAR14X20-ZINCIR-BIRLESTIR-01` (`origin/feat/FLEX-202612120344-BF07AB`), merged PR #72 (`edadb4819c11f2563de09ba69c163dd1f6df6b84`), and the `n_8 = 3` remaining 4-profile frontier (`P1, P2, P3, P4`) uncovered and closed two verification soundness/portability gaps and published fast `python3 -O` verification for `P3` and `P4`:

1. **Defect D1 (`ov_certs` `ov >= 7` Silent Truncation in `mir_mbf_verifier.py` and `verify_zar14x20_w134_unified_chain_20261215.py`)**:
   Both verifiers truncated the two-column overlap loop at `hi = min(d1, d2, 6)` instead of `hi = min(d1, d2)` and omitted exact key-set equality on `rec["ov_certs"]`.
   - Across the 96 `stage2_2col_empty_pair` (`ov_certs`) records in `data/zarankiewicz_14x20_w134_certificates_20261208.json` (`589` total overlap certificates), **89/96 records have `min(d1, d2) >= 7`** (up to `max ov = 9`), containing **206 exact integer Farkas certificates at `ov in {7, 8, 9}`** that were previously skipped without verification.
   - Fixing `hi = min(d1, d2)` with exact key-set equality (`set(ov_certs.keys()) == {str(ov) for ov in range(lo, hi + 1)}`) and adding `s_in` / `s_out` tag aliases in `eval_d88_venn_tag` verifies all **589/589** `ov_certs` certificates (`383` at `ov <= 6` + `206` at `ov >= 7`) from scratch.

2. **Sharp Universal Pure-Init Lean 4 Proof for `ov >= 7` (`W <= 50 + 76 = 126 < 134`)**:
   In `formal/Zar14x20W134UnifiedChainAccounting20261215.lean`, we prove constructively (without `decide` or Mathlib) the tight nonlinear LP dual inequality
   `18 * c <= 48 + c * (c - 1) * (c - 2)` for all `c : Nat` (tight at `c = 3` and `c = 4`).
   Decomposing any `14 x 20` `K_{3,3}`-free binary matrix across a 7-row block `I` inside a two-column overlap of size `ov >= 7` and its 7-row complement `Ic`:
   - On `I`: the 2 fixed columns contribute `14` ones and saturate every row triple in `I` (`sumTriples bsI = 0`), forcing each of the 18 tail columns to have at most 2 ones in `I`, so `14 + sumList bsI <= 50`.
   - On `Ic`: all 20 columns satisfy `sumTriples csIc <= 6 * 2 * C(7, 3) = 420`, yielding `18 * sumList csIc <= 48 * 20 + 420 = 1380`, hence `sumList csIc <= 76`.
   - Total weight satisfies `W <= 50 + 76 = 126 < 134` (matching clean-room dynamic programming over all `ov in {7..14}`: `126, 118, 114, 104, 100, 100, 82, 64`).

3. **Portable CI-Ready Unified Chain Reconciliation (`1,827` Base + `7` Strict `CLOSED` Overlay = `1,834 / 1,857`)**:
   - Added `data/zar14x20_w134_frontier_88_to_79_certs.json` (`24,080 B`, SHA-256 `0393b89a7a651d8d89067613f5cbe265e8c835e0e84e7d010f7b5e6b52a1ea6c`) to `data/` and removed all hardcoded host paths and `subprocess` calls from `tools/verify_zar14x20_w134_unified_chain_20261215.py`.
   - Re-verifies from scratch all `22` difference profiles (`open_52 \ open79_n8le3`, `177` exact integer Farkas certificates: `20` from `d88` = `97` certs + `2` `n_8 = 4` from `d79` = `80` certs) and enforces `status == "CLOSED"` on post-Dec-11 `n_8 = 3` layers (`1,827 + 3 + 0 + 4 + 0 = 1,834` closed, `23` open, keeping the 4 `FRONTIER_NARROWED_*` `n_8 = 3` profiles in the open set).

4. **Fast Pre-Indexed `n_8 = 3` `P3` & `P4` Certificate Verification (`1,572` Certificates in ~21s under `python3 -O`)**:
   - Published `data/zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz.b64` (`742` Farkas + `8` trivial = `750` certs: complete closures of `P3 = 8:3,7:9,6:7,5:1` on `ORB3[7]` and `ORB3[2]` + Wave-1 6-col closure of `5/11` 5-col orbits on `ORB3[3] + 3277`), `data/zar14x20_w134_n8eq3_p4_orb7_certs_20261215.json.xz.b64` (`813` Farkas + `9` trivial = `822` certs: complete 2-wave 5-col closure of `P4 = 8:3,7:8,6:9` on `ORB3[7]`), and `tools/verify_zar14x20_w134_n8eq3_p3_p4_20261222.py`.
   - Using 3,432-bit exact integer triple-hit bitsets (`TRIPLE_HIT_BS`), 100% clean-room `python3 -O` verification drops from `~273s` to `~21.5s` (`12.7x` speedup).
   - Together with `P1` and `P2`, open `n_8 = 3` `(profile, ORB3)` pairs across `{P1, P2, P3, P4}` drop from `13 -> 9 -> 6`: `P3` (`ORB3[3, 16]`) and `P4` (`ORB3[2, 3, 8, 16]`).

## 2. Negative Finding Recorded (`OLUMSUZ_BULGU`)

Unpruned 1-pass cross-weight bitset path-consistency (`G_{7,7}` + `G_{7,6}` + `|m_7 cap m'_7 cap m_6| <= 2`) without prior global MBF LP row-triple narrowing kills `0` vertices and `0` edges across all 6 remaining `(profile, ORB3)` pairs (`E_{7,7} = 572452, 247968, 450810, 397386, 582154, 261792`), proving that global row-triple MBF LP tightening is strictly necessary before local graph consistency can prune.
