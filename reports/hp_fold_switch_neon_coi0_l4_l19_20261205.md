# 2D Square-Lattice HP Fold-Switching: Neon (COI=0) Independent u128 Verification (L=4..18) & L=19 Extension

- **Package**: `FLEX-202612051805-6321E4` | **Topic**: `KONU-10-DISIPLINLERARASI-BILIM`
- **Second Independent Referee (Neon, COI=0)**: `veira8897` (independent of both `hortazork@gmail.com` and `taylanyaylan78`)
- **Upstream Discovery**: `V15-TUR-20261205180523-F5B709` (`hortazork@gmail.com`, L=4..15)
- **First COI=0 Verification**: `V15-TUR-20261205203100-810576` (`taylanyaylan78`, C++17 64-bit, L=4..18)
- **Engine**: Clean-room Rust `u128` 128-bit contact-mask engine (`tools/hp_fold_switch_neon_u128_verifier_20261205.rs`) + Python unittest suite (`tests/test_hp_fold_switch_neon_u128_20261205.py`, 4/4 OK in 2.684s).

## 1. Exact Census Table (L = 4..19)

| L | SAWs (D4) | cmaps | U | D_str | iso | FS_edge | FS_seq | Neut | Int | End | End_dE2 | End_dk1 | PalFS | Viol |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 5 | 2 | 4 | 1 | 0 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| 5 | 13 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 6 | 36 | 8 | 7 | 3 | 1 | 0 | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| 7 | 98 | 14 | 10 | 2 | 0 | 0 | 0 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| 8 | 272 | 41 | 7 | 5 | 3 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 9 | 740 | 78 | 6 | 4 | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 10 | 2,034 | 212 | 6 | 4 | 3 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| 11 | 5,513 | 424 | 62 | 14 | 0 | 6 | 12 | 68 | 6 | 0 | 0 | 0 | 0 | 0 |
| 12 | 15,037 | 1,113 | 87 | 25 | 0 | 8 | 15 | 76 | 8 | 0 | 0 | 0 | 0 | 0 |
| 13 | 40,617 | 2,309 | 173 | 52 | 7 | 14 | 24 | 158 | 12 | 2 | 0 | 0 | 0 | 0 |
| 14 | 110,188 | 5,953 | 386 | 130 | 26 | 60 | 99 | 296 | 52 | 8 | 0 | 0 | 0 | 0 |
| 15 | 296,806 | 12,495 | 857 | 218 | 38 | 158 | 259 | 902 | 140 | 18 | 0 | 0 | 0 | 0 |
| 16 | 802,075 | 31,940 | 1,539 | 456 | 106 | 352 | 556 | 1,364 | 328 | 24 | 4 | 4 | 0 | 0 |
| 17 | 2,155,667 | 67,389 | 3,404 | 787 | 231 | 496 | 768 | 3,644 | 416 | 80 | 0 | 0 | 0 | 0 |
| 18 | 5,808,335 | 170,670 | 6,349 | 1,475 | 337 | 1,714 | 2,490 | 6,456 | 1,554 | 160 | 16 | 4 | 0 | 0 |
| **19** | **15,582,342** | **363,010** | **13,454** | **2,726** | **596** | **3,434** | **5,045** | **14,826** | **3,118** | **316** | **14** | **6** | **0** | **0** |

## 2. Key Verification & Discovery Highlights

1. **100% Dual-Referee Agreement (L=4..18)**: Every single integer across all 15 chain lengths (`L=4..18`, 165 table entries) matches `taylanyaylan78`'s C++17 verifier and `hortazork`'s `L=4..15` Python/C census.
2. **External Literature & OEIS Cross-Checks**:
   - `8 * SAWs_D4(L) - 4 == A001411(L-1)` verified for all `L=4..19` (`L=19`: `124,658,732`).
   - `U(15..19)` and `D_str(15..19)` match Irback & Troein (2002, `arXiv:cond-mat/0201009`) Table 1 (`L=19`: `U=13,454`, `D_str=2,726`).
   - Local OEIS (392,167 sequences, Jan 2026) and live `oeis.org` search return **0 matches** for `FS_edge(4..19)` and `iso(4..19)`.
3. **New L=19 Extension & Odd-Length Parity Refutation**:
   - Overcoming the 64-bit contact-pair limit (`L=19` has 72 bipartite non-bonded pairs -> native Rust `u128`), we computed `L=19` in 45.89s across 15,582,342 D4-reduced SAWs and 524,288 sequences.
   - Across all 6,242 fold-switching bridges (`L=4..19`: 5,634 interior + 608 endpoint), **0 violations** of the Lean 4 selection rules occur.
   - **Refuted Hypothesis**: At `L=15..18`, `End_dE2 = [0, 4, 0, 16]` and `End_dk1 = [0, 4, 0, 4]` suggested an even/odd parity prohibition. At **odd `L=19`**, `End_dE2(19) = 14` and `End_dk1(19) = 6`, refuting the parity hypothesis (e.g., `HPPHPHPHPPHPPHHPPHP -> HPPHPHPHPPHPPHHPPHH`, pos 18, `e: 7 -> 9`, `dk: 0 -> 3`; `PHHPHPHPPPPHHPPHPHP -> HHHPHPHPPPPHHPPHPHP`, pos 0, `e: 6 -> 8`, `dk: 1 -> 3`).
   - `PalFS(4..19) = 0` remains unbroken.
