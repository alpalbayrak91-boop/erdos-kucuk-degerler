# Zarankiewicz z(14, 20; 3, 3) w = 134: PR #73/#70 COI=0 Audit + P4 ORB3[8] & ORB3[2] Full Closures + P3/P4 ORB3[3, 16] Frontier Reductions

- **Author:** Alp Albayrak (Istanbul, Turkiye)
- **Package:** `IS-ZAR14X20-PR73-PR70-COI0-VE-SON6-ORB3-20261223`
- **Date (UTC):** 2026-12-22

## 1. COI=0 Neon Audit & Main Merges (PR #70 and PR #73)
- **PR #70** (`10a94dd3bf8590018cf7ea11376427f32e3d1301`): 5/5 unittest OK (`76.236s`), Lean 4 `--trust=0 -DwarningAsError=true` exit 0 (zero forbidden tokens), merged to `main` (`360eaa93840965b1aff79e2d3b20be354a651047`).
- **PR #73** (`d4ead0e839cb6d8dc1027fb119ed6747732149a2`): 15/15 unittest OK (`35.294s`), `verify_zar14x20_w134_n8eq3_p3_p4_20261222.py` `VERIFIED_OK` (1,572 certificates, `19.091s`), Lean 4 `--trust=0 -DwarningAsError=true` exit 0, green CI (`50953278824` + `50953286884` + `ProofGate-v2.7.2-Portfolio-CI-Gate`), audited and merged to `main` (`971ccaac91e0196ee50610d5fd6eb0219cb87036`).

## 2. n_8 = 3 Remaining-6 Frontier Closures & Exact Reductions
All 4,997 exact integer Farkas / trivial certificates are packed in `data/zar14x20_w134_n8eq3_p4_orb2_orb8_and_frontier_certs_20261223.json.xz.b64` (`894,800` bytes `.xz`, SHA-256 `1e92a560d77a9d2bad6a76339b126feede57b7c225b73f6c8259fc7e68fb3c46`) and verified by `python3 -O tools/verify_zar14x20_w134_n8eq3_p4_orb2_orb8_20261223.py` (`VERIFIED_OK` in `33.708s`):

| Profile | ORB3 | Method | Result | Certificates (Farkas + Trivial) |
| --- | --- | --- | --- | --- |
| P4 (`8:3,7:8,6:9`) | `ORB3[8]` | Stage-0 4-col + Wave-1 5-col MBF | **CLOSED** (`17 -> 9 -> 0`) | `511 + 3 = 514` |
| P4 (`8:3,7:8,6:9`) | `ORB3[2]` | Stage-0 4-col + Wave-1 5-col + Wave-1 6-col MBF | **CLOSED** (`11 -> 7 -> 4 -> 0`) | `2,011 + 21 = 2,032` |
| P3 (`8:3,7:9,6:7,5:1`) | `ORB3[16]` | Stage-0 4-col + Wave-1 5-col MBF | Reduced `32 -> 19 -> 8` (pool `1,516 -> 472`) | `942 + 2 = 944` |
| P4 (`8:3,7:8,6:9`) | `ORB3[16]` | Stage-0 4-col + Wave-1/2 5-col MBF | Reduced `32 -> 21 -> 13 -> 11` (pool `1,516 -> 628`) | `890 + 3 = 893` |
| P3 (`8:3,7:9,6:7,5:1`) | `ORB3[3]` | Type-B (`1231`) Farkas localization + Wave-1 6-col MBF | `3277` forced WLOG; reduced `13 -> 8` 5-col (pool `548 -> 344`) | `382 + 0 = 382` |
| P4 (`8:3,7:8,6:9`) | `ORB3[3]` | Type-B (`1231`) Farkas localization + Wave-1/2 6-col MBF | `3277` forced WLOG; reduced `13 -> 10` 5-col (pool `548 -> 404`) | `232 + 0 = 232` |

## 3. Remaining Open n_8 = 3 Frontier (6 -> 4 Pairs)
Across `{P1, P2, P3, P4}`, open `(profile, ORB3)` pairs drop from `13 -> 9 -> 6 -> 4`:
- `P3 (8:3,7:9,6:7,5:1)`: `ORB3[3]` (8 residual 5-col orbits, pool 344) and `ORB3[16]` (8 residual 4-col orbits, pool 472).
- `P4 (8:3,7:8,6:9)`: `ORB3[3]` (10 residual 5-col orbits, pool 404) and `ORB3[16]` (11 residual 4-col orbits, pool 628).

These 4 residual pairs hit the exact 5-col/6-col MBF LP feasibility boundary and require 7-col double-MBF / 8-clique / Pure-RUP LRAT SAT closure in the next wave.

## 4. Formal Soundness
`formal/Zar14x20W134N8Eq3Son6Closure20261223.lean` compiles cleanly under Pure-Init Lean 4.36.0 (`lean --trust=0 -DwarningAsError=true`, exit 0, zero forbidden tokens), proving `integer_farkas_ub_soundness`, `type_b_localization_soundness`, `wave_elimination_monotone_soundness`, `empty_pool_closure_soundness`, and `n8eq3_frontier_accounting`.
