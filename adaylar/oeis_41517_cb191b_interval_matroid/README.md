# OEIS-41517-CB191B-1 (`P(1..24)`) & OEIS-41517-CB191B-2 (`S(1..24)`) — Bit-Parallel C11/OpenMP Solver & b-file Package

SPDX-License-Identifier: MIT

## Overview

This directory contains the dual-referee approved (`IKILI_ONAYLI`, `YAYINA_ACIK`) OEIS sequence drafts and standard OEIS b-files extended through **`n = 24`** (plus companion `B(0..24)` and circuit sequence `C(1..23)`) for the interval transversal matroid `T_n` on all `n*(n+1)/2` nonempty subintervals `[a, d]` of `{1..n}`, computed via `OP-K4-SLACK-ENVELOPE-AUTOMATON-V1` and `OP-K4-PASSENGER-FACTORED-ENVELOPE-V2` (`tools/slack_envelope_ps_passenger_n24.c` & `tools/slack_envelope_ps_bfile.c`):

1. **`OEIS-41517-CB191B-1` (`P(1..24)`, offset 1, `IKILI_ONAYLI` / `YAYINA_ACIK`)** — Number of cut-connected (straddle-complete) bases of `T_n`:
   - Draft: `oeis_draft_P_41517_CB191B_1.txt`
   - b-file (`n = 1..24`): `b_OEIS_41517_CB191B_1.txt` (`P(23) = 1259810449038218433264795236614882`, `P(24) = 107194211891386872504301356377946144`)
2. **`OEIS-41517-CB191B-2` (`S(1..24)`, offset 1, `IKILI_ONAYLI` / `YAYINA_ACIK`)** — Number of Dulmage-Mendelsohn irreducible (proper-tight-free) bases of `T_n`:
   - Draft: `oeis_draft_S_41517_CB191B_2.txt`
   - b-file (`n = 1..24`): `b_OEIS_41517_CB191B_2.txt` (`S(23) = 73045503368181306161344470159270`, `S(24) = 6224551368744031206739296374912712`)
3. **Companion `OEIS-20240-715895-2` (`B(0..24)`, offset 0, `IKILI_ONAYLI`)** — Total number of bases of `T_n`:
   - b-file (`n = 0..24`): `b_OEIS_20240_715895_2.txt` (`B(23) = 1292295858391997170082814196646184`, `B(24) = 109831867183482904557120098586029106`)
4. **Companion `OEIS-62147-D4A719-1` (`C(1..23)`, offset 1, `ADAY` awaiting Neon referee)** — Total number of circuits of `T_n`:
   - Draft: `oeis_draft_C_CIRCUITS_TN.txt`
   - b-file (`n = 1..23`): `b_OEIS_CIRCUITS_TN.txt` (`C(22) = 74872822629236919018555850895031`, `C(23) = 6373377438102347734129885759165198`)

## Algorithmic Compression & Dual-Prime CRT Verification

- **`2^r` Dense Popcount-Telescoping Automaton (`B` and `P`)**: Collapses Catalan `C_{r+1}` Hall-slack profiles losslessly to `2^r` states (`2^23 = 8,388,608` states at `r = 23` vs `C_24 = 1,289,904,147,324`, a `153,768.57x` state reduction).
- **`OP-K4-PASSENGER-FACTORED-ENVELOPE-V2` (`S`)**: Factors the suffix-inert origin slack `s_1 in {1, ..., E_r(2) + 1}` out of the `A045623` DP hash key into a tight vector `vec[1 .. target_e2 + 1]`, reducing peak active hash keys by **`6.83x`** at `n = 24` (`153216173` unfactored -> `22429032` passenger-factored) and terminal table keys by `(r + 2) / 2` (`13x` at `r = 24`).
- **Paired Single-Pass Dual-Prime CRT Cross-Verification (`--verify-crt`)**: Independently recomputes `B(1..24)`, `P(1..24)`, and `S(1..24)` via unfactored scalar `2^r` and `A045623` automata with MurmurHash3 mixing modulo `MOD1 = 2^64 - 59` and `MOD2 = 2^64 - 83` (`MOD1 * MOD2 > 3.40e38 >> B(24) ~ 1.10e35`).
- **Pure-Init Lean 4.36.0 Soundness (`--trust=0 -DwarningAsError=true`)**:
  - `formal/SlackEnvelopeAutomatonSoundness.lean` (8 universal theorems)
  - `formal/SlackEnvelopeSplitOriginA045623Soundness.lean` (8 universal theorems)
  - `formal/SlackEnvelopePassengerFactoringSoundness.lean` (8 universal theorems; zero `sorry`, zero `decide`)

## Build & Reproduce

```bash
gcc -std=c11 -O3 -march=native -fopenmp -Wall -Wextra -Werror \
  tools/slack_envelope_ps_passenger_n24.c -o /tmp/slack_envelope_ps_passenger_n24

/tmp/slack_envelope_ps_passenger_n24 --max-n 24 --verify-crt \
  --bfile-dir adaylar/oeis_41517_cb191b_interval_matroid \
  --json-out data/oeis_41517_cb191b_ps_n24_certificate.json
```
