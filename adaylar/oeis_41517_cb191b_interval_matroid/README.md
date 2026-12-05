# OEIS-41517-CB191B-1 (`P(1..22)`) & OEIS-41517-CB191B-2 (`S(1..22)`) — Bit-Parallel C11/OpenMP Solver & b-file Package

SPDX-License-Identifier: MIT

## Overview

This directory contains the dual-referee approved (`IKILI_ONAYLI`, `YAYINA_ACIK`) OEIS sequence drafts and standard OEIS b-files through `n = 22` for the interval transversal matroid `T_n` on all `n*(n+1)/2` nonempty subintervals `[a, d]` of `{1..n}`, computed via `OP-K4-SLACK-ENVELOPE-AUTOMATON-V1` (`tools/slack_envelope_ps_bfile.c`):

1. **`OEIS-41517-CB191B-1` (`P(1..22)`, offset 1)** — Number of cut-connected (straddle-complete) bases of `T_n`:
   - Draft: `oeis_draft_P_41517_CB191B_1.txt`
   - b-file (`n = 1..22`): `b_OEIS_41517_CB191B_1.txt`
2. **`OEIS-41517-CB191B-2` (`S(1..22)`, offset 1)** — Number of Dulmage-Mendelsohn irreducible (proper-tight-free) bases of `T_n`:
   - Draft: `oeis_draft_S_41517_CB191B_2.txt`
   - b-file (`n = 1..22`): `b_OEIS_41517_CB191B_2.txt`
3. **Companion `OEIS-20240-715895-2` (`B(0..22)`, offset 0)** — Total number of bases of `T_n`:
   - b-file (`n = 0..22`): `b_OEIS_20240_715895_2.txt`

## Exact State-Space Compression & Dual-Prime CRT Verification

- **`2^r` Prefix-Minimum Slack-Envelope Automaton (`B` and `P`)**: Collapses Catalan `C_{r+1}` Hall-slack profiles losslessly to `2^r` states (`2^21 = 2,097,152` states at `r = 21` vs `C_22 = 9,148,256,364,040`, a `4,362,228.28x` state reduction).
- **`A045623` Split-Origin Slack-Envelope Automaton (`S`)**: Tracks full-prefix slack `s_1 in {1, ..., E_r(2) + 1}` alongside the proper-suffix prefix-minimum envelope `(d_3, ..., d_r) in {0, 1}^(r-2)`, yielding `(r + 2) * 2^(r - 3)` states (`6,029,312` states at `r = 21`).
- **Two-Phase Invariant Shard Transpose & Touched-Slot Hash Table**: Eliminates empty-slot linear scans and inner-loop atomic locks across OpenMP threads.
- **Independent Dual-Prime CRT Cross-Verification (`--verify-crt`)**: Recomputes `B(1..22)`, `P(1..22)`, and `S(1..22)` using a distinct 32-shard (`u_split_b = 6`, `u_split_s = 7`) geometry and distinct multiplicative hash modulo `MOD1 = 2^64 - 59` and `MOD2 = 2^64 - 83` (`MOD1 * MOD2 > 3.40e38 >> C(253, 22) ~ 7.35e30`).
- **Pure-Init Lean 4.36.0 Soundness (`--trust=0 -DwarningAsError=true`)**:
  - `formal/SlackEnvelopeAutomatonSoundness.lean` (8 universal theorems)
  - `formal/SlackEnvelopeSplitOriginA045623Soundness.lean` (8 universal theorems; zero `sorry`, zero `decide`)

## Build & Reproduce

```bash
gcc -std=c11 -O3 -march=native -fopenmp -Wall -Wextra -Werror \
  tools/slack_envelope_ps_bfile.c -o /tmp/slack_envelope_ps_bfile

/tmp/slack_envelope_ps_bfile 22 --verify-crt \
  --bfile-dir adaylar/oeis_41517_cb191b_interval_matroid
```
