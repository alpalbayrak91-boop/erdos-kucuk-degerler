# WP1 Pre-Registered Paired Lean 4 Proof-Repair and Specification-Drift Ablation (v1.7)

Public pre-registration artifacts, deterministic zero-float validator, `Lean 4 --trust=0` 8-lemma smoke manifest (`50%` external `google-deepmind/formal-conjectures`), and Monte Carlo lemma-clustered power calibration for **WP1** (January-July 2027 study).

## Contents

- `WP1_PREREGISTERED_PROTOCOL_AND_ANALYSIS_PLAN_V17.md` — Full pre-registered experimental design, exact `Claude Code` CLI print-mode flags (`--tools ""` single-pass Arm A vs `--tools "Read,Edit,Bash"` `--max-turns 8` Arm B), post-run immutable `Spec.lean` `@theorem` + `--trust=0` + `{propext, Classical.choice, Quot.sound}` axiom-whitelist audit, external `formal-conjectures` (`S3 >= 50%`) broken-lemma selection rules, and lemma-clustered sign-flip permutation analysis plan.
- `wp1_run_schema_v17.json` — Machine-readable schema (`alplab.wp1_ablation.v1_7`) with zero generation-seed or retired-model assumptions.
- `wp1_synthetic_dryrun_manifest_v17.json` — 8-lemma zero-credit smoke manifest (`S1=2`, `S2=2`, `S3=4` [`50%` external]), live-verified on `Lean 4.37.1 --trust=0` (`8/8` broken snapshots fail pre-repair; `8/8` repaired modules + sanity witnesses pass `--trust=0` with standard axioms only).
- `wp1_v17_protocol_gate.py` — Zero-float structural & quota gate enforcing `--tools ""` on Arm A, `Read,Edit,Bash` + `--max-turns >= 6` on Arm B, `S3 >= 50%`, `S1 <= 25%`, `S2 <= 25%`, and target-theorem sanity-witness binding.
- `wp1_power_simulation_v17.py` & `wp1_power_simulation_results_v17.json` — 2,000-replicate Monte Carlo power and Type-I error calibration across `N in {80, 100}` and `ICC rho in {0.3, 0.5, 0.7}`.
- `wp1_exact_replay_and_cluster_analyzer_v17.py` — Zero-float exact-rational `--trust=0` kernel-replay and lemma-clustered permutation/bootstrap analysis engine.
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest of all files in this pre-registration bundle.

## Quick Verification

```bash
python3 wp1_v17_protocol_gate.py
```

License: Code under MIT; protocol text and manifest data under CC BY 4.0.
