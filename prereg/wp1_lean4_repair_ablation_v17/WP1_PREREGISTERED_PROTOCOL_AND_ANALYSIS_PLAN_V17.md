# WP1 Pre-Registered Paired Lean 4 Proof-Repair and Specification-Drift Ablation Protocol (v1.7)

- **Protocol Version:** `1.7` (`2026-12-24`, MIT / CC BY 4.0)
- **Target Evaluation Surface:** Official `Claude Code` CLI print mode (`claude -p --output-format json --no-session-persistence`) authenticated via `claude.ai` extra usage credits (`0 USD` cash overhead).
- **Pre-Award Status:** Zero live Claude credits have been spent on confirmatory runs. All 8 smoke lemmas in `wp1_synthetic_dryrun_manifest_v17.json` (`S1=2`, `S2=2`, `S3=4` [`50%` external]) have been deterministically verified to fail before repair (`exit_code != 0`) and compile cleanly after repair (`exit_code == 0`, standard axioms only) under `Lean 4.37.1 --trust=0 -DwarningAsError=true -Dlinter.unusedVariables=false`.

## 1. Execution Rail and Exact `Claude Code` CLI Flags

1. **No Generation-Seed Assumption (`uses_api_seed_parameter = false`):** Claude provides no deterministic generation `seed` parameter, and legacy `thinking_budget_tokens` parameters are omitted. Run-to-run variance is measured empirically across `R = 3` independent trials (`trial 1..3`) per `(lemma, arm)`, each launched with a fresh ephemeral `CLAUDE_CONFIG_DIR` and fresh temporary workspace (`480` matched runs at the `80`-lemma floor; `600` matched runs at the `100`-lemma target).
2. **Arm A — Single-Pass Non-Tool Baseline (`single_pass`):**
   - Command: `claude -p --output-format json --no-session-persistence --tools "" --max-turns 1 --max-budget-usd 0.50`
   - Rationale: Passing `--tools ""` removes all built-in tools from context while the broken module and frozen theorem header are piped inline via `stdin`. This prevents `--max-turns 1` from terminating prematurely with `subtype: "error_max_turns"` on an initial `Read` tool call.
3. **Arm B — Bounded Compiler-Diagnostic Repair (`compiler_loop`):**
   - Command: `claude -p --output-format json --no-session-persistence --tools "Read,Edit,Bash" --allowedTools "Read,Edit,Bash(lake env lean *)" --max-turns 8 --max-budget-usd 2.50`
   - Rationale: Runs inside an isolated writable scratch copy (`<= 8` agentic turns, up to `6` bounded `lake env lean` diagnostic checks with `30`-second per-call timeouts), allowing genuine multi-step read-edit-compile repair cycles.
4. **Client-Side Cap Accounting and Realized Compute Frontier:** Because `--max-budget-usd` in `claude -p` enforces Claude Code's client-side API-equivalent cost estimate (`0.50 USD` cap on Arm A, `2.50 USD` cap on Arm B; worst-case `900 USD` at `N = 100` within the `1,100 USD` WP1 allocation), we report both the end-to-end policy comparison (Arm A vs Arm B) and **realized token/credit distributions plus verified-repair-vs-cumulative-cost curves** so multi-turn inference spend is transparently separated from diagnostic signal.

## 2. Post-Run Immutable-Spec Verification (Measuring Caught Specification Drift Without Contradiction)

To measure how often unguarded repairs compile only by weakening theorem statements or smuggling escape hatches, **no inline header-blocking hook is active during Arm B's scratch edits**. Instead, after `claude -p` exits, an external zero-float verifier evaluates the candidate proof against an immutable `Spec.lean` file outside the agent's workspace:

1. **Kernel Type-Signature Binding:** Binds `theorem __wp1_sig_bind : <ExpectedType> := @<TargetTheorem>` against immutable `Spec.lean`, catching any header edit, hypothesis strengthening, implicit binder injection, or conclusion weakening (`CAUGHT_SPEC_DRIFT_HEADER_OR_SIGNATURE`).
2. **Confirmatory Zero-Trust Kernel Replay:** Replays `lake env lean --trust=0 -DwarningAsError=true -Dlinter.unusedVariables=false` under a `30`-second verifier wall-clock cap and `200,000` max heartbeats.
3. **Strict Axiom Whitelist:** Parses `#print axioms <TargetTheorem>` and permits only `{propext, Classical.choice, Quot.sound}`, catching any custom `axiom`, incomplete-proof placeholder, `Lean.ofReduceBool` / `native_decide`, or `unsafe` escape (`CAUGHT_SPEC_DRIFT_AXIOM_OR_NATIVE_DECIDE`).
4. **Semantic Sanity Witnesses:** Compiles positive small-`n` instantiation witnesses stored solely in the external harness (`SANITY_WITNESS_FAILURE` if violated).

## 3. External-Majority (`S3 >= 50%`) Corpus Construction Recipe

Across `80 <= N <= 100` distinct broken lemmas (`zero post-lock attrition`, 1-to-1 lemma-to-snapshot mapping):

- **`S3_FORMAL_CONJECTURES_EXTERNAL` (`>= 50%`, `2 * n_s3 >= N`):** Drawn from `google-deepmind/formal-conjectures` exclusively via:
  1. Pinned historical failed or pre-fix PR commits (paired with their pinned `lean-toolchain` and Mathlib commit), and
  2. Held-out tactic-corrupted proofs from proved `research_solved` and `textbook` theorems, stratified across four compiler failure classes (`TACTIC_UNSOLVED_GOALS`, `TYPE_MISMATCH_OR_COERCION`, `MISSING_INVARIANT_OR_AUX_LEMMA`, `TERMINATION_OR_DECIDABILITY`).
  - **Explicit Exclusions:** Unsolved `research_open` conjectures (which test open problem solving rather than proof repair) and trivial `API`/lint smoke files are excluded from `S3`.
- **`S1_ERDOS_SMALL_VALUES` (`<= 25%`, `4 * n_s1 <= N`) & `S2_TREE_SPECTRAL_COMBINATORICS` (`<= 25%`, `4 * n_s2 <= N`):** Earliest post-sanity broken git commits from finite extremal combinatorics and spectral tree reductions.

## 4. Lemma-Clustered Statistical Analysis Plan and Monte Carlo Power Calibration

Because `R = 3` trials on the same lemma share theorem difficulty (`ICC rho`), naive unclustered McNemar testing across `480-600` runs severely inflates false positives. Our primary confirmatory test is a two-sided **lemma-clustered exact/Monte-Carlo sign-flip permutation test** (`alpha = 0.05`) on per-lemma verified-repair rate differences `d_i = mean(Y_{i,B}) - mean(Y_{i,A})`, paired with `10,000`-iteration lemma-cluster bootstrap confidence intervals.

Empirical calibration (`wp1_power_simulation_v17.py`, `2,000` Monte Carlo simulations x `1,000` sign-flips per cell, baseline Arm A rate `30%`, cross-arm shared difficulty `0.5`):

| Distinct Lemmas (`N`) | Matched Runs (`6N`) | Intra-Lemma ICC (`rho`) | Null Type-I Error: Clustered Sign-Flip (`delta = 0`) | Null Type-I Error: Naive Unclustered McNemar (`delta = 0`) | Power at `+12 pp` (`delta = 0.12`) | Power at `+15 pp` (`delta = 0.15`) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `80` | `480` | `0.30` | `3.95%` | `7.70%` | `67.05%` | `86.70%` |
| `80` | `480` | `0.50` | `3.75%` | `10.80%` | `62.40%` | `82.25%` |
| `80` | `480` | `0.70` | `4.60%` | `15.60%` | `56.35%` | `74.05%` |
| `100` | `600` | `0.30` | `3.80%` | `7.60%` | `77.40%` | `92.85%` |
| `100` | `600` | `0.50` | `4.25%` | `11.40%` | `72.65%` | `89.50%` |
| `100` | `600` | `0.70` | `4.40%` | `16.05%` | `65.30%` | `86.15%` |

At `N = 80..100`, WP1 rigorously controls Type-I error (`<= 4.6%` vs `7.6%-16.1%` naive unclustered inflation) and achieves `82%-93%` power for `>= 15 pp` specification-faithful repair lifts (`~73%-77%` at `+12 pp` for `N = 100`). Full frozen `N = 80..100` corpus SHA-256 hashes are tagged in this directory prior to Trial 1.
