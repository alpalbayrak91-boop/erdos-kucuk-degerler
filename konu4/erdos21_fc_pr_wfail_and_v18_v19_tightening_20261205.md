# Erdos #21 Clean PR Branch, `lake --wfail` Dual-Toolchain Verification, and `|V| in {18, 19}` Mantel/Transversal Tightening

- **Author**: Alp Albayrak (Independent researcher, Istanbul, Turkiye; ORCID `0009-0008-9737-4477`)
- **Date / Cost / Hygiene**: `2026-12-05` | `0.0000 USD` | `chr(36) = 0`
- **Primary References**:
  - [Erdos Problem 21](https://www.erdosproblems.com/21)
  - [FormalConjectures/ErdosProblems/21.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/21.lean)
  - [Palomar Registry](https://palomar-registry.org)

## 1. Clean PR Branch (`origin/main` Rebase / Cherry-Pick) and `21.lean` `lake --wfail` Verification

- **Single-File Diff Verification**: Against live `google-deepmind/formal-conjectures` `origin/main` (`5df6107b116f0228108cccd7ef0a8158c8aa7234`), the rebased/cherry-picked branch commit `73cdea5e6856988221cd41738b4a6ff9d49b3be0` (`behind=0, ahead=1`) modifies solely `FormalConjectures/ErdosProblems/21.lean | 3 ++-` (`1 file changed, 2 insertions(+), 1 deletion(-)`), eliminating the prior `76 files changed` stale-base diff.
- **Finding 1 — Lake Numeric Module Target Trap**: Invoking `lake --wfail build FormalConjectures.ErdosProblems.21` fails with `error: no such file or directory (error code: 4294967294)` (`EXIT=1`) due to the numeric module component. Using the library facet and French guillemets `+FormalConjectures.ErdosProblems.«21»` under `leanprover/lean4:v4.33.1` succeeds cleanly: `[8987/8987] Built FormalConjectures.ErdosProblems.«21» (155s)` (`RC=0`, `0` warnings).
- **Finding 2 — `isPalomarEntryLink` Placeholder False-Green Hazard**: `FormalConjecturesUtil/Attributes/Basic.lean` (`isPalomarEntryLink`) checks only `!id.isEmpty`, so draft placeholder URLs (`id=PENDING-PALOMAR-REGISTRATION-ERDOS21-LOWER`) silently pass `lake --wfail` (`RC=0`). `tools/erdos21_fc_pr_preflight_guard.py` enforces strict `^PALOMAR-YYYY-MM-DD-NNNNNN` validation before allowing an upstream PR.

## 2. `formal/Erdos21V17N4NineLratBridge.lean` New Mathlib4 Theorems, Spec-Drift Repair, and Dual-Toolchain `lake --wfail` Proof

1. **Strict Elaborator Options**: Added `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`.
2. **Computer-Free Mathlib4 Theorems (`0 sorry`, `0 decide`, `0 native_decide`) and `IsV18OrV19Residual` Tightening**:
   - `card_twelve_five_n4_ge_five`: Because every edge `A in F` satisfies `1 <= k4` (`card_twelve_five_local_excess_identity`), `deg4Set F` is unconditionally a transversal of `F` (`HitsAll (deg4Set F) F`), proving `5 <= n4Count F` universally and eliminating `|V|=19, n4=4` (`(1, 14, 4)`).
   - `card_twelve_five_mantel_slope_four_bound`: Proves the universal slope-4 Mantel linear inequality `n4Count F * (n4Count F - 1) + 48 + 4 * n2Count F <= 16 * n4Count F` for every 12-edge `IsErdosLovaszFamily 5 F`.
   - `card_twelve_five_v18_n4_bounds`: Combines `n2 + 6 = n4` on `|V(F)| = 18` with `card_twelve_five_mantel_slope_four_bound` to refute `n4 = 11` (`178 <= 176`) and `n4 = 12` (`204 <= 192`), proving `6 <= n4Count F /\ n4Count F <= 10`.
   - Tightens `IsV18OrV19Residual` from `6 <= n4 <= 12` (`|V|=18`) and `4 <= n4 <= 9` (`|V|=19`) (`13` profiles) to `6 <= n4 <= 10` (`|V|=18`) and `5 <= n4 <= 9` (`|V|=19`) (`10` profiles), matching the theorem docstrings and compiling with `RC=0` under `lake --wfail env lean -DwarningAsError=true` on both `leanprover/lean4:v4.33.1` and `leanprover/lean4:v4.37.0-rc1` (standard axioms `[propext, Classical.choice, Quot.sound]` only).
