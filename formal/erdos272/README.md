# Erdős Problem 272: Lean proofs of partial results

This directory contains eleven Lean 4 files. Each starts with
`import FormalConjectures.ErdosProblems.«272»` and is checked against the definitions
(`IsArithInterSet`, `maxArithInterCard`) of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

**This does not prove Erdős Problem 272.** It machine-checks partial results of the note
[doi:10.5281/zenodo.24780738](https://doi.org/10.5281/zenodo.24780738) and its follow-up
extensions: the lower bound t(13) >= 82, the construction of Sections 2 and 3, the degree
theorem of Section 6 (the non-strict bound C(N,2), the sharp bound C(N,2) - 1 when
Q != [N] \ {z}, and the four-avoiders bound C(N,2) - 2 when |([N] \ {z}) \ Q| >= 4
together with single-step deficit-preserving extension), the N = 17, z = 9 avoider
family witness of cardinality 134, unified sharpness for all N >= 17, constructive L4
sharpness for N >= 3, and the sub-17 four-avoiders plateau (N >= 9, C(N,2) - 3) together
with the five-avoiders N >= 13 regime.
The upper bounds, the value t(13) = 82, and t_ns(N) <= C(N,2) + 1 are not formalized here.

## Files and statements

`Erdos272NonStarredConstruction.lean`: for every N >= 3 there is a family with no common element and
C(N,2) + 1 members.

```lean
theorem exists_nonStarred_card_choose_two_add_one (N : ℕ) (hN : 3 ≤ N) :
    ∃ A : Finset (Finset ℕ), IsArithInterSet N A ∧ ¬ IsStarred A ∧ A.card = N.choose 2 + 1
```

`Erdos272LowerBoundThirteen.lean`: an explicit AP-intersecting family of 82 subsets of {1, ..., 13}.

```lean
theorem eighty_two_le_maxArithInterCard_thirteen : 82 ≤ maxArithInterCard 13
```

`Erdos272DegreeTheorem.lean`: in a family with no common element, every element lies in at most
C(N,2) members.

```lean
theorem card_le_choose_two_of_avoider (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2

theorem card_filter_mem_le_choose_two (N z : ℕ) (A : Finset (Finset ℕ))
    (hA : IsArithInterSet N A) (hns : ¬ IsStarred A) :
    (A.filter fun S ↦ z ∈ S).card ≤ N.choose 2
```

`Erdos272L4SharpDegreeTheorem.lean`: sharp degree theorem — if the avoider Q is not equal to
{1, ..., N} \ {z}, then G.card <= C(N,2) - 1. Finite totient base range M in [2, 120] and small
fixed difference sets are checked with `decide`; the telescopic tail M >= 121 and the universal
bound for all N, z are structural.

```lean
theorem card_le_choose_two_sub_one_of_avoider_ne_erase (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hQne_erase : Q ≠ (Finset.Icc 1 N).erase z)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 - 1
```

`Erdos272L5FourAvoidersTheorem.lean`: four-avoiders upper bound and deficit-preserving step
extension — if `|([N] \ {z}) \ Q| >= 4`, then `G.card <= C(N,2) - 2`, and any avoider witness
at `N_0` extends inductively to all `N >= N_0` preserving `c` and `C(N,2) - G.card` (`decide`
is used only on the finite totient base range `M in [2, 120]`, two 3-element integer set
cardinalities, and the concrete `Q_17 subseteq [1, 17]` check; `M >= 121` and the universal
`c >= 4` and `N -> N + 1` theorems are structural).

```lean
theorem card_le_choose_two_sub_two_of_sdiff_avoider_card_ge_four
    (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hC4 : 4 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 - 2
```

`Erdos272L6Witness17Card134.lean`: explicit witness for N = 17, z = 9,
Q = {2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17} with 134 members (showing tightness of C(17,2) - 2 = 134
for this avoider). Uniqueness, bounds, membership of 9, Q-intersections, and pairwise intersections
are checked with `decide` (no `native_decide`); the Finset bridge is structural.

```lean
theorem exists_avoider_family_17_9_card_134 :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet 17 G ∧
      (∀ S ∈ G, 9 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ ({2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17} : Finset ℕ))).IsAPOfLength l) ∧
      G.card = 134
```

`Erdos272L5L6SharpnessAllNGe17.lean`: unified L5+L6 sharpness bridge proving `M_4(N) = N.choose 2 - 2` is exact for all `N >= 17` (`card_eq_134_sharp_at_17_9`, `exists_four_avoider_family_card_choose_two_sub_two_all_ge_17`, and `four_avoider_sharp_extremal_all_ge_17`), replayed through `v4.33.1` `leanchecker` (exit 0, 21.401s) and `--trust=0` import probe (exit 0, 15.843s).

`Erdos272L4L5SharpnessAllNGe3AndGe9.lean`: constructive L4 sharpness lower bound `M_1(N) >= N.choose 2 - 1` for all `N >= 3` (lifting `N = 3, z = 2, Q = {1}, |G| = 2`), explicit `N = 9, z = 5, Q = {3, 6, 8, 9}` witness (`|G| = 33 = C(9,2) - 3`), and universal `M_4(N)` band `N.choose 2 - 3 <= M_4(N) <= N.choose 2 - 2` for all `N >= 9`, replayed through `v4.33.1` `leanchecker` (exit 0, 36.678s) and `--trust=0` import probe (exit 0, 14.203s).

`Erdos272L7Sub17AndFiveAvoidersSharpness.lean`: explicit `N = 9, z = 5, Q = {3, 6, 8, 9}` (`c = 4`, `33 = C(9,2) - 3`) and `N = 13, z = 7, Q = {1, 2, 5, 8, 11, 12, 13}` (`c = 5`, `75 = C(13,2) - 3`) witnesses (`decide` used strictly on finite list checks; Finset bridges and `N >= 9` / `N >= 13` inductive families are structural), proving `exists_four_avoider_family_card_choose_two_sub_three_all_ge_9`, `exists_five_avoider_family_card_choose_two_sub_three_all_ge_13`, and `five_avoider_bounds_all_ge_13` (`leanchecker` exit 0, 43.493s; `--trust=0` import probe exit 0, 21.247s).

`Erdos272L5ThresholdNLe16Theorem.lean`: sharp sub-17 upper bound — for all `N <= 16` (and explicitly `5 <= N <= 16`) with `|([N] \ {z}) \ Q| >= 4`, `G.card <= N.choose 2 - 3` (`decide` used only on `2 <= M <= 15` coprime pair counts and small fixed Finset cardinalities; all `N <= 16, z, Q, G` cases are structural; `leanchecker` exit 0, 127.610s; `--trust=0` import probe exit 0).

`Erdos272L8Sub17FourAvoidersExactPlateau.lean`: Layer L8 unified bridge combining `Erdos272L5ThresholdNLe16Theorem`, `Erdos272L7Sub17AndFiveAvoidersSharpness`, and `Erdos272L5L6SharpnessAllNGe17` to establish `four_avoider_upper_bound_five_to_sixteen`, exact sub-17 plateau `four_avoider_sharp_extremal_nine_to_sixteen` (`M_4(N) = C(N,2) - 3` for `9 <= N <= 16`), and the full `N >= 9` phase transition `four_avoider_phase_transition_all_ge_nine` (`leanchecker` exit 0, 29.087s; `--trust=0` import probe exit 0).

`Erdos272L5ThresholdNLe16Theorem.lean`: sharp sub-17 four-avoiders upper bound (`N <= 16`, `5 <= N <= 16`, `|([N] \ {z}) \ Q| >= 4` -> `G.card <= N.choose 2 - 3`), proving `card_le_choose_two_sub_three_of_avoider_card_ge_four_le_sixteen`, `card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_le_sixteen`, `card_filter_mem_le_choose_two_sub_three_of_avoider_mem_le_sixteen`, and `card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_four_five_to_sixteen` (`decide` used only on finite coprime-pair counts for `2 <= M <= 15`, `M = 2` base counts, and two 3-element integer set cardinalities; `leanchecker` exit 0, 76.909s).

`Erdos272L8Sub17SharpnessAll9LeNLe16.lean`: Layer L8 structural bridge (zero `decide` calls) unifying `Erdos272L5ThresholdNLe16Theorem`, `Erdos272L7Sub17AndFiveAvoidersSharpness`, and `Erdos272L5L6SharpnessAllNGe17` to establish exact sharpness `M_4(N) = N.choose 2 - 3` for all `9 <= N <= 16` (`four_avoider_sharp_extremal_all_9_to_16`), the complete `N >= 9` phase transition (`four_avoider_complete_phase_transition_all_ge_9`), exact five-avoiders sharpness `M_5(N) = N.choose 2 - 3` for all `13 <= N <= 16` (`five_avoider_sharp_extremal_all_13_to_16`), and the `c >= 5` degree corollary (`five_avoider_degree_le_choose_two_sub_three_le_sixteen`) (`leanchecker` exit 0, 24.931s; `--trust=0` import probe exit 0, 12.371s).

All names are in the namespace `Erdos272`. `IsStarred A` means that some element lies in every member
of `A`; it is defined in the files themselves.

## Versions

- formal-conjectures commit `0cad5b952cd6db11cf9d9b0e014a4d692553e882` (2026-12-01). Its
  `FormalConjectures/ErdosProblems/272.lean` is byte-identical (sha256
  `0cb0ce577a44238bf48789de396bba72ce5ffedef6a3572a4a233561a3596418`) to the file used for the local
  checks and to the one on upstream `main` as of 2026-12-03.
- Lean `leanprover/lean4:v4.33.1` (the `lean-toolchain` of that commit), Mathlib as pinned in that
  commit's `lake-manifest.json`.

## Reproduce

```
git clone https://github.com/google-deepmind/formal-conjectures
cd formal-conjectures
git checkout 0cad5b952cd6db11cf9d9b0e014a4d692553e882
lake exe cache get
lake build FormalConjectures.ErdosProblems.«272»
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272NonStarredConstruction.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272LowerBoundThirteen.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272DegreeTheorem.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L4SharpDegreeTheorem.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L5FourAvoidersTheorem.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L6Witness17Card134.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L5L6SharpnessAllNGe17.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L4L5SharpnessAllNGe3AndGe9.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L7Sub17AndFiveAvoidersSharpness.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L5ThresholdNLe16Theorem.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L8Sub17FourAvoidersExactPlateau.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L5ThresholdNLe16Theorem.lean
lake env lean -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L8Sub17SharpnessAll9LeNLe16.lean
```

Each command must exit with code 0 and print only lines of the form
`'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`. The workflow
`.github/workflows/erdos272-lean.yml` runs the first three layers; L4, L5, L6, L5L6_SHARP, L4L5_SHARP_N3_N9, and L7 were verified
locally in the isolated single-thread runner (`tools/eylem_63669_izole_lean_kurtarma.py`,
`MemoryMax=9G`, `-j 1`, `-DwarningAsError=true`, `st_nlink=1`) and via `--trust=0` `.olean` import.

## Axioms

Each file ends with `#print axioms` for its theorems. Across all eleven files.
the result is `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`, no added axioms.

## sha256 of the files

```
4a311d477ad490c9e38c86a01f5883ad63eb6b9fe0d785c7f6b3722ccc9b2b25  Erdos272NonStarredConstruction.lean
355d90d9c0410f85e5b5615acd98affcfd8f8f215641b82545646b3dfb0c9f53  Erdos272LowerBoundThirteen.lean
6f713ee14f9043f2a937bbea74eb164be22c5c2fa99b7ef952e4cfcd9b182bcf  Erdos272DegreeTheorem.lean
147dddb096d70b2f745e53edee414683e318fcb07ccfebf362ced9ca6c3e0ec7  Erdos272L4SharpDegreeTheorem.lean
f29ded118030d5274a6ebb70b566af99c1428a92b99fbaf8feda68077005fb71  Erdos272L5FourAvoidersTheorem.lean
b4d406b6c1cb74df457f1345df3b5e8142e5d4ef400306d42fdad4f7f33b81b1  Erdos272L6Witness17Card134.lean
d68a83f753c7678f65fb8e9d0a7f2a1a70969c3d4260ce977a7c2254930bb382  Erdos272L5L6SharpnessAllNGe17.lean
b396845905937c3532b42089e94d058699ff2e488d826910b2cd63786557f126  Erdos272L4L5SharpnessAllNGe3AndGe9.lean
2c0d00093e938c73b351b2f244739bc9b3d06a80b4b3159f5eebd0965c11b9c1  Erdos272L7Sub17AndFiveAvoidersSharpness.lean
81552b111828c58cc2b41b08f0b1972e2b225627d5a877d81dd90dffba04ddfd  Erdos272L5ThresholdNLe16Theorem.lean
31fd796d22ef4ed8de04c9eef99d28067068ffad7f02db3eed0c57683e370e37  Erdos272L8Sub17FourAvoidersExactPlateau.lean
81552b111828c58cc2b41b08f0b1972e2b225627d5a877d81dd90dffba04ddfd  Erdos272L5ThresholdNLe16Theorem.lean
eeb7cbe20867dfaf192753a6958d099412f3a04ef0291483192cdeff94aa72cf  Erdos272L8Sub17SharpnessAll9LeNLe16.lean
```

## Isolated single-thread `.olean` sha256 records (`leanprover/lean4:v4.33.1`, `-j 1 -DwarningAsError=true`)

```
aab7e297a6c1d785a7fbe1dbb8ec52ddd6b85dabd8862adb5347bf4ea4fc45fc  Erdos272NonStarredConstruction.olean
c95ad57809da13bb99b0f90fb8c9faf74ceab3b6ec3d5dbe126afc039d0b2003  Erdos272LowerBoundThirteen.olean
a6706a9c2a5cd3968e0242b99346326bda36cf30ff706be9e42b762899fe09a5  Erdos272DegreeTheorem.olean
42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719  Erdos272L4SharpDegreeTheorem.olean
6e103c7b49b8b6061b6f3a93fe7df27edb889b73e8d5de96a2a5e5df8102139c  Erdos272L5FourAvoidersTheorem.olean
975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7  Erdos272L6Witness17Card134.olean
6b55c8a507e6853b1481627f7fc0354ebaa33b5f71b08cffa037d6546dbc5a8c  Erdos272L5L6SharpnessAllNGe17.olean
33ff6a9357dcd35a8afbed02c273c769d20771ac90f25e3e27a186dc1fb92a79  Erdos272L4L5SharpnessAllNGe3AndGe9.olean
875dafb314e9102df6c18cd21e90d97f372f87c8bb952f9dc79a437d0571a74a  Erdos272L7Sub17AndFiveAvoidersSharpness.olean
6c3509c8db2d99fe88b4a62d3f9d392bfb054a0162375c75451f48d0d49a70a6  Erdos272L5ThresholdNLe16Theorem.olean
9f2a8ece74b0b84e2a33b30d6cd636af6c3ccc35a340b8d2901f73849e4ff965  Erdos272L8Sub17FourAvoidersExactPlateau.olean
6c3509c8db2d99fe88b4a62d3f9d392bfb054a0162375c75451f48d0d49a70a6  Erdos272L5ThresholdNLe16Theorem.olean
9ca9669786ef7106b524d534b67ca1cc2800da6678f934a7d96440d49b433df6  Erdos272L8Sub17SharpnessAll9LeNLe16.olean
```

## Independent `leanchecker` kernel verification (`leanprover/lean4:v4.33.1`)

All nine compiled `.olean` layers above were replayed through the standalone `v4.33.1` `leanchecker`
with explicit `LEAN_SYSROOT`, `ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1`, and `LEAN_PATH` via
`build_isolated_leanchecker_env` (preventing default-toolchain `v4.36.0` header leakage): all 9/9
modules exited with code `0` and empty `stderr` (`L1` 23.876s, `L2` 27.557s, `L3` 53.043s, `L4` 45.659s, `L5` 49.146s, `L6` 77.209s, `L5L6_SHARP` 21.401s, `L4L5_SHARP_N3_N9` 36.678s, `L7` 43.493s, `L5_THRESHOLD_NLE16` 76.909s, `L8_SUB17_SHARPNESS` 24.931s; 11/11 modules exit 0).

## AI use

The Lean proofs were written by AI systems (Gemini models) under the author's direction and checked
by compiling them; the author, Alp Albayrak, is responsible for the content. No human has refereed
the proofs line by line; the Lean kernel has.


## Layers L9 and L10 (`c = 5` Phase Transition Completion)

`Erdos272L9FiveAvoidersSharpnessAllNGe25.lean`: explicit `N = 25, z = 13, C = {5, 7, 11, 17, 19}` (`c = 5`) witness of cardinality `298 = C(25, 2) - 2` (`|X| = 19, |Y| = 251, |Z| = 28`) and inductive step-extension proving exact sharpness `M_5(N) = N.choose 2 - 2` for all `N >= 25` (`526 > 524` at `N = 33`).

`Erdos272L10FiveAvoidersSharpnessAll17LeNLe24.lean`: sharp intermediate-window upper bound `G.card <= N.choose 2 - 3` for all `N <= 24` with `c >= 5` (via `2 <= L, R <= 23` Euler totient envelope, `d <= 5` wide-step lock, `T1345 = {1, 3, 4, 5}` disjoint window packing, and crooked private-pair obstructions), closing `M_5(N) = N.choose 2 - 3` across `17 <= N <= 24` (`133, 150, 168, 187, 207, 228, 250, 273`) and completing the full `N >= 13` five-avoiders phase diagram alongside standalone Pure-Init Lean 4.36.0 `--trust=0` module `formal/Erdos272L4ToL10DeficitHierarchySoundness.lean`.

```
27210139dbe15d9fd45882afd9e31be004dc04db64d3e6b0d0dbaf8107bfcf8c  Erdos272L9FiveAvoidersSharpnessAllNGe25.lean
c34526add5a73b8c7fe99da5b9c10c849903db42da04428dc9001ddcf1f91a02  Erdos272L10FiveAvoidersSharpnessAll17LeNLe24.lean
```
