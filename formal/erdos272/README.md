# Erdős Problem 272: Lean proofs of five partial results

This directory contains five Lean 4 files. Each starts with
`import FormalConjectures.ErdosProblems.«272»` and is checked against the definitions
(`IsArithInterSet`, `maxArithInterCard`) of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

**This does not prove Erdős Problem 272.** It machine-checks five partial results accompanying the note
[doi:10.5281/zenodo.24780738](https://doi.org/10.5281/zenodo.24780738):
1. `Erdos272NonStarredConstruction.lean` (L1): the non-starred family construction of cardinality `C(N,2) + 1` for every `N >= 3`.
2. `Erdos272LowerBoundThirteen.lean` (L2): the lower bound `t(13) >= 82` via an explicit 82-subset witness (`decide` on `N = 13`, structural `Finset` bridge).
3. `Erdos272DegreeTheorem.lean` (L3): the general degree theorem `G.card <= C(N,2)` (`decide` only on the finite Euler totient base `M in [2, 120]`, structural telescoping tail for `M >= 121` and all `N`).
4. `Erdos272L4SharpDegreeTheorem.lean` (L4): the sharp degree theorem `G.card <= C(N,2) - 1` whenever `Q != [N] \ {z}` (`decide` only on the finite Euler totient base `M in [2, 120]`, structural proof for `M >= 121` and all `N`).
5. `Erdos272L6Witness17Card134.lean` (L6): an explicit 134-member AP-intersecting witness on `N = 17, z = 9` with four avoiders (`C = {1, -2, 4, -8}`, `134 = C(17,2) - 2`, finite witness verified by `decide` without `native_decide`).

The general multi-avoider bound `c >= 4 -> |G| <= C(N,2) - 2` (L5), the upper bound `t_ns(N) <= C(N,2) + 1`, the exact equality `t(13) = 82`, and `t(N) = B(N)` are not formalized here.

## Files and statements

`Erdos272NonStarredConstruction.lean` (L1): for every `N >= 3` there is a family with no common element and
`C(N,2) + 1` members.

```lean
theorem exists_nonStarred_card_choose_two_add_one (N : ℕ) (hN : 3 ≤ N) :
    ∃ A : Finset (Finset ℕ), IsArithInterSet N A ∧ ¬ IsStarred A ∧ A.card = N.choose 2 + 1
```

`Erdos272LowerBoundThirteen.lean` (L2): an explicit AP-intersecting family of 82 subsets of `{1, ..., 13}`.

```lean
theorem eighty_two_le_maxArithInterCard_thirteen : 82 ≤ maxArithInterCard 13
```

`Erdos272DegreeTheorem.lean` (L3): in a family with no common element, every element lies in at most
`C(N,2)` members.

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

`Erdos272L4SharpDegreeTheorem.lean` (L4): when `Q` is a proper subset of `[N] \ {z}`, an AP-intersecting
`z`-star family meeting `Q` in nonempty arithmetic progressions has at most `C(N,2) - 1` members.

```lean
theorem card_le_choose_two_sub_one_of_avoider_ne_erase (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hQne_erase : Q ≠ (Finset.Icc 1 N).erase z)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 - 1
```

`Erdos272L6Witness17Card134.lean` (L6): an explicit 134-subset AP-intersecting witness on `{1, ..., 17}`
all containing `9` and meeting `Q = {2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17}` in nonempty arithmetic
progressions.

```lean
theorem exists_avoider_family_17_9_card_134 :
    ∃ G : Finset (Finset ℕ),
      IsArithInterSet 17 G ∧
      (∀ S ∈ G, 9 ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ ({2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17} : Finset ℕ))).IsAPOfLength l) ∧
      G.card = 134
```

All exported theorems are in the namespace `Erdos272`. `IsStarred A` means that some element lies in every member
of `A`; it is defined in the files themselves.

## Versions

- formal-conjectures commit `0cad5b952cd6db11cf9d9b0e014a4d692553e882` (2026-12-01). Its
  `FormalConjectures/ErdosProblems/272.lean` is byte-identical (sha256
  `0cb0ce577a44238bf48789de396bba72ce5ffedef6a3572a4a233561a3596418`) to the file used in the
  isolated single-thread builds.
- Lean `leanprover/lean4:v4.33.1` (the `lean-toolchain` of that commit), Mathlib as pinned in that
  commit's `lake-manifest.json`.

## Reproduce

```
git clone https://github.com/google-deepmind/formal-conjectures
cd formal-conjectures
git checkout 0cad5b952cd6db11cf9d9b0e014a4d692553e882
lake exe cache get
lake build FormalConjectures.ErdosProblems.«272»
lake env lean -j 1 -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272NonStarredConstruction.lean
lake env lean -j 1 -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272LowerBoundThirteen.lean
lake env lean -j 1 -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272DegreeTheorem.lean
lake env lean -j 1 -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L4SharpDegreeTheorem.lean
lake env lean -j 1 -DwarningAsError=true /path/to/this/repo/formal/erdos272/Erdos272L6Witness17Card134.lean
```

Each command must exit with code 0 under `-DwarningAsError=true` and print only lines of the form
`'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`.

## Axioms

Each file ends with `#print axioms` for its theorems. For all six theorems across the five files the result is
`[propext, Classical.choice, Quot.sound]`. No incomplete proof axioms, no `native_decide`, no added axioms.

## sha256 of the source files

```
4a311d477ad490c9e38c86a01f5883ad63eb6b9fe0d785c7f6b3722ccc9b2b25  Erdos272NonStarredConstruction.lean
355d90d9c0410f85e5b5615acd98affcfd8f8f215641b82545646b3dfb0c9f53  Erdos272LowerBoundThirteen.lean
6f713ee14f9043f2a937bbea74eb164be22c5c2fa99b7ef952e4cfcd9b182bcf  Erdos272DegreeTheorem.lean
147dddb096d70b2f745e53edee414683e318fcb07ccfebf362ced9ca6c3e0ec7  Erdos272L4SharpDegreeTheorem.lean
b4d406b6c1cb74df457f1345df3b5e8142e5d4ef400306d42fdad4f7f33b81b1  Erdos272L6Witness17Card134.lean
```

## Isolated single-thread `.olean` sha256 records (`leanprover/lean4:v4.33.1`, `-j 1 -DwarningAsError=true`)

```
aab7e297a6c1d785a7fbe1dbb8ec52ddd6b85dabd8862adb5347bf4ea4fc45fc  Erdos272NonStarredConstruction.olean
c95ad57809da13bb99b0f90fb8c9faf74ceab3b6ec3d5dbe126afc039d0b2003  Erdos272LowerBoundThirteen.olean
a6706a9c2a5cd3968e0242b99346326bda36cf30ff706be9e42b762899fe09a5  Erdos272DegreeTheorem.olean
42800a302447bb8aeb9d4940db5f30e3031a984c4ee6053601d09c5e2537f719  Erdos272L4SharpDegreeTheorem.olean
975e6ea4201b338c81cc48982e356790383a95c547f3cd216b26165a6e6bbaf7  Erdos272L6Witness17Card134.olean
```

## AI use

The Lean proofs were written by AI systems (Gemini models) under the author's direction and checked
by compiling them; the author, Alp Albayrak, is responsible for the content. No human has refereed
the proofs line by line; the Lean kernel has.
