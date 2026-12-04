# Erdős Problem 272: Lean proofs of three partial results

This directory contains three Lean 4 files. Each starts with
`import FormalConjectures.ErdosProblems.«272»` and is checked against the definitions
(`IsArithInterSet`, `maxArithInterCard`) of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

**This does not prove Erdős Problem 272.** It machine-checks three results of the note
[doi:10.5281/zenodo.24780738](https://doi.org/10.5281/zenodo.24780738): the lower bound
t(13) >= 82, the construction of Sections 2 and 3, and the degree theorem of Section 6 (the first,
non-strict inequality only, not the strict version). The upper bounds, the value t(13) = 82, and
t_ns(N) <= C(N,2) + 1 are not formalized here.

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
lake env lean /path/to/this/repo/formal/erdos272/Erdos272NonStarredConstruction.lean
lake env lean /path/to/this/repo/formal/erdos272/Erdos272LowerBoundThirteen.lean
lake env lean /path/to/this/repo/formal/erdos272/Erdos272DegreeTheorem.lean
```

Each command must exit with code 0 and print only lines of the form
`'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]`. The workflow
`.github/workflows/erdos272-lean.yml` runs exactly this.

## Axioms

Each file ends with `#print axioms` for its theorems. For all four theorems the result is
`[propext, Classical.choice, Quot.sound]`. No `sorry`, no `native_decide`, no added axioms.

## sha256 of the files

```
4a311d477ad490c9e38c86a01f5883ad63eb6b9fe0d785c7f6b3722ccc9b2b25  Erdos272NonStarredConstruction.lean
355d90d9c0410f85e5b5615acd98affcfd8f8f215641b82545646b3dfb0c9f53  Erdos272LowerBoundThirteen.lean
6f713ee14f9043f2a937bbea74eb164be22c5c2fa99b7ef952e4cfcd9b182bcf  Erdos272DegreeTheorem.lean
```

## AI use

The Lean proofs were written by AI systems (Gemini models) under the author's direction and checked
by compiling them; the author, Alp Albayrak, is responsible for the content. No human has refereed
the proofs line by line; the Lean kernel has.
