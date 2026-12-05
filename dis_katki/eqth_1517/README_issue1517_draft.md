# Technical Note & Lean 4 Reduction for `teorth/equational_theories` Issue #1517

- **Target issue**: https://github.com/teorth/equational_theories/issues/1517
- **Upstream reference**: https://github.com/teorth/equational_theories/blob/main/equational_theories/ManuallyProved/Equation677.lean
- **Lean 4 artifact**: `formal/Eq677Issue1517ConjClosureReduction.lean` (Pure-Init Lean 4, zero Mathlib, zero `sorry`, zero `decide`, 14/14 theorems depend on zero axioms)
- **Python verifier**: `tools/eq677_issue1517_verifier.py` + `tests/test_eq677_issue1517_verifier.py`

## Verified Mathematical Results

1. **Finiteness-free abelian closure (`eq677_leftComm_implies_eq255`)**: If a magma satisfies Equation 677 (`x = y ◇ (x ◇ ((y ◇ x) ◇ y))`) and its left translations commute (`a ◇ (b ◇ z) = b ◇ (a ◇ z)`), then Equation 255 (`x = ((x ◇ x) ◇ x) ◇ x`) holds unconditionally without finiteness or left cancellation (6-line pure equational proof via `x = (x ◇ x) ◇ (x ◇ (x ◇ x))`).
2. **Faithfulness of left translations (`eq677_leftMul_faithful`)**: In any left-cancellative Equation 677 magma, `L_a = L_b` implies `a = b`.
3. **3-step transitivity (`eq677_left_invariant_univ`)**: In any Equation 677 magma (finite or infinite, without cancellation), every nonempty `L`-invariant predicate holds on all of `G`, via `y = x ◇ (y ◇ ((x ◇ y) ◇ x))`.
4. **Quandle structure of conjugation (`eq677_conj_unique`, `eq677_conj_idemp`, `eq677_conj_ldist`)**: Under `Equation677` and `LeftCancel`, the conjugation law `L_c ∘ L_a = L_a ∘ L_b` uniquely determines `c = a ▷ b` and satisfies `a ▷ a = a` and `a ▷ (b ▷ d) = (a ▷ b) ▷ (a ▷ d)`.
5. **Single-point reduction (`eq677_conj_one_fixer_implies_eq255`, `eq677_conj_one_eq255_implies_all_eq255`, `eq677_conj_one_rightSurj_implies_eq255`)**: Under `Equation677 + LeftCancel + ConjClosed`, global Equation 255 follows from a single fixer, a single point satisfying Equation 255, or a single point with surjective right multiplication.

## Explicit Scope Boundary (What Is NOT Proved Here)

- The non-abelian finite fixed-point existence step (`Finite G ∧ Equation677 G ∧ ConjClosed G -> ∃ x, HasFixer x` when `a ▷ b != b`) is not proved in this file.
- This note does not resolve the unrestricted finite implication `Equation677 -> Equation255`.

## AI Disclosure

Prepared with AI assistance (Gemini) and mechanically verified in Lean 4 (zero axioms on all 14 theorems) and Python unit tests.
