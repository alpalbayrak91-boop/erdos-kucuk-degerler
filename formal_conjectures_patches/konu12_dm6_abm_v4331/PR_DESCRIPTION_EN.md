## Summary

Adds reusable `FormalConjecturesForMathlib` API for alternating-matrix Pfaffians (`Matrix.pfaffian`) and monotone Boolean antichain boundaries (`Finset.IsAntichain`, `MonotoneBool`), together with formalizations of two December 2026 combinatorics preprints:

1. `FormalConjecturesForMathlib/LinearAlgebra/Matrix/Pfaffian.lean`:
   - Defines `Matrix.IsAlternating` (skew-symmetric with zero diagonal, valid in arbitrary characteristic including characteristic `2`) and recursive row-expansion `Matrix.pfaffian` on `Matrix (Fin n) (Fin n) R` over any `[CommRing R]`.
   - Proves explicit closed forms (`pfaffian_zero`, `pfaffian_one`, `pfaffian_odd`, `pfaffian_two`, `pfaffian_four`, `pfaffian_six`) and Cayley's identity `A.det = A.pfaffian ^ 2` up to `6 x 6` (`det_eq_pfaffian_sq_two`, `det_eq_pfaffian_sq_four`, `det_eq_pfaffian_sq_six`), plus integral-domain non-singularity equivalences (`det_eq_zero_iff_pfaffian_eq_zero_{two,four,six}`).
2. `FormalConjecturesForMathlib/Order/AntichainBoundary.lean`:
   - Lifts `_root_.IsAntichain` to `Finset.IsAntichain` and proves the universal cover-edge boundary reduction (`isAntichain_boundary_iff_forall_not_covBy` over `[PartialOrder α] [IsStronglyAtomic α]` and unconditionally `finset_isAntichain_boundaryFinset_iff_forall_not_covBy` on finite posets).
3. `FormalConjectures/Arxiv/2612.05637/SmallestNonRepresentableDeltaMatroids.lean` ([arxiv/2612.05637](https://arxiv.org/abs/2612.05637), Noble and Williams):
   - Proves universally over arbitrary commutative integral domains (`[CommRing R] [IsDomain R]`, without division or finite `decide`) that the two exceptional `6`-element even delta-matroids `D₁` (octahedron obstruction, mask `459483256729241185`) and `D₂` (mask `459483256729276457`) admit no alternating representation via `Matrix.pfaffian`.
   - Records `category test` checks for the `ZMod 7` vs `ZMod 2` threshold class (`mask = 461735056542959201`, `27` feasible even subsets) and the open enumeration problem `d₆` (`unlabeledDeltaMatroidCount_six`).
4. `FormalConjectures/Arxiv/2612.03877/AntichainBoundary.lean` ([arxiv/2612.03877](https://arxiv.org/abs/2612.03877), Boros, Erdős, and Turán):
   - Specializes the cover-edge boundary reduction to `Finset (Fin n)` and `Hypercube n`, proves the 2-bit slice cross-orthogonality equivalence and Proposition 7.2 (`isABM_dummyExtension`), and records Theorem 5.1 alongside the `n = 7` unlabeled `S₇`-orbit enumeration problem.

## Verification

- Built cleanly under `leanprover/lean4:v4.33.1` with `lake --wfail build` (`8990/8990` jobs, zero warnings) and `lake --wfail test`.
- Verified `#print axioms` on all proved theorems: zero `sorryAx` and zero `Lean.ofReduceBool` (`decide` is used solely in the two `category test` finite sanity checks over `ZMod 7` and `ZMod 2`).

## AI Disclosure

Prepared and kernel-verified with AI assistance (Google Gemini) and audited against the primary arXiv sources.
