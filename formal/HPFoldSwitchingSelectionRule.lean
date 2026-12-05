/-!
# HP Lattice Protein Folding: Universal Single-Mutation Fold-Switching Selection Rules

## What this file proves
Universal algebraic selection rules for single-point P -> H fold switching in the
Lau-Dill HP lattice protein model, for arbitrary chain length L and arbitrary lattice
geometry (Theorems 1-2), and specialized to the 2D square lattice coordination bounds
(Theorems 3-4: interior non-bonded contact degree <= 2; endpoint degree <= 3).
Specifically, Theorem 3 proves that EVERY interior single-mutation fold switch on the
2D square lattice must satisfy:
  (a) dk_old = 0 (zero H-contacts at mutated site in parent native fold),
  (b) dk_new = 2 (maximal interior burial in mutant native fold),
  (c) e_new_new = e_old_old + 1 (exact 1-contact ground-state stabilization),
  (d) e_old_new + 1 = e_old_old (mutant fold is a first-excited state of parent),
  (e) e_new_old + 1 = e_new_new (parent fold becomes a first-excited state of mutant).
All proofs are universal over Nat using linear arithmetic (omega); no `decide` is used.

## What this file does NOT prove
This file does not enumerate 2D self-avoiding walks or prove that the minimum chain
length for fold switching is L = 11 (that sharp onset and the exact census for L=4..15
are verified computationally by kesif01_hp_fold_switching_selection_rule_20261205_hortazork.py).
-/

namespace HPFoldSwitching

/-- Theorem 1 (Universal Contact-Jump Lower Bound, any lattice & dimension):
    If conformation C is a strict ground state of s (e_old_old > e_old_new),
    C' is a strict ground state of s' = s[k: P->H] (e_new_new > e_new_old),
    and turning site k from P to H adds dk_old contacts in C and dk_new contacts in C',
    then dk_new >= dk_old + 2. -/
theorem hp_fold_switch_contact_jump_ge_two
    (e_old_old e_old_new e_new_old e_new_new dk_old dk_new : Nat)
    (h_old_uniq : e_old_old > e_old_new)
    (h_new_uniq : e_new_new > e_new_old)
    (h_def_old : e_new_old = e_old_old + dk_old)
    (h_def_new : e_new_new = e_old_new + dk_new) :
    dk_new >= dk_old + 2 := by
  omega

/-- Theorem 2 (No Isoenergetic Single-Mutation Fold Switching, any lattice & dimension):
    Under a single P -> H mutation, any strict ground state C' of s' strictly increases
    the number of native H-H contacts over C (strictly lowers ground-state energy):
    e_new_new >= e_old_old + 1. -/
theorem hp_fold_switch_no_isoenergetic
    (e_old_old e_new_old e_new_new dk_old : Nat)
    (h_new_uniq : e_new_new > e_new_old)
    (h_def_old : e_new_old = e_old_old + dk_old) :
    e_new_new >= e_old_old + 1 := by
  omega

/-- Theorem 3 (2D Square-Lattice Interior Selection Rule, Exact Two-State Level Crossing):
    Because an interior monomer on Z^2 has 2 bonded neighbors out of coordination number 4,
    it can form at most 2 non-bonded contacts (dk_new <= 2).
    Hence every interior single-mutation fold switch uniquely pins all five quantities. -/
theorem hp_2d_interior_selection_rule
    (e_old_old e_old_new e_new_old e_new_new dk_old dk_new : Nat)
    (h_old_uniq : e_old_old > e_old_new)
    (h_new_uniq : e_new_new > e_new_old)
    (h_def_old : e_new_old = e_old_old + dk_old)
    (h_def_new : e_new_new = e_old_new + dk_new)
    (h_int_new : dk_new <= 2) :
    dk_old = 0 ∧ dk_new = 2 ∧
    e_new_new = e_old_old + 1 ∧
    e_old_new + 1 = e_old_old ∧
    e_new_old + 1 = e_new_new := by
  omega

/-- Theorem 4 (2D Square-Lattice Endpoint Selection Bounds):
    A terminal monomer (site 0 or L-1) on Z^2 has 1 bonded neighbor and thus at most 3
    non-bonded contacts (dk_new <= 3). Every endpoint fold switch satisfies
    dk_old <= 1, 2 <= dk_new <= 3, and 1 <= e_new_new - e_old_old <= 2. -/
theorem hp_2d_endpoint_selection_bounds
    (e_old_old e_old_new e_new_old e_new_new dk_old dk_new : Nat)
    (h_old_uniq : e_old_old > e_old_new)
    (h_new_uniq : e_new_new > e_new_old)
    (h_def_old : e_new_old = e_old_old + dk_old)
    (h_def_new : e_new_new = e_old_new + dk_new)
    (h_end_new : dk_new <= 3) :
    dk_old <= 1 ∧ 2 <= dk_new ∧ dk_new <= 3 ∧
    e_old_old + 1 <= e_new_new ∧ e_new_new <= e_old_old + 2 := by
  omega

#print axioms hp_fold_switch_contact_jump_ge_two
#print axioms hp_fold_switch_no_isoenergetic
#print axioms hp_2d_interior_selection_rule
#print axioms hp_2d_endpoint_selection_bounds

end HPFoldSwitching
