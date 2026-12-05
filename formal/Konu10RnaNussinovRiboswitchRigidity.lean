/-!
# Konu-10: Unweighted Nussinov Rigidity and H-Bond Cotranscriptional Riboswitch Gap Bounds

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

## What this file proves (universal, 0 sorry, 0 decide, 0 warnings):
1. `unweighted_unique_opt_no_switch`: In ANY unweighted structure family (unit weight per pair),
   if `s1` is the unique maximum-cardinality structure on length `n` and `s2 ≠ s1` is the unique
   maximum-cardinality structure on length `n + 1`, then `drop s2 = s1` and `weight s2 = weight s1 + 1`.
   Hence appending 1 nucleotide can NEVER break an existing pair between unique optimal folds.
2. `uniform_weight_no_switch`: The same rigidity holds whenever every pair has a constant weight `c`
   (e.g., pure AU with `c = 2` or pure GC with `c = 3`).
3. `weighted_switch_gap_bounds`: Under heterogeneous pair weights bounded by `wmax`, any
   unambiguous switch (`drop s2 ≠ s1`) satisfies:
   `W s1 + 1 ≤ W s2`, `W s2 + 1 ≤ W s1 + wmax`, `W s1 + 1 ≤ W (drop s2) + wmax`, `W (drop s2) + 1 ≤ W s1`.
4. `au_trigger_exact_gap`: If the newly added pair has weight `w_new ≤ 2` (an A-U pair), any
   unambiguous switch forces `W s2 = W s1 + 1` and `W (drop s2) + 1 = W s1`.

## What this file does NOT prove:
- It does not formalize the dynamic programming enumeration of `R_cucr(n)` for `n = 1..9`;
  exact sequence counts and unbounded k-pair CUCR witnesses are verified in
  `tools/konu10_rna_cucr_20261205.py`.
-/

namespace Konu10RnaRigidity

/-- Abstract 1-nucleotide cotranscriptional elongation system.
    `ValidN` = valid secondary structures on `w` (length `n`),
    `ValidN1` = valid secondary structures on `w · c` (length `n + 1`),
    `embed_valid` = inclusion `ValidN ⊆ ValidN1`,
    `drop` = deletion of any pair incident to the new nucleotide `n + 1`. -/
structure ElongationSystem (α : Type) where
  ValidN  : α → Prop
  ValidN1 : α → Prop
  weight  : α → Nat
  drop    : α → α
  embed_valid : ∀ s, ValidN s → ValidN1 s
  drop_valid  : ∀ s, ValidN1 s → ValidN (drop s)

def IsUniqueOpt {α : Type} (P : α → Prop) (W : α → Nat) (s : α) : Prop :=
  P s ∧ ∀ t, P t → t ≠ s → W t < W s

/-- Theorem 1: Unweighted Nussinov Rigidity (wmax = 1). -/
theorem unweighted_unique_opt_no_switch {α : Type} (E : ElongationSystem α)
    (hdrop : ∀ s, E.ValidN1 s → E.weight s ≤ E.weight (E.drop s) + 1)
    {s1 s2 : α}
    (h1 : IsUniqueOpt E.ValidN E.weight s1)
    (h2 : IsUniqueOpt E.ValidN1 E.weight s2)
    (hne : s2 ≠ s1) :
    E.drop s2 = s1 ∧ E.weight s2 = E.weight s1 + 1 := by
  have h1_in_n1 : E.ValidN1 s1 := E.embed_valid s1 h1.1
  have hlt12 : E.weight s1 < E.weight s2 := h2.2 s1 h1_in_n1 (fun h => hne h.symm)
  have hdrop_valid : E.ValidN (E.drop s2) := E.drop_valid s2 h2.1
  have hle_drop : E.weight s2 ≤ E.weight (E.drop s2) + 1 := hdrop s2 h2.1
  have hdrop_eq : E.drop s2 = s1 := by
    by_cases heq : E.drop s2 = s1
    · exact heq
    · have hlt_drop : E.weight (E.drop s2) < E.weight s1 := h1.2 (E.drop s2) hdrop_valid heq
      omega
  refine ⟨hdrop_eq, ?_⟩
  rw [hdrop_eq] at hle_drop
  omega

/-- Theorem 2: Uniform-Weight Rigidity (e.g., pure AU with c = 2 or pure GC with c = 3). -/
theorem uniform_weight_no_switch {α : Type} (E : ElongationSystem α)
    (card : α → Nat) (c : Nat)
    (hW : ∀ s, E.weight s = c * card s)
    (hcard : ∀ s, E.ValidN1 s → card s ≤ card (E.drop s) + 1)
    {s1 s2 : α}
    (h1 : IsUniqueOpt E.ValidN E.weight s1)
    (h2 : IsUniqueOpt E.ValidN1 E.weight s2)
    (hne : s2 ≠ s1) :
    E.drop s2 = s1 ∧ card s2 = card s1 + 1 := by
  have h1_in_n1 : E.ValidN1 s1 := E.embed_valid s1 h1.1
  have hlt12 : c * card s1 < c * card s2 := by
    rw [← hW s1, ← hW s2]
    exact h2.2 s1 h1_in_n1 (fun h => hne h.symm)
  have hcard_lt12 : card s1 < card s2 := Nat.lt_of_mul_lt_mul_left hlt12
  have hdrop_valid : E.ValidN (E.drop s2) := E.drop_valid s2 h2.1
  have hle_card : card s2 ≤ card (E.drop s2) + 1 := hcard s2 h2.1
  have hdrop_eq : E.drop s2 = s1 := by
    by_cases heq : E.drop s2 = s1
    · exact heq
    · have hlt_w : c * card (E.drop s2) < c * card s1 := by
        rw [← hW (E.drop s2), ← hW s1]
        exact h1.2 (E.drop s2) hdrop_valid heq
      have hlt_c : card (E.drop s2) < card s1 := Nat.lt_of_mul_lt_mul_left hlt_w
      omega
  refine ⟨hdrop_eq, ?_⟩
  rw [hdrop_eq] at hle_card
  omega

/-- Theorem 3: Weighted Heterogeneous Riboswitch Gap Bounds. -/
theorem weighted_switch_gap_bounds {α : Type} (E : ElongationSystem α)
    (wmax : Nat)
    (hdrop : ∀ s, E.ValidN1 s → E.weight s ≤ E.weight (E.drop s) + wmax)
    {s1 s2 : α}
    (h1 : IsUniqueOpt E.ValidN E.weight s1)
    (h2 : IsUniqueOpt E.ValidN1 E.weight s2)
    (hne : s2 ≠ s1)
    (hswitch : E.drop s2 ≠ s1) :
    E.weight s1 + 1 ≤ E.weight s2 ∧
    E.weight s2 + 1 ≤ E.weight s1 + wmax ∧
    E.weight s1 + 1 ≤ E.weight (E.drop s2) + wmax ∧
    E.weight (E.drop s2) + 1 ≤ E.weight s1 := by
  have h1_in_n1 : E.ValidN1 s1 := E.embed_valid s1 h1.1
  have hlt12 : E.weight s1 < E.weight s2 := h2.2 s1 h1_in_n1 (fun h => hne h.symm)
  have hdrop_valid : E.ValidN (E.drop s2) := E.drop_valid s2 h2.1
  have hlt_drop : E.weight (E.drop s2) < E.weight s1 := h1.2 (E.drop s2) hdrop_valid hswitch
  have hle_drop : E.weight s2 ≤ E.weight (E.drop s2) + wmax := hdrop s2 h2.1
  omega

/-- Theorem 4: Exact Gap for an A-U Triggered Switch (`w_new ≤ 2`). -/
theorem au_trigger_exact_gap {α : Type} (E : ElongationSystem α)
    {s1 s2 : α}
    (h1 : IsUniqueOpt E.ValidN E.weight s1)
    (h2 : IsUniqueOpt E.ValidN1 E.weight s2)
    (hne : s2 ≠ s1)
    (hswitch : E.drop s2 ≠ s1)
    (hau : E.weight s2 ≤ E.weight (E.drop s2) + 2) :
    E.weight s2 = E.weight s1 + 1 ∧ E.weight (E.drop s2) + 1 = E.weight s1 := by
  have h1_in_n1 : E.ValidN1 s1 := E.embed_valid s1 h1.1
  have hlt12 : E.weight s1 < E.weight s2 := h2.2 s1 h1_in_n1 (fun h => hne h.symm)
  have hdrop_valid : E.ValidN (E.drop s2) := E.drop_valid s2 h2.1
  have hlt_drop : E.weight (E.drop s2) < E.weight s1 := h1.2 (E.drop s2) hdrop_valid hswitch
  omega

#print axioms unweighted_unique_opt_no_switch
#print axioms uniform_weight_no_switch
#print axioms weighted_switch_gap_bounds
#print axioms au_trigger_exact_gap

end Konu10RnaRigidity
