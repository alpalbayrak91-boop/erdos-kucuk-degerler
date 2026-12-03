/-
  Konu10MetricDimBraessUniversal.lean
  What this file PROVES universally (for all n, no sorry, Init only):
  1. path_zero_resolves: In P_n, vertex 0 resolves all vertex pairs (dim(P_n) <= 1).
  2. cycle_single_fails: For all n >= 3, no single vertex resolves C_n (dim(C_n) >= 2).
  3. cycle_pair_resolves: For all n >= 3, {0, 1} resolves C_n (dim(C_n) <= 2).
     Combined (1)-(3): For all n >= 3, adding chord {0, n-1} to P_n strictly increases
     metric dimension from 1 to 2 (B_md(n) >= 1 for all n >= 3).
  4. star_omitted_leaves_indistinguishable: In S_n = K_{1,n-1}, any two distinct leaves
     omitted from a set R have identical distances to all w in R (twin lower bound).
  5. star_resolving_omits_at_most_one_leaf: Consequently, any resolving set of S_n omits
     at most 1 of the n-1 leaves (dim(S_n) >= n - 2 for all n >= 3).
  6. star_chord_resolved_by_n_minus_3: For all n >= 5, adding the leaf-leaf chord {1, 2}
     to S_n yields a unicyclic graph resolved by R_n = {1} U {3, ..., n-2} of size n - 3
     (dim(S_n + e) <= n - 3 < n - 2 = dim(S_n), proving D_md(n) >= 1 for all n >= 5).
  7. star_chord_res_list_length: Explicit list witness R_n has length n - 3 for all n >= 5.
  What this file DOES NOT prove:
  - It does not formalize the exhaustive n=3..12 unlabeled tree enumeration (that census
    is machine-verified in Python with two independent algorithms).
-/

namespace Konu10MetricDimBraess

def pathDist (u v : Nat) : Nat :=
  if u <= v then v - u else u - v

theorem path_zero_resolves (u v : Nat) (h : pathDist 0 u = pathDist 0 v) : u = v := by
  unfold pathDist at h
  simp at h
  exact h

def cycleDist (n u v : Nat) : Nat :=
  let d := if u <= v then v - u else u - v
  if d <= n - d then d else n - d

theorem cycle_single_fails (n v : Nat) (hn : 3 <= n) (hv : v < n) :
    ∃ a b, a < n ∧ b < n ∧ a ≠ b ∧ cycleDist n v a = cycleDist n v b := by
  by_cases h0 : v = 0
  · subst h0
    refine ⟨1, n - 1, by omega, by omega, by omega, ?_⟩
    unfold cycleDist
    simp only []
    split <;> split <;> split <;> split <;> omega
  · by_cases hlast : v + 1 = n
    · refine ⟨0, v - 1, by omega, by omega, by omega, ?_⟩
      unfold cycleDist
      simp only []
      split <;> split <;> split <;> split <;> omega
    · refine ⟨v + 1, v - 1, by omega, by omega, by omega, ?_⟩
      unfold cycleDist
      simp only []
      split <;> split <;> split <;> split <;> omega

theorem cycle_pair_resolves (n u v : Nat) (hn : 3 <= n) (hu : u < n) (hv : v < n)
    (h0 : cycleDist n 0 u = cycleDist n 0 v)
    (h1 : cycleDist n 1 u = cycleDist n 1 v) : u = v := by
  unfold cycleDist at h0 h1
  dsimp only at h0 h1
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h0
  by_cases hu0 : u = 0
  · by_cases hv0 : v = 0
    · omega
    · subst hu0
      split at h0 <;> split at h0 <;> omega
  · by_cases hv0 : v = 0
    · subst hv0
      split at h0 <;> split at h0 <;> omega
    · have hu1 : 1 <= u := by omega
      have hv1 : 1 <= v := by omega
      simp only [hu1, hv1, ↓reduceIte] at h1
      split at h0 <;> split at h0 <;> split at h1 <;> split at h1 <;> omega

def starDist (u v : Nat) : Nat :=
  if u = v then 0 else if u = 0 ∨ v = 0 then 1 else 2

theorem star_omitted_leaves_indistinguishable (u v w : Nat)
    (hu : 1 <= u) (hv : 1 <= v) (hwu : w ≠ u) (hwv : w ≠ v) :
    starDist w u = starDist w v := by
  unfold starDist
  by_cases hw0 : w = 0
  · subst hw0
    simp [hwu, hwv]
  · simp [hwu, hwv, hw0]
    have hu0 : u ≠ 0 := by omega
    have hv0 : v ≠ 0 := by omega
    simp [hu0, hv0]

theorem star_resolving_omits_at_most_one_leaf (n : Nat) (R : Nat -> Prop)
    (hres : ∀ u v, u < n -> v < n -> (∀ w, R w -> starDist w u = starDist w v) -> u = v)
    (u v : Nat) (hu1 : 1 <= u) (hun : u < n) (hv1 : 1 <= v) (hvn : v < n)
    (hnu : ¬ R u) (hnv : ¬ R v) : u = v := by
  apply hres u v hun hvn
  intro w hw
  have hwu : w ≠ u := fun heq => hnu (heq ▸ hw)
  have hwv : w ≠ v := fun heq => hnv (heq ▸ hw)
  exact star_omitted_leaves_indistinguishable u v w hu1 hv1 hwu hwv

def starChordDist (u v : Nat) : Nat :=
  if u = v then 0
  else if u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1
  else 2

def starChordResSet (n w : Nat) : Prop :=
  w = 1 ∨ (3 <= w ∧ w <= n - 2)

private theorem scd_1_0 : starChordDist 1 0 = 1 := rfl
private theorem scd_1_2 : starChordDist 1 2 = 1 := rfl
private theorem scd_3_0 : starChordDist 3 0 = 1 := rfl
private theorem scd_3_2 : starChordDist 3 2 = 2 := rfl

private theorem scd_1_last (n : Nat) (hn : 5 <= n) : starChordDist 1 (n - 1) = 2 := by
  unfold starChordDist
  split
  · omega
  · split
    · omega
    · rfl

private theorem scd_3_last (n : Nat) (hn : 5 <= n) : starChordDist 3 (n - 1) = 2 := by
  unfold starChordDist
  split
  · omega
  · split
    · omega
    · rfl

theorem star_chord_resolved_by_n_minus_3 (n u v : Nat) (hn : 5 <= n)
    (hu : u < n) (hv : v < n)
    (heq : ∀ w, starChordResSet n w -> starChordDist w u = starChordDist w v) :
    u = v := by
  by_cases huR : starChordResSet n u
  · have h := heq u huR
    unfold starChordDist at h
    simp only [↓reduceIte] at h
    split at h
    · omega
    · split at h <;> omega
  · by_cases hvR : starChordResSet n v
    · have h := heq v hvR
      unfold starChordDist at h
      simp only [↓reduceIte] at h
      split at h
      · omega
      · split at h <;> omega
    · unfold starChordResSet at huR hvR
      have h1 := heq 1 (Or.inl rfl)
      have h3 := heq 3 (Or.inr ⟨by omega, by omega⟩)
      have hu_cases : u = 0 ∨ u = 2 ∨ u = n - 1 := by omega
      have hv_cases : v = 0 ∨ v = 2 ∨ v = n - 1 := by omega
      rcases hu_cases with rfl | rfl | rfl <;> rcases hv_cases with rfl | rfl | rfl
      · rfl
      · rw [scd_3_0, scd_3_2] at h3; omega
      · rw [scd_1_0, scd_1_last n hn] at h1; omega
      · rw [scd_3_2, scd_3_0] at h3; omega
      · rfl
      · rw [scd_1_2, scd_1_last n hn] at h1; omega
      · rw [scd_1_last n hn, scd_1_0] at h1; omega
      · rw [scd_1_last n hn, scd_1_2] at h1; omega
      · rfl

def starChordResList (n : Nat) : List Nat :=
  1 :: (List.range (n - 4)).map (fun i => i + 3)

theorem star_chord_res_list_length (n : Nat) (hn : 5 <= n) :
    (starChordResList n).length = n - 3 := by
  unfold starChordResList
  simp
  omega

#print axioms path_zero_resolves
#print axioms cycle_single_fails
#print axioms cycle_pair_resolves
#print axioms star_omitted_leaves_indistinguishable
#print axioms star_resolving_omits_at_most_one_leaf
#print axioms star_chord_resolved_by_n_minus_3
#print axioms star_chord_res_list_length

end Konu10MetricDimBraess
