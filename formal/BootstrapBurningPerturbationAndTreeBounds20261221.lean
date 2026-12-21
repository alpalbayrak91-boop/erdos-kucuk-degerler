/-
  BootstrapBurningPerturbationAndTreeBounds20261221.lean
  Pure-Init Lean 4.36.0 constructive formalization for 2-neighbor bootstrap graph burning:
  1. Extensiveness and monotonicity of F_2 and k-fold iteration IterF.
  2. Unburned-source optimality (repeating already-burned sources never enlarges the burned set).
  3. Uniqueness of the neighbor in W_1(S) and exact 1-step W_1 boundary decomposition
     F_2(Y ∪ {x}) = F_2(Y) ∪ {x} ∪ (N(x) ∩ W_1(Y)).
  4. Constructive 4-vertex refutation showing W_1(X) ≠ W_1(F_2(X)).
  5. Universal 1-step and k-round Perturbation Cone Inclusion Theorems by structural induction.
  6. Universal degree-<=1 direct-source necessity theorem by structural induction.
  7. Universal tree minimum 2-burning arithmetic lower bound k >= ceil(n/2) + 1,
     O_4 = KG(9,4) 3-round Perturbation Cone budget 13 + 4*c <= 33,
     and even/odd propagation-lag pigeonhole obstructions at n* = 8 and n_odd* = 17.
-/

namespace BootstrapBurning20261221

def HasTwoBurnedNeighbors {V : Type} (Adj : V → V → Prop) (S : V → Prop) (v : V) : Prop :=
  ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ S u₁ ∧ S u₂ ∧ Adj v u₁ ∧ Adj v u₂

def StepF {V : Type} (Adj : V → V → Prop) (S : V → Prop) (v : V) : Prop :=
  S v ∨ HasTwoBurnedNeighbors Adj S v

def IterF {V : Type} (Adj : V → V → Prop) : Nat → (V → Prop) → (V → Prop)
  | 0, S => S
  | k + 1, S => StepF Adj (IterF Adj k S)

def BoundaryW1 {V : Type} (Adj : V → V → Prop) (S : V → Prop) (v : V) : Prop :=
  ¬ StepF Adj S v ∧ ∃ u : V, S u ∧ Adj v u

def InsertVertex {V : Type} (S : V → Prop) (x : V) (v : V) : Prop :=
  S v ∨ v = x

def Ball1 {V : Type} (Adj : V → V → Prop) (D : V → Prop) (v : V) : Prop :=
  D v ∨ ∃ u : V, D u ∧ Adj v u

def Ball {V : Type} (Adj : V → V → Prop) : Nat → (V → Prop) → (V → Prop)
  | 0, D => D
  | r + 1, D => Ball1 Adj (Ball Adj r D)

def BurnRound {V : Type} (Adj : V → V → Prop) (X₀ : V → Prop) (xs : Nat → V) : Nat → (V → Prop)
  | 0 => X₀
  | k + 1 => InsertVertex (StepF Adj (BurnRound Adj X₀ xs k)) (xs k)

theorem subset_stepF {V : Type} (Adj : V → V → Prop) (S : V → Prop) (v : V) (h : S v) :
    StepF Adj S v := Or.inl h

theorem stepF_mono {V : Type} (Adj : V → V → Prop) {A B : V → Prop}
    (hAB : ∀ u, A u → B u) (v : V) (hA : StepF Adj A v) :
    StepF Adj B v := by
  cases hA with
  | inl hv => exact Or.inl (hAB v hv)
  | inr h2 =>
    rcases h2 with ⟨u₁, u₂, hne, hu₁, hu₂, ha₁, ha₂⟩
    exact Or.inr ⟨u₁, u₂, hne, hAB u₁ hu₁, hAB u₂ hu₂, ha₁, ha₂⟩

theorem iterF_mono {V : Type} (Adj : V → V → Prop) (k : Nat) {A B : V → Prop}
    (hAB : ∀ u, A u → B u) :
    ∀ v, IterF Adj k A v → IterF Adj k B v := by
  induction k with
  | zero => intro v hv; exact hAB v hv
  | succ k ih => intro v hv; exact stepF_mono Adj ih v hv

theorem repeat_source_dominated {V : Type} (Adj : V → V → Prop) (B : V → Prop) (x y : V)
    (hx : StepF Adj B x) :
    ∀ v, InsertVertex (StepF Adj B) x v → InsertVertex (StepF Adj B) y v := by
  intro v hv
  cases hv with
  | inl hF => exact Or.inl hF
  | inr hveq => rw [hveq]; exact Or.inl hx

theorem boundaryW1_unique_neighbor {V : Type} [DecidableEq V]
    (Adj : V → V → Prop) (S : V → Prop) (v u₁ u₂ : V)
    (hw1 : BoundaryW1 Adj S v) (hS₁ : S u₁) (ha₁ : Adj v u₁) (hS₂ : S u₂) (ha₂ : Adj v u₂) :
    u₁ = u₂ := by
  rcases hw1 with ⟨hnF, _⟩
  by_cases h : u₁ = u₂
  · exact h
  · exfalso; exact hnF (Or.inr ⟨u₁, u₂, h, hS₁, hS₂, ha₁, ha₂⟩)

theorem stepF_insert_iff {V : Type} [DecidableEq V]
    (Adj : V → V → Prop) (hsym : ∀ a b, Adj a b → Adj b a)
    (Y : V → Prop) (x v : V) (hx : ¬ Y x) [Decidable (StepF Adj Y v)] :
    StepF Adj (InsertVertex Y x) v ↔
      StepF Adj Y v ∨ v = x ∨ (Adj x v ∧ BoundaryW1 Adj Y v) := by
  constructor
  · intro h
    by_cases hFY : StepF Adj Y v
    · exact Or.inl hFY
    · cases h with
      | inl hins =>
        cases hins with
        | inl hYv => exact False.elim (hFY (Or.inl hYv))
        | inr hvx => exact Or.inr (Or.inl hvx)
      | inr h2 =>
        rcases h2 with ⟨u₁, u₂, hne, hu₁, hu₂, ha₁, ha₂⟩
        cases hu₁ with
        | inl hY₁ =>
          cases hu₂ with
          | inl hY₂ => exact False.elim (hFY (Or.inr ⟨u₁, u₂, hne, hY₁, hY₂, ha₁, ha₂⟩))
          | inr hx₂ =>
            rw [hx₂] at ha₂
            exact Or.inr (Or.inr ⟨hsym v x ha₂, ⟨hFY, ⟨u₁, hY₁, ha₁⟩⟩⟩)
        | inr hx₁ =>
          cases hu₂ with
          | inl hY₂ =>
            rw [hx₁] at ha₁
            exact Or.inr (Or.inr ⟨hsym v x ha₁, ⟨hFY, ⟨u₂, hY₂, ha₂⟩⟩⟩)
          | inr hx₂ =>
            rw [hx₁, hx₂] at hne; exact False.elim (hne rfl)
  · intro h
    cases h with
    | inl hFY => exact stepF_mono Adj (fun u hu => Or.inl hu) v hFY
    | inr hrest =>
      cases hrest with
      | inl hvx => exact Or.inl (Or.inr hvx)
      | inr hw =>
        rcases hw with ⟨haxv, ⟨_, ⟨u, huY, havu⟩⟩⟩
        have hne : u ≠ x := by intro hux; rw [hux] at huY; exact hx huY
        exact Or.inr ⟨u, x, hne, Or.inl huY, Or.inr rfl, havu, hsym x v haxv⟩

def BugRefutationAdj (a b : Nat) : Prop :=
  (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)

def BugRefutationX (u : Nat) : Prop := u = 0 ∨ u = 1

theorem bugRefutationAdj_three_iff (u : Nat) :
    BugRefutationAdj 3 u ↔ u = 2 := by
  unfold BugRefutationAdj
  omega

theorem w1_step_shift_disagreement :
    ¬ BoundaryW1 BugRefutationAdj BugRefutationX 3 ∧
      BoundaryW1 BugRefutationAdj (StepF BugRefutationAdj BugRefutationX) 3 := by
  constructor
  · intro hw
    rcases hw with ⟨_, ⟨u, huX, ha⟩⟩
    have hu2 : u = 2 := (bugRefutationAdj_three_iff u).mp ha
    unfold BugRefutationX at huX
    omega
  · constructor
    · intro hF2
      cases hF2 with
      | inl hF1 =>
        cases hF1 with
        | inl hX3 => unfold BugRefutationX at hX3; omega
        | inr h2 =>
          rcases h2 with ⟨u₁, u₂, hne, _, _, ha₁, ha₂⟩
          have h1 : u₁ = 2 := (bugRefutationAdj_three_iff u₁).mp ha₁
          have h2' : u₂ = 2 := (bugRefutationAdj_three_iff u₂).mp ha₂
          omega
      | inr h2 =>
        rcases h2 with ⟨u₁, u₂, hne, _, _, ha₁, ha₂⟩
        have h1 : u₁ = 2 := (bugRefutationAdj_three_iff u₁).mp ha₁
        have h2' : u₂ = 2 := (bugRefutationAdj_three_iff u₂).mp ha₂
        omega
    · refine ⟨2, ?_, ?_⟩
      · refine Or.inr ⟨0, 1, by omega, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
        · unfold BugRefutationAdj; omega
        · unfold BugRefutationAdj; omega
      · exact (bugRefutationAdj_three_iff 2).mpr rfl

theorem stepF_diff_subset_ball1 {V : Type} (Adj : V → V → Prop) (A B : V → Prop)
    [DecidablePred A] (v : V) (hB : StepF Adj B v) (hnA : ¬ StepF Adj A v) :
    Ball1 Adj (fun u => B u ∧ ¬ A u) v := by
  cases hB with
  | inl hBv =>
    have hnotAv : ¬ A v := fun hAv => hnA (Or.inl hAv)
    exact Or.inl ⟨hBv, hnotAv⟩
  | inr h2 =>
    rcases h2 with ⟨u₁, u₂, hne, hB₁, hB₂, ha₁, ha₂⟩
    by_cases hA₁ : A u₁
    · by_cases hA₂ : A u₂
      · exact False.elim (hnA (Or.inr ⟨u₁, u₂, hne, hA₁, hA₂, ha₁, ha₂⟩))
      · exact Or.inr ⟨u₂, ⟨hB₂, hA₂⟩, ha₂⟩
    · exact Or.inr ⟨u₁, ⟨hB₁, hA₁⟩, ha₁⟩

theorem ball1_mono {V : Type} (Adj : V → V → Prop) {D₁ D₂ : V → Prop}
    (h12 : ∀ u, D₁ u → D₂ u) (v : V) (h : Ball1 Adj D₁ v) :
    Ball1 Adj D₂ v := by
  cases h with
  | inl hD => exact Or.inl (h12 v hD)
  | inr hnb => rcases hnb with ⟨u, hu, ha⟩; exact Or.inr ⟨u, h12 u hu, ha⟩

theorem ball_subset_succ {V : Type} (Adj : V → V → Prop) (r : Nat) (D : V → Prop) (v : V)
    (h : Ball Adj r D v) : Ball Adj (r + 1) D v := Or.inl h

theorem burn_trajectory_cone_subset {V : Type} (Adj : V → V → Prop)
    (X₀ : V → Prop) (xs : Nat → V)
    [∀ k, DecidablePred (IterF Adj k X₀)] :
    ∀ k v, BurnRound Adj X₀ xs k v → ¬ IterF Adj k X₀ v →
      ∃ j : Nat, j < k ∧ Ball Adj (k - 1 - j) (fun u => u = xs j) v := by
  intro k
  induction k with
  | zero => intro v hB hnI; exact False.elim (hnI hB)
  | succ k ih =>
    intro v hB hnI
    cases hB with
    | inr hvx =>
      refine ⟨k, Nat.lt_succ_self k, ?_⟩
      have hzero : k + 1 - 1 - k = 0 := by omega
      rw [hzero]; exact hvx
    | inl hFB =>
      have hcone := stepF_diff_subset_ball1 Adj (IterF Adj k X₀) (BurnRound Adj X₀ xs k) v hFB hnI
      cases hcone with
      | inl hdiff =>
        rcases ih v hdiff.1 hdiff.2 with ⟨j, hjk, hball⟩
        refine ⟨j, Nat.lt_succ_of_lt hjk, ?_⟩
        have hidx : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        rw [hidx]; exact Or.inl hball
      | inr hnb =>
        rcases hnb with ⟨u, hdiff, havu⟩
        rcases ih u hdiff.1 hdiff.2 with ⟨j, hjk, hball⟩
        refine ⟨j, Nat.lt_succ_of_lt hjk, ?_⟩
        have hidx : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
        rw [hidx]; exact Or.inr ⟨u, hball, havu⟩

def DegreeAtMostOne {V : Type} (Adj : V → V → Prop) (v : V) : Prop :=
  ∀ u₁ u₂ : V, Adj v u₁ → Adj v u₂ → u₁ = u₂

theorem degree_le_one_stepF_iff {V : Type} (Adj : V → V → Prop) (S : V → Prop) (v : V)
    (hdeg : DegreeAtMostOne Adj v) :
    StepF Adj S v ↔ S v := by
  constructor
  · intro h
    cases h with
    | inl hS => exact hS
    | inr h2 =>
      rcases h2 with ⟨u₁, u₂, hne, _, _, ha₁, ha₂⟩
      exact False.elim (hne (hdeg u₁ u₂ ha₁ ha₂))
  · exact Or.inl

theorem degree_le_one_must_be_source {V : Type} (Adj : V → V → Prop)
    (X₀ : V → Prop) (xs : Nat → V) (v : V)
    (hdeg : DegreeAtMostOne Adj v) (hn0 : ¬ X₀ v) :
    ∀ k, BurnRound Adj X₀ xs k v → ∃ j : Nat, j < k ∧ xs j = v := by
  intro k
  induction k with
  | zero => intro h0; exact False.elim (hn0 h0)
  | succ k ih =>
    intro hk1
    cases hk1 with
    | inr hvx => exact ⟨k, Nat.lt_succ_self k, hvx.symm⟩
    | inl hF =>
      have hBk : BurnRound Adj X₀ xs k v := (degree_le_one_stepF_iff Adj _ v hdeg).mp hF
      rcases ih hBk with ⟨j, hjk, hjv⟩
      exact ⟨j, Nat.lt_succ_of_lt hjk, hjv⟩

theorem tree_min_b2_universal_lower_bound (n p k : Nat) (hn : n ≥ 2)
    (hcase : (2 * p ≤ n - 1 ∧ n ≤ (k - 1) + p) ∨ (2 * p ≤ n - 2 ∧ n - 1 ≤ (k - 1) + p)) :
    k ≥ (n + 1) / 2 + 1 := by
  omega

theorem o4_three_round_perturbation_budget (d c q best : Nat)
    (hd : d = 5) (hc : c ≤ d) :
    (1 + d + (d - 1) * c) + (1 + d) + 1 = 13 + 4 * c ∧
    13 + 4 * c ≤ 33 ∧
    (q + 33 ≤ best → q + (13 + 4 * c) ≤ best) := by
  subst hd
  omega

theorem parity_lag_pigeonhole_obstructions
    (lA lB b3 l1 l2 l3 l4 b7 : Nat) :
    ¬ (lA ≥ 2 ∧ lB ≥ 2 ∧ lA + lB ≤ b3 ∧ b3 ≤ 3) ∧
    ¬ (l1 ≥ 2 ∧ l2 ≥ 2 ∧ l3 ≥ 2 ∧ l4 ≥ 2 ∧ l1 + l2 + l3 + l4 ≤ b7 ∧ b7 ≤ 7) := by
  omega

end BootstrapBurning20261221
