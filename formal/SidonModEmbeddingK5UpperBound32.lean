/-
  SidonModEmbeddingK5UpperBound32.lean
  AlpLab KONU-4-ONCU-ARGE-VITRIN | STRAT-401445B24A

  End-to-end pure-Init Lean 4.36.0 analytical proof (ZERO `sorry`, ZERO `decide`,
  standard axioms `[propext, Classical.choice, Quot.sound]` only) that NO 5-element
  Sidon set A = {0 < a1 < a2 < a3 < D} with D >= 33 can force modular Sidon embedding
  threshold m*(A) = 2D + 1. That is, D_max(5) <= 32 directly from IsSidonNat and
  IsSidonMod with NO abstract covering hypothesis.

  What this file proves:
  - `T_main_k5_dmax_le_32`: For every 0 < a1 < a2 < a3 < D, if [0, a1, a2, a3, D] is
    Sidon in Nat and fails to be Sidon mod m for all D + 1 <= m <= 2D, then D <= 32.
  - `T_cor_k5_no_forcing_ge_33`: For every D >= 33, every 5-element Sidon set on [0, D]
    admits a valid Sidon modulus m in [D + 1, 2D] (so m*(A) <= 2D < 2D + 1).

  What this file does NOT prove:
  - The finite scan showing D_max(5) = 22 (i.e., ruling out D in [23, 32] by exhaustive
    search); that finite range is verified separately by Python/CP-SAT.
-/

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.SidonK5UpperBound32

/-! ## Definitions -/

def IsSidonNat (A : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def IsSidonMod (A : List Nat) (m : Nat) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, x % m = y % m → x = y) ∧
  (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    (a + b) % m = (c + d) % m → (a = c ∧ b = d) ∨ (a = d ∧ b = c))

/-! ## Lemma 1: Large-Modulus Forced Sum-Difference Extraction -/

theorem L1_large_mod_forced_diff (D m s1 s2 : Nat)
    (hm : D + 1 ≤ m) (hs2 : s2 ≤ 2 * D) (hlt : s1 < s2) (hmod : s1 % m = s2 % m) :
    s2 - s1 = m ∧ s1 < D ∧ D < s2 := by
  have hdvd : m ∣ (s2 - s1) := by
    have h1 : s1 = m * (s1 / m) + s1 % m := (Nat.div_add_mod s1 m).symm
    have h2 : s2 = m * (s2 / m) + s2 % m := (Nat.div_add_mod s2 m).symm
    refine ⟨s2 / m - s1 / m, ?_⟩
    have hdiv : s1 / m ≤ s2 / m := Nat.div_le_div_right (Nat.le_of_lt hlt)
    rw [Nat.mul_sub_left_distrib]
    omega
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by
    match q with
    | 0 => simp at hq; omega
    | 1 => rfl
    | q' + 2 =>
      have h2 : 2 ≤ q' + 2 := by omega
      have hmul : 2 * m ≤ m * (q' + 2) := by
        rw [Nat.mul_comm m (q' + 2)]
        exact Nat.mul_le_mul_right m h2
      omega
  have hdiff : s2 - s1 = m := by
    rw [hq1, Nat.mul_one] at hq
    exact hq
  exact ⟨hdiff, by omega, by omega⟩

theorem L1b_large_mod_failure_yields_sum_pair (A : List Nat) (D m : Nat)
    (hBound : ∀ x ∈ A, x ≤ D) (hm : D + 1 ≤ m)
    (hSid : IsSidonNat A) (hFail : ¬ IsSidonMod A m) :
    ∃ x1 ∈ A, ∃ y1 ∈ A, ∃ x2 ∈ A, ∃ y2 ∈ A,
      x1 + y1 < D ∧ D < x2 + y2 ∧ (x2 + y2) - (x1 + y1) = m := by
  apply Classical.byContradiction
  intro hNo
  apply hFail
  constructor
  · intro x hx y hy hxy
    have hxD := hBound x hx
    have hyD := hBound y hy
    have hxm : x % m = x := Nat.mod_eq_of_lt (by omega)
    have hym : y % m = y := Nat.mod_eq_of_lt (by omega)
    omega
  · intro a ha b hb c hc d hd hmod
    apply Classical.byContradiction
    intro hNeq
    have hSumNe : a + b ≠ c + d := fun heq => hNeq (hSid a ha b hb c hc d hd heq)
    have haD := hBound a ha
    have hbD := hBound b hb
    have hcD := hBound c hc
    have hdD := hBound d hd
    if hlt : a + b < c + d then
      have ⟨hdiff, hs1, hs2⟩ := L1_large_mod_forced_diff D m (a + b) (c + d) hm (by omega) hlt hmod
      exact hNo ⟨a, ha, b, hb, c, hc, d, hd, hs1, hs2, hdiff⟩
    else
      have hlt2 : c + d < a + b := by omega
      have ⟨hdiff, hs1, hs2⟩ := L1_large_mod_forced_diff D m (c + d) (a + b) hm (by omega) hlt2 hmod.symm
      exact hNo ⟨c, hc, d, hd, a, ha, b, hb, hs1, hs2, hdiff⟩

/-! ## Lemma 2: Complete Classification of Pair Sums for k = 5 -/

def midSums (a1 a2 a3 : Nat) : List Nat :=
  [2 * a1, a1 + a2, a1 + a3, 2 * a2, a2 + a3, 2 * a3]

def loSums (a1 a2 a3 D : Nat) : List Nat :=
  [0, a1, a2, a3] ++ (midSums a1 a2 a3).filter (fun s => decide (s < D))

def hiSums (a1 a2 a3 D : Nat) : List Nat :=
  [a1 + D, a2 + D, a3 + D, 2 * D] ++ (midSums a1 a2 a3).filter (fun s => decide (D < s))

theorem L2a_sum_lt_D_mem_loSums (a1 a2 a3 D x y : Nat)
    (hx : x ∈ [0, a1, a2, a3, D]) (hy : y ∈ [0, a1, a2, a3, D]) (hlt : x + y < D) :
    x + y ∈ loSums a1 a2 a3 D := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  simp only [loSums, midSums, List.mem_append, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl <;>
  first
  | (left; omega)
  | (right; refine ⟨?_, by omega⟩; first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; left; omega) | (right; right; right; right; left; omega) | (right; right; right; right; right; omega))
  | omega

theorem L2b_sum_gt_D_mem_hiSums (a1 a2 a3 D x y : Nat)
    (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D)
    (hx : x ∈ [0, a1, a2, a3, D]) (hy : y ∈ [0, a1, a2, a3, D]) (hgt : D < x + y) :
    x + y ∈ hiSums a1 a2 a3 D := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  simp only [hiSums, midSums, List.mem_append, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, decide_eq_true_eq]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl <;>
  first
  | (left; first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; omega))
  | (right; refine ⟨?_, by omega⟩; first | (left; omega) | (right; left; omega) | (right; right; left; omega) | (right; right; right; left; omega) | (right; right; right; right; left; omega) | (right; right; right; right; right; omega))
  | omega

/-! ## Lemma 3: Asymmetric Pair-Count Upper Bound (<= 32) -/

def validDiffsFor (D s2 : Nat) (L : List Nat) : List Nat :=
  (L.filter (fun s1 => decide (D < s2 - s1))).map (fun s1 => s2 - s1)

def allValidDiffs (a1 a2 a3 D : Nat) : List Nat :=
  (hiSums a1 a2 a3 D).flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))

private theorem filter_disjoint_length_le {α : Type} (p q : α → Bool) (L : List α)
    (hdisj : ∀ x ∈ L, p x = true → q x = false) :
    (L.filter p).length + (L.filter q).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have htl := ih (fun x hx => hdisj x (List.mem_cons_of_mem hd hx))
    have hhd := hdisj hd (List.mem_cons_self ..)
    cases hp : p hd <;> cases hq : q hd <;> simp [hp, hq]
    · omega
    · omega
    · omega
    · exact absurd hq (by rw [hhd hp]; simp)

private theorem filter_length_eq_zero_of_forall_false {α : Type} (p : α → Bool) (L : List α)
    (h : ∀ x ∈ L, p x = false) : (L.filter p).length = 0 := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := h hd (List.mem_cons_self ..)
    rw [List.filter_cons, hhd]
    exact ih (fun x hx => h x (List.mem_cons_of_mem hd hx))

private theorem filter_length_le_length {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    cases hp : p hd <;> simp [hp] <;> omega

private theorem flatMap_length_le_sum {α β : Type} (f : α → List β) (L : List α) (bound : Nat)
    (h : ∀ x ∈ L, (f x).length ≤ bound) :
    (L.flatMap f).length ≤ L.length * bound := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hhd := h hd (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem hd hx))
    have hmul : (tl.length + 1) * bound = tl.length * bound + bound := Nat.succ_mul tl.length bound
    omega

private theorem prod_le_eight_of_ne_three (P R : Nat) (h : P + R ≤ 6) (hne : ¬ (P = 3 ∧ R = 3)) :
    2 * P + 2 * R + P * R ≤ 20 := by
  have hcases : P = 0 ∨ P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 4 ∨ P = 5 ∨ P = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem L3a_validDiffs_a1D (a1 a2 a3 D : Nat) (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D) :
    (validDiffsFor D (a1 + D) (loSums a1 a2 a3 D)).length ≤ 1 := by
  unfold validDiffsFor loSums
  rw [List.length_map, List.filter_append, List.length_append]
  have h1 : ([0, a1, a2, a3].filter (fun s1 => decide (D < a1 + D - s1))).length ≤ 1 := by
    have hsplit : [0, a1, a2, a3] = [0] ++ [a1, a2, a3] := rfl
    rw [hsplit, List.filter_append, List.length_append]
    have hle := filter_length_le_length (fun s1 => decide (D < a1 + D - s1)) [0]
    have hrest : ([a1, a2, a3].filter (fun s1 => decide (D < a1 + D - s1))).length = 0 := by
      apply filter_length_eq_zero_of_forall_false
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact decide_eq_false (by omega)
    have hlen1 : ([0] : List Nat).length = 1 := rfl
    omega
  have h2 : (((midSums a1 a2 a3).filter (fun s => decide (s < D))).filter
      (fun s1 => decide (D < a1 + D - s1))).length = 0 := by
    apply filter_length_eq_zero_of_forall_false
    intro s hs
    simp only [midSums, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [decide_eq_false_iff_not]
    rcases hs.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  omega

theorem L3b_validDiffs_a2D (a1 a2 a3 D : Nat) (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D) :
    (validDiffsFor D (a2 + D) (loSums a1 a2 a3 D)).length ≤ 3 := by
  unfold validDiffsFor loSums
  rw [List.length_map, List.filter_append, List.length_append]
  have h1 : ([0, a1, a2, a3].filter (fun s1 => decide (D < a2 + D - s1))).length ≤ 2 := by
    have hsplit : [0, a1, a2, a3] = [0, a1] ++ [a2, a3] := rfl
    rw [hsplit, List.filter_append, List.length_append]
    have hle := filter_length_le_length (fun s1 => decide (D < a2 + D - s1)) [0, a1]
    have hrest : ([a2, a3].filter (fun s1 => decide (D < a2 + D - s1))).length = 0 := by
      apply filter_length_eq_zero_of_forall_false
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact decide_eq_false (by omega)
    have hlen2 : ([0, a1] : List Nat).length = 2 := rfl
    omega
  have h2 : (((midSums a1 a2 a3).filter (fun s => decide (s < D))).filter
      (fun s1 => decide (D < a2 + D - s1))).length ≤ 1 := by
    have hsplit : midSums a1 a2 a3 = [2 * a1] ++ [a1 + a2, a1 + a3, 2 * a2, a2 + a3, 2 * a3] := rfl
    rw [hsplit, List.filter_append, List.filter_append, List.length_append]
    have hhead : (([2 * a1].filter (fun s => decide (s < D))).filter
        (fun s1 => decide (D < a2 + D - s1))).length ≤ 1 := by
      have ha := filter_length_le_length (fun s1 => decide (D < a2 + D - s1))
        ([2 * a1].filter (fun s => decide (s < D)))
      have hb := filter_length_le_length (fun s => decide (s < D)) [2 * a1]
      simp only [List.length_cons, List.length_nil] at hb
      omega
    have htail : (([a1 + a2, a1 + a3, 2 * a2, a2 + a3, 2 * a3].filter
        (fun s => decide (s < D))).filter (fun s1 => decide (D < a2 + D - s1))).length = 0 := by
      apply filter_length_eq_zero_of_forall_false
      intro s hs
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hs
      simp only [decide_eq_false_iff_not]
      rcases hs.1 with rfl | rfl | rfl | rfl | rfl <;> omega
    omega
  omega

theorem L3c_validDiffs_a3D (a1 a2 a3 D : Nat) (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D) :
    (validDiffsFor D (a3 + D) (loSums a1 a2 a3 D)).length ≤
      3 + ((midSums a1 a2 a3).filter (fun s => decide (s < D))).length := by
  unfold validDiffsFor loSums
  rw [List.length_map, List.filter_append, List.length_append]
  have h1 : ([0, a1, a2, a3].filter (fun s1 => decide (D < a3 + D - s1))).length ≤ 3 := by
    have hsplit : [0, a1, a2, a3] = [0, a1, a2] ++ [a3] := rfl
    rw [hsplit, List.filter_append, List.length_append]
    have hle := filter_length_le_length (fun s1 => decide (D < a3 + D - s1)) [0, a1, a2]
    have h3 : ([a3].filter (fun s1 => decide (D < a3 + D - s1))).length = 0 := by
      apply filter_length_eq_zero_of_forall_false
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      exact decide_eq_false (by omega)
    have hlen3 : ([0, a1, a2] : List Nat).length = 3 := rfl
    omega
  have h2 := filter_length_le_length (fun s1 => decide (D < a3 + D - s1))
    ((midSums a1 a2 a3).filter (fun s => decide (s < D)))
  omega

theorem L3d_validDiffs_2D (a1 a2 a3 D : Nat) :
    (validDiffsFor D (2 * D) (loSums a1 a2 a3 D)).length ≤
      4 + ((midSums a1 a2 a3).filter (fun s => decide (s < D))).length := by
  unfold validDiffsFor loSums
  rw [List.length_map]
  have h := filter_length_le_length (fun s1 => decide (D < 2 * D - s1))
    ([0, a1, a2, a3] ++ (midSums a1 a2 a3).filter (fun s => decide (s < D)))
  rw [List.length_append] at h
  have h4 : ([0, a1, a2, a3] : List Nat).length = 4 := rfl
  omega

theorem L3e_validDiffs_midHi_elem (a1 a2 a3 D s2 : Nat)
    (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D)
    (hs2 : s2 ∈ [2 * a1, a1 + a2, a1 + a3, 2 * a2, a2 + a3]) :
    (validDiffsFor D s2 (loSums a1 a2 a3 D)).length ≤
      2 + ((midSums a1 a2 a3).filter (fun s => decide (s < D))).length := by
  unfold validDiffsFor loSums
  rw [List.length_map, List.filter_append, List.length_append]
  have hs2_lt : s2 < a2 + D := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
    rcases hs2 with rfl | rfl | rfl | rfl | rfl <;> omega
  have h1 : ([0, a1, a2, a3].filter (fun s1 => decide (D < s2 - s1))).length ≤ 2 := by
    have hsplit : [0, a1, a2, a3] = [0, a1] ++ [a2, a3] := rfl
    rw [hsplit, List.filter_append, List.length_append]
    have hle := filter_length_le_length (fun s1 => decide (D < s2 - s1)) [0, a1]
    have h23 : ([a2, a3].filter (fun s1 => decide (D < s2 - s1))).length = 0 := by
      apply filter_length_eq_zero_of_forall_false
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact decide_eq_false (by omega)
    have hlen2 : ([0, a1] : List Nat).length = 2 := rfl
    omega
  have h2 := filter_length_le_length (fun s1 => decide (D < s2 - s1))
    ((midSums a1 a2 a3).filter (fun s => decide (s < D)))
  omega

/-- Key sharpening for D_max(5) <= 32:
    When a1 + a2 < D, the element s1 = a1 + a2 is in midLo, yet
    (a2 + a3) - (a1 + a2) = a3 - a1 < D, so s1 = a1 + a2 is filtered out
    from validDiffsFor D (a2 + a3). This saves at least 1 valid diff. -/
theorem L3e_sharp_validDiffs_a2a3 (a1 a2 a3 D : Nat)
    (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D)
    (h12 : a1 + a2 < D) :
    (validDiffsFor D (a2 + a3) (loSums a1 a2 a3 D)).length + 1 ≤
      2 + ((midSums a1 a2 a3).filter (fun s => decide (s < D))).length := by
  unfold validDiffsFor loSums
  rw [List.length_map, List.filter_append, List.length_append]
  have h1 : ([0, a1, a2, a3].filter (fun s1 => decide (D < a2 + a3 - s1))).length ≤ 2 := by
    have hsplit : [0, a1, a2, a3] = [0, a1] ++ [a2, a3] := rfl
    rw [hsplit, List.filter_append, List.length_append]
    have hle := filter_length_le_length (fun s1 => decide (D < a2 + a3 - s1)) [0, a1]
    have h23 : ([a2, a3].filter (fun s1 => decide (D < a2 + a3 - s1))).length = 0 := by
      apply filter_length_eq_zero_of_forall_false
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact decide_eq_false (by omega)
    have hlen2 : ([0, a1] : List Nat).length = 2 := rfl
    omega
  have hmid : midSums a1 a2 a3 = [2 * a1] ++ [a1 + a2] ++ [a1 + a3, 2 * a2, a2 + a3, 2 * a3] := rfl
  have h2 : (((midSums a1 a2 a3).filter (fun s => decide (s < D))).filter
      (fun s1 => decide (D < a2 + a3 - s1))).length + 1 ≤
      ((midSums a1 a2 a3).filter (fun s => decide (s < D))).length := by
    rw [hmid, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
        List.length_append, List.length_append, List.length_append, List.length_append]
    have hA := filter_length_le_length (fun s1 => decide (D < a2 + a3 - s1))
      ([2 * a1].filter (fun s => decide (s < D)))
    have hC := filter_length_le_length (fun s1 => decide (D < a2 + a3 - s1))
      ([a1 + a3, 2 * a2, a2 + a3, 2 * a3].filter (fun s => decide (s < D)))
    have hB_in : ([a1 + a2].filter (fun s => decide (s < D))).length = 1 := by
      simp [decide_eq_true h12]
    have hB_out : (([a1 + a2].filter (fun s => decide (s < D))).filter
        (fun s1 => decide (D < a2 + a3 - s1))).length = 0 := by
      simp [decide_eq_true h12, decide_eq_false (by omega : ¬ (D < a2 + a3 - (a1 + a2)))]
    omega
  omega

theorem L3f_validDiffs_2a3 (a1 a2 a3 D : Nat) (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D) :
    (validDiffsFor D (2 * a3) (loSums a1 a2 a3 D)).length ≤
      3 + ((midSums a1 a2 a3).filter (fun s => decide (s < D))).length := by
  unfold validDiffsFor loSums
  rw [List.length_map, List.filter_append, List.length_append]
  have h1 : ([0, a1, a2, a3].filter (fun s1 => decide (D < 2 * a3 - s1))).length ≤ 3 := by
    have hsplit : [0, a1, a2, a3] = [0, a1, a2] ++ [a3] := rfl
    rw [hsplit, List.filter_append, List.length_append]
    have hle := filter_length_le_length (fun s1 => decide (D < 2 * a3 - s1)) [0, a1, a2]
    have h3 : ([a3].filter (fun s1 => decide (D < 2 * a3 - s1))).length = 0 := by
      apply filter_length_eq_zero_of_forall_false
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      exact decide_eq_false (by omega)
    have hlen3 : ([0, a1, a2] : List Nat).length = 3 := rfl
    omega
  have h2 := filter_length_le_length (fun s1 => decide (D < 2 * a3 - s1))
    ((midSums a1 a2 a3).filter (fun s => decide (s < D)))
  omega

private theorem midLo_ge_two_implies_a1a2_lt (a1 a2 a3 D : Nat)
    (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D)
    (hp : 2 ≤ ((midSums a1 a2 a3).filter (fun s => decide (s < D))).length) :
    a1 + a2 < D := by
  apply Classical.byContradiction
  intro hge
  have hsplit : midSums a1 a2 a3 = [2 * a1] ++ [a1 + a2, a1 + a3, 2 * a2, a2 + a3, 2 * a3] := rfl
  rw [hsplit, List.filter_append, List.length_append] at hp
  have h1 := filter_length_le_length (fun s => decide (s < D)) [2 * a1]
  have hrest : ([a1 + a2, a1 + a3, 2 * a2, a2 + a3, 2 * a3].filter (fun s => decide (s < D))).length = 0 := by
    apply filter_length_eq_zero_of_forall_false
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact decide_eq_false (by omega)
  simp only [List.length_cons, List.length_nil] at h1
  omega

private theorem midHi_ge_two_implies_D_lt_a2a3 (a1 a2 a3 D : Nat)
    (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D)
    (hr : 2 ≤ ((midSums a1 a2 a3).filter (fun s => decide (D < s))).length) :
    D < a2 + a3 := by
  apply Classical.byContradiction
  intro hle
  have hsplit : midSums a1 a2 a3 = [2 * a1, a1 + a2, a1 + a3, 2 * a2, a2 + a3] ++ [2 * a3] := rfl
  rw [hsplit, List.filter_append, List.length_append] at hr
  have h2 := filter_length_le_length (fun s => decide (D < s)) [2 * a3]
  have hrest : ([2 * a1, a1 + a2, a1 + a3, 2 * a2, a2 + a3].filter (fun s => decide (D < s))).length = 0 := by
    apply filter_length_eq_zero_of_forall_false
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact decide_eq_false (by omega)
  simp only [List.length_cons, List.length_nil] at h2
  omega

theorem L3_allValidDiffs_length_le_32 (a1 a2 a3 D : Nat)
    (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D) :
    (allValidDiffs a1 a2 a3 D).length ≤ 32 := by
  let p' := ((midSums a1 a2 a3).filter (fun s => decide (s < D))).length
  let r' := ((midSums a1 a2 a3).filter (fun s => decide (D < s))).length
  have hpr : p' + r' ≤ 6 := by
    have hdisj := filter_disjoint_length_le
      (fun s => decide (s < D)) (fun s => decide (D < s)) (midSums a1 a2 a3)
      (fun x _ hlt => by simp only [decide_eq_true_eq] at hlt; simp only [decide_eq_false_iff_not]; omega)
    simpa [p', r', midSums] using hdisj
  have hA1 := L3a_validDiffs_a1D a1 a2 a3 D hord
  have hA2 := L3b_validDiffs_a2D a1 a2 a3 D hord
  have hA3 := L3c_validDiffs_a3D a1 a2 a3 D hord
  have h2D := L3d_validDiffs_2D a1 a2 a3 D
  if h33 : p' = 3 ∧ r' = 3 then
    have h12 : a1 + a2 < D := midLo_ge_two_implies_a1a2_lt a1 a2 a3 D hord (by omega)
    have h23 : D < a2 + a3 := midHi_ge_two_implies_D_lt_a2a3 a1 a2 a3 D hord (by omega)
    have hmidSplit3 : midSums a1 a2 a3 = [2 * a1, a1 + a2, a1 + a3, 2 * a2] ++ [a2 + a3] ++ [2 * a3] := rfl
    have hMidHiSharp :
        (((midSums a1 a2 a3).filter (fun s => decide (D < s))).flatMap
          (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length ≤ r' * (2 + p') := by
      let L4 := [2 * a1, a1 + a2, a1 + a3, 2 * a2].filter (fun s => decide (D < s))
      let La := [a2 + a3].filter (fun s => decide (D < s))
      let L1 := [2 * a3].filter (fun s => decide (D < s))
      have hr'_eq : r' = L4.length + La.length + L1.length := by
        show ((midSums a1 a2 a3).filter (fun s => decide (D < s))).length = L4.length + La.length + L1.length
        rw [hmidSplit3, List.filter_append, List.filter_append, List.length_append, List.length_append]
      have hL4 : (L4.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length ≤
          L4.length * (2 + p') := by
        apply flatMap_length_le_sum
        intro s2 hs2
        have hmem4 : s2 ∈ [2 * a1, a1 + a2, a1 + a3, 2 * a2] := (List.mem_filter.mp hs2).1
        have hmem5 : s2 ∈ [2 * a1, a1 + a2, a1 + a3, 2 * a2, a2 + a3] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem4 ⊢
          rcases hmem4 with rfl | rfl | rfl | rfl <;> simp
        exact L3e_validDiffs_midHi_elem a1 a2 a3 D s2 hord hmem5
      have hLa_len : La.length = 1 := by
        dsimp only [La]; simp [decide_eq_true h23]
      have hLa : (La.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length + 1 ≤
          La.length * (2 + p') := by
        dsimp only [La]
        simp [decide_eq_true h23]
        exact L3e_sharp_validDiffs_a2a3 a1 a2 a3 D hord h12
      have hL1 : (L1.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length ≤
          L1.length * (2 + p') + 1 := by
        dsimp only [L1]
        cases hb : decide (D < 2 * a3) <;> simp [hb]
        have h2a3 := L3f_validDiffs_2a3 a1 a2 a3 D hord
        omega
      have hmul_add1 : (L4.length + La.length + L1.length) * (2 + p') =
          (L4.length + La.length) * (2 + p') + L1.length * (2 + p') :=
        Nat.add_mul (L4.length + La.length) L1.length (2 + p')
      have hmul_add2 : (L4.length + La.length) * (2 + p') =
          L4.length * (2 + p') + La.length * (2 + p') :=
        Nat.add_mul L4.length La.length (2 + p')
      rw [hmidSplit3, List.filter_append, List.filter_append, List.flatMap_append,
          List.flatMap_append, List.length_append, List.length_append]
      change (L4.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length +
        (La.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length +
        (L1.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length ≤ r' * (2 + p')
      rw [hr'_eq, hmul_add1, hmul_add2]
      omega
    unfold allValidDiffs hiSums
    rw [List.flatMap_append, List.length_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    have hmul : r' * (2 + p') = 2 * r' + p' * r' := by
      rw [Nat.mul_add, Nat.mul_comm r' 2, Nat.mul_comm r' p']
    have hval : 2 * r' + p' * r' = 15 := by rcases h33 with ⟨hp3, hr3⟩; rw [hp3, hr3]
    omega
  else
    have hmidSplit : midSums a1 a2 a3 = [2 * a1, a1 + a2, a1 + a3, 2 * a2, a2 + a3] ++ [2 * a3] := rfl
    have hMidHiBound :
        (((midSums a1 a2 a3).filter (fun s => decide (D < s))).flatMap
          (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length ≤ r' * (2 + p') + 1 := by
      let L5 := [2 * a1, a1 + a2, a1 + a3, 2 * a2, a2 + a3].filter (fun s => decide (D < s))
      let L1 := [2 * a3].filter (fun s => decide (D < s))
      have hr'_eq : r' = L5.length + L1.length := by
        show ((midSums a1 a2 a3).filter (fun s => decide (D < s))).length = L5.length + L1.length
        rw [hmidSplit, List.filter_append, List.length_append]
      have hL5 : (L5.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length ≤
          L5.length * (2 + p') := by
        apply flatMap_length_le_sum
        intro s2 hs2
        have hmem : s2 ∈ [2 * a1, a1 + a2, a1 + a3, 2 * a2, a2 + a3] := (List.mem_filter.mp hs2).1
        exact L3e_validDiffs_midHi_elem a1 a2 a3 D s2 hord hmem
      have hL1 : (L1.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length ≤
          L1.length * (2 + p') + 1 := by
        dsimp only [L1]
        cases hb : decide (D < 2 * a3) <;> simp [hb]
        have h2a3 := L3f_validDiffs_2a3 a1 a2 a3 D hord
        omega
      have hmul_add : (L5.length + L1.length) * (2 + p') =
          L5.length * (2 + p') + L1.length * (2 + p') := Nat.add_mul L5.length L1.length (2 + p')
      rw [hmidSplit, List.filter_append, List.flatMap_append, List.length_append]
      change (L5.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length +
        (L1.flatMap (fun s2 => validDiffsFor D s2 (loSums a1 a2 a3 D))).length ≤ r' * (2 + p') + 1
      rw [hr'_eq, hmul_add]
      omega
    have hTotal : (allValidDiffs a1 a2 a3 D).length ≤ 12 + 2 * p' + 2 * r' + p' * r' := by
      unfold allValidDiffs hiSums
      rw [List.flatMap_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
      have hmul : r' * (2 + p') = 2 * r' + p' * r' := by
        rw [Nat.mul_add, Nat.mul_comm r' 2, Nat.mul_comm r' p']
      omega
    have hprod20 := prod_le_eight_of_ne_three p' r' hpr h33
    omega

/-! ## Lemma 4: Pigeonhole on Distinct List Membership -/

private theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] (L1 L2 : List α)
    (hnodup : L1.Nodup) (hsub : ∀ x ∈ L1, x ∈ L2) : L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a tl ih =>
    have hnotmem : a ∉ tl := (List.nodup_cons.mp hnodup).1
    have htl_nodup : tl.Nodup := (List.nodup_cons.mp hnodup).2
    have ha_in : a ∈ L2 := hsub a (List.mem_cons_self ..)
    have hsub_erase : ∀ x ∈ tl, x ∈ L2.erase a := by
      intro x hx
      have hx_ne : x ≠ a := fun heq => hnotmem (heq ▸ hx)
      have hx_in : x ∈ L2 := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hx_ne).mpr hx_in
    have hle := ih (L2.erase a) htl_nodup hsub_erase
    have herase_len : (L2.erase a).length + 1 = L2.length := by
      rw [List.length_erase_of_mem ha_in]
      have hpos : 0 < L2.length := List.length_pos_of_mem ha_in
      omega
    simp only [List.length_cons]
    omega

private theorem range'_nodup (start len : Nat) : (List.range' start len).Nodup := by
  induction len generalizing start with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.nodup_cons]
    refine ⟨?_, ih (start + 1)⟩
    intro hmem
    have h := List.mem_range'.mp hmem
    omega

/-! ## Main Theorem & Corollary (D_max(5) <= 32 End-to-End) -/

theorem T_main_k5_dmax_le_32 (a1 a2 a3 D : Nat)
    (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D)
    (hSid : IsSidonNat [0, a1, a2, a3, D])
    (hForce : ∀ m, D + 1 ≤ m → m ≤ 2 * D → ¬ IsSidonMod [0, a1, a2, a3, D] m) :
    D ≤ 32 := by
  have hBound : ∀ x ∈ [0, a1, a2, a3, D], x ≤ D := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have hsub : ∀ m ∈ List.range' (D + 1) D, m ∈ allValidDiffs a1 a2 a3 D := by
    intro m hm
    have hm_bounds := List.mem_range'.mp hm
    have hm_lo : D + 1 ≤ m := by omega
    have hm_hi : m ≤ 2 * D := by omega
    have ⟨x1, hx1, y1, hy1, x2, hx2, y2, hy2, hs1, hs2, hdiff⟩ :=
      L1b_large_mod_failure_yields_sum_pair [0, a1, a2, a3, D] D m hBound hm_lo hSid (hForce m hm_lo hm_hi)
    have hlo : x1 + y1 ∈ loSums a1 a2 a3 D := L2a_sum_lt_D_mem_loSums a1 a2 a3 D x1 y1 hx1 hy1 hs1
    have hhi : x2 + y2 ∈ hiSums a1 a2 a3 D := L2b_sum_gt_D_mem_hiSums a1 a2 a3 D x2 y2 hord hx2 hy2 hs2
    unfold allValidDiffs
    rw [List.mem_flatMap]
    refine ⟨x2 + y2, hhi, ?_⟩
    unfold validDiffsFor
    rw [List.mem_map]
    refine ⟨x1 + y1, ?_, hdiff⟩
    rw [List.mem_filter]
    exact ⟨hlo, by simp only [decide_eq_true_eq]; omega⟩
  have hlen : (List.range' (D + 1) D).length ≤ (allValidDiffs a1 a2 a3 D).length :=
    length_le_of_nodup_subset (List.range' (D + 1) D) (allValidDiffs a1 a2 a3 D)
      (range'_nodup (D + 1) D) hsub
  rw [List.length_range'] at hlen
  have h32 := L3_allValidDiffs_length_le_32 a1 a2 a3 D hord
  omega

theorem T_cor_k5_no_forcing_ge_33 (a1 a2 a3 D : Nat)
    (hord : 0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < D)
    (hD : 33 ≤ D)
    (hSid : IsSidonNat [0, a1, a2, a3, D]) :
    ∃ m, D + 1 ≤ m ∧ m ≤ 2 * D ∧ IsSidonMod [0, a1, a2, a3, D] m := by
  apply Classical.byContradiction
  intro hNo
  have hForce : ∀ m, D + 1 ≤ m → m ≤ 2 * D → ¬ IsSidonMod [0, a1, a2, a3, D] m := by
    intro m hm1 hm2 hMod
    exact hNo ⟨m, hm1, hm2, hMod⟩
  have hle := T_main_k5_dmax_le_32 a1 a2 a3 D hord hSid hForce
  omega

#print axioms L1_large_mod_forced_diff
#print axioms L1b_large_mod_failure_yields_sum_pair
#print axioms L3e_sharp_validDiffs_a2a3
#print axioms L3_allValidDiffs_length_le_32
#print axioms T_main_k5_dmax_le_32
#print axioms T_cor_k5_no_forcing_ge_33

end AlpLab.SidonK5UpperBound32
