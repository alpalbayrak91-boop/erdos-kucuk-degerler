/-!
  K3Pr9281KDominationUniversal.lean
  Pure-Init Lean 4.36.0 (zero Mathlib imports, zero sorry).
  Related to google-deepmind/formal-conjectures PR #9281 (WrittenOnTheWallII 2-domination).

  PROVES (universally over all n, k : Nat and all finite simple graphs G on Fin n):
  - low_deg_mem_kdom & leaf_mem_two_dom: deg(v) < k -> v in D
  - kdom_mono_k & kdom_of_le_k: monotonicity in k
  - kdom_mono_subset: superset monotonicity
  - double_count_deg_bound, double_count_edge_cut_bound, double_count_max_deg_bound
  - starGraph_two_dom_card_ge (n >= 1 -> card D >= n - 1)
  - completeGraph_two_dom_of_card_ge_two (card D >= 2 -> IsKDominating K_n 2 D)

  DOES NOT PROVE:
  - Does not resolve the 7 open WOWII conjectures (384b, 389a, 392b, 392d, 392e, 392f, 394)
    in formal-conjectures PR #9281; provides universal structural bounds in pure Init.
-/

namespace K3Pr9281KDomination

structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

def finSum : (n : Nat) -> (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

def finCount (n : Nat) (p : Fin n -> Bool) : Nat :=
  finSum n (fun i => if p i then 1 else 0)

def card {n : Nat} (D : Fin n -> Bool) : Nat :=
  finCount n D

def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  finCount n (fun u => G.adj v u)

def domDeg {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) (v : Fin n) : Nat :=
  finCount n (fun u => D u && G.adj v u)

def IsKDominating {n : Nat} (G : SimpleGraph n) (k : Nat) (D : Fin n -> Bool) : Prop :=
  ∀ v : Fin n, D v = false -> k ≤ domDeg G D v

def twiceEdges {n : Nat} (G : SimpleGraph n) : Nat :=
  finSum n (fun v => deg G v)

def sumDegIn {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) : Nat :=
  finSum n (fun v => if D v then deg G v else 0)

def sumDegOut {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) : Nat :=
  finSum n (fun v => if D v then 0 else deg G v)

def cutEdges {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) : Nat :=
  finSum n (fun v => if D v then 0 else domDeg G D v)

theorem finSum_congr {n : Nat} {f g : Fin n -> Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_le_finSum {n : Nat} {f g : Fin n -> Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_add {n : Nat} (f g : Fin n -> Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Nat) (f : Fin n -> Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem finSum_const {n : Nat} (c : Nat) :
    finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.succ_mul]

theorem finSum_ite_add {n : Nat} (p : Fin n -> Bool) (f : Fin n -> Nat) :
    finSum n (fun i => if p i then f i else 0) +
    finSum n (fun i => if p i then 0 else f i) = finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    have h := ih (fun i => p i.castSucc) (fun i => f i.castSucc)
    cases p (Fin.last n) <;> simp <;> omega

theorem finSum_swap {n m : Nat} (f : Fin n -> Fin m -> Nat) :
    finSum n (fun u => finSum m (fun v => f u v)) =
    finSum m (fun v => finSum n (fun u => f u v)) := by
  induction n with
  | zero =>
    simp only [finSum]
    symm
    have h0 : finSum m (fun _ => 0) = m * 0 := finSum_const 0
    omega
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun u v => f u.castSucc v)]
    rw [← finSum_add]

theorem finCount_le_finCount {n : Nat} {p q : Fin n -> Bool}
    (h : ∀ i, p i = true -> q i = true) :
    finCount n p ≤ finCount n q := by
  apply finSum_le_finSum
  intro i
  cases hp : p i with
  | false => simp
  | true => simp [h i hp]

theorem finCount_add_not {n : Nat} (p : Fin n -> Bool) :
    finCount n p + finCount n (fun i => !p i) = n := by
  unfold finCount
  have h1 : finSum n (fun i => if !p i then 1 else 0) =
            finSum n (fun i => if p i then 0 else 1) := by
    apply finSum_congr
    intro i
    cases p i <;> rfl
  rw [h1, finSum_ite_add p (fun _ => 1), finSum_const]
  omega

theorem finCount_le_n {n : Nat} (p : Fin n -> Bool) : finCount n p ≤ n := by
  have h := finCount_add_not p
  omega

theorem finCount_not {n : Nat} (p : Fin n -> Bool) :
    finCount n (fun i => !p i) = n - finCount n p := by
  have h := finCount_add_not p
  omega

theorem domDeg_le_deg {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) (v : Fin n) :
    domDeg G D v ≤ deg G v := by
  apply finCount_le_finCount
  intro u hu
  cases hdu : D u <;> simp_all

theorem low_deg_mem_kdom {n : Nat} (G : SimpleGraph n) (k : Nat) (D : Fin n -> Bool)
    (hD : IsKDominating G k D) (v : Fin n) (hdeg : deg G v < k) :
    D v = true := by
  cases hv : D v with
  | true => rfl
  | false =>
    have h1 : k ≤ domDeg G D v := hD v hv
    have h2 : domDeg G D v ≤ deg G v := domDeg_le_deg G D v
    omega

theorem leaf_mem_two_dom {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool)
    (hD : IsKDominating G 2 D) (v : Fin n) (hdeg : deg G v < 2) :
    D v = true :=
  low_deg_mem_kdom G 2 D hD v hdeg

theorem kdom_mono_k {n : Nat} (G : SimpleGraph n) (k : Nat) (D : Fin n -> Bool)
    (hD : IsKDominating G (k + 1) D) : IsKDominating G k D := by
  intro v hv
  have h := hD v hv
  omega

theorem kdom_of_le_k {n : Nat} (G : SimpleGraph n) {k1 k2 : Nat} (hk : k1 ≤ k2)
    (D : Fin n -> Bool) (hD : IsKDominating G k2 D) : IsKDominating G k1 D := by
  intro v hv
  have h := hD v hv
  omega

theorem kdom_mono_subset {n : Nat} (G : SimpleGraph n) (k : Nat) (D D' : Fin n -> Bool)
    (hsub : ∀ v, D v = true -> D' v = true)
    (hD : IsKDominating G k D) : IsKDominating G k D' := by
  intro v hv'
  have hv : D v = false := by
    cases hdv : D v with
    | false => rfl
    | true =>
      have := hsub v hdv
      rw [hv'] at this
      contradiction
  have h1 : k ≤ domDeg G D v := hD v hv
  have h2 : domDeg G D v ≤ domDeg G D' v := by
    apply finCount_le_finCount
    intro u hu
    cases hdu : D u <;> simp_all
  omega

theorem k_mul_complement_le_cutEdges {n : Nat} (G : SimpleGraph n) (k : Nat) (D : Fin n -> Bool)
    (hD : IsKDominating G k D) :
    k * (n - card D) ≤ cutEdges G D := by
  have hnot : n - card D = finCount n (fun v => !D v) := (finCount_not D).symm
  rw [hnot]
  unfold finCount cutEdges
  rw [← finSum_mul_left]
  apply finSum_le_finSum
  intro v
  cases hv : D v with
  | true => simp [hv]
  | false =>
    simp only [hv, Bool.not_false, ↓reduceIte, Nat.mul_one, Bool.false_eq_true]
    exact hD v hv

theorem cutEdges_le_sumDegOut {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) :
    cutEdges G D ≤ sumDegOut G D := by
  apply finSum_le_finSum
  intro v
  cases D v with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact domDeg_le_deg G D v

theorem sumDegIn_add_sumDegOut {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) :
    sumDegIn G D + sumDegOut G D = twiceEdges G :=
  finSum_ite_add D (fun v => deg G v)

theorem double_count_deg_bound {n : Nat} (G : SimpleGraph n) (k : Nat) (D : Fin n -> Bool)
    (hD : IsKDominating G k D) :
    k * (n - card D) + sumDegIn G D ≤ twiceEdges G := by
  have h1 := k_mul_complement_le_cutEdges G k D hD
  have h2 := cutEdges_le_sumDegOut G D
  have h3 := sumDegIn_add_sumDegOut G D
  omega

theorem cutEdges_eq_sum_in {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) :
    cutEdges G D =
    finSum n (fun u => if D u then finCount n (fun v => !D v && G.adj u v) else 0) := by
  have hL : cutEdges G D =
      finSum n (fun v => finSum n (fun u => if (!D v && D u && G.adj v u) then 1 else 0)) := by
    unfold cutEdges domDeg finCount
    apply finSum_congr
    intro v
    cases hv : D v with
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true]
      symm
      have h0 : finSum n (fun _ => 0) = n * 0 := finSum_const 0
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
  have hR : finSum n (fun u => if D u then finCount n (fun v => !D v && G.adj u v) else 0) =
      finSum n (fun u => finSum n (fun v => if (!D v && D u && G.adj v u) then 1 else 0)) := by
    unfold finCount
    apply finSum_congr
    intro u
    cases hu : D u with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
      symm
      have h0 : finSum n (fun _ => 0) = n * 0 := finSum_const 0
      omega
    | true =>
      simp only [↓reduceIte, Bool.and_true]
      apply finSum_congr
      intro v
      rw [G.symm v u]
  rw [hL, hR, finSum_swap]

theorem cutEdges_le_sumDegIn {n : Nat} (G : SimpleGraph n) (D : Fin n -> Bool) :
    cutEdges G D ≤ sumDegIn G D := by
  rw [cutEdges_eq_sum_in G D]
  unfold sumDegIn deg
  apply finSum_le_finSum
  intro u
  cases hu : D u with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    apply finCount_le_finCount
    intro v hv
    cases hdv : D v <;> simp_all

theorem double_count_edge_cut_bound {n : Nat} (G : SimpleGraph n) (k : Nat) (D : Fin n -> Bool)
    (hD : IsKDominating G k D) :
    2 * (k * (n - card D)) ≤ twiceEdges G := by
  have h1 := k_mul_complement_le_cutEdges G k D hD
  have h2 := cutEdges_le_sumDegIn G D
  have h3 := cutEdges_le_sumDegOut G D
  have h4 := sumDegIn_add_sumDegOut G D
  omega

theorem sumDegIn_le_delta_mul_card {n : Nat} (G : SimpleGraph n) (Δ : Nat) (D : Fin n -> Bool)
    (hΔ : ∀ u, deg G u ≤ Δ) :
    sumDegIn G D ≤ Δ * card D := by
  unfold sumDegIn card finCount
  rw [← finSum_mul_left]
  apply finSum_le_finSum
  intro u
  cases D u with
  | false => simp
  | true =>
    simp only [↓reduceIte, Nat.mul_one]
    exact hΔ u

theorem double_count_max_deg_bound {n : Nat} (G : SimpleGraph n) (k Δ : Nat) (D : Fin n -> Bool)
    (hΔ : ∀ u, deg G u ≤ Δ) (hD : IsKDominating G k D) :
    k * n ≤ (Δ + k) * card D := by
  have h1 := k_mul_complement_le_cutEdges G k D hD
  have h2 := cutEdges_le_sumDegIn G D
  have h3 := sumDegIn_le_delta_mul_card G Δ D hΔ
  have hle : card D ≤ n := finCount_le_n D
  have hkn : k * n = k * (n - card D) + k * card D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hdk : (Δ + k) * card D = Δ * card D + k * card D := Nat.add_mul Δ k (card D)
  omega

def completeGraph (n : Nat) : SimpleGraph n where
  adj u v := decide (u ≠ v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := fun hvu => h hvu.symm
      simp [h, h']
  loopless v := by simp

theorem completeGraph_two_dom_of_card_ge_two {n : Nat} (D : Fin n -> Bool)
    (hcard : 2 ≤ card D) : IsKDominating (completeGraph n) 2 D := by
  intro v hv
  have heq : domDeg (completeGraph n) D v = card D := by
    unfold domDeg card finCount completeGraph
    apply finSum_congr
    intro u
    cases hu : D u with
    | false => simp [hu]
    | true =>
      have hne : v ≠ u := by
        intro hvu
        rw [hvu, hu] at hv
        contradiction
      simp [hu, hne]
  rw [heq]
  exact hcard

def starGraph (n : Nat) : SimpleGraph n where
  adj u v := (decide (u.val = 0) && decide (v.val ≠ 0)) || (decide (v.val = 0) && decide (u.val ≠ 0))
  symm u v := by
    cases h1 : decide (u.val = 0) <;> cases h2 : decide (v.val = 0) <;>
    cases h3 : decide (u.val ≠ 0) <;> cases h4 : decide (v.val ≠ 0) <;> rfl
  loopless v := by
    by_cases h : v.val = 0 <;> simp [h]

theorem finCount_eq_zero_of_val_eq_zero (n : Nat) (hn : 0 < n) :
    finCount n (fun u => decide (u.val = 0)) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold finCount finSum
    cases n with
    | zero => rfl
    | succ m =>
      have hne : ¬ ((Fin.last (m + 1)).val = 0) := by
        change ¬ (m + 1 = 0); omega
      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih (by omega)

theorem starGraph_leaf_deg {n : Nat} (hn : 0 < n) (v : Fin n) (hv : v.val ≠ 0) :
    deg (starGraph n) v = 1 := by
  unfold deg starGraph
  have hcongr : finCount n (fun u =>
      ((decide (v.val = 0) && decide (u.val ≠ 0)) || (decide (u.val = 0) && decide (v.val ≠ 0)))) =
      finCount n (fun u => decide (u.val = 0)) := by
    unfold finCount
    apply finSum_congr
    intro u
    simp [hv]
  rw [hcongr]
  exact finCount_eq_zero_of_val_eq_zero n hn

theorem starGraph_two_dom_card_ge {n : Nat} (hn : 1 ≤ n) (D : Fin n -> Bool)
    (hD : IsKDominating (starGraph n) 2 D) :
    n - 1 ≤ card D := by
  have hleaf : ∀ v : Fin n, decide (v.val ≠ 0) = true -> D v = true := by
    intro v hv
    have hvne : v.val ≠ 0 := of_decide_eq_true hv
    have hd : deg (starGraph n) v = 1 := starGraph_leaf_deg (by omega) v hvne
    exact leaf_mem_two_dom (starGraph n) D hD v (by omega)
  have hle : finCount n (fun v => decide (v.val ≠ 0)) ≤ card D := finCount_le_finCount hleaf
  have hnot : finCount n (fun v => decide (v.val = 0)) + finCount n (fun v => decide (v.val ≠ 0)) = n := by
    have h1 : finCount n (fun v => decide (v.val ≠ 0)) = finCount n (fun v => !(decide (v.val = 0))) := by
      unfold finCount; apply finSum_congr; intro v; by_cases h : v.val = 0 <;> simp [h]
    rw [h1]
    exact finCount_add_not (fun v => decide (v.val = 0))
  have hzero : finCount n (fun v => decide (v.val = 0)) = 1 := finCount_eq_zero_of_val_eq_zero n (by omega)
  omega

#print axioms low_deg_mem_kdom
#print axioms kdom_mono_k
#print axioms kdom_mono_subset
#print axioms double_count_deg_bound
#print axioms double_count_edge_cut_bound
#print axioms double_count_max_deg_bound
#print axioms completeGraph_two_dom_of_card_ge_two
#print axioms starGraph_two_dom_card_ge

end K3Pr9281KDomination
