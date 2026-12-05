/-
  Pure-Init Lean 4.36.0 (no Mathlib)
  Universal structural bounds for k-domination (gamma_k(G)) on finite simple graphs,
  plus constructive tightness proofs for n = 10 (Star_10 and Complete_10).

  WHAT THIS PROVES (universal, zero Mathlib, zero sorry):
  - Monotonicity (`isKDominating_mono`) and k-antimonotonicity (`isKDominating_antimono_k`).
  - Every vertex of degree < k must belong to every k-dominating set (`low_deg_mem_kDominating`).
  - Universal lower bounds `|{v : deg v < k}| <= gamma_k(G)` and `min k n <= gamma_k(G)`.
  - Universal upper bound `gamma_k(G) <= n` and constructive mask upper bound `kDominationNumber_le_of_mask`.
  - Constructive tightness proofs for `gamma_2(Star_10) = 9` and `gamma_2(Complete_10) = 2`
    (combining universal lower bounds with finite `decide` witness verification).

  WHAT THIS DOES NOT PROVE:
  - Does not prove the 9 open WrittenOnTheWallII conjectures from formal-conjectures PR #9281.
-/

namespace KDomination

structure SGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ v, adj v v = false

def allFin (n : Nat) : List (Fin n) := List.finRange n
theorem mem_allFin {n : Nat} (v : Fin n) : v ∈ allFin n := List.mem_finRange v
theorem length_allFin (n : Nat) : (allFin n).length = n := List.length_finRange

def countPred {n : Nat} (p : Fin n → Bool) : Nat := (allFin n).countP p
def deg {n : Nat} (G : SGraph n) (v : Fin n) : Nat := countPred (fun u => G.adj v u)
def degIn {n : Nat} (G : SGraph n) (D : Fin n → Bool) (v : Fin n) : Nat :=
  countPred (fun u => G.adj v u && D u)
def setSize {n : Nat} (D : Fin n → Bool) : Nat := countPred D
def lowDegCount {n : Nat} (G : SGraph n) (k : Nat) : Nat :=
  countPred (fun v => decide (deg G v < k))

def IsKDominating {n : Nat} (G : SGraph n) (k : Nat) (D : Fin n → Bool) : Prop :=
  ∀ v : Fin n, D v = false → k ≤ degIn G D v

def Subset {n : Nat} (D₁ D₂ : Fin n → Bool) : Prop :=
  ∀ v : Fin n, D₁ v = true → D₂ v = true

theorem countP_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ x, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.countP_cons]
    have ih := countP_le_of_imp p q xs h
    cases hp : p x with
    | false => cases hq : q x <;> simp <;> omega
    | true =>
      have hq : q x = true := h x hp
      rw [hq]; simp; omega

theorem countP_true {α : Type} : ∀ (l : List α), l.countP (fun _ => true) = l.length
  | [] => rfl
  | _ :: xs => by simp [countP_true xs]

theorem countP_le_length {α : Type} (p : α → Bool) : ∀ (l : List α), l.countP p ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.countP_cons, List.length_cons]
    have ih := countP_le_length p xs
    cases p x <;> simp <;> omega

theorem countPred_le_of_imp {n : Nat} (p q : Fin n → Bool)
    (h : ∀ v, p v = true → q v = true) : countPred p ≤ countPred q :=
  countP_le_of_imp p q (allFin n) h

theorem setSize_univ (n : Nat) : setSize (fun _ : Fin n => true) = n := by
  unfold setSize countPred; rw [countP_true, length_allFin]

theorem setSize_le_n {n : Nat} (D : Fin n → Bool) : setSize D ≤ n := by
  unfold setSize countPred
  calc (allFin n).countP D ≤ (allFin n).length := countP_le_length D (allFin n)
    _ = n := length_allFin n

theorem degIn_le_deg {n : Nat} (G : SGraph n) (D : Fin n → Bool) (v : Fin n) :
    degIn G D v ≤ deg G v := by
  apply countPred_le_of_imp
  intro u hu
  cases ha : G.adj v u with
  | true => rfl
  | false => simp [ha] at hu

theorem degIn_le_setSize {n : Nat} (G : SGraph n) (D : Fin n → Bool) (v : Fin n) :
    degIn G D v ≤ setSize D := by
  apply countPred_le_of_imp
  intro u hu
  cases hd : D u with
  | true => rfl
  | false => simp [hd] at hu

theorem degIn_mono {n : Nat} (G : SGraph n) {D₁ D₂ : Fin n → Bool}
    (hsub : Subset D₁ D₂) (v : Fin n) :
    degIn G D₁ v ≤ degIn G D₂ v := by
  apply countPred_le_of_imp
  intro u hu
  cases ha : G.adj v u with
  | false => simp [ha] at hu
  | true =>
    cases hd : D₁ u with
    | false => simp [ha, hd] at hu
    | true =>
      have hd2 : D₂ u = true := hsub u hd
      simp [hd2]

theorem isKDominating_mono {n : Nat} (G : SGraph n) (k : Nat) {D₁ D₂ : Fin n → Bool}
    (hsub : Subset D₁ D₂) (hdom : IsKDominating G k D₁) :
    IsKDominating G k D₂ := by
  intro v hv2
  have hv1 : D₁ v = false := by
    cases h1 : D₁ v with
    | false => rfl
    | true =>
      have := hsub v h1
      rw [hv2] at this; cases this
  exact Nat.le_trans (hdom v hv1) (degIn_mono G hsub v)

theorem isKDominating_antimono_k {n : Nat} (G : SGraph n) {k₁ k₂ : Nat}
    (hk : k₁ ≤ k₂) {D : Fin n → Bool} (hdom : IsKDominating G k₂ D) :
    IsKDominating G k₁ D := fun v hv => Nat.le_trans hk (hdom v hv)

theorem isKDominating_univ {n : Nat} (G : SGraph n) (k : Nat) :
    IsKDominating G k (fun _ => true) := fun _ hv => nomatch hv

theorem low_deg_mem_kDominating {n : Nat} (G : SGraph n) (k : Nat) {D : Fin n → Bool}
    (hdom : IsKDominating G k D) (v : Fin n) (hdeg : deg G v < k) :
    D v = true := by
  cases hv : D v with
  | true => rfl
  | false =>
    have h1 : k ≤ degIn G D v := hdom v hv
    have h2 : degIn G D v ≤ deg G v := degIn_le_deg G D v
    omega

theorem lowDegCount_le_setSize {n : Nat} (G : SGraph n) (k : Nat) {D : Fin n → Bool}
    (hdom : IsKDominating G k D) :
    lowDegCount G k ≤ setSize D := by
  apply countPred_le_of_imp
  intro v hv
  have hdeg : deg G v < k := of_decide_eq_true hv
  exact low_deg_mem_kDominating G k hdom v hdeg

theorem min_k_n_le_setSize {n : Nat} (G : SGraph n) (k : Nat) {D : Fin n → Bool}
    (hdom : IsKDominating G k D) :
    Nat.min k n ≤ setSize D := by
  cases hdec : (allFin n).all D with
  | true =>
    have hall : ∀ v : Fin n, D v = true :=
      fun v => (List.all_eq_true.mp hdec) v (mem_allFin v)
    have h1 : countPred (fun _ : Fin n => true) ≤ setSize D :=
      countPred_le_of_imp _ D (fun v _ => hall v)
    have h2 : setSize D ≤ n := setSize_le_n D
    have h3 : countPred (fun _ : Fin n => true) = n := setSize_univ n
    have hsz : setSize D = n := by omega
    rw [hsz]
    exact Nat.min_le_right k n
  | false =>
    have ⟨v, _, hv⟩ := List.all_eq_false.mp hdec
    have hdv : D v = false := by
      cases h : D v with
      | false => rfl
      | true => simp [h] at hv
    have h1 : k ≤ degIn G D v := hdom v hdv
    have h2 : degIn G D v ≤ setSize D := degIn_le_setSize G D v
    exact Nat.le_trans (Nat.min_le_left k n) (Nat.le_trans h1 h2)

def maskToSet (n : Nat) (mask : Nat) : Fin n → Bool :=
  fun v => (mask >>> v.val) &&& 1 == 1

def isKDominatingBool {n : Nat} (G : SGraph n) (k : Nat) (D : Fin n → Bool) : Bool :=
  (allFin n).all (fun v => D v || decide (k ≤ degIn G D v))

theorem isKDominatingBool_eq_true_iff {n : Nat} (G : SGraph n) (k : Nat) (D : Fin n → Bool) :
    isKDominatingBool G k D = true ↔ IsKDominating G k D := by
  constructor
  · intro h v hv
    have hall := List.all_eq_true.mp h v (mem_allFin v)
    simp [hv] at hall
    exact hall
  · intro h
    apply List.all_eq_true.mpr
    intro v _
    cases hv : D v with
    | true => simp
    | false => simp; exact h v hv

def minDomLoop {n : Nat} (G : SGraph n) (k : Nat) : Nat → Nat → Nat
  | 0, best => best
  | m + 1, best =>
    let D := maskToSet n m
    let best' := if isKDominatingBool G k D then Nat.min best (setSize D) else best
    minDomLoop G k m best'

def kDominationNumber {n : Nat} (G : SGraph n) (k : Nat) : Nat :=
  minDomLoop G k (2 ^ n) n

theorem minDomLoop_le_best {n : Nat} (G : SGraph n) (k : Nat) :
    ∀ m best, minDomLoop G k m best ≤ best
  | 0, best => Nat.le_refl best
  | m + 1, best => by
    dsimp only [minDomLoop]
    split
    · exact Nat.le_trans (minDomLoop_le_best G k m _) (Nat.min_le_left _ _)
    · exact minDomLoop_le_best G k m best

theorem kDominationNumber_le_n {n : Nat} (G : SGraph n) (k : Nat) :
    kDominationNumber G k ≤ n :=
  minDomLoop_le_best G k (2 ^ n) n

theorem minDomLoop_le_of_mask {n : Nat} (G : SGraph n) (k : Nat) (mask : Nat)
    (hdom : isKDominatingBool G k (maskToSet n mask) = true) :
    ∀ m best, mask < m → minDomLoop G k m best ≤ setSize (maskToSet n mask)
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | m + 1, best, hlt => by
    dsimp only [minDomLoop]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
    | inl hlt' => exact minDomLoop_le_of_mask G k mask hdom m _ hlt'
    | inr heq =>
      subst heq
      simp only [hdom, ↓reduceIte]
      exact Nat.le_trans (minDomLoop_le_best G k mask _) (Nat.min_le_right _ _)

theorem kDominationNumber_le_of_mask {n : Nat} (G : SGraph n) (k : Nat) (mask : Nat)
    (hlt : mask < 2 ^ n) (hdom : isKDominatingBool G k (maskToSet n mask) = true) :
    kDominationNumber G k ≤ setSize (maskToSet n mask) :=
  minDomLoop_le_of_mask G k mask hdom (2 ^ n) n hlt

theorem minDomLoop_ge_of_lower {n : Nat} (G : SGraph n) (k : Nat) (L : Nat)
    (hL : ∀ D, IsKDominating G k D → L ≤ setSize D) :
    ∀ m best, L ≤ best → L ≤ minDomLoop G k m best
  | 0, _, hbest => hbest
  | m + 1, best, hbest => by
    dsimp only [minDomLoop]
    split
    · rename_i hdomB
      apply minDomLoop_ge_of_lower G k L hL m
      have hdom : IsKDominating G k (maskToSet n m) :=
        (isKDominatingBool_eq_true_iff G k _).mp hdomB
      have hsz : L ≤ setSize (maskToSet n m) := hL _ hdom
      exact Nat.le_min.mpr ⟨hbest, hsz⟩
    · exact minDomLoop_ge_of_lower G k L hL m best hbest

theorem lowDegCount_le_kDominationNumber {n : Nat} (G : SGraph n) (k : Nat) :
    lowDegCount G k ≤ kDominationNumber G k := by
  apply minDomLoop_ge_of_lower G k (lowDegCount G k)
  · intro D hdom; exact lowDegCount_le_setSize G k hdom
  · exact setSize_le_n _

theorem min_k_n_le_kDominationNumber {n : Nat} (G : SGraph n) (k : Nat) :
    Nat.min k n ≤ kDominationNumber G k := by
  apply minDomLoop_ge_of_lower G k (Nat.min k n)
  · intro D hdom; exact min_k_n_le_setSize G k hdom
  · exact Nat.min_le_right k n

def star10 : SGraph 10 where
  adj u v := (u.val == 0 && v.val != 0) || (v.val == 0 && u.val != 0)
  symm := by decide
  loopless := by decide

def complete10 : SGraph 10 where
  adj u v := u.val != v.val
  symm := by decide
  loopless := by decide

theorem star10_lowDeg : lowDegCount star10 2 = 9 := by decide

theorem star10_gamma2 : kDominationNumber star10 2 = 9 := by
  have hlo : 9 ≤ kDominationNumber star10 2 := by
    have h := lowDegCount_le_kDominationNumber star10 2
    rw [star10_lowDeg] at h
    exact h
  have hhi : kDominationNumber star10 2 ≤ 9 := by
    have hdom : isKDominatingBool star10 2 (maskToSet 10 1022) = true := by decide
    have hsz : setSize (maskToSet 10 1022) = 9 := by decide
    have h := kDominationNumber_le_of_mask star10 2 1022 (by decide) hdom
    omega
  omega

theorem complete10_gamma2 : kDominationNumber complete10 2 = 2 := by
  have hlo : 2 ≤ kDominationNumber complete10 2 :=
    min_k_n_le_kDominationNumber complete10 2
  have hhi : kDominationNumber complete10 2 ≤ 2 := by
    have hdom : isKDominatingBool complete10 2 (maskToSet 10 3) = true := by decide
    have hsz : setSize (maskToSet 10 3) = 2 := by decide
    have h := kDominationNumber_le_of_mask complete10 2 3 (by decide) hdom
    omega
  omega

end KDomination

#print axioms KDomination.isKDominating_mono
#print axioms KDomination.isKDominating_antimono_k
#print axioms KDomination.low_deg_mem_kDominating
#print axioms KDomination.lowDegCount_le_kDominationNumber
#print axioms KDomination.min_k_n_le_kDominationNumber
#print axioms KDomination.star10_gamma2
#print axioms KDomination.complete10_gamma2
