import FormalConjecturesForMathlib.Geometry.Euclidean
import FormalConjecturesForMathlib.Geometry.«2d»
import FormalConjecturesForMathlib.Data.Set.Triplewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Erdos Problem 503 — Lower Bound via Regular-Simplex Hyperplane Isometry

Complete zero-sorry Lean 4 formalization of `Erdos503.erdos_503.variants.lower_bound`
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/503.lean`),
together with Weisenberg's strengthened circumcenter-augmented lower bound
`Erdos503.erdos_503_weisenberg_lower_bound` (`(n + 1).choose 2 + 1 <= m` for all `n >= 2`).

We construct an explicit linear isometry from the zero-sum hyperplane of `ℝ^(n+1)`
to `ℝ^n` using the Schlafli shift parameter `t = (1 + Real.sqrt (n + 1)) / n`
satisfying `n * t^2 - 2 * t = 1`, mapping the `(n + 1).choose 2` indicator vectors
of 2-element subsets `S ⊆ Fin (n + 1)` to a 2-distance set in `ℝ^n` whose
pairwise distances belong strictly to `{Real.sqrt 2, 2}`, and whose circumcenter
is equidistant (`r = Real.sqrt (2 - 4 / (n + 1))`) from all `(n + 1).choose 2` vertices.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace Erdos503

open scoped EuclideanGeometry

def mkVec {n : ℕ} (f : Fin n → ℝ) : ℝ^n := (WithLp.equiv 2 (Fin n → ℝ)).symm f

lemma mkVec_ofLp {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : (mkVec f).ofLp i = f i := rfl

lemma dist_mkVec {n : ℕ} (f g : Fin n → ℝ) :
    dist (mkVec f) (mkVec g) = Real.sqrt (∑ i : Fin n, (f i - g i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mkVec_ofLp, mkVec_ofLp, Real.dist_eq, sq_abs]

def indVec {m : ℕ} (X : Finset (Fin m)) (a : Fin m) : ℝ :=
  if a ∈ X then 1 else 0

lemma sum_indVec {m : ℕ} (X : Finset (Fin m)) :
    ∑ a : Fin m, indVec X a = (X.card : ℝ) := by
  simp [indVec]

lemma indVec_sq {m : ℕ} (X : Finset (Fin m)) (a : Fin m) :
    (indVec X a) ^ 2 = indVec X a := by
  unfold indVec
  by_cases hX : a ∈ X <;> simp [hX]

lemma indVec_sub_sq {m : ℕ} (S T : Finset (Fin m)) (a : Fin m) :
    (indVec S a - indVec T a) ^ 2 = indVec S a + indVec T a - 2 * indVec (S ∩ T) a := by
  unfold indVec
  by_cases hS : a ∈ S
  · by_cases hT : a ∈ T
    · simp [hS, hT]; ring
    · simp [hS, hT]
  · by_cases hT : a ∈ T
    · simp [hS, hT]
    · simp [hS, hT]

lemma sum_indVec_sub_sq {m : ℕ} (S T : Finset (Fin m)) :
    ∑ a : Fin m, (indVec S a - indVec T a) ^ 2 =
      (S.card : ℝ) + (T.card : ℝ) - 2 * ((S ∩ T).card : ℝ) := by
  have h1 : ∀ a : Fin m, (indVec S a - indVec T a) ^ 2 =
      (indVec S a + indVec T a) - 2 * indVec (S ∩ T) a := by
    intro a
    exact indVec_sub_sq S T a
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_indVec]

lemma isometry_zero_sum {n : ℕ} (v : Fin (n + 1) → ℝ) (t : ℝ)
    (hv : ∑ a : Fin (n + 1), v a = 0)
    (ht : (n : ℝ) * t ^ 2 - 2 * t = 1) :
    ∑ i : Fin n, (v i.castSucc + t * v (Fin.last n)) ^ 2 =
      ∑ a : Fin (n + 1), v a ^ 2 := by
  have hv' : (∑ i : Fin n, v i.castSucc) + v (Fin.last n) = 0 := by
    rw [← Fin.sum_univ_castSucc]
    exact hv
  have h_expand : ∀ i : Fin n,
      (v i.castSucc + t * v (Fin.last n)) ^ 2 =
        (v i.castSucc ^ 2 + (2 * t * v (Fin.last n)) * v i.castSucc) +
          t ^ 2 * v (Fin.last n) ^ 2 := by
    intro i
    ring
  simp_rw [h_expand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_castSucc (f := fun a => v a ^ 2)]
  linear_combination (v (Fin.last n) ^ 2) * ht + (2 * t * v (Fin.last n)) * hv'

noncomputable def tVal (n : ℕ) : ℝ :=
  (1 + Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)

lemma tVal_quad {n : ℕ} (hn : 0 < n) : (n : ℝ) * (tVal n) ^ 2 - 2 * (tVal n) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have h_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have h_sq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt h_pos
  have h_nt : (n : ℝ) * tVal n = 1 + Real.sqrt ((n : ℝ) + 1) := by
    unfold tVal
    exact mul_div_cancel₀ _ hn_ne
  have h_lhs : (n : ℝ) * ((n : ℝ) * (tVal n) ^ 2 - 2 * (tVal n)) = (n : ℝ) := by
    calc (n : ℝ) * ((n : ℝ) * (tVal n) ^ 2 - 2 * (tVal n))
        = ((n : ℝ) * tVal n - 1) ^ 2 - 1 := by ring
      _ = Real.sqrt ((n : ℝ) + 1) ^ 2 - 1 := by rw [h_nt]; ring_nf
      _ = (n : ℝ) := by linarith [h_sq]
  exact mul_left_cancel₀ hn_ne (by linarith [h_lhs])

noncomputable def embedPt (n : ℕ) (S : Finset (Fin (n + 1))) : ℝ^n :=
  mkVec (fun i : Fin n => indVec S i.castSucc + tVal n * indVec S (Fin.last n))

lemma dist_embedPt_eq {n : ℕ} (hn : 0 < n) {S T : Finset (Fin (n + 1))}
    (hS : S.card = 2) (hT : T.card = 2) :
    dist (embedPt n S) (embedPt n T) = Real.sqrt (4 - 2 * ((S ∩ T).card : ℝ)) := by
  unfold embedPt
  rw [dist_mkVec]
  congr 1
  let v : Fin (n + 1) → ℝ := fun a => indVec S a - indVec T a
  have h_sub : ∀ i : Fin n,
      (indVec S i.castSucc + tVal n * indVec S (Fin.last n)) -
        (indVec T i.castSucc + tVal n * indVec T (Fin.last n)) =
        v i.castSucc + tVal n * v (Fin.last n) := by
    intro i
    dsimp [v]
    ring
  simp_rw [h_sub]
  have hv_sum : ∑ a : Fin (n + 1), v a = 0 := by
    dsimp [v]
    rw [Finset.sum_sub_distrib, sum_indVec, sum_indVec, hS, hT]
    norm_num
  rw [isometry_zero_sum v (tVal n) hv_sum (tVal_quad hn)]
  dsimp [v]
  rw [sum_indVec_sub_sq, hS, hT]
  norm_num

lemma inter_card_eq_zero_or_one {m : ℕ} {S T : Finset (Fin m)}
    (hS : S.card = 2) (hT : T.card = 2) (hST : S ≠ T) :
    (S ∩ T).card = 0 ∨ (S ∩ T).card = 1 := by
  have h_le : (S ∩ T).card ≤ 2 := by
    rw [← hS]
    exact Finset.card_le_card Finset.inter_subset_left
  have h_ne : (S ∩ T).card ≠ 2 := by
    intro h_eq
    have h_sub_S : S ∩ T = S :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h_sub_T : S ∩ T = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hST (h_sub_S.symm.trans h_sub_T)
  omega

lemma dist_embedPt_two_values {n : ℕ} (hn : 0 < n) {S T : Finset (Fin (n + 1))}
    (hS : S.card = 2) (hT : T.card = 2) (hST : S ≠ T) :
    dist (embedPt n S) (embedPt n T) = Real.sqrt 2 ∨
      dist (embedPt n S) (embedPt n T) = 2 := by
  rw [dist_embedPt_eq hn hS hT]
  rcases inter_card_eq_zero_or_one hS hT hST with h0 | h1
  · right
    rw [h0]
    have h4 : (4 : ℝ) - 2 * (0 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  · left
    rw [h1]
    norm_num

def pairFinset (n : ℕ) : Finset (Finset (Fin (n + 1))) :=
  (Finset.univ : Finset (Fin (n + 1))).powersetCard 2

lemma card_of_mem_pairFinset {n : ℕ} {S : Finset (Fin (n + 1))}
    (hS : S ∈ pairFinset n) : S.card = 2 :=
  (Finset.mem_powersetCard.mp hS).2

lemma embedPt_injOn {n : ℕ} (hn : 0 < n) :
    Set.InjOn (embedPt n) (pairFinset n : Set (Finset (Fin (n + 1)))) := by
  intro S hS T hT hEq
  by_contra hST
  have h_dist_zero : dist (embedPt n S) (embedPt n T) = 0 := by
    rw [hEq, dist_self]
  rcases dist_embedPt_two_values hn (card_of_mem_pairFinset hS)
      (card_of_mem_pairFinset hT) hST with h2 | h4
  · have h_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · linarith

lemma isosceles_of_two_values {α : Type*} [PseudoMetricSpace α] {x y z : α} {a b : ℝ}
    (h1 : dist x y = a ∨ dist x y = b)
    (h2 : dist y z = a ∨ dist y z = b)
    (h3 : dist z x = a ∨ dist z x = b) : IsIsosceles x y z := by
  unfold IsIsosceles
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · left; linarith
  · left; linarith
  · right; right; linarith
  · right; left; linarith
  · right; left; linarith
  · right; right; linarith
  · left; linarith
  · left; linarith

noncomputable def isoscelesConfig (n : ℕ) : Set (ℝ^n) :=
  (embedPt n) '' (pairFinset n : Set (Finset (Fin (n + 1))))

lemma isoscelesConfig_finite (n : ℕ) : (isoscelesConfig n).Finite :=
  (pairFinset n).finite_toSet.image (embedPt n)

lemma isoscelesConfig_ncard (n : ℕ) (hn : 0 < n) :
    (isoscelesConfig n).ncard = (n + 1).choose 2 := by
  unfold isoscelesConfig
  rw [Set.InjOn.ncard_image (embedPt_injOn hn), Set.ncard_coe_finset]
  unfold pairFinset
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma isoscelesConfig_isIsosceles (n : ℕ) (hn : 0 < n) :
    (isoscelesConfig n).IsIsosceles := by
  refine ⟨?_, ?_⟩
  · have h_card_pos : 0 < (pairFinset n).card := by
      unfold pairFinset
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos (by omega)
    rcases Finset.card_pos.mp h_card_pos with ⟨S, hS⟩
    exact ⟨embedPt n S, Set.mem_image_of_mem _ hS⟩
  · intro x hx y hy z hz hxy hyz hxz
    rcases hx with ⟨Sx, hSx, rfl⟩
    rcases hy with ⟨Sy, hSy, rfl⟩
    rcases hz with ⟨Sz, hSz, rfl⟩
    have hSxy : Sx ≠ Sy := fun h => hxy (congrArg (embedPt n) h)
    have hSyz : Sy ≠ Sz := fun h => hyz (congrArg (embedPt n) h)
    have hSzx : Sz ≠ Sx := fun h => hxz (congrArg (embedPt n) h.symm)
    exact isosceles_of_two_values
      (dist_embedPt_two_values hn (card_of_mem_pairFinset hSx) (card_of_mem_pairFinset hSy) hSxy)
      (dist_embedPt_two_values hn (card_of_mem_pairFinset hSy) (card_of_mem_pairFinset hSz) hSyz)
      (dist_embedPt_two_values hn (card_of_mem_pairFinset hSz) (card_of_mem_pairFinset hSx) hSzx)

lemma isIsosceles_insert_equidistant {α : Type} [PseudoMetricSpace α]
    {A : Set α} {c : α} {r : ℝ}
    (hA : A.IsIsosceles) (hc : ∀ x ∈ A, dist c x = r) :
    (insert c A).IsIsosceles := by
  refine ⟨⟨c, Set.mem_insert c A⟩, ?_⟩
  intro x hx y hy z hz hxy hyz hxz
  rcases Set.mem_insert_iff.mp hx with rfl | hxA
  · have hyA : y ∈ A := (Set.mem_insert_iff.mp hy).resolve_left (Ne.symm hxy)
    have hzA : z ∈ A := (Set.mem_insert_iff.mp hz).resolve_left (Ne.symm hxz)
    unfold IsIsosceles
    right; right
    rw [dist_comm z x, hc y hyA, hc z hzA]
  · rcases Set.mem_insert_iff.mp hy with rfl | hyA
    · have hzA : z ∈ A := (Set.mem_insert_iff.mp hz).resolve_left (Ne.symm hyz)
      unfold IsIsosceles
      left
      rw [dist_comm x y, hc x hxA, hc z hzA]
    · rcases Set.mem_insert_iff.mp hz with rfl | hzA
      · unfold IsIsosceles
        right; left
        rw [dist_comm y z, hc y hyA, hc x hxA]
      · exact hA.2 hxA hyA hzA hxy hyz hxz

noncomputable def circumcenterPt (n : ℕ) : ℝ^n :=
  mkVec (fun _ : Fin n => (2 / ((n : ℝ) + 1)) * (1 + tVal n))

lemma dist_circumcenterPt_embedPt {n : ℕ} (hn : 0 < n) {S : Finset (Fin (n + 1))}
    (hS : S.card = 2) :
    dist (circumcenterPt n) (embedPt n S) =
      Real.sqrt (2 - 4 / ((n : ℝ) + 1)) := by
  rw [dist_comm]
  unfold embedPt circumcenterPt
  rw [dist_mkVec]
  congr 1
  let c : ℝ := 2 / ((n : ℝ) + 1)
  let v : Fin (n + 1) → ℝ := fun a => indVec S a - c
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have h_sub : ∀ i : Fin n,
      ((indVec S i.castSucc + tVal n * indVec S (Fin.last n)) -
        (2 / ((n : ℝ) + 1)) * (1 + tVal n)) ^ 2 =
        (v i.castSucc + tVal n * v (Fin.last n)) ^ 2 := by
    intro i
    dsimp [v, c]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h_sub i)]
  have hv_sum : ∑ a : Fin (n + 1), v a = 0 := by
    dsimp [v, c]
    rw [Finset.sum_sub_distrib, sum_indVec, hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel₀ _ hn1_ne]
    norm_num
  rw [isometry_zero_sum v (tVal n) hv_sum (tVal_quad hn)]
  have h_sq : ∀ a : Fin (n + 1), (v a) ^ 2 = (indVec S a - (2 * c) * indVec S a) + c ^ 2 := by
    intro a
    dsimp [v]
    have h_ind_sq : (indVec S a) ^ 2 = indVec S a := indVec_sq S a
    linear_combination h_ind_sq
  rw [Finset.sum_congr rfl (fun a _ => h_sq a)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_indVec, hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h_nc : ((n : ℝ) + 1) * c = 2 := mul_div_cancel₀ 2 hn1_ne
  have h_c_def : c = 2 / ((n : ℝ) + 1) := rfl
  linear_combination c * h_nc - 2 * h_c_def

theorem erdos_503_weisenberg_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, (n + 1).choose 2 + 1 ≤ m := by
  have hn_pos : 0 < n := by omega
  let A : Set (ℝ^n) := insert (circumcenterPt n) (isoscelesConfig n)
  have h_eq_dist : ∀ x ∈ isoscelesConfig n,
      dist (circumcenterPt n) x = Real.sqrt (2 - 4 / ((n : ℝ) + 1)) := by
    intro x hx
    rcases hx with ⟨S, hS, rfl⟩
    exact dist_circumcenterPt_embedPt hn_pos (card_of_mem_pairFinset hS)
  have hA_iso : A.IsIsosceles :=
    isIsosceles_insert_equidistant (isoscelesConfig_isIsosceles n hn_pos) h_eq_dist
  have hc_not_mem : circumcenterPt n ∉ isoscelesConfig n := by
    intro hc_mem
    have h_zero : dist (circumcenterPt n) (circumcenterPt n) =
        Real.sqrt (2 - 4 / ((n : ℝ) + 1)) := h_eq_dist _ hc_mem
    rw [dist_self] at h_zero
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    have h_inner_pos : (0 : ℝ) < 2 - 4 / ((n : ℝ) + 1) := by
      have h_denom : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [sub_pos, div_lt_iff₀ h_denom]
      linarith
    have h_sqrt_pos : (0 : ℝ) < Real.sqrt (2 - 4 / ((n : ℝ) + 1)) :=
      Real.sqrt_pos.mpr h_inner_pos
    linarith
  have hA_ncard : A.ncard = (n + 1).choose 2 + 1 := by
    dsimp [A]
    rw [Set.ncard_insert_of_notMem hc_not_mem (isoscelesConfig_finite n),
      isoscelesConfig_ncard n hn_pos]
  refine ⟨A.ncard, ⟨A, hA_iso, rfl⟩, ?_⟩
  rw [hA_ncard]

theorem erdos_503.variants.lower_bound (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨({(0 : ℝ^0)} : Set (ℝ^0)).ncard, ⟨{(0 : ℝ^0)}, ⟨⟨0, rfl⟩, ?_⟩, rfl⟩, Nat.zero_le _⟩
    intro x hx y hy z _ hxy _ _
    rw [Set.mem_singleton_iff] at hx hy
    exact False.elim (hxy (hx.trans hy.symm))
  · refine ⟨(isoscelesConfig n).ncard, ⟨isoscelesConfig n, isoscelesConfig_isIsosceles n hn, rfl⟩, ?_⟩
    rw [isoscelesConfig_ncard n hn]

end Erdos503
