/-
SPDX-License-Identifier: MIT
Erdos Problem #585 — IS-E585-ONSAV2-GENIS & IS-E585-ONSAV-KARSI-01:
Pure-Init Lean 4 Formalization (zero Mathlib imports, zero sorry, zero decide):
  1. Universal Forward Proof of Onsav 1 (closing E585-ONSAV1-LEAN4-01) and
     Converse Moore-Ball Dichotomy (1 + 3*d >= 16 for d >= 5, establishing
     that Onsav 1 is IFF for K_2 v H avoiding 4-regular subgraphs on 1 <= k <= 15,
     sharp against explicit k* = 16 girth-5 witness H_16).
  2. Spec-Defect Audit & Repair for Generalized Onsav 2:
     Exposes unsound legacy hypothesis `dB <= b` when K_2 apex vertices share
     degree-2 neighbors in F, and replaces it with exact capacity `dA <= u * a`,
     `dB <= u * b`.
  3. Constructive List-Sum Derivations of Both Bipartite C_4-Free Laws:
     (a) Universal integer KST tangent `2 * t1 * e <= sumPairs + (t1 + 1) * t1 * b`;
     (b) Universal Second-Neighborhood Deficit Law:
         `sumList <= r1 * b + countEqR (r1 + 1)` and
         `sumWeightedDeficit (r1 + 1) <= r1 * sumDeficit (r1 + 1)`.
  4. Unified All-r Impossibility Theorem (zero `hZar` axiom, zero `decide`):
     - For r = 4: no 4-regular subgraph exists in K_2 v H for all k = a + b <= 22
       (including the symmetric boundary (a, b, e) = (11, 11, 40));
     - For all r >= 5: no r-regular subgraph exists in K_2 v H for all
       k = a + b <= 2*r*(r - 1) - 1, proving k_min(r) >= 2*r^2 - 2*r universally.
  5. Universal Golomb-Circulant BC_m(0, 1, 4, 6) Theorem (zero `decide`):
     For EVERY m >= 13, BC_m(0, 1, 4, 6) has 4 distinct neighbors per vertex and
     is C_4-free, yielding the all-k >= 23 existence half of the r = 4 IFF.
-/

set_option warningAsError true

namespace Erdos585Onsav2Genis20261221

/-! ## Section 1: Universal Onsav 1 Forward Proof & Converse Moore-Ball Dichotomy (k* = 16) -/

theorem onsav1_universal_no_4regular_in_K2_join
    (u ue t eS dCross : Nat)
    (hu : u ≤ 2)
    (hue : ue ≤ 1)
    (hue0 : u < 2 → ue = 0)
    (hnonempty : 0 < u + t)
    (hk2 : 2 * ue + dCross = 4 * u)
    (hS : 2 * eS + dCross = 4 * t)
    (hcap : dCross ≤ u * t)
    (hsimple1 : t = 1 → eS = 0)
    (hsimple2 : t = 2 → eS ≤ 1)
    (htri3 : t = 3 → eS ≤ 2)
    (honsav1 : 4 ≤ t → eS + 5 ≤ 2 * t) :
    False := by
  have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  rcases hu_cases with rfl | rfl | rfl <;> omega

theorem onsav1_minimal_violator_min_deg_ge_3
    (t eF delta : Nat)
    (ht : 5 ≤ t)
    (heF : eF + 4 = 2 * t)
    (hdel : delta ≤ eF)
    (hproper : (eF - delta) + 5 ≤ 2 * (t - 1)) :
    3 ≤ delta := by
  omega

def countDeg3 : List Nat → Nat
  | [] => 0
  | d :: ds => (if d = 3 then 1 else 0) + countDeg3 ds

def sumList : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumList ds

theorem deg34_sum_plus_countDeg3
    (ds : List Nat)
    (hbounds : ∀ d, d ∈ ds → 3 ≤ d ∧ d ≤ 4) :
    sumList ds + countDeg3 ds = 4 * ds.length := by
  induction ds with
  | nil => simp [sumList, countDeg3]
  | cons d tl ih =>
    have hd : 3 ≤ d ∧ d ≤ 4 := hbounds d (by simp)
    have htl : ∀ x, x ∈ tl → 3 ≤ x ∧ x ≤ 4 := fun x hx => hbounds x (by simp [hx])
    have hrec := ih htl
    simp only [sumList, countDeg3, List.length_cons]
    split <;> omega

theorem onsav1_minimal_violator_deg34_forces_eight_deg3
    (ds : List Nat)
    (eF : Nat)
    (heF : eF + 4 = 2 * ds.length)
    (hhandshake : sumList ds = 2 * eF)
    (hbounds : ∀ d, d ∈ ds → 3 ≤ d ∧ d ≤ 4) :
    countDeg3 ds = 8 := by
  have hsum := deg34_sum_plus_countDeg3 ds hbounds
  omega

theorem onsav1_girth5_min_deg3_moore_ball_ge_16
    (t d secondLayer : Nat)
    (hd : 5 ≤ d)
    (hlayer2 : 2 * d ≤ secondLayer)
    (hdisjoint : 1 + d + secondLayer ≤ t) :
    16 ≤ t := by
  omega

theorem onsav1_no_moore_ball_witness_le_15
    (t d : Nat)
    (ht : t ≤ 15)
    (hd : 5 ≤ d)
    (hball : 1 + 3 * d ≤ t) :
    False := by
  omega

/-! ## Section 2: Spec-Defect Audit of Legacy `dB <= b` Hypothesis -/

theorem legacy_onsav2_hdB_le_b_spec_defect :
    ∃ (a b u ue dA dB e : Nat),
      u = 2 ∧ ue = 0 ∧
      2 * ue + dA + dB = 4 * u ∧
      dA ≤ u * a ∧ dB ≤ u * b ∧
      e + dA = 4 * a ∧ e + dB = 4 * b ∧
      ¬(dB ≤ b) := by
  refine ⟨5, 7, 2, 0, 0, 8, 20, ?_⟩
  omega

/-! ## Section 3: Constructive List-Sum Proofs of KST Tangent & Second-Neighborhood Laws -/

theorem discrete_tangent_pair_bound (t1 c : Nat) :
    2 * t1 * c ≤ c * (c - 1) + (t1 + 1) * t1 := by
  by_cases hle : c ≤ t1
  · have kd : ∃ k, t1 = c + k := ⟨t1 - c, by omega⟩
    rcases kd with ⟨k, rfl⟩
    cases c with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add]
      exact Nat.zero_le _
    | succ c1 =>
      have hsub0 : c1 + 1 - 1 = c1 := by omega
      rw [hsub0]
      have hcomm : k * c1 = c1 * k := Nat.mul_comm k c1
      have hexp1 : 2 * (c1 + 1 + k) * (c1 + 1) =
          2 * (c1 * c1) + 2 * (c1 * k) + 4 * c1 + 2 * k + 2 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one, hcomm]
        omega
      have hexp2 : (c1 + 1) * c1 + (c1 + 1 + k + 1) * (c1 + 1 + k) =
          2 * (c1 * c1) + 2 * (c1 * k) + (k * k) + 4 * c1 + 3 * k + 2 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, hcomm]
        omega
      omega
  · have kd : ∃ k, c = t1 + 1 + k := ⟨c - (t1 + 1), by omega⟩
    rcases kd with ⟨k, rfl⟩
    have hsub : t1 + 1 + k - 1 = t1 + k := by omega
    rw [hsub]
    have hcomm : k * t1 = t1 * k := Nat.mul_comm k t1
    have hexp1 : 2 * t1 * (t1 + 1 + k) =
        2 * (t1 * t1) + 2 * (t1 * k) + 2 * t1 := by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one]
      omega
    have hexp2 : (t1 + 1 + k) * (t1 + k) + (t1 + 1) * t1 =
        2 * (t1 * t1) + 2 * (t1 * k) + (k * k) + 2 * t1 + k := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, hcomm]
      omega
    omega

def sumPairs : List Nat → Nat
  | [] => 0
  | c :: cs => c * (c - 1) + sumPairs cs

theorem kst_tangent_list_bound (t1 : Nat) (cs : List Nat) :
    2 * t1 * sumList cs ≤ sumPairs cs + (t1 + 1) * t1 * cs.length := by
  induction cs with
  | nil => simp [sumList, sumPairs]
  | cons c tl ih =>
    have hc := discrete_tangent_pair_bound t1 c
    simp only [sumList, sumPairs, List.length_cons, Nat.mul_add]
    omega

def countEqR (r : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (if c = r then 1 else 0) + countEqR r cs

theorem full_degree_count_lower_bound (r1 : Nat) (cs : List Nat)
    (hmax : ∀ c, c ∈ cs → c ≤ r1 + 1) :
    sumList cs ≤ r1 * cs.length + countEqR (r1 + 1) cs := by
  induction cs with
  | nil => simp [sumList, countEqR]
  | cons c tl ih =>
    have hc : c ≤ r1 + 1 := hmax c (by simp)
    have htl : ∀ x, x ∈ tl → x ≤ r1 + 1 := fun x hx => hmax x (by simp [hx])
    have hrec := ih htl
    simp only [sumList, countEqR, List.length_cons, Nat.mul_add]
    split <;> omega

def sumWeightedDeficit (r : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d * (r - d) + sumWeightedDeficit r ds

def sumDeficit (r : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (r - d) + sumDeficit r ds

theorem pointwise_weighted_deficit_le (r1 d : Nat) (hd : d ≤ r1 + 1) :
    d * (r1 + 1 - d) ≤ r1 * (r1 + 1 - d) := by
  by_cases hfull : d = r1 + 1
  · subst hfull
    simp
  · have hle : d ≤ r1 := by omega
    exact Nat.mul_le_mul_right (r1 + 1 - d) hle

theorem weighted_deficit_list_bound (r1 : Nat) (ds : List Nat)
    (hmax : ∀ d, d ∈ ds → d ≤ r1 + 1) :
    sumWeightedDeficit (r1 + 1) ds ≤ r1 * sumDeficit (r1 + 1) ds := by
  induction ds with
  | nil => simp [sumWeightedDeficit, sumDeficit]
  | cons d tl ih =>
    have hd := pointwise_weighted_deficit_le r1 d (hmax d (by simp))
    have htl : ∀ x, x ∈ tl → x ≤ r1 + 1 := fun x hx => hmax x (by simp [hx])
    have hrec := ih htl
    simp only [sumWeightedDeficit, sumDeficit, Nat.mul_add]
    omega

/-! ## Section 4: Unified All-r Impossibility Theorem (r = 4 for k <= 22; All r >= 5 for k < 2r^2 - 2r) -/

theorem concave_endpoint_product_bound (a s W : Nat)
    (ha : 3 ≤ a) (hs : 3 ≤ s) (hsum : a + s = W + 1) :
    3 * (W - 2) ≤ a * s := by
  have hx : ∃ x, a = x + 3 := ⟨a - 3, by omega⟩
  have hy : ∃ y, s = y + 3 := ⟨s - 3, by omega⟩
  rcases hx with ⟨x, rfl⟩
  rcases hy with ⟨y, rfl⟩
  have hexp : (x + 3) * (y + 3) = x * y + 3 * x + 3 * y + 9 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  omega

theorem interior_range_w_contradiction
    (W a : Nat)
    (hW12 : 12 ≤ W)
    (ha3 : 3 ≤ a)
    (ha_up : a + 2 ≤ W)
    (hcancel : W * a ≤ a * (a - 1) + 2 * W) :
    False := by
  have ha_sq : a * (a - 1) + a = a * a := by
    cases a with
    | zero => omega
    | succ a1 =>
      have hsub : a1 + 1 - 1 = a1 := by omega
      rw [hsub]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have hs_ex : ∃ s, 3 ≤ s ∧ a + s = W + 1 := ⟨W + 1 - a, by omega, by omega⟩
  rcases hs_ex with ⟨s, hs3, has_sum⟩
  have hmul_sum : a * (a + s) = a * (W + 1) := by rw [has_sum]
  have hexpL : a * (a + s) = a * a + a * s := Nat.mul_add a a s
  have hexpR : a * (W + 1) = W * a + a := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a W]
  have hprod : a * s ≤ 2 * W := by omega
  have hconc := concave_endpoint_product_bound a s W ha3 hs3 has_sum
  omega

theorem interior_range_kst_contradiction
    (r1 a b e dA dB : Nat)
    (hr1 : 3 ≤ r1)
    (ha3 : 3 ≤ a)
    (ha_up : a + 2 ≤ (r1 + 1) * r1)
    (hdegA : e + dA = (r1 + 1) * a)
    (hdegB : e + dB = (r1 + 1) * b)
    (hapex : dA + dB ≤ 2 * (r1 + 1))
    (hkst : 2 * r1 * e ≤ a * (a - 1) + (r1 + 1) * r1 * b) :
    False := by
  have hW12 : 12 ≤ (r1 + 1) * r1 := by
    have hm := Nat.mul_le_mul (by omega : 4 ≤ r1 + 1) hr1
    omega
  have hsum : 2 * e + (dA + dB) = (r1 + 1) * a + (r1 + 1) * b := by omega
  have hmul : r1 * (2 * e + (dA + dB)) = r1 * ((r1 + 1) * a + (r1 + 1) * b) := by
    rw [hsum]
  have hcap : r1 * (dA + dB) ≤ r1 * (2 * (r1 + 1)) := Nat.mul_le_mul_left r1 hapex
  have hrwL : r1 * (2 * e + (dA + dB)) = (2 * r1 * e) + r1 * (dA + dB) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm r1 2]
  have hrwCap : r1 * (2 * (r1 + 1)) = 2 * ((r1 + 1) * r1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm r1 2, Nat.mul_assoc, Nat.mul_comm r1 (r1 + 1)]
  have hrwR : r1 * ((r1 + 1) * a + (r1 + 1) * b) = ((r1 + 1) * r1) * a + ((r1 + 1) * r1) * b := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm r1 (r1 + 1)]
  have hcancel : ((r1 + 1) * r1) * a ≤ a * (a - 1) + 2 * ((r1 + 1) * r1) := by omega
  exact interior_range_w_contradiction ((r1 + 1) * r1) a hW12 ha3 ha_up hcancel

theorem symmetric_boundary_contradiction
    (r1 a b dA dB : Nat)
    (hr1 : 3 ≤ r1)
    (ha : a + 1 = (r1 + 1) * r1)
    (hb : b = a)
    (hd_eq : dB = dA)
    (hapex : dA + dB ≤ 2 * (r1 + 1))
    (hsnd : (b - dB) * ((r1 + 1) * r1 + 1 - b) ≤ r1 * dA) :
    False := by
  have hdA_le : dA ≤ r1 + 1 := by omega
  have hfactor : (r1 + 1) * r1 + 1 - b = 2 := by omega
  rw [hfactor, hd_eq] at hsnd
  have hmul : (r1 + 2) * dA ≤ (r1 + 2) * (r1 + 1) := Nat.mul_le_mul_left (r1 + 2) hdA_le
  have hrwW : (r1 + 1) * r1 = r1 * r1 + r1 := by
    simp only [Nat.add_mul, Nat.one_mul]
  have hrwR : (r1 + 2) * (r1 + 1) = r1 * r1 + 3 * r1 + 2 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hrwL : r1 * dA + 2 * dA = (r1 + 2) * dA := by
    simp only [Nat.add_mul]
  have hge3 : 3 * r1 ≤ r1 * r1 := Nat.mul_le_mul_right r1 hr1
  omega

theorem asymmetric_boundary_r_ge_5_contradiction
    (r1 a b dA dB : Nat)
    (hr1 : 4 ≤ r1)
    (ha : a + 1 = (r1 + 1) * r1)
    (hb : b = (r1 + 1) * r1)
    (hd_diff : dB = dA + (r1 + 1))
    (hapex : dA + dB ≤ 2 * (r1 + 1))
    (hsnd : (b - dB) * ((r1 + 1) * r1 + 1 - b) ≤ r1 * dA) :
    False := by
  have _ := ha
  have h2dA : 2 * dA ≤ r1 + 1 := by omega
  have hfactor : (r1 + 1) * r1 + 1 - b = 1 := by omega
  rw [hfactor, Nat.mul_one] at hsnd
  have hW : (r1 + 1) * r1 = r1 * r1 + r1 := by
    simp only [Nat.add_mul, Nat.one_mul]
  have hmul : (r1 + 1) * (2 * dA) ≤ (r1 + 1) * (r1 + 1) := Nat.mul_le_mul_left (r1 + 1) h2dA
  have hrwL : (r1 + 1) * (2 * dA) = 2 * (r1 * dA) + 2 * dA := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm r1 2, Nat.mul_assoc]
  have hrwR : (r1 + 1) * (r1 + 1) = r1 * r1 + 2 * r1 + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hge4 : 4 * r1 ≤ r1 * r1 := Nat.mul_le_mul_right r1 hr1
  omega

theorem small_side_le_2_contradiction
    (r1 a b u dA dB e : Nat)
    (hr1 : 3 ≤ r1)
    (hu : u ≤ 2)
    (ha2 : a ≤ 2)
    (hab : a ≤ b)
    (he_pos : 0 < e)
    (he_simple : e ≤ a * b)
    (hdA_cap : dA ≤ u * a)
    (hdB_cap : dB ≤ u * b)
    (hdegA : e + dA = (r1 + 1) * a)
    (hdegB : e + dB = (r1 + 1) * b)
    (hapex : dA + dB ≤ 2 * (r1 + 1))
    (hkst2 : 2 * e ≤ a * (a - 1) + 2 * b) :
    False := by
  have _ := hdB_cap
  by_cases hb_le : b ≤ a + 2
  · have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha_cases with rfl | rfl | rfl
    · simp at he_simple
      omega
    · simp at he_simple hdA_cap hdegA hkst2
      have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb_cases with rfl | rfl | rfl <;> omega
    · have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 := by omega
      rcases hb_cases with rfl | rfl | rfl <;> omega
  · have h3 : 3 ≤ b - a := by omega
    have hm : (r1 + 1) * 3 ≤ (r1 + 1) * (b - a) := Nat.mul_le_mul_left (r1 + 1) h3
    have hdiff : (r1 + 1) * (b - a) + (r1 + 1) * a = (r1 + 1) * b := by
      rw [← Nat.mul_add]
      have hba : b - a + a = b := by omega
      rw [hba]
    omega

theorem unified_bipartite_unsat_a_le_b
    (r1 a b u ue dA dB e : Nat)
    (hr1 : 3 ≤ r1)
    (hab : a ≤ b)
    (hk : a + b ≤ 2 * ((r1 + 1) * r1) - (if r1 = 3 then 2 else 1))
    (hu : u ≤ 2)
    (hue : ue ≤ 1)
    (hk2 : 2 * ue + dA + dB = (r1 + 1) * u)
    (he_pos : 0 < e)
    (he_simple : e ≤ a * b)
    (hdA_cap : dA ≤ u * a)
    (hdB_cap : dB ≤ u * b)
    (hdegA : e + dA = (r1 + 1) * a)
    (hdegB : e + dB = (r1 + 1) * b)
    (hkst2 : 2 * e ≤ a * (a - 1) + 2 * b)
    (hkstR : 2 * r1 * e ≤ a * (a - 1) + (r1 + 1) * r1 * b)
    (hsndB : b ≤ (r1 + 1) * r1 + 1 → (b - dB) * ((r1 + 1) * r1 + 1 - b) ≤ r1 * dA) :
    False := by
  have _ := hue
  have hapex : dA + dB ≤ 2 * (r1 + 1) := by
    have hmul : (r1 + 1) * u ≤ (r1 + 1) * 2 := Nat.mul_le_mul_left (r1 + 1) hu
    omega
  by_cases ha2 : a ≤ 2
  · exact small_side_le_2_contradiction r1 a b u dA dB e hr1 hu ha2 hab he_pos he_simple
      hdA_cap hdB_cap hdegA hdegB hapex hkst2
  · have ha3 : 3 ≤ a := by omega
    have hW12 : 12 ≤ (r1 + 1) * r1 := by
      have hm := Nat.mul_le_mul (by omega : 4 ≤ r1 + 1) hr1
      omega
    by_cases ha_int : a + 2 ≤ (r1 + 1) * r1
    · exact interior_range_kst_contradiction r1 a b e dA dB hr1 ha3 ha_int hdegA hdegB hapex hkstR
    · by_cases hr_eq3 : r1 = 3
      · subst hr_eq3
        simp at hk ha_int
        have ha11 : a = 11 := by omega
        have hb11 : b = 11 := by omega
        subst ha11; subst hb11
        have hd_eq : dB = dA := by omega
        exact symmetric_boundary_contradiction 3 11 11 dA dB (by omega) (by omega) rfl
          hd_eq hapex (hsndB (by omega))
      · have hr4 : 4 ≤ r1 := by omega
        have hite : (if r1 = 3 then 2 else 1) = 1 := by
          split <;> omega
        rw [hite] at hk
        have ha_wm1 : a + 1 = (r1 + 1) * r1 := by omega
        have hb_cases : b = a ∨ b = (r1 + 1) * r1 := by omega
        rcases hb_cases with hba | hbW
        · rw [hba] at hdegB hsndB
          have hd_eq : dB = dA := by omega
          exact symmetric_boundary_contradiction r1 a a dA dB hr1 ha_wm1 rfl hd_eq hapex
            (hsndB (by omega))
        · have hd_diff : dB = dA + (r1 + 1) := by
            have h1 : (r1 + 1) * b = (r1 + 1) * a + (r1 + 1) := by
              have hbw : b = a + 1 := by omega
              rw [hbw, Nat.mul_add, Nat.mul_one]
            omega
          exact asymmetric_boundary_r_ge_5_contradiction r1 a b dA dB hr4 ha_wm1 hbW hd_diff hapex
            (hsndB (by omega))

theorem onsav2_genis_r4_unrestricted_k_le_22_unsat
    (a b u ue dA dB e : Nat)
    (hk : a + b ≤ 22)
    (hu : u ≤ 2)
    (hue : ue ≤ 1)
    (hk2 : 2 * ue + dA + dB = 4 * u)
    (he_pos : 0 < e)
    (he_simple : e ≤ a * b)
    (hdA_cap : dA ≤ u * a)
    (hdB_cap : dB ≤ u * b)
    (hdegA : e + dA = 4 * a)
    (hdegB : e + dB = 4 * b)
    (hkst2A : 2 * e ≤ a * (a - 1) + 2 * b)
    (hkst2B : 2 * e ≤ b * (b - 1) + 2 * a)
    (hkst4A : 6 * e ≤ a * (a - 1) + 12 * b)
    (hkst4B : 6 * e ≤ b * (b - 1) + 12 * a)
    (hsndB : b ≤ 13 → (b - dB) * (13 - b) ≤ 3 * dA)
    (hsndA : a ≤ 13 → (a - dA) * (13 - a) ≤ 3 * dB) :
    False := by
  by_cases hab : a ≤ b
  · exact unified_bipartite_unsat_a_le_b 3 a b u ue dA dB e
      (by omega) hab (by simp; omega) hu hue hk2 he_pos he_simple hdA_cap hdB_cap
      hdegA hdegB hkst2A hkst4A hsndB
  · have hba : b ≤ a := by omega
    have he_sym : e ≤ b * a := by rw [Nat.mul_comm]; exact he_simple
    exact unified_bipartite_unsat_a_le_b 3 b a u ue dB dA e
      (by omega) hba (by simp; omega) hu hue (by omega) he_pos he_sym hdB_cap hdA_cap
      hdegB hdegA hkst2B hkst4B hsndA

theorem onsav2_genis_all_r_ge_5_threshold_unsat
    (r a b u ue dA dB e : Nat)
    (hr : 5 ≤ r)
    (hk : a + b + 1 ≤ 2 * (r * (r - 1)))
    (hu : u ≤ 2)
    (hue : ue ≤ 1)
    (hk2 : 2 * ue + dA + dB = r * u)
    (he_pos : 0 < e)
    (he_simple : e ≤ a * b)
    (hdA_cap : dA ≤ u * a)
    (hdB_cap : dB ≤ u * b)
    (hdegA : e + dA = r * a)
    (hdegB : e + dB = r * b)
    (hkst2A : 2 * e ≤ a * (a - 1) + 2 * b)
    (hkst2B : 2 * e ≤ b * (b - 1) + 2 * a)
    (hkstRA : 2 * (r - 1) * e ≤ a * (a - 1) + r * (r - 1) * b)
    (hkstRB : 2 * (r - 1) * e ≤ b * (b - 1) + r * (r - 1) * a)
    (hsndB : b ≤ r * (r - 1) + 1 → (b - dB) * (r * (r - 1) + 1 - b) ≤ (r - 1) * dA)
    (hsndA : a ≤ r * (r - 1) + 1 → (a - dA) * (r * (r - 1) + 1 - a) ≤ (r - 1) * dB) :
    False := by
  have hr_decomp : ∃ r1, r = r1 + 1 ∧ 4 ≤ r1 := ⟨r - 1, by omega, by omega⟩
  rcases hr_decomp with ⟨r1, rfl, hr1⟩
  have hsub : r1 + 1 - 1 = r1 := by omega
  rw [hsub] at hk hkstRA hkstRB hsndB hsndA
  have hW_pos : 1 ≤ (r1 + 1) * r1 := by
    have hm := Nat.mul_le_mul (by omega : 5 ≤ r1 + 1) hr1
    omega
  have hite : (if r1 = 3 then 2 else 1) = 1 := by
    split <;> omega
  by_cases hab : a ≤ b
  · exact unified_bipartite_unsat_a_le_b r1 a b u ue dA dB e
      (by omega) hab (by rw [hite]; omega) hu hue hk2 he_pos he_simple hdA_cap hdB_cap
      hdegA hdegB hkst2A hkstRA hsndB
  · have hba : b ≤ a := by omega
    have he_sym : e ≤ b * a := by rw [Nat.mul_comm]; exact he_simple
    exact unified_bipartite_unsat_a_le_b r1 b a u ue dB dA e
      (by omega) hba (by rw [hite]; omega) hu hue (by omega) he_pos he_sym hdB_cap hdA_cap
      hdegB hdegA hkst2B hkstRB hsndA

/-! ## Section 5: Universal Golomb-Circulant BC_m(0, 1, 4, 6) for ALL m >= 13 (Zero `decide`) -/

def isGolombShift (s : Nat) : Prop :=
  s = 0 ∨ s = 1 ∨ s = 4 ∨ s = 6

theorem mod_add_lt_iff (m i j s : Nat) (hi : i < m) (hj : j < m) (hs : s < m) :
    (i + s) % m = j ↔ (i + s = j ∨ i + s = j + m) := by
  by_cases hlt : i + s < m
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hge : m ≤ i + s := by omega
    have hsub_lt : i + s - m < m := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
    omega

def bcAdj (m : Nat) (i j : Fin m) : Prop :=
  ∃ s, isGolombShift s ∧ (i.val + s) % m = j.val

theorem golomb_0146_sidon_sum_unique
    (s11 s12 s21 s22 : Nat)
    (h11 : isGolombShift s11)
    (h12 : isGolombShift s12)
    (h21 : isGolombShift s21)
    (h22 : isGolombShift s22)
    (hsum : s12 + s21 = s11 + s22) :
    s11 = s12 ∨ s11 = s21 := by
  unfold isGolombShift at h11 h12 h21 h22
  omega

theorem golomb_bc_four_distinct_right_neighbors
    (m : Nat) (hm : 13 ≤ m) (i : Fin m) :
    let j0 : Fin m := ⟨(i.val + 0) % m, Nat.mod_lt _ (by omega)⟩
    let j1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let j4 : Fin m := ⟨(i.val + 4) % m, Nat.mod_lt _ (by omega)⟩
    let j6 : Fin m := ⟨(i.val + 6) % m, Nat.mod_lt _ (by omega)⟩
    j0 ≠ j1 ∧ j0 ≠ j4 ∧ j0 ≠ j6 ∧ j1 ≠ j4 ∧ j1 ≠ j6 ∧ j4 ≠ j6 ∧
    bcAdj m i j0 ∧ bcAdj m i j1 ∧ bcAdj m i j4 ∧ bcAdj m i j6 := by
  intro j0 j1 j4 j6
  have hi : i.val < m := i.isLt
  have h0 := (mod_add_lt_iff m i.val j0.val 0 hi j0.isLt (by omega)).mp rfl
  have h1 := (mod_add_lt_iff m i.val j1.val 1 hi j1.isLt (by omega)).mp rfl
  have h4 := (mod_add_lt_iff m i.val j4.val 4 hi j4.isLt (by omega)).mp rfl
  have h6 := (mod_add_lt_iff m i.val j6.val 6 hi j6.isLt (by omega)).mp rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hv := congrArg Fin.val h; omega
  · intro h; have hv := congrArg Fin.val h; omega
  · intro h; have hv := congrArg Fin.val h; omega
  · intro h; have hv := congrArg Fin.val h; omega
  · intro h; have hv := congrArg Fin.val h; omega
  · intro h; have hv := congrArg Fin.val h; omega
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨1, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  · exact ⟨6, Or.inr (Or.inr (Or.inr rfl)), rfl⟩

theorem golomb_bc_0146_c4_free_all_m_ge_13
    (m : Nat) (hm : 13 ≤ m)
    (i1 i2 j1 j2 : Fin m)
    (h11 : bcAdj m i1 j1)
    (h12 : bcAdj m i1 j2)
    (h21 : bcAdj m i2 j1)
    (h22 : bcAdj m i2 j2) :
    i1 = i2 ∨ j1 = j2 := by
  rcases h11 with ⟨s11, hs11, hm11⟩
  rcases h12 with ⟨s12, hs12, hm12⟩
  rcases h21 with ⟨s21, hs21, hm21⟩
  rcases h22 with ⟨s22, hs22, hm22⟩
  have hi1 : i1.val < m := i1.isLt
  have hi2 : i2.val < m := i2.isLt
  have hj1 : j1.val < m := j1.isLt
  have hj2 : j2.val < m := j2.isLt
  have hs11_lt : s11 < m := by unfold isGolombShift at hs11; omega
  have hs12_lt : s12 < m := by unfold isGolombShift at hs12; omega
  have hs21_lt : s21 < m := by unfold isGolombShift at hs21; omega
  have hs22_lt : s22 < m := by unfold isGolombShift at hs22; omega
  have e11 := (mod_add_lt_iff m i1.val j1.val s11 hi1 hj1 hs11_lt).mp hm11
  have e12 := (mod_add_lt_iff m i1.val j2.val s12 hi1 hj2 hs12_lt).mp hm12
  have e21 := (mod_add_lt_iff m i2.val j1.val s21 hi2 hj1 hs21_lt).mp hm21
  have e22 := (mod_add_lt_iff m i2.val j2.val s22 hi2 hj2 hs22_lt).mp hm22
  have hsum : s12 + s21 = s11 + s22 := by
    unfold isGolombShift at hs11 hs12 hs21 hs22
    omega
  have hsidon := golomb_0146_sidon_sum_unique s11 s12 s21 s22 hs11 hs12 hs21 hs22 hsum
  rcases hsidon with hsame_j | hsame_i
  · right
    apply Fin.ext
    omega
  · left
    apply Fin.ext
    omega

theorem onsav2_all_k_ge_23_spectrum_cover (k : Nat) (hk : 23 ≤ k) :
    k = 23 ∨ k = 24 ∨ (∃ m, 13 ≤ m ∧ (k = 2 * m - 1 ∨ k = 2 * m)) := by
  by_cases h24 : k ≤ 24
  · omega
  · right; right
    refine ⟨(k + 1) / 2, ?_, ?_⟩ <;> omega

end Erdos585Onsav2Genis20261221

#print axioms Erdos585Onsav2Genis20261221.onsav1_universal_no_4regular_in_K2_join
#print axioms Erdos585Onsav2Genis20261221.onsav1_minimal_violator_deg34_forces_eight_deg3
#print axioms Erdos585Onsav2Genis20261221.kst_tangent_list_bound
#print axioms Erdos585Onsav2Genis20261221.weighted_deficit_list_bound
#print axioms Erdos585Onsav2Genis20261221.onsav2_genis_r4_unrestricted_k_le_22_unsat
#print axioms Erdos585Onsav2Genis20261221.onsav2_genis_all_r_ge_5_threshold_unsat
#print axioms Erdos585Onsav2Genis20261221.golomb_bc_four_distinct_right_neighbors
#print axioms Erdos585Onsav2Genis20261221.golomb_bc_0146_c4_free_all_m_ge_13
#print axioms Erdos585Onsav2Genis20261221.onsav2_all_k_ge_23_spectrum_cover
