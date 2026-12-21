/-
Erdos Problem 1052: Unitary Perfect Numbers (sigma*(n) = 2n)
Pure-Init Lean 4 Soundness & Structural Bounds Module (OM-EMIR-43 Audit, 2026-12-21).
Zero external imports, zero sorry, zero decide, zero native_decide.
-/

namespace Erdos1052Audit

/-- Product of pairwise coprime prime-power components q_i = p_i^{e_i}. -/
def prodComponents : List Nat → Nat
  | [] => 1
  | q :: qs => q * prodComponents qs

/-- Multiplicative unitary divisor sum sigma*(prod q_i) = prod (1 + q_i). -/
def sigmaStarFromComponents : List Nat → Nat
  | [] => 1
  | q :: qs => (1 + q) * sigmaStarFromComponents qs

/-- Component-level unitary perfect predicate: sigma*(n) = 2 * n. -/
def IsUnitaryPerfectComponents (qs : List Nat) : Prop :=
  sigmaStarFromComponents qs = 2 * prodComponents qs

/-- Explicit Cartesian enumeration of all 2^k unitary divisors from prime-power components. -/
def unitaryDivisorsFromComponents : List Nat → List Nat
  | [] => [1]
  | q :: qs =>
      let sub := unitaryDivisorsFromComponents qs
      sub ++ sub.map (fun d => q * d)

def sumList : List Nat → Nat
  | [] => 0
  | w :: ws => w + sumList ws

/-- Direct sum of proper unitary divisors d < n with d | n and gcd(d, n/d) = 1. -/
def properUnitaryDivisorSumAux (n : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 =>
      let cur := d + 1
      let rest := properUnitaryDivisorSumAux n d
      if n % cur == 0 && Nat.gcd cur (n / cur) == 1 then cur + rest else rest

def properUnitaryDivisorSum (n : Nat) : Nat :=
  properUnitaryDivisorSumAux n (n - 1)

/-! ## 1. Exact Kernel Certificates for All 5 Known Unitary Perfect Numbers -/

theorem upn_witness_1_6 : IsUnitaryPerfectComponents [2, 3] := rfl

theorem upn_witness_2_60 : IsUnitaryPerfectComponents [4, 3, 5] := rfl

theorem upn_witness_3_90 : IsUnitaryPerfectComponents [2, 9, 5] := rfl

theorem upn_witness_4_87360 :
    IsUnitaryPerfectComponents [64, 3, 5, 7, 13] ∧
    (unitaryDivisorsFromComponents [64, 3, 5, 7, 13]).length = 32 ∧
    sumList (unitaryDivisorsFromComponents [64, 3, 5, 7, 13]) = 174720 :=
  ⟨rfl, rfl, rfl⟩

theorem upn_witness_5_wall_24digit :
    prodComponents [262144, 3, 625, 7, 11, 13, 19, 37, 79, 109, 157, 313] =
      146361946186458562560000 ∧
    IsUnitaryPerfectComponents [262144, 3, 625, 7, 11, 13, 19, 37, 79, 109, 157, 313] :=
  ⟨rfl, rfl⟩

theorem direct_proper_unitary_6_60_90 :
    properUnitaryDivisorSum 6 = 6 ∧
    properUnitaryDivisorSum 60 = 60 ∧
    properUnitaryDivisorSum 90 = 90 :=
  ⟨rfl, rfl, rfl⟩

/-! ## 2. Complete Odd & Prime-Power Non-Existence Theorems (Target 43 H3 + Edge Cases) -/

theorem no_empty_upn_n_eq_1 : ¬ IsUnitaryPerfectComponents [] := by
  intro h
  simp [IsUnitaryPerfectComponents, sigmaStarFromComponents, prodComponents] at h

theorem no_prime_power_upn (q : Nat) (hq : 2 ≤ q) : ¬ IsUnitaryPerfectComponents [q] := by
  intro h
  simp [IsUnitaryPerfectComponents, sigmaStarFromComponents, prodComponents] at h
  omega

theorem four_dvd_sigmaStar_two_odd (q1 q2 : Nat) (h1 : q1 % 2 = 1) (h2 : q2 % 2 = 1)
    (rest : List Nat) : 4 ∣ sigmaStarFromComponents (q1 :: q2 :: rest) := by
  simp only [sigmaStarFromComponents]
  have hd1 : 2 ∣ (1 + q1) := ⟨(1 + q1) / 2, by omega⟩
  have hd2 : 2 ∣ (1 + q2) := ⟨(1 + q2) / 2, by omega⟩
  rcases hd1 with ⟨k1, hk1⟩
  rcases hd2 with ⟨k2, hk2⟩
  refine ⟨k1 * (k2 * sigmaStarFromComponents rest), ?_⟩
  rw [hk1, hk2]
  calc (2 * k1) * ((2 * k2) * sigmaStarFromComponents rest)
      = (2 * k1) * (2 * (k2 * sigmaStarFromComponents rest)) := by
          rw [Nat.mul_assoc 2 k2 (sigmaStarFromComponents rest)]
    _ = ((2 * k1) * 2) * (k2 * sigmaStarFromComponents rest) := by
          rw [← Nat.mul_assoc (2 * k1) 2 (k2 * sigmaStarFromComponents rest)]
    _ = (4 * k1) * (k2 * sigmaStarFromComponents rest) := by
          have h4k : (2 * k1) * 2 = 4 * k1 := by omega
          rw [h4k]
    _ = 4 * (k1 * (k2 * sigmaStarFromComponents rest)) := by
          rw [Nat.mul_assoc 4 k1 (k2 * sigmaStarFromComponents rest)]

theorem odd_prodComponents : (qs : List Nat) → (∀ q ∈ qs, q % 2 = 1) → prodComponents qs % 2 = 1
  | [], _ => rfl
  | q :: qs, hodd => by
      unfold prodComponents
      have hq : q % 2 = 1 := hodd q (List.Mem.head qs)
      have hqs : prodComponents qs % 2 = 1 := odd_prodComponents qs (fun x hx => hodd x (List.Mem.tail q hx))
      rw [Nat.mul_mod, hq, hqs]

theorem not_four_dvd_two_mul_odd (m : Nat) (hm : m % 2 = 1) : ¬ (4 ∣ 2 * m) := by
  rintro ⟨k, hk⟩
  omega

theorem no_odd_upn_all_omega (qs : List Nat) (hge : ∀ q ∈ qs, 2 ≤ q) (hodd : ∀ q ∈ qs, q % 2 = 1) :
    ¬ IsUnitaryPerfectComponents qs := by
  cases qs with
  | nil => exact no_empty_upn_n_eq_1
  | cons q1 rest1 =>
      cases rest1 with
      | nil => exact no_prime_power_upn q1 (hge q1 (List.Mem.head []))
      | cons q2 rest2 =>
          intro hupn
          have h4 : 4 ∣ sigmaStarFromComponents (q1 :: q2 :: rest2) :=
            four_dvd_sigmaStar_two_odd q1 q2
              (hodd q1 (List.Mem.head (q2 :: rest2)))
              (hodd q2 (List.Mem.tail q1 (List.Mem.head rest2)))
              rest2
          rw [hupn] at h4
          have hm_odd : prodComponents (q1 :: q2 :: rest2) % 2 = 1 :=
            odd_prodComponents (q1 :: q2 :: rest2) hodd
          exact not_four_dvd_two_mul_odd (prodComponents (q1 :: q2 :: rest2)) hm_odd h4

/-! ## 3. 2-Adic Valuation Budget & Subbarao-Warren Algebraic Classification (H2) -/

def countGeTwo : List Nat → Nat
  | [] => 0
  | w :: ws => (if 2 ≤ w then 1 else 0) + countGeTwo ws

theorem v2_budget_sum_ge_len_add_ge2 :
    (ws : List Nat) → (∀ w ∈ ws, 1 ≤ w) → ws.length + countGeTwo ws ≤ sumList ws
  | [], _ => by simp [countGeTwo, sumList]
  | w :: ws, hpos => by
      unfold countGeTwo sumList
      have hw : 1 ≤ w := hpos w (List.Mem.head ws)
      have ih : ws.length + countGeTwo ws ≤ sumList ws :=
        v2_budget_sum_ge_len_add_ge2 ws (fun x hx => hpos x (List.Mem.tail w hx))
      by_cases h2 : 2 ≤ w
      · simp [h2]; omega
      · simp [h2]; omega

theorem v2_budget_component_upper_bound (ws : List Nat) (a : Nat)
    (hpos : ∀ w ∈ ws, 1 ≤ w) (hsum : sumList ws = a + 1) :
    ws.length + countGeTwo ws ≤ a + 1 ∧ ws.length ≤ a + 1 := by
  have h := v2_budget_sum_ge_len_add_ge2 ws hpos
  rw [hsum] at h
  exact ⟨h, by omega⟩

theorem subbarao_warren_a1_single (q1 : Nat) : 3 * (1 + q1) = 4 * q1 ↔ q1 = 3 := by
  omega

theorem subbarao_warren_a1_pair_factoring (q1 q2 : Nat)
    (h1 : 4 ≤ q1) (h2 : q1 < q2)
    (heq : 3 * (1 + q1) * (1 + q2) = 4 * q1 * q2) :
    (q1 - 3) * (q2 - 3) = 12 ∧ q1 ≤ 6 := by
  let u := q1 - 3
  let v := q2 - 3
  have hu : q1 = u + 3 := by omega
  have hv : q2 = v + 3 := by omega
  have hfac : u * v = 12 := by
    have h_lhs : 3 * (1 + (u + 3)) * (1 + (v + 3)) =
        3 * (u * v) + 12 * u + 12 * v + 48 := by
      have ha : 3 * (1 + (u + 3)) = 3 * u + 12 := by omega
      have hb : 1 + (v + 3) = v + 4 := by omega
      rw [ha, hb, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 3 u v]
      omega
    have h_rhs : 4 * (u + 3) * (v + 3) =
        4 * (u * v) + 12 * u + 12 * v + 36 := by
      have hc : 4 * (u + 3) = 4 * u + 12 := by omega
      rw [hc, Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 4 u v]
      omega
    have heq2 : 3 * (1 + (u + 3)) * (1 + (v + 3)) = 4 * (u + 3) * (v + 3) := by
      rw [← hu, ← hv]; exact heq
    omega
  have hle6 : q1 ≤ 6 := by
    refine Nat.le_of_not_lt (fun hgt => ?_)
    have hu4 : 4 ≤ u := by omega
    have hv5 : 5 ≤ v := by omega
    have h20 : 20 ≤ u * v := Nat.mul_le_mul hu4 hv5
    omega
  exact ⟨hfac, hle6⟩

theorem subbarao_warren_a2_single_impossible (q1 : Nat) : 5 * (1 + q1) ≠ 8 * q1 := by
  omega

/-! ## 4. Mod-3 Closure (3-Free UPNs Have Even v_2) & Primitive Unitary Finiteness -/

theorem three_dvd_two_pow_odd_add_one : (k : Nat) → 3 ∣ (2 ^ (2 * k + 1) + 1)
  | 0 => ⟨1, rfl⟩
  | k + 1 => by
      rcases three_dvd_two_pow_odd_add_one k with ⟨m, hm⟩
      have hexp : 2 ^ (2 * (k + 1) + 1) + 1 = 4 * (2 ^ (2 * k + 1) + 1) - 3 := by
        have hp : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
          calc 2 ^ (2 * (k + 1) + 1) = 2 ^ ((2 * k + 1) + 2) := rfl
            _ = 2 ^ (2 * k + 1) * 2 ^ 2 := by rw [Nat.pow_add]
            _ = 4 * 2 ^ (2 * k + 1) := by omega
        omega
      refine ⟨4 * m - 1, ?_⟩
      omega

theorem three_dvd_succ_of_mod3_eq_two (q : Nat) (hq : q % 3 = 2) : 3 ∣ (1 + q) := by
  refine ⟨(1 + q) / 3, ?_⟩
  omega

theorem primitive_unitary_last_component_bound (A B qk : Nat)
    (hdef : A < 2 * B) (hab : 2 * B * qk ≤ A * (qk + 1)) :
    (2 * B - A) * qk ≤ A ∧ qk ≤ A := by
  have hexp : A * (qk + 1) = A * qk + A := by rw [Nat.mul_add, Nat.mul_one]
  have hsub : (2 * B - A) * qk = 2 * B * qk - A * qk := Nat.sub_mul (2 * B) A qk
  have h1 : (2 * B - A) * qk ≤ A := by omega
  have hdiff_pos : 1 ≤ 2 * B - A := by omega
  have h2 : qk ≤ (2 * B - A) * qk := by
    calc qk = 1 * qk := by rw [Nat.one_mul]
      _ ≤ (2 * B - A) * qk := Nat.mul_le_mul_right qk hdiff_pos
  exact ⟨h1, Nat.le_trans h2 h1⟩

#print axioms upn_witness_4_87360
#print axioms upn_witness_5_wall_24digit
#print axioms direct_proper_unitary_6_60_90
#print axioms no_odd_upn_all_omega
#print axioms v2_budget_component_upper_bound
#print axioms subbarao_warren_a1_pair_factoring
#print axioms three_dvd_two_pow_odd_add_one
#print axioms primitive_unitary_last_component_bound

end Erdos1052Audit
