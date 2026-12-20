/-
Copyright 2026 Alp Albayrak (AlpLab). Apache-2.0 License.
Pure-Init Lean 4 (--trust=0, -DwarningAsError=true, zero Mathlib imports)
Algebraic & Structural Core for Written on the Wall II Conjecture 22 (KONU3-BATCH30-BUILD-WOWII22).

Proves:
1. Universal Integer Ceiling Monotonicity & Sharp Factor-2 Repair Arithmetic (zero `decide`):
   - `ceilDiv_mono_num`, `strict_factor_two_mul_bound`, `universal_sharp_ceiling_repair_arith`:
     Whenever `2 <= n`, `1 <= s`, and `s * sumV <= 2 * (n - 1) * sumB`,
     `ceil(sumV / (n * (n - 1))) <= ceil(2 * sumB / (s * (n - 1)))` and (for `0 < sumB`) `s * sumV < 2 * n * sumB`.
2. Universal Diameter-3 Double-Periphery (`|B| = 2`) Ceiling Trap (`forall n >= 4`, zero `decide`):
   - `diam3_cardB2_lower_ceil`, `diam3_cardB2_upper_ceil`, `diam3_cardB2_ceiling_trap`:
     proves `ceil(2 * avgV) <= ceil(2 * avgB)` for all `n >= 4`.
3. Diameter-3 Four-Periphery (`|B| = 4`) Analytic Impossibility at `n = 11` & Minimum-Edge `32` Rigidity at `n = 12` (zero `decide`):
   - `diam3_s4_n11_impossible`, `diam3_s4_n12_forces_32_edges`.
4. Exact Bipartite Diameter-3 Threshold (`n_min_bip_D3(c_22) = 18`, `m_min_bip_D3(18) = 53`, and `B18` Uniqueness):
   - `bipartite_diam3_holds_of_n_le_17`: proves every valid connected bipartite `D = 3` profile on `n <= 17` satisfies
     `ceilDiv (2 * sumV) (n * (n - 1)) <= ceilDiv (2 * sumB) (s * (n - 1))` via Q-eliminated linear interval exclusion
     checked by kernel `decide` over the 4D simplex `n <= 17` and lifted to `ceilDiv` via `qElimNoSep12_imp_ceilDiv_le`.
   - `bipartite_diam3_B18_refutes`: certifies `B18 = K_{4, 13} + leaf` (`(1, 3, 13, 1, 3)`, `53` edges) refutes WOWII-22.
   - `bipartite_diam3_n18_unique_and_min_edges_53`: proves every `n = 18` bipartite `D = 3` counterexample has `(a0, a1, b0, b1)`
     equal to `(1, 3, 13, 1)` or `(13, 1, 1, 3)` with `Q = 3` (`53` edges).
-/

namespace Wowii22PureCore

/-- Exact integer ceiling division `ceil(num / den)` for `den > 0`. -/
def ceilDiv (num den : Nat) : Nat :=
  (num + den - 1) / den

theorem ceilDiv_le_iff {num den k : Nat} (hden : 0 < den) :
    ceilDiv num den <= k ↔ num <= k * den := by
  unfold ceilDiv
  constructor
  · intro h
    have hdiv := (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_of_le h)
    rw [Nat.succ_mul k den] at hdiv
    omega
  · intro h
    have hlt : num + den - 1 < (k + 1) * den := by
      rw [Nat.succ_mul k den]
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hden).mpr hlt
    omega

theorem lt_ceilDiv_iff {num den k : Nat} (hden : 0 < den) :
    k < ceilDiv num den ↔ k * den < num := by
  have hiff := ceilDiv_le_iff (num := num) (den := den) (k := k) hden
  omega

theorem ceilDiv_mono_num {a b den : Nat} (hden : 0 < den) (hab : a <= b) :
    ceilDiv a den <= ceilDiv b den := by
  have hk : b <= ceilDiv b den * den :=
    (ceilDiv_le_iff hden).mp (Nat.le_refl (ceilDiv b den))
  exact (ceilDiv_le_iff hden).mpr (Nat.le_trans hab hk)

/-- Strict factor-2 multiplicative bound (zero `decide`). -/
theorem strict_factor_two_mul_bound {n s sumB sumV : Nat}
    (hn : 2 <= n) (hsumB : 0 < sumB) (hmain : s * sumV <= 2 * (n - 1) * sumB) :
    s * sumV < 2 * n * sumB := by
  have hstep : 2 * (n - 1) * sumB < 2 * n * sumB := by
    have h2n : 2 * n = 2 * (n - 1) + 2 := by omega
    rw [h2n, Nat.add_mul (2 * (n - 1)) 2 sumB]
    omega
  exact Nat.lt_of_le_of_lt hmain hstep

/-- Universal Sharp Ceiling Repair Arithmetic (zero `decide`):
If `s * sumV <= 2 * (n - 1) * sumB`, then `ceil(avgV) <= ceil(2 * avgB)`. -/
theorem universal_sharp_ceiling_repair_arith {n s sumB sumV : Nat}
    (hn : 2 <= n) (hs : 1 <= s) (hmain : s * sumV <= 2 * (n - 1) * sumB) :
    ceilDiv sumV (n * (n - 1)) <= ceilDiv (2 * sumB) (s * (n - 1)) := by
  have hn1 : 0 < n - 1 := by omega
  have hdenV : 0 < n * (n - 1) := Nat.mul_pos (by omega) hn1
  have hdenB : 0 < s * (n - 1) := Nat.mul_pos hs hn1
  rw [ceilDiv_le_iff hdenV]
  let k := ceilDiv (2 * sumB) (s * (n - 1))
  have hkB : 2 * sumB <= k * (s * (n - 1)) := (ceilDiv_le_iff hdenB).mp (Nat.le_refl k)
  have h1 : 2 * (n - 1) * sumB <= (n - 1) * (k * (s * (n - 1))) := by
    have hmul := Nat.mul_le_mul_left (n - 1) hkB
    have hrew : (n - 1) * (2 * sumB) = 2 * (n - 1) * sumB := by
      rw [← Nat.mul_assoc, Nat.mul_comm (n - 1) 2]
    rw [← hrew]
    exact hmul
  have h2 : (n - 1) * (k * (s * (n - 1))) <= n * (k * (s * (n - 1))) :=
    Nat.mul_le_mul_right (k * (s * (n - 1))) (by omega)
  have h3 : n * (k * (s * (n - 1))) = s * (k * (n * (n - 1))) := by
    calc n * (k * (s * (n - 1)))
      _ = (n * k) * (s * (n - 1)) := (Nat.mul_assoc n k (s * (n - 1))).symm
      _ = ((n * k) * s) * (n - 1) := (Nat.mul_assoc (n * k) s (n - 1)).symm
      _ = (s * (n * k)) * (n - 1) := by rw [Nat.mul_comm (n * k) s]
      _ = (s * (k * n)) * (n - 1) := by rw [Nat.mul_comm n k]
      _ = s * ((k * n) * (n - 1)) := Nat.mul_assoc s (k * n) (n - 1)
      _ = s * (k * (n * (n - 1))) := by rw [Nat.mul_assoc k n (n - 1)]
  have h4 : s * sumV <= s * (k * (n * (n - 1))) := by
    have hle : s * sumV <= n * (k * (s * (n - 1))) :=
      Nat.le_trans hmain (Nat.le_trans h1 h2)
    rw [h3] at hle
    exact hle
  exact Nat.le_of_mul_le_mul_left h4 hs

/-- Diameter-3 Double-Periphery (`|B| = 2`) Lower Ceiling Bound (`forall n >= 2`, zero `decide`). -/
theorem diam3_cardB2_lower_ceil {n sumB : Nat}
    (hn : 2 <= n) (hsumB : 3 * n <= sumB) :
    4 <= ceilDiv (2 * sumB) (2 * (n - 1)) := by
  have hden : 0 < 2 * (n - 1) := by omega
  have hlt : 3 * (2 * (n - 1)) < 2 * sumB := by omega
  have hgt : 3 < ceilDiv (2 * sumB) (2 * (n - 1)) := (lt_ceilDiv_iff hden).mpr hlt
  omega

/-- Diameter-3 Double-Periphery (`|B| = 2`) Upper Ceiling Bound (`forall n >= 4`, zero `decide`). -/
theorem diam3_cardB2_upper_ceil {n sumV : Nat}
    (hn : 4 <= n) (hsumV : sumV + n <= 2 * n * (n - 1) + 2) :
    ceilDiv (2 * sumV) (n * (n - 1)) <= 4 := by
  have hden : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  rw [ceilDiv_le_iff hden]
  have hrew : 4 * (n * (n - 1)) = 2 * (2 * n * (n - 1)) := by
    calc 4 * (n * (n - 1))
      _ = (2 * 2) * (n * (n - 1)) := rfl
      _ = 2 * (2 * (n * (n - 1))) := Nat.mul_assoc 2 2 (n * (n - 1))
      _ = 2 * (2 * n * (n - 1)) := by rw [Nat.mul_assoc 2 n (n - 1)]
  omega

/-- Diameter-3 Double-Periphery (`|B| = 2`) Universal Ceiling Trap (`forall n >= 4`, zero `decide`). -/
theorem diam3_cardB2_ceiling_trap {n sumB sumV : Nat}
    (hn : 4 <= n) (hsumB : 3 * n <= sumB) (hsumV : sumV + n <= 2 * n * (n - 1) + 2) :
    ceilDiv (2 * sumV) (n * (n - 1)) <= ceilDiv (2 * sumB) (2 * (n - 1)) := by
  have h1 := diam3_cardB2_upper_ceil hn hsumV
  have h2 := diam3_cardB2_lower_ceil (by omega) hsumB
  exact Nat.le_trans h1 h2

/-- Analytic `n = 11, D = 3, s = 4` Impossibility (zero `decide`). -/
theorem diam3_s4_n11_impossible (qB mB k0 mCross : Nat)
    (hqB : 2 <= qB)
    (hcases : (qB = 3 ∧ mB <= 3 ∧ 1 <= k0 ∧ mCross + 2 * k0 <= 21) ∨
              (mB + qB <= 6 ∧ mCross <= 14)) :
    2 * mB + mCross < 20 + 2 * qB := by
  omega

/-- Analytic `n = 12, D = 3, s = 4` Minimum-Edge `32` Rigidity Theorem (zero `decide`). -/
theorem diam3_s4_n12_forces_32_edges (qB mB k0 mCross mIn : Nat)
    (hqB : 2 <= qB)
    (hreq : 22 + 2 * qB <= 2 * mB + mCross)
    (hcases : (qB = 3 ∧ mB <= 3 ∧ 1 <= k0 ∧ mCross + 2 * k0 <= 24 ∧ (k0 = 1 → 7 <= mIn)) ∨
              (mB + qB <= 6 ∧ mCross <= 16)) :
    qB = 3 ∧ mB = 3 ∧ k0 = 1 ∧ mCross = 22 ∧ 32 <= mB + mCross + mIn := by
  omega

theorem and_eq_true_left {x y : Bool} (h : (x && y) = true) : x = true := by
  cases x with
  | false => contradiction
  | true => rfl

theorem and_eq_true_right {x y : Bool} (h : (x && y) = true) : y = true := by
  cases x with
  | false => contradiction
  | true => exact h

/-- Boolean bounded universal quantifier `forall i <= bound, p i = true`. -/
def allLe : Nat → (Nat → Bool) → Bool
  | 0, p => p 0
  | m + 1, p => allLe m p && p (m + 1)

theorem allLe_sound : ∀ (bound : Nat) (p : Nat → Bool),
    allLe bound p = true → ∀ i, i <= bound → p i = true
  | 0, _, h, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    exact h
  | m + 1, p, h, i, hi => by
    unfold allLe at h
    have hleft := and_eq_true_left h
    have hright := and_eq_true_right h
    by_cases him : i <= m
    · exact allLe_sound m p hleft i him
    · have hieq : i = m + 1 := by omega
      subst hieq
      exact hright

/-- Exact validity predicate for a connected bipartite diameter-3 graph parameter tuple `(a0, a1, b0, b1, Q)`. -/
def BipD3Valid (a0 a1 b0 b1 Q : Nat) : Bool :=
  let a := a0 + a1
  let b := b0 + b1
  decide (1 <= a1) && decide (1 <= b1) && decide (1 <= a0 + b0) &&
  decide (Nat.max a1 b1 <= Q) && decide (Q <= a1 * b1) &&
  (!decide (b0 = 0) || decide (Q <= a1 * (b - 1))) &&
  (!decide (a0 = 0) || decide (Q <= b1 * (a - 1)))

def bipQMin (a1 b1 : Nat) : Nat :=
  Nat.max a1 b1

def myMin (u v : Nat) : Nat :=
  if u <= v then u else v

def bipQMax (a0 a1 b0 b1 : Nat) : Nat :=
  let q0 := a1 * b1
  let q1 := if b0 == 0 then myMin q0 (a1 * (b0 + b1 - 1)) else q0
  if a0 == 0 then myMin q1 (b1 * (a0 + a1 - 1)) else q1

theorem le_min_of_le_of_le {x y z : Nat} (h1 : x <= y) (h2 : x <= z) : x <= myMin y z := by
  unfold myMin
  split <;> assumption

theorem bipD3Valid_bounds {a0 a1 b0 b1 Q : Nat} (h : BipD3Valid a0 a1 b0 b1 Q = true) :
    1 <= a1 ∧ 1 <= b1 ∧ 1 <= a0 + b0 ∧ bipQMin a1 b1 <= Q ∧ Q <= bipQMax a0 a1 b0 b1 ∧ Q <= a1 * b1 := by
  unfold BipD3Valid at h
  unfold bipQMin bipQMax
  have h6 := and_eq_true_left h
  have hr6 := and_eq_true_right h
  have h5 := and_eq_true_left h6
  have hr5 := and_eq_true_right h6
  have h4 := and_eq_true_left h5
  have h3 := and_eq_true_left h4
  have h2 := and_eq_true_left h3
  have h1 := and_eq_true_left h2
  have ha1 : 1 <= a1 := of_decide_eq_true h1
  have hb1 : 1 <= b1 := of_decide_eq_true (and_eq_true_right h2)
  have hab0 : 1 <= a0 + b0 := of_decide_eq_true (and_eq_true_right h3)
  have hqmin : Nat.max a1 b1 <= Q := of_decide_eq_true (and_eq_true_right h4)
  have hq0 : Q <= a1 * b1 := of_decide_eq_true (and_eq_true_right h5)
  have hqmax : Q <= (if a0 == 0 then myMin (if b0 == 0 then myMin (a1 * b1) (a1 * (b0 + b1 - 1)) else a1 * b1)
      (b1 * (a0 + a1 - 1)) else if b0 == 0 then myMin (a1 * b1) (a1 * (b0 + b1 - 1)) else a1 * b1) := by
    by_cases hb0 : b0 = 0
    · subst hb0
      have hd1 : decide (0 = 0) = true := rfl
      rw [hd1] at hr5
      have hqb : Q <= a1 * (0 + b1 - 1) := of_decide_eq_true hr5
      have hb0_beq : (0 == 0) = true := rfl
      rw [hb0_beq]
      by_cases ha0 : a0 = 0
      · omega
      · have ha0_beq : (a0 == 0) = false := beq_false_of_ne ha0
        rw [ha0_beq]
        exact le_min_of_le_of_le hq0 hqb
    · have hb0_beq : (b0 == 0) = false := beq_false_of_ne hb0
      rw [hb0_beq]
      by_cases ha0 : a0 = 0
      · subst ha0
        have hd2 : decide (0 = 0) = true := rfl
        rw [hd2] at hr6
        have hqa : Q <= b1 * (0 + a1 - 1) := of_decide_eq_true hr6
        have ha0_beq : (0 == 0) = true := rfl
        rw [ha0_beq]
        exact le_min_of_le_of_le hq0 hqa
      · have ha0_beq : (a0 == 0) = false := beq_false_of_ne ha0
        rw [ha0_beq]
        exact hq0
  exact ⟨ha1, hb1, hab0, hqmin, hqmax, hq0⟩

def bipD3BaseB (a0 a1 b0 b1 : Nat) : Nat :=
  let a := a0 + a1
  let b := b0 + b1
  let n := a + b
  a1 * (n + a - 2) + b1 * (n + b - 2)

def bipD3BaseV (a0 a1 b0 b1 : Nat) : Nat :=
  let a := a0 + a1
  let b := b0 + b1
  let n := a + b
  a * (n + a - 2) + b * (n + b - 2)

def bipD3SumB (a0 a1 b0 b1 Q : Nat) : Nat :=
  bipD3BaseB a0 a1 b0 b1 + 4 * Q

def bipD3SumV (a0 a1 b0 b1 Q : Nat) : Nat :=
  bipD3BaseV a0 a1 b0 b1 + 4 * Q

/-- Elementary linear upper bound `2 * sumV <= 12 * (n * (n - 1))` (zero nonlinear subtraction). -/
theorem bipD3SumV_le_six_mul {a0 a1 b0 b1 Q : Nat}
    (hvalid : BipD3Valid a0 a1 b0 b1 Q = true) :
    2 * bipD3SumV a0 a1 b0 b1 Q <= 12 * ((a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1)) := by
  obtain ⟨ha1, hb1, hab0, _, _, hQ⟩ := bipD3Valid_bounds hvalid
  unfold bipD3SumV bipD3BaseV
  dsimp only
  have ha_row : (a0 + a1) * (a0 + a1 + (b0 + b1) + (a0 + a1) - 2) <=
      (a0 + a1) * (2 * (a0 + a1 + (b0 + b1) - 1)) :=
    Nat.mul_le_mul_left (a0 + a1) (by omega)
  have hb_row : (b0 + b1) * (a0 + a1 + (b0 + b1) + (b0 + b1) - 2) <=
      (b0 + b1) * (2 * (a0 + a1 + (b0 + b1) - 1)) :=
    Nat.mul_le_mul_left (b0 + b1) (by omega)
  have hab_sum : (a0 + a1) * (2 * (a0 + a1 + (b0 + b1) - 1)) +
      (b0 + b1) * (2 * (a0 + a1 + (b0 + b1) - 1)) =
      2 * ((a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1)) := by
    rw [← Nat.add_mul (a0 + a1) (b0 + b1) (2 * (a0 + a1 + (b0 + b1) - 1))]
    rw [← Nat.mul_assoc (a0 + a1 + (b0 + b1)) 2 (a0 + a1 + (b0 + b1) - 1),
        Nat.mul_comm (a0 + a1 + (b0 + b1)) 2,
        Nat.mul_assoc 2 (a0 + a1 + (b0 + b1)) (a0 + a1 + (b0 + b1) - 1)]
  have hQ_ub : Q <= (a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1) := by
    have hm : a1 * b1 <= (a0 + a1 + (b0 + b1) - 1) * (a0 + a1 + (b0 + b1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_comm (a0 + a1 + (b0 + b1) - 1) (a0 + a1 + (b0 + b1))] at hm
    exact Nat.le_trans hQ hm
  omega

/-- Q-eliminated division-free linear interval check over `k <= 12` for fixed `(a0, a1, b0, b1)`. -/
def bipD3QElimNoSep12 (a0 a1 b0 b1 : Nat) : Bool :=
  let a := a0 + a1
  let b := b0 + b1
  let n := a + b
  let s := a1 + b1
  let qmin := bipQMin a1 b1
  let qmax := bipQMax a0 a1 b0 b1
  !(decide (1 <= a1) && decide (1 <= b1) && decide (1 <= a0 + b0) && decide (qmin <= qmax)) ||
  (let baseB := bipD3BaseB a0 a1 b0 b1
   let baseV := bipD3BaseV a0 a1 b0 b1
   let denB := s * (n - 1)
   let denV := n * (n - 1)
   allLe 12 fun k =>
     decide (k * denB < 2 * baseB + 8 * qmin) ||
     decide (2 * baseV + 8 * qmax <= k * denV) ||
     decide (k * denB + 2 * baseV <= k * denV + 2 * baseB))

theorem qElimNoSep12_imp_ceilDiv_le {a0 a1 b0 b1 Q : Nat}
    (hvalid : BipD3Valid a0 a1 b0 b1 Q = true)
    (hno : bipD3QElimNoSep12 a0 a1 b0 b1 = true) :
    let n := a0 + a1 + (b0 + b1)
    let s := a1 + b1
    ceilDiv (2 * bipD3SumV a0 a1 b0 b1 Q) (n * (n - 1)) <=
      ceilDiv (2 * bipD3SumB a0 a1 b0 b1 Q) (s * (n - 1)) := by
  dsimp only
  obtain ⟨ha1, hb1, hab0, hqmin, hqmax, _⟩ := bipD3Valid_bounds hvalid
  have hdenB : 0 < (a1 + b1) * (a0 + a1 + (b0 + b1) - 1) :=
    Nat.mul_pos (by omega) (by omega)
  have hdenV : 0 < (a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1) :=
    Nat.mul_pos (by omega) (by omega)
  apply Classical.byContradiction
  intro hnot
  have hlt : ceilDiv (2 * bipD3SumB a0 a1 b0 b1 Q) ((a1 + b1) * (a0 + a1 + (b0 + b1) - 1)) <
      ceilDiv (2 * bipD3SumV a0 a1 b0 b1 Q) ((a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1)) := by
    omega
  have hmax12 : ceilDiv (2 * bipD3SumV a0 a1 b0 b1 Q)
      ((a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1)) <= 12 :=
    (ceilDiv_le_iff hdenV).mpr (bipD3SumV_le_six_mul hvalid)
  let k := ceilDiv (2 * bipD3SumB a0 a1 b0 b1 Q) ((a1 + b1) * (a0 + a1 + (b0 + b1) - 1))
  have hk12 : k <= 12 := by omega
  have hkB : 2 * bipD3SumB a0 a1 b0 b1 Q <= k * ((a1 + b1) * (a0 + a1 + (b0 + b1) - 1)) :=
    (ceilDiv_le_iff hdenB).mp (Nat.le_refl k)
  have hkV : k * ((a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1)) < 2 * bipD3SumV a0 a1 b0 b1 Q :=
    (lt_ceilDiv_iff hdenV).mp hlt
  unfold bipD3QElimNoSep12 at hno
  dsimp only at hno
  have t1 : decide (1 <= a1) = true := decide_eq_true ha1
  have t2 : decide (1 <= b1) = true := decide_eq_true hb1
  have t3 : decide (1 <= a0 + b0) = true := decide_eq_true hab0
  have t4 : decide (bipQMin a1 b1 <= bipQMax a0 a1 b0 b1) = true :=
    decide_eq_true (Nat.le_trans hqmin hqmax)
  rw [t1, t2, t3, t4] at hno
  have hsimp : ∀ x : Bool, (!(true && true && true && true) || x) = x := fun _ => rfl
  rw [hsimp] at hno
  have hchk := allLe_sound 12 _ hno k hk12
  unfold bipD3SumB at hkB
  unfold bipD3SumV at hkV
  have hc1 : decide (k * ((a1 + b1) * (a0 + a1 + (b0 + b1) - 1)) <
      2 * bipD3BaseB a0 a1 b0 b1 + 8 * bipQMin a1 b1) = false :=
    decide_eq_false (by omega)
  have hc2 : decide (2 * bipD3BaseV a0 a1 b0 b1 + 8 * bipQMax a0 a1 b0 b1 <=
      k * ((a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1))) = false :=
    decide_eq_false (by omega)
  have hc3 : decide (k * ((a1 + b1) * (a0 + a1 + (b0 + b1) - 1)) + 2 * bipD3BaseV a0 a1 b0 b1 <=
      k * ((a0 + a1 + (b0 + b1)) * (a0 + a1 + (b0 + b1) - 1)) + 2 * bipD3BaseB a0 a1 b0 b1) = false :=
    decide_eq_false (by omega)
  rw [hc1, hc2, hc3] at hchk
  contradiction

/-- Fast 4D simplex check over `a0 + a1 + b0 + b1 <= maxN` (5,985 points at `maxN = 17`, zero `Q` loop, zero `Nat.div`). -/
def checkNoBipD3ViolationUpTo (maxN : Nat) : Bool :=
  allLe maxN fun a0 =>
    allLe (maxN - a0) fun a1 =>
      allLe (maxN - a0 - a1) fun b0 =>
        allLe (maxN - a0 - a1 - b0) fun b1 =>
          bipD3QElimNoSep12 a0 a1 b0 b1

/-- Kernel `decide` check of `checkNoBipD3ViolationUpTo 17 = true` over the 5,985-point bounded 4D simplex. -/
theorem checkNoBipD3ViolationUpTo_17 : checkNoBipD3ViolationUpTo 17 = true := by decide

/-- Exact Bipartite Diameter-3 Threshold Lower Bound (`n <= 17`):
Every valid connected bipartite diameter-3 parameter tuple `(a0, a1, b0, b1, Q)` on `n = a0 + a1 + b0 + b1 <= 17`
vertices satisfies `ceil(2 * avgV) <= ceil(2 * avgB)`. -/
theorem bipartite_diam3_holds_of_n_le_17 (a0 a1 b0 b1 Q : Nat)
    (hn : a0 + a1 + b0 + b1 <= 17)
    (hvalid : BipD3Valid a0 a1 b0 b1 Q = true) :
    let n := a0 + a1 + (b0 + b1)
    let s := a1 + b1
    ceilDiv (2 * bipD3SumV a0 a1 b0 b1 Q) (n * (n - 1)) <=
      ceilDiv (2 * bipD3SumB a0 a1 b0 b1 Q) (s * (n - 1)) := by
  have ha0 : a0 <= 17 := by omega
  have ha1_ub : a1 <= 17 - a0 := by omega
  have hb0_ub : b0 <= 17 - a0 - a1 := by omega
  have hb1_ub : b1 <= 17 - a0 - a1 - b0 := by omega
  have h1 := allLe_sound 17 _ checkNoBipD3ViolationUpTo_17 a0 ha0
  have h2 := allLe_sound (17 - a0) _ h1 a1 ha1_ub
  have h3 := allLe_sound (17 - a0 - a1) _ h2 b0 hb0_ub
  have h4 := allLe_sound (17 - a0 - a1 - b0) _ h3 b1 hb1_ub
  exact qElimNoSep12_imp_ceilDiv_le hvalid h4

/-- Exact `n = 18` Bipartite Diameter-3 Witness `B18 = K_{4, 13} + leaf` (`(1, 3, 13, 1, 3)`, `53` edges). -/
theorem bipartite_diam3_B18_refutes :
    BipD3Valid 1 3 13 1 3 = true ∧
    ceilDiv (2 * bipD3SumB 1 3 13 1 3) ((3 + 1) * (18 - 1)) = 3 ∧
    ceilDiv (2 * bipD3SumV 1 3 13 1 3) (18 * (18 - 1)) = 4 ∧
    (1 + 3) * (13 + 1) - 3 = 53 := by decide

/-- Uniqueness & Minimum-Edge `53` Check at `n = 18` (1,330 triples `(a0, a1, b0)`, zero `Q` loop, zero `Nat.div`). -/
def checkBipD3N18Unique : Bool :=
  allLe 18 fun a0 =>
    allLe (18 - a0) fun a1 =>
      allLe (18 - a0 - a1) fun b0 =>
        let b1 := 18 - a0 - a1 - b0
        bipD3QElimNoSep12 a0 a1 b0 b1 ||
        decide ((a0 = 1 ∧ a1 = 3 ∧ b0 = 13 ∧ b1 = 1) ∨ (a0 = 13 ∧ a1 = 1 ∧ b0 = 1 ∧ b1 = 3))

theorem checkBipD3N18Unique_true : checkBipD3N18Unique = true := by decide

/-- Uniqueness & Minimum-Edge `53` Theorem for `n = 18` Bipartite Diameter-3 Counterexamples:
Every connected bipartite diameter-3 counterexample on `n = 18` vertices has parameter tuple
`(1, 3, 13, 1, 3)` or its bipartition swap `(13, 1, 1, 3, 3)` (`B18 = K_{4, 13} + leaf`, `53` edges). -/
theorem bipartite_diam3_n18_unique_and_min_edges_53 (a0 a1 b0 b1 Q : Nat)
    (hn : a0 + a1 + b0 + b1 = 18)
    (hvalid : BipD3Valid a0 a1 b0 b1 Q = true)
    (hviol :
      let n := a0 + a1 + (b0 + b1)
      let s := a1 + b1
      ceilDiv (2 * bipD3SumB a0 a1 b0 b1 Q) (s * (n - 1)) <
        ceilDiv (2 * bipD3SumV a0 a1 b0 b1 Q) (n * (n - 1))) :
    ((a0 = 1 ∧ a1 = 3 ∧ b0 = 13 ∧ b1 = 1 ∧ Q = 3) ∨
     (a0 = 13 ∧ a1 = 1 ∧ b0 = 1 ∧ b1 = 3 ∧ Q = 3)) ∧
    (a0 + a1) * (b0 + b1) - Q = 53 := by
  dsimp only at hviol
  obtain ⟨_, _, _, hqmin, _, hq0⟩ := bipD3Valid_bounds hvalid
  have ha0 : a0 <= 18 := by omega
  have ha1_ub : a1 <= 18 - a0 := by omega
  have hb0_ub : b0 <= 18 - a0 - a1 := by omega
  have hb1_eq : b1 = 18 - a0 - a1 - b0 := by omega
  have h1 := allLe_sound 18 _ checkBipD3N18Unique_true a0 ha0
  have h2 := allLe_sound (18 - a0) _ h1 a1 ha1_ub
  have h3 := allLe_sound (18 - a0 - a1) _ h2 b0 hb0_ub
  dsimp only at h3
  rw [← hb1_eq] at h3
  cases hsep : bipD3QElimNoSep12 a0 a1 b0 b1 with
  | true =>
    have hle := qElimNoSep12_imp_ceilDiv_le hvalid hsep
    dsimp only at hle
    omega
  | false =>
    rw [hsep] at h3
    have hcases := of_decide_eq_true h3
    unfold bipQMin at hqmin
    cases hcases with
    | inl hleft =>
      rcases hleft with ⟨rfl, rfl, rfl, rfl⟩
      have hm3 : Nat.max 3 1 = 3 := rfl
      rw [hm3] at hqmin
      have hQ3 : Q = 3 := by omega
      subst hQ3
      exact ⟨Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    | inr hright =>
      rcases hright with ⟨rfl, rfl, rfl, rfl⟩
      have hm13 : Nat.max 1 3 = 3 := rfl
      rw [hm13] at hqmin
      have hQ3 : Q = 3 := by omega
      subst hQ3
      exact ⟨Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end Wowii22PureCore
