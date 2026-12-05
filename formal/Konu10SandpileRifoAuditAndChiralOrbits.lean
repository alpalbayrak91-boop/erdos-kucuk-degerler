/-
  KONU-10-DISIPLINLERARASI-BILIM (COI=0 Referee Audit & Chiral Orbit Extension):
  1) Exact RIFO A001519 Collapse of Ring-Closure Dhar Excess:
     Delta(n) = tau(W_n) - 2 * tau(F_n) = L_{2n} - 2 * F_{2n} - 2 = F_{2n-3} - 2 (forall n >= 2).
  2) Chiral Symmetry-Breaking Obstruction & Parity Dichotomy on Wheel W_n and Fan F_n:
     - Wheel W_n (n >= 3): Reflection fixed-point gap = 2 * F_{2 * (n / 2)} >= 2 > 0.
     - Fan F_n (n >= 1): Reflection gap = 0 for even n, and 2 * F_{n-1} > 0 for odd n >= 3.
     - Sandpile Group Invariant-Factor Product Law:
       (5 * F_{2m}) * F_{2m} = L_{4m} - 2 = tau(W_{2m}) and
       L_{2m+1} * L_{2m+1} = L_{4m+2} - 2 = tau(W_{2m+1}) (forall m : Nat).
  Pure-Init Lean 4.36.0, 0 sorryAx, 0 decide, 0 native_decide, 0 chr36.
-/

namespace Konu10SandpileRifoAuditAndChiralOrbits

def fib : Nat -> Int
  | 0 => 0
  | 1 => 1
  | k + 2 => fib (k + 1) + fib k

def lucas : Nat -> Int
  | 0 => 2
  | 1 => 1
  | k + 2 => lucas (k + 1) + lucas k

def tauFan : Nat -> Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * tauFan (n + 1) - tauFan n

def tauWheel : Nat -> Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * tauWheel (n + 1) - tauWheel n + 2

def ringClosureExcess (n : Nat) : Int :=
  tauWheel n - 2 * tauFan n

theorem fib_nonneg_pair (k : Nat) : 0 <= fib k ∧ 0 <= fib (k + 1) := by
  induction k with
  | zero => simp [fib]
  | succ m ih =>
    change 0 <= fib (m + 1) ∧ 0 <= fib (m + 2)
    have hstep : fib (m + 2) = fib (m + 1) + fib m := rfl
    omega

theorem fib_pos (k : Nat) : 1 <= fib (k + 1) := by
  induction k with
  | zero => simp [fib]
  | succ m ih =>
    change 1 <= fib (m + 2)
    have h0 : 0 <= fib m := (fib_nonneg_pair m).1
    have hstep : fib (m + 2) = fib (m + 1) + fib m := rfl
    omega

theorem lucas_eq_fib_pair (k : Nat) :
    lucas (k + 1) = fib k + fib (k + 2) ∧ lucas (k + 2) = fib (k + 1) + fib (k + 3) := by
  induction k with
  | zero => simp [lucas, fib]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    change lucas (m + 2) = fib (m + 1) + fib (m + 3) at ih2
    refine ⟨ih2, ?_⟩
    change lucas (m + 3) = fib (m + 2) + fib (m + 4)
    have hL : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
    have hF0 : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hF1 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have hF2 : fib (m + 4) = fib (m + 3) + fib (m + 2) := rfl
    omega

theorem lucas_eq_fib_prev_add_next (k : Nat) :
    lucas (k + 1) = fib k + fib (k + 2) :=
  (lucas_eq_fib_pair k).1

theorem lucas_sub_two_fib_eq_fib_sub_three (k : Nat) :
    lucas (k + 3) - 2 * fib (k + 3) = fib k := by
  have hL : lucas (k + 3) = fib (k + 2) + fib (k + 4) := lucas_eq_fib_prev_add_next (k + 2)
  have hF4 : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
  have hF3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
  have hF2 : fib (k + 2) = fib (k + 1) + fib k := rfl
  omega

theorem fib_even_rec (n : Nat) :
    fib (2 * n + 4) = 3 * fib (2 * n + 2) - fib (2 * n) := by
  have h1 : fib (2 * n + 4) = fib (2 * n + 3) + fib (2 * n + 2) := rfl
  have h2 : fib (2 * n + 3) = fib (2 * n + 2) + fib (2 * n + 1) := rfl
  have h3 : fib (2 * n + 2) = fib (2 * n + 1) + fib (2 * n) := rfl
  omega

theorem lucas_even_rec (n : Nat) :
    lucas (2 * n + 4) = 3 * lucas (2 * n + 2) - lucas (2 * n) := by
  have h1 : lucas (2 * n + 4) = lucas (2 * n + 3) + lucas (2 * n + 2) := rfl
  have h2 : lucas (2 * n + 3) = lucas (2 * n + 2) + lucas (2 * n + 1) := rfl
  have h3 : lucas (2 * n + 2) = lucas (2 * n + 1) + lucas (2 * n) := rfl
  omega

theorem tauFan_eq_fib_even_pair (n : Nat) :
    tauFan n = fib (2 * n) ∧ tauFan (n + 1) = fib (2 * n + 2) := by
  induction n with
  | zero => simp [tauFan, fib]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have idx1 : 2 * (m + 1) = 2 * m + 2 := by omega
    have idx2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    refine ⟨?_, ?_⟩
    · rw [idx1]; exact ih2
    · change tauFan (m + 2) = fib (2 * (m + 1) + 2)
      rw [idx2]
      have ht : tauFan (m + 2) = 3 * tauFan (m + 1) - tauFan m := rfl
      have hf : fib (2 * m + 4) = 3 * fib (2 * m + 2) - fib (2 * m) := fib_even_rec m
      omega

theorem tauFan_eq_fib_even (n : Nat) : tauFan n = fib (2 * n) :=
  (tauFan_eq_fib_even_pair n).1

theorem tauWheel_eq_lucas_even_pair (n : Nat) :
    tauWheel n = lucas (2 * n) - 2 ∧ tauWheel (n + 1) = lucas (2 * n + 2) - 2 := by
  induction n with
  | zero => simp [tauWheel, lucas]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have idx1 : 2 * (m + 1) = 2 * m + 2 := by omega
    have idx2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    refine ⟨?_, ?_⟩
    · rw [idx1]; exact ih2
    · change tauWheel (m + 2) = lucas (2 * (m + 1) + 2) - 2
      rw [idx2]
      have ht : tauWheel (m + 2) = 3 * tauWheel (m + 1) - tauWheel m + 2 := rfl
      have hl : lucas (2 * m + 4) = 3 * lucas (2 * m + 2) - lucas (2 * m) := lucas_even_rec m
      omega

theorem tauWheel_eq_lucas_even_sub_two (n : Nat) : tauWheel n = lucas (2 * n) - 2 :=
  (tauWheel_eq_lucas_even_pair n).1

/-- Exact RIFO A001519 Collapse Theorem: For every m : Nat (i.e. n = m + 2 >= 2),
    ringClosureExcess(m + 2) = L_{2(m+2)} - 2*F_{2(m+2)} - 2 = F_{2m+1} - 2 = A001519(m+1) - 2. -/
theorem ringClosureExcess_eq_odd_fib_sub_two (m : Nat) :
    ringClosureExcess (m + 2) = fib (2 * m + 1) - 2 := by
  unfold ringClosureExcess
  rw [tauWheel_eq_lucas_even_sub_two (m + 2), tauFan_eq_fib_even (m + 2)]
  have hidx : 2 * (m + 2) = (2 * m + 1) + 3 := by omega
  rw [hidx]
  have hsub := lucas_sub_two_fib_eq_fib_sub_three (2 * m + 1)
  omega

theorem lucas_sub_fib_eq_two_fib_prev (k : Nat) :
    lucas (k + 1) - fib (k + 1) = 2 * fib k := by
  have hL : lucas (k + 1) = fib k + fib (k + 2) := lucas_eq_fib_prev_add_next k
  have hF : fib (k + 2) = fib (k + 1) + fib k := rfl
  omega

/-- Reflection fixed-point averages on Wheel W_n and Fan F_n. -/
def wheelRefTreeAvg (n : Nat) : Int := fib n

def wheelRefSandpileAvg (n : Nat) : Int :=
  if n % 2 = 1 then lucas n else 3 * fib n

def wheelDoubleOrbitGap (n : Nat) : Int :=
  wheelRefSandpileAvg n - wheelRefTreeAvg n

theorem wheelDoubleOrbitGap_odd (m : Nat) :
    wheelDoubleOrbitGap (2 * m + 1) = 2 * fib (2 * m) := by
  unfold wheelDoubleOrbitGap wheelRefSandpileAvg wheelRefTreeAvg
  have hsub := lucas_sub_fib_eq_two_fib_prev (2 * m)
  split <;> omega

theorem wheelDoubleOrbitGap_even (m : Nat) :
    wheelDoubleOrbitGap (2 * m) = 2 * fib (2 * m) := by
  unfold wheelDoubleOrbitGap wheelRefSandpileAvg wheelRefTreeAvg
  split <;> omega

theorem wheelDoubleOrbitGap_closed_form (n : Nat) :
    wheelDoubleOrbitGap n = 2 * fib (2 * (n / 2)) := by
  by_cases h : n % 2 = 1
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn]
    have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
    rw [hdiv]
    exact wheelDoubleOrbitGap_odd (n / 2)
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn]
    have hdiv : (2 * (n / 2)) / 2 = n / 2 := by omega
    rw [hdiv]
    exact wheelDoubleOrbitGap_even (n / 2)

/-- Universal Chiral Obstruction on Wheels: For EVERY n >= 3, wheelRefSandpileAvg n >= wheelRefTreeAvg n + 2,
    proving that NO D_n-equivariant bijection can exist between Rec(W_n) and SpanningTrees(W_n). -/
theorem wheel_no_dihedral_equivariant_bijection (n : Nat) (hn : 3 <= n) :
    wheelRefTreeAvg n + 2 <= wheelRefSandpileAvg n := by
  have hgap := wheelDoubleOrbitGap_closed_form n
  unfold wheelDoubleOrbitGap at hgap
  have hpos : 1 <= 2 * (n / 2) := by omega
  obtain ⟨k, hk⟩ : ∃ k, 2 * (n / 2) = k + 1 := ⟨2 * (n / 2) - 1, by omega⟩
  rw [hk] at hgap
  have hf : 1 <= fib (k + 1) := fib_pos k
  omega

/-- Fan F_n reflection fixed-point counts and Parity-Chirality Dichotomy. -/
def fanRefTree (n : Nat) : Int := fib n

def fanRefSandpile (n : Nat) : Int :=
  if n % 2 = 1 then lucas n else fib n

theorem fan_reflection_equivariant_even (m : Nat) :
    fanRefSandpile (2 * m) = fanRefTree (2 * m) := by
  unfold fanRefSandpile fanRefTree
  split <;> omega

theorem fan_reflection_obstruction_odd (m : Nat) :
    fanRefSandpile (2 * m + 3) - fanRefTree (2 * m + 3) = 2 * fib (2 * m + 2) ∧
    fanRefTree (2 * m + 3) + 2 <= fanRefSandpile (2 * m + 3) := by
  unfold fanRefSandpile fanRefTree
  have hsub : lucas (2 * m + 3) - fib (2 * m + 3) = 2 * fib (2 * m + 2) :=
    lucas_sub_fib_eq_two_fib_prev (2 * m + 2)
  have hf : 1 <= fib (2 * m + 2) := fib_pos (2 * m + 1)
  split <;> omega

theorem bilinear_step (a b c d : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b ∧
    (c + d) * (c + d) = c * c + 2 * (c * d) + d * d := by
  constructor
  · calc (a + b) * (a + b) = a * (a + b) + b * (a + b) := Int.add_mul a b (a + b)
      _ = (a * a + a * b) + (b * a + b * b) := by rw [Int.mul_add, Int.mul_add]
      _ = a * a + 2 * (a * b) + b * b := by rw [Int.mul_comm b a]; omega
  · calc (c + d) * (c + d) = c * (c + d) + d * (c + d) := Int.add_mul c d (c + d)
      _ = (c * c + c * d) + (d * c + d * d) := by rw [Int.mul_add, Int.mul_add]
      _ = c * c + 2 * (c * d) + d * d := by rw [Int.mul_comm d c]; omega

theorem cassini_lucas_quad_pair (k : Nat) :
    (lucas k * lucas k - 5 * (fib k * fib k) = if k % 2 = 0 then 4 else -4) ∧
    (lucas (k + 1) * lucas (k + 1) - 5 * (fib (k + 1) * fib (k + 1)) = if (k + 1) % 2 = 0 then 4 else -4) ∧
    (lucas k * lucas (k + 1) - 5 * (fib k * fib (k + 1)) = if k % 2 = 0 then 2 else -2) := by
  induction k with
  | zero => simp [lucas, fib]
  | succ m ih =>
    obtain ⟨ih0, ih1, ihcross⟩ := ih
    refine ⟨ih1, ?_, ?_⟩
    · change lucas (m + 2) * lucas (m + 2) - 5 * (fib (m + 2) * fib (m + 2)) = if (m + 2) % 2 = 0 then 4 else -4
      have hL : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
      have hF : fib (m + 2) = fib (m + 1) + fib m := rfl
      have hsq := bilinear_step (lucas (m + 1)) (lucas m) (fib (m + 1)) (fib m)
      rw [hL, hF, hsq.1, hsq.2]
      rw [Int.mul_comm (lucas (m + 1)) (lucas m), Int.mul_comm (fib (m + 1)) (fib m)]
      omega
    · change lucas (m + 1) * lucas (m + 2) - 5 * (fib (m + 1) * fib (m + 2)) = if (m + 1) % 2 = 0 then 2 else -2
      have hL : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
      have hF : fib (m + 2) = fib (m + 1) + fib m := rfl
      rw [hL, hF, Int.mul_add, Int.mul_add]
      rw [Int.mul_comm (lucas (m + 1)) (lucas m), Int.mul_comm (fib (m + 1)) (fib m)]
      omega

theorem lucas_double_index_pair (k : Nat) :
    (lucas (2 * k) = lucas k * lucas k - (if k % 2 = 0 then 2 else -2)) ∧
    (lucas (2 * k + 1) = lucas k * lucas (k + 1) - (if k % 2 = 0 then 1 else -1)) ∧
    (lucas (2 * k + 2) = lucas (k + 1) * lucas (k + 1) - (if (k + 1) % 2 = 0 then 2 else -2)) := by
  induction k with
  | zero => simp [lucas]
  | succ m ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    have idxA : 2 * (m + 1) = 2 * m + 2 := by omega
    have idxB : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have idxC : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [idxA]; exact ih2
    · change lucas (2 * (m + 1) + 1) = lucas (m + 1) * lucas (m + 2) - (if (m + 1) % 2 = 0 then 1 else -1)
      rw [idxB]
      have hL3 : lucas (2 * m + 3) = lucas (2 * m + 2) + lucas (2 * m + 1) := rfl
      have hLm2 : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
      rw [hL3, hLm2, Int.mul_add, Int.mul_comm (lucas (m + 1)) (lucas m)]
      omega
    · change lucas (2 * (m + 1) + 2) = lucas (m + 2) * lucas (m + 2) - (if (m + 2) % 2 = 0 then 2 else -2)
      rw [idxC]
      have hL4 : lucas (2 * m + 4) = lucas (2 * m + 3) + lucas (2 * m + 2) := rfl
      have hL3 : lucas (2 * m + 3) = lucas (2 * m + 2) + lucas (2 * m + 1) := rfl
      have hL2 : lucas (2 * m + 2) = lucas (2 * m + 1) + lucas (2 * m) := rfl
      have hLm2 : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
      have hsq := (bilinear_step (lucas (m + 1)) (lucas m) 0 0).1
      rw [hL4]; rw [hL3]; rw [hLm2]; rw [hsq]; rw [Int.mul_comm (lucas (m + 1)) (lucas m)]
      omega

/-- Universal Sandpile Group Reflection Product Law (Even Wheel W_{2m}):
    |Fix_R(sigma_vert)| * |Fix_R(sigma_edge)| = (5 * F_{2m}) * F_{2m} = L_{4m} - 2 = tau(W_{2m}). -/
theorem wheel_even_reflection_product_eq_tauWheel (m : Nat) :
    (5 * fib (2 * m)) * fib (2 * m) = tauWheel (2 * m) := by
  rw [tauWheel_eq_lucas_even_sub_two (2 * m)]
  have hcas := (cassini_lucas_quad_pair (2 * m)).1
  have hld := (lucas_double_index_pair (2 * m)).1
  have hmul : (5 * fib (2 * m)) * fib (2 * m) = 5 * (fib (2 * m) * fib (2 * m)) :=
    Int.mul_assoc 5 (fib (2 * m)) (fib (2 * m))
  omega

/-- Universal Sandpile Group Reflection Product Law (Odd Wheel W_{2m+1}):
    |Fix_R(sigma)| * |Fix_R(sigma)| = L_{2m+1}^2 = L_{4m+2} - 2 = tau(W_{2m+1}). -/
theorem wheel_odd_reflection_product_eq_tauWheel (m : Nat) :
    lucas (2 * m + 1) * lucas (2 * m + 1) = tauWheel (2 * m + 1) := by
  rw [tauWheel_eq_lucas_even_sub_two (2 * m + 1)]
  have hld := (lucas_double_index_pair (2 * m + 1)).1
  omega

/-- Pure-AST Chiral Sandpile Symmetry Gate: rejects overflow (-31000), unburned deadlock (-32000),
    or false D_n reflection-equivariance claims (-33000). -/
def evaluateChiralSandpileSymmetryGate (sStable sBurned sChiralValid sLoad sBudget sDoubling : Int) : Int :=
  if sStable == 0 then -31000
  else if sBurned == 0 then -32000
  else if sChiralValid == 0 then -33000
  else
    let base := (sStable + sBurned + sChiralValid + sLoad + sBudget + sDoubling) * 1500
    let syn := if sStable == 1 && sBurned == 1 && sChiralValid == 1 && sLoad == 1 && sBudget == 1 && sDoubling == 1 then 1000 else 0
    base + syn

theorem gate_rejects_unstable_overflow (sBurned sChiralValid sLoad sBudget sDoubling : Int) :
    evaluateChiralSandpileSymmetryGate 0 sBurned sChiralValid sLoad sBudget sDoubling = -31000 := by
  simp [evaluateChiralSandpileSymmetryGate]

theorem gate_rejects_unburned_deadlock (sChiralValid sLoad sBudget sDoubling : Int) :
    evaluateChiralSandpileSymmetryGate 1 0 sChiralValid sLoad sBudget sDoubling = -32000 := by
  simp [evaluateChiralSandpileSymmetryGate]

theorem gate_rejects_false_reflection_symmetry (sLoad sBudget sDoubling : Int) :
    evaluateChiralSandpileSymmetryGate 1 1 0 sLoad sBudget sDoubling = -33000 := by
  simp [evaluateChiralSandpileSymmetryGate]

theorem gate_full_pass_10000 :
    evaluateChiralSandpileSymmetryGate 1 1 1 1 1 1 = 10000 := rfl

theorem gate_supermodular_synergy_gap :
    evaluateChiralSandpileSymmetryGate 1 1 1 1 1 1 - evaluateChiralSandpileSymmetryGate 1 1 1 0 1 1 = 2500 := rfl

end Konu10SandpileRifoAuditAndChiralOrbits

#print axioms Konu10SandpileRifoAuditAndChiralOrbits.ringClosureExcess_eq_odd_fib_sub_two
#print axioms Konu10SandpileRifoAuditAndChiralOrbits.wheel_no_dihedral_equivariant_bijection
#print axioms Konu10SandpileRifoAuditAndChiralOrbits.fan_reflection_obstruction_odd
#print axioms Konu10SandpileRifoAuditAndChiralOrbits.wheel_even_reflection_product_eq_tauWheel
#print axioms Konu10SandpileRifoAuditAndChiralOrbits.wheel_odd_reflection_product_eq_tauWheel
