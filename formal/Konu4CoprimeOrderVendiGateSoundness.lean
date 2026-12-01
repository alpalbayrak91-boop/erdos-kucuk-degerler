set_option autoImplicit false
set_option warningAsError true

namespace Konu4CoprimeOrderVendiGate

def gateBps (isBool : Bool) (r1 r2 r3 r4 r5 : Int) : Int :=
  if isBool then
    -35000
  else if r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 || r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 then
    -31000
  else if r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 then
    -28000
  else
    let u1 := r1 - 60
    let u2 := r2 - 60
    let u3 := r3 - 60
    let u4 := r4 - 60
    let u5 := r5 - 60
    180 + 11 * u1 + 13 * u2 + 17 * u3 + 19 * u4 + 23 * u5 +
      4 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u1) +
      2 * (u1 * u3 + u2 * u4 + u3 * u5 + u4 * u1 + u5 * u2)

def inValidBox (r1 r2 r3 r4 r5 : Int) : Prop :=
  60 ≤ r1 ∧ r1 ≤ 100 ∧
  60 ≤ r2 ∧ r2 ≤ 100 ∧
  60 ≤ r3 ∧ r3 ≤ 100 ∧
  60 ≤ r4 ∧ r4 ≤ 100 ∧
  60 ≤ r5 ∧ r5 ≤ 100

def polyCore (u1 u2 u3 u4 u5 : Int) : Int :=
  180 + 11 * u1 + 13 * u2 + 17 * u3 + 19 * u4 + 23 * u5 +
    4 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u1) +
    2 * (u1 * u3 + u2 * u4 + u3 * u5 + u4 * u1 + u5 * u2)

theorem gate_bool_fail_closed (r1 r2 r3 r4 r5 : Int) :
    gateBps true r1 r2 r3 r4 r5 = -35000 := rfl
#print axioms gate_bool_fail_closed

theorem gate_ood_low_fail_closed (r1 r2 r3 r4 r5 : Int) (h : r1 < 0) :
    gateBps false r1 r2 r3 r4 r5 = -31000 := by
  unfold gateBps
  have hcond : (r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 || r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100) = true := by
    have h1 : decide (r1 < 0) = true := decide_eq_true h
    simp [h1]
  simp [hcond]
#print axioms gate_ood_low_fail_closed

theorem gate_ood_high_fail_closed (r1 r2 r3 r4 r5 : Int) (h : r1 > 100) :
    gateBps false r1 r2 r3 r4 r5 = -31000 := by
  unfold gateBps
  have hcond : (r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 || r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100) = true := by
    have h1 : decide (r1 > 100) = true := decide_eq_true h
    simp [h1]
  simp [hcond]
#print axioms gate_ood_high_fail_closed

theorem gate_sub60_fail_closed (r1 r2 r3 r4 r5 : Int)
    (h0 : 0 ≤ r1 ∧ r1 < 60)
    (h2 : 0 ≤ r2 ∧ r2 ≤ 100)
    (h3 : 0 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 0 ≤ r4 ∧ r4 ≤ 100)
    (h5 : 0 ≤ r5 ∧ r5 ≤ 100) :
    gateBps false r1 r2 r3 r4 r5 = -28000 := by
  unfold gateBps
  have hood : (r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 || r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hfl : (r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60) = true := by
    have h1 : decide (r1 < 60) = true := decide_eq_true h0.2
    simp [h1]
  simp [hood, hfl]
#print axioms gate_sub60_fail_closed

theorem gate_valid_eq_polyCore (r1 r2 r3 r4 r5 : Int) (hv : inValidBox r1 r2 r3 r4 r5) :
    gateBps false r1 r2 r3 r4 r5 = polyCore (r1 - 60) (r2 - 60) (r3 - 60) (r4 - 60) (r5 - 60) := by
  rcases hv with ⟨h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h5a, h5b⟩
  unfold gateBps polyCore
  have hood : (r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 || r3 < 0 || r3 > 100 || r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hfl : (r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [hood, hfl]
#print axioms gate_valid_eq_polyCore

theorem gate_floor60_eq_180 : gateBps false 60 60 60 60 60 = 180 := by
  have hv : inValidBox 60 60 60 60 60 := by unfold inValidBox; omega
  rw [gate_valid_eq_polyCore 60 60 60 60 60 hv]
  unfold polyCore
  omega
#print axioms gate_floor60_eq_180

theorem gate_lock80_eq_13840 : gateBps false 80 80 80 80 80 = 13840 := by
  have hv : inValidBox 80 80 80 80 80 := by unfold inValidBox; omega
  rw [gate_valid_eq_polyCore 80 80 80 80 80 hv]
  unfold polyCore
  omega
#print axioms gate_lock80_eq_13840

theorem polyCore_strict_mono_u1 (u1 u2 u3 u4 u5 : Int)
    (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (h4 : 0 ≤ u4) (h5 : 0 ≤ u5) :
    polyCore u1 u2 u3 u4 u5 + 11 ≤ polyCore (u1 + 1) u2 u3 u4 u5 := by
  unfold polyCore
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega
#print axioms polyCore_strict_mono_u1

theorem polyCore_ring_supermodular_12 (u1 u2 u3 u4 u5 : Int) :
    polyCore (u1 + 1) (u2 + 1) u3 u4 u5 - polyCore (u1 + 1) u2 u3 u4 u5 -
      polyCore u1 (u2 + 1) u3 u4 u5 + polyCore u1 u2 u3 u4 u5 = 4 := by
  unfold polyCore
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega
#print axioms polyCore_ring_supermodular_12

theorem polyCore_chord_supermodular_13 (u1 u2 u3 u4 u5 : Int) :
    polyCore (u1 + 1) u2 (u3 + 1) u4 u5 - polyCore (u1 + 1) u2 u3 u4 u5 -
      polyCore u1 u2 (u3 + 1) u4 u5 + polyCore u1 u2 u3 u4 u5 = 2 := by
  unfold polyCore
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega
#print axioms polyCore_chord_supermodular_13

theorem polyCore_lower_bound (u1 u2 u3 u4 u5 : Int)
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) (h4 : 0 ≤ u4) (h5 : 0 ≤ u5) :
    180 ≤ polyCore u1 u2 u3 u4 u5 := by
  unfold polyCore
  have p12 : 0 ≤ u1 * u2 := Int.mul_nonneg h1 h2
  have p23 : 0 ≤ u2 * u3 := Int.mul_nonneg h2 h3
  have p34 : 0 ≤ u3 * u4 := Int.mul_nonneg h3 h4
  have p45 : 0 ≤ u4 * u5 := Int.mul_nonneg h4 h5
  have p51 : 0 ≤ u5 * u1 := Int.mul_nonneg h5 h1
  have p13 : 0 ≤ u1 * u3 := Int.mul_nonneg h1 h3
  have p24 : 0 ≤ u2 * u4 := Int.mul_nonneg h2 h4
  have p35 : 0 ≤ u3 * u5 := Int.mul_nonneg h3 h5
  have p41 : 0 ≤ u4 * u1 := Int.mul_nonneg h4 h1
  have p52 : 0 ≤ u5 * u2 := Int.mul_nonneg h5 h2
  omega
#print axioms polyCore_lower_bound

theorem separation_gap_ge_28180 (r1 r2 r3 r4 r5 : Int) (hv : inValidBox r1 r2 r3 r4 r5) :
    28180 ≤ gateBps false r1 r2 r3 r4 r5 - (-28000) := by
  rw [gate_valid_eq_polyCore r1 r2 r3 r4 r5 hv]
  rcases hv with ⟨h1a, _, h2a, _, h3a, _, h4a, _, h5a, _⟩
  have hb := polyCore_lower_bound (r1 - 60) (r2 - 60) (r3 - 60) (r4 - 60) (r5 - 60)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega
#print axioms separation_gap_ge_28180

end Konu4CoprimeOrderVendiGate
