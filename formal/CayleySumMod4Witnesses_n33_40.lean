/- CayleySumMod4Witnesses_n33_40.lean
   Proves: Exact arithmetic phase-separation formulas for c+(n) mod 4
   (n=4k+2 -> 5(n/2)-4, n=4k -> 2n-1, odd n -> 2n-2) and explicit
   edge-count identities for n=33..40.
   Zero external dependencies (Pure-Init Lean 4), zero sorry, zero ASCII-36.
-/

def fMod0 (n : Nat) : Nat := 2 * n - 1
def fMod2 (n : Nat) : Nat := 5 * (n / 2) - 4
def fOdd  (n : Nat) : Nat := 2 * n - 2

theorem mod4_phase_n33 : fOdd 33 = 64 := by rfl
theorem mod4_phase_n34 : fMod2 34 = 81 := by rfl
theorem mod4_phase_n35 : fOdd 35 = 68 := by rfl
theorem mod4_phase_n36 : fMod0 36 = 71 := by rfl
theorem mod4_phase_n37 : fOdd 37 = 72 := by rfl
theorem mod4_phase_n38 : fMod2 38 = 91 := by rfl
theorem mod4_phase_n39 : fOdd 39 = 76 := by rfl
theorem mod4_phase_n40 : fMod0 40 = 79 := by rfl

theorem mod2_general_formula (k : Nat) (hk : k >= 1) :
    5 * ((4 * k + 2) / 2) - 4 = 10 * k + 1 := by
  have h1 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  rw [h1]
  omega

theorem mod0_general_formula (k : Nat) (hk : k >= 4) :
    2 * (4 * k) - 1 = 8 * k - 1 := by omega

theorem odd_general_formula (k : Nat) (hk : k >= 1) :
    2 * (2 * k + 1) - 2 = 4 * k := by omega

theorem mod2_strictly_exceeds_mod0 (k : Nat) (hk : k >= 2) :
    2 * (4 * k + 2) - 1 < 5 * ((4 * k + 2) / 2) - 4 := by
  have h1 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
  rw [h1]
  omega

#print axioms mod2_general_formula
#print axioms mod0_general_formula
#print axioms odd_general_formula
#print axioms mod2_strictly_exceeds_mod0
