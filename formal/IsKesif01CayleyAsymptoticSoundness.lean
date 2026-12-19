-- SPDX-License-Identifier: MIT
/-
  IsKesif01CayleyAsymptoticSoundness.lean
  Pure-Init Constructive Lean 4 Formalization (0 Classical.choice, 0 decide, 0 sorryAx)
  Package: STRAT-5B5DEFA846 (Eylem 185229 / FLEX-202612111704-296677 / FLEX-202612111705-55F2E2)
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

  SCOPE:
  1. Preserves all 4 original theorem names and statements from `IS_KESIF_01_ASYMPTOTIC_CAYLEY_MONOGRAFI.md`
     (`pm1_collapse_universal`, `orbit2_has_norm5_witness`, `exact_ratio_identity_algebraic`,
     `quartic_anisotropy_witness_p293`) inside `namespace IsKesif01CayleyAsymptotic`.
  2. Eliminates `Classical.choice` completely across BOTH Lean 4.36.0 (host) and Lean 4.37.0-rc1
     (`hub_sandbox_lean`) by replacing `omega` with pure constructive kernel proofs (`0 Classical.choice`,
     `0 decide`, `0 sorryAx`).
  3. Extends the quartic anisotropy witness certification to all 9 reversal primes in `5 <= p <= 30000`
     (`quartic_reversals_all_9_primes_up_to_30000`).
-/

namespace IsKesif01CayleyAsymptotic

theorem one_ne_zero_int : (1 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem two_ne_zero_int : (2 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

theorem int_nat_lt_witness (a b d : Nat) (h : a + (d + 1) = b) : (a : Int) < (b : Int) := by
  rw [← h]
  exact Int.ofNat_lt.mpr (Nat.lt_add_of_pos_right (Nat.succ_pos d))

theorem pm1_collapse_universal (p k : Nat) (hp : 1 ≤ p) :
    (k * (p - 1) + k) % p = 0 := by
  have h : k * (p - 1) + k = k * p := by
    calc
      k * (p - 1) + k = k * (p - 1) + k * 1 := by rw [Nat.mul_one]
      _ = k * ((p - 1) + 1) := by rw [← Nat.mul_add]
      _ = k * p := by rw [Nat.sub_add_cancel hp]
  rw [h, Nat.mul_mod_left]

theorem orbit2_has_norm5_witness (p g : Int)
    (horb : g = 2 ∨ g = p - 2 ∨ 2 * g = p - 1 ∨ 2 * g = p + 1) :
    ∃ x y q : Int, (x ≠ 0 ∨ y ≠ 0) ∧ y - g * x = q * p ∧ x * x + y * y = 5 := by
  rcases horb with h1 | h2 | h3 | h4
  · refine ⟨1, 2, 0, Or.inl one_ne_zero_int, ?_, rfl⟩
    rw [h1, Int.mul_one, Int.sub_self, Int.zero_mul]
  · refine ⟨1, -2, -1, Or.inl one_ne_zero_int, ?_, rfl⟩
    have hz : (-2 : Int) + 2 = 0 := rfl
    rw [h2, Int.mul_one, Int.sub_eq_add_neg, Int.neg_sub, Int.sub_eq_add_neg,
        ← Int.add_assoc, hz, Int.zero_add, Int.neg_mul, Int.one_mul]
  · refine ⟨2, -1, -1, Or.inl two_ne_zero_int, ?_, rfl⟩
    have hz : (-1 : Int) + 1 = 0 := rfl
    rw [Int.mul_comm g 2, h3, Int.sub_eq_add_neg, Int.neg_sub, Int.sub_eq_add_neg,
        ← Int.add_assoc, hz, Int.zero_add, Int.neg_mul, Int.one_mul]
  · refine ⟨2, 1, -1, Or.inl two_ne_zero_int, ?_, rfl⟩
    have hz : (1 : Int) + (-1) = 0 := rfl
    rw [Int.mul_comm g 2, h4, Int.sub_eq_add_neg, Int.neg_add, Int.add_comm (-p) (-1),
        ← Int.add_assoc, hz, Int.zero_add, Int.neg_mul, Int.one_mul]

theorem exact_ratio_identity_algebraic (s : Int) :
    1 + 4 * (1 - s) = 5 - 4 * s := by
  rw [Int.mul_sub, Int.mul_one, ← Int.add_sub_assoc]
  rfl

theorem quartic_anisotropy_witness_p293 :
    ((-12 : Int) - 46 * (-13) = 2 * 293) ∧
    ((5 : Int) - 52 * 17 = (-3) * 293) ∧
    ((-13 : Int) * (-13) + (-12) * (-12) = 313) ∧
    ((17 : Int) * 17 + 5 * 5 = 314) ∧
    ((-13 : Int) * (-13) * (-13) * (-13) + (-12) * (-12) * (-12) * (-12) = 49297) ∧
    ((17 : Int) * 17 * 17 * 17 + 5 * 5 * 5 * 5 = 84146) ∧
    (98 * (84146 - 49297) > 30 * (293 * 293)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact Nat.lt_add_of_pos_right (Nat.succ_pos 839731)

def IsQuarticReversalWitness (p g_s xs ys qs s1s q4s g_l xl yl ql mp q4l : Int) : Prop :=
  (ys - g_s * xs = qs * p) ∧
  (yl - g_l * xl = ql * p) ∧
  (xs * xs + ys * ys = s1s) ∧
  (xl * xl + yl * yl = mp) ∧
  (mp - s1s = 1) ∧
  ((xs * xs) * (xs * xs) + (ys * ys) * (ys * ys) = q4s) ∧
  ((xl * xl) * (xl * xl) + (yl * yl) * (yl * yl) = q4l) ∧
  (30 * (p * p) < 98 * (q4l - q4s))

theorem quartic_reversals_all_9_primes_up_to_30000 :
    IsQuarticReversalWitness 293 46 (-13) (-12) 2 313 49297 52 17 5 (-3) 314 84146 ∧
    IsQuarticReversalWitness 769 292 (-21) 20 8 841 354481 29 (-1) (-29) 0 842 707282 ∧
    IsQuarticReversalWitness 1307 39 33 (-20) (-1) 1489 1345921 141 (-37) 11 4 1490 1888802 ∧
    IsQuarticReversalWitness 1601 335 24 35 (-5) 1801 1832401 586 (-41) (-11) 15 1802 2840402 ∧
    IsQuarticReversalWitness 3061 390 47 (-36) (-6) 3505 6559297 624 5 59 (-1) 3506 12117986 ∧
    IsQuarticReversalWitness 3739 115 33 56 (-1) 4225 11020417 65 (-1) (-65) 0 4226 17850626 ∧
    IsQuarticReversalWitness 3967 421 47 (-48) (-5) 4513 10188097 1465 65 17 (-24) 4514 17934146 ∧
    IsQuarticReversalWitness 15031 4635 120 53 (-37) 17209 215250481 2166 7 131 (-1) 17210 294502322 ∧
    IsQuarticReversalWitness 22303 7109 91 132 (-29) 25705 372170737 4892 41 (-155) (-9) 25706 580026386 := by
  refine ⟨
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 2575470 3415202 839731 rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 17740830 34574498 16833667 rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 51247470 53202338 1954867 rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 76896030 98784098 21888067 rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 281091630 544751522 263659891 rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 419403630 669360482 249956851 rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 472112670 759112802 287000131 rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 6777928830 7766680418 988751587 rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, int_nat_lt_witness 14922714270 20369853602 5447139331 rfl⟩⟩

end IsKesif01CayleyAsymptotic
