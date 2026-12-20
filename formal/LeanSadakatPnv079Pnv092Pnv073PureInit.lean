-- SPDX-License-Identifier: MIT
set_option autoImplicit false

/-!
# Pure-Init Zero-Choice Kernel Companion for pnv-079, pnv-092, and pnv-073

Compatible with `leanprover/lean4:v4.36.0` and `leanprover/lean4:v4.37.0-rc1` under
`lean --trust=0 -DwarningAsError=true` and `leanchecker`, with zero external imports
and zero `Classical.choice`.

Contents:
  1. `pnv_079_pure_faithful` & `pnv_079_nested_unique_not_pair_unique`: Constructive
     zero-choice proof of existence and joint pair uniqueness of `(13, 2)` among positive
     natural pairs `(a, n)` satisfying `a ^ (n + 1) = (a + 1) ^ n + 2001`, using structural
     Diophantine divisor-product bounds (`a * (a + 1) <= 2002` for even `n`,
     `a * (a + 1) <= 2002 + 2 * a` for odd `n`, bounding `a < 64` algebraically before
     a 64-leaf binary-tree `decide` check `checkBinPure` on `[0, 64)`), plus a constructive
     witness that nested uniqueness does not imply pair uniqueness.
  2. `pnv_092_pure_noncontainment_obstruction`, `pnv_092_pure_containment_union_closed` &
     `pnv_092_gf2_sq_noncomparable_counterexample`: Constructive zero-axiom proofs that the
     union of two closed subspaces is closed under addition iff one is contained in the other,
     plus the concrete `GF(2)^2` witness `(1, 0) + (0, 1) = (1, 1)`.
  3. `pnv_073_sylow56_counting_dichotomy` & `pnv_073_sylow56_element_budget`: Constructive
     zero-choice verification of the Sylow-56 counting core (`n7 | 8` and `n7 % 7 = 1` implies
     `n7 = 1` or `n7 = 8`, and `8 * (7 - 1) + 8 = 56`), plus `56 % 3 = 2` witnessing why
     omitting `p | 56` admits trivial `p = 3`.
-/

namespace LeanSadakatPureInit

/-! ## Part 1: Constructive Zero-Choice Proof of `pnv-079` -/

theorem sq_mod_succ_pure (a : Nat) : (a * a) % (a + 1) = 1 % (a + 1) := by
  cases a with
  | zero => rfl
  | succ m =>
    have hsub : (m + 1) * (m + 1) = ((m + 1) + 1) * m + 1 := by
      calc (m + 1) * (m + 1)
        _ = (m + 1) * m + (m + 1) * 1 := Nat.mul_add (m + 1) m 1
        _ = (m + 1) * m + (m + 1) := by rw [Nat.mul_one]
        _ = ((m + 1) * m + m) + 1 := (Nat.add_assoc ((m + 1) * m) m 1).symm
        _ = ((m + 1) * m + 1 * m) + 1 := by rw [Nat.one_mul]
        _ = ((m + 1) + 1) * m + 1 := by rw [← Nat.add_mul (m + 1) 1 m]
    rw [hsub, Nat.mul_add_mod]

theorem two_mul_succ_add_one (k : Nat) : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by
  rw [Nat.mul_succ, Nat.add_assoc (2 * k) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc (2 * k) 1 2]

theorem two_mul_succ_add_two (k : Nat) : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by
  rw [Nat.mul_succ]

theorem pow_two_eq_mul (a : Nat) : a ^ 2 = a * a := by
  rw [Nat.pow_succ, Nat.pow_one]

theorem pow_mod_a_plus_one_even_pure (a : Nat) :
    ∀ k : Nat, (a ^ (2 * k + 1)) % (a + 1) = a % (a + 1)
  | 0 => by rw [Nat.mul_zero, Nat.zero_add, Nat.pow_one]
  | k + 1 => by
    rw [two_mul_succ_add_one k, Nat.pow_add, pow_two_eq_mul a]
    rw [Nat.mul_mod, pow_mod_a_plus_one_even_pure a k, sq_mod_succ_pure a,
        ← Nat.mul_mod, Nat.mul_one]

theorem pow_mod_a_plus_one_odd_pure (a : Nat) :
    ∀ k : Nat, (a ^ (2 * k + 2)) % (a + 1) = 1 % (a + 1)
  | 0 => by
    rw [Nat.mul_zero, Nat.zero_add, pow_two_eq_mul a, sq_mod_succ_pure a]
  | k + 1 => by
    rw [two_mul_succ_add_two k, Nat.pow_add, pow_two_eq_mul a]
    rw [Nat.mul_mod, pow_mod_a_plus_one_odd_pure a k, sq_mod_succ_pure a,
        ← Nat.mul_mod, Nat.mul_one]

theorem pow_succ_mod_a_pure (a : Nat) : ∀ n : Nat, ((a + 1) ^ n) % a = 1 % a
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_succ_mod_a_pure a n, Nat.add_mod_left,
        ← Nat.mul_mod, Nat.mul_one]

theorem thirteen_pow_odd_mod_eight_pure : ∀ k : Nat, (13 ^ (2 * k + 1)) % 8 = 5
  | 0 => rfl
  | k + 1 => by
    rw [two_mul_succ_add_one k, Nat.pow_add, Nat.mul_mod, thirteen_pow_odd_mod_eight_pure k]

theorem seven_pow_mod_three_pure : ∀ n : Nat, (7 ^ n) % 3 = 1
  | 0 => rfl
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, seven_pow_mod_three_pure n]

theorem eight_pow_odd_mod_three_pure : ∀ k : Nat, (8 ^ (2 * k + 1)) % 3 = 2
  | 0 => rfl
  | k + 1 => by
    rw [two_mul_succ_add_one k, Nat.pow_add, Nat.mul_mod, eight_pow_odd_mod_three_pure k]

/-- Structural divisor-product bound for even `n`: `a | 2002` and `(a + 1) | 2002` forces `a < 64`. -/
theorem even_divisor_lt_64_pure (a : Nat) (_ha : 0 < a)
    (h1 : 2002 % a = 0) (h2 : 2002 % (a + 1) = 0) : a < 64 := by
  let q := 2002 / a
  let r := 2002 / (a + 1)
  have hq : a * q = 2002 := by
    have hd := Nat.div_add_mod 2002 a
    rw [h1, Nat.add_zero] at hd
    exact hd
  have hr : (a + 1) * r = 2002 := by
    have hd := Nat.div_add_mod 2002 (a + 1)
    rw [h2, Nat.add_zero] at hd
    exact hd
  have hsplit : a * r + r = a * q := by
    have hs : (a + 1) * r = a * r + r := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [← hs, hr, hq]
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hr0, Nat.mul_zero] at hr
      exact False.elim ((by decide : 0 ≠ 2002) hr)
    · exact hrpos
  have hlt_rq : r < q := by
    rcases Nat.lt_or_ge r q with hlt | hge
    · exact hlt
    · exfalso
      have hmul_le : a * q ≤ a * r := Nat.mul_le_mul_left a hge
      have hlt_sum : a * r < a * r + r := Nat.lt_add_of_pos_right hr_pos
      rw [hsplit] at hlt_sum
      exact Nat.not_le_of_gt hlt_sum hmul_le
  have hm_pos : 1 ≤ q - r := Nat.sub_pos_of_lt hlt_rq
  have hsub_mul : a * (q - r) = r := by
    rw [Nat.mul_sub_left_distrib, ← hsplit, Nat.add_sub_cancel_left]
  have hprod : ((a + 1) * a) * (q - r) = 2002 := by
    rw [Nat.mul_assoc, hsub_mul, hr]
  have hprod_le : (a + 1) * a ≤ 2002 := by
    calc (a + 1) * a
      _ = ((a + 1) * a) * 1 := (Nat.mul_one ((a + 1) * a)).symm
      _ ≤ ((a + 1) * a) * (q - r) := Nat.mul_le_mul_left ((a + 1) * a) hm_pos
      _ = 2002 := hprod
  rcases Nat.lt_or_ge a 64 with hlt64 | hge64
  · exact hlt64
  · exfalso
    have h65 : 65 ≤ a + 1 := Nat.succ_le_succ hge64
    have hbig : 65 * 64 ≤ (a + 1) * a := Nat.mul_le_mul h65 hge64
    have h4160 : 65 * 64 ≤ 2002 := Nat.le_trans hbig hprod_le
    exact absurd h4160 (by decide : ¬ (65 * 64 ≤ 2002))

/-- Structural divisor-product bound for odd `n`: `a | 2002` and `(a + 1) | 2000` forces `a < 64`. -/
theorem odd_divisor_lt_64_pure (a : Nat) (_ha : 0 < a)
    (h1 : 2002 % a = 0) (h2 : 2000 % (a + 1) = 0) : a < 64 := by
  let q := 2002 / a
  let r := 2000 / (a + 1)
  have hq : a * q = 2002 := by
    have hd := Nat.div_add_mod 2002 a
    rw [h1, Nat.add_zero] at hd
    exact hd
  have hr : (a + 1) * r = 2000 := by
    have hd := Nat.div_add_mod 2000 (a + 1)
    rw [h2, Nat.add_zero] at hd
    exact hd
  have hsplit : a * r + (r + 2) = a * q := by
    have hs : (a + 1) * r = a * r + r := by
      rw [Nat.add_mul, Nat.one_mul]
    have hadd : (a + 1) * r + 2 = 2002 := by
      rw [hr]
    rw [hs, Nat.add_assoc] at hadd
    rw [hadd, hq]
  have hlt_rq : r < q := by
    rcases Nat.lt_or_ge r q with hlt | hge
    · exact hlt
    · exfalso
      have hmul_le : a * q ≤ a * r := Nat.mul_le_mul_left a hge
      have hpos2 : 0 < r + 2 := Nat.zero_lt_succ (r + 1)
      have hlt_sum : a * r < a * r + (r + 2) := Nat.lt_add_of_pos_right hpos2
      rw [hsplit] at hlt_sum
      exact Nat.not_le_of_gt hlt_sum hmul_le
  have hm_pos : 1 ≤ q - r := Nat.sub_pos_of_lt hlt_rq
  have hsub_mul : a * (q - r) = r + 2 := by
    rw [Nat.mul_sub_left_distrib, ← hsplit, Nat.add_sub_cancel_left]
  have hprod : ((a + 1) * a) * (q - r) = 2002 + 2 * a := by
    rw [Nat.mul_assoc, hsub_mul, Nat.mul_add, hr]
    have h2 : (a + 1) * 2 = 2 + 2 * a := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a 2, Nat.add_comm]
    rw [h2, ← Nat.add_assoc]
  have hprod_le : (a + 1) * a ≤ 2002 + 2 * a := by
    calc (a + 1) * a
      _ = ((a + 1) * a) * 1 := (Nat.mul_one ((a + 1) * a)).symm
      _ ≤ ((a + 1) * a) * (q - r) := Nat.mul_le_mul_left ((a + 1) * a) hm_pos
      _ = 2002 + 2 * a := hprod
  rcases Nat.lt_or_ge a 64 with hlt64 | hge64
  · exact hlt64
  · exfalso
    have hsq : 64 * a ≤ a * a := Nat.mul_le_mul_right a hge64
    have h65 : 63 * a + 2 * a ≤ (a + 1) * a := by
      have h65_eq : 63 * a + 2 * a = 64 * a + a := by
        calc 63 * a + 2 * a
          _ = (63 + 2) * a := (Nat.add_mul 63 2 a).symm
          _ = (64 + 1) * a := rfl
          _ = 64 * a + 1 * a := Nat.add_mul 64 1 a
          _ = 64 * a + a := by rw [Nat.one_mul]
      have ha1_eq : (a + 1) * a = a * a + a := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [h65_eq, ha1_eq]
      exact Nat.add_le_add_right hsq a
    have hchain : 63 * a + 2 * a ≤ 2002 + 2 * a := Nat.le_trans h65 hprod_le
    have h63a : 63 * a ≤ 2002 := Nat.le_of_add_le_add_right hchain
    have h4032 : 63 * 64 ≤ 2002 := Nat.le_trans (Nat.mul_le_mul_left 63 hge64) h63a
    exact absurd h4032 (by decide : ¬ (63 * 64 ≤ 2002))

def checkBinPure (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => f lo
  | d + 1 => checkBinPure f lo d && checkBinPure f (lo + 2 ^ d) d

theorem two_pow_succ_eq_add (d : Nat) : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
  rw [Nat.pow_succ, Nat.mul_two]

theorem checkBinPure_sound (f : Nat → Bool) :
    ∀ (d lo x : Nat), checkBinPure f lo d = true → lo ≤ x → x < lo + 2 ^ d → f x = true
  | 0, lo, x, h, hlo, hhi => by
    have hle : x ≤ lo := Nat.le_of_lt_succ hhi
    have hx : x = lo := Nat.le_antisymm hle hlo
    subst hx
    exact h
  | d + 1, lo, x, h, hlo, hhi => by
    have hand : checkBinPure f lo d = true ∧ checkBinPure f (lo + 2 ^ d) d = true :=
      Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_ge x (lo + 2 ^ d) with hlt | hge
    · exact checkBinPure_sound f d lo x hand.1 hlo hlt
    · have hhi' : x < (lo + 2 ^ d) + 2 ^ d := by
        rw [Nat.add_assoc, ← two_pow_succ_eq_add d]
        exact hhi
      exact checkBinPure_sound f d (lo + 2 ^ d) x hand.2 hge hhi'

def isEvenCandPure (a : Nat) : Bool :=
  !(decide (0 < a) && decide (2002 % a = 0) && decide (2002 % (a + 1) = 0)) ||
    (decide (a = 1) || decide (a = 13))

def isOddCandPure (a : Nat) : Bool :=
  !(decide (0 < a) && decide (2002 % a = 0) && decide (2000 % (a + 1) = 0)) ||
    (decide (a = 1) || decide (a = 7))

theorem check_even_64_pure : checkBinPure isEvenCandPure 0 6 = true := by decide
theorem check_odd_64_pure : checkBinPure isOddCandPure 0 6 = true := by decide

theorem bool_cand_extract {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {b1 b2 : Bool}
    (h : (!(decide P && decide Q && decide R) || (b1 || b2)) = true)
    (hp : P) (hq : Q) (hr : R) : b1 = true ∨ b2 = true := by
  have hp' : decide P = true := decide_eq_true hp
  have hq' : decide Q = true := decide_eq_true hq
  have hr' : decide R = true := decide_eq_true hr
  rw [hp', hq', hr'] at h
  exact Bool.or_eq_true_iff.mp h

theorem pair_check_even_pure (a : Nat)
    (ha : 0 < a) (h1 : 2002 % a = 0) (h2 : 2002 % (a + 1) = 0) : a = 1 ∨ a = 13 := by
  have hlt64 : a < 64 := even_divisor_lt_64_pure a ha h1 h2
  have hlt : a < 0 + 2 ^ 6 := hlt64
  have hb := checkBinPure_sound isEvenCandPure 6 0 a check_even_64_pure (Nat.zero_le a) hlt
  rcases bool_cand_extract hb ha h1 h2 with hb1 | hb2
  · exact Or.inl (of_decide_eq_true hb1)
  · exact Or.inr (of_decide_eq_true hb2)

theorem pair_check_odd_pure (a : Nat)
    (ha : 0 < a) (h1 : 2002 % a = 0) (h2 : 2000 % (a + 1) = 0) : a = 1 ∨ a = 7 := by
  have hlt64 : a < 64 := odd_divisor_lt_64_pure a ha h1 h2
  have hlt : a < 0 + 2 ^ 6 := hlt64
  have hb := checkBinPure_sound isOddCandPure 6 0 a check_odd_64_pure (Nat.zero_le a) hlt
  rcases bool_cand_extract hb ha h1 h2 with hb1 | hb2
  · exact Or.inl (of_decide_eq_true hb1)
  · exact Or.inr (of_decide_eq_true hb2)

theorem nat_parity_pure : ∀ n : Nat, (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | m + 1 => by
    rcases nat_parity_pure m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
    · refine Or.inl ⟨k + 1, ?_⟩
      rw [Nat.mul_succ]

theorem one_pow_pure : ∀ m : Nat, 1 ^ m = 1
  | 0 => rfl
  | m + 1 => by rw [Nat.pow_succ, one_pow_pure m, Nat.one_mul]

theorem pnv_079_unique_pure (a n : Nat) (ha : 0 < a) (hn : 0 < n)
    (heq : a ^ (n + 1) = (a + 1) ^ n + 2001) : a = 13 ∧ n = 2 := by
  have hmod_a : 2002 % a = 0 := by
    have h1 := congrArg (· % a) heq
    have hl : (a ^ (n + 1)) % a = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod_left]
    have hr : ((a + 1) ^ n + 2001) % a = 2002 % a := by
      rw [Nat.add_mod, pow_succ_mod_a_pure a n, ← Nat.add_mod]
    rw [hl, hr] at h1
    exact h1.symm
  rcases nat_parity_pure n with ⟨k, hn_eq⟩ | ⟨k, hk⟩
  · subst hn_eq
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero 0 hn)
    | succ k' =>
      have hmod_a1 : 2002 % (a + 1) = 0 := by
        have h1 := congrArg (· % (a + 1)) heq
        have hl : (a ^ (2 * (k' + 1) + 1)) % (a + 1) = a % (a + 1) :=
          pow_mod_a_plus_one_even_pure a (k' + 1)
        have hp : ((a + 1) ^ (2 * (k' + 1))) % (a + 1) = 0 := by
          have hpos : 2 * (k' + 1) = (2 * k' + 1) + 1 := by rw [Nat.mul_succ]
          rw [hpos, Nat.pow_succ, Nat.mul_mod_left]
        have hr : ((a + 1) ^ (2 * (k' + 1)) + 2001) % (a + 1) = 2001 % (a + 1) := by
          rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod]
        rw [hl, hr] at h1
        have hsum : (2001 + 1) % (a + 1) = (a + 1) % (a + 1) := by
          rw [Nat.add_mod, ← h1, ← Nat.add_mod]
        rw [Nat.mod_self] at hsum
        exact hsum
      rcases pair_check_even_pure a ha hmod_a hmod_a1 with rfl | rfl
      · exfalso
        rw [one_pow_pure] at heq
        have hgt : 1 < (1 + 1) ^ (2 * (k' + 1)) + 2001 :=
          Nat.lt_of_lt_of_le (by decide : 1 < 2001) (Nat.le_add_left 2001 _)
        rw [← heq] at hgt
        exact Nat.lt_irrefl 1 hgt
      · cases k' with
        | zero => exact ⟨rfl, rfl⟩
        | succ k2 =>
          exfalso
          have hexp : 2 * (k2 + 1 + 1) = 2 * k2 + 1 + 3 := by
            rw [Nat.mul_succ, Nat.mul_succ, Nat.add_assoc (2 * k2) 2 2]
          have h14_mod8 : (14 ^ (2 * (k2 + 1 + 1))) % 8 = 0 := by
            rw [hexp, Nat.pow_add, Nat.mul_mod]
            have h14_3 : (14 ^ 3) % 8 = 0 := rfl
            rw [h14_3, Nat.mul_zero, Nat.zero_mod]
          have h1 := congrArg (· % 8) heq
          rw [thirteen_pow_odd_mod_eight_pure (k2 + 1 + 1), Nat.add_mod, h14_mod8, Nat.zero_add] at h1
          exact absurd h1 (by decide : 5 ≠ 2001 % 8)
  · subst hk
    exfalso
    have hmod_a1 : 2000 % (a + 1) = 0 := by
      have h1 := congrArg (· % (a + 1)) heq
      have hl : (a ^ (2 * k + 2)) % (a + 1) = 1 % (a + 1) := pow_mod_a_plus_one_odd_pure a k
      have hp : ((a + 1) ^ (2 * k + 1)) % (a + 1) = 0 := by
        rw [Nat.pow_succ, Nat.mul_mod_left]
      have hr : ((a + 1) ^ (2 * k + 1) + 2001) % (a + 1) = 2001 % (a + 1) := by
        rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod]
      rw [hl, hr] at h1
      have ha1_gt1 : 1 < a + 1 := Nat.succ_lt_succ ha
      have h1mod : 1 % (a + 1) = 1 := Nat.mod_eq_of_lt ha1_gt1
      rw [h1mod] at h1
      have h2001 : 2001 % (a + 1) = (2000 % (a + 1) + 1) % (a + 1) := by
        have hsplit : 2001 = 2000 + 1 := rfl
        rw [hsplit, Nat.add_mod, h1mod]
      rw [h2001] at h1
      have hlt : 2000 % (a + 1) < a + 1 := Nat.mod_lt 2000 (Nat.zero_lt_succ a)
      rcases Nat.lt_or_ge (2000 % (a + 1) + 1) (a + 1) with hlt1 | hge1
      · rw [Nat.mod_eq_of_lt hlt1] at h1
        exact Nat.add_right_cancel h1.symm
      · have heq_a1 : 2000 % (a + 1) + 1 = a + 1 := Nat.le_antisymm hlt hge1
        rw [heq_a1, Nat.mod_self] at h1
        exact absurd h1 (by decide : 1 ≠ 0)
    rcases pair_check_odd_pure a ha hmod_a hmod_a1 with rfl | rfl
    · rw [one_pow_pure] at heq
      have hgt : 1 < (1 + 1) ^ (2 * k + 1) + 2001 :=
        Nat.lt_of_lt_of_le (by decide : 1 < 2001) (Nat.le_add_left 2001 _)
      rw [← heq] at hgt
      exact Nat.lt_irrefl 1 hgt
    · have h1 := congrArg (· % 3) heq
      rw [seven_pow_mod_three_pure (2 * k + 2), Nat.add_mod, eight_pow_odd_mod_three_pure k] at h1
      exact absurd h1 (by decide : 1 ≠ (2 + 2001 % 3) % 3)

/-- Pure-Init zero-choice theorem for `pnv-079` (existence + uniqueness of `(13, 2)`). -/
theorem pnv_079_pure_faithful :
    ∃ p : Nat × Nat,
      (0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ (p.2 + 1) = (p.1 + 1) ^ p.2 + 2001) ∧
      ∀ q : Nat × Nat,
        (0 < q.1 ∧ 0 < q.2 ∧ q.1 ^ (q.2 + 1) = (q.1 + 1) ^ q.2 + 2001) → q = p := by
  refine ⟨(13, 2), ⟨by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨a, n⟩ ⟨ha, hn, heq⟩
  obtain ⟨rfl, rfl⟩ := pnv_079_unique_pure a n ha hn heq
  rfl

/-- Witness showing nested uniqueness (`∃! a, ∃! n`) is strictly weaker than pair uniqueness. -/
def nestedVsPairRel (a n : Nat) : Prop :=
  (a = 1 ∧ n = 1) ∨ (a = 2 ∧ (n = 1 ∨ n = 2))

theorem pnv_079_nested_unique_not_pair_unique :
    (∃ a : Nat,
      (∃ n : Nat, nestedVsPairRel a n ∧ ∀ m : Nat, nestedVsPairRel a m → m = n) ∧
      ∀ a' : Nat, (∃ n : Nat, nestedVsPairRel a' n ∧ ∀ m : Nat, nestedVsPairRel a' m → m = n) → a' = a) ∧
    ¬ (∀ p q : Nat × Nat, nestedVsPairRel p.1 p.2 → nestedVsPairRel q.1 q.2 → p = q) := by
  refine ⟨⟨1, ⟨1, Or.inl ⟨rfl, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro m (⟨_, hm⟩ | ⟨h12, _⟩)
    · exact hm
    · exact False.elim ((by decide : 1 ≠ 2) h12)
  · rintro a' ⟨n, hn, huniq⟩
    rcases hn with ⟨ha', _⟩ | ⟨ha', _⟩
    · exact ha'
    · subst ha'
      have h1 : 1 = n := huniq 1 (Or.inr ⟨rfl, Or.inl rfl⟩)
      have h2 : 2 = n := huniq 2 (Or.inr ⟨rfl, Or.inr rfl⟩)
      exact False.elim ((by decide : 1 ≠ 2) (h1.trans h2.symm))
  · intro hpair
    have heq : (1, 1) = (2, 1) :=
      hpair (1, 1) (2, 1) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, Or.inl rfl⟩)
    have h12 : 1 = 2 := congrArg Prod.fst heq
    exact (by decide : 1 ≠ 2) h12

/-! ## Part 2: Constructive Abstract & Finite-Model Soundness of `pnv-092` -/

structure AddGroupModel (V : Type) where
  add : V → V → V
  sub : V → V → V
  add_sub_left : ∀ x y : V, sub (add x y) x = y
  add_sub_right : ∀ x y : V, sub (add x y) y = x

structure ClosedSubspace {V : Type} (M : AddGroupModel V) where
  mem : V → Prop
  add_mem : ∀ {x y : V}, mem x → mem y → mem (M.add x y)
  sub_mem : ∀ {x y : V}, mem x → mem y → mem (M.sub x y)

theorem pnv_092_pure_noncontainment_obstruction {V : Type} (M : AddGroupModel V)
    (W₁ W₂ : ClosedSubspace M) {x y : V}
    (hx1 : W₁.mem x) (hx2 : ¬ W₂.mem x)
    (hy2 : W₂.mem y) (hy1 : ¬ W₁.mem y) :
    ¬ (W₁.mem (M.add x y) ∨ W₂.mem (M.add x y)) := by
  rintro (h1 | h2)
  · have hy_in_1 : W₁.mem (M.sub (M.add x y) x) := W₁.sub_mem h1 hx1
    rw [M.add_sub_left x y] at hy_in_1
    exact hy1 hy_in_1
  · have hx_in_2 : W₂.mem (M.sub (M.add x y) y) := W₂.sub_mem h2 hy2
    rw [M.add_sub_right x y] at hx_in_2
    exact hx2 hx_in_2

theorem pnv_092_pure_containment_union_closed {V : Type} (M : AddGroupModel V)
    (W₁ W₂ : ClosedSubspace M)
    (h : (∀ v, W₁.mem v → W₂.mem v) ∨ (∀ v, W₂.mem v → W₁.mem v)) :
    ∃ W : ClosedSubspace M, ∀ v : V, W.mem v ↔ (W₁.mem v ∨ W₂.mem v) := by
  rcases h with h12 | h21
  · refine ⟨W₂, fun v => ⟨fun hv => Or.inr hv, ?_⟩⟩
    rintro (hv1 | hv2)
    · exact h12 v hv1
    · exact hv2
  · refine ⟨W₁, fun v => ⟨fun hv => Or.inl hv, ?_⟩⟩
    rintro (hv1 | hv2)
    · exact hv1
    · exact h21 v hv2

def gf2Xor (a b : Bool × Bool) : Bool × Bool :=
  (xor a.1 b.1, xor a.2 b.2)

def inAxis1 (v : Bool × Bool) : Bool := !v.2
def inAxis2 (v : Bool × Bool) : Bool := !v.1

theorem pnv_092_gf2_sq_noncomparable_counterexample :
    inAxis1 (true, false) = true ∧
    inAxis2 (false, true) = true ∧
    (inAxis1 (gf2Xor (true, false) (false, true)) ||
      inAxis2 (gf2Xor (true, false) (false, true))) = false := by
  decide

/-! ## Part 3: Constructive Sylow-56 Counting Core & Vacuity Witness for `pnv-073` -/

theorem pnv_073_sylow56_counting_dichotomy (n7 : Nat)
    (hpos : 0 < n7) (hle : n7 ≤ 8) (hdvd : 8 % n7 = 0) (hmod : n7 % 7 = 1) :
    n7 = 1 ∨ n7 = 8 := by
  have hcheck :
      ∀ k : Nat, k < 9 →
        (0 < k → 8 % k = 0 → k % 7 = 1 → k = 1 ∨ k = 8) := by
    decide
  exact hcheck n7 (Nat.lt_succ_of_le hle) hpos hdvd hmod

theorem pnv_073_sylow56_element_budget :
    8 * (7 - 1) + 8 = 56 ∧ 56 % 3 = 2 ∧ 56 % 2 = 0 ∧ 56 % 7 = 0 := by
  decide

#print axioms pnv_079_pure_faithful
#print axioms pnv_079_nested_unique_not_pair_unique
#print axioms pnv_092_pure_noncontainment_obstruction
#print axioms pnv_092_pure_containment_union_closed
#print axioms pnv_073_sylow56_counting_dichotomy

end LeanSadakatPureInit
