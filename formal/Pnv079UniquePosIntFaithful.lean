-- SPDX-License-Identifier: MIT
import Mathlib.Basic.ExistsUnique

set_option autoImplicit false

/-!
# pnv-079: Statement-Faithfulness Closure (Existence + Uniqueness of `(13, 2)`)

Natural-language statement:
  Prove that there are unique positive integers `a, n` such that `a^(n+1) - (a+1)^n = 2001`.

Root causes fixed:
  1. Missing uniqueness: plain existential `∃ a n : Nat` only asserts existence, whereas the
     problem requires unique existence `∃! p : Nat × Nat` (equivalently existence + pairwise
     uniqueness `∀ a₁ n₁ a₂ n₂, ... → a₁ = a₂ ∧ n₁ = n₂`). Nested `∃! a, ∃! n` is strictly weaker
     (`pnv_079_nested_exists_unique_weaker`), so joint pair uniqueness `∃! p : Nat × Nat` is exact.
  2. Exact `Int` subtraction, `Nat` subtraction, and subtraction-free `Nat` addition forms:
     We prove `∃! p : Nat × Nat` for exact `Int` subtraction (`pnv_079_faithful`), `Nat`
     subtraction (`pnv_079_faithful_nat_sub`), and subtraction-free `Nat` addition
     (`pnv_079_faithful_nat_add`), and exhibit the `Nat` truncation hazard at RHS `0`.

Toolchain / Mathlib pin:
  `leanprover/lean4:v4.37.0-rc1`, Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030`
  (`ExistsUnique` / `∃!` imported from `Mathlib.Basic.ExistsUnique`).

Transparency on `decide`:
  Universal modular eliminations (`a ∣ 2002`, `(a+1) ∣ 2002` for even `n`, `(a+1) ∣ 2000` for
  odd `n`, structural divisor-product bound `a < 64`, mod-3 elimination of `a = 7`, and mod-8
  elimination of `a = 13, n ≥ 4`) are proved structurally for all `n : Nat`. Finite `decide` is
  used strictly on the 64-leaf divisor-pair tree `checkBin` over `[0, 64)` and concrete constants.
-/

namespace LeanSadakatPnv079

theorem natCast_pow_int (x : Nat) : ∀ k : Nat, ((x ^ k : Nat) : Int) = (x : Int) ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, natCast_pow_int x k]

theorem int_sub_eq_2001_iff_nat_add (a n : Nat) :
    ((a : Int) ^ (n + 1) - ((a : Int) + 1) ^ n = 2001) ↔
      a ^ (n + 1) = (a + 1) ^ n + 2001 := by
  have h1 : ((a : Int) + 1) = ((a + 1 : Nat) : Int) := (Int.natCast_add a 1).symm
  rw [h1, ← natCast_pow_int a (n + 1), ← natCast_pow_int (a + 1) n]
  omega

theorem nat_sub_eq_2001_iff_nat_add (a n : Nat) :
    (a ^ (n + 1) - (a + 1) ^ n = 2001) ↔
      a ^ (n + 1) = (a + 1) ^ n + 2001 := by
  omega

theorem pnv_079_trunc_sub_equiv (a n : Nat) :
    ((a : Int) ^ (n + 1) - ((a : Int) + 1) ^ n = 2001) ↔
      a ^ (n + 1) - (a + 1) ^ n = 2001 := by
  rw [int_sub_eq_2001_iff_nat_add, nat_sub_eq_2001_iff_nat_add]

/-- At RHS `0`, truncating `Nat` subtraction introduces spurious roots such as `(a, n) = (1, 1)`. -/
theorem pnv_079_trunc_sub_hazard_at_zero :
    (1 : Nat) ^ (1 + 1) - (1 + 1) ^ 1 = 0 ∧
      ((1 : Int) ^ (1 + 1) - ((1 : Int) + 1) ^ 1 ≠ 0) := by
  decide

theorem sq_mod_succ (a : Nat) : (a * a) % (a + 1) = 1 % (a + 1) := by
  cases a with
  | zero => rfl
  | succ m =>
    have hsub : (m + 1) * (m + 1) = (m + 2) * m + 1 := by
      have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have h2 : (m + 2) * m + 1 = m * m + 2 * m + 1 := by
        rw [Nat.add_mul]
      rw [h1, h2]
    rw [hsub, Nat.mul_add_mod]

theorem pow_mod_a_plus_one_even (a : Nat) :
    ∀ k : Nat, (a ^ (2 * k + 1)) % (a + 1) = a % (a + 1)
  | 0 => by simp
  | k + 1 => by
    have h1 : a ^ (2 * (k + 1) + 1) = a ^ (2 * k + 1) * (a * a) := by
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have h2 : a ^ 2 = a * a := by rw [Nat.pow_succ, Nat.pow_one]
      rw [he, Nat.pow_add, h2]
    rw [h1, Nat.mul_mod, pow_mod_a_plus_one_even a k, sq_mod_succ a, ← Nat.mul_mod, Nat.mul_one]

theorem pow_mod_a_plus_one_odd (a : Nat) :
    ∀ k : Nat, (a ^ (2 * k + 2)) % (a + 1) = 1 % (a + 1)
  | 0 => by
    have h2 : a ^ 2 = a * a := by rw [Nat.pow_succ, Nat.pow_one]
    rw [h2, sq_mod_succ a]
  | k + 1 => by
    have h1 : a ^ (2 * (k + 1) + 2) = a ^ (2 * k + 2) * a ^ 2 := by
      have he : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
      rw [he, Nat.pow_add]
    rw [h1, Nat.mul_mod, pow_mod_a_plus_one_odd a k, pow_mod_a_plus_one_odd a 0,
        ← Nat.mul_mod, Nat.mul_one]

theorem pow_succ_mod_a (a : Nat) : ∀ n : Nat, ((a + 1) ^ n) % a = 1 % a
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, pow_succ_mod_a a n, Nat.add_mod_left,
        ← Nat.mul_mod, Nat.mul_one]

theorem thirteen_pow_odd_mod_eight : ∀ k : Nat, (13 ^ (2 * k + 1)) % 8 = 5
  | 0 => by decide
  | k + 1 => by
    have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [he, Nat.pow_add, Nat.mul_mod, thirteen_pow_odd_mod_eight k]

theorem seven_pow_mod_three : ∀ n : Nat, (7 ^ n) % 3 = 1
  | 0 => by decide
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_mod, seven_pow_mod_three n]

theorem eight_pow_odd_mod_three : ∀ k : Nat, (8 ^ (2 * k + 1)) % 3 = 2
  | 0 => by decide
  | k + 1 => by
    have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [he, Nat.pow_add, Nat.mul_mod, eight_pow_odd_mod_three k]

theorem even_divisor_lt_64 (a : Nat) (_ha : 0 < a)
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
    have hs : (a + 1) * r = a * r + r := by rw [Nat.add_mul, Nat.one_mul]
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

theorem odd_divisor_lt_64 (a : Nat) (_ha : 0 < a)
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
    have hs : (a + 1) * r = a * r + r := by rw [Nat.add_mul, Nat.one_mul]
    have hadd : (a + 1) * r + 2 = 2002 := by rw [hr]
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
      have ha1_eq : (a + 1) * a = a * a + a := by rw [Nat.add_mul, Nat.one_mul]
      rw [h65_eq, ha1_eq]
      exact Nat.add_le_add_right hsq a
    have hchain : 63 * a + 2 * a ≤ 2002 + 2 * a := Nat.le_trans h65 hprod_le
    have h63a : 63 * a ≤ 2002 := Nat.le_of_add_le_add_right hchain
    have h4032 : 63 * 64 ≤ 2002 := Nat.le_trans (Nat.mul_le_mul_left 63 hge64) h63a
    exact absurd h4032 (by decide : ¬ (63 * 64 ≤ 2002))

def checkBin (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => f lo
  | d + 1 => checkBin f lo d && checkBin f (lo + 2 ^ d) d

theorem checkBin_sound (f : Nat → Bool) :
    ∀ (d lo x : Nat), checkBin f lo d = true → lo ≤ x → x < lo + 2 ^ d → f x = true
  | 0, lo, x, h, hlo, hhi => by
    have hx : x = lo := by omega
    subst hx
    exact h
  | d + 1, lo, x, h, hlo, hhi => by
    simp only [checkBin, Bool.and_eq_true] at h
    have _hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]; omega
    by_cases hmid : x < lo + 2 ^ d
    · exact checkBin_sound f d lo x h.1 hlo hmid
    · exact checkBin_sound f d (lo + 2 ^ d) x h.2 (by omega) (by omega)

def isEvenCand (a : Nat) : Bool :=
  !(decide (0 < a) && decide (2002 % a = 0) && decide (2002 % (a + 1) = 0)) ||
    (decide (a = 1) || decide (a = 13))

def isOddCand (a : Nat) : Bool :=
  !(decide (0 < a) && decide (2002 % a = 0) && decide (2000 % (a + 1) = 0)) ||
    (decide (a = 1) || decide (a = 7))

theorem check_even_64 : checkBin isEvenCand 0 6 = true := by decide
theorem check_odd_64 : checkBin isOddCand 0 6 = true := by decide

theorem pair_check_even (a : Nat)
    (ha : 0 < a) (h1 : 2002 % a = 0) (h2 : 2002 % (a + 1) = 0) : a = 1 ∨ a = 13 := by
  have _hlt64 : a < 64 := even_divisor_lt_64 a ha h1 h2
  have hb := checkBin_sound isEvenCand 6 0 a check_even_64 (by omega) (by omega)
  simp [isEvenCand, ha, h1, h2] at hb
  exact hb

theorem pair_check_odd (a : Nat)
    (ha : 0 < a) (h1 : 2002 % a = 0) (h2 : 2000 % (a + 1) = 0) : a = 1 ∨ a = 7 := by
  have _hlt64 : a < 64 := odd_divisor_lt_64 a ha h1 h2
  have hb := checkBin_sound isOddCand 6 0 a check_odd_64 (by omega) (by omega)
  simp [isOddCand, ha, h1, h2] at hb
  exact hb

theorem pnv_079_unique_solution (a n : Nat) (ha : 0 < a) (hn : 0 < n)
    (heq : a ^ (n + 1) = (a + 1) ^ n + 2001) : a = 13 ∧ n = 2 := by
  have hmod_a : 2002 % a = 0 := by
    have h1 := congrArg (· % a) heq
    have hl : (a ^ (n + 1)) % a = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod_left]
    have hr : ((a + 1) ^ n + 2001) % a = 2002 % a := by
      rw [Nat.add_mod, pow_succ_mod_a a n, ← Nat.add_mod]
    rw [hl, hr] at h1
    exact h1.symm
  have hpar : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
    refine Nat.recOn n ?_ ?_
    · exact Or.inl ⟨0, rfl⟩
    · intro m ih
      rcases ih with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inr ⟨k, rfl⟩
      · exact Or.inl ⟨k + 1, by omega⟩
  rcases hpar with ⟨k, hn_eq⟩ | ⟨k, hk⟩
  · rw [hn_eq] at heq
    have hmod_a1 : 2002 % (a + 1) = 0 := by
      have h1 := congrArg (· % (a + 1)) heq
      have hl : (a ^ (2 * k + 1)) % (a + 1) = a % (a + 1) := pow_mod_a_plus_one_even a k
      have hr : ((a + 1) ^ (2 * k) + 2001) % (a + 1) = 2001 % (a + 1) := by
        have hp : ((a + 1) ^ (2 * k)) % (a + 1) = 0 := by
          obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
          rw [hm, Nat.pow_succ, Nat.mul_mod_left]
        rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod]
      rw [hl, hr] at h1
      have hsum : (2001 + 1) % (a + 1) = (a + 1) % (a + 1) := by
        rw [Nat.add_mod, ← h1, ← Nat.add_mod]
      rw [Nat.mod_self] at hsum
      exact hsum
    rcases pair_check_even a ha hmod_a hmod_a1 with rfl | rfl
    · simp at heq
    · refine ⟨rfl, ?_⟩
      by_cases hk2 : k ≥ 2
      · have h14_mod8 : (14 ^ (2 * k)) % 8 = 0 := by
          obtain ⟨m, hm⟩ : ∃ m, 2 * k = 3 + m := ⟨2 * k - 3, by omega⟩
          rw [hm, Nat.pow_add, Nat.mul_mod]
          have h8 : (14 ^ 3) % 8 = 0 := by decide
          rw [h8, Nat.zero_mul, Nat.zero_mod]
        have h1 := congrArg (· % 8) heq
        rw [thirteen_pow_odd_mod_eight k, Nat.add_mod, h14_mod8, Nat.zero_add] at h1
        omega
      · omega
  · rw [hk] at heq
    have hmod_a1 : 2000 % (a + 1) = 0 := by
      have h1 := congrArg (· % (a + 1)) heq
      have hl : (a ^ (2 * k + 2)) % (a + 1) = 1 % (a + 1) := pow_mod_a_plus_one_odd a k
      have hr : ((a + 1) ^ (2 * k + 1) + 2001) % (a + 1) = 2001 % (a + 1) := by
        have hp : ((a + 1) ^ (2 * k + 1)) % (a + 1) = 0 := by
          rw [Nat.pow_succ, Nat.mul_mod_left]
        rw [Nat.add_mod, hp, Nat.zero_add, Nat.mod_mod]
      rw [hl, hr] at h1
      have h2001 : 2001 = 2000 + 1 := rfl
      rw [h2001, Nat.add_mod] at h1
      have h1mod : 1 % (a + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod] at h1
      have _hlt : 2000 % (a + 1) < a + 1 := Nat.mod_lt 2000 (by omega)
      by_cases hcase : 2000 % (a + 1) + 1 < a + 1
      · rw [Nat.mod_eq_of_lt hcase] at h1
        omega
      · have heqa : 2000 % (a + 1) + 1 = a + 1 := by omega
        rw [heqa, Nat.mod_self] at h1
        omega
    rcases pair_check_odd a ha hmod_a hmod_a1 with rfl | rfl
    · simp at heq
    · have h1 := congrArg (· % 3) heq
      rw [seven_pow_mod_three (2 * k + 2), Nat.add_mod, eight_pow_odd_mod_three k] at h1
      omega

/-- Primary faithful theorem for `pnv-079` using Mathlib `ExistsUnique` (`∃!`) over exact `Int` subtraction. -/
theorem pnv_079_faithful :
    ∃! p : Nat × Nat,
      0 < p.1 ∧ 0 < p.2 ∧ ((p.1 : Int) ^ (p.2 + 1) - ((p.1 : Int) + 1) ^ p.2 = 2001) := by
  refine ⟨(13, 2), ⟨by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨a, n⟩ ⟨ha, hn, heqZ⟩
  have heqN : a ^ (n + 1) = (a + 1) ^ n + 2001 := (int_sub_eq_2001_iff_nat_add a n).mp heqZ
  obtain ⟨rfl, rfl⟩ := pnv_079_unique_solution a n ha hn heqN
  rfl

/-- Minimal-diff `ExistsUnique` (`∃!`) statement keeping `Nat` subtraction at RHS `2001 > 0`. -/
theorem pnv_079_faithful_nat_sub :
    ∃! p : Nat × Nat,
      0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ (p.2 + 1) - (p.1 + 1) ^ p.2 = 2001 := by
  refine ⟨(13, 2), ⟨by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨a, n⟩ ⟨ha, hn, heqS⟩
  have heqN : a ^ (n + 1) = (a + 1) ^ n + 2001 := (nat_sub_eq_2001_iff_nat_add a n).mp heqS
  obtain ⟨rfl, rfl⟩ := pnv_079_unique_solution a n ha hn heqN
  rfl

/-- Equivalent `ExistsUnique` (`∃!`) statement in subtraction-free `Nat` addition form. -/
theorem pnv_079_faithful_nat_add :
    ∃! p : Nat × Nat,
      0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ (p.2 + 1) = (p.1 + 1) ^ p.2 + 2001 := by
  refine ⟨(13, 2), ⟨by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨a, n⟩ ⟨ha, hn, heqN⟩
  obtain ⟨rfl, rfl⟩ := pnv_079_unique_solution a n ha hn heqN
  rfl

/-- Explicit existence + pairwise uniqueness form equivalent to `pnv_079_faithful`. -/
theorem pnv_079_faithful_explicit_pair_uniqueness :
    (∃ a n : Nat, 0 < a ∧ 0 < n ∧ ((a : Int) ^ (n + 1) - ((a : Int) + 1) ^ n = 2001)) ∧
    (∀ a₁ n₁ a₂ n₂ : Nat,
      (0 < a₁ ∧ 0 < n₁ ∧ ((a₁ : Int) ^ (n₁ + 1) - ((a₁ : Int) + 1) ^ n₁ = 2001)) →
      (0 < a₂ ∧ 0 < n₂ ∧ ((a₂ : Int) ^ (n₂ + 1) - ((a₂ : Int) + 1) ^ n₂ = 2001)) →
      a₁ = a₂ ∧ n₁ = n₂) := by
  refine ⟨⟨13, 2, by decide, by decide, by decide⟩, ?_⟩
  rintro a₁ n₁ a₂ n₂ ⟨ha₁, hn₁, heq₁⟩ ⟨ha₂, hn₂, heq₂⟩
  obtain ⟨rfl, rfl⟩ := pnv_079_unique_solution a₁ n₁ ha₁ hn₁ ((int_sub_eq_2001_iff_nat_add a₁ n₁).mp heq₁)
  obtain ⟨rfl, rfl⟩ := pnv_079_unique_solution a₂ n₂ ha₂ hn₂ ((int_sub_eq_2001_iff_nat_add a₂ n₂).mp heq₂)
  exact ⟨rfl, rfl⟩

/-- Formal proof that nested `∃! a, ∃! n` does NOT enforce unique pair `(a, n)`. -/
def nestedDemoRel (a n : Nat) : Prop :=
  (a = 1 ∧ n = 1) ∨ (a = 2 ∧ (n = 1 ∨ n = 2))

theorem pnv_079_nested_exists_unique_weaker :
    (∃! a : Nat, ∃! n : Nat, nestedDemoRel a n) ∧
      ¬ (∃! p : Nat × Nat, nestedDemoRel p.1 p.2) := by
  refine ⟨⟨1, ⟨1, Or.inl ⟨rfl, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · rintro m (⟨_, hm⟩ | ⟨h12, _⟩)
    · exact hm
    · omega
  · rintro a' ⟨n, hn, huniq⟩
    rcases hn with ⟨ha', _⟩ | ⟨ha', _⟩
    · exact ha'
    · subst ha'
      have h1 : 1 = n := huniq 1 (Or.inr ⟨rfl, Or.inl rfl⟩)
      have h2 : 2 = n := huniq 2 (Or.inr ⟨rfl, Or.inr rfl⟩)
      omega
  · rintro ⟨p, _, hp_uniq⟩
    have h1 : (1, 1) = p := hp_uniq (1, 1) (Or.inl ⟨rfl, rfl⟩)
    have h2 : (2, 1) = p := hp_uniq (2, 1) (Or.inr ⟨rfl, Or.inl rfl⟩)
    have heq : (1, 1) = (2, 1) := h1.trans h2.symm
    have hfst : 1 = 2 := congrArg Prod.fst heq
    omega

#print axioms pnv_079_faithful
#print axioms pnv_079_faithful_nat_sub
#print axioms pnv_079_faithful_nat_add
#print axioms pnv_079_faithful_explicit_pair_uniqueness
#print axioms pnv_079_nested_exists_unique_weaker

end LeanSadakatPnv079
