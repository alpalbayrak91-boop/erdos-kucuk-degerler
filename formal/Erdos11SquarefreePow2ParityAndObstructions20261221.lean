/-
  Erdos11SquarefreePow2ParityAndObstructions20261221.lean
  Pure-Init Lean 4 formalization for Erdos Problem 11 (OM-EMIR-40 mathematical audit):
  1. (H3) Nat.sub-guarded mod-4 parity preservation and non-divisibility by 4 for l >= 2 and l = 1,
     plus the l = 0 mod-4 dichotomy (squarefree-admissible at n % 4 = 3, blocked by 4 at n % 4 = 1).
  2. Structural FormalConjectures reduction: odd-doubling squarefree invariance and
     all_odd (l >= 1) -> not_four_dvd.
  3. (H3+) Multiplicative periodicity of 2^k modulo {3, 5, 7, 9, 25, 49} via exact factor witnesses.
  4. Exact Lower-Envelope & Mod-9 / Mod-25 / Mod-30 / Mod-60 divisibility obstruction laws
     for M_1(k) = min {n > 1 odd : r_1(n) = k} and M_0(k) = min {n > 1 odd : r_0(n) = k}.
  5. General odd-modulus Bezout cancellation of 2^a and Single-Hit Multiplicative-Order Separation
     Theorem (proving no odd modulus m > 1, including Wieferich 1093^2 and 3511^2, can eliminate
     two distinct exponents within any window shorter than ord_m(2)).
  Zero external imports, zero sorry, zero decide, zero native_decide.
-/

namespace AlpLab.Erdos11

def IsSquarefree (k : Nat) : Prop :=
  1 ≤ k ∧ ∀ d : Nat, 2 ≤ d → ¬ (d * d ∣ k)

/-! ## 1. (H3) Nat.sub-Safe Mod-4 Parity & Non-Divisibility by 4 -/

theorem pow_two_pos : ∀ l : Nat, 1 ≤ 2 ^ l
  | 0 => Nat.le_refl 1
  | l + 1 => by
      have ih := pow_two_pos l
      have hstep : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
      omega

theorem pow_two_strict_mono : ∀ {a b : Nat}, a < b → 2 ^ a < 2 ^ b
  | a, 0, h => by omega
  | a, b + 1, h => by
      have hsucc : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      have hpos : 1 ≤ 2 ^ b := pow_two_pos b
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
      | inl hlt =>
          have ih := pow_two_strict_mono hlt
          omega
      | inr heq =>
          subst heq
          omega

theorem pow_two_dvd_four_of_two_le (l : Nat) (hl : 2 ≤ l) : 4 ∣ 2 ^ l := by
  let k := l - 2
  refine ⟨2 ^ k, ?_⟩
  have hsplit : l = k + 2 := by omega
  rw [hsplit, Nat.pow_add]
  have h4 : 2 ^ 2 = 4 := rfl
  rw [h4, Nat.mul_comm]

theorem pow_two_mod_four_eq_zero (l : Nat) (hl : 2 ≤ l) : (2 ^ l) % 4 = 0 := by
  rcases pow_two_dvd_four_of_two_le l hl with ⟨q, hq⟩
  rw [hq]
  omega

theorem sub_pow_two_mod_four_eq (n l : Nat) (hl : 2 ≤ l) (hsub : 2 ^ l ≤ n) :
    (n - 2 ^ l) % 4 = n % 4 := by
  rcases pow_two_dvd_four_of_two_le l hl with ⟨q, hq⟩
  rw [hq] at hsub ⊢
  omega

theorem sub_pow_two_not_dvd_four_of_odd (n l : Nat)
    (hodd : n % 2 = 1) (hl : 2 ≤ l) (hsub : 2 ^ l ≤ n) :
    (n - 2 ^ l) % 4 ≠ 0 := by
  have hmod := sub_pow_two_mod_four_eq n l hl hsub
  omega

theorem sub_two_mod_four_of_mod_four_eq_one (n : Nat) (h1 : n % 4 = 1) (_h3 : 3 ≤ n) :
    (n - 2) % 4 = 3 := by
  omega

theorem sub_two_mod_four_of_mod_four_eq_three (n : Nat) (h3m : n % 4 = 3) :
    (n - 2) % 4 = 1 := by
  omega

theorem sub_two_not_dvd_four_of_odd (n : Nat) (hodd : n % 2 = 1) (h3 : 3 ≤ n) :
    (n - 2) % 4 ≠ 0 := by
  omega

theorem sub_one_mod_four_of_mod_four_eq_three (n : Nat) (h3m : n % 4 = 3) :
    (n - 1) % 4 = 2 := by
  omega

theorem sub_one_not_squarefree_of_mod_four_eq_one (n : Nat) (h1 : n % 4 = 1) (h5 : 5 ≤ n) :
    ¬ IsSquarefree (n - 1) := by
  intro hsqf
  have hdvd : 2 * 2 ∣ (n - 1) := ⟨(n - 1) / 4, by omega⟩
  exact hsqf.2 2 (by omega) hdvd

/-! ## 2. Structural FormalConjectures Reduction: all_odd (l >= 1) -> not_four_dvd -/

theorem isSquarefree_one : IsSquarefree 1 := by
  refine ⟨Nat.le_refl 1, ?_⟩
  intro d hd hdvd
  rcases hdvd with ⟨q, hq⟩
  cases q with
  | zero =>
      rw [Nat.mul_zero] at hq
      omega
  | succ q' =>
      have hdd : 4 ≤ d * d := Nat.mul_le_mul hd hd
      have hge : 4 * 1 ≤ (d * d) * (q' + 1) := Nat.mul_le_mul hdd (by omega)
      omega

theorem isSquarefree_mul_two_of_odd (m : Nat) (hodd : m % 2 = 1) (hm : IsSquarefree m) :
    IsSquarefree (2 * m) := by
  refine ⟨by have h1 := hm.1; omega, ?_⟩
  intro d hd hdvd
  rcases hdvd with ⟨q, hq⟩
  cases Nat.eq_zero_or_pos (d % 2) with
  | inl heven =>
      let k := d / 2
      have hd_eq : d = 2 * k := by omega
      have hdd : d * d = 4 * (k * k) := by
        rw [hd_eq]
        calc (2 * k) * (2 * k)
            = ((2 * k) * 2) * k := (Nat.mul_assoc (2 * k) 2 k).symm
          _ = (2 * (k * 2)) * k := by rw [Nat.mul_assoc 2 k 2]
          _ = (2 * (2 * k)) * k := by rw [Nat.mul_comm k 2]
          _ = ((2 * 2) * k) * k := by rw [← Nat.mul_assoc 2 2 k]
          _ = (4 * k) * k := rfl
          _ = 4 * (k * k) := Nat.mul_assoc 4 k k
      rw [hdd, Nat.mul_assoc] at hq
      omega
  | inr hodd_d =>
      let k := d / 2
      have hd_eq : d = 2 * k + 1 := by omega
      have hdd_odd : (d * d) % 2 = 1 := by
        rw [hd_eq, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have h2k : 2 * k * (2 * k) = 2 * (k * (2 * k)) := Nat.mul_assoc 2 k (2 * k)
        rw [h2k]
        omega
      cases Nat.eq_zero_or_pos (q % 2) with
      | inl hq_even =>
          let q' := q / 2
          have hq_eq : q = 2 * q' := by omega
          rw [hq_eq] at hq
          have hrhs : (d * d) * (2 * q') = 2 * ((d * d) * q') := by
            calc (d * d) * (2 * q')
                = ((d * d) * 2) * q' := (Nat.mul_assoc (d * d) 2 q').symm
              _ = (2 * (d * d)) * q' := by rw [Nat.mul_comm (d * d) 2]
              _ = 2 * ((d * d) * q') := Nat.mul_assoc 2 (d * d) q'
          rw [hrhs] at hq
          have hm_eq : m = (d * d) * q' := by omega
          exact hm.2 d hd ⟨q', hm_eq⟩
      | inr hq_odd =>
          let r := q / 2
          have hq_eq : q = 2 * r + 1 := by omega
          let s := (d * d) / 2
          have hs_eq : d * d = 2 * s + 1 := by omega
          rw [hs_eq, hq_eq, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hq
          have h2s : 2 * s * (2 * r) = 2 * (s * (2 * r)) := Nat.mul_assoc 2 s (2 * r)
          rw [h2s] at hq
          omega

theorem not_four_dvd_of_all_odd_pos
    (H : ∀ m : Nat, m % 2 = 1 → 1 < m → ∃ k l : Nat, 1 ≤ l ∧ IsSquarefree k ∧ m = k + 2 ^ l) :
    ∀ n : Nat, ¬ (4 ∣ n) → 1 < n → ∃ k l : Nat, IsSquarefree k ∧ n = k + 2 ^ l := by
  intro n hnot4 hn1
  cases Nat.eq_zero_or_pos (n % 2) with
  | inr hodd =>
      have h1 : n % 2 = 1 := by omega
      rcases H n h1 hn1 with ⟨k, l, _, hsqf, heq⟩
      exact ⟨k, l, hsqf, heq⟩
  | inl heven =>
      have hmod4 : n % 4 = 2 := by
        by_cases h0 : n % 4 = 0
        · exfalso; exact hnot4 ⟨n / 4, by omega⟩
        · omega
      by_cases hn2 : n = 2
      · subst hn2
        exact ⟨1, 0, isSquarefree_one, rfl⟩
      · let m := n / 2
        have hn_eq : n = 2 * m := by omega
        have hm_odd : m % 2 = 1 := by omega
        have hm_gt1 : 1 < m := by omega
        rcases H m hm_odd hm_gt1 with ⟨k, l, hl1, hsqf, hmeq⟩
        have hpow_even : (2 ^ l) % 2 = 0 := by
          let l0 := l - 1
          have hsplit : l = l0 + 1 := by omega
          rw [hsplit, Nat.pow_add]
          have h21 : 2 ^ 1 = 2 := rfl
          rw [h21]
          omega
        have hk_odd : k % 2 = 1 := by omega
        refine ⟨2 * k, l + 1, isSquarefree_mul_two_of_odd k hk_odd hsqf, ?_⟩
        have hpow_succ : 2 ^ (l + 1) = 2 * 2 ^ l := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega

/-! ## 3. (H3+) Multiplicative Periodicity of 2^k Modulo {3, 5, 7, 9, 25, 49} -/

theorem pow_period_of_pow_sub_one_dvd (a M T : Nat) (h : M ∣ (a ^ T - 1)) (ha : 1 ≤ a ^ T) :
    ∀ k : Nat, (a ^ (k + T)) % M = (a ^ k) % M := by
  intro k
  rcases h with ⟨q, hq⟩
  have hT : a ^ T = M * q + 1 := by omega
  rw [Nat.pow_add, hT, Nat.mul_add, Nat.mul_one]
  have hcomm : a ^ k * (M * q) = M * (a ^ k * q) := by
    calc a ^ k * (M * q)
        = (a ^ k * M) * q := (Nat.mul_assoc (a ^ k) M q).symm
      _ = (M * a ^ k) * q := by rw [Nat.mul_comm (a ^ k) M]
      _ = M * (a ^ k * q) := Nat.mul_assoc M (a ^ k) q
  rw [hcomm, Nat.mul_add_mod]

theorem pow_two_period_mod_three (k : Nat) : (2 ^ (k + 2)) % 3 = (2 ^ k) % 3 :=
  pow_period_of_pow_sub_one_dvd 2 3 2 ⟨1, rfl⟩ (by omega) k

theorem pow_two_period_mod_five (k : Nat) : (2 ^ (k + 4)) % 5 = (2 ^ k) % 5 :=
  pow_period_of_pow_sub_one_dvd 2 5 4 ⟨3, rfl⟩ (by omega) k

theorem pow_two_period_mod_seven (k : Nat) : (2 ^ (k + 3)) % 7 = (2 ^ k) % 7 :=
  pow_period_of_pow_sub_one_dvd 2 7 3 ⟨1, rfl⟩ (by omega) k

theorem pow_two_period_mod_nine (k : Nat) : (2 ^ (k + 6)) % 9 = (2 ^ k) % 9 :=
  pow_period_of_pow_sub_one_dvd 2 9 6 ⟨7, rfl⟩ (by omega) k

theorem pow_two_period_mod_twentyfive (k : Nat) : (2 ^ (k + 20)) % 25 = (2 ^ k) % 25 :=
  pow_period_of_pow_sub_one_dvd 2 25 20 ⟨41943, rfl⟩ (by omega) k

theorem pow_two_period_mod_fortynine (k : Nat) : (2 ^ (k + 21)) % 49 = (2 ^ k) % 49 :=
  pow_period_of_pow_sub_one_dvd 2 49 21 ⟨42799, rfl⟩ (by omega) k

/-! ## 4. Lower-Envelope & Mod-9 / Mod-25 / Mod-30 / Mod-60 Obstruction Theorems -/

theorem exponent_lt_of_pow_lt_le_pow (n k l : Nat) (hn : n ≤ 2 ^ k) (hlt : 2 ^ l < n) :
    l < k := by
  cases Nat.lt_or_ge l k with
  | inl h => exact h
  | inr hge =>
      cases Nat.lt_or_eq_of_le hge with
      | inl hgt =>
          have hpow := pow_two_strict_mono hgt
          omega
      | inr heq =>
          subst heq
          omega

theorem mod_nine_hit_in_six_initial (n : Nat) (hn : 64 < n) (hnot3 : n % 3 ≠ 0) :
    ∃ l : Nat, 1 ≤ l ∧ l ≤ 6 ∧ 9 ∣ (n - 2 ^ l) := by
  have hcases : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by
    omega
  rcases hcases with h1 | h2 | h4 | h5 | h7 | h8
  · exact ⟨6, by omega, by omega, ⟨(n - 64) / 9, by show n - 2 ^ 6 = 9 * ((n - 64) / 9); omega⟩⟩
  · exact ⟨1, by omega, by omega, ⟨(n - 2) / 9, by show n - 2 ^ 1 = 9 * ((n - 2) / 9); omega⟩⟩
  · exact ⟨2, by omega, by omega, ⟨(n - 4) / 9, by show n - 2 ^ 2 = 9 * ((n - 4) / 9); omega⟩⟩
  · exact ⟨5, by omega, by omega, ⟨(n - 32) / 9, by show n - 2 ^ 5 = 9 * ((n - 32) / 9); omega⟩⟩
  · exact ⟨4, by omega, by omega, ⟨(n - 16) / 9, by show n - 2 ^ 4 = 9 * ((n - 16) / 9); omega⟩⟩
  · exact ⟨3, by omega, by omega, ⟨(n - 8) / 9, by show n - 2 ^ 3 = 9 * ((n - 8) / 9); omega⟩⟩

theorem three_dvd_of_six_initial_squarefree (n : Nat) (hn : 64 < n)
    (hsqf : ∀ l : Nat, 1 ≤ l → l ≤ 6 → IsSquarefree (n - 2 ^ l)) : 3 ∣ n := by
  by_cases h3 : n % 3 = 0
  · exact ⟨n / 3, by omega⟩
  · exfalso
    rcases mod_nine_hit_in_six_initial n hn h3 with ⟨l, hl1, hl6, hdvd9⟩
    exact (hsqf l hl1 hl6).2 3 (by omega) hdvd9

theorem mod_twentyfive_hit_in_twenty_initial (n : Nat) (hn : 1048576 < n) (hnot5 : n % 5 ≠ 0) :
    ∃ l : Nat, 1 ≤ l ∧ l ≤ 20 ∧ 25 ∣ (n - 2 ^ l) := by
  have hcases :
      n % 25 = 1 ∨ n % 25 = 2 ∨ n % 25 = 3 ∨ n % 25 = 4 ∨ n % 25 = 6 ∨
      n % 25 = 7 ∨ n % 25 = 8 ∨ n % 25 = 9 ∨ n % 25 = 11 ∨ n % 25 = 12 ∨
      n % 25 = 13 ∨ n % 25 = 14 ∨ n % 25 = 16 ∨ n % 25 = 17 ∨ n % 25 = 18 ∨
      n % 25 = 19 ∨ n % 25 = 21 ∨ n % 25 = 22 ∨ n % 25 = 23 ∨ n % 25 = 24 := by
    omega
  rcases hcases with h1 | h2 | h3 | h4 | h6 | h7 | h8 | h9 | h11 | h12 |
    h13 | h14 | h16 | h17 | h18 | h19 | h21 | h22 | h23 | h24
  · exact ⟨20, by omega, by omega, ⟨(n - 1048576) / 25, by show n - 2 ^ 20 = 25 * _; omega⟩⟩
  · exact ⟨1, by omega, by omega, ⟨(n - 2) / 25, by show n - 2 ^ 1 = 25 * _; omega⟩⟩
  · exact ⟨7, by omega, by omega, ⟨(n - 128) / 25, by show n - 2 ^ 7 = 25 * _; omega⟩⟩
  · exact ⟨2, by omega, by omega, ⟨(n - 4) / 25, by show n - 2 ^ 2 = 25 * _; omega⟩⟩
  · exact ⟨8, by omega, by omega, ⟨(n - 256) / 25, by show n - 2 ^ 8 = 25 * _; omega⟩⟩
  · exact ⟨5, by omega, by omega, ⟨(n - 32) / 25, by show n - 2 ^ 5 = 25 * _; omega⟩⟩
  · exact ⟨3, by omega, by omega, ⟨(n - 8) / 25, by show n - 2 ^ 3 = 25 * _; omega⟩⟩
  · exact ⟨14, by omega, by omega, ⟨(n - 16384) / 25, by show n - 2 ^ 14 = 25 * _; omega⟩⟩
  · exact ⟨16, by omega, by omega, ⟨(n - 65536) / 25, by show n - 2 ^ 16 = 25 * _; omega⟩⟩
  · exact ⟨9, by omega, by omega, ⟨(n - 512) / 25, by show n - 2 ^ 9 = 25 * _; omega⟩⟩
  · exact ⟨19, by omega, by omega, ⟨(n - 524288) / 25, by show n - 2 ^ 19 = 25 * _; omega⟩⟩
  · exact ⟨6, by omega, by omega, ⟨(n - 64) / 25, by show n - 2 ^ 6 = 25 * _; omega⟩⟩
  · exact ⟨4, by omega, by omega, ⟨(n - 16) / 25, by show n - 2 ^ 4 = 25 * _; omega⟩⟩
  · exact ⟨13, by omega, by omega, ⟨(n - 8192) / 25, by show n - 2 ^ 13 = 25 * _; omega⟩⟩
  · exact ⟨15, by omega, by omega, ⟨(n - 32768) / 25, by show n - 2 ^ 15 = 25 * _; omega⟩⟩
  · exact ⟨18, by omega, by omega, ⟨(n - 262144) / 25, by show n - 2 ^ 18 = 25 * _; omega⟩⟩
  · exact ⟨12, by omega, by omega, ⟨(n - 4096) / 25, by show n - 2 ^ 12 = 25 * _; omega⟩⟩
  · exact ⟨17, by omega, by omega, ⟨(n - 131072) / 25, by show n - 2 ^ 17 = 25 * _; omega⟩⟩
  · exact ⟨11, by omega, by omega, ⟨(n - 2048) / 25, by show n - 2 ^ 11 = 25 * _; omega⟩⟩
  · exact ⟨10, by omega, by omega, ⟨(n - 1024) / 25, by show n - 2 ^ 10 = 25 * _; omega⟩⟩

theorem mod_thirty_eq_fifteen_of_twenty_initial_squarefree (n : Nat)
    (hodd : n % 2 = 1) (hn : 1048576 < n)
    (hsqf : ∀ l : Nat, 1 ≤ l → l ≤ 20 → IsSquarefree (n - 2 ^ l)) :
    n % 30 = 15 := by
  have h3 : 3 ∣ n :=
    three_dvd_of_six_initial_squarefree n (by omega) (fun l hl1 hl6 => hsqf l hl1 (by omega))
  have h5 : n % 5 = 0 := by
    by_cases h50 : n % 5 = 0
    · exact h50
    · exfalso
      rcases mod_twentyfive_hit_in_twenty_initial n hn h50 with ⟨l, hl1, hl20, hdvd25⟩
      exact (hsqf l hl1 hl20).2 5 (by omega) hdvd25
  rcases h3 with ⟨q3, hq3⟩
  omega

theorem mod_sixty_eq_fifteen_of_twenty_initial_r0_squarefree (n : Nat)
    (hodd : n % 2 = 1) (hn : 1048576 < n)
    (h0 : IsSquarefree (n - 1))
    (hsqf : ∀ l : Nat, 1 ≤ l → l ≤ 20 → IsSquarefree (n - 2 ^ l)) :
    n % 60 = 15 := by
  have h30 := mod_thirty_eq_fifteen_of_twenty_initial_squarefree n hodd hn hsqf
  have hnot1 : n % 4 ≠ 1 := by
    intro h1
    exact sub_one_not_squarefree_of_mod_four_eq_one n h1 (by omega) h0
  omega

/-! ## 5. Odd-Modulus Bezout Cancellation & Wieferich Single-Hit Separation Theorem -/

theorem odd_dvd_cancel_two (m x : Nat) (hm : m % 2 = 1) (hdvd : m ∣ 2 * x) : m ∣ x := by
  rcases hdvd with ⟨q, hq⟩
  let k := m / 2
  have hm_eq : m = 2 * k + 1 := by omega
  have hmx : m * x = m * (k * q) + x := by
    calc m * x
        = (2 * k + 1) * x := by rw [hm_eq]
      _ = (2 * k) * x + 1 * x := Nat.add_mul (2 * k) 1 x
      _ = k * (2 * x) + x := by
          rw [Nat.one_mul]
          have hc : (2 * k) * x = k * (2 * x) := by
            calc (2 * k) * x = (k * 2) * x := by rw [Nat.mul_comm 2 k]
              _ = k * (2 * x) := Nat.mul_assoc k 2 x
          rw [hc]
      _ = k * (m * q) + x := by rw [hq]
      _ = m * (k * q) + x := by
          have hc2 : k * (m * q) = m * (k * q) := by
            calc k * (m * q) = (k * m) * q := (Nat.mul_assoc k m q).symm
              _ = (m * k) * q := by rw [Nat.mul_comm k m]
              _ = m * (k * q) := Nat.mul_assoc m k q
          rw [hc2]
  have hle_mul : m * (k * q) ≤ m * x := by omega
  have hm_pos : 0 < m := by omega
  have hle : k * q ≤ x := Nat.le_of_mul_le_mul_left hle_mul hm_pos
  refine ⟨x - k * q, ?_⟩
  rw [Nat.mul_sub]
  omega

theorem odd_dvd_cancel_pow_two (m : Nat) (hm : m % 2 = 1) :
    ∀ (a x : Nat), m ∣ (2 ^ a * x) → m ∣ x
  | 0, x, hdvd => by
      have h1 : 2 ^ 0 * x = x := Nat.one_mul x
      rw [h1] at hdvd
      exact hdvd
  | a + 1, x, hdvd => by
      have hstep : 2 ^ (a + 1) * x = 2 ^ a * (2 * x) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hstep] at hdvd
      have hx2 : m ∣ 2 * x := odd_dvd_cancel_pow_two m hm a (2 * x) hdvd
      exact odd_dvd_cancel_two m x hm hx2

theorem single_hit_within_multiplicative_order (m T n l1 l2 : Nat)
    (hm_odd : m % 2 = 1) (hm_gt1 : 1 < m)
    (hord : ∀ d : Nat, 1 ≤ d → d < T → (2 ^ d) % m ≠ 1)
    (hlt : l1 < l2) (hwin : l2 - l1 < T) (hsub : 2 ^ l2 ≤ n)
    (h1 : m ∣ (n - 2 ^ l1)) (h2 : m ∣ (n - 2 ^ l2)) :
    False := by
  let d := l2 - l1
  have hd1 : 1 ≤ d := by omega
  have hdT : d < T := hwin
  have hl2_eq : l2 = l1 + d := by omega
  have hpow_lt : 2 ^ l1 < 2 ^ l2 := pow_two_strict_mono hlt
  have hdiff_eq : (n - 2 ^ l1) - (n - 2 ^ l2) = 2 ^ l2 - 2 ^ l1 := by omega
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  have hq2_le : m * q2 ≤ m * q1 := by omega
  have hle_q : q2 ≤ q1 := Nat.le_of_mul_le_mul_left hq2_le (by omega)
  have hdvd_diff : m ∣ (2 ^ l2 - 2 ^ l1) := by
    refine ⟨q1 - q2, ?_⟩
    rw [Nat.mul_sub]
    omega
  have hfactor : 2 ^ l2 - 2 ^ l1 = 2 ^ l1 * (2 ^ d - 1) := by
    rw [hl2_eq, Nat.pow_add, Nat.mul_sub, Nat.mul_one]
  rw [hfactor] at hdvd_diff
  have hdvd_ord : m ∣ (2 ^ d - 1) := odd_dvd_cancel_pow_two m hm_odd l1 (2 ^ d - 1) hdvd_diff
  rcases hdvd_ord with ⟨q, hq⟩
  have hpow_d_pos : 1 ≤ 2 ^ d := pow_two_pos d
  have hpow_eq : 2 ^ d = 1 + m * q := by omega
  have hmod1 : (2 ^ d) % m = 1 := by
    rw [hpow_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm_gt1]
  exact hord d hd1 hdT hmod1

end AlpLab.Erdos11

#print axioms AlpLab.Erdos11.sub_pow_two_mod_four_eq
#print axioms AlpLab.Erdos11.sub_two_not_dvd_four_of_odd
#print axioms AlpLab.Erdos11.not_four_dvd_of_all_odd_pos
#print axioms AlpLab.Erdos11.pow_two_period_mod_twentyfive
#print axioms AlpLab.Erdos11.mod_thirty_eq_fifteen_of_twenty_initial_squarefree
#print axioms AlpLab.Erdos11.mod_sixty_eq_fifteen_of_twenty_initial_r0_squarefree
#print axioms AlpLab.Erdos11.single_hit_within_multiplicative_order
