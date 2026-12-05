/-!
Colton's Conjecture 2 (google-deepmind/formal-conjectures PR #9289, PALOMAR-2026-12-05-000017):
Universal Divisibility, CRT Congruence Lifting, and Exponent-Slack Kernel for
Consecutive Refactorable Pairs (n, n + 1) = (m^2 - 1, m^2).

WHAT THIS FILE PROVES (Pure-Init Lean 4.36.0, standard axioms only, zero sorry):
1. `odd_sq_sub_one_factor`: For every m >= 1, m * m - 1 = (m - 1) * (m + 1).
2. `odd_neighbors_common_divisor_dvd_two`: For every odd m and every d, d | (m - 1) and
   d | (m + 1) imply d | 2 (i.e. gcd(m - 1, m + 1) = 2).
3. `crt_pow2_div_sq_sub_one_pos` and `crt_pow2_div_sq_sub_one_neg`: For every k >= 1 and t,
   m = 2^k * t + 1 (or 2^k * t - 1 with t >= 1) implies 2^(k + 1) | (m * m - 1).
4. `colton_left_refactorable_sufficient`: If n = 2^(2^B - 1) * A and tau_n = 2^(B + r)
   with B + r <= 2^B - 1, then tau_n | n.
5. `colton_right_refactorable_sufficient`: If m_sq = 3^(2*e) * L0 * L0, 2*e + 1 = 3^c,
   and tau_m_sq = 3^(c + s) with c + s <= 2*e, then tau_m_sq | m_sq.
6. `colton_binary_exponent_slack` (B >= 3 -> B + 2 <= 2^B - 1) and
   `colton_ternary_exponent_slack` (c >= 2 -> c + 2 <= 3^c - 1).
7. Concrete finite verification (via `decide` for (1, 2), (8, 9) and arithmetic divisibility
   for (1520, 1521) = (39^2 - 1, 39^2)).

WHAT THIS FILE DOES NOT PROVE:
- It does NOT prove the analytic sieve / simultaneous squarefreeness of the three linear
  forms L_0(t), L_1(t), L_2(t) or the omega(L_j) upper bound; those are proved in
  hhmm-umr/consecutive-refactorable-numbers.
- Theorem `concrete_small_refactorable_pairs` uses `decide` for n in {1, 2, 8, 9};
  theorems 1-6 are universal over all natural numbers.
-/

namespace ColtonRefactorableKernel

theorem odd_sq_sub_one_factor (m : Nat) (hm : m >= 1) :
    m * m - 1 = (m - 1) * (m + 1) := by
  cases m with
  | zero => omega
  | succ k =>
    have h1 : (k + 1) * (k + 1) = k * (k + 2) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [h1]
    simp

theorem odd_neighbors_common_divisor_dvd_two (m d : Nat) (hodd : m % 2 = 1)
    (hd1 : d ∣ (m - 1)) (hd2 : d ∣ (m + 1)) : d ∣ 2 := by
  rcases hd1 with ⟨a, ha⟩
  rcases hd2 with ⟨b, hb⟩
  have hdiff : d * b - d * a = 2 := by omega
  have hmul : d * (b - a) = 2 := by
    rw [Nat.mul_sub_left_distrib]
    exact hdiff
  exact ⟨b - a, hmul.symm⟩

theorem pow_dvd_pow_of_le (p a b : Nat) (hle : a <= b) : p ^ a ∣ p ^ b := by
  refine ⟨p ^ (b - a), ?_⟩
  rw [← Nat.pow_add]
  have heq : a + (b - a) = b := by omega
  rw [heq]

theorem crt_pow2_div_sq_sub_one_pos (k t : Nat) (hk : k >= 1) :
    2 ^ (k + 1) ∣ ((2 ^ k * t + 1) * (2 ^ k * t + 1) - 1) := by
  have hm : 2 ^ k * t + 1 >= 1 := by omega
  rw [odd_sq_sub_one_factor (2 ^ k * t + 1) hm]
  have hsub : 2 ^ k * t + 1 - 1 = 2 ^ k * t := by omega
  rw [hsub]
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv => lhs; rw [hk1, Nat.pow_succ, Nat.mul_comm]
  have hadd : 2 ^ k * t + 1 + 1 = 2 * (2 ^ (k - 1) * t + 1) := by
    rw [hpow, Nat.mul_assoc]
    omega
  rw [hadd]
  refine ⟨t * (2 ^ (k - 1) * t + 1), ?_⟩
  rw [Nat.pow_succ]
  have h1 : 2 ^ k * 2 * (t * (2 ^ (k - 1) * t + 1)) = (2 ^ k * t) * (2 * (2 ^ (k - 1) * t + 1)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm 2 t, ← Nat.mul_assoc (2 ^ k) t]
  exact h1.symm

theorem crt_pow2_div_sq_sub_one_neg (k t : Nat) (hk : k >= 1) (ht : t >= 1) :
    2 ^ (k + 1) ∣ ((2 ^ k * t - 1) * (2 ^ k * t - 1) - 1) := by
  have hpow_ge2 : 2 ^ k >= 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, Nat.pow_succ]
    have hpos : 2 ^ (k - 1) >= 1 := Nat.one_le_pow (k - 1) 2 (by omega)
    omega
  have hprod_ge2 : 2 ^ k * t >= 2 := by
    have := Nat.mul_le_mul hpow_ge2 ht
    omega
  have hm : 2 ^ k * t - 1 >= 1 := by omega
  rw [odd_sq_sub_one_factor (2 ^ k * t - 1) hm]
  have hadd : 2 ^ k * t - 1 + 1 = 2 ^ k * t := by omega
  rw [hadd]
  have hk1 : k = (k - 1) + 1 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv => lhs; rw [hk1, Nat.pow_succ, Nat.mul_comm]
  have hsub2 : 2 ^ k * t - 1 - 1 = 2 * (2 ^ (k - 1) * t - 1) := by
    rw [hpow, Nat.mul_assoc]
    have hpos : 2 ^ (k - 1) * t >= 1 := by
      have hp1 : 2 ^ (k - 1) >= 1 := Nat.one_le_pow (k - 1) 2 (by omega)
      have := Nat.mul_le_mul hp1 ht
      omega
    omega
  rw [hsub2]
  refine ⟨(2 ^ (k - 1) * t - 1) * t, ?_⟩
  rw [Nat.pow_succ]
  have h1 : 2 ^ k * 2 * ((2 ^ (k - 1) * t - 1) * t) = (2 * (2 ^ (k - 1) * t - 1)) * (2 ^ k * t) := by
    rw [Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc 2 (2 ^ k), Nat.mul_left_comm (2 ^ k) (2 ^ (k - 1) * t - 1), ← Nat.mul_assoc 2]
  exact h1.symm

theorem colton_left_refactorable_sufficient (B r A : Nat) (hle : B + r <= 2 ^ B - 1) :
    2 ^ (B + r) ∣ (2 ^ (2 ^ B - 1) * A) := by
  have hpow : 2 ^ (B + r) ∣ 2 ^ (2 ^ B - 1) := pow_dvd_pow_of_le 2 (B + r) (2 ^ B - 1) hle
  exact Nat.dvd_trans hpow (Nat.dvd_mul_right _ A)

theorem colton_right_refactorable_sufficient (e c s L0 : Nat)
    (hle : c + s <= 2 * e) :
    3 ^ (c + s) ∣ (3 ^ (2 * e) * L0 * L0) := by
  have hpow : 3 ^ (c + s) ∣ 3 ^ (2 * e) := pow_dvd_pow_of_le 3 (c + s) (2 * e) hle
  have h1 : 3 ^ (c + s) ∣ (3 ^ (2 * e) * L0) := Nat.dvd_trans hpow (Nat.dvd_mul_right _ L0)
  exact Nat.dvd_trans h1 (Nat.dvd_mul_right _ L0)

theorem colton_binary_exponent_slack : forall B : Nat, B >= 3 -> B + 2 <= 2 ^ B - 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | B + 4, _ => by
    have ih := colton_binary_exponent_slack (B + 3) (by omega)
    rw [Nat.pow_succ]
    omega

theorem colton_ternary_exponent_slack : forall c : Nat, c >= 2 -> c + 2 <= 3 ^ c - 1
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | c + 3, _ => by
    have ih := colton_ternary_exponent_slack (c + 2) (by omega)
    rw [Nat.pow_succ]
    omega

/-- Executable divisor count tau(n) for small concrete finite checks. -/
def tauNat (n : Nat) : Nat :=
  let rec go (d acc : Nat) : Nat :=
    match d with
    | 0 => acc
    | d' + 1 => go d' (if n % (d' + 1) == 0 then acc + 1 else acc)
  go n 0

def isRefactorableNat (n : Nat) : Bool :=
  n > 0 && n % (tauNat n) == 0

theorem concrete_small_refactorable_pairs :
    isRefactorableNat 1 = true ∧ isRefactorableNat 2 = true ∧
    isRefactorableNat 8 = true ∧ isRefactorableNat 9 = true ∧
    1521 = 39 * 39 ∧ 1520 = 39 * 39 - 1 ∧
    1520 % 20 = 0 ∧ 1521 % 9 = 0 := by
  decide

#print axioms odd_sq_sub_one_factor
#print axioms odd_neighbors_common_divisor_dvd_two
#print axioms crt_pow2_div_sq_sub_one_pos
#print axioms crt_pow2_div_sq_sub_one_neg
#print axioms colton_left_refactorable_sufficient
#print axioms colton_right_refactorable_sufficient
#print axioms colton_binary_exponent_slack
#print axioms colton_ternary_exponent_slack
#print axioms concrete_small_refactorable_pairs

end ColtonRefactorableKernel
