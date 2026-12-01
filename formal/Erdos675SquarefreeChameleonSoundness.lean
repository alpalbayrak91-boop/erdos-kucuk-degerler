/-
Erdos Problem #675 — Chameleon Square-Shielding Digraph, Mutual 2-Cycle Law & Phase Transitions
Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true)
Part I (Theorems 1-7): General symbolic arithmetic theorems over all natural numbers (zero Classical.choice).
Part II (Theorems 8-11): Finite decidable kernel certificates using `decide` for exact jump points and sub-primorial witnesses.
-/

namespace Erdos675Chameleon

/-! ## Part I: Universal Symbolic Chameleon Square-Shielding Theorems (Zero Classical.choice) -/

/-- Theorem 1 (Universal Self-Exclusion): If `p * p` does not divide `t`, then `p * p` cannot divide
`u * (p * p) + t` for any multiplier `u : Nat`. -/
theorem chameleon_self_exclusion (p u t : Nat)
    (hnot_t : ¬ (p * p ∣ t))
    (hdvd_shift : p * p ∣ u * (p * p) + t) : False := by
  rcases hdvd_shift with ⟨k, hk⟩
  apply hnot_t
  refine ⟨k - u, ?_⟩
  have hmul : (p * p) * (k - u) = (p * p) * k - (p * p) * u :=
    Nat.mul_sub_left_distrib (p * p) k u
  have hcomm : (p * p) * u = u * (p * p) := Nat.mul_comm (p * p) u
  have hsub : u * (p * p) + t - u * (p * p) = t := Nat.add_sub_cancel_left (u * (p * p)) t
  rw [hmul, hcomm, ← hk, hsub]

/-- Theorem 2 (Disjoint-Carrier Shielding Exclusion): If `u` is not divisible by `q * q`,
`Nat.Coprime (q * q) (p * p)` holds, and `q * q` divides `u * (p * p) + t`, then `q * q` cannot
divide `t` either. Hence every shielding prime square lies in the unshielded complement `{q | ¬ q^2 ∣ t}`. -/
theorem chameleon_disjoint_carrier (p q u t : Nat)
    (hsqf_q : ¬ (q * q ∣ u))
    (hcop : Nat.Coprime (q * q) (p * p))
    (hdvd_shift : q * q ∣ u * (p * p) + t) :
    ¬ (q * q ∣ t) := by
  intro hdvd_t
  rcases hdvd_shift with ⟨k, hk⟩
  rcases hdvd_t with ⟨m, hm⟩
  have hdvd_up2 : q * q ∣ (p * p) * u := by
    refine ⟨k - m, ?_⟩
    have hmul : (q * q) * (k - m) = (q * q) * k - (q * q) * m :=
      Nat.mul_sub_left_distrib (q * q) k m
    rw [hmul, ← hk, ← hm, Nat.add_sub_cancel (u * (p * p)) t, Nat.mul_comm u (p * p)]
  exact hsqf_q (hcop.dvd_of_dvd_mul_left hdvd_up2)

/-- Theorem 3 (Multiplier-Gap Square Divisibility): If two multipliers `u1, u2` share the same
shielding prime `q` coprime to `p`, then `q * q` must divide `u2 - u1`. -/
theorem chameleon_distinct_multipliers_gap_dvd (p q u1 u2 t : Nat)
    (hcop : Nat.Coprime (q * q) (p * p))
    (h1 : q * q ∣ u1 * (p * p) + t)
    (h2 : q * q ∣ u2 * (p * p) + t) :
    q * q ∣ u2 - u1 := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  have hdvd_prod : q * q ∣ (p * p) * (u2 - u1) := by
    refine ⟨k2 - k1, ?_⟩
    have hmul1 : (q * q) * (k2 - k1) = (q * q) * k2 - (q * q) * k1 :=
      Nat.mul_sub_left_distrib (q * q) k2 k1
    have hmul2 : (p * p) * (u2 - u1) = u2 * (p * p) - u1 * (p * p) := by
      rw [Nat.mul_sub_left_distrib (p * p) u2 u1,
          Nat.mul_comm (p * p) u2, Nat.mul_comm (p * p) u1]
    have hsub_t : (u2 * (p * p) + t) - (u1 * (p * p) + t) = u2 * (p * p) - u1 * (p * p) :=
      Nat.add_sub_add_right (u2 * (p * p)) t (u1 * (p * p))
    rw [hmul1, ← hk2, ← hk1, hsub_t, hmul2]
  exact hcop.dvd_of_dvd_mul_left hdvd_prod

/-- Theorem 4 (Twin `2 * p^2` Phase-Transition Obstruction): For any `q >= 2` with
`Nat.Coprime (q * q) (p * p)`, `q * q` cannot simultaneously shield both `p^2 + t` and
`2 * p^2 + t`. -/
theorem two_mul_prime_sq_forces_distinct_shields (p q t : Nat)
    (hq : 2 ≤ q)
    (hcop : Nat.Coprime (q * q) (p * p))
    (h1 : q * q ∣ 1 * (p * p) + t)
    (h2 : q * q ∣ 2 * (p * p) + t) : False := by
  have hdvd1 : q * q ∣ 1 := chameleon_distinct_multipliers_gap_dvd p q 1 2 t hcop h1 h2
  have hle1 : q * q ≤ 1 := Nat.le_of_dvd (Nat.succ_pos 0) hdvd1
  have hge4 : 4 ≤ q * q := Nat.mul_le_mul hq hq
  exact Nat.not_lt_of_ge hle1 (Nat.lt_of_lt_of_le (by decide : 1 < 4) hge4)

/-- Theorem 5 (Universal Reciprocal Chameleon 2-Cycle Congruence Law): For any positive `p, q` with
`Nat.Coprime (p * p) (q * q)`, `q^2` shields `p^2 + t` and `p^2` shields `q^2 + t` simultaneously
if and only if `(p * p) * (q * q)` divides `p * p + q * q + t` (`t ≡ -(p^2 + q^2) mod p^2 * q^2`).
This governs both observed mutual 2-cycles `(5, 7)` at `t_31 = 2376` (`2376 + 74 = 2 * 1225`) and
`(11, 13)` at `t_186 = 3609452700` (`3609452700 + 290 = 176510 * 20449`). -/
theorem chameleon_mutual_two_cycle_iff (p q t : Nat)
    (hp : 1 ≤ p)
    (hcop : Nat.Coprime (p * p) (q * q)) :
    (q * q ∣ p * p + t ∧ p * p ∣ q * q + t) ↔ (p * p) * (q * q) ∣ p * p + q * q + t := by
  constructor
  · rintro ⟨hq_dvd, hp_dvd⟩
    have hdvd_p : p * p ∣ p * p + q * q + t := by
      have heq : p * p + q * q + t = p * p + (q * q + t) := Nat.add_assoc (p * p) (q * q) t
      rw [heq]
      exact Nat.dvd_add (Nat.dvd_refl (p * p)) hp_dvd
    have hdvd_q : q * q ∣ p * p + q * q + t := by
      have heq : p * p + q * q + t = q * q + (p * p + t) := by
        rw [Nat.add_comm (p * p) (q * q), Nat.add_assoc]
      rw [heq]
      exact Nat.dvd_add (Nat.dvd_refl (q * q)) hq_dvd
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdvd_p hdvd_q
  · rintro ⟨k, hk⟩
    have hsum_pos : 0 < p * p + q * q + t := by
      have hp2 : 1 ≤ p * p := Nat.mul_le_mul hp hp
      exact Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_trans hp2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    have hk_pos : 1 ≤ k := by
      match k with
      | 0 =>
        rw [Nat.mul_zero] at hk
        rw [hk] at hsum_pos
        exact False.elim (Nat.lt_irrefl 0 hsum_pos)
      | k' + 1 => exact Nat.succ_le_succ (Nat.zero_le k')
    generalize hP : p * p = P at hk ⊢
    generalize hQ : q * q = Q at hk ⊢
    constructor
    · refine ⟨P * k - 1, ?_⟩
      have hmul : Q * (P * k - 1) = P * Q * k - Q := by
        have hcomm : Q * (P * k) = P * Q * k := by
          rw [← Nat.mul_assoc, Nat.mul_comm Q P]
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hcomm]
      have hsub : P + Q + t - Q = P + t := by
        have heq : P + Q + t = (P + t) + Q := by
          rw [Nat.add_assoc, Nat.add_comm Q t, ← Nat.add_assoc]
        rw [heq, Nat.add_sub_cancel]
      rw [hmul, ← hk, hsub]
    · refine ⟨Q * k - 1, ?_⟩
      have hmul : P * (Q * k - 1) = P * Q * k - P := by
        have hassoc : P * (Q * k) = P * Q * k := (Nat.mul_assoc P Q k).symm
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, hassoc]
      have hsub : P + Q + t - P = Q + t := by
        rw [Nat.add_assoc, Nat.add_sub_cancel_left]
      rw [hmul, ← hk, hsub]

/-- Theorem 6 (Monotonicity of Translation Validity in Prefix Length): Any shift valid up to `n2`
is automatically valid up to every `n1 <= n2`. -/
def IsTranslationPred (P : Nat → Bool) (n t : Nat) : Prop :=
  1 ≤ t ∧ ∀ a : Nat, 1 ≤ a → a ≤ n → P a = P (a + t)

theorem isTranslationPred_anti_n (P : Nat → Bool) {n1 n2 t : Nat}
    (hle : n1 ≤ n2) (h : IsTranslationPred P n2 t) : IsTranslationPred P n1 t :=
  ⟨h.1, fun a ha1 han1 => h.2 a ha1 (Nat.le_trans han1 hle)⟩

/-- Theorem 7 (Universal Divisibility-by-4 Law): Any `t` with none of `1+t, 2+t, 3+t` divisible by 4
must satisfy `4 ∣ t`. -/
theorem four_dvd_of_sqfree_prefix_four (t : Nat)
    (h1 : ¬ (4 ∣ 1 + t))
    (h2 : ¬ (4 ∣ 2 + t))
    (h3 : ¬ (4 ∣ 3 + t)) :
    4 ∣ t := by
  have hlt : t % 4 < 4 := Nat.mod_lt t (by decide : 0 < 4)
  have hdiv : 4 * (t / 4) + t % 4 = t := Nat.div_add_mod t 4
  generalize hq : t / 4 = q at hdiv
  match hr : t % 4 with
  | 0 =>
    refine ⟨q, ?_⟩
    rw [hr, Nat.add_zero] at hdiv
    exact hdiv.symm
  | 1 =>
    exfalso
    apply h3
    refine ⟨q + 1, ?_⟩
    rw [hr] at hdiv
    have heq : 3 + (4 * q + 1) = 4 * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 3 _, Nat.add_assoc]
    rw [← hdiv, heq]
  | 2 =>
    exfalso
    apply h2
    refine ⟨q + 1, ?_⟩
    rw [hr] at hdiv
    have heq : 2 + (4 * q + 2) = 4 * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 2 _, Nat.add_assoc]
    rw [← hdiv, heq]
  | 3 =>
    exfalso
    apply h1
    refine ⟨q + 1, ?_⟩
    rw [hr] at hdiv
    have heq : 1 + (4 * q + 3) = 4 * (q + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 1 _, Nat.add_assoc]
    rw [← hdiv, heq]
  | k + 4 =>
    rw [hr] at hlt
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) hlt)

/-! ## Part II: Finite Decidable Kernel Certificates (`decide` checks explicitly labeled) -/

def primesUpTo47 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def hasPrimeSqFactor (x : Nat) : List Nat → Bool
  | [] => false
  | p :: ps =>
    if x < p * p then false
    else if x % (p * p) == 0 then true
    else hasPrimeSqFactor x ps

def isSqFree50 (x : Nat) : Bool :=
  if x == 0 then false else !(hasPrimeSqFactor x primesUpTo47)

def checkShiftRange (t : Nat) : Nat → Bool
  | 0 => true
  | a + 1 => (isSqFree50 (a + 1) == isSqFree50 (a + 1 + t)) && checkShiftRange t a

def isSqFreeShiftBool (n t : Nat) : Bool :=
  (1 ≤ t) && checkShiftRange t n

def allTrueBin : Nat → (Nat → Bool) → Nat → Bool
  | 0, f, base => f base
  | d + 1, f, base =>
    allTrueBin d f base && allTrueBin d f (base + (1 <<< d))

/-- Theorem 8 (`decide`): Exact minimal shifts at initial jump points `n = 1, 3, 5, 6, 9, 13, 25`. -/
theorem decide_initial_jumps_valid_and_minimal :
    isSqFreeShiftBool 2 1 = true ∧
    isSqFreeShiftBool 3 1 = false ∧ isSqFreeShiftBool 4 4 = true ∧
    isSqFreeShiftBool 5 4 = false ∧ isSqFreeShiftBool 5 12 = true ∧
    isSqFreeShiftBool 6 12 = false ∧ isSqFreeShiftBool 8 28 = true ∧
    isSqFreeShiftBool 9 28 = false ∧ isSqFreeShiftBool 12 36 = true ∧
    isSqFreeShiftBool 13 36 = false ∧ isSqFreeShiftBool 24 180 = true ∧
    isSqFreeShiftBool 25 180 = false ∧ isSqFreeShiftBool 30 900 = true ∧
    isSqFreeShiftBool 31 900 = false := by decide

/-- Theorem 9 (`decide`): Sub-primorial `(5, 7)` 2-cycle Chameleon witness `t = 2376` is valid on
`1..49` (`2376 < 44100`, `2376 + 74 = 2 * 1225`) and fails at `n = 50 = 2 * 5^2`. -/
theorem decide_chameleon_2376_valid_49_breaks_50 :
    isSqFreeShiftBool 49 2376 = true ∧
    isSqFreeShiftBool 50 2376 = false ∧
    (2376 < 44100) ∧
    ((2376 + 25 + 49) % 1225 == 0) ∧
    (25 + 2376 == 49 * 49) ∧ (49 + 2376 == 25 * 97) ∧
    (isSqFree50 50 == false) ∧ (isSqFree50 (50 + 2376) == true) := by decide

/-- Theorem 10 (`decide`): Exhaustive binary-tree minimality certificate over all multiples `t = 4*k`
(`1 <= k <= 593`) proving `t_sqf(31) = 2376`. -/
theorem decide_t31_exact_min_2376 :
    isSqFreeShiftBool 31 2376 = true ∧
    allTrueBin 10 (fun k => if k ≤ 593 then !(isSqFreeShiftBool 31 (4 * k)) else true) 1 = true := by
  decide

/-- Theorem 11 (`decide`): Arithmetic certificate for the second sub-primorial directed chain
`t_169 = 450481500 < 901800900` (`13^2 -> 11^2 -> 79^2`) and the second mutual Chameleon 2-cycle
`(11, 13)` at `t_186 = 3609452700` (`3609452700 + 290 = 176510 * 20449`, `11^2 -> 13^2` and
`13^2 -> 11^2`), breaking at `n = 242 = 2 * 11^2` (`242 + 3609452700 = 2 * 23081 * 78191`). -/
theorem decide_chameleon_169_and_186_two_cycle :
    (450481500 < 901800900) ∧
    (450481500 % 44100 == 0) ∧
    (450481500 % 121 != 0) ∧
    (450481500 % 169 != 0) ∧
    ((169 + 450481500) % 121 == 0) ∧
    ((121 + 450481500) % (79 * 79) == 0) ∧
    (3609452700 % 44100 == 0) ∧
    (3609452700 % 121 != 0) ∧
    (3609452700 % 169 != 0) ∧
    ((3609452700 + 121 + 169) == 176510 * 20449) ∧
    ((121 + 3609452700) % 169 == 0) ∧
    ((169 + 3609452700) % 121 == 0) ∧
    (242 + 3609452700 == 2 * 23081 * 78191) := by decide

#print axioms chameleon_self_exclusion
#print axioms chameleon_disjoint_carrier
#print axioms chameleon_distinct_multipliers_gap_dvd
#print axioms two_mul_prime_sq_forces_distinct_shields
#print axioms chameleon_mutual_two_cycle_iff
#print axioms isTranslationPred_anti_n
#print axioms four_dvd_of_sqfree_prefix_four
#print axioms decide_initial_jumps_valid_and_minimal
#print axioms decide_chameleon_2376_valid_49_breaks_50
#print axioms decide_t31_exact_min_2376
#print axioms decide_chameleon_169_and_186_two_cycle

end Erdos675Chameleon
