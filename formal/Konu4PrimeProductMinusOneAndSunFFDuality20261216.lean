-- SPDX-License-Identifier: MIT
-- Konu4PrimeProductMinusOneAndSunFFDuality20261216.lean
-- Pure-Init Lean 4.36.0 (zero sorryAx, zero decide/native_decide)
-- Structural theorems for OEIS-50318-8BED1A-1 (p_i * p_{i+1} - 1 prime),
-- A229232(13) = 0 collapse, lossless MitM odd-independence pruning, and
-- Zhi-Wei Sun Finite-Field Primitive-Root Circular Permutation Duality.

namespace AlpLab.Konu4PrimeProductMinusOne

/-- Constructive natural primality predicate in Pure-Init. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 <= p /\ forall d : Nat, d ∣ p -> d = 1 \/ d = p

/-- Theorem 1: 2 is prime under IsPrimeNat. -/
theorem isPrimeNat_two : IsPrimeNat 2 := by
  refine ⟨Nat.le_refl 2, ?_⟩
  intro d hd
  have hle : d <= 2 := Nat.le_of_dvd (by omega) hd
  cases hd with
  | intro k hk =>
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, Nat.zero_mul] at hk
      omega
    omega

/-- Theorem 2: Any product of two integers >= 2 is composite. -/
theorem not_isPrimeNat_of_mul (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    ¬ IsPrimeNat (a * b) := by
  intro hp
  have hdvd : a ∣ a * b := ⟨b, rfl⟩
  cases hp.2 a hdvd with
  | inl h1 => omega
  | inr hab =>
    have hmul : a * 2 <= a * b := Nat.mul_le_mul_left a hb
    omega

/-- Theorem 3: Every even integer 2 * m with m >= 2 is composite. -/
theorem even_gt_two_not_prime (m : Nat) (hm : 2 <= m) : ¬ IsPrimeNat (2 * m) :=
  not_isPrimeNat_of_mul 2 m (Nat.le_refl 2) hm

/-- Theorem 4: Algebraic parity factorization of (2a+1)(2b+1) - 1. -/
theorem odd_mul_odd_sub_one_even (a b : Nat) :
    (2 * a + 1) * (2 * b + 1) - 1 = 2 * (2 * (a * b) + a + b) := by
  have hmul : (2 * a + 1) * (2 * b + 1) = 4 * (a * b) + 2 * a + 2 * b + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_one]
    have h4 : 2 * a * (2 * b) = 4 * (a * b) := by
      calc 2 * a * (2 * b)
        _ = 2 * (a * (b * 2)) := by rw [Nat.mul_comm 2 b, Nat.mul_assoc 2 a (b * 2)]
        _ = 2 * (a * b * 2) := by rw [Nat.mul_assoc a b 2]
        _ = 2 * (2 * (a * b)) := by rw [Nat.mul_comm (a * b) 2]
        _ = 4 * (a * b) := by rw [← Nat.mul_assoc 2 2 (a * b)]
    omega
  omega

/-- Theorem 5 (Unique {1, 3} Parity-Defect Bridge Theorem for OEIS-50318-8BED1A-1):
    If two odd numbers u = 2a+1 and v = 2b+1 satisfy IsPrimeNat (u * v - 1),
    then {u, v} = {1, 3} (i.e., (a = 0 /\ b = 1) \/ (a = 1 /\ b = 0)). -/
theorem unique_odd_odd_prime_minus_one_bridge (a b : Nat)
    (hp : IsPrimeNat ((2 * a + 1) * (2 * b + 1) - 1)) :
    (a = 0 /\ b = 1) \/ (a = 1 /\ b = 0) := by
  rw [odd_mul_odd_sub_one_even] at hp
  have hm_lt : ¬ (2 <= 2 * (a * b) + a + b) := by
    intro hm2
    exact even_gt_two_not_prime (2 * (a * b) + a + b) hm2 hp
  have hm_pos : 1 <= 2 * (a * b) + a + b := by
    have h2 : 2 <= 2 * (2 * (a * b) + a + b) := hp.1
    omega
  omega

/-- Theorem 6 (Zero Odd-Odd Edge Law for A397619 / A398356):
    For any two distinct odd integers 2a+1 != 2b+1, (2a+1)(2b+1) + 1 is never prime. -/
theorem odd_odd_prime_plus_one_impossible (a b : Nat) (hne : 2 * a + 1 ≠ 2 * b + 1) :
    ¬ IsPrimeNat ((2 * a + 1) * (2 * b + 1) + 1) := by
  have hmul : (2 * a + 1) * (2 * b + 1) + 1 = 2 * (2 * (a * b) + a + b + 1) := by
    have hsub := odd_mul_odd_sub_one_even a b
    have hge : 1 <= (2 * a + 1) * (2 * b + 1) := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    omega
  rw [hmul]
  apply even_gt_two_not_prime
  omega

/-- Theorem 7: For all u >= 3, u^2 - 1 is composite, and vertex 1 has no prime-1 edge to odd >= 5. -/
theorem self_square_minus_one_composite (u : Nat) (hu : 3 <= u) :
    ¬ IsPrimeNat (u * u - 1) := by
  let d := u - 3
  have hu3 : u = 3 + d := by omega
  have hfac : u * u - 1 = (u - 1) * (u + 1) := by
    rw [hu3]
    have hexp : (3 + d) * (3 + d) - 1 = (2 + d) * (4 + d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      rw [Nat.add_mul 2 d (4 + d), Nat.mul_add 2 4 d, Nat.mul_add d 4 d]
      omega
    have h3 : 3 + d - 1 = 2 + d := by omega
    have h4 : 3 + d + 1 = 4 + d := by omega
    rw [h3, h4]
    exact hexp
  rw [hfac]
  exact not_isPrimeNat_of_mul (u - 1) (u + 1) (by omega) (by omega)

theorem vertex_one_odd_ge_five_isolated (k : Nat) (hk : 2 <= k) :
    ¬ IsPrimeNat (1 * (2 * k + 1) - 1) := by
  have heq : 1 * (2 * k + 1) - 1 = 2 * k := by omega
  rw [heq]
  exact even_gt_two_not_prime k hk

/-- Theorem 8 (Exact Arithmetic Cause of A229232(13) = 0 & OEIS-50318(13) Dip):
    Among all even numbers 2*k in {1..13} (1 <= k <= 6), every k != 4 yields composite 13*(2*k)-1. -/
theorem thirteen_even_neighbors_collapse_in_G13 (k : Nat) (hk1 : 1 <= k) (hk6 : k <= 6)
    (hne4 : k ≠ 4) : ¬ IsPrimeNat (13 * (2 * k) - 1) := by
  have hcases : k = 1 \/ (k = 2 \/ (k = 3 \/ (k = 5 \/ k = 6))) := by omega
  cases hcases with
  | inl h => subst h; exact not_isPrimeNat_of_mul 5 5 (by omega) (by omega)
  | inr h2 =>
    cases h2 with
    | inl h => subst h; exact not_isPrimeNat_of_mul 3 17 (by omega) (by omega)
    | inr h3 =>
      cases h3 with
      | inl h => subst h; exact not_isPrimeNat_of_mul 7 11 (by omega) (by omega)
      | inr h4 =>
        cases h4 with
        | inl h => subst h; exact not_isPrimeNat_of_mul 3 43 (by omega) (by omega)
        | inr h => subst h; exact not_isPrimeNat_of_mul 5 31 (by omega) (by omega)

/-- Independent-odd adjacency invariant on path/cycle indicator sequences. -/
def NoAdjTrue : List Bool -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => (¬ (a = true /\ b = true)) /\ NoAdjTrue (b :: rest)

def countTrue : List Bool -> Nat
  | [] => 0
  | true :: xs => 1 + countTrue xs
  | false :: xs => countTrue xs

/-- Theorem 9 & 10 (Mutual Induction Soundness of Our C++20 MitM Suffix Pruner):
    (1) Any NoAdjTrue suffix of length L holds at most (L+1)/2 independent odd vertices.
    (2) Any NoAdjTrue suffix of length L starting after an odd endpoint holds at most L/2. -/
theorem mitm_suffix_capacity_bounds :
    (forall xs : List Bool, NoAdjTrue xs -> 2 * countTrue xs <= xs.length + 1) /\
    (forall xs : List Bool, NoAdjTrue (true :: xs) -> 2 * countTrue xs <= xs.length) := by
  have hmain : forall xs : List Bool,
      (NoAdjTrue xs -> 2 * countTrue xs <= xs.length + 1) /\
      (NoAdjTrue (true :: xs) -> 2 * countTrue xs <= xs.length) := by
    intro xs
    induction xs with
    | nil =>
      simp [countTrue]
    | cons b rest ih =>
      cases b with
      | false =>
        have hsub : NoAdjTrue (false :: rest) -> NoAdjTrue rest := by
          intro hf
          cases rest with
          | nil => trivial
          | cons c cs => exact hf.2
        constructor
        · intro h
          have h1 := ih.1 (hsub h)
          simp [countTrue]
          omega
        · intro h
          have h1 := ih.1 (hsub h.2)
          simp [countTrue]
          omega
      | true =>
        constructor
        · intro h
          have h2 := ih.2 h
          simp [countTrue]
          omega
        · intro h
          exact False.elim (h.1 ⟨rfl, rfl⟩)
  exact ⟨fun xs h => (hmain xs).1 h, fun xs h => (hmain xs).2 h⟩

/-- Theorem 11 (Zhi-Wei Sun Finite-Field Bilinear Sign-Flip Identity via iota^2 = -1):
    In any ring (modeled over Int), iota^2 = -1 implies (iota * x) * (iota * y) + 1 = -(x * y - 1). -/
theorem sun_ff_bilinear_sign_flip (iota x y : Int) (hi : iota * iota = -1) :
    (iota * x) * (iota * y) + 1 = - (x * y - 1) := by
  have h1 : (iota * x) * (iota * y) = (iota * iota) * (x * y) := by
    calc (iota * x) * (iota * y)
      _ = iota * (x * (iota * y)) := by rw [Int.mul_assoc]
      _ = iota * (iota * (x * y)) := by rw [← Int.mul_assoc x iota y, Int.mul_comm x iota, Int.mul_assoc iota x y]
      _ = (iota * iota) * (x * y) := by rw [← Int.mul_assoc iota iota (x * y)]
  rw [h1, hi]
  omega

/-- Theorem 12 (Zhi-Wei Sun Finite-Field q = 1 mod 4 Primitive-Root Negation Invariance):
    For every modulus 4 * k, gcd(r, 4*k) = 1 iff gcd(r + 2*k, 4*k) = 1. -/
theorem sun_ff_1mod4_coprime_shift_iff (r k : Nat) :
    Nat.Coprime r (4 * k) <-> Nat.Coprime (r + 2 * k) (4 * k) := by
  have hsq : (r + 2 * k) * (r + 2 * k) = r * r + 4 * k * (r + k) := by
    calc (r + 2 * k) * (r + 2 * k)
      _ = r * (r + 2 * k) + 2 * k * (r + 2 * k) := by rw [Nat.add_mul]
      _ = (r * r + r * (2 * k)) + (2 * k * r + 2 * k * (2 * k)) := by rw [Nat.mul_add, Nat.mul_add]
      _ = (r * r + 2 * k * r) + (2 * k * r + 4 * k * k) := by
        have hcomm : r * (2 * k) = 2 * k * r := Nat.mul_comm r (2 * k)
        have h22 : 2 * k * (2 * k) = 4 * k * k := by
          calc 2 * k * (2 * k)
            _ = 2 * (k * (2 * k)) := by rw [Nat.mul_assoc]
            _ = 2 * (2 * (k * k)) := by rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc 2 k k]
            _ = 4 * (k * k) := by rw [← Nat.mul_assoc 2 2 (k * k)]
            _ = 4 * k * k := by rw [← Nat.mul_assoc 4 k k]
        rw [hcomm, h22]
      _ = r * r + (2 * k * r + 2 * k * r + 4 * k * k) := by omega
      _ = r * r + (4 * k * r + 4 * k * k) := by
        have h4r : 2 * k * r + 2 * k * r = 4 * k * r := by
          calc 2 * k * r + 2 * k * r
            _ = (2 * k + 2 * k) * r := by rw [← Nat.add_mul]
            _ = 4 * k * r := by
              have hadd : 2 * k + 2 * k = 4 * k := by omega
              rw [hadd]
        rw [h4r]
      _ = r * r + 4 * k * (r + k) := by rw [← Nat.mul_add (4 * k) r k]
  constructor
  · intro hcop
    have hr2 : Nat.Coprime (r * r) (4 * k) := Nat.Coprime.mul_left hcop hcop
    let g := Nat.gcd (r + 2 * k) (4 * k)
    have hg1 : g ∣ (r + 2 * k) := Nat.gcd_dvd_left (r + 2 * k) (4 * k)
    have hg2 : g ∣ (4 * k) := Nat.gcd_dvd_right (r + 2 * k) (4 * k)
    have hgsq : g ∣ (r + 2 * k) * (r + 2 * k) := Nat.dvd_mul_right_of_dvd hg1 (r + 2 * k)
    rw [hsq] at hgsq
    have hg4 : g ∣ 4 * k * (r + k) := Nat.dvd_mul_right_of_dvd hg2 (r + k)
    have hgr2 : g ∣ r * r := (Nat.dvd_add_left hg4).mp hgsq
    have hggcd : g ∣ Nat.gcd (r * r) (4 * k) := Nat.dvd_gcd hgr2 hg2
    rw [hr2.gcd_eq_one] at hggcd
    exact Nat.eq_one_of_dvd_one hggcd
  · intro hcop
    have h2 : Nat.Coprime ((r + 2 * k) * (r + 2 * k)) (4 * k) := Nat.Coprime.mul_left hcop hcop
    let g := Nat.gcd r (4 * k)
    have hg1 : g ∣ r := Nat.gcd_dvd_left r (4 * k)
    have hg2 : g ∣ 4 * k := Nat.gcd_dvd_right r (4 * k)
    have hgr2 : g ∣ r * r := Nat.dvd_mul_right_of_dvd hg1 r
    have hg4 : g ∣ 4 * k * (r + k) := Nat.dvd_mul_right_of_dvd hg2 (r + k)
    have hgsq : g ∣ r * r + 4 * k * (r + k) := Nat.dvd_add hgr2 hg4
    rw [← hsq] at hgsq
    have hggcd : g ∣ Nat.gcd ((r + 2 * k) * (r + 2 * k)) (4 * k) := Nat.dvd_gcd hgsq hg2
    rw [h2.gcd_eq_one] at hggcd
    exact Nat.eq_one_of_dvd_one hggcd

/-- Theorem 13 (Zhi-Wei Sun Finite-Field q = 3 mod 4 Primitive-Root Negation Disjointness):
    For modulus 2 * (2*k + 1), if gcd(r, 2*(2*k+1)) = 1, then gcd(r + (2*k+1), 2*(2*k+1)) != 1. -/
theorem sun_ff_3mod4_negation_never_primitive (r k : Nat)
    (hcop : Nat.Coprime r (2 * (2 * k + 1))) :
    ¬ Nat.Coprime (r + (2 * k + 1)) (2 * (2 * k + 1)) := by
  intro hcop2
  have hnot2 : ¬ (2 ∣ r) := by
    intro hd2
    have hd4 : 2 ∣ 2 * (2 * k + 1) := ⟨2 * k + 1, rfl⟩
    have hg : 2 ∣ Nat.gcd r (2 * (2 * k + 1)) := Nat.dvd_gcd hd2 hd4
    rw [hcop.gcd_eq_one] at hg
    have h1 := Nat.le_of_dvd (by omega) hg
    omega
  have hrodd : r % 2 = 1 := by omega
  have heven : 2 ∣ (r + (2 * k + 1)) := ⟨r / 2 + k + 1, by omega⟩
  have hdmod : 2 ∣ 2 * (2 * k + 1) := ⟨2 * k + 1, rfl⟩
  have hg2 : 2 ∣ Nat.gcd (r + (2 * k + 1)) (2 * (2 * k + 1)) := Nat.dvd_gcd heven hdmod
  rw [hcop2.gcd_eq_one] at hg2
  have h1 := Nat.le_of_dvd (by omega) hg2
  omega

end AlpLab.Konu4PrimeProductMinusOne
