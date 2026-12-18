/-
MersenneCayleyDiffFreeSoundness20261217.lean
Clean-room Pure-Init Lean 4 structural theorems for OEIS-02345-3FA08A-1:
Maximum size alpha_{2^k - 1}(Z/nZ) of a subset of Z/nZ avoiding all modular
Mersenne differences 2^k - 1 (mod n) for k >= 1.

Package: FLEX-202612121947-E33795 (CARBON COI=0 Blind Referee Audit)
Author: Alp Albayrak (ORCID: 0009-0008-9737-4477)
No sorry, no custom axioms, no decide finite-table shortcuts, zero ASCII-36.
-/

namespace MersenneCayleyDiffFree

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

theorem pow2_even_of_pos (k : Nat) (hk : 1 ≤ k) : (2 ^ k) % 2 = 0 := by
  cases k with
  | zero => omega
  | succ m =>
    have h : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    omega

/-- Universal Parity Law: For every k >= 1, the Mersenne number 2^k - 1 is odd. -/
theorem mersenne_odd (k : Nat) (hk : 1 ≤ k) : (2 ^ k - 1) % 2 = 1 := by
  have hpos : 1 ≤ 2 ^ k := pow2_pos k
  have hev : (2 ^ k) % 2 = 0 := pow2_even_of_pos k hk
  omega

/-- Universal Even-Modulus Lower Bound: In Z/(2m)Z, the even coset {2*i : i < m}
    has only even modular differences, hence never equals any modular Mersenne
    residue (2^k - 1) mod (2m) for any m, i, j and any k >= 1. -/
theorem even_coset_avoids_mersenne_mod (m k i j : Nat) (hk : 1 ≤ k) :
    ((2 * i + 2 * m - 2 * j) % (2 * m)) ≠ ((2 ^ k - 1) % (2 * m)) := by
  intro heq
  have hmod2_lhs : ((2 * i + 2 * m - 2 * j) % (2 * m)) % 2 = 0 := by
    have h1 : ((2 * i + 2 * m - 2 * j) % (2 * m)) % 2 = (2 * i + 2 * m - 2 * j) % 2 :=
      Nat.mod_mod_of_dvd (2 * i + 2 * m - 2 * j) ⟨m, rfl⟩
    omega
  have hmod2_rhs : ((2 ^ k - 1) % (2 * m)) % 2 = 1 := by
    have h2 : ((2 ^ k - 1) % (2 * m)) % 2 = (2 ^ k - 1) % 2 :=
      Nat.mod_mod_of_dvd (2 ^ k - 1) ⟨m, rfl⟩
    have hodd : (2 ^ k - 1) % 2 = 1 := mersenne_odd k hk
    omega
  omega

/-- Count of vertices in {0, ..., N - 1} selected by indicator f. -/
def countSelected (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countSelected f n + (if f n then 1 else 0)

/-- Universal Even-Modulus Upper Bound: Any subset f of {0, ..., 2m - 1} that
    forbids adjacent pairs {2t, 2t + 1} (which differ by 2^1 - 1 = 1) has size <= m. -/
theorem step1_free_even_upper_bound (f : Nat → Bool) (m : Nat)
    (hpair : ∀ t, t < m → ¬ (f (2 * t) = true ∧ f (2 * t + 1) = true)) :
    countSelected f (2 * m) ≤ m := by
  induction m with
  | zero =>
    simp [countSelected]
  | succ m ih =>
    have ih_sub : countSelected f (2 * m) ≤ m :=
      ih (fun t ht => hpair t (by omega))
    have hlast : ¬ (f (2 * m) = true ∧ f (2 * m + 1) = true) :=
      hpair m (by omega)
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hstep, countSelected, countSelected]
    cases h0 : f (2 * m) <;> cases h1 : f (2 * m + 1)
    · simp; omega
    · simp; omega
    · simp; omega
    · exfalso; exact hlast ⟨h0, h1⟩

theorem pow2_mono {a b : Nat} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) hab

/-- Universal Mersenne-Modulus Quarter-Coset Construction (a(2^r - 1) >= 2^(r - 2)):
    For every r >= 2, distinct elements 2*i < 2*j in {0, 2, ..., 2^(r-1) - 2} satisfy
    both 2*j - 2*i != 2^k - 1 and 2*j - 2*i != (2^r - 1) - (2^k - 1) for all 1 <= k <= r - 1. -/
theorem mersenne_modulus_quarter_coset_diff_free (r k i j : Nat)
    (hr : 2 ≤ r) (hk1 : 1 ≤ k) (hkr : k ≤ r - 1)
    (hij : i < j) (hj : j < 2 ^ (r - 2)) :
    (2 * j - 2 * i ≠ 2 ^ k - 1) ∧ (2 * j - 2 * i ≠ (2 ^ r - 1) - (2 ^ k - 1)) := by
  constructor
  · intro hfwd
    have hodd : (2 ^ k - 1) % 2 = 1 := mersenne_odd k hk1
    omega
  · intro hwrap
    have hpow_k : 2 ^ k ≤ 2 ^ (r - 1) := pow2_mono hkr
    have hpow_r : 2 ^ r = 2 ^ (r - 1) * 2 := by
      calc 2 ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
           _ = 2 ^ (r - 1) * 2 := Nat.pow_succ 2 (r - 1)
    have hpow_r2 : 2 ^ (r - 1) = 2 ^ (r - 2) * 2 := by
      calc 2 ^ (r - 1) = 2 ^ ((r - 2) + 1) := by congr 1; omega
           _ = 2 ^ (r - 2) * 2 := Nat.pow_succ 2 (r - 2)
    have hk_pos : 1 ≤ 2 ^ k := pow2_pos k
    omega

/-- Explicit Bezout Gauss lemma for odd divisors: if u is odd and u | 2*m, then u | m. -/
theorem odd_dvd_of_dvd_two_mul {u m : Nat} (hu_odd : u % 2 = 1) (hdvd : u ∣ 2 * m) :
    u ∣ m := by
  rcases hdvd with ⟨t, ht⟩
  refine ⟨(u / 2 + 1) * t - m, ?_⟩
  have hu_decomp : 2 * (u / 2 + 1) = u + 1 := by omega
  have hmul : (u + 1) * m = u * ((u / 2 + 1) * t) := by
    calc (u + 1) * m = (2 * (u / 2 + 1)) * m := by rw [hu_decomp]
         _ = (u / 2 + 1) * (2 * m) := by
           rw [Nat.mul_comm 2 (u / 2 + 1), Nat.mul_assoc]
         _ = (u / 2 + 1) * (u * t) := by rw [ht]
         _ = u * ((u / 2 + 1) * t) := by
           rw [← Nat.mul_assoc, Nat.mul_comm (u / 2 + 1) u, Nat.mul_assoc]
  have hadd : u * m + m = u * ((u / 2 + 1) * t) := by
    calc u * m + m = u * m + 1 * m := by simp
         _ = (u + 1) * m := (Nat.add_mul u 1 m).symm
         _ = u * ((u / 2 + 1) * t) := hmul
  have hle : m ≤ (u / 2 + 1) * t := by
    cases Nat.lt_or_ge ((u / 2 + 1) * t) m with
    | inl hlt =>
      have hlt_mul : u * ((u / 2 + 1) * t) < u * m :=
        Nat.mul_lt_mul_of_pos_left hlt (by omega)
      omega
    | inr hge => exact hge
  calc m = u * ((u / 2 + 1) * t) - u * m := by omega
       _ = u * ((u / 2 + 1) * t - m) := (Nat.mul_sub_left_distrib u ((u / 2 + 1) * t) m).symm

/-- Powers of 2 are never divisible by an odd integer u > 1. -/
theorem pow2_mod_odd_ne_zero (u k : Nat) (hu_odd : u % 2 = 1) (hu_gt1 : 1 < u) :
    (2 ^ k) % u ≠ 0 := by
  induction k with
  | zero =>
    change 1 % u ≠ 0
    rw [Nat.mod_eq_of_lt hu_gt1]
    exact Nat.one_ne_zero
  | succ k ih =>
    intro hdiv
    have hdvd : u ∣ 2 ^ (k + 1) := Nat.dvd_of_mod_eq_zero hdiv
    have hpow_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow_eq] at hdvd
    have hdvd_k : u ∣ 2 ^ k := odd_dvd_of_dvd_two_mul hu_odd hdvd
    exact ih (Nat.mod_eq_zero_of_dvd hdvd_k)

/-- Universal CRT Composite Non-Completeness Obstruction:
    If n = u * v with odd factors u, v > 1, and x satisfies u | (x + 1) and v | (u*v + 1 - x),
    then neither x + 1 nor u*v + 1 - x can be congruent to 2^k modulo u*v for any k >= 0.
    Hence {0, x} avoids all modular Mersenne differences in Z/(u*v)Z. -/
theorem crt_composite_non_completeness (u v x k : Nat)
    (hu_odd : u % 2 = 1) (hv_odd : v % 2 = 1)
    (hu_gt1 : 1 < u) (hv_gt1 : 1 < v)
    (hxu : (x + 1) % u = 0)
    (hxv : (u * v + 1 - x) % v = 0) :
    ((x + 1) % (u * v) ≠ (2 ^ k) % (u * v)) ∧
    ((u * v + 1 - x) % (u * v) ≠ (2 ^ k) % (u * v)) := by
  constructor
  · intro heq1
    have hmod_u : ((x + 1) % (u * v)) % u = ((2 ^ k) % (u * v)) % u := by rw [heq1]
    have hl : ((x + 1) % (u * v)) % u = (x + 1) % u :=
      Nat.mod_mod_of_dvd (x + 1) ⟨v, rfl⟩
    have hr : ((2 ^ k) % (u * v)) % u = (2 ^ k) % u :=
      Nat.mod_mod_of_dvd (2 ^ k) ⟨v, rfl⟩
    have h2k_zero : (2 ^ k) % u = 0 := by omega
    exact pow2_mod_odd_ne_zero u k hu_odd hu_gt1 h2k_zero
  · intro heq2
    have hmod_v : ((u * v + 1 - x) % (u * v)) % v = ((2 ^ k) % (u * v)) % v := by rw [heq2]
    have hl : ((u * v + 1 - x) % (u * v)) % v = (u * v + 1 - x) % v :=
      Nat.mod_mod_of_dvd (u * v + 1 - x) ⟨u, Nat.mul_comm u v⟩
    have hr : ((2 ^ k) % (u * v)) % v = (2 ^ k) % v :=
      Nat.mod_mod_of_dvd (2 ^ k) ⟨u, Nat.mul_comm u v⟩
    have h2k_zero : (2 ^ k) % v = 0 := by omega
    exact pow2_mod_odd_ne_zero v k hv_odd hv_gt1 h2k_zero

/-- Universal Odd Prime-Power Neighbor Coprimality Lemma:
    For any odd integer p > 1, multiple pe of p, and x < pe, p cannot divide both
    x + 1 and pe + 1 - x (otherwise p divides pe + 2, hence p divides 2). -/
theorem odd_factor_not_dvd_both_shifts (p pe x : Nat)
    (hp_odd : p % 2 = 1) (hp_gt1 : 1 < p)
    (hpe_div : p ∣ pe) (hx_lt : x < pe) :
    ¬ (p ∣ (x + 1) ∧ p ∣ (pe + 1 - x)) := by
  intro ⟨hd1, hd2⟩
  have hsum_eq : (x + 1) + (pe + 1 - x) = pe + 2 := by omega
  have hd_sum : p ∣ (pe + 2) := by
    rw [← hsum_eq]
    exact Nat.dvd_add hd1 hd2
  have hd_two : p ∣ 2 := (Nat.dvd_add_right hpe_div).mp hd_sum
  have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hd_two
  omega

end MersenneCayleyDiffFree

#print axioms MersenneCayleyDiffFree.mersenne_odd
#print axioms MersenneCayleyDiffFree.even_coset_avoids_mersenne_mod
#print axioms MersenneCayleyDiffFree.step1_free_even_upper_bound
#print axioms MersenneCayleyDiffFree.mersenne_modulus_quarter_coset_diff_free
#print axioms MersenneCayleyDiffFree.odd_dvd_of_dvd_two_mul
#print axioms MersenneCayleyDiffFree.pow2_mod_odd_ne_zero
#print axioms MersenneCayleyDiffFree.crt_composite_non_completeness
#print axioms MersenneCayleyDiffFree.odd_factor_not_dvd_both_shifts
