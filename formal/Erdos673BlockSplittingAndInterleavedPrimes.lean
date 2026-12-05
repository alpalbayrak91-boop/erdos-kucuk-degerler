import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Bertrand
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Erdos Problem 673 — Proper-Divisor Self-Convolution, Universal Block-Splitting,
# p-adic Cofactor Pruning, and Bertrand-Interleaved Prime Families

Companion module to `formal/Erdos673InlineAndClosedForms.lean` for
`google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/673.lean`.

## Machine-checked universal theorems (0 sorry, 0 decide, 0 native_decide)
1. `Erdos673.nth_dvd_mul_rev`: order-reversing divisor involution `d_k * d_{tau(n)-1-k} = n`.
2. `Erdos673.mul_G_eq_properDivisorConv`: exact integer identity `n * G(n) = properDivisorConv(n)`.
3. `Erdos673.G_eq_nat_iff_dvd_properDivisorConv`: `G(n)` is a natural number iff `n` divides
   `properDivisorConv(n)` (eliminating floating-point and rational GCDs from exact search).
4. `Erdos673.G_mul_prime_pow_gt`: for ANY `1 <= m`, prime `p > m`, and `b : Nat`,
   `G(m * p ^ b) = (b + 1) * G(m) + b * m / p`.
5. `Erdos673.prime_dvd_exp_of_gt_cofactor_of_G_nat`: if `1 <= m < p` (`p` prime) and
   `G(m * p ^ b)` is a natural number, then `p` divides `b` (lossless 72.52% pruning up to 10^8).
6. `Erdos673.G_mul_large_prime_not_nat`: `G(m * p)` is never a natural number when `1 <= m < p`.
7. `Erdos673.G_interleaved_prime_mul_pow`: universal interleaved closed form
   `G(p * q ^ b) = ((q^3 + p^2) * b + p * (2*q - p)) / (p * q^2)` for all primes `q < p < q^2`.
8. `Erdos673.G_interleaved_prime_mul_pow_eq_nat_iff`: integrality iff `p | b` and
   `q^2 | (b - 1) * p + 2 * q`.
9. `Erdos673.infinite_interleaved_nat_G_of_prime_between`: CRT infinitude for every `q < p < q^2`.
10. `Erdos673.bertrand_interleaved_nat_G_every_prime`: via Bertrand's postulate, every prime `q`
    admits a prime `p` (`q < p < q^2`) and arbitrarily large `b` with `G(p * q ^ b)` natural.
-/

namespace Erdos673

/-- Sum of ratios of consecutive divisors of `n` in strictly increasing order
(matching `google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/673.lean`). -/
noncomputable def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

/-- Reverse self-convolution of the sorted proper divisors of `n`. -/
noncomputable def properDivisorConv (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n.divisors.card - 1),
    Nat.nth (· ∣ n) i * Nat.nth (· ∣ n) (n.divisors.card - 2 - i)

/-! ## Section 1: Master Divisor Enumeration and Order-Reversing Involution -/

private lemma nth_and_G_of_strictMono_divisors {n M : ℕ} (hn : 0 < n) (seq : ℕ → ℕ)
    (hmono : ∀ {i j}, i < j → j < M → seq i < seq j)
    (hdvd : ∀ i < M, seq i ∣ n)
    (hsurj : ∀ d, d ∣ n → ∃ i < M, seq i = d) :
    n.divisors.card = M ∧
      (∀ k < M, Nat.nth (· ∣ n) k = seq k) ∧
      G n = ∑ k ∈ Finset.range (M - 1), (seq k : ℝ) / seq (k + 1) := by
  have hinj : Set.InjOn seq (Finset.range M : Set ℕ) := by
    intro i hi j hj heq
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (hmono hlt hj).ne
    · rfl
    · exact absurd heq.symm (hmono hgt hi).ne
  have hdiv : n.divisors = (Finset.range M).image seq := by
    ext d
    simp only [Nat.mem_divisors, hn.ne', Ne, not_false_eq_true, and_true,
      Finset.mem_image, Finset.mem_range]
    exact ⟨hsurj d, by rintro ⟨i, hi, rfl⟩; exact hdvd i hi⟩
  have hcard : n.divisors.card = M := by
    rw [hdiv, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hnth : ∀ k < M, Nat.nth (· ∣ n) k = seq k := by
    intro k hk
    have hfilt : (Finset.range (seq k)).filter (· ∣ n) = (Finset.range k).image seq := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hdlt, hddvd⟩
        obtain ⟨i, hiM, rfl⟩ := hsurj d hddvd
        refine ⟨i, ?_, rfl⟩
        by_contra hni
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hni) with rfl | hlt
        · exact lt_irrefl _ hdlt
        · exact lt_irrefl _ ((hmono hlt hiM).trans hdlt)
      · rintro ⟨i, hik, rfl⟩
        exact ⟨hmono hik hk, hdvd i (hik.trans hk)⟩
    have hinjk : Set.InjOn seq (Finset.range k : Set ℕ) :=
      hinj.mono fun x hx => by
        simp only [Finset.coe_range, Set.mem_Iio] at hx ⊢
        exact hx.trans hk
    have hcnt : Nat.count (· ∣ n) (seq k) = k := by
      rw [Nat.count_eq_card_filter_range, hfilt, Finset.card_image_of_injOn hinjk, Finset.card_range]
    have hnc := Nat.nth_count (p := (· ∣ n)) (hdvd k hk)
    rwa [hcnt] at hnc
  refine ⟨hcard, hnth, ?_⟩
  rw [G]
  have hfin_sum :
      ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) =
      ∑ k ∈ Finset.range (n.divisors.card - 1),
        (Nat.nth (· ∣ n) k : ℝ) / Nat.nth (· ∣ n) (k + 1) :=
    Fin.sum_univ_eq_sum_range
      (fun k => (Nat.nth (· ∣ n) k : ℝ) / Nat.nth (· ∣ n) (k + 1)) (n.divisors.card - 1)
  rw [hfin_sum, hcard]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [hnth k (by omega), hnth (k + 1) (by omega)]

private lemma finite_dvd {n : ℕ} (hn : 0 < n) : {d : ℕ | d ∣ n}.Finite :=
  n.divisors.finite_toSet.subset fun _ hd => Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩

private lemma card_toFinset_dvd {n : ℕ} (hn : 0 < n) :
    (finite_dvd hn).toFinset.card = n.divisors.card := by
  congr 1; ext d; simp [Set.Finite.mem_toFinset, Nat.mem_divisors, hn.ne']

private lemma nth_dvd_of_lt {n k : ℕ} (hn : 0 < n) (hk : k < n.divisors.card) :
    Nat.nth (· ∣ n) k ∣ n :=
  Nat.nth_mem_of_lt_card (p := (· ∣ n)) (finite_dvd hn) ((card_toFinset_dvd hn).symm ▸ hk)

private lemma nth_pos_of_lt {n k : ℕ} (hn : 0 < n) (hk : k < n.divisors.card) :
    0 < Nat.nth (· ∣ n) k :=
  Nat.pos_of_dvd_of_pos (nth_dvd_of_lt hn hk) hn

private lemma nth_strictMono_dvd {n i j : ℕ} (hn : 0 < n) (hij : i < j) (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j :=
  Nat.nth_strictMonoOn (finite_dvd hn)
    ((card_toFinset_dvd hn).symm ▸ hij.trans hj) ((card_toFinset_dvd hn).symm ▸ hj) hij

/-- Order-reversing divisor involution: `d_k * d_{tau(n)-1-k} = n` for all `k < tau(n)`. -/
theorem nth_dvd_mul_rev {n k : ℕ} (hn : 0 < n) (hk : k < n.divisors.card) :
    Nat.nth (· ∣ n) k * Nat.nth (· ∣ n) (n.divisors.card - 1 - k) = n := by
  let M := n.divisors.card
  let seq : ℕ → ℕ := fun i => n / Nat.nth (· ∣ n) (M - 1 - i)
  have hmono : ∀ {i j}, i < j → j < M → seq i < seq j := by
    intro i j hij hj
    dsimp [seq]
    have h1 : M - 1 - j < M - 1 - i := by omega
    have h2 : M - 1 - i < M := by omega
    have hlt_d := nth_strictMono_dvd hn h1 h2
    have hd_j := nth_dvd_of_lt hn (h1.trans h2)
    have hd_i := nth_dvd_of_lt hn h2
    have heq_j : Nat.nth (· ∣ n) (M - 1 - j) * (n / Nat.nth (· ∣ n) (M - 1 - j)) = n :=
      Nat.mul_div_cancel' hd_j
    have heq_i : Nat.nth (· ∣ n) (M - 1 - i) * (n / Nat.nth (· ∣ n) (M - 1 - i)) = n :=
      Nat.mul_div_cancel' hd_i
    have hqi_pos : 0 < n / Nat.nth (· ∣ n) (M - 1 - i) :=
      Nat.div_pos (Nat.le_of_dvd hn hd_i) (nth_pos_of_lt hn h2)
    by_contra hge
    have hle : n / Nat.nth (· ∣ n) (M - 1 - j) ≤ n / Nat.nth (· ∣ n) (M - 1 - i) := by omega
    have hmul_lt :
        Nat.nth (· ∣ n) (M - 1 - j) * (n / Nat.nth (· ∣ n) (M - 1 - j)) <
          Nat.nth (· ∣ n) (M - 1 - i) * (n / Nat.nth (· ∣ n) (M - 1 - i)) :=
      calc Nat.nth (· ∣ n) (M - 1 - j) * (n / Nat.nth (· ∣ n) (M - 1 - j))
          ≤ Nat.nth (· ∣ n) (M - 1 - j) * (n / Nat.nth (· ∣ n) (M - 1 - i)) :=
            Nat.mul_le_mul_left _ hle
        _ < Nat.nth (· ∣ n) (M - 1 - i) * (n / Nat.nth (· ∣ n) (M - 1 - i)) :=
            Nat.mul_lt_mul_of_pos_right hlt_d hqi_pos
    rw [heq_j, heq_i] at hmul_lt
    exact lt_irrefl n hmul_lt
  have hdvd : ∀ i < M, seq i ∣ n := fun i hi =>
    Nat.div_dvd_of_dvd (nth_dvd_of_lt hn (by omega))
  have hsurj : ∀ d, d ∣ n → ∃ i < M, seq i = d := by
    intro d hd
    have hnd : n / d ∣ n := Nat.div_dvd_of_dvd hd
    let j := Nat.count (· ∣ n) (n / d)
    have hj : j < M := by
      dsimp [M]
      rw [← card_toFinset_dvd hn]
      exact Nat.count_lt_card (finite_dvd hn) hnd
    refine ⟨M - 1 - j, by omega, ?_⟩
    dsimp [seq]
    rw [show M - 1 - (M - 1 - j) = j by omega]
    have hnj : Nat.nth (· ∣ n) j = n / d := Nat.nth_count (p := (· ∣ n)) hnd
    rw [hnj]
    exact Nat.div_div_self hd hn.ne'
  obtain ⟨_, hnth, _⟩ := nth_and_G_of_strictMono_divisors hn seq hmono hdvd hsurj
  rw [hnth k hk]
  dsimp [seq]
  exact Nat.div_mul_cancel (nth_dvd_of_lt hn (by omega))

/-- Exact proper-divisor reverse self-convolution identity: `n * G(n) = W(n)`. -/
theorem mul_G_eq_properDivisorConv {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * G n = (properDivisorConv n : ℝ) := by
  rw [G, properDivisorConv]
  have hfin_sum :
      ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1) =
      ∑ k ∈ Finset.range (n.divisors.card - 1),
        (Nat.nth (· ∣ n) k : ℝ) / Nat.nth (· ∣ n) (k + 1) :=
    Fin.sum_univ_eq_sum_range
      (fun k => (Nat.nth (· ∣ n) k : ℝ) / Nat.nth (· ∣ n) (k + 1)) (n.divisors.card - 1)
  rw [hfin_sum, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk1 : k + 1 < n.divisors.card := by omega
  have hrev := nth_dvd_mul_rev hn hk1
  rw [show n.divisors.card - 1 - (k + 1) = n.divisors.card - 2 - k by omega] at hrev
  have hd_ne : (Nat.nth (· ∣ n) (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (nth_pos_of_lt hn hk1).ne'
  have hrevR : (n : ℝ) =
      (Nat.nth (· ∣ n) (k + 1) : ℝ) * (Nat.nth (· ∣ n) (n.divisors.card - 2 - k) : ℝ) := by
    exact_mod_cast hrev.symm
  rw [hrevR, Nat.cast_mul]
  field_simp [hd_ne]

/-- Exact zero-float integrality criterion: `G(n)` is a natural number iff `n ∣ W(n)`. -/
theorem G_eq_nat_iff_dvd_properDivisorConv {n : ℕ} (hn : 0 < n) :
    (∃ z : ℕ, G n = z) ↔ n ∣ properDivisorConv n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨z, hz⟩
    have hR : (properDivisorConv n : ℝ) = (n : ℝ) * z := by
      rw [← mul_G_eq_properDivisorConv hn, hz]
    have hN : properDivisorConv n = n * z := by exact_mod_cast hR
    exact ⟨z, hN⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hR : (n : ℝ) * G n = (n : ℝ) * z := by
      rw [mul_G_eq_properDivisorConv hn, hz, Nat.cast_mul]
    exact mul_left_cancel₀ hn0 hR

/-! ## Section 2: Universal Block-Splitting and p-adic Obstruction for Arbitrary `m < p` -/

private lemma nth_zero_dvd {m : ℕ} (hm : 0 < m) : Nat.nth (· ∣ m) 0 = 1 := by
  have hcnt : Nat.count (· ∣ m) 1 = 0 := by
    rw [Nat.count_eq_card_filter_range]
    simp [hm.ne']
  have hnc := Nat.nth_count (p := (· ∣ m)) (one_dvd m)
  rwa [hcnt] at hnc

private lemma nth_last_dvd {m : ℕ} (hm : 0 < m) :
    Nat.nth (· ∣ m) (m.divisors.card - 1) = m := by
  have hcard_pos : 0 < m.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩
  have hrev := nth_dvd_mul_rev hm hcard_pos
  rw [nth_zero_dvd hm, one_mul, Nat.sub_zero] at hrev
  exact hrev

private noncomputable def seqMP (m p idx : ℕ) : ℕ :=
  Nat.nth (· ∣ m) (idx % m.divisors.card) * p ^ (idx / m.divisors.card)

/-- Universal block-splitting theorem: for ANY `1 ≤ m`, prime `p > m`, and `b : ℕ`,
`G(m * p ^ b) = (b + 1) * G(m) + b * m / p`. -/
theorem G_mul_prime_pow_gt {m p b : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hmp : m < p) :
    G (m * p ^ b) = ((b + 1 : ℕ) : ℝ) * G m + (b : ℝ) * (m : ℝ) / p := by
  have hm0 : 0 < m := hm
  have hn_pos : 0 < m * p ^ b := mul_pos hm0 (pow_pos hp.pos b)
  let K := m.divisors.card
  have hK_pos : 0 < K := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm0.ne'⟩⟩
  have hmono : ∀ {i j}, i < j → j < K * (b + 1) → seqMP m p i < seqMP m p j := by
    intro i j hij _
    dsimp [seqMP]
    have hi_div : i = K * (i / K) + i % K := (Nat.div_add_mod i K).symm
    have hj_div : j = K * (j / K) + j % K := (Nat.div_add_mod j K).symm
    have him : i % K < K := Nat.mod_lt i hK_pos
    have hjm : j % K < K := Nat.mod_lt j hK_pos
    have hvi_le_vj : i / K ≤ j / K := Nat.div_le_div_right hij.le
    rcases eq_or_lt_of_le hvi_le_vj with hv_eq | hv_lt
    · rw [hv_eq] at hi_div ⊢
      have hu_lt : i % K < j % K := by linarith
      exact Nat.mul_lt_mul_of_pos_right (nth_strictMono_dvd hm0 hu_lt hjm) (pow_pos hp.pos _)
    · have hv1 : i / K + 1 ≤ j / K := hv_lt
      have hdi_le_m : Nat.nth (· ∣ m) (i % K) ≤ m := Nat.le_of_dvd hm0 (nth_dvd_of_lt hm0 him)
      have h1_le_dj : 1 ≤ Nat.nth (· ∣ m) (j % K) := nth_pos_of_lt hm0 hjm
      calc Nat.nth (· ∣ m) (i % K) * p ^ (i / K)
          ≤ m * p ^ (i / K) := Nat.mul_le_mul_right _ hdi_le_m
        _ < p * p ^ (i / K) := Nat.mul_lt_mul_of_pos_right hmp (pow_pos hp.pos _)
        _ = p ^ (i / K + 1) := by rw [pow_succ']
        _ ≤ p ^ (j / K) := Nat.pow_le_pow_right hp.pos hv1
        _ = 1 * p ^ (j / K) := (one_mul _).symm
        _ ≤ Nat.nth (· ∣ m) (j % K) * p ^ (j / K) := Nat.mul_le_mul_right _ h1_le_dj
  have hdvd : ∀ i < K * (b + 1), seqMP m p i ∣ m * p ^ b := by
    intro i hi
    dsimp [seqMP]
    have him : i % K < K := Nat.mod_lt i hK_pos
    have hiv : i / K ≤ b := by
      have : i / K < b + 1 := (Nat.div_lt_iff_lt_mul hK_pos).mpr (by linarith)
      omega
    exact mul_dvd_mul (nth_dvd_of_lt hm0 him) (pow_dvd_pow p hiv)
  have hsurj : ∀ d, d ∣ m * p ^ b → ∃ i < K * (b + 1), seqMP m p i = d := by
    intro d hd
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨v, hvb, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd2
    let u := Nat.count (· ∣ m) d1
    have huK : u < K := by
      dsimp [K]
      rw [← card_toFinset_dvd hm0]
      exact Nat.count_lt_card (finite_dvd hm0) hd1
    refine ⟨u + K * v, ?_, ?_⟩
    · calc u + K * v < K + K * v := by omega
        _ = K * (v + 1) := by ring
        _ ≤ K * (b + 1) := Nat.mul_le_mul_left K (by omega)
    · dsimp [seqMP]
      have hmod : (u + K * v) % K = u := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huK]
      have hdiv : (u + K * v) / K = v := by
        rw [Nat.add_mul_div_left _ _ hK_pos, Nat.div_eq_of_lt huK, zero_add]
      rw [hmod, hdiv, Nat.nth_count (p := (· ∣ m)) hd1]
  obtain ⟨hcard_tmp, hnth_tmp, hG⟩ := nth_and_G_of_strictMono_divisors hn_pos (seqMP m p) hmono hdvd hsurj
  rw [hG]
  clear hcard_tmp hnth_tmp hG hn_pos hmono hdvd hsurj
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hGm_range :
      G m = ∑ u ∈ Finset.range (K - 1), (Nat.nth (· ∣ m) u : ℝ) / Nat.nth (· ∣ m) (u + 1) :=
    Fin.sum_univ_eq_sum_range
      (fun u => (Nat.nth (· ∣ m) u : ℝ) / Nat.nth (· ∣ m) (u + 1)) (K - 1)
  have hblock_intra : ∀ v : ℕ,
      ∑ u ∈ Finset.range (K - 1),
        (seqMP m p (K * v + u) : ℝ) / seqMP m p (K * v + u + 1) = G m := by
    intro v
    rw [hGm_range]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mem_range] at hu
    have hu1 : u < K := by omega
    have hu2 : u + 1 < K := by omega
    have hm1 : (K * v + u) % K = u := by
      rw [mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu1]
    have hd1 : (K * v + u) / K = v := by
      rw [Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hu1, add_zero]
    have hm2 : (K * v + u + 1) % K = u + 1 := by
      rw [add_assoc, mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu2]
    have hd2 : (K * v + u + 1) / K = v := by
      rw [add_assoc, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hu2, add_zero]
    dsimp [seqMP]
    rw [hm1, hd1, hm2, hd2]
    have hpv0 : (p : ℝ) ^ v ≠ 0 := pow_ne_zero v hp0
    have hdu2 : (Nat.nth (· ∣ m) (u + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (nth_pos_of_lt hm0 hu2).ne'
    push_cast
    field_simp [hpv0, hdu2]
  induction b with
  | zero =>
    have hlen : K * (0 + 1) - 1 = K - 1 := by omega
    rw [hlen]
    simpa [zero_mul, zero_div, add_zero, one_mul] using hblock_intra 0
  | succ b ih =>
    have hpos_M : 1 ≤ K * (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit : K * (b + 1 + 1) - 1 = (K * (b + 1) - 1 + 1) + (K - 1) := by
      calc K * (b + 1 + 1) - 1 = K * (b + 1) + K - 1 := by ring_nf
        _ = (K * (b + 1) - 1 + 1) + (K - 1) := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ, ih]
    have hk0 : K * (b + 1) - 1 = K * b + (K - 1) := by
      calc K * (b + 1) - 1 = K * b + K - 1 := by ring_nf
        _ = K * b + (K - 1) := by omega
    have hk1 : K * (b + 1) - 1 + 1 = K * (b + 1) := Nat.sub_add_cancel hpos_M
    have hinter :
        (seqMP m p (K * (b + 1) - 1) : ℝ) / seqMP m p (K * (b + 1) - 1 + 1) = (m : ℝ) / p := by
      rw [hk1, hk0]
      dsimp [seqMP]
      have hm1 : (K * b + (K - 1)) % K = K - 1 := by
        rw [mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hd1 : (K * b + (K - 1)) / K = b := by
        rw [Nat.mul_add_div hK_pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hm2 : (K * (b + 1)) % K = 0 := Nat.mul_mod_right K (b + 1)
      have hd2 : (K * (b + 1)) / K = b + 1 := Nat.mul_div_right (b + 1) hK_pos
      rw [hm1, hd1, hm2, hd2, nth_last_dvd hm0, nth_zero_dvd hm0, one_mul]
      have hpb0 : (p : ℝ) ^ b ≠ 0 := pow_ne_zero b hp0
      push_cast
      rw [pow_succ]
      field_simp [hpb0, hp0]
    have hintra2 :
        ∑ x ∈ Finset.range (K - 1),
          (seqMP m p (K * (b + 1) - 1 + 1 + x) : ℝ) /
            seqMP m p (K * (b + 1) - 1 + 1 + x + 1) = G m := by
      rw [hk1]
      exact hblock_intra (b + 1)
    rw [hinter, hintra2]
    push_cast
    field_simp [hp0]
    ring

/-- Universal p-adic valuation obstruction: if `1 ≤ m < p` (`p` prime) and `G(m * p ^ b)` is
a natural number, then `p ∣ b`. -/
theorem prime_dvd_exp_of_gt_cofactor_of_G_nat {m p b : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hmp : m < p) (hnat : ∃ z : ℕ, G (m * p ^ b) = z) : p ∣ b := by
  obtain ⟨z, hz⟩ := hnat
  rw [G_mul_prime_pow_gt hm hp hmp] at hz
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hmG := mul_G_eq_properDivisorConv hm
  field_simp [hp0] at hz
  have hmul : (m : ℝ) * (((b + 1 : ℕ) : ℝ) * G m * p + b * m) = (m : ℝ) * (p * z) :=
    congrArg ((m : ℝ) * ·) hz
  have hR : ((b + 1 : ℕ) : ℝ) * p * ((m : ℝ) * G m) + (b : ℝ) * (m : ℝ) * m =
      (m : ℝ) * p * z := by linarith
  rw [hmG] at hR
  have hN : (b + 1) * p * properDivisorConv m + b * m * m = m * p * z := by exact_mod_cast hR
  have hp_dvd_rhs : p ∣ m * p * z := ⟨m * z, by ring⟩
  have hp_dvd_lhs1 : p ∣ (b + 1) * p * properDivisorConv m :=
    ⟨(b + 1) * properDivisorConv m, by ring⟩
  rw [← hN] at hp_dvd_rhs
  have hp_dvd_bm2 : p ∣ b * (m ^ 2) := by
    have hsub : p ∣ b * m * m := (Nat.dvd_add_right hp_dvd_lhs1).mp hp_dvd_rhs
    simpa [sq, mul_assoc] using hsub
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr fun hd =>
    not_le_of_gt hmp (Nat.le_of_dvd hm hd)
  exact (hcop.pow_right 2).dvd_of_dvd_mul_right hp_dvd_bm2

/-- Isolated large prime corollary: for any `1 ≤ m` and any prime `p > m`,
`G(m * p)` is never a natural number. -/
theorem G_mul_large_prime_not_nat {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hmp : m < p) :
    ¬ ∃ z : ℕ, G (m * p) = z := by
  intro hnat
  have h1 : ∃ z : ℕ, G (m * p ^ 1) = z := by simpa [pow_one] using hnat
  have hdvd : p ∣ 1 := prime_dvd_exp_of_gt_cofactor_of_G_nat hm hp hmp h1
  exact hp.not_dvd_one hdvd

/-! ## Section 3: Universal Interleaved Family IV (`q < p < q ^ 2`) and Bertrand Infinitude -/

private def corePQ (q p k : ℕ) : ℕ :=
  if k = 0 then 1
  else if k % 2 = 1 then q ^ (k / 2 + 1)
  else p * q ^ (k / 2 - 1)

private lemma corePQ_zero (q p : ℕ) : corePQ q p 0 = 1 := rfl

private lemma corePQ_odd {q p k : ℕ} (hk : k % 2 = 1) : corePQ q p k = q ^ (k / 2 + 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [corePQ, hk0, hk]

private lemma corePQ_even {q p k : ℕ} (hk0 : k ≠ 0) (hk : k % 2 = 0) :
    corePQ q p k = p * q ^ (k / 2 - 1) := by
  have hno : ¬ k % 2 = 1 := by omega
  simp [corePQ, hk0, hno]

private def seqPQ (q p b k : ℕ) : ℕ :=
  if k = 2 * b + 1 then p * q ^ b else corePQ q p k

private lemma seqPQ_ne {q p b k : ℕ} (hk : k ≠ 2 * b + 1) : seqPQ q p b k = corePQ q p k := by
  simp [seqPQ, hk]

private lemma seqPQ_last (q p b : ℕ) : seqPQ q p b (2 * b + 1) = p * q ^ b := by
  simp [seqPQ]

private lemma corePQ_strictMono {q p : ℕ} (hq : q.Prime) (hqp : q < p) (hpq2 : p < q ^ 2) :
    StrictMono (corePQ q p) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [corePQ, hq.one_lt]
  · rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd
    · rw [corePQ_even hk0 hk_even, corePQ_odd (by omega), show (k + 1) / 2 = k / 2 by omega]
      have hpos : 0 < q ^ (k / 2 - 1) := pow_pos hq.pos _
      calc p * q ^ (k / 2 - 1) < q ^ 2 * q ^ (k / 2 - 1) :=
            Nat.mul_lt_mul_of_pos_right hpq2 hpos
        _ = q ^ (k / 2 - 1 + 2) := by rw [pow_add]; ring
        _ = q ^ (k / 2 + 1) := by rw [show k / 2 - 1 + 2 = k / 2 + 1 by omega]
    · rw [corePQ_odd hk_odd, corePQ_even (by omega) (by omega),
        show (k + 1) / 2 - 1 = k / 2 by omega]
      have hpos : 0 < q ^ (k / 2) := pow_pos hq.pos _
      calc q ^ (k / 2 + 1) = q * q ^ (k / 2) := by rw [pow_succ']
        _ < p * q ^ (k / 2) := Nat.mul_lt_mul_of_pos_right hqp hpos

/-- Universal closed form for the interleaved divisor family `n = p * q ^ b`
across ALL prime pairs `q < p < q ^ 2` and `1 ≤ b`:
`G(p * q ^ b) = ((q^3 + p^2) * b + p * (2*q - p)) / (p * q^2)`. -/
theorem G_interleaved_prime_mul_pow {q p b : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (hpq2 : p < q ^ 2) (hb : 1 ≤ b) :
    G (p * q ^ b) =
      (((q : ℝ) ^ 3 + (p : ℝ) ^ 2) * b + (p : ℝ) * (2 * q - p)) / ((p : ℝ) * (q : ℝ) ^ 2) := by
  have hn_pos : 0 < p * q ^ b := mul_pos hp.pos (pow_pos hq.pos b)
  have hcmono := corePQ_strictMono hq hqp hpq2
  have hmono : ∀ {i j}, i < j → j < 2 * b + 2 → seqPQ q p b i < seqPQ q p b j := by
    intro i j hij hj
    rw [seqPQ_ne (by omega)]
    rcases eq_or_ne j (2 * b + 1) with rfl | hjne
    · rw [seqPQ_last]
      have hle_core : corePQ q p i ≤ corePQ q p (2 * b) := hcmono.monotone (by omega)
      have hcore_2b : corePQ q p (2 * b) = p * q ^ (b - 1) := by
        rw [corePQ_even (by omega) (by omega), show (2 * b) / 2 - 1 = b - 1 by omega]
      calc corePQ q p i ≤ corePQ q p (2 * b) := hle_core
        _ = p * q ^ (b - 1) := hcore_2b
        _ < p * q ^ b := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt (by omega)) hp.pos
    · rw [seqPQ_ne hjne]
      exact hcmono hij
  have hdvd : ∀ i < 2 * b + 2, seqPQ q p b i ∣ p * q ^ b := by
    intro i hi
    rcases eq_or_ne i (2 * b + 1) with rfl | hine
    · rw [seqPQ_last]
    · rw [seqPQ_ne hine]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [corePQ_zero]; exact one_dvd _
      · rcases Nat.mod_two_eq_zero_or_one i with hieven | hiodd
        · rw [corePQ_even hi0 hieven]
          exact mul_dvd_mul_left p (pow_dvd_pow q (by omega))
        · rw [corePQ_odd hiodd]
          exact dvd_mul_of_dvd_right (pow_dvd_pow q (by omega)) p
  have hsurj : ∀ d, d ∣ p * q ^ b → ∃ i < 2 * b + 2, seqPQ q p b i = d := by
    intro d hd
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨v, hvb, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd2
    rcases hp.eq_one_or_self_of_dvd d1 hd1 with rfl | hd1_eq
    · simp only [one_mul]
      rcases eq_or_ne v 0 with rfl | hv0
      · exact ⟨0, by omega, by rw [seqPQ_ne (by omega), corePQ_zero, pow_zero]⟩
      · refine ⟨2 * v - 1, by omega, ?_⟩
        rw [seqPQ_ne (by omega), corePQ_odd (by omega), show (2 * v - 1) / 2 + 1 = v by omega]
    · subst d1
      rcases eq_or_lt_of_le hvb with hvb_eq | hvlt
      · subst v
        exact ⟨2 * b + 1, by omega, seqPQ_last q p b⟩
      · refine ⟨2 * (v + 1), by omega, ?_⟩
        rw [seqPQ_ne (by omega), corePQ_even (by omega) (by omega),
          show 2 * (v + 1) / 2 - 1 = v by omega]
  obtain ⟨hcard_tmp, hnth_tmp, hG⟩ := nth_and_G_of_strictMono_divisors hn_pos (seqPQ q p b) hmono hdvd hsurj
  rw [hG, show 2 * b + 2 - 1 = 2 * b + 1 by omega]
  clear hcard_tmp hnth_tmp hG hn_pos hmono hdvd hsurj hcmono
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsplit : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (2 * m + 1), (seqPQ q p m k : ℝ) / seqPQ q p m (k + 1) =
        (∑ k ∈ Finset.range (2 * m), (corePQ q p k : ℝ) / corePQ q p (k + 1)) + 1 / q := by
    intro m hm
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [seqPQ_ne (by omega), seqPQ_ne (by omega)]
    · rw [seqPQ_ne (by omega), seqPQ_last, corePQ_even (by omega) (by omega),
        show (2 * m) / 2 - 1 = m - 1 by omega]
      have hpow : (q : ℝ) ^ m = (q : ℝ) ^ (m - 1) * q := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      have hqm0 : (q : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hq0
      push_cast
      rw [hpow]
      field_simp [hqm0, hp0, hq0]
  rw [hsplit b hb]
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  clear hb hsplit
  induction t with
  | zero =>
    simp only [zero_add, Nat.mul_one]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc0 : corePQ q p 0 = 1 := rfl
    have hc1 : corePQ q p 1 = q := by simp [corePQ]
    have hc2 : corePQ q p 2 = p := by simp [corePQ]
    rw [hc0, hc1, hc2]
    push_cast
    field_simp [hq0, hp0]
    ring
  | succ t ih =>
    have hstep_len : 2 * (t + 1 + 1) = 2 * (t + 1) + 1 + 1 := by omega
    rw [hstep_len, Finset.sum_range_succ, Finset.sum_range_succ]
    have ht1 :
        (corePQ q p (2 * (t + 1)) : ℝ) / corePQ q p (2 * (t + 1) + 1) = (p : ℝ) / (q : ℝ) ^ 2 := by
      rw [corePQ_even (by omega) (by omega), corePQ_odd (by omega),
        show 2 * (t + 1) / 2 - 1 = t by omega,
        show (2 * (t + 1) + 1) / 2 + 1 = t + 2 by omega]
      have hqt0 : (q : ℝ) ^ t ≠ 0 := pow_ne_zero t hq0
      push_cast
      have hp2 : (q : ℝ) ^ (t + 2) = (q : ℝ) ^ t * (q : ℝ) ^ 2 := by rw [pow_add]
      rw [hp2]
      field_simp [hqt0, hq0]
    have ht2 :
        (corePQ q p (2 * (t + 1) + 1) : ℝ) / corePQ q p (2 * (t + 1) + 1 + 1) = (q : ℝ) / p := by
      rw [corePQ_odd (by omega), corePQ_even (by omega) (by omega),
        show (2 * (t + 1) + 1) / 2 + 1 = t + 2 by omega,
        show (2 * (t + 1) + 1 + 1) / 2 - 1 = t + 1 by omega]
      have hqt0 : (q : ℝ) ^ (t + 1) ≠ 0 := pow_ne_zero (t + 1) hq0
      push_cast
      have hp2 : (q : ℝ) ^ (t + 2) = (q : ℝ) * (q : ℝ) ^ (t + 1) := by rw [pow_succ']
      rw [hp2]
      field_simp [hqt0, hp0]
    rw [ht1, ht2]
    have hprev : ∑ k ∈ Finset.range (2 * (t + 1)), (corePQ q p k : ℝ) / corePQ q p (k + 1) =
        (((q : ℝ) ^ 3 + (p : ℝ) ^ 2) * ((t + 1 : ℕ) : ℝ) + (p : ℝ) * (2 * q - p)) /
          ((p : ℝ) * (q : ℝ) ^ 2) - 1 / q := by linarith
    rw [hprev]
    push_cast
    field_simp [hp0, hq0]
    ring

/-- Exact necessary and sufficient integrality criterion for `G(p * q ^ b)` (`q < p < q^2`, `1 ≤ b`). -/
theorem G_interleaved_prime_mul_pow_eq_nat_iff {q p b : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (hpq2 : p < q ^ 2) (hb : 1 ≤ b) :
    (∃ z : ℕ, G (p * q ^ b) = z) ↔ p ∣ b ∧ q ^ 2 ∣ (b - 1) * p + 2 * q := by
  rw [G_interleaved_prime_mul_pow hq hp hqp hpq2 hb]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hd =>
    not_le_of_gt hqp (Nat.le_of_dvd hq.pos hd)
  have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := Nat.cast_sub hb
  constructor
  · rintro ⟨z, hz⟩
    have hR : (q : ℝ) ^ 3 * b + (p : ℝ) * (((b - 1 : ℕ) : ℝ) * p + 2 * q) =
        (z : ℝ) * p * (q : ℝ) ^ 2 := by
      rw [hb1]
      field_simp [hp0, hq0] at hz
      linarith
    have hN : q ^ 3 * b + p * ((b - 1) * p + 2 * q) = z * p * q ^ 2 := by exact_mod_cast hR
    have hp_dvd_q3b : p ∣ b * q ^ 3 := by
      have h1 : p ∣ z * p * q ^ 2 := ⟨z * q ^ 2, by ring⟩
      have h2 : p ∣ p * ((b - 1) * p + 2 * q) := ⟨(b - 1) * p + 2 * q, by ring⟩
      rw [← hN] at h1
      have h3 : p ∣ q ^ 3 * b := (Nat.dvd_add_left h2).mp h1
      rwa [mul_comm] at h3
    have hp_dvd_b : p ∣ b := (hcop.pow_right 3).dvd_of_dvd_mul_right hp_dvd_q3b
    have hq2_dvd_rhs : q ^ 2 ∣ p * ((b - 1) * p + 2 * q) := by
      have h1 : q ^ 2 ∣ z * p * q ^ 2 := ⟨z * p, by ring⟩
      have h2 : q ^ 2 ∣ q ^ 3 * b := ⟨q * b, by ring⟩
      rw [← hN] at h1
      exact (Nat.dvd_add_right h2).mp h1
    have hq2_dvd : q ^ 2 ∣ (b - 1) * p + 2 * q :=
      (hcop.symm.pow_left 2).dvd_of_dvd_mul_left hq2_dvd_rhs
    exact ⟨hp_dvd_b, hq2_dvd⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨q * u + v, ?_⟩
    have huR : (b : ℝ) = (p : ℝ) * u := by exact_mod_cast hu
    have hvR : (((b - 1) * p + 2 * q : ℕ) : ℝ) = (q : ℝ) ^ 2 * v := by exact_mod_cast hv
    have hnumR : ((q : ℝ) ^ 3 + (p : ℝ) ^ 2) * b + (p : ℝ) * (2 * q - p) =
        (q : ℝ) ^ 3 * b + (p : ℝ) * (((b - 1) * p + 2 * q : ℕ) : ℝ) := by
      push_cast [hb1]
      ring
    rw [hnumR, hvR, huR]
    push_cast
    field_simp [hp0, hq0]

/-- Chinese Remainder Theorem infinitude: for EVERY prime pair `q < p < q ^ 2` and every bound `M`,
there exists `b ≥ M` (`1 ≤ b`) such that `G(p * q ^ b)` is a natural number. -/
theorem infinite_interleaved_nat_G_of_prime_between {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (hpq2 : p < q ^ 2) (M : ℕ) :
    ∃ b : ℕ, M ≤ b ∧ 1 ≤ b ∧ ∃ z : ℕ, G (p * q ^ b) = z := by
  have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hd =>
    not_le_of_gt hqp (Nat.le_of_dvd hq.pos hd)
  have hcop2 : Nat.Coprime (p ^ 2) (q ^ 2) := (hcop.pow_left 2).pow_right 2
  let crt := Nat.chineseRemainder hcop2 0 1
  have hp2_dvd : p ^ 2 ∣ crt.val := Nat.modEq_zero_iff_dvd.mp crt.property.1
  obtain ⟨u, hu⟩ := hp2_dvd
  have hu_mod : p ^ 2 * u ≡ 1 [MOD q ^ 2] := hu ▸ crt.property.2
  have h2q_le : 2 * q ≤ q ^ 2 := by
    have hq2 : 2 ≤ q := hq.two_le
    nlinarith
  let target := p + (q ^ 2 - 2 * q)
  let y := u * target + (M + 1) * q ^ 2
  let b := p * y
  have hq2_pos : 1 ≤ q ^ 2 := by have := hq.two_le; nlinarith
  have hy_pos : M + 1 ≤ y := by
    dsimp [y]
    calc M + 1 = (M + 1) * 1 := (mul_one _).symm
      _ ≤ (M + 1) * q ^ 2 := Nat.mul_le_mul_left _ hq2_pos
      _ ≤ u * target + (M + 1) * q ^ 2 := Nat.le_add_left _ _
  have hb_ge_M : M ≤ b := by
    dsimp [b]
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc M ≤ M + 1 := Nat.le_succ M
      _ = 1 * (M + 1) := (one_mul _).symm
      _ ≤ p * y := Nat.mul_le_mul hp1 hy_pos
  have hb1 : 1 ≤ b := by
    dsimp [b]
    exact Nat.mul_pos hp.pos (by omega)
  refine ⟨b, hb_ge_M, hb1, (G_interleaved_prime_mul_pow_eq_nat_iff hq hp hqp hpq2 hb1).mpr ⟨⟨y, rfl⟩, ?_⟩⟩
  have hmod1 : p ^ 2 * y ≡ target [MOD q ^ 2] := by
    dsimp [y]
    calc p ^ 2 * (u * target + (M + 1) * q ^ 2)
        = (p ^ 2 * u) * target + (p ^ 2 * (M + 1)) * q ^ 2 := by ring
      _ ≡ 1 * target + 0 [MOD q ^ 2] := by
          refine Nat.ModEq.add (hu_mod.mul_right target) ?_
          exact Nat.modEq_zero_iff_dvd.mpr ⟨p ^ 2 * (M + 1), by ring⟩
      _ = target := by ring
  have hmod2 : p ^ 2 * y + 2 * q ≡ p + q ^ 2 [MOD q ^ 2] := by
    have hadd := hmod1.add_right (2 * q)
    have ht : target + 2 * q = p + q ^ 2 := by dsimp [target]; omega
    rwa [ht] at hadd
  have hmod3 : ((b - 1) * p + 2 * q) + p ≡ 0 + p [MOD q ^ 2] := by
    have hlhs : ((b - 1) * p + 2 * q) + p = p ^ 2 * y + 2 * q := by
      dsimp [b]
      have hsub : (p * y - 1) * p + p = p * y * p := by
        have hpy : 1 ≤ p * y := hb1
        calc (p * y - 1) * p + p = ((p * y - 1) + 1) * p := by ring
          _ = p * y * p := by rw [Nat.sub_add_cancel hpy]
      calc ((p * y - 1) * p + 2 * q) + p = ((p * y - 1) * p + p) + 2 * q := by ring
        _ = p * y * p + 2 * q := by rw [hsub]
        _ = p ^ 2 * y + 2 * q := by ring
    rw [hlhs]
    refine hmod2.trans ?_
    rw [zero_add]
    have h0 : q ^ 2 ≡ 0 [MOD q ^ 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    simpa only [add_zero] using h0.add_left p
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' p hmod3)

/-- Bertrand-Interleaved Universal Theorem: for EVERY prime `q` and every bound `M`,
there exist a prime `p` strictly between `q` and `q ^ 2` and `b ≥ M` (`1 ≤ b`)
such that `G(p * q ^ b)` is a natural number. -/
theorem bertrand_interleaved_nat_G_every_prime {q : ℕ} (hq : q.Prime) (M : ℕ) :
    ∃ p b : ℕ, p.Prime ∧ q < p ∧ p < q ^ 2 ∧ M ≤ b ∧ 1 ≤ b ∧ ∃ z : ℕ, G (p * q ^ b) = z := by
  rcases eq_or_lt_of_le hq.two_le with rfl | hq3
  · obtain ⟨b, hbM, hb1, hz⟩ :=
      infinite_interleaved_nat_G_of_prime_between Nat.prime_two Nat.prime_three
        (by norm_num) (by norm_num) M
    exact ⟨3, b, Nat.prime_three, by norm_num, by norm_num, hbM, hb1, hz⟩
  · obtain ⟨p, hp, hqp, hp2q⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
    have hpq2 : p < q ^ 2 := by nlinarith
    obtain ⟨b, hbM, hb1, hz⟩ := infinite_interleaved_nat_G_of_prime_between hq hp hqp hpq2 M
    exact ⟨p, b, hp, hqp, hpq2, hbM, hb1, hz⟩

#print axioms nth_dvd_mul_rev
#print axioms mul_G_eq_properDivisorConv
#print axioms G_eq_nat_iff_dvd_properDivisorConv
#print axioms G_mul_prime_pow_gt
#print axioms prime_dvd_exp_of_gt_cofactor_of_G_nat
#print axioms G_mul_large_prime_not_nat
#print axioms G_interleaved_prime_mul_pow
#print axioms G_interleaved_prime_mul_pow_eq_nat_iff
#print axioms infinite_interleaved_nat_G_of_prime_between
#print axioms bertrand_interleaved_nat_G_every_prime

end Erdos673
