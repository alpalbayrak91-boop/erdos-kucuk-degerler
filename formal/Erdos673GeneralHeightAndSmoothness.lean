import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors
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
# Erdos Problem 673 — Arbitrary-Height Interleaved Closed Forms, Universal Prime-Pair CRT,
# Sqrt(n)-Smoothness, and OEIS A227993 Comment Erratum Refutation

Package: `PAKET-K4-ERDOS673-NEON-S3-20261205` | Account: `keremp309` (Neon COI=0 Referee)
Companion to `formal/Erdos673InlineAndClosedForms.lean` and
`formal/Erdos673BlockSplittingAndInterleavedPrimes.lean`.

## Universal machine-checked theorems (0 sorry, 0 decide, 0 native_decide)
1. `Erdos673.G_prime_mul_prime_pow_height`: unified closed form for EVERY pair of distinct primes
   `p, q` with `p ^ r < q < p ^ (r + 1)` (`r : ℕ` arbitrary, covering both `r = 0` (`q < p`) and
   all interleaved heights `r ≥ 1`) and every `b ≥ r`:
   `G (q * p ^ b) = (2 * r * q * p ^ r + p ^ (2 * r + 1) + (b - r) * (p ^ (2 * r + 1) + q ^ 2)) / (q * p ^ (r + 1))`.
2. `Erdos673.G_prime_mul_prime_pow_height_eq_nat_iff`: exact integrality criterion
   `(∃ z : ℕ, G (q * p ^ b) = z) ↔ q ∣ (b - r + 1) ∧ p ^ (r + 1) ∣ (2 * r * p ^ r + (b - r) * q)`.
3. `Erdos673.G_odd_prime_mul_two_pow_eq_nat_iff`: simplified `p = 2` criterion for every odd prime `q`.
4. `Erdos673.G_three_mul_two_pow_via_height`: independent recovery of Family III (`r = 1`):
   `G (3 * 2 ^ b) = (17 * b + 3) / 12` (`b ≥ 1`), integer iff `b % 12 = 9`.
5. `Erdos673.G_five_mul_two_pow`: height `r = 2` corollary:
   `G (5 * 2 ^ b) = (57 * b - 2) / 40` (`b ≥ 2`), integer iff `b % 40 = 26`
   (smallest witness `A227993(47) = 5 * 2 ^ 26 = 335544320`, `G = 37`).
6. `Erdos673.G_eleven_mul_two_pow`: height `r = 3` corollary:
   `G (11 * 2 ^ b) = (249 * b - 91) / 176` (`b ≥ 3`), integer iff `b % 176 = 35`
   (smallest witness `11 * 2 ^ 35 = 377957122048`, `G = 49`, beyond `b227993.txt`).
7. `Erdos673.infinite_nat_G_every_prime_pair`: CRT infinitude for EVERY ordered pair of distinct primes.
8. `Erdos673.prime_sq_le_of_G_eq_nat`: `sqrt(n)`-smoothness certificate (`p ^ 2 ≤ n`).
9. `Erdos673.G_semiprime_not_nat`: no squarefree semiprime `p * q` has integer `G (p * q)`.
10. `Erdos673.G_four_pow_eq_and_ne_two_mul`: `G (4 ^ m) = m ∧ G (4 ^ m) ≠ 2 * m` (OEIS A227993 erratum).
-/

namespace Erdos673

/-- Sum of ratios of consecutive divisors of `n` in strictly increasing order
(matching `google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/673.lean`). -/
noncomputable def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

private lemma G_eq_sum_of_strictMono_divisors {n M : ℕ} (hn : 0 < n) (seq : ℕ → ℕ)
    (hmono : ∀ {i j}, i < j → j < M → seq i < seq j)
    (hdvd : ∀ i < M, seq i ∣ n)
    (hsurj : ∀ d, d ∣ n → ∃ i < M, seq i = d) :
    n.divisors.card = M ∧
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
  refine ⟨hcard, ?_⟩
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

/-! ## Section 1: Unified Arbitrary-Height Divisor Enumeration `seqH` for `q * p ^ b` -/

private def seqH (p q r b k : ℕ) : ℕ :=
  if k ≤ r then p ^ k
  else if k ≤ 2 * b - r then
    if (k - (r + 1)) % 2 = 0 then q * p ^ ((k - (r + 1)) / 2)
    else p ^ (r + 1 + (k - (r + 1)) / 2)
  else q * p ^ (k - (b + 1))

private lemma seqH_pref {p q r b k : ℕ} (hk : k ≤ r) :
    seqH p q r b k = p ^ k := by
  simp [seqH, hk]

private lemma seqH_mid_even {p q r b k : ℕ} (hk1 : r < k) (hk2 : k ≤ 2 * b - r)
    (he : (k - (r + 1)) % 2 = 0) :
    seqH p q r b k = q * p ^ ((k - (r + 1)) / 2) := by
  have h1 : ¬ k ≤ r := by omega
  simp [seqH, h1, hk2, he]

private lemma seqH_mid_odd {p q r b k : ℕ} (hk1 : r < k) (hk2 : k ≤ 2 * b - r)
    (ho : (k - (r + 1)) % 2 = 1) :
    seqH p q r b k = p ^ (r + 1 + (k - (r + 1)) / 2) := by
  have h1 : ¬ k ≤ r := by omega
  have h2 : ¬ (k - (r + 1)) % 2 = 0 := by omega
  simp [seqH, h1, hk2, h2]

private lemma seqH_suff {p q r b k : ℕ} (hb : r ≤ b) (hk : 2 * b - r < k) :
    seqH p q r b k = q * p ^ (k - (b + 1)) := by
  have h1 : ¬ k ≤ r := by omega
  have h2 : ¬ k ≤ 2 * b - r := by omega
  simp [seqH, h1, h2]

private lemma seqH_at_r_add_two_mul {p q r b j : ℕ} (hb : r ≤ b) (hj : j ≤ b - r) :
    seqH p q r b (r + 2 * j) = p ^ (r + j) := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [seqH_pref]
  · rw [seqH_mid_odd (by omega) (by omega) (by omega)]
    congr 1; omega

private lemma seqH_at_r_add_two_mul_succ {p q r b j : ℕ} (hb : r ≤ b) (hj : j < b - r) :
    seqH p q r b (r + 2 * j + 1) = q * p ^ j := by
  rw [seqH_mid_even (by omega) (by omega) (by omega)]
  congr 2; omega

private lemma seqH_step_lt {p q r b k : ℕ} (hp : 1 < p) (hq_lo : p ^ r < q)
    (hq_hi : q < p ^ (r + 1)) (hb : r ≤ b) (hk : k + 1 < 2 * b + 2) :
    seqH p q r b k < seqH p q r b (k + 1) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq_lo
  by_cases hkr : k < r
  · rw [seqH_pref (by omega), seqH_pref (by omega)]
    exact Nat.pow_lt_pow_right hp (by omega)
  · by_cases hkeqr : k = r
    · rw [hkeqr, seqH_pref le_rfl]
      by_cases hbr : r = b
      · rw [seqH_suff hb (by omega), show r + 1 - (b + 1) = 0 by omega, pow_zero, mul_one]
        exact hq_lo
      · rw [seqH_mid_even (by omega) (by omega) (by omega),
            show r + 1 - (r + 1) = 0 by omega, Nat.zero_div, pow_zero, mul_one]
        exact hq_lo
    · by_cases hmid : k < 2 * b - r
      · rcases Nat.mod_two_eq_zero_or_one (k - (r + 1)) with he | ho
        · rw [seqH_mid_even (by omega) (by omega) he,
              seqH_mid_odd (by omega) (by omega) (by omega)]
          have hd : (k + 1 - (r + 1)) / 2 = (k - (r + 1)) / 2 := by omega
          rw [hd, pow_add]
          exact Nat.mul_lt_mul_of_pos_right hq_hi (pow_pos hp0 _)
        · rw [seqH_mid_odd (by omega) (by omega) ho,
              seqH_mid_even (by omega) (by omega) (by omega)]
          have hd : (k + 1 - (r + 1)) / 2 = (k - (r + 1)) / 2 + 1 := by omega
          rw [hd, show r + 1 + (k - (r + 1)) / 2 = r + ((k - (r + 1)) / 2 + 1) by omega, pow_add]
          exact Nat.mul_lt_mul_of_pos_right hq_lo (pow_pos hp0 _)
      · by_cases hkeqm : k = 2 * b - r
        · rw [hkeqm]
          have hval : seqH p q r b (2 * b - r) = p ^ b := by
            have hrew : 2 * b - r = r + 2 * (b - r) := by omega
            rw [hrew, seqH_at_r_add_two_mul hb le_rfl, show r + (b - r) = b by omega]
          have hpb : p ^ b = p ^ r * p ^ (b - r) := by
            rw [← pow_add, show r + (b - r) = b by omega]
          rw [hval, hpb, seqH_suff hb (by omega), show 2 * b - r + 1 - (b + 1) = b - r by omega]
          exact Nat.mul_lt_mul_of_pos_right hq_lo (pow_pos hp0 _)
        · rw [seqH_suff hb (by omega), seqH_suff hb (by omega)]
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp (by omega)) hq0

private lemma seqH_strictMonoOn {p q r b : ℕ} (hp : 1 < p) (hq_lo : p ^ r < q)
    (hq_hi : q < p ^ (r + 1)) (hb : r ≤ b) :
    ∀ {i j}, i < j → j < 2 * b + 2 → seqH p q r b i < seqH p q r b j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
    · exact seqH_step_lt hp hq_lo hq_hi hb hj
    · exact (ih hlt (by omega)).trans (seqH_step_lt hp hq_lo hq_hi hb hj)

/-- Unified exact closed form for `G (q * p ^ b)` valid for EVERY pair of distinct primes `p, q`
with `p ^ r < q < p ^ (r + 1)` (`r : ℕ` arbitrary) and every `b ≥ r`. -/
theorem G_prime_mul_prime_pow_height {p q r b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_lo : p ^ r < q) (hq_hi : q < p ^ (r + 1)) (hb : r ≤ b) :
    G (q * p ^ b) =
      ((2 * r * q * p ^ r + p ^ (2 * r + 1) + (b - r) * (p ^ (2 * r + 1) + q ^ 2) : ℕ) : ℝ) /
        ((q * p ^ (r + 1) : ℕ) : ℝ) := by
  have hn_pos : 0 < q * p ^ b := mul_pos hq.pos (pow_pos hp.pos b)
  have hdvd : ∀ i < 2 * b + 2, seqH p q r b i ∣ q * p ^ b := by
    intro i hi
    by_cases h1 : i ≤ r
    · rw [seqH_pref h1]
      exact (pow_dvd_pow p (by omega)).trans (dvd_mul_left _ _)
    · by_cases h2 : i ≤ 2 * b - r
      · rcases Nat.mod_two_eq_zero_or_one (i - (r + 1)) with he | ho
        · rw [seqH_mid_even (by omega) h2 he]
          exact mul_dvd_mul_left q (pow_dvd_pow p (by omega))
        · rw [seqH_mid_odd (by omega) h2 ho]
          exact (pow_dvd_pow p (by omega)).trans (dvd_mul_left _ _)
      · rw [seqH_suff hb (by omega)]
        exact mul_dvd_mul_left q (pow_dvd_pow p (by omega))
  have hsurj : ∀ d, d ∣ q * p ^ b → ∃ i < 2 * b + 2, seqH p q r b i = d := by
    intro d hd
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨v, hvb, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd2
    rcases hq.eq_one_or_self_of_dvd d1 hd1 with rfl | rfl
    · simp only [one_mul]
      by_cases hvr : v ≤ r
      · exact ⟨v, by omega, seqH_pref hvr⟩
      · refine ⟨2 * v - r, by omega, ?_⟩
        rw [show 2 * v - r = r + 2 * (v - r) by omega,
            seqH_at_r_add_two_mul hb (by omega), show r + (v - r) = v by omega]
    · by_cases hv : v < b - r
      · refine ⟨r + 2 * v + 1, by omega, ?_⟩
        exact seqH_at_r_add_two_mul_succ hb hv
      · refine ⟨b + 1 + v, by omega, ?_⟩
        rw [seqH_suff hb (by omega), show b + 1 + v - (b + 1) = v by omega]
  obtain ⟨_, hG⟩ := G_eq_sum_of_strictMono_divisors hn_pos (seqH p q r b)
    (seqH_strictMonoOn hp.one_lt hq_lo hq_hi hb) hdvd hsurj
  rw [hG, show 2 * b + 2 - 1 = 2 * b + 1 by omega]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hpr0 : (p : ℝ) ^ r ≠ 0 := pow_ne_zero r hp0
  have hlen : 2 * b + 1 = ((r + 2 * (b - r)) + 1) + r := by omega
  rw [hlen, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_add]
  have hp1 : ∑ k ∈ Finset.range r, (seqH p q r b k : ℝ) / seqH p q r b (k + 1) = (r : ℝ) / p := by
    have ht : ∀ k ∈ Finset.range r,
        (seqH p q r b k : ℝ) / seqH p q r b (k + 1) = 1 / p := by
      intro k hk; rw [Finset.mem_range] at hk
      rw [seqH_pref (by omega), seqH_pref (by omega)]
      have hpk0 : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp0
      push_cast; rw [pow_succ]; field_simp [hpk0, hp0]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  have hp2 : ∀ m : ℕ, m ≤ b - r →
      ∑ x ∈ Finset.range (2 * m),
        (seqH p q r b (r + x) : ℝ) / seqH p q r b (r + x + 1) =
        (m : ℝ) * ((p : ℝ) ^ r / q + (q : ℝ) / (p : ℝ) ^ (r + 1)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      have hpm0 : (p : ℝ) ^ m ≠ 0 := pow_ne_zero m hp0
      have hpr10 : (p : ℝ) ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hp0
      have hstep1 : (seqH p q r b (r + 2 * m) : ℝ) / seqH p q r b (r + 2 * m + 1) =
          (p : ℝ) ^ r / q := by
        rw [seqH_at_r_add_two_mul hb (by omega), seqH_at_r_add_two_mul_succ hb (by omega)]
        push_cast; rw [pow_add]; field_simp [hpm0, hq0]
      have hstep2 : (seqH p q r b (r + (2 * m + 1)) : ℝ) /
          seqH p q r b (r + (2 * m + 1) + 1) = (q : ℝ) / (p : ℝ) ^ (r + 1) := by
        rw [show r + (2 * m + 1) = r + 2 * m + 1 by omega,
            show r + 2 * m + 1 + 1 = r + 2 * (m + 1) by omega,
            seqH_at_r_add_two_mul_succ hb (by omega),
            seqH_at_r_add_two_mul hb (by omega)]
        push_cast
        rw [show r + (m + 1) = (r + 1) + m by omega, pow_add]
        field_simp [hpm0, hpr10]
      rw [hstep1, hstep2]; push_cast; ring
  have hp3 : (seqH p q r b (r + 2 * (b - r)) : ℝ) /
      seqH p q r b (r + 2 * (b - r) + 1) = (p : ℝ) ^ r / q := by
    rw [seqH_at_r_add_two_mul hb le_rfl, seqH_suff hb (by omega),
        show r + 2 * (b - r) + 1 - (b + 1) = b - r by omega]
    have hpbr0 : (p : ℝ) ^ (b - r) ≠ 0 := pow_ne_zero (b - r) hp0
    push_cast; rw [pow_add]; field_simp [hpbr0, hq0]
  have hp4 : ∑ u ∈ Finset.range r,
      (seqH p q r b (r + 2 * (b - r) + 1 + u) : ℝ) /
        seqH p q r b (r + 2 * (b - r) + 1 + u + 1) = (r : ℝ) / p := by
    have ht : ∀ u ∈ Finset.range r,
        (seqH p q r b (r + 2 * (b - r) + 1 + u) : ℝ) /
          seqH p q r b (r + 2 * (b - r) + 1 + u + 1) = 1 / p := by
      intro u hu; rw [Finset.mem_range] at hu
      rw [seqH_suff hb (by omega), seqH_suff hb (by omega),
          show r + 2 * (b - r) + 1 + u - (b + 1) = b - r + u by omega,
          show r + 2 * (b - r) + 1 + u + 1 - (b + 1) = b - r + u + 1 by omega]
      have hpu0 : (p : ℝ) ^ (b - r + u) ≠ 0 := pow_ne_zero _ hp0
      push_cast; rw [pow_succ]; field_simp [hq0, hpu0, hp0]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  have hp2_rew : ∑ x ∈ Finset.range (2 * (b - r)),
      (seqH p q r b (r + x) : ℝ) / seqH p q r b (r + x + 1) =
      ((b - r : ℕ) : ℝ) * ((p : ℝ) ^ r / q + (q : ℝ) / (p : ℝ) ^ (r + 1)) := hp2 (b - r) le_rfl
  rw [hp1, hp2_rew, hp3, hp4]
  push_cast
  rw [show (p : ℝ) ^ (2 * r + 1) = (p : ℝ) ^ r * (p : ℝ) ^ r * p by
        rw [show 2 * r + 1 = r + r + 1 by omega, pow_add, pow_add, pow_one],
      show (p : ℝ) ^ (r + 1) = (p : ℝ) ^ r * p by rw [pow_succ]]
  field_simp [hp0, hq0, hpr0]
  ring

/-- Exact integrality criterion for `G (q * p ^ b)` at arbitrary height `r` (`p^r < q < p^(r+1)`). -/
theorem G_prime_mul_prime_pow_height_eq_nat_iff {p q r b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq_lo : p ^ r < q) (hq_hi : q < p ^ (r + 1)) (hb : r ≤ b) :
    (∃ z : ℕ, G (q * p ^ b) = z) ↔
      q ∣ (b - r + 1) ∧ p ^ (r + 1) ∣ (2 * r * p ^ r + (b - r) * q) := by
  rw [G_prime_mul_prime_pow_height hp hq hq_lo hq_hi hb]
  have hne : p ≠ q := by
    intro h; subst h
    rcases eq_or_ne r 0 with rfl | hr0
    · exact absurd hq_hi (by simp)
    · have hle : p ≤ p ^ r := Nat.le_self_pow hr0 p
      omega
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne.symm
  have hcop_pow : Nat.Coprime q (p ^ (r + 1)) := hcop.pow_right (r + 1)
  have hden_pos : 0 < q * p ^ (r + 1) := mul_pos hq.pos (pow_pos hp.pos _)
  have hden0 : ((q * p ^ (r + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  set N := 2 * r * q * p ^ r + p ^ (2 * r + 1) + (b - r) * (p ^ (2 * r + 1) + q ^ 2)
  have hN_q : N = (b - r + 1) * p ^ (2 * r + 1) + q * (2 * r * p ^ r + (b - r) * q) := by
    dsimp [N]; ring
  have hN_p : N = p ^ (r + 1) * ((b - r + 1) * p ^ r) + q * (2 * r * p ^ r + (b - r) * q) := by
    dsimp [N]
    rw [show p ^ (2 * r + 1) = p ^ (r + 1) * p ^ r by
      rw [← pow_add, show r + 1 + r = 2 * r + 1 by omega]]
    ring
  have hiff_dvd : (∃ z : ℕ, (N : ℝ) / ((q * p ^ (r + 1) : ℕ) : ℝ) = z) ↔ q * p ^ (r + 1) ∣ N := by
    constructor
    · rintro ⟨z, hz⟩
      have hR : (N : ℝ) = (z : ℝ) * ((q * p ^ (r + 1) : ℕ) : ℝ) := (div_eq_iff hden0).mp hz
      have hnat : N = z * (q * p ^ (r + 1)) := by exact_mod_cast hR
      exact ⟨z, by rw [hnat, mul_comm]⟩
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [hz, Nat.cast_mul]; exact mul_div_cancel_left₀ (z : ℝ) hden0
  have hmul_iff : q * p ^ (r + 1) ∣ N ↔ q ∣ N ∧ p ^ (r + 1) ∣ N :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
     fun ⟨h1, h2⟩ => hcop_pow.mul_dvd_of_dvd_of_dvd h1 h2⟩
  rw [hiff_dvd, hmul_iff]
  constructor
  · rintro ⟨hqN, hpN⟩
    constructor
    · rw [hN_q] at hqN
      have h1 : q ∣ (b - r + 1) * p ^ (2 * r + 1) :=
        (Nat.dvd_add_left (dvd_mul_right q _)).mp hqN
      exact (hcop.pow_right (2 * r + 1)).dvd_of_dvd_mul_right h1
    · rw [hN_p] at hpN
      have h1 : p ^ (r + 1) ∣ q * (2 * r * p ^ r + (b - r) * q) :=
        (Nat.dvd_add_right (dvd_mul_right _ _)).mp hpN
      exact hcop_pow.symm.dvd_of_dvd_mul_left h1
  · rintro ⟨hqb, hpb⟩
    constructor
    · rw [hN_q]
      exact dvd_add (dvd_mul_of_dvd_left hqb _) (dvd_mul_right q _)
    · rw [hN_p]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hpb q)

/-- Clean `p = 2` specialization: for every odd prime `q` with `2^r < q < 2^(r+1)` and `b ≥ r`,
`G (q * 2 ^ b)` is a natural number iff `q ∣ (b - r + 1)` and `2 ^ (r + 1) ∣ (b - r)`. -/
theorem G_odd_prime_mul_two_pow_eq_nat_iff {q r b : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    (hq_lo : 2 ^ r < q) (hq_hi : q < 2 ^ (r + 1)) (hb : r ≤ b) :
    (∃ z : ℕ, G (q * 2 ^ b) = z) ↔ q ∣ (b - r + 1) ∧ 2 ^ (r + 1) ∣ (b - r) := by
  rw [G_prime_mul_prime_pow_height_eq_nat_iff Nat.prime_two hq hq_lo hq_hi hb]
  have hcop : Nat.Coprime (2 ^ (r + 1)) q :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr hq_odd.symm).pow_left (r + 1)
  have heq : 2 * r * 2 ^ r + (b - r) * q = 2 ^ (r + 1) * r + (b - r) * q := by
    rw [pow_succ]; ring
  rw [heq, Nat.dvd_add_right (dvd_mul_right _ _)]
  exact and_congr_right fun _ =>
    ⟨fun h => hcop.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h q⟩

/-- Independent recovery of Family III (`r = 1`, `q = 3`, `p = 2`): `G (3 * 2 ^ b) = (17 * b + 3) / 12`. -/
theorem G_three_mul_two_pow_via_height {b : ℕ} (hb : 1 ≤ b) :
    G (3 * 2 ^ b) = (17 * (b : ℝ) + 3) / 12 ∧
      ((∃ z : ℕ, G (3 * 2 ^ b) = z) ↔ b % 12 = 9) := by
  have hform := G_prime_mul_prime_pow_height Nat.prime_two Nat.prime_three (r := 1) (b := b)
    (by norm_num) (by norm_num) hb
  have hval : G (3 * 2 ^ b) = (17 * (b : ℝ) + 3) / 12 := by
    rw [hform]
    have hsub : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb]; norm_num
    push_cast [hsub]; ring
  refine ⟨hval, ?_⟩
  rw [G_odd_prime_mul_two_pow_eq_nat_iff Nat.prime_three (by omega) (r := 1)
    (by norm_num) (by norm_num) hb]
  omega

/-- Height `r = 2` corollary: `G (5 * 2 ^ b) = (57 * b - 2) / 40` for `b ≥ 2`, integer iff `b % 40 = 26`. -/
theorem G_five_mul_two_pow {b : ℕ} (hb : 2 ≤ b) :
    G (5 * 2 ^ b) = (57 * (b : ℝ) - 2) / 40 ∧
      ((∃ z : ℕ, G (5 * 2 ^ b) = z) ↔ b % 40 = 26) := by
  have hform := G_prime_mul_prime_pow_height Nat.prime_two Nat.prime_five (r := 2) (b := b)
    (by norm_num) (by norm_num) hb
  have hval : G (5 * 2 ^ b) = (57 * (b : ℝ) - 2) / 40 := by
    rw [hform]
    have hsub : ((b - 2 : ℕ) : ℝ) = (b : ℝ) - 2 := by rw [Nat.cast_sub hb]; norm_num
    push_cast [hsub]; ring
  refine ⟨hval, ?_⟩
  rw [G_odd_prime_mul_two_pow_eq_nat_iff Nat.prime_five (by omega) (r := 2)
    (by norm_num) (by norm_num) hb]
  omega

private lemma prime_eleven : Nat.Prime 11 := by
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm1 hmlt hd => ?_⟩
  obtain ⟨k, hk⟩ := hd
  have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Height `r = 3` corollary: `G (11 * 2 ^ b) = (249 * b - 91) / 176` for `b ≥ 3`, integer iff `b % 176 = 35`.
Smallest witness: `b = 35`, `n = 11 * 2 ^ 35 = 377957122048`, `G = (249 * 35 - 91) / 176 = 49`. -/
theorem G_eleven_mul_two_pow {b : ℕ} (hb : 3 ≤ b) :
    G (11 * 2 ^ b) = (249 * (b : ℝ) - 91) / 176 ∧
      ((∃ z : ℕ, G (11 * 2 ^ b) = z) ↔ b % 176 = 35) := by
  have hform := G_prime_mul_prime_pow_height Nat.prime_two prime_eleven (r := 3) (b := b)
    (by norm_num) (by norm_num) hb
  have hval : G (11 * 2 ^ b) = (249 * (b : ℝ) - 91) / 176 := by
    rw [hform]
    have hsub : ((b - 3 : ℕ) : ℝ) = (b : ℝ) - 3 := by rw [Nat.cast_sub hb]; norm_num
    push_cast [hsub]; ring
  refine ⟨hval, ?_⟩
  rw [G_odd_prime_mul_two_pow_eq_nat_iff prime_eleven (by omega) (r := 3)
    (by norm_num) (by norm_num) hb]
  omega

private lemma exists_mul_emod_eq_one {a n : ℕ} (hcop : Nat.Coprime a n) (hn : 1 < n) :
    ∃ x : ℕ, (a * x) % n = 1 := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a n + (n : ℤ) * Nat.gcdB a n := by
    have := Nat.gcd_eq_gcd_ab a n
    rw [hcop.gcd_eq_one, Nat.cast_one] at this
    exact this
  let r : ℤ := Nat.gcdA a n % (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hn0
  refine ⟨r.toNat, ?_⟩
  have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hmod : ((a * r.toNat : ℕ) : ℤ) % (n : ℤ) = 1 := by
    push_cast [hr_cast]
    have h1 : (a : ℤ) * r % (n : ℤ) = (a : ℤ) * Nat.gcdA a n % (n : ℤ) := by
      simp [r, Int.mul_emod]
    rw [h1]
    have h2 : (a : ℤ) * Nat.gcdA a n = 1 + (n : ℤ) * (-Nat.gcdB a n) := by linarith
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact_mod_cast hmod

/-- Universal CRT infinitude for EVERY ordered pair of distinct primes `(p, q)`. -/
theorem infinite_nat_G_every_prime_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (M : ℕ) :
    ∃ b ≥ M, ∃ z : ℕ, G (q * p ^ b) = z := by
  let r := Nat.log p q
  have hq_le : p ^ r ≤ q := Nat.pow_log_le_self p hq.ne_zero
  have hq_ne : p ^ r ≠ q := by
    intro heq
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [hr0, pow_zero] at heq; exact hq.ne_one heq.symm
    · have hpd : p ∣ q := heq ▸ dvd_pow_self p hr0
      rcases hq.eq_one_or_self_of_dvd p hpd with h1 | h2
      · exact hp.ne_one h1
      · exact hne h2
  have hq_lo : p ^ r < q := lt_of_le_of_ne hq_le hq_ne
  have hq_hi : q < p ^ (r + 1) := Nat.lt_pow_succ_log_self hp.one_lt q
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hcop_qp : Nat.Coprime q p := hcop_pq.symm
  have hcop_pr_q : Nat.Coprime (p ^ r) q := hcop_pq.pow_left r
  obtain ⟨iq, hiq⟩ := exists_mul_emod_eq_one hcop_qp hp.one_lt
  obtain ⟨ipr, hipr⟩ := exists_mul_emod_eq_one hcop_pr_q hq.one_lt
  let mp : ℕ := iq * (p - (2 * r) % p)
  let mq : ℕ := ipr * (q - 1)
  let crt := Nat.chineseRemainder hcop_pq mp mq
  let m : ℕ := crt.val + M * (p * q)
  let b : ℕ := r + p ^ r * m
  have hb_ge_r : r ≤ b := Nat.le_add_right r _
  have hb_ge_M : M ≤ b := by
    have h1 : 0 < p ^ r := pow_pos hp.pos r
    have h2 : 0 < p * q := mul_pos hp.pos hq.pos
    have h3 : M ≤ m := le_trans (Nat.le_mul_of_pos_right M h2) (Nat.le_add_left _ _)
    exact le_trans h3 (le_trans (Nat.le_mul_of_pos_left m h1) (Nat.le_add_left _ _))
  refine ⟨b, hb_ge_M, (G_prime_mul_prime_pow_height_eq_nat_iff hp hq hq_lo hq_hi hb_ge_r).mpr ?_⟩
  have hsub : b - r = p ^ r * m := Nat.add_sub_cancel_left r _
  rw [hsub]
  constructor
  · have hm_mod : m ≡ mq [MOD q] := by
      have h1 : crt.val ≡ mq [MOD q] := crt.property.2
      have h2 : M * (p * q) ≡ 0 [MOD q] := by
        rw [Nat.modEq_zero_iff_dvd]; exact ⟨M * p, by ring⟩
      simpa using h1.add h2
    have hmul : p ^ r * m ≡ p ^ r * mq [MOD q] := hm_mod.mul_left (p ^ r)
    have hmq_val : p ^ r * mq ≡ q - 1 [MOD q] := by
      show (p ^ r * (ipr * (q - 1))) % q = (q - 1) % q
      rw [← mul_assoc, Nat.mul_mod, hipr, one_mul, Nat.mod_mod]
    have htot : p ^ r * m + 1 ≡ (q - 1) + 1 [MOD q] := (hmul.trans hmq_val).add_right 1
    rw [Nat.sub_add_cancel hq.pos] at htot
    exact Nat.dvd_of_mod_eq_zero (by rw [htot, Nat.mod_self])
  · have hrew : 2 * r * p ^ r + p ^ r * m * q = p ^ r * (2 * r + m * q) := by ring
    rw [hrew, pow_succ]
    refine mul_dvd_mul_left (p ^ r) ?_
    have hm_mod : m ≡ mp [MOD p] := by
      have h1 : crt.val ≡ mp [MOD p] := crt.property.1
      have h2 : M * (p * q) ≡ 0 [MOD p] := by
        rw [Nat.modEq_zero_iff_dvd]; exact ⟨M * q, by ring⟩
      simpa using h1.add h2
    have hmul : m * q ≡ mp * q [MOD p] := hm_mod.mul_right q
    have hmp_val : mp * q ≡ p - (2 * r) % p [MOD p] := by
      show (iq * (p - (2 * r) % p) * q) % p = (p - (2 * r) % p) % p
      rw [show iq * (p - (2 * r) % p) * q = (q * iq) * (p - (2 * r) % p) by ring,
          Nat.mul_mod, hiq, one_mul, Nat.mod_mod]
    have h2r : 2 * r ≡ (2 * r) % p [MOD p] := (Nat.mod_modEq (2 * r) p).symm
    have htot : 2 * r + m * q ≡ (2 * r) % p + (p - (2 * r) % p) [MOD p] :=
      h2r.add (hmul.trans hmp_val)
    have hlt : (2 * r) % p < p := Nat.mod_lt _ hp.pos
    rw [Nat.add_sub_cancel' hlt.le] at htot
    exact Nat.dvd_of_mod_eq_zero (by rw [htot, Nat.mod_self])

/-! ## Section 2: `sqrt(n)`-Smoothness Certificate and Semiprime Exclusion -/

private lemma G_mul_large_prime_eq {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hmp : m < p) :
    G (m * p) = 2 * G m + (m : ℝ) / p := by
  let τ := m.divisors.card
  have hτ_pos : 0 < τ := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, hm.ne'⟩⟩
  have hfin : {d : ℕ | d ∣ m}.Finite :=
    m.divisors.finite_toSet.subset fun _ hd => Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩
  have hcard : hfin.toFinset.card = τ := by
    congr 1; ext d; simp [Set.Finite.mem_toFinset, Nat.mem_divisors, hm.ne']
  have hmono_m : ∀ {i j}, i < j → j < τ → Nat.nth (· ∣ m) i < Nat.nth (· ∣ m) j :=
    fun hij hj => Nat.nth_strictMonoOn hfin (hcard.symm ▸ hij.trans hj) (hcard.symm ▸ hj) hij
  have hdvd_m : ∀ i < τ, Nat.nth (· ∣ m) i ∣ m := fun i hi =>
    Nat.nth_mem_of_lt_card (p := (· ∣ m)) hfin (hcard.symm ▸ hi)
  have hle_m : ∀ i < τ, Nat.nth (· ∣ m) i ≤ m := fun i hi =>
    Nat.le_of_dvd hm (hdvd_m i hi)
  have hpos_m : ∀ i < τ, 0 < Nat.nth (· ∣ m) i := fun i hi =>
    Nat.pos_of_dvd_of_pos (hdvd_m i hi) hm
  have hnth0 : Nat.nth (· ∣ m) 0 = 1 := by
    have h1 : Nat.count (· ∣ m) 1 = 0 := by
      rw [Nat.count_eq_card_filter_range]
      simp [Finset.filter_eq_empty_iff, hm.ne']
    have := Nat.nth_count (p := (· ∣ m)) (one_dvd m)
    rwa [h1] at this
  have hnth_last : Nat.nth (· ∣ m) (τ - 1) = m := by
    have hcm : Nat.count (· ∣ m) m = τ - 1 := by
      have hfilt : (Finset.range m).filter (· ∣ m) = m.divisors.erase m := by
        ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Nat.mem_divisors]
        constructor
        · rintro ⟨hdlt, hdd⟩; exact ⟨hdlt.ne, hdd, hm.ne'⟩
        · rintro ⟨hne, hdd, _⟩; exact ⟨lt_of_le_of_ne (Nat.le_of_dvd hm hdd) hne, hdd⟩
      rw [Nat.count_eq_card_filter_range, hfilt,
          Finset.card_erase_of_mem (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)]
    have := Nat.nth_count (p := (· ∣ m)) (dvd_refl m)
    rwa [hcm] at this
  let seq : ℕ → ℕ := fun k => if k < τ then Nat.nth (· ∣ m) k else p * Nat.nth (· ∣ m) (k - τ)
  have hmono : ∀ {i j}, i < j → j < 2 * τ → seq i < seq j := by
    intro i j hij hj
    by_cases hi : i < τ <;> by_cases hj' : j < τ
    · simp only [seq, hi, hj', ite_true]; exact hmono_m hij hj'
    · simp only [seq, hi, hj', ite_true, ite_false]
      calc Nat.nth (· ∣ m) i ≤ m := hle_m i hi
        _ < p := hmp
        _ = p * 1 := (mul_one p).symm
        _ ≤ p * Nat.nth (· ∣ m) (j - τ) := Nat.mul_le_mul_left p (hpos_m _ (by omega))
    · omega
    · simp only [seq, hi, hj', ite_false]
      exact Nat.mul_lt_mul_of_pos_left (hmono_m (by omega) (by omega)) hp.pos
  have hdvd_s : ∀ i < 2 * τ, seq i ∣ m * p := by
    intro i hi
    by_cases hi' : i < τ
    · simp only [seq, hi', ite_true]; exact (hdvd_m i hi').trans (dvd_mul_right m p)
    · simp only [seq, hi', ite_false]
      rw [mul_comm p]; exact mul_dvd_mul_right (hdvd_m _ (by omega)) p
  have hsurj : ∀ d, d ∣ m * p → ∃ i < 2 * τ, seq i = d := by
    intro d hd
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    have hc : Nat.count (· ∣ m) d1 < τ := hcard ▸ Nat.count_lt_card hfin hd1
    have hn1 : Nat.nth (· ∣ m) (Nat.count (· ∣ m) d1) = d1 := Nat.nth_count (p := (· ∣ m)) hd1
    rcases hp.eq_one_or_self_of_dvd d2 hd2 with rfl | rfl
    · exact ⟨Nat.count (· ∣ m) d1, by omega, by simp [seq, hc, hn1]⟩
    · refine ⟨τ + Nat.count (· ∣ m) d1, by omega, ?_⟩
      simp [seq, show ¬ τ + Nat.count (· ∣ m) d1 < τ by omega, hn1, mul_comm]
  obtain ⟨_, hG⟩ := G_eq_sum_of_strictMono_divisors (mul_pos hm hp.pos) seq hmono hdvd_s hsurj
  rw [hG, show 2 * τ - 1 = (τ - 1 + 1) + (τ - 1) by omega,
      Finset.sum_range_add, Finset.sum_range_succ]
  have hGm : G m = ∑ k ∈ Finset.range (τ - 1),
      (Nat.nth (· ∣ m) k : ℝ) / Nat.nth (· ∣ m) (k + 1) := by
    rw [G]; exact Fin.sum_univ_eq_sum_range
      (fun k => (Nat.nth (· ∣ m) k : ℝ) / Nat.nth (· ∣ m) (k + 1)) (τ - 1)
  have hs1 : ∑ k ∈ Finset.range (τ - 1), (seq k : ℝ) / seq (k + 1) = G m := by
    rw [hGm]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [seq, show k < τ by omega, show k + 1 < τ by omega]
  have hs2 : (seq (τ - 1) : ℝ) / seq (τ - 1 + 1) = (m : ℝ) / p := by
    rw [show τ - 1 + 1 = τ by omega]
    simp [seq, show τ - 1 < τ by omega, hnth_last, hnth0]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hs3 : ∑ k ∈ Finset.range (τ - 1),
      (seq (τ - 1 + 1 + k) : ℝ) / seq (τ - 1 + 1 + k + 1) = G m := by
    rw [hGm]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp only [seq, show τ - 1 + 1 = τ by omega,
      show ¬ τ + k < τ by omega, show ¬ τ + k + 1 < τ by omega, ite_false,
      show τ + k - τ = k by omega, show τ + k + 1 - τ = k + 1 by omega]
    push_cast; exact mul_div_mul_left _ _ hp0
  rw [hs1, hs2, hs3]; ring

private lemma mul_G_is_nat (m : ℕ) (hm : 0 < m) : ∃ w : ℕ, (m : ℝ) * G m = w := by
  rw [G, Finset.mul_sum]
  have hfin : {d : ℕ | d ∣ m}.Finite :=
    m.divisors.finite_toSet.subset fun _ hd => Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩
  have hcard : hfin.toFinset.card = m.divisors.card := by
    congr 1; ext d; simp [Set.Finite.mem_toFinset, Nat.mem_divisors, hm.ne']
  have hterm : ∀ i : Fin (m.divisors.card - 1),
      (m : ℝ) * ((Nat.nth (· ∣ m) i : ℝ) / Nat.nth (· ∣ m) (i + 1)) =
        ((Nat.nth (· ∣ m) i * (m / Nat.nth (· ∣ m) (i + 1)) : ℕ) : ℝ) := by
    intro i
    have hd : Nat.nth (· ∣ m) (i + 1) ∣ m :=
      Nat.nth_mem_of_lt_card (p := (· ∣ m)) hfin (hcard.symm ▸ by omega)
    have hpos : 0 < Nat.nth (· ∣ m) (i + 1) := Nat.pos_of_dvd_of_pos hd hm
    have hne : (Nat.nth (· ∣ m) (i + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have heq : (m : ℝ) = (Nat.nth (· ∣ m) (i + 1) : ℝ) * ((m / Nat.nth (· ∣ m) (i + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd).symm
    push_cast; rw [heq]; field_simp [hne]
  refine ⟨∑ i : Fin (m.divisors.card - 1), Nat.nth (· ∣ m) i * (m / Nat.nth (· ∣ m) (i + 1)), ?_⟩
  rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => hterm i

/-- `sqrt(n)`-smoothness certificate: if `2 ≤ n` and `G n` is a natural number,
then EVERY prime factor `p ∣ n` satisfies `p ^ 2 ≤ n` (i.e. `p ≤ ⌊√n⌋`). -/
theorem prime_sq_le_of_G_eq_nat {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hpn : p ∣ n)
    (hG : ∃ z : ℕ, G n = z) : p ^ 2 ≤ n := by
  by_contra hlt
  have hlt' : n < p ^ 2 := Nat.lt_of_not_ge hlt
  obtain ⟨m, rfl⟩ := hpn
  have hm_pos : 0 < m := by
    rcases eq_or_ne m 0 with rfl | h0
    · simp at hn
    · omega
  have hmp : m < p := by nlinarith [sq p]
  rw [mul_comm p m, G_mul_large_prime_eq hm_pos hp hmp] at hG
  obtain ⟨z, hz⟩ := hG
  obtain ⟨w, hw⟩ := mul_G_is_nat m hm_pos
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hR : 2 * (p : ℝ) * (w : ℝ) + (m : ℝ) * (m : ℝ) = (z : ℝ) * (m : ℝ) * (p : ℝ) := by
    have hmul := congrArg (fun x => (m : ℝ) * (p : ℝ) * x) hz
    have h1 : (m : ℝ) * (p : ℝ) * (2 * G m + (m : ℝ) / p) =
        2 * (p : ℝ) * ((m : ℝ) * G m) + (m : ℝ) * (m : ℝ) := by
      field_simp [hp0]
    rw [h1, hw] at hmul; linarith
  have hN : 2 * p * w + m * m = z * m * p := by exact_mod_cast hR
  have hp_mm : p ∣ m * m := by
    have h1 : p ∣ 2 * p * w + m * m := hN ▸ ⟨z * m, by ring⟩
    exact (Nat.dvd_add_right ⟨2 * w, by ring⟩).mp h1
  have hp_m : p ∣ m := (hp.dvd_mul.mp hp_mm).elim id id
  exact absurd (Nat.le_of_dvd hm_pos hp_m) (by omega)

/-- No squarefree semiprime `p * q` (`p, q` distinct primes) has integer `G (p * q)`. -/
theorem G_semiprime_not_nat {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ ∃ z : ℕ, G (p * q) = z := by
  intro hG
  have hn2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := prime_sq_le_of_G_eq_nat hn2 hq (dvd_mul_left q p) hG
    nlinarith [sq q]
  · have := prime_sq_le_of_G_eq_nat hn2 hp (dvd_mul_right p q) hG
    nlinarith [sq p]

/-! ## Section 3: Exact Refutation of Live OEIS A227993 Comment #1 (`G(4^m) = m ≠ 2m`) -/

/-- For every `m ≥ 1`, `G (4 ^ m) = m` and `G (4 ^ m) ≠ 2 * m`.
Refutes the arithmetic typo `Sum_{i=1..q-1} d(i)/d(i+1) = 2m` in Comment 1 of OEIS A227993. -/
theorem G_four_pow_eq_and_ne_two_mul {m : ℕ} (hm : 1 ≤ m) :
    G (4 ^ m) = (m : ℝ) ∧ G (4 ^ m) ≠ ((2 * m : ℕ) : ℝ) := by
  have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hpos : 0 < 2 ^ (2 * m) := by positivity
  obtain ⟨_, hG⟩ := G_eq_sum_of_strictMono_divisors hpos (fun i => 2 ^ i) (M := 2 * m + 1)
    (fun hij _ => Nat.pow_lt_pow_right (by norm_num) hij)
    (fun i hi => pow_dvd_pow 2 (by omega))
    (fun d hd => by
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      exact ⟨i, by omega, rfl⟩)
  have hval : G (4 ^ m) = (m : ℝ) := by
    rw [h4, hG, Nat.add_sub_cancel]
    have ht : ∀ k ∈ Finset.range (2 * m),
        ((2 ^ k : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) = 1 / 2 := by
      intro k _
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      push_cast; rw [pow_succ]; field_simp [h2k]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  intro hc
  have hnat : m = 2 * m := by exact_mod_cast hc
  omega

#print axioms G_prime_mul_prime_pow_height
#print axioms G_prime_mul_prime_pow_height_eq_nat_iff
#print axioms G_odd_prime_mul_two_pow_eq_nat_iff
#print axioms G_three_mul_two_pow_via_height
#print axioms G_five_mul_two_pow
#print axioms G_eleven_mul_two_pow
#print axioms infinite_nat_G_every_prime_pair
#print axioms prime_sq_le_of_G_eq_nat
#print axioms G_semiprime_not_nat
#print axioms G_four_pow_eq_and_ne_two_mul

end Erdos673
