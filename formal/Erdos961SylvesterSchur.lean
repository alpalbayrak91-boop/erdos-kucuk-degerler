import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Erdos Problem 961: Sylvester-Schur Theorem

Universal symbolic Lean 4 + Mathlib proof of `Erdos961.erdos_961.sylvester_schur`:
for every `k > 0` and every `m >= k + 1`, the interval `[m, m + k)` contains an
integer divisible by a prime `p > k` (i.e. not in `Nat.smoothNumbers (k + 1)`).

Upstream target:
`FormalConjectures/ErdosProblems/961.lean` :: `Erdos961.erdos_961.sylvester_schur`.

Proof method (Erdos 1934, elementary binomial-coefficient argument):
1. If every `i in [m, m + k)` is `(k + 1)`-smooth, then `n.choose k` (where
   `n = m + k - 1 >= 2 * k`) has all prime factors `<= k`.
2. Using Mathlib's `Nat.pow_factorization_choose_le`, `Nat.factorization_choose_le_one`,
   `Nat.factorization_choose_of_lt_three_mul`, `primorial_le_four_pow`, and
   `Nat.four_pow_lt_mul_centralBinom`, we obtain pure `Nat` upper and lower bounds
   on `n.choose k`.
3. For `k >= 2200`, these bounds yield a contradiction for all `n >= 2 * k`.
4. For `14 <= k < 2200`, the large-`n` regime is closed symbolically and the bounded
   regime is covered by five kernel-verified prime ladders (`decide`, zero `native_decide`).
5. For `1 <= k <= 13`, `k = 1, 2` are closed directly and `3 <= k <= 13` are closed
   by the symbolic large-`n` bound plus a fast kernel-verified prime-stripping check.
-/

namespace Erdos961

noncomputable def Erdos961Prop (k n : ℕ) : Prop :=
  ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)

section Auxiliary

private def piCount (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter Nat.Prime).card

private lemma prime_mod_six_of_gt_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3d : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  omega

private lemma piCount_add_six_le (N : ℕ) (hN : 3 ≤ N) :
    piCount (N + 6) ≤ piCount N + 2 := by
  unfold piCount
  have hsplit : Finset.range (N + 6 + 1) = Finset.range (N + 1) ∪ Finset.Ico (N + 1) (N + 7) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.filter_union]
  calc
    ((Finset.range (N + 1)).filter Nat.Prime ∪ (Finset.Ico (N + 1) (N + 7)).filter Nat.Prime).card
      ≤ ((Finset.range (N + 1)).filter Nat.Prime).card +
          ((Finset.Ico (N + 1) (N + 7)).filter Nat.Prime).card := Finset.card_union_le _ _
    _ ≤ ((Finset.range (N + 1)).filter Nat.Prime).card + 2 := by
      apply Nat.add_le_add_left
      have hsub : (Finset.Ico (N + 1) (N + 7)).filter Nat.Prime ⊆
          (Finset.Ico (N + 1) (N + 7)).filter (fun x => x % 6 = 1 ∨ x % 6 = 5) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
        exact ⟨hx.1, prime_mod_six_of_gt_three hx.2 (by omega)⟩
      refine (Finset.card_le_card hsub).trans ?_
      have hcard : ∀ r : ℕ, r < 6 →
          ((Finset.Ico (N + 1) (N + 7)).filter (fun x => x % 6 = r)).card ≤ 1 := by
        intro r _
        rw [Finset.card_le_one]
        intro a ha b hb
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
        omega
      have hunion : (Finset.Ico (N + 1) (N + 7)).filter (fun x => x % 6 = 1 ∨ x % 6 = 5) =
          (Finset.Ico (N + 1) (N + 7)).filter (fun x => x % 6 = 1) ∪
          (Finset.Ico (N + 1) (N + 7)).filter (fun x => x % 6 = 5) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        tauto
      rw [hunion]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hcard 1 (by omega)) (hcard 5 (by omega)))

private lemma piCount_le_div_three_add_two (N : ℕ) : piCount N ≤ N / 3 + 2 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h9 : N < 9
    · interval_cases N <;> decide
    · have hge : 3 ≤ N - 6 := by omega
      have hstep := piCount_add_six_le (N - 6) hge
      have heq : N - 6 + 6 = N := by omega
      rw [heq] at hstep
      have hprev := ih (N - 6) (by omega)
      omega

private lemma piCount_le_div_three {N : ℕ} (hN : 33 ≤ N) : piCount N ≤ N / 3 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h39 : N < 39
    · interval_cases N <;> decide
    · have hge : 33 ≤ N - 6 := by omega
      have hstep := piCount_add_six_le (N - 6) (by omega)
      have heq : N - 6 + 6 = N := by omega
      rw [heq] at hstep
      have hprev := ih (N - 6) (by omega) hge
      omega

private lemma piCount_le_div_two {N : ℕ} (hN : 8 ≤ N) : piCount N ≤ N / 2 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h14 : N < 14
    · interval_cases N <;> decide
    · have hge : 8 ≤ N - 6 := by omega
      have hstep := piCount_add_six_le (N - 6) (by omega)
      have heq : N - 6 + 6 = N := by omega
      rw [heq] at hstep
      have hprev := ih (N - 6) (by omega) hge
      omega

private lemma not_mem_smoothNumbers_of_prime_gt {k p : ℕ} (hp : p.Prime) (hpk : k < p) :
    ¬ p ∈ Nat.smoothNumbers (k + 1) := by
  rw [Nat.mem_smoothNumbers]
  push Not
  intro hp0
  exact ⟨p, (Nat.mem_primeFactorsList hp0).mpr ⟨hp, dvd_rfl⟩, by omega⟩

private lemma descFactorial_eq_prod_range_aux (n k : ℕ) :
    n.descFactorial k = ∏ j ∈ Finset.range k, (n - j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, ih]

private lemma choose_mul_factorial_eq_prod (n k : ℕ) :
    n.choose k * k.factorial = ∏ j ∈ Finset.range k, (n - j) := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range_aux]

private lemma choose_dvd_prod_Ico {k m : ℕ} (hk : 0 < k) (hm : k + 1 ≤ m) :
    (m + k - 1).choose k ∣ ∏ i ∈ Finset.Ico m (m + k), i := by
  have hle : k ≤ m + k - 1 := by omega
  have hdesc : (m + k - 1).descFactorial k = ∏ i ∈ Finset.Ico m (m + k), i := by
    rw [descFactorial_eq_prod_range_aux]
    refine Finset.prod_bij (fun i _ => m + k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Ico]
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_range] at ha hb
      omega
    · intro b hb
      simp only [Finset.mem_Ico] at hb
      refine ⟨m + k - 1 - b, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · omega
    · intro _ _; rfl
  refine ⟨k.factorial, ?_⟩
  rw [← hdesc, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℕ}
    (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h; exact (hp.ne_one h).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hpi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

private lemma choose_factorization_eq_zero_of_smooth_interval {k m : ℕ} (hk : 0 < k)
    (hm : k + 1 ≤ m) (hsmooth : ∀ i ∈ Set.Ico m (m + k), i ∈ Nat.smoothNumbers (k + 1))
    {p : ℕ} (hpk : k < p) : ((m + k - 1).choose k).factorization p = 0 := by
  by_cases hp : p.Prime
  · by_contra hne
    have hdvd_choose : p ∣ (m + k - 1).choose k :=
      Nat.dvd_of_factorization_pos hne
    have hdvd_prod : p ∣ ∏ i ∈ Finset.Ico m (m + k), i :=
      dvd_trans hdvd_choose (choose_dvd_prod_Ico hk hm)
    obtain ⟨i, hi, hpi⟩ := prime_dvd_finset_prod hp hdvd_prod
    have hi_set : i ∈ Set.Ico m (m + k) := by
      simpa only [Finset.mem_Ico, Set.mem_Ico] using hi
    have his := hsmooth i hi_set
    rw [Nat.mem_smoothNumbers] at his
    have hmem : p ∈ i.primeFactorsList := (Nat.mem_primeFactorsList his.1).mpr ⟨hp, hpi⟩
    have hlt := his.2 p hmem
    omega
  · exact Nat.factorization_eq_zero_of_not_prime _ hp

private lemma choose_le_pow_piCount {n k : ℕ} (hkn : k ≤ n) (hn : 0 < n)
    (hpf : ∀ p, k < p → (n.choose k).factorization p = 0) :
    n.choose k ≤ n ^ piCount k := by
  rw [← Nat.prod_pow_factorization_choose n k hkn]
  have hprod_eq : ∏ p ∈ Finset.range (n + 1), p ^ (n.choose k).factorization p =
      ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n.choose k).factorization p := by
    rw [← Finset.prod_filter_ne_one]
    symm
    rw [← Finset.prod_filter_ne_one]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hpk, _⟩, hne1⟩
      refine ⟨by omega, hne1⟩
    · rintro ⟨_, hne1⟩
      have hfac : (n.choose k).factorization p ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hne1; exact hne1 rfl
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfac)
      have hple : p ≤ k := by
        by_contra hgt; exact hfac (hpf p (by omega))
      exact ⟨⟨by omega, hp⟩, hne1⟩
  rw [hprod_eq]
  calc
    ∏ p ∈ (Finset.range (k + 1)).filter Nat.Prime, p ^ (n.choose k).factorization p
      ≤ ∏ _p ∈ (Finset.range (k + 1)).filter Nat.Prime, n :=
        Finset.prod_le_prod (fun p _ => Nat.pow_factorization_choose_le hn)
    _ = n ^ piCount k := by rw [Finset.prod_const]; rfl

private lemma choose_le_sqrt_mul_primorial {n k M : ℕ} (hkn : k ≤ n) (hn : 0 < n)
    (hpf : ∀ p, M < p → (n.choose k).factorization p = 0) :
    n.choose k ≤ n ^ piCount (Nat.sqrt n) * 4 ^ M := by
  rw [← Nat.prod_pow_factorization_choose n k hkn]
  have hprod_eq : ∏ p ∈ Finset.range (n + 1), p ^ (n.choose k).factorization p =
      ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, p ^ (n.choose k).factorization p := by
    rw [← Finset.prod_filter_ne_one]
    symm
    rw [← Finset.prod_filter_ne_one]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, _⟩, hne1⟩
      have hfac : (n.choose k).factorization p ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hne1; exact hne1 rfl
      have hpn : p ≤ n := by
        by_contra hgt
        exact hfac (Nat.factorization_choose_eq_zero_of_lt (by omega))
      exact ⟨by omega, hne1⟩
    · rintro ⟨_, hne1⟩
      have hfac : (n.choose k).factorization p ≠ 0 := by
        intro h0; rw [h0, pow_zero] at hne1; exact hne1 rfl
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfac)
      have hpM : p ≤ M := by
        by_contra hgt; exact hfac (hpf p (by omega))
      exact ⟨⟨by omega, hp⟩, hne1⟩
  rw [hprod_eq]
  rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.range (M + 1)).filter Nat.Prime)
    (fun p => p ≤ Nat.sqrt n)]
  apply Nat.mul_le_mul
  · calc
      ∏ p ∈ ((Finset.range (M + 1)).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n),
          p ^ (n.choose k).factorization p
        ≤ ∏ _p ∈ ((Finset.range (M + 1)).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n), n :=
          Finset.prod_le_prod (fun p _ => Nat.pow_factorization_choose_le hn)
      _ = n ^ (((Finset.range (M + 1)).filter Nat.Prime).filter (fun p => p ≤ Nat.sqrt n)).card :=
          Finset.prod_const _
      _ ≤ n ^ piCount (Nat.sqrt n) := by
          apply Nat.pow_le_pow_right hn
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.1.2⟩
  · calc
      ∏ p ∈ ((Finset.range (M + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ Nat.sqrt n),
          p ^ (n.choose k).factorization p
        ≤ ∏ p ∈ ((Finset.range (M + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ Nat.sqrt n), p := by
          apply Finset.prod_le_prod
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range, not_le] at hp
          have hsq : n < p ^ 2 := by
            have h1 : Nat.sqrt n + 1 ≤ p := hp.2
            have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
            nlinarith
          have hle1 : (n.choose k).factorization p ≤ 1 := Nat.factorization_choose_le_one hsq
          calc
            p ^ (n.choose k).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.2.pos hle1
            _ = p := pow_one p
      _ ≤ ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le
          · exact Finset.filter_subset _ _
          · intro p hp _
            simp only [Finset.mem_filter] at hp
            exact hp.2.one_le
      _ = primorial M := rfl
      _ ≤ 4 ^ M := primorial_le_four_pow M

private lemma pow_le_pow_mul_choose {n k : ℕ} (hkn : k ≤ n) :
    n ^ k ≤ k ^ k * n.choose k := by
  suffices h : n ^ k * k.factorial ≤ k ^ k * (n.choose k * k.factorial) by
    rw [← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.factorial_pos k)
  have hfact : n.choose k * k.factorial = ∏ j ∈ Finset.range k, (n - j) :=
    choose_mul_factorial_eq_prod n k
  have hkfact : k.factorial = ∏ j ∈ Finset.range k, (k - j) := by
    rw [← Nat.descFactorial_self k, descFactorial_eq_prod_range_aux]
  have hpow : ∀ x : ℕ, x ^ k = ∏ _j ∈ Finset.range k, x := fun x => by simp [Finset.prod_const]
  rw [hfact, hkfact, hpow n, hpow k, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro j hj
  simp only [Finset.mem_range] at hj
  have h1 : j ≤ k := hj.le
  have h2 : j ≤ n := le_trans h1 hkn
  zify [h1, h2]
  nlinarith

private lemma pow_mul_centralBinom_le_pow_mul_choose {n k : ℕ} (h2k : 2 * k ≤ n) :
    n ^ k * Nat.centralBinom k ≤ (2 * k) ^ k * n.choose k := by
  suffices h : n ^ k * (Nat.centralBinom k * k.factorial) ≤
      (2 * k) ^ k * (n.choose k * k.factorial) by
    rw [← mul_assoc, ← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.factorial_pos k)
  have hpow : ∀ x : ℕ, x ^ k = ∏ _j ∈ Finset.range k, x := fun x => by simp [Finset.prod_const]
  rw [Nat.centralBinom_eq_two_mul_choose, choose_mul_factorial_eq_prod (2 * k) k,
      choose_mul_factorial_eq_prod n k, hpow n, hpow (2 * k),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro j hj
  simp only [Finset.mem_range] at hj
  have h1 : j ≤ 2 * k := by omega
  have h2 : j ≤ n := by omega
  zify [h1, h2]
  nlinarith

private lemma pow_four_le_two_pow {u : ℕ} (hu : 16 ≤ u) : u ^ 4 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    rw [pow_succ' 2 u]
    have h1 : u ≤ u ^ 2 := by nlinarith
    have h2 : u ^ 2 ≤ u ^ 3 := by nlinarith
    have h3 : 16 * u ^ 3 ≤ u ^ 4 := by
      calc 16 * u ^ 3 ≤ u * u ^ 3 := Nat.mul_le_mul_right _ hu
        _ = u ^ 4 := by ring
    have hstep : (u + 1) ^ 4 ≤ 2 * u ^ 4 := by
      have hexp : (u + 1) ^ 4 = u ^ 4 + 4 * u ^ 3 + 6 * u ^ 2 + 4 * u + 1 := by ring
      omega
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private lemma pow_six_le_two_pow {u : ℕ} (hu : 30 ≤ u) : u ^ 6 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    rw [pow_succ' 2 u]
    have h1 : u ≤ u ^ 2 := by nlinarith
    have h2 : u ^ 2 ≤ u ^ 3 := by nlinarith
    have h3 : u ^ 3 ≤ u ^ 4 := by nlinarith
    have h4 : 30 * u ^ 4 ≤ u ^ 5 := by
      calc 30 * u ^ 4 ≤ u * u ^ 4 := Nat.mul_le_mul_right _ hu
        _ = u ^ 5 := by ring
    have h5 : 30 * u ^ 5 ≤ u ^ 6 := by
      calc 30 * u ^ 5 ≤ u * u ^ 5 := Nat.mul_le_mul_right _ hu
        _ = u ^ 6 := by ring
    have hstep : (u + 1) ^ 6 ≤ 2 * u ^ 6 := by
      have hexp : (u + 1) ^ 6 = u ^ 6 + 6 * u ^ 5 + 15 * u ^ 4 + 20 * u ^ 3 + 15 * u ^ 2 + 6 * u + 1 := by ring
      omega
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

private lemma n_sq_le_k_cube_of_smooth {n k : ℕ} (hk33 : 33 ≤ k) (hkn : k ≤ n)
    (hpf : ∀ p, k < p → (n.choose k).factorization p = 0) : n ^ 2 ≤ k ^ 3 := by
  have hn0 : 0 < n := by omega
  have hlo : n ^ k ≤ k ^ k * n.choose k := pow_le_pow_mul_choose hkn
  have hhi : n.choose k ≤ n ^ piCount k := choose_le_pow_piCount hkn hn0 hpf
  have hpi : piCount k ≤ k / 3 := piCount_le_div_three hk33
  have hcomb : n ^ k ≤ k ^ k * n ^ (k / 3) := hlo.trans (Nat.mul_le_mul_left _ (hhi.trans (Nat.pow_le_pow_right hn0 hpi)))
  have hcube : (n ^ k) ^ 3 ≤ (k ^ k * n ^ (k / 3)) ^ 3 := Nat.pow_le_pow_left hcomb 3
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hcube
  have h3div : k / 3 * 3 ≤ k := Nat.div_mul_le_self k 3
  have hle1 : n ^ (k * 3) ≤ k ^ (k * 3) * n ^ k :=
    hcube.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn0 h3div))
  have hsplit : n ^ (k * 3) = n ^ (2 * k) * n ^ k := by rw [← pow_add]; congr 1; omega
  rw [hsplit] at hle1
  have hcancel : n ^ (2 * k) ≤ k ^ (k * 3) :=
    Nat.le_of_mul_le_mul_right hle1 (pow_pos hn0 k)
  have heq1 : n ^ (2 * k) = (n ^ 2) ^ k := by rw [← pow_mul]
  have heq2 : k ^ (k * 3) = (k ^ 3) ^ k := by rw [← pow_mul, mul_comm]
  rw [heq1, heq2] at hcancel
  by_contra hgt
  push Not at hgt
  have := Nat.pow_lt_pow_left hgt (by omega : k ≠ 0)
  omega

private lemma n_le_k_sq_of_smooth {n k : ℕ} (hk8 : 8 ≤ k) (hkn : k ≤ n)
    (hpf : ∀ p, k < p → (n.choose k).factorization p = 0) : n ≤ k ^ 2 := by
  have hn0 : 0 < n := by omega
  have hlo : n ^ k ≤ k ^ k * n.choose k := pow_le_pow_mul_choose hkn
  have hhi : n.choose k ≤ n ^ piCount k := choose_le_pow_piCount hkn hn0 hpf
  have hpi : piCount k ≤ k / 2 := piCount_le_div_two hk8
  have hcomb : n ^ k ≤ k ^ k * n ^ (k / 2) := hlo.trans (Nat.mul_le_mul_left _ (hhi.trans (Nat.pow_le_pow_right hn0 hpi)))
  have hsq : (n ^ k) ^ 2 ≤ (k ^ k * n ^ (k / 2)) ^ 2 := Nat.pow_le_pow_left hcomb 2
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hsq
  have h2div : k / 2 * 2 ≤ k := Nat.div_mul_le_self k 2
  have hle1 : n ^ (k * 2) ≤ k ^ (k * 2) * n ^ k :=
    hsq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn0 h2div))
  have hsplit : n ^ (k * 2) = n ^ k * n ^ k := by rw [← pow_add]; congr 1; omega
  rw [hsplit] at hle1
  have hcancel : n ^ k ≤ k ^ (k * 2) :=
    Nat.le_of_mul_le_mul_right hle1 (pow_pos hn0 k)
  have heq2 : k ^ (k * 2) = (k ^ 2) ^ k := by rw [← pow_mul, mul_comm]
  rw [heq2] at hcancel
  by_contra hgt
  push Not at hgt
  have := Nat.pow_lt_pow_left hgt (by omega : k ≠ 0)
  omega

private lemma contradiction_subcase_C2 {n k : ℕ} (hk : 1500 ≤ k) (h9k : 9 * k < n)
    (hn2 : n ^ 2 ≤ k ^ 3) (hpf : ∀ p, k < p → (n.choose k).factorization p = 0) : False := by
  have hn0 : 0 < n := by omega
  have h2k : 2 * k ≤ n := by omega
  have hcb : 4 ^ k < k * Nat.centralBinom k := Nat.four_pow_lt_mul_centralBinom k (by omega)
  have hlo1 : n ^ k * 4 ^ k < k * ((2 * k) ^ k * n.choose k) := by
    calc
      n ^ k * 4 ^ k < n ^ k * (k * Nat.centralBinom k) :=
        Nat.mul_lt_mul_of_pos_left hcb (pow_pos hn0 k)
      _ = k * (n ^ k * Nat.centralBinom k) := by ring
      _ ≤ k * ((2 * k) ^ k * n.choose k) :=
        Nat.mul_le_mul_left k (pow_mul_centralBinom_le_pow_mul_choose h2k)
  have hhi : n.choose k ≤ n ^ piCount (Nat.sqrt n) * 4 ^ k :=
    choose_le_sqrt_mul_primorial (by omega) hn0 hpf
  have hpi : piCount (Nat.sqrt n) ≤ Nat.sqrt n / 3 + 2 := piCount_le_div_three_add_two _
  set s := Nat.sqrt n
  set M := s / 3 + 3
  have hstep1 : n ^ k * 4 ^ k < (2 * k) ^ k * (n ^ M * 4 ^ k) := by
    have h1 : k * n.choose k ≤ n ^ M * 4 ^ k := by
      calc
        k * n.choose k ≤ n * (n ^ piCount s * 4 ^ k) :=
          Nat.mul_le_mul (by omega) hhi
        _ = n ^ (piCount s + 1) * 4 ^ k := by rw [pow_succ']; ring
        _ ≤ n ^ M * 4 ^ k := by
          apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_right hn0 (by omega)
    calc
      n ^ k * 4 ^ k < k * ((2 * k) ^ k * n.choose k) := hlo1
      _ = (2 * k) ^ k * (k * n.choose k) := by ring
      _ ≤ (2 * k) ^ k * (n ^ M * 4 ^ k) := Nat.mul_le_mul_left _ h1
  have hstep2 : n ^ k < (2 * k) ^ k * n ^ M := by
    have : n ^ k * 4 ^ k < ((2 * k) ^ k * n ^ M) * 4 ^ k := by
      simpa [mul_assoc] using hstep1
    exact Nat.lt_of_mul_lt_mul_right this
  have h4k : (4 * (2 * k)) ^ k < n ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  have h2pow : 2 ^ (2 * k) < n ^ M := by
    have h1 : (2 * k) ^ k * 4 ^ k < (2 * k) ^ k * n ^ M := by
      calc
        (2 * k) ^ k * 4 ^ k = (4 * (2 * k)) ^ k := by rw [← mul_pow, mul_comm (2 * k) 4]
        _ < n ^ k := h4k
        _ < (2 * k) ^ k * n ^ M := hstep2
    have h2 : 4 ^ k < n ^ M := Nat.lt_of_mul_lt_mul_left h1
    have h42 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rwa [← h42]
  have hs2 : s ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hs_ge : 116 ≤ s := by
    have : 116 * 116 ≤ n := by omega
    exact Nat.le_sqrt.mpr this
  have h10M : 10 * M ≤ 4 * s := by omega
  set u := (2 * k) / M
  have huM_le : u * M ≤ 2 * k := Nat.div_mul_le_self (2 * k) M
  have huM_gt : 2 * k < (u + 1) * M := by
    have hM0 : 0 < M := by omega
    have hdiv : 2 * k < u * M + M := Nat.lt_div_mul_add hM0 (a := 2 * k)
    linarith
  have hus : 5 * k < (u + 1) * s := by nlinarith
  have hs4 : s ^ 4 ≤ k ^ 3 := by nlinarith
  have hu4 : 625 * k < (u + 1) ^ 4 := by
    have h1 : (5 * k) ^ 4 < ((u + 1) * s) ^ 4 := Nat.pow_lt_pow_left hus (by decide)
    rw [mul_pow, mul_pow] at h1
    have h2 : 625 * k ^ 4 < (u + 1) ^ 4 * k ^ 3 := by
      calc
        625 * k ^ 4 = 5 ^ 4 * k ^ 4 := by norm_num
        _ < (u + 1) ^ 4 * s ^ 4 := h1
        _ ≤ (u + 1) ^ 4 * k ^ 3 := Nat.mul_le_mul_left _ hs4
    have h3 : (625 * k) * k ^ 3 < (u + 1) ^ 4 * k ^ 3 := by linarith
    exact Nat.lt_of_mul_lt_mul_right h3
  have hu30 : 30 ≤ u := by
    by_contra hlt
    push Not at hlt
    have h1 : (u + 1) ^ 4 ≤ 30 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at h1
    omega
  have hn_le_u6 : n ≤ u ^ 6 := by
    have hcube : (625 * k) ^ 3 < ((u + 1) ^ 4) ^ 3 := Nat.pow_lt_pow_left hu4 (by decide)
    rw [mul_pow, ← pow_mul] at hcube
    have h1 : 625 ^ 3 * n ^ 2 < (u + 1) ^ 12 := by
      calc
        625 ^ 3 * n ^ 2 ≤ 625 ^ 3 * k ^ 3 := Nat.mul_le_mul_left _ hn2
        _ < (u + 1) ^ 12 := hcube
    have h2 : (u + 1) ^ 12 ≤ 625 ^ 3 * u ^ 12 := by
      have hratio : u + 1 ≤ 2 * u := by omega
      calc
        (u + 1) ^ 12 ≤ (2 * u) ^ 12 := Nat.pow_le_pow_left hratio 12
        _ = 2 ^ 12 * u ^ 12 := mul_pow 2 u 12
        _ ≤ 625 ^ 3 * u ^ 12 := Nat.mul_le_mul_right _ (by norm_num)
    have h3 : n ^ 2 < u ^ 12 := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2)
    have h4 : n ^ 2 < (u ^ 6) ^ 2 := by simpa [← pow_mul] using h3
    by_contra h; push Not at h; have := Nat.pow_le_pow_left h.le 2; omega
  have hn_le_2u : n ≤ 2 ^ u := hn_le_u6.trans (pow_six_le_two_pow hu30)
  have hfin : n ^ M ≤ 2 ^ (2 * k) := by
    calc
      n ^ M ≤ (2 ^ u) ^ M := Nat.pow_le_pow_left hn_le_2u M
      _ = 2 ^ (u * M) := (pow_mul 2 u M).symm
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) huM_le
  omega

private lemma contradiction_large_k {n k : ℕ} (hk : 2200 ≤ k) (h2k : 2 * k ≤ n)
    (hpf : ∀ p, k < p → (n.choose k).factorization p = 0) : False := by
  have hn2 : n ^ 2 ≤ k ^ 3 := n_sq_le_k_cube_of_smooth (by omega) (by omega) hpf
  by_cases h9k : 9 * k < n
  · exact contradiction_subcase_C2 (by omega) h9k hn2 hpf
  push Not at h9k
  have hn0 : 0 < n := by omega
  have hcb : 4 ^ k < k * Nat.centralBinom k := Nat.four_pow_lt_mul_centralBinom k (by omega)
  set s := Nat.sqrt n
  have hs2 : s ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hs_ge : 66 ≤ s := by
    have : 66 * 66 ≤ n := by omega
    exact Nat.le_sqrt.mpr this
  have hpi : piCount s ≤ s / 3 + 2 := piCount_le_div_three_add_two s
  by_cases h3k : 3 * k ≤ n
  · -- Subcase C1: 3 * k <= n <= 9 * k
    have hlo1 : n ^ k * 4 ^ k < k * ((2 * k) ^ k * n.choose k) := by
      calc
        n ^ k * 4 ^ k < n ^ k * (k * Nat.centralBinom k) :=
          Nat.mul_lt_mul_of_pos_left hcb (pow_pos hn0 k)
        _ = k * (n ^ k * Nat.centralBinom k) := by ring
        _ ≤ k * ((2 * k) ^ k * n.choose k) :=
          Nat.mul_le_mul_left k (pow_mul_centralBinom_le_pow_mul_choose h2k)
    have hhi : n.choose k ≤ n ^ piCount s * 4 ^ k :=
      choose_le_sqrt_mul_primorial (by omega) hn0 hpf
    set e := s / 3 + 3
    have hstep1 : n ^ k * 4 ^ k < (2 * k) ^ k * (n ^ e * 4 ^ k) := by
      have h1 : k * n.choose k ≤ n ^ e * 4 ^ k := by
        calc
          k * n.choose k ≤ n * (n ^ piCount s * 4 ^ k) := Nat.mul_le_mul (by omega) hhi
          _ = n ^ (piCount s + 1) * 4 ^ k := by rw [pow_succ']; ring
          _ ≤ n ^ e * 4 ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn0 (by omega))
      calc
        n ^ k * 4 ^ k < k * ((2 * k) ^ k * n.choose k) := hlo1
        _ = (2 * k) ^ k * (k * n.choose k) := by ring
        _ ≤ (2 * k) ^ k * (n ^ e * 4 ^ k) := Nat.mul_le_mul_left _ h1
    have hstep2 : (3 * k) ^ k < (2 * k) ^ k * n ^ e := by
      have h1 : n ^ k < (2 * k) ^ k * n ^ e :=
        Nat.lt_of_mul_lt_mul_right (by simpa [mul_assoc] using hstep1)
      exact lt_of_le_of_lt (Nat.pow_le_pow_left h3k k) h1
    have h32 : 3 ^ k < 2 ^ k * n ^ e := by
      have h1 : 3 ^ k * k ^ k < (2 ^ k * n ^ e) * k ^ k := by
        rw [← mul_pow]
        calc
          (3 * k) ^ k < (2 * k) ^ k * n ^ e := hstep2
          _ = (2 ^ k * n ^ e) * k ^ k := by rw [mul_pow]; ring
      exact Nat.lt_of_mul_lt_mul_right h1
    have h2pow : 2 ^ k < n ^ (2 * e) := by
      have hsq : (3 ^ k) ^ 2 < (2 ^ k * n ^ e) ^ 2 := Nat.pow_lt_pow_left h32 (by decide)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hsq
      have h1 : 2 ^ k * 4 ^ k < n ^ (e * 2) * 4 ^ k := by
        calc
          2 ^ k * 4 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
          _ ≤ 9 ^ k := Nat.pow_le_pow_left (by decide) k
          _ = 3 ^ (k * 2) := by rw [mul_comm, pow_mul]; norm_num
          _ < 2 ^ (k * 2) * n ^ (e * 2) := hsq
          _ = n ^ (e * 2) * 4 ^ k := by rw [mul_comm k 2, pow_mul]; norm_num; ring
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      simpa [mul_comm] using h2
    set M := 2 * e
    set u := k / M
    have huM_le : u * M ≤ k := Nat.div_mul_le_self k M
    have huM_gt : k < (u + 1) * M := by
      have hM0 : 0 < M := by omega
      have hdiv : k < u * M + M := Nat.lt_div_mul_add hM0 (a := k)
      linarith
    have h9M : 9 * M ≤ 7 * s := by omega
    have hus : 9 * k < 7 * (u + 1) * s := by nlinarith
    have hu2 : 9 * k < 49 * (u + 1) ^ 2 := by
      have h1 : (9 * k) ^ 2 < (7 * (u + 1) * s) ^ 2 := Nat.pow_lt_pow_left hus (by decide)
      have h2 : 81 * k ^ 2 < 49 * (u + 1) ^ 2 * (9 * k) := by
        calc
          81 * k ^ 2 = (9 * k) ^ 2 := by ring
          _ < (7 * (u + 1) * s) ^ 2 := h1
          _ = 49 * (u + 1) ^ 2 * s ^ 2 := by ring
          _ ≤ 49 * (u + 1) ^ 2 * (9 * k) := Nat.mul_le_mul_left _ (hs2.trans h9k)
      have h3 : (9 * k) * (9 * k) < (49 * (u + 1) ^ 2) * (9 * k) := by linarith
      exact Nat.lt_of_mul_lt_mul_right h3
    have hu16 : 16 ≤ u := by
      by_contra hlt; push Not at hlt
      have : (u + 1) ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      norm_num at this; omega
    have hn_le_u4 : n ≤ u ^ 4 := by
      have : 49 * (u + 1) ^ 2 ≤ u ^ 4 := by
        have h1 : u + 1 ≤ 2 * u := by omega
        have h2 : (u + 1) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
        have h3 : 256 * u ^ 2 ≤ u ^ 4 := by
          have hsq : 16 ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hu16 2
          calc 256 * u ^ 2 = 16 ^ 2 * u ^ 2 := by norm_num
            _ ≤ u ^ 2 * u ^ 2 := Nat.mul_le_mul_right _ hsq
            _ = u ^ 4 := by ring
        omega
      omega
    have hfin : n ^ M ≤ 2 ^ k := by
      calc
        n ^ M ≤ (2 ^ u) ^ M := Nat.pow_le_pow_left (hn_le_u4.trans (pow_four_le_two_pow hu16)) M
        _ = 2 ^ (u * M) := (pow_mul 2 u M).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) huM_le
    omega
  · -- 2 * k <= n < 3 * k: primes > n / 3 do not divide n.choose k
    push Not at h3k
    have hpf_third : ∀ p, n / 3 < p → (n.choose k).factorization p = 0 := by
      intro p hp
      by_cases hpk : k < p
      · exact hpf p hpk
      · push Not at hpk
        have hpne2 : p ≠ 2 := by omega
        exact Nat.factorization_choose_of_lt_three_mul hpne2 hpk (by omega) (by omega)
    have hhi : n.choose k ≤ n ^ piCount s * 4 ^ (n / 3) :=
      choose_le_sqrt_mul_primorial (by omega) hn0 hpf_third
    set e := s / 3 + 3
    have hkn_hi : k * n.choose k ≤ n ^ e * 4 ^ (n / 3) := by
      calc
        k * n.choose k ≤ n * (n ^ piCount s * 4 ^ (n / 3)) := Nat.mul_le_mul (by omega) hhi
        _ = n ^ (piCount s + 1) * 4 ^ (n / 3) := by rw [pow_succ']; ring
        _ ≤ n ^ e * 4 ^ (n / 3) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn0 (by omega))
    by_cases h5k : 2 * n ≤ 5 * k
    · -- Subcase A: 2 * k <= n <= 5 * k / 2
      have hcb_le : Nat.centralBinom k ≤ n.choose k := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.choose_le_choose k h2k
      have h4lt : 4 ^ k < n ^ e * 4 ^ (n / 3) := by
        calc
          4 ^ k < k * Nat.centralBinom k := hcb
          _ ≤ k * n.choose k := Nat.mul_le_mul_left k hcb_le
          _ ≤ n ^ e * 4 ^ (n / 3) := hkn_hi
      have h2pow : 2 ^ (2 * k) < n ^ (6 * e) := by
        have h6 : (4 ^ k) ^ 6 < (n ^ e * 4 ^ (n / 3)) ^ 6 := Nat.pow_lt_pow_left h4lt (by decide)
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h6
        have h6div : n / 3 * 6 ≤ 5 * k := by omega
        have h1 : 4 ^ k * 4 ^ (5 * k) < n ^ (e * 6) * 4 ^ (5 * k) := by
          calc
            4 ^ k * 4 ^ (5 * k) = 4 ^ (k * 6) := by rw [← pow_add]; congr 1; omega
            _ < n ^ (e * 6) * 4 ^ (n / 3 * 6) := h6
            _ ≤ n ^ (e * 6) * 4 ^ (5 * k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h6div)
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        have h42 : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h42, mul_comm e 6] at h2
        exact h2
      set M := 6 * e
      set u := (2 * k) / M
      have huM_le : u * M ≤ 2 * k := Nat.div_mul_le_self (2 * k) M
      have huM_gt : 2 * k < (u + 1) * M := by
        have hM0 : 0 < M := by omega
        have hdiv : 2 * k < u * M + M := Nat.lt_div_mul_add hM0 (a := 2 * k)
        linarith
      have hMle : M ≤ 3 * s := by omega
      have hus : 2 * k < 3 * (u + 1) * s := by nlinarith
      have hu2 : 8 * k < 45 * (u + 1) ^ 2 := by
        have h1 : (2 * k) ^ 2 < (3 * (u + 1) * s) ^ 2 := Nat.pow_lt_pow_left hus (by decide)
        have h2s : 2 * s ^ 2 ≤ 5 * k := by omega
        have h2 : 8 * k ^ 2 < 45 * (u + 1) ^ 2 * k := by
          calc
            8 * k ^ 2 = 2 * (2 * k) ^ 2 := by ring
            _ < 2 * (3 * (u + 1) * s) ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by decide)
            _ = 9 * (u + 1) ^ 2 * (2 * s ^ 2) := by ring
            _ ≤ 9 * (u + 1) ^ 2 * (5 * k) := Nat.mul_le_mul_left _ h2s
            _ = 45 * (u + 1) ^ 2 * k := by ring
        have h3 : (8 * k) * k < (45 * (u + 1) ^ 2) * k := by linarith
        exact Nat.lt_of_mul_lt_mul_right h3
      have hu16 : 16 ≤ u := by
        by_contra hlt; push Not at hlt
        have : (u + 1) ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        norm_num at this; omega
      have hn_le_u4 : n ≤ u ^ 4 := by
        have : 225 * (u + 1) ^ 2 ≤ 16 * u ^ 4 := by
          have h1 : u + 1 ≤ 2 * u := by omega
          have h2 : (u + 1) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
          have h3 : 256 * u ^ 2 ≤ u ^ 4 := by
            have hsq : 16 ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hu16 2
            calc 256 * u ^ 2 = 16 ^ 2 * u ^ 2 := by norm_num
              _ ≤ u ^ 2 * u ^ 2 := Nat.mul_le_mul_right _ hsq
              _ = u ^ 4 := by ring
          omega
        omega
      have hfin : n ^ M ≤ 2 ^ (2 * k) := by
        calc
          n ^ M ≤ (2 ^ u) ^ M := Nat.pow_le_pow_left (hn_le_u4.trans (pow_four_le_two_pow hu16)) M
          _ = 2 ^ (u * M) := (pow_mul 2 u M).symm
          _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) huM_le
      omega
    · -- Subcase B: 5 * k / 2 < n < 3 * k
      push Not at h5k
      have hlo1 : n ^ k * 4 ^ k < k * ((2 * k) ^ k * n.choose k) := by
        calc
          n ^ k * 4 ^ k < n ^ k * (k * Nat.centralBinom k) :=
            Nat.mul_lt_mul_of_pos_left hcb (pow_pos hn0 k)
          _ = k * (n ^ k * Nat.centralBinom k) := by ring
          _ ≤ k * ((2 * k) ^ k * n.choose k) :=
            Nat.mul_le_mul_left k (pow_mul_centralBinom_le_pow_mul_choose h2k)
      have h5lt : 5 ^ k < n ^ e * 4 ^ k := by
        have h5le : (5 * k) ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
        have h1 : 5 ^ k * (2 * k) ^ k < (2 * k) ^ k * (k * n.choose k) := by
          calc
            5 ^ k * (2 * k) ^ k = (5 * k) ^ k * 2 ^ k := by rw [mul_pow, mul_pow]; ring
            _ ≤ (2 * n) ^ k * 2 ^ k := Nat.mul_le_mul_right _ h5le
            _ = n ^ k * 4 ^ k := by rw [← mul_pow, show 2 * n * 2 = n * 4 by ring, mul_pow]
            _ < k * ((2 * k) ^ k * n.choose k) := hlo1
            _ = (2 * k) ^ k * (k * n.choose k) := by ring
        have h2 : 5 ^ k < k * n.choose k := by
          rw [mul_comm] at h1
          exact Nat.lt_of_mul_lt_mul_left h1
        have h4le : 4 ^ (n / 3) ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        exact h2.trans_le (hkn_hi.trans (Nat.mul_le_mul_left _ h4le))
      have h2pow : 2 ^ k < n ^ (4 * e) := by
        have h4 : (5 ^ k) ^ 4 < (n ^ e * 4 ^ k) ^ 4 := Nat.pow_lt_pow_left h5lt (by decide)
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h4
        have h1 : 2 ^ k * 4 ^ (k * 4) < n ^ (e * 4) * 4 ^ (k * 4) := by
          calc
            2 ^ k * 4 ^ (k * 4) = (2 * 4 ^ 4) ^ k := by rw [mul_pow, ← pow_mul, mul_comm 4 k]
            _ ≤ (5 ^ 4) ^ k := Nat.pow_le_pow_left (by decide) k
            _ = 5 ^ (k * 4) := by rw [← pow_mul, mul_comm]
            _ < n ^ (e * 4) * 4 ^ (k * 4) := h4
        have h2 := Nat.lt_of_mul_lt_mul_right h1
        simpa [mul_comm] using h2
      set M := 4 * e
      set u := k / M
      have huM_le : u * M ≤ k := Nat.div_mul_le_self k M
      have huM_gt : k < (u + 1) * M := by
        have hM0 : 0 < M := by omega
        have hdiv : k < u * M + M := Nat.lt_div_mul_add hM0 (a := k)
        linarith
      have h3M : 3 * M ≤ 5 * s := by omega
      have hus : 3 * k < 5 * (u + 1) * s := by nlinarith
      have hu2 : 3 * k < 25 * (u + 1) ^ 2 := by
        have h1 : (3 * k) ^ 2 < (5 * (u + 1) * s) ^ 2 := Nat.pow_lt_pow_left hus (by decide)
        have h2 : 9 * k ^ 2 < 75 * (u + 1) ^ 2 * k := by
          calc
            9 * k ^ 2 = (3 * k) ^ 2 := by ring
            _ < (5 * (u + 1) * s) ^ 2 := h1
            _ = 25 * (u + 1) ^ 2 * s ^ 2 := by ring
            _ ≤ 25 * (u + 1) ^ 2 * (3 * k) := Nat.mul_le_mul_left _ (hs2.trans h3k.le)
            _ = 75 * (u + 1) ^ 2 * k := by ring
        have h3 : (3 * k) * (3 * k) < (25 * (u + 1) ^ 2) * (3 * k) := by linarith
        exact Nat.lt_of_mul_lt_mul_right h3
      have hu16 : 16 ≤ u := by
        by_contra hlt; push Not at hlt
        have : (u + 1) ^ 2 ≤ 16 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        norm_num at this; omega
      have hn_le_u4 : n ≤ u ^ 4 := by
        have : 25 * (u + 1) ^ 2 ≤ u ^ 4 := by
          have h1 : u + 1 ≤ 2 * u := by omega
          have h2 : (u + 1) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
          have h3 : 256 * u ^ 2 ≤ u ^ 4 := by
            have hsq : 16 ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hu16 2
            calc 256 * u ^ 2 = 16 ^ 2 * u ^ 2 := by norm_num
              _ ≤ u ^ 2 * u ^ 2 := Nat.mul_le_mul_right _ hsq
              _ = u ^ 4 := by ring
          omega
        omega
      have hfin : n ^ M ≤ 2 ^ k := by
        calc
          n ^ M ≤ (2 ^ u) ^ M := Nat.pow_le_pow_left (hn_le_u4.trans (pow_four_le_two_pow hu16)) M
          _ = 2 ^ (u * M) := (pow_mul 2 u M).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) huM_le
      omega

/-! ### Kernel-verified prime ladders for `14 <= k < 2200` and prime-stripping for `3 <= k <= 13` -/

private def noDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
      if n < d * d then true
      else if n % d == 0 then false
      else noDivFrom n (d + 2) fuel'

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else if 250000 ≤ n then false
  else noDivFrom n 3 250

private lemma noDivFrom_sound (n d fuel : ℕ) (hd_odd : d % 2 = 1) (hd3 : 3 ≤ d)
    (hfuel : n < (d + 2 * fuel) * (d + 2 * fuel)) (hres : noDivFrom n d fuel = true) :
    ∀ x, d ≤ x → x % 2 = 1 → x * x ≤ n → ¬ x ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro x hdx _ hx2
    simp only [mul_zero, add_zero] at hfuel
    have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
    omega
  | succ fuel' ih =>
    simp only [noDivFrom] at hres
    split_ifs at hres with hlt hdiv
    · intro x hdx _ hx2
      have : d * d ≤ x * x := Nat.mul_le_mul hdx hdx
      omega
    · intro x hdx hxodd hx2 hxn
      by_cases hxd : x = d
      · subst hxd
        have : n % x = 0 := Nat.mod_eq_zero_of_dvd hxn
        simp [this] at hdiv
      · have hdx2 : d + 2 ≤ x := by omega
        exact ih (d + 2) (by omega) (by omega) (by ring_nf at hfuel ⊢; omega) hres x hdx2 hxodd hx2 hxn

private lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : Nat.Prime n := by
  unfold isPrimeFast at h
  split_ifs at h with h2 heq2 heven hbig
  · simp only [beq_iff_eq] at heq2; subst heq2; exact Nat.prime_two
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun d hd1 hdlt hdvd => ?_⟩
    have hodd : n % 2 = 1 := by simp only [beq_iff_eq] at heven; omega
    have hnd2 : ¬ 2 ∣ n := fun h2d => by have := Nat.mod_eq_zero_of_dvd h2d; omega
    have hfuel : n < (3 + 2 * 250) * (3 + 2 * 250) := by omega
    by_cases hle : d * d ≤ n
    · have hdodd : d % 2 = 1 := by
        by_contra hde
        have h2d : 2 ∣ d := by omega
        exact hnd2 (dvd_trans h2d hdvd)
      exact noDivFrom_sound n 3 250 rfl (by decide) hfuel h d (by omega) hdodd hle hdvd
    · obtain ⟨q, hq⟩ := hdvd
      have hq_ge : 2 ≤ q := by nlinarith
      have hq_sq : q * q ≤ n := by nlinarith
      have hq_dvd : q ∣ n := ⟨d, by linarith⟩
      have hqodd : q % 2 = 1 := by
        by_contra hqe
        have h2q : 2 ∣ q := by omega
        exact hnd2 (dvd_trans h2q hq_dvd)
      exact noDivFrom_sound n 3 250 rfl (by decide) hfuel h q (by omega) hqodd hq_sq hq_dvd

private def ladderChainOk (step bound prev : ℕ) : List ℕ → Bool
  | [] => decide (bound ≤ prev)
  | q :: qs => decide (prev < q) && decide (q ≤ prev + step) && ladderChainOk step bound q qs

private def validPrimeLadder (step bound : ℕ) : List ℕ → Bool
  | [] => false
  | p :: rest =>
      decide (p ≤ 2 * step) && isPrimeFast p && rest.all isPrimeFast && ladderChainOk step bound p rest

private lemma exists_in_chain {step bound prev m : ℕ} {L : List ℕ}
    (hchain : ladderChainOk step bound prev L = true)
    (hall : L.all isPrimeFast = true)
    (hm1 : prev < m) (hm2 : m ≤ bound) :
    ∃ p, p.Prime ∧ m ≤ p ∧ p < m + step := by
  induction L generalizing prev with
  | nil =>
    simp only [ladderChainOk, decide_eq_true_eq] at hchain
    omega
  | cons q qs ih =>
    simp only [ladderChainOk, Bool.and_eq_true, decide_eq_true_eq] at hchain
    simp only [List.all_cons, Bool.and_eq_true] at hall
    by_cases hmq : m ≤ q
    · exact ⟨q, isPrimeFast_sound hall.1, hmq, by omega⟩
    · exact ih hchain.2 hall.2 (by omega)

private lemma exists_in_ladder {step bound k m : ℕ} {L : List ℕ}
    (hvalid : validPrimeLadder step bound L = true)
    (hk : step ≤ k) (hm1 : k + 1 ≤ m) (hm2 : m ≤ bound) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  cases L with
  | nil => simp [validPrimeLadder] at hvalid
  | cons p rest =>
    simp only [validPrimeLadder, Bool.and_eq_true, decide_eq_true_eq] at hvalid
    rcases hvalid with ⟨⟨⟨hp2, hpprime⟩, hrestprime⟩, hchain⟩
    by_cases hmp : m ≤ p
    · refine ⟨p, ⟨hmp, by omega⟩, not_mem_smoothNumbers_of_prime_gt (isPrimeFast_sound hpprime) (by omega)⟩
    · obtain ⟨q, hqprime, hmq, hqlt⟩ := exists_in_chain hchain hrestprime (by omega) hm2
      exact ⟨q, ⟨hmq, by omega⟩, not_mem_smoothNumbers_of_prime_gt hqprime (by omega)⟩

private def ladder1 : List ℕ :=
  [997, 1493, 1993, 2477, 2971, 3469, 3967, 4463, 4957, 5449, 5939, 6427, 6917, 7417, 7907,
   8389, 8887, 9377, 9871, 10369, 10867, 11353, 11839, 12329, 12829, 13327, 13807, 14303,
   14797, 15289, 15787, 16273, 16763, 17257, 17749, 18233, 18731, 19231, 19727, 20219,
   20719, 21211, 21701, 22193, 22691, 23189, 23689, 24181, 24677, 25171, 25667, 26161,
   26647, 27143, 27631, 28123, 28621, 29101, 29599, 30097, 30593, 31091, 31583, 32083,
   32579, 33073, 33569, 34061, 34549, 35027, 35527, 36017, 36497, 36997, 37493, 37993,
   38461, 38959, 39451, 39937, 40433, 40933, 41413, 41911, 42409, 42901, 43399, 43891,
   44389, 44887, 45377, 45869, 46351, 46831, 47317, 47809, 48299, 48799, 49297, 49789,
   50287, 50777, 51263, 51749, 52249, 52747, 53239, 53731, 54217, 54713, 55213, 55711,
   56209, 56701, 57193, 57689, 58189]

private def ladder2 : List ℕ :=
  [199, 293, 389, 487, 587, 683, 773, 863, 953, 1051, 1151, 1249, 1327, 1427, 1523, 1621,
   1721, 1811, 1907, 2003, 2099, 2179, 2273, 2371, 2467, 2557, 2657, 2753, 2851, 2939,
   3037, 3137, 3229, 3329, 3413, 3511, 3607, 3701, 3797, 3889, 3989, 4079, 4177, 4273,
   4373, 4463, 4561, 4657, 4751, 4831, 4931, 5023, 5119, 5209, 5309, 5407, 5507, 5591,
   5689, 5783, 5881, 5981, 6079, 6173, 6271, 6367, 6451, 6551, 6637, 6737, 6833, 6917,
   7013, 7109, 7207, 7307, 7393, 7489, 7589, 7687, 7759, 7853, 7951, 8039, 8123, 8221,
   8317, 8389, 8467, 8563, 8663, 8761, 8861, 8951, 9049, 9137, 9227, 9323, 9421, 9521,
   9619, 9719, 9817, 9907, 10007, 10103, 10193, 10289, 10369, 10463, 10559, 10657, 10753,
   10853, 10949, 11047, 11131, 11213]

private def ladder3 : List ℕ :=
  [59, 89, 113, 139, 167, 197, 227, 257, 283, 313, 337, 367, 397, 421, 449, 479, 509, 523,
   547, 577, 607, 631, 661, 691, 719, 743, 773, 797, 827, 857, 887, 911, 941, 971, 997, 1021]

private def ladder4 : List ℕ :=
  [37, 53, 73, 89, 109, 127, 139, 157, 173, 193, 211, 229, 241, 257, 277, 293, 313, 331,
   349, 367, 383, 401, 421, 439, 457, 467, 487, 503, 523, 541, 557, 577, 593, 613, 631,
   647, 661, 677, 691, 709, 727, 743, 761, 773, 787, 797, 811, 829, 839, 859, 877, 887,
   907, 919, 937, 953, 971, 991, 1009]

private def ladder5 : List ℕ :=
  [23, 37, 47, 61, 73, 83, 97, 109, 113, 127, 139, 151, 163, 173, 181, 193, 199, 211, 223,
   233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 337, 349, 359, 373]

private lemma validPrimeLadder_cons {step bound p : ℕ} {rest : List ℕ}
    (h0 : decide (p ≤ 2 * step) = true) (hp : isPrimeFast p = true)
    (hrest : rest.all isPrimeFast = true) (hch : ladderChainOk step bound p rest = true) :
    validPrimeLadder step bound (p :: rest) = true := by
  simp [validPrimeLadder, h0, hp, hrest, hch]

private def ladder1_c0 : List ℕ := [1493, 1993, 2477, 2971, 3469, 3967, 4463, 4957]
set_option maxRecDepth 2000 in
private lemma ladder1_c0_prime : ladder1_c0.all isPrimeFast = true := by decide
private def ladder1_c1 : List ℕ := [5449, 5939, 6427, 6917, 7417, 7907, 8389, 8887]
set_option maxRecDepth 2000 in
private lemma ladder1_c1_prime : ladder1_c1.all isPrimeFast = true := by decide
private def ladder1_c2 : List ℕ := [9377, 9871, 10369, 10867, 11353, 11839, 12329, 12829]
set_option maxRecDepth 2000 in
private lemma ladder1_c2_prime : ladder1_c2.all isPrimeFast = true := by decide
private def ladder1_c3 : List ℕ := [13327, 13807, 14303, 14797, 15289, 15787, 16273, 16763]
set_option maxRecDepth 2000 in
private lemma ladder1_c3_prime : ladder1_c3.all isPrimeFast = true := by decide
private def ladder1_c4 : List ℕ := [17257, 17749, 18233, 18731, 19231, 19727, 20219, 20719]
set_option maxRecDepth 2000 in
private lemma ladder1_c4_prime : ladder1_c4.all isPrimeFast = true := by decide
private def ladder1_c5 : List ℕ := [21211, 21701, 22193, 22691, 23189, 23689, 24181, 24677]
set_option maxRecDepth 2000 in
private lemma ladder1_c5_prime : ladder1_c5.all isPrimeFast = true := by decide
private def ladder1_c6 : List ℕ := [25171, 25667, 26161, 26647, 27143, 27631, 28123, 28621]
set_option maxRecDepth 2000 in
private lemma ladder1_c6_prime : ladder1_c6.all isPrimeFast = true := by decide
private def ladder1_c7 : List ℕ := [29101, 29599, 30097, 30593, 31091, 31583, 32083, 32579]
set_option maxRecDepth 2000 in
private lemma ladder1_c7_prime : ladder1_c7.all isPrimeFast = true := by decide
private def ladder1_c8 : List ℕ := [33073, 33569, 34061, 34549, 35027, 35527, 36017, 36497]
set_option maxRecDepth 2000 in
private lemma ladder1_c8_prime : ladder1_c8.all isPrimeFast = true := by decide
private def ladder1_c9 : List ℕ := [36997, 37493, 37993, 38461, 38959, 39451, 39937, 40433]
set_option maxRecDepth 2000 in
private lemma ladder1_c9_prime : ladder1_c9.all isPrimeFast = true := by decide
private def ladder1_c10 : List ℕ := [40933, 41413, 41911, 42409, 42901, 43399, 43891, 44389]
set_option maxRecDepth 2000 in
private lemma ladder1_c10_prime : ladder1_c10.all isPrimeFast = true := by decide
private def ladder1_c11 : List ℕ := [44887, 45377, 45869, 46351, 46831, 47317, 47809, 48299]
set_option maxRecDepth 2000 in
private lemma ladder1_c11_prime : ladder1_c11.all isPrimeFast = true := by decide
private def ladder1_c12 : List ℕ := [48799, 49297, 49789, 50287, 50777, 51263, 51749, 52249]
set_option maxRecDepth 2000 in
private lemma ladder1_c12_prime : ladder1_c12.all isPrimeFast = true := by decide
private def ladder1_c13 : List ℕ := [52747, 53239, 53731, 54217, 54713, 55213, 55711, 56209]
set_option maxRecDepth 2000 in
private lemma ladder1_c13_prime : ladder1_c13.all isPrimeFast = true := by decide
private def ladder1_c14 : List ℕ := [56701, 57193, 57689, 58189]
set_option maxRecDepth 2000 in
private lemma ladder1_c14_prime : ladder1_c14.all isPrimeFast = true := by decide
private lemma ladder1_tail_eq : ladder1.tail = ladder1_c0 ++ ladder1_c1 ++ ladder1_c2 ++ ladder1_c3 ++ ladder1_c4 ++ ladder1_c5 ++ ladder1_c6 ++ ladder1_c7 ++ ladder1_c8 ++ ladder1_c9 ++ ladder1_c10 ++ ladder1_c11 ++ ladder1_c12 ++ ladder1_c13 ++ ladder1_c14 := rfl
private lemma ladder1_tail_prime : ladder1.tail.all isPrimeFast = true := by
  rw [ladder1_tail_eq]; simp only [List.all_append, Bool.and_eq_true, ladder1_c0_prime, ladder1_c1_prime, ladder1_c2_prime, ladder1_c3_prime, ladder1_c4_prime, ladder1_c5_prime, ladder1_c6_prime, ladder1_c7_prime, ladder1_c8_prime, ladder1_c9_prime, ladder1_c10_prime, ladder1_c11_prime, ladder1_c12_prime, ladder1_c13_prime, ladder1_c14_prime, and_self]
private lemma ladder1_chain_ok : ladderChainOk 500 58100 997 ladder1.tail = true := by decide
private lemma ladder1_eq : ladder1 = 997 :: ladder1.tail := rfl
private lemma ladder1_valid : validPrimeLadder 500 58100 ladder1 = true := by
  rw [ladder1_eq]
  exact validPrimeLadder_cons (by decide) (by decide) ladder1_tail_prime ladder1_chain_ok

private def ladder2_c0 : List ℕ := [293, 389, 487, 587, 683, 773, 863, 953, 1051, 1151, 1249, 1327, 1427, 1523, 1621, 1721, 1811, 1907, 2003, 2099]
private lemma ladder2_c0_prime : ladder2_c0.all isPrimeFast = true := by decide
private def ladder2_c1 : List ℕ := [2179, 2273, 2371, 2467, 2557, 2657, 2753, 2851, 2939, 3037, 3137, 3229, 3329, 3413, 3511, 3607, 3701, 3797, 3889, 3989]
private lemma ladder2_c1_prime : ladder2_c1.all isPrimeFast = true := by decide
private def ladder2_c2 : List ℕ := [4079, 4177, 4273, 4373, 4463, 4561, 4657, 4751, 4831, 4931, 5023, 5119, 5209, 5309, 5407, 5507, 5591, 5689, 5783, 5881]
private lemma ladder2_c2_prime : ladder2_c2.all isPrimeFast = true := by decide
private def ladder2_c3 : List ℕ := [5981, 6079, 6173, 6271, 6367, 6451, 6551, 6637, 6737, 6833, 6917, 7013, 7109, 7207, 7307, 7393, 7489, 7589, 7687, 7759]
private lemma ladder2_c3_prime : ladder2_c3.all isPrimeFast = true := by decide
private def ladder2_c4 : List ℕ := [7853, 7951, 8039, 8123, 8221, 8317, 8389, 8467, 8563, 8663, 8761, 8861, 8951, 9049, 9137, 9227, 9323, 9421, 9521, 9619]
private lemma ladder2_c4_prime : ladder2_c4.all isPrimeFast = true := by decide
private def ladder2_c5 : List ℕ := [9719, 9817, 9907, 10007, 10103, 10193, 10289, 10369, 10463, 10559, 10657, 10753, 10853, 10949, 11047, 11131, 11213]
private lemma ladder2_c5_prime : ladder2_c5.all isPrimeFast = true := by decide
private lemma ladder2_tail_eq : ladder2.tail = ladder2_c0 ++ ladder2_c1 ++ ladder2_c2 ++ ladder2_c3 ++ ladder2_c4 ++ ladder2_c5 := rfl
private lemma ladder2_tail_prime : ladder2.tail.all isPrimeFast = true := by
  rw [ladder2_tail_eq]; simp only [List.all_append, Bool.and_eq_true, ladder2_c0_prime, ladder2_c1_prime, ladder2_c2_prime, ladder2_c3_prime, ladder2_c4_prime, ladder2_c5_prime, and_self]
private lemma ladder2_chain_ok : ladderChainOk 100 11200 199 ladder2.tail = true := by decide
private lemma ladder2_eq : ladder2 = 199 :: ladder2.tail := rfl
private lemma ladder2_valid : validPrimeLadder 100 11200 ladder2 = true := by
  rw [ladder2_eq]
  exact validPrimeLadder_cons (by decide) (by decide) ladder2_tail_prime ladder2_chain_ok
private lemma ladder3_valid : validPrimeLadder 30 1000 ladder3 = true := by decide
private lemma ladder4_valid : validPrimeLadder 20 1000 ladder4 = true := by decide
private lemma ladder5_valid : validPrimeLadder 14 365 ladder5 = true := by decide

private def stripPrime (p x fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => x
  | fuel' + 1 => if x % p == 0 then stripPrime p (x / p) fuel' else x

private lemma stripPrime_dvd (p x fuel : ℕ) : stripPrime p x fuel ∣ x := by
  induction fuel generalizing x with
  | zero => exact dvd_rfl
  | succ fuel' ih =>
    simp only [stripPrime]
    split_ifs with h
    · simp only [beq_iff_eq] at h
      have hdvd : x / p ∣ x := ⟨p, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm⟩
      exact dvd_trans (ih (x / p)) hdvd
    · exact dvd_rfl

private lemma stripPrime_not_dvd {p x fuel : ℕ} (hp : 1 < p) (hx : 0 < x) (hf : x < 2 ^ fuel) :
    ¬ p ∣ stripPrime p x fuel := by
  induction fuel generalizing x with
  | zero => simp at hf; omega
  | succ fuel' ih =>
    simp only [stripPrime]
    split_ifs with h
    · simp only [beq_iff_eq] at h
      have hpos : 0 < x / p := by
        have hpx : p ∣ x := Nat.dvd_of_mod_eq_zero h
        have := Nat.le_of_dvd hx hpx
        exact Nat.div_pos this (by omega)
      have hlt2 : x / p < 2 ^ fuel' := by
        have hdiv : x / p ≤ x / 2 := Nat.div_le_div_left (by omega) (by decide)
        rw [pow_succ'] at hf
        omega
      exact ih hpos hlt2
    · intro hdiv
      have : x % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
      simp [this] at h

private def stripOne (k p x : ℕ) : ℕ :=
  if p ≤ k then stripPrime p x 8 else x

private lemma stripOne_dvd (k p x : ℕ) : stripOne k p x ∣ x := by
  unfold stripOne; split_ifs; exact stripPrime_dvd p x 8; exact dvd_rfl

private lemma stripOne_not_dvd {k p x : ℕ} (hp : 1 < p) (hpk : p ≤ k) (hx : 0 < x) (hxlt : x < 256) :
    ¬ p ∣ stripOne k p x := by
  unfold stripOne; simp only [hpk, ↓reduceIte]; exact stripPrime_not_dvd hp hx (by norm_num; omega)

private def stripSmall (k x : ℕ) : ℕ :=
  stripOne k 13 (stripOne k 11 (stripOne k 7 (stripOne k 5 (stripOne k 3 (stripOne k 2 x)))))

private lemma stripSmall_dvd (k x : ℕ) : stripSmall k x ∣ x := by
  unfold stripSmall
  exact dvd_trans (stripOne_dvd _ _ _) (dvd_trans (stripOne_dvd _ _ _) (dvd_trans (stripOne_dvd _ _ _)
    (dvd_trans (stripOne_dvd _ _ _) (dvd_trans (stripOne_dvd _ _ _) (stripOne_dvd _ _ _)))))

private lemma not_smooth_of_one_lt_stripSmall {k x : ℕ} (hk : k ≤ 13) (hx : 0 < x) (hxlt : x < 256)
    (hgt : 1 < stripSmall k x) : ¬ x ∈ Nat.smoothNumbers (k + 1) := by
  obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : stripSmall k x ≠ 1)
  have hqx : q ∣ x := dvd_trans hqdvd (stripSmall_dvd k x)
  have hqgt : k < q := by
    by_contra hle
    push Not at hle
    have hq13 : q ≤ 13 := by omega
    have hpos : ∀ a, 0 < a → ∀ b, b ∣ a → 0 < b := fun a ha b hb => Nat.pos_of_dvd_of_pos hb ha
    set x2 := stripOne k 2 x
    set x3 := stripOne k 3 x2
    set x5 := stripOne k 5 x3
    set x7 := stripOne k 7 x5
    set x11 := stripOne k 11 x7
    set x13 := stripOne k 13 x11
    have hx2 : 0 < x2 := hpos x hx x2 (stripOne_dvd k 2 x)
    have hx2lt : x2 < 256 := lt_of_le_of_lt (Nat.le_of_dvd hx (stripOne_dvd k 2 x)) hxlt
    have hx3 : 0 < x3 := hpos x2 hx2 x3 (stripOne_dvd k 3 x2)
    have hx3lt : x3 < 256 := lt_of_le_of_lt (Nat.le_of_dvd hx2 (stripOne_dvd k 3 x2)) hx2lt
    have hx5 : 0 < x5 := hpos x3 hx3 x5 (stripOne_dvd k 5 x3)
    have hx5lt : x5 < 256 := lt_of_le_of_lt (Nat.le_of_dvd hx3 (stripOne_dvd k 5 x3)) hx3lt
    have hx7 : 0 < x7 := hpos x5 hx5 x7 (stripOne_dvd k 7 x5)
    have hx7lt : x7 < 256 := lt_of_le_of_lt (Nat.le_of_dvd hx5 (stripOne_dvd k 7 x5)) hx5lt
    have hx11 : 0 < x11 := hpos x7 hx7 x11 (stripOne_dvd k 11 x7)
    have hx11lt : x11 < 256 := lt_of_le_of_lt (Nat.le_of_dvd hx7 (stripOne_dvd k 11 x7)) hx7lt
    have hmem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
      have h2q : 2 ≤ q := hqprime.two_le
      interval_cases q <;> first | decide | (exfalso; revert hqprime; decide)
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact stripOne_not_dvd (by decide) hle hx hxlt (dvd_trans hqdvd (dvd_trans (stripOne_dvd _ _ _)
        (dvd_trans (stripOne_dvd _ _ _) (dvd_trans (stripOne_dvd _ _ _)
          (dvd_trans (stripOne_dvd _ _ _) (stripOne_dvd _ _ _))))))
    · exact stripOne_not_dvd (by decide) hle hx2 hx2lt (dvd_trans hqdvd (dvd_trans (stripOne_dvd _ _ _)
        (dvd_trans (stripOne_dvd _ _ _) (dvd_trans (stripOne_dvd _ _ _) (stripOne_dvd _ _ _)))))
    · exact stripOne_not_dvd (by decide) hle hx3 hx3lt (dvd_trans hqdvd (dvd_trans (stripOne_dvd _ _ _)
        (dvd_trans (stripOne_dvd _ _ _) (stripOne_dvd _ _ _))))
    · exact stripOne_not_dvd (by decide) hle hx5 hx5lt (dvd_trans hqdvd (dvd_trans (stripOne_dvd _ _ _)
        (stripOne_dvd _ _ _)))
    · exact stripOne_not_dvd (by decide) hle hx7 hx7lt (dvd_trans hqdvd (stripOne_dvd _ _ _))
    · exact stripOne_not_dvd (by decide) hle hx11 hx11lt hqdvd
  rw [Nat.mem_smoothNumbers]
  push Not
  intro hx0
  exact ⟨q, (Nat.mem_primeFactorsList hx0).mpr ⟨hqprime, hqx⟩, by omega⟩

private def smallIntervalOk (k m : ℕ) : Bool :=
  (List.range k).any fun j => decide (1 < stripSmall k (m + j))

private def smallRangeOk : Bool :=
  (List.range 11).all fun idx =>
    let k := idx + 3
    (List.range 160).all fun m =>
      if m < k + 1 then true else smallIntervalOk k m

private lemma smallRangeOk_true : smallRangeOk = true := by decide

private lemma small_k_bounded {k m : ℕ} (hk1 : 3 ≤ k) (hk2 : k ≤ 13)
    (hm1 : k + 1 ≤ m) (hm2 : m < 160) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  have h := smallRangeOk_true
  unfold smallRangeOk at h
  rw [List.all_eq_true] at h
  have h1 := h (k - 3) (List.mem_range.mpr (by omega))
  dsimp only at h1
  rw [show k - 3 + 3 = k by omega, List.all_eq_true] at h1
  have h2 := h1 m (List.mem_range.mpr hm2)
  simp only [show ¬ m < k + 1 by omega, ↓reduceIte, smallIntervalOk, List.any_eq_true,
    decide_eq_true_eq] at h2
  obtain ⟨j, hj, hgt⟩ := h2
  rw [List.mem_range] at hj
  exact ⟨m + j, ⟨by omega, by omega⟩, not_smooth_of_one_lt_stripSmall hk2 (by omega) (by omega) hgt⟩

private lemma small_k_bound_n {n k : ℕ} (hk1 : 3 ≤ k) (hk2 : k ≤ 13) (h2k : 2 * k ≤ n)
    (hpf : ∀ p, k < p → (n.choose k).factorization p = 0) : n - k + 1 < 160 := by
  by_cases hk8 : 8 ≤ k
  · have hnsq : n ≤ k ^ 2 := n_le_k_sq_of_smooth hk8 (by omega) hpf
    have hn13k : n ≤ 13 * k := by nlinarith
    omega
  · have hn0 : 0 < n := by omega
    have hlo : n ^ k ≤ k ^ k * n.choose k := pow_le_pow_mul_choose (by omega)
    have hhi : n.choose k ≤ n ^ piCount k := choose_le_pow_piCount (by omega) hn0 hpf
    have hcomb : n ^ k ≤ k ^ k * n ^ piCount k := hlo.trans (Nat.mul_le_mul_left _ hhi)
    have hlt8 : k < 8 := by omega
    interval_cases k
    · have hpi : piCount 3 = 2 := by decide
      rw [hpi] at hcomb
      have : n * n ^ 2 ≤ 27 * n ^ 2 := by simpa [pow_succ'] using hcomb
      have := Nat.le_of_mul_le_mul_right this (pow_pos hn0 2)
      omega
    · have hpi : piCount 4 = 2 := by decide
      rw [hpi] at hcomb
      have : n ^ 2 * n ^ 2 ≤ 256 * n ^ 2 := by
        calc n ^ 2 * n ^ 2 = n ^ 4 := by ring
          _ ≤ 4 ^ 4 * n ^ 2 := hcomb
          _ = 256 * n ^ 2 := by norm_num
      have hn2 : n ^ 2 ≤ 256 := Nat.le_of_mul_le_mul_right this (pow_pos hn0 2)
      have hn16 : n ≤ 16 := by by_contra h; push Not at h; nlinarith
      omega
    · have hpi : piCount 5 = 3 := by decide
      rw [hpi] at hcomb
      have : n ^ 2 * n ^ 3 ≤ 3125 * n ^ 3 := by
        calc n ^ 2 * n ^ 3 = n ^ 5 := by ring
          _ ≤ 5 ^ 5 * n ^ 3 := hcomb
          _ = 3125 * n ^ 3 := by norm_num
      have hn2 : n ^ 2 ≤ 3125 := Nat.le_of_mul_le_mul_right this (pow_pos hn0 3)
      have hn55 : n ≤ 55 := by by_contra h; push Not at h; nlinarith
      omega
    · have hpi : piCount 6 = 3 := by decide
      rw [hpi] at hcomb
      have : n ^ 3 * n ^ 3 ≤ 46656 * n ^ 3 := by
        calc n ^ 3 * n ^ 3 = n ^ 6 := by ring
          _ ≤ 6 ^ 6 * n ^ 3 := hcomb
          _ = 46656 * n ^ 3 := by norm_num
      have hn3 : n ^ 3 ≤ 46656 := Nat.le_of_mul_le_mul_right this (pow_pos hn0 3)
      have hn36 : n ≤ 36 := by by_contra h; push Not at h; have hpow : 37 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3; norm_num at hpow; omega
      omega
    · have hpi : piCount 7 = 4 := by decide
      rw [hpi] at hcomb
      have : n ^ 3 * n ^ 4 ≤ 823543 * n ^ 4 := by
        calc n ^ 3 * n ^ 4 = n ^ 7 := by ring
          _ ≤ 7 ^ 7 * n ^ 4 := hcomb
          _ = 823543 * n ^ 4 := by norm_num
      have hn3 : n ^ 3 ≤ 823543 := Nat.le_of_mul_le_mul_right this (pow_pos hn0 4)
      have hn93 : n ≤ 93 := by by_contra h; push Not at h; have hpow : 94 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (by omega) 3; norm_num at hpow; omega
      omega

end Auxiliary

/--
Sylvester and Schur [Er34] proved that every set of `k` consecutive integers greater than `k`
contains an integer divisible by a prime greater than `k`, i.e. not `(k+1)`-smooth.
-/
theorem erdos_961.sylvester_schur (k : ℕ) (hk : 0 < k) : Erdos961Prop k k := by
  intro m hm
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨m, ⟨le_rfl, by omega⟩, ?_⟩
    rw [Nat.mem_smoothNumbers]
    push Not
    intro hm0
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, (Nat.mem_primeFactorsList hm0).mpr ⟨hp, hpm⟩, hp.two_le⟩
  by_cases hk2 : k = 2
  · subst hk2
    by_contra hsmooth
    push Not at hsmooth
    set n := m + 2 - 1
    have hpf : ∀ p, 2 < p → (n.choose 2).factorization p = 0 :=
      fun p hp => choose_factorization_eq_zero_of_smooth_interval (by decide) hm hsmooth hp
    have hhi : n.choose 2 ≤ n ^ piCount 2 := choose_le_pow_piCount (by omega) (by omega) hpf
    have hpi2 : piCount 2 = 1 := by decide
    rw [hpi2, pow_one, Nat.choose_two_right] at hhi
    have h2 : n * (n - 1) ≤ 2 * n := by
      have heven : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
      omega
    have hn4 : 4 ≤ n := by omega
    have hnm1 : 3 ≤ n - 1 := by omega
    nlinarith
  by_contra hsmooth
  push Not at hsmooth
  set n := m + k - 1
  have h2k : 2 * k ≤ n := by omega
  have hpf : ∀ p, k < p → (n.choose k).factorization p = 0 :=
    fun p hp => choose_factorization_eq_zero_of_smooth_interval hk hm hsmooth hp
  by_cases hk2200 : 2200 ≤ k
  · exact contradiction_large_k hk2200 h2k hpf
  by_cases hk1500 : 1500 ≤ k
  · have hn2 : n ^ 2 ≤ k ^ 3 := n_sq_le_k_cube_of_smooth (by omega) (by omega) hpf
    by_cases h9k : 9 * k < n
    · exact contradiction_subcase_C2 hk1500 h9k hn2 hpf
    · obtain ⟨i, hi, hns⟩ := exists_in_ladder ladder1_valid (by omega) hm (by omega : m ≤ 58100)
      exact hns (hsmooth i hi)
  by_cases hk500 : 500 ≤ k
  · have hn2 : n ^ 2 ≤ k ^ 3 := n_sq_le_k_cube_of_smooth (by omega) (by omega) hpf
    have hm_le : m ≤ 58100 := by
      have hk3 : k ^ 3 ≤ 1499 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hnlt : n < 58100 := by by_contra h; push Not at h; have := Nat.pow_le_pow_left h 2; omega
      omega
    obtain ⟨i, hi, hns⟩ := exists_in_ladder ladder1_valid hk500 hm hm_le
    exact hns (hsmooth i hi)
  by_cases hk100 : 100 ≤ k
  · have hn2 : n ^ 2 ≤ k ^ 3 := n_sq_le_k_cube_of_smooth (by omega) (by omega) hpf
    have hm_le : m ≤ 11200 := by
      have hk3 : k ^ 3 ≤ 499 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hnlt : n < 11200 := by by_contra h; push Not at h; have := Nat.pow_le_pow_left h 2; omega
      omega
    obtain ⟨i, hi, hns⟩ := exists_in_ladder ladder2_valid hk100 hm hm_le
    exact hns (hsmooth i hi)
  by_cases hk33 : 33 ≤ k
  · have hn2 : n ^ 2 ≤ k ^ 3 := n_sq_le_k_cube_of_smooth hk33 (by omega) hpf
    have hm_le : m ≤ 1000 := by
      have hk3 : k ^ 3 ≤ 99 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hnlt : n < 1000 := by by_contra h; push Not at h; have := Nat.pow_le_pow_left h 2; omega
      omega
    obtain ⟨i, hi, hns⟩ := exists_in_ladder ladder3_valid (by omega) hm hm_le
    exact hns (hsmooth i hi)
  by_cases hk20 : 20 ≤ k
  · have hn_le : n ≤ k ^ 2 := n_le_k_sq_of_smooth (by omega) (by omega) hpf
    have hm_le : m ≤ 1000 := by
      have hmn : m + k = n + 1 := by omega
      have hk32 : k ≤ 32 := by omega
      nlinarith
    obtain ⟨i, hi, hns⟩ := exists_in_ladder ladder4_valid hk20 hm hm_le
    exact hns (hsmooth i hi)
  by_cases hk14 : 14 ≤ k
  · have hn_le : n ≤ k ^ 2 := n_le_k_sq_of_smooth (by omega) (by omega) hpf
    have hm_le : m ≤ 365 := by
      have hmn : m + k = n + 1 := by omega
      have hk19 : k ≤ 19 := by omega
      nlinarith
    obtain ⟨i, hi, hns⟩ := exists_in_ladder ladder5_valid hk14 hm hm_le
    exact hns (hsmooth i hi)
  · have hm_lt : m < 160 := by
      have := small_k_bound_n (by omega) (by omega) h2k hpf
      omega
    obtain ⟨i, hi, hns⟩ := small_k_bounded (by omega) (by omega) hm hm_lt
    exact hns (hsmooth i hi)

end Erdos961
