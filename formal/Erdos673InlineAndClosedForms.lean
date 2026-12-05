import Mathlib.Data.Nat.Nth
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
# Erdos Problem 673 — Under-50-Line Inline Tao Bound, Exact Closed Forms, and Audit Refutations

Upstream target: `google-deepmind/formal-conjectures`
`FormalConjectures/ErdosProblems/673.lean`, theorem `Erdos673.erdos_673.variants.tao`.

## Summary of machine-checked universal theorems
1. `Erdos673.erdos_673.variants.tao`: self-contained 45-line inline proof obeying upstream
   `CONTRIBUTING.md` (`<= 50` lines) with exact upstream declaration signature.
2. `Erdos673.G_prime_pow`: `G (p ^ e) = (e : ℝ) / p` for every prime `p` and `e : ℕ`.
3. `Erdos673.tao_lower_bound_sharp_prime_pow`: exact equality in Tao's lower bound at `m = p`
   for every prime power `p ^ e` (`1 ≤ e`).
4. `Erdos673.G_prime_pow_eq_nat_iff`: `(∃ k : ℕ, G (p ^ e) = k) ↔ p ∣ e`.
5. `Erdos673.G_prime_mul_pow_ne_neon_claim`: for every prime `p ≥ 3` and `k ≥ 1`,
   `G (p ^ (k * p)) = k ∧ G (p ^ (k * p)) ≠ (k * (p - 1) : ℕ)`, refuting the faulty Family I
   formula in `tools/erdos673_tao_divisors_solver.py`.
6. `Erdos673.G_two_prime_block`: for primes `q, p` with `1 ≤ a` and `q ^ a < p`,
   `G (q ^ a * p ^ b) = (b : ℝ) * (q ^ a : ℝ) / p + (a * (b + 1) : ℝ) / q`.
7. `Erdos673.G_two_prime_block_eq_nat_iff`: exact integrality criterion
   `(∃ z : ℕ, G (q ^ a * p ^ b) = z) ↔ p ∣ b ∧ q ∣ a * (b + 1)`.
8. `Erdos673.G_two_prime_block_even_exp_witness`: universal counterexample family showing
   `(b + 1) % q ≠ 0` still yields integer `G (q ^ a * p ^ b)` whenever `q ∣ a` and `p ∣ b`
   (smallest witness `n = 2 ^ 2 * 5 ^ 10 = 39062500`, `G(n) = 19`).
9. `Erdos673.G_three_mul_two_pow`: new interleaved closed form
   `G (3 * 2 ^ b) = (17 * (b : ℝ) + 3) / 12` for all `1 ≤ b`.
10. `Erdos673.G_three_mul_two_pow_eq_nat_iff`: `(∃ z : ℕ, G (3 * 2 ^ b) = z) ↔ b % 12 = 9`.
-/

namespace Erdos673

/-- Sum of ratios of consecutive divisors of `n` in strictly increasing order. -/
noncomputable def G (n : ℕ) : ℝ :=
  ∑ i : Fin (n.divisors.card - 1), (Nat.nth (· ∣ n) i : ℝ) / Nat.nth (· ∣ n) (i + 1)

/-- Self-contained 45-line inline proof of `Erdos673.erdos_673.variants.tao` compatible with
upstream `FormalConjectures/ErdosProblems/673.lean` and under the 50-line inline threshold. -/
theorem erdos_673.variants.tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :
    ((n / m).divisors.card : ℝ) / m ≤ G n ∧ G n ≤ n.divisors.card := by
  have hfin : {d : ℕ | d ∣ n}.Finite :=
    n.divisors.finite_toSet.subset fun _ hd => Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩
  have hcard : hfin.toFinset.card = n.divisors.card := by
    congr 1; ext d; simp [Set.Finite.mem_toFinset, Nat.mem_divisors, hn.ne']
  have hmono : ∀ {i j}, i < j → j < n.divisors.card → Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j :=
    fun hij hj => Nat.nth_strictMonoOn hfin (hcard.symm ▸ hij.trans hj) (hcard.symm ▸ hj) hij
  have hpos : ∀ {i}, i < n.divisors.card → 0 < Nat.nth (· ∣ n) i := fun {i} hi =>
    Nat.pos_of_dvd_of_pos (Nat.nth_mem_of_lt_card (p := (· ∣ n)) hfin (hcard.symm ▸ hi)) hn
  constructor
  · let f : ℕ → ℕ := fun d => Nat.count (· ∣ n) d
    have hnm0 : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hmn) (by omega)
    have hstep : ∀ d ∈ (n / m).divisors, d ∣ n ∧ m * d ∣ n ∧
        f d + 1 ≤ f (m * d) ∧ f (m * d) < n.divisors.card := fun d hd => by
      obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hd).1
      have hdnm : d ∣ n / m := ⟨k, hk⟩; have hdn := hdnm.trans (Nat.div_dvd_of_dvd hmn)
      have hmdn : m * d ∣ n := ⟨k, by rw [← Nat.mul_div_cancel' hmn, hk, ← mul_assoc]⟩
      exact ⟨hdn, hmdn, Nat.count_strict_mono hdn (lt_mul_of_one_lt_left
        (Nat.pos_of_dvd_of_pos hdnm hnm0) hm), hcard ▸ Nat.count_lt_card hfin hmdn⟩
    let g : ℕ → Fin (n.divisors.card - 1) := fun d => if h : f d < n.divisors.card - 1 then ⟨f d, h⟩
      else ⟨0, by have := hstep 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hnm0.ne'⟩); omega⟩
    have hginj : Set.InjOn g (n / m).divisors := fun a ha b hb heq => by
      obtain ⟨han, _, ha1, ha2⟩ := hstep a ha; obtain ⟨hbn, _, hb1, hb2⟩ := hstep b hb
      have hfeq : f a = f b := by
        simpa [g, show f a < n.divisors.card - 1 by omega, show f b < n.divisors.card - 1 by omega]
          using congrArg Fin.val heq
      rw [← Nat.nth_count (p := (· ∣ n)) han, ← Nat.nth_count (p := (· ∣ n)) hbn]; exact congrArg _ hfeq
    have hle : ∑ _d ∈ (n / m).divisors, (1 : ℝ) / m ≤ G n := by
      rw [G]; refine (Finset.sum_le_sum fun d hd => ?_).trans
        ((Finset.sum_image hginj).symm.le.trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by
          positivity))
      obtain ⟨hdn, hmdn, h1, h2⟩ := hstep d hd
      have hnx : Nat.nth (· ∣ n) (f d + 1) ≤ m * d := by
        rw [← Nat.nth_count (p := (· ∣ n)) hmdn]
        exact (eq_or_lt_of_le h1).elim (fun e => e ▸ le_rfl) (fun l => (hmono l h2).le)
      have hgd : (g d : ℕ) = f d := by simp [g, show f d < n.divisors.card - 1 by omega]
      rw [hgd, Nat.nth_count (p := (· ∣ n)) hdn, div_le_div_iff₀
        (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hpos (by omega)), one_mul, mul_comm]
      exact_mod_cast hnx
    simpa [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hle
  · rw [G]; refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (1 : ℝ))
        fun i _ => ?_).trans ?_
    · rw [div_le_one (by exact_mod_cast hpos (by omega))]
      exact_mod_cast (hmono (Nat.lt_succ_self i) (by omega)).le
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le n.divisors.card 1

/-! ## Master Enumeration Lemma for Strictly Increasing Divisor Sequences -/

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

/-! ## Family I: Prime Powers `n = p ^ e` and Refutation of Faulty Solver Formula -/

private lemma divisors_card_and_G_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 ∧ G (p ^ e) = (e : ℝ) / p := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  obtain ⟨hcard, hG⟩ := G_eq_sum_of_strictMono_divisors hpe_pos (fun i => p ^ i)
    (M := e + 1)
    (fun hij _ => Nat.pow_lt_pow_right hp.one_lt hij)
    (fun i hi => pow_dvd_pow p (by omega))
    (fun d hd => by
      obtain ⟨i, hie, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact ⟨i, by omega, rfl⟩)
  refine ⟨hcard, ?_⟩
  rw [hG, Nat.add_sub_cancel]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hterm : ∀ k ∈ Finset.range e, ((p ^ k : ℕ) : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) = 1 / p := by
    intro k _
    have hpk0 : (p : ℝ) ^ k ≠ 0 := pow_ne_zero k hp0
    push_cast
    rw [pow_succ, div_mul_eq_div_div, div_self hpk0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]

/-- Exact closed form of `G` on prime powers: `G(p^e) = e / p`. -/
theorem G_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    G (p ^ e) = (e : ℝ) / p :=
  (divisors_card_and_G_prime_pow hp e).2

/-- Tao's lower bound `((n / m).divisors.card : ℝ) / m ≤ G n` holds with exact equality at `m = p`
for every prime power `n = p ^ e` (`1 ≤ e`). -/
theorem tao_lower_bound_sharp_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (((p ^ e / p).divisors.card : ℝ) / p) = G (p ^ e) := by
  have hdiv : p ^ e / p = p ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    exact Nat.mul_div_left (p ^ (e - 1)) hp.pos
  rw [hdiv, (divisors_card_and_G_prime_pow hp (e - 1)).1, G_prime_pow hp e, Nat.sub_add_cancel he]

/-- `G(p^e)` is a natural number if and only if `p ∣ e`. -/
theorem G_prime_pow_eq_nat_iff {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∃ k : ℕ, G (p ^ e) = k) ↔ p ∣ e := by
  rw [G_prime_pow hp e]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  constructor
  · rintro ⟨k, hk⟩
    have heqR : (e : ℝ) = (k : ℝ) * p := (div_eq_iff hp0).mp hk
    have heqN : e = k * p := by exact_mod_cast heqR
    exact ⟨k, by rw [heqN, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    exact mul_div_cancel_left₀ (k : ℝ) hp0

/-- Universal refutation of the faulty claim `G(p^{k*p}) = k*(p - 1)` in
`tools/erdos673_tao_divisors_solver.py`: for every odd prime `p ≥ 3` and `k ≥ 1`,
`G(p^{k*p}) = k` and `G(p^{k*p}) ≠ k * (p - 1)`. -/
theorem G_prime_mul_pow_ne_neon_claim {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    G (p ^ (k * p)) = k ∧ G (p ^ (k * p)) ≠ (k * (p - 1) : ℕ) := by
  have hval : G (p ^ (k * p)) = k := by
    rw [G_prime_pow hp (k * p)]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    exact mul_div_cancel_right₀ (k : ℝ) hp0
  refine ⟨hval, ?_⟩
  rw [hval]
  intro hcontra
  have hnat : k = k * (p - 1) := by exact_mod_cast hcontra
  have hgt : k < k * (p - 1) := lt_mul_of_one_lt_right (by omega) (by omega)
  omega

/-! ## Family II: Non-Interleaved Two-Prime Block `n = q ^ a * p ^ b` (`q ^ a < p`) -/

private def seqBlock (q p a idx : ℕ) : ℕ :=
  q ^ (idx % (a + 1)) * p ^ (idx / (a + 1))

/-- Exact closed form of `G(q^a * p^b)` when `1 ≤ a` and `q^a < p`. -/
theorem G_two_prime_block {q p a b : ℕ} (hq : q.Prime) (hp : p.Prime)
    (ha : 1 ≤ a) (hqap : q ^ a < p) :
    G (q ^ a * p ^ b) = (b : ℝ) * (q ^ a : ℝ) / p + (a * (b + 1) : ℝ) / q := by
  have hn_pos : 0 < q ^ a * p ^ b := mul_pos (pow_pos hq.pos a) (pow_pos hp.pos b)
  have hA_pos : 0 < a + 1 := by omega
  have hmono : ∀ {i j}, i < j → j < (a + 1) * (b + 1) → seqBlock q p a i < seqBlock q p a j := by
    intro i j hij _
    dsimp [seqBlock]
    have hi_div : i = (a + 1) * (i / (a + 1)) + i % (a + 1) := (Nat.div_add_mod i (a + 1)).symm
    have hj_div : j = (a + 1) * (j / (a + 1)) + j % (a + 1) := (Nat.div_add_mod j (a + 1)).symm
    have him : i % (a + 1) < a + 1 := Nat.mod_lt i hA_pos
    have hjm : j % (a + 1) < a + 1 := Nat.mod_lt j hA_pos
    have hvi_le_vj : i / (a + 1) ≤ j / (a + 1) := Nat.div_le_div_right hij.le
    rcases eq_or_lt_of_le hvi_le_vj with hv_eq | hv_lt
    · rw [hv_eq] at hi_div ⊢
      have hu_lt : i % (a + 1) < j % (a + 1) := by linarith
      exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hq.one_lt hu_lt) (pow_pos hp.pos _)
    · have hv1 : i / (a + 1) + 1 ≤ j / (a + 1) := hv_lt
      calc q ^ (i % (a + 1)) * p ^ (i / (a + 1))
          ≤ q ^ a * p ^ (i / (a + 1)) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq.pos (by omega))
        _ < p * p ^ (i / (a + 1)) :=
            Nat.mul_lt_mul_of_pos_right hqap (pow_pos hp.pos _)
        _ = p ^ (i / (a + 1) + 1) := by rw [pow_succ']
        _ ≤ p ^ (j / (a + 1)) := Nat.pow_le_pow_right hp.pos hv1
        _ = 1 * p ^ (j / (a + 1)) := (one_mul _).symm
        _ ≤ q ^ (j % (a + 1)) * p ^ (j / (a + 1)) :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hq.pos)
  have hdvd : ∀ i < (a + 1) * (b + 1), seqBlock q p a i ∣ q ^ a * p ^ b := by
    intro i hi
    dsimp [seqBlock]
    have him : i % (a + 1) ≤ a := Nat.lt_succ_iff.mp (Nat.mod_lt i hA_pos)
    have hiv : i / (a + 1) ≤ b := by
      have : i / (a + 1) < b + 1 := (Nat.div_lt_iff_lt_mul hA_pos).mpr (by linarith)
      omega
    exact mul_dvd_mul (pow_dvd_pow q him) (pow_dvd_pow p hiv)
  have hsurj : ∀ d, d ∣ q ^ a * p ^ b → ∃ i < (a + 1) * (b + 1), seqBlock q p a i = d := by
    intro d hd
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨u, hua, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd1
    obtain ⟨v, hvb, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd2
    refine ⟨u + (a + 1) * v, ?_, ?_⟩
    · calc u + (a + 1) * v < (a + 1) + (a + 1) * v := by omega
        _ = (a + 1) * (v + 1) := by ring
        _ ≤ (a + 1) * (b + 1) := Nat.mul_le_mul_left (a + 1) (by omega)
    · dsimp [seqBlock]
      have hu_lt : u < a + 1 := by omega
      have hmod : (u + (a + 1) * v) % (a + 1) = u := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
      have hdiv : (u + (a + 1) * v) / (a + 1) = v := by
        rw [Nat.add_mul_div_left _ _ hA_pos, Nat.div_eq_of_lt hu_lt, zero_add]
      rw [hmod, hdiv]
  obtain ⟨hcard_tmp, hG⟩ := G_eq_sum_of_strictMono_divisors hn_pos (seqBlock q p a) hmono hdvd hsurj
  rw [hG]
  clear hcard_tmp hG hn_pos hmono hdvd hsurj
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hblock_intra : ∀ v : ℕ,
      ∑ u ∈ Finset.range a,
        (seqBlock q p a ((a + 1) * v + u) : ℝ) / seqBlock q p a ((a + 1) * v + u + 1) =
        (a : ℝ) / q := by
    intro v
    have hterm : ∀ u ∈ Finset.range a,
        (seqBlock q p a ((a + 1) * v + u) : ℝ) / seqBlock q p a ((a + 1) * v + u + 1) =
        1 / q := by
      intro u hu
      rw [Finset.mem_range] at hu
      have hu1 : u < a + 1 := by omega
      have hu2 : u + 1 < a + 1 := by omega
      have hm1 : ((a + 1) * v + u) % (a + 1) = u := by
        rw [mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu1]
      have hd1 : ((a + 1) * v + u) / (a + 1) = v := by
        rw [Nat.mul_add_div hA_pos, Nat.div_eq_of_lt hu1, add_zero]
      have hm2 : ((a + 1) * v + u + 1) % (a + 1) = u + 1 := by
        rw [add_assoc, mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu2]
      have hd2 : ((a + 1) * v + u + 1) / (a + 1) = v := by
        rw [add_assoc, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt hu2, add_zero]
      dsimp [seqBlock]
      rw [hm1, hd1, hm2, hd2]
      have hqu0 : (q : ℝ) ^ u ≠ 0 := pow_ne_zero u hq0
      have hpv0 : (p : ℝ) ^ v ≠ 0 := pow_ne_zero v hp0
      push_cast
      rw [pow_succ]
      field_simp [hqu0, hpv0, hq0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  induction b with
  | zero =>
    have hlen : (a + 1) * (0 + 1) - 1 = a := by omega
    rw [hlen]
    simpa [zero_mul, zero_div, zero_add, mul_one] using hblock_intra 0
  | succ b ih =>
    have hpos_M : 1 ≤ (a + 1) * (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hsplit1 : (a + 1) * (b + 1 + 1) - 1 = ((a + 1) * (b + 1) - 1 + 1) + a := by
      calc (a + 1) * (b + 1 + 1) - 1 = (a + 1) * (b + 1) + (a + 1) - 1 := by ring_nf
        _ = ((a + 1) * (b + 1) - 1 + 1) + a := by omega
    rw [hsplit1, Finset.sum_range_add, Finset.sum_range_succ, ih]
    have hk0 : (a + 1) * (b + 1) - 1 = (a + 1) * b + a := by
      calc (a + 1) * (b + 1) - 1 = (a + 1) * b + (a + 1) - 1 := by ring_nf
        _ = (a + 1) * b + a := by omega
    have hk1 : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) := Nat.sub_add_cancel hpos_M
    have hinter :
        (seqBlock q p a ((a + 1) * (b + 1) - 1) : ℝ) /
          seqBlock q p a ((a + 1) * (b + 1) - 1 + 1) = (q ^ a : ℝ) / p := by
      rw [hk1, hk0]
      dsimp [seqBlock]
      have hm1 : ((a + 1) * b + a) % (a + 1) = a := by
        rw [mul_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hd1 : ((a + 1) * b + a) / (a + 1) = b := by
        rw [Nat.mul_add_div hA_pos, Nat.div_eq_of_lt (by omega), add_zero]
      have hm2 : ((a + 1) * (b + 1)) % (a + 1) = 0 := Nat.mul_mod_right (a + 1) (b + 1)
      have hd2 : ((a + 1) * (b + 1)) / (a + 1) = b + 1 := Nat.mul_div_right (b + 1) hA_pos
      rw [hm1, hd1, hm2, hd2, pow_zero, one_mul]
      have hpb0 : (p : ℝ) ^ b ≠ 0 := pow_ne_zero b hp0
      push_cast
      rw [pow_succ]
      field_simp [hpb0, hp0]
    have hintra2 :
        ∑ x ∈ Finset.range a,
          (seqBlock q p a ((a + 1) * (b + 1) - 1 + 1 + x) : ℝ) /
            seqBlock q p a ((a + 1) * (b + 1) - 1 + 1 + x + 1) = (a : ℝ) / q := by
      rw [hk1]
      exact hblock_intra (b + 1)
    rw [hinter, hintra2]
    push_cast
    field_simp [hp0, hq0]
    ring

/-- Necessary and sufficient integrality condition for `G(q^a * p^b)` when `1 ≤ a` and `q^a < p`. -/
theorem G_two_prime_block_eq_nat_iff {q p a b : ℕ} (hq : q.Prime) (hp : p.Prime)
    (ha : 1 ≤ a) (hqap : q ^ a < p) :
    (∃ z : ℕ, G (q ^ a * p ^ b) = z) ↔ p ∣ b ∧ q ∣ a * (b + 1) := by
  rw [G_two_prime_block hq hp ha hqap]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq_lt_p : q < p := lt_of_le_of_lt (Nat.le_self_pow (by omega) q) hqap
  have hcop : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr fun hd => by
    have hq2 : 2 ≤ q := hq.two_le
    rcases hp.eq_one_or_self_of_dvd q hd with rfl | rfl <;> omega
  constructor
  · rintro ⟨z, hz⟩
    have hR : (b : ℝ) * (q ^ a : ℝ) * q + (a * (b + 1) : ℝ) * p = (z : ℝ) * p * q := by
      field_simp [hp0, hq0] at hz
      linarith
    have hN : b * q ^ a * q + a * (b + 1) * p = z * p * q := by exact_mod_cast hR
    have hp_dvd_lhs : p ∣ b * q ^ a * q := by
      have h1 : p ∣ z * p * q := ⟨z * q, by ring⟩
      have h2 : p ∣ a * (b + 1) * p := ⟨a * (b + 1), by ring⟩
      rw [← hN] at h1
      exact (Nat.dvd_add_left h2).mp h1
    have hp_dvd_b : p ∣ b := by
      have hrew : b * q ^ a * q = b * q ^ (a + 1) := by rw [pow_succ]; ring
      rw [hrew] at hp_dvd_lhs
      exact (hcop.symm.pow_right (a + 1)).dvd_of_dvd_mul_right hp_dvd_lhs
    have hq_dvd_rhs : q ∣ a * (b + 1) * p := by
      have h1 : q ∣ z * p * q := ⟨z * p, by ring⟩
      have h2 : q ∣ b * q ^ a * q := ⟨b * q ^ a, by ring⟩
      rw [← hN] at h1
      exact (Nat.dvd_add_right h2).mp h1
    exact ⟨hp_dvd_b, hcop.dvd_of_dvd_mul_right hq_dvd_rhs⟩
  · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    refine ⟨u * q ^ a + v, ?_⟩
    have hvR : ((a * (p * u + 1) : ℕ) : ℝ) = (q : ℝ) * v := by exact_mod_cast hv
    rw [show (a : ℝ) * ((p * u : ℕ) + 1) = ((a * (p * u + 1) : ℕ) : ℝ) by push_cast; ring, hvR]
    push_cast
    field_simp [hp0, hq0]

/-- Universal counterexample family refuting the claim that `(b + 1) % q = 0` is required for
`G(q^a * p^b)` integrality: for `q = 2`, `a = 2 * r` (`1 ≤ r`), any prime `p > 2 ^ (2 * r)`,
and `b = 2 * k * p`, `(b + 1) % 2 = 1 ≠ 0` yet `G(2^a * p^b)` is an exact natural number
(smallest witness `r = 1, p = 5, k = 1`: `n = 39062500`, `G(n) = 19`). -/
theorem G_two_prime_block_even_exp_witness {p r k : ℕ} (hp : p.Prime)
    (hr : 1 ≤ r) (h4p : 2 ^ (2 * r) < p) :
    (2 * k * p + 1) % 2 = 1 ∧
      G (2 ^ (2 * r) * p ^ (2 * k * p)) =
        (2 * k * 2 ^ (2 * r) + r * (2 * k * p + 1) : ℕ) := by
  refine ⟨by rw [mul_assoc]; omega, ?_⟩
  rw [G_two_prime_block Nat.prime_two hp (by omega) h4p]
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  field_simp [hp0]

/-! ## Family III: New Interleaved Closed Form `G(3 * 2 ^ b) = (17 * b + 3) / 12` -/

private def core32 (k : ℕ) : ℕ :=
  if k = 0 then 1
  else if k % 2 = 1 then 2 ^ (k / 2 + 1)
  else 3 * 2 ^ (k / 2 - 1)

private lemma core32_zero : core32 0 = 1 := rfl

private lemma core32_odd {k : ℕ} (hk : k % 2 = 1) : core32 k = 2 ^ (k / 2 + 1) := by
  have hk0 : k ≠ 0 := by omega
  simp [core32, hk0, hk]

private lemma core32_even {k : ℕ} (hk0 : k ≠ 0) (hk : k % 2 = 0) :
    core32 k = 3 * 2 ^ (k / 2 - 1) := by
  have hno : ¬ k % 2 = 1 := by omega
  simp [core32, hk0, hno]

private def seq32 (b k : ℕ) : ℕ :=
  if k = 2 * b + 1 then 3 * 2 ^ b else core32 k

private lemma seq32_ne {b k : ℕ} (hk : k ≠ 2 * b + 1) : seq32 b k = core32 k := by
  simp [seq32, hk]

private lemma seq32_last (b : ℕ) : seq32 b (2 * b + 1) = 3 * 2 ^ b := by
  simp [seq32]

private lemma core32_strictMono : StrictMono core32 := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · norm_num [core32]
  · rcases Nat.mod_two_eq_zero_or_one k with hk_even | hk_odd
    · rw [core32_even hk0 hk_even, core32_odd (by omega), show (k + 1) / 2 = k / 2 by omega]
      have hpos2 : 0 < 2 ^ (k / 2 - 1) := by positivity
      calc 3 * 2 ^ (k / 2 - 1) < 4 * 2 ^ (k / 2 - 1) := by omega
        _ = 2 ^ (k / 2 - 1 + 2) := by rw [pow_add]; ring
        _ = 2 ^ (k / 2 + 1) := by rw [show k / 2 - 1 + 2 = k / 2 + 1 by omega]
    · rw [core32_odd hk_odd, core32_even (by omega) (by omega),
        show (k + 1) / 2 - 1 = k / 2 by omega]
      have hpos2 : 0 < 2 ^ (k / 2) := by positivity
      calc 2 ^ (k / 2 + 1) = 2 * 2 ^ (k / 2) := by rw [pow_succ]; ring
        _ < 3 * 2 ^ (k / 2) := by omega

/-- Exact universal closed form for the interleaved divisor family `n = 3 * 2 ^ b` (`1 ≤ b`):
`G(3 * 2 ^ b) = (17 * b + 3) / 12`. -/
theorem G_three_mul_two_pow {b : ℕ} (hb : 1 ≤ b) :
    G (3 * 2 ^ b) = (17 * (b : ℝ) + 3) / 12 := by
  have hn_pos : 0 < 3 * 2 ^ b := by positivity
  have hmono : ∀ {i j}, i < j → j < 2 * b + 2 → seq32 b i < seq32 b j := by
    intro i j hij hj
    rw [seq32_ne (by omega)]
    rcases eq_or_ne j (2 * b + 1) with rfl | hjne
    · rw [seq32_last]
      have hle_core : core32 i ≤ core32 (2 * b) := core32_strictMono.monotone (by omega)
      have hcore_2b : core32 (2 * b) = 3 * 2 ^ (b - 1) := by
        rw [core32_even (by omega) (by omega), show (2 * b) / 2 - 1 = b - 1 by omega]
      calc core32 i ≤ core32 (2 * b) := hle_core
        _ = 3 * 2 ^ (b - 1) := hcore_2b
        _ < 3 * 2 ^ b :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) (by omega)) (by omega)
    · rw [seq32_ne hjne]
      exact core32_strictMono hij
  have hdvd : ∀ i < 2 * b + 2, seq32 b i ∣ 3 * 2 ^ b := by
    intro i hi
    rcases eq_or_ne i (2 * b + 1) with rfl | hine
    · rw [seq32_last]
    · rw [seq32_ne hine]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [core32_zero]
        exact one_dvd _
      · rcases Nat.mod_two_eq_zero_or_one i with hieven | hiodd
        · rw [core32_even hi0 hieven]
          exact mul_dvd_mul_left 3 (pow_dvd_pow 2 (by omega))
        · rw [core32_odd hiodd]
          exact (pow_dvd_pow 2 (by omega)).trans (dvd_mul_left (2 ^ b) 3)
  have hsurj : ∀ d, d ∣ 3 * 2 ^ b → ∃ i < 2 * b + 2, seq32 b i = d := by
    intro d hd
    obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨v, hvb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
    rcases Nat.prime_three.eq_one_or_self_of_dvd d1 hd1 with rfl | rfl
    · simp only [one_mul]
      rcases eq_or_ne v 0 with rfl | hv0
      · exact ⟨0, by omega, by rw [seq32_ne (by omega), core32_zero, pow_zero]⟩
      · refine ⟨2 * v - 1, by omega, ?_⟩
        rw [seq32_ne (by omega), core32_odd (by omega), show (2 * v - 1) / 2 + 1 = v by omega]
    · rcases eq_or_lt_of_le hvb with hvb_eq | hvlt
      · subst v
        exact ⟨2 * b + 1, by omega, seq32_last b⟩
      · refine ⟨2 * (v + 1), by omega, ?_⟩
        rw [seq32_ne (by omega), core32_even (by omega) (by omega),
          show 2 * (v + 1) / 2 - 1 = v by omega]
  obtain ⟨hcard_tmp, hG⟩ := G_eq_sum_of_strictMono_divisors hn_pos (seq32 b) hmono hdvd hsurj
  rw [hG, show 2 * b + 2 - 1 = 2 * b + 1 by omega]
  clear hcard_tmp hG hn_pos hmono hdvd hsurj
  have hsplit : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (2 * m + 1), (seq32 m k : ℝ) / seq32 m (k + 1) =
        (∑ k ∈ Finset.range (2 * m), (core32 k : ℝ) / core32 (k + 1)) + 1 / 2 := by
    intro m hm
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [seq32_ne (by omega), seq32_ne (by omega)]
    · rw [seq32_ne (by omega), seq32_last, core32_even (by omega) (by omega),
        show (2 * m) / 2 - 1 = m - 1 by omega]
      have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
      have h2m0 : (2 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      rw [hpow]
      field_simp [h2m0]
  rw [hsplit b hb]
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, (Nat.sub_add_cancel hb).symm⟩
  clear hb hsplit
  induction t with
  | zero =>
    simp only [zero_add, Nat.mul_one]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc0 : core32 0 = 1 := rfl
    have hc1 : core32 1 = 2 := rfl
    have hc2 : core32 2 = 3 := rfl
    rw [hc0, hc1, hc2]
    norm_num
  | succ t ih =>
    have hstep_len : 2 * (t + 1 + 1) = 2 * (t + 1) + 1 + 1 := by omega
    rw [hstep_len, Finset.sum_range_succ, Finset.sum_range_succ]
    have ht1 :
        (core32 (2 * (t + 1)) : ℝ) / core32 (2 * (t + 1) + 1) = 3 / 4 := by
      rw [core32_even (by omega) (by omega), core32_odd (by omega),
        show 2 * (t + 1) / 2 - 1 = t by omega,
        show (2 * (t + 1) + 1) / 2 + 1 = t + 2 by omega]
      have h2t0 : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
      push_cast
      have hp2 : (2 : ℝ) ^ (t + 2) = (2 : ℝ) ^ t * 4 := by rw [pow_add]; ring
      rw [hp2]
      field_simp [h2t0]
    have ht2 :
        (core32 (2 * (t + 1) + 1) : ℝ) / core32 (2 * (t + 1) + 1 + 1) = 2 / 3 := by
      rw [core32_odd (by omega), core32_even (by omega) (by omega),
        show (2 * (t + 1) + 1) / 2 + 1 = t + 2 by omega,
        show (2 * (t + 1) + 1 + 1) / 2 - 1 = t + 1 by omega]
      have h2t0 : (2 : ℝ) ^ (t + 1) ≠ 0 := pow_ne_zero (t + 1) (by norm_num)
      push_cast
      have hp2 : (2 : ℝ) ^ (t + 2) = 2 * (2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
      rw [hp2]
      field_simp [h2t0]
    rw [ht1, ht2]
    push_cast at ih ⊢
    linarith

/-- `G(3 * 2 ^ b)` (`1 ≤ b`) is a natural number if and only if `b % 12 = 9`. -/
theorem G_three_mul_two_pow_eq_nat_iff {b : ℕ} (hb : 1 ≤ b) :
    (∃ z : ℕ, G (3 * 2 ^ b) = z) ↔ b % 12 = 9 := by
  rw [G_three_mul_two_pow hb]
  constructor
  · rintro ⟨z, hz⟩
    have hR : (17 * b + 3 : ℝ) = (12 * z : ℝ) := by linarith
    have hN : 17 * b + 3 = 12 * z := by exact_mod_cast hR
    omega
  · intro hmod
    refine ⟨17 * (b / 12) + 13, ?_⟩
    have hb_eq : b = 12 * (b / 12) + 9 := by omega
    conv_lhs => rw [hb_eq]
    push_cast
    ring

end Erdos673
