import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Erdős Problem 1051 (`erdos_1051.variants.rapid_growth`)

Standalone Lean 4 + Mathlib proof of `Erdos1051.erdos_1051.variants.rapid_growth` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1051.lean`).

Proves unconditionally: for every strictly increasing sequence `a : ℕ → ℤ` satisfying
`∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2`, the series
`∑' n, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))` is irrational.
Does NOT prove the general `GrowthCondition` theorem `erdos_1051`.
Zero `sorry`, zero `admit`, zero `decide`, zero `native_decide`.
-/

namespace Erdos1051

/--
The series $\sum_{n=0}^\infty \frac{1}{a_n \cdot a_{n+1}}$.
-/
noncomputable def ErdosSeries (a : ℕ → ℤ) : ℝ :=
  ∑' n : ℕ, 1 / ((a n : ℝ) * (a (n + 1) : ℝ))

private lemma strictMono_int_linear_growth {a : ℕ → ℤ} (h_mono : StrictMono a) (n : ℕ) :
    a 0 + (n : ℤ) ≤ a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt : a n < a (n + 1) := h_mono (Nat.lt_succ_self n)
    push_cast
    omega

private lemma pow_two_mul_le_of_step {a : ℕ → ℤ} {N : ℕ}
    (hstep : ∀ k, N ≤ k → 2 * (a k : ℝ) ≤ (a (k + 1) : ℝ)) (k : ℕ) :
    (2 : ℝ) ^ k * (a N : ℝ) ≤ (a (N + k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := hstep (N + k) (Nat.le_add_right N k)
    have h1 : (2 : ℝ) ^ (k + 1) * (a N : ℝ) = 2 * ((2 : ℝ) ^ k * (a N : ℝ)) := by ring
    rw [h1, ← Nat.add_assoc]
    linarith

private lemma prod_ico_cube_le {a : ℕ → ℤ} {N₀ : ℕ}
    (h2 : ∀ n, N₀ ≤ n → (2 : ℝ) ≤ (a n : ℝ))
    (h74 : ∀ n, N₀ ≤ n → (a n : ℝ) ^ 7 ≤ (a (n + 1) : ℝ) ^ 4)
    (N : ℕ) (hN : N₀ ≤ N) :
    (∏ k ∈ Finset.Ico N₀ N, (a k : ℝ)) ^ 3 ≤ (a N : ℝ) ^ 4 := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.prod_empty, one_pow]
    have h0 : (2 : ℝ) ≤ (a N₀ : ℝ) := h2 N₀ le_rfl
    nlinarith [sq_nonneg ((a N₀ : ℝ) - 2)]
  | succ m hm ih =>
    rw [Finset.prod_Ico_succ_top hm, mul_pow]
    have ha : (0 : ℝ) ≤ (a m : ℝ) := by linarith [h2 m hm]
    have hmul : (∏ k ∈ Finset.Ico N₀ m, (a k : ℝ)) ^ 3 * (a m : ℝ) ^ 3 ≤
        (a m : ℝ) ^ 4 * (a m : ℝ) ^ 3 := by
      exact mul_le_mul_of_nonneg_right ih (pow_nonneg ha 3)
    have hpow : (a m : ℝ) ^ 4 * (a m : ℝ) ^ 3 = (a m : ℝ) ^ 7 := by ring
    linarith [h74 m hm]

private lemma prod_mul_inv_is_int (a : ℕ → ℤ) (N : ℕ) :
    ∃ m : ℤ,
      ((∏ k ∈ Finset.range (N + 1), if a k = 0 then (1 : ℕ) else (a k).natAbs : ℕ) : ℝ) *
        (∑ k ∈ Finset.range N, 1 / ((a k : ℝ) * (a (k + 1) : ℝ))) = (m : ℝ) := by
  set L : ℕ := ∏ k ∈ Finset.range (N + 1), if a k = 0 then (1 : ℕ) else (a k).natAbs
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range N, ∃ c : ℤ, (L : ℝ) * (1 / ((a k : ℝ) * (a (k + 1) : ℝ))) = (c : ℝ) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    by_cases h0 : a k = 0 ∨ a (k + 1) = 0
    · refine ⟨0, ?_⟩
      rcases h0 with h | h <;> simp [h]
    · push Not at h0
      rcases h0 with ⟨hk0, hk10⟩
      have hpair_sub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        rcases hx with rfl | rfl <;> omega
      have hdvd_nat : (∏ j ∈ ({k, k + 1} : Finset ℕ), if a j = 0 then (1 : ℕ) else (a j).natAbs) ∣ L :=
        Finset.prod_dvd_prod_of_subset _ _ _ hpair_sub
      have hkne : k ≠ k + 1 := by omega
      rw [Finset.prod_pair hkne] at hdvd_nat
      simp only [hk0, hk10, ↓reduceIte] at hdvd_nat
      have hdvd_int : (a k) * (a (k + 1)) ∣ (L : ℤ) := by
        have h1 : (((a k).natAbs * (a (k + 1)).natAbs : ℕ) : ℤ) ∣ (L : ℤ) := Int.ofNat_dvd.mpr hdvd_nat
        have h2 : (a k * a (k + 1)).natAbs = (a k).natAbs * (a (k + 1)).natAbs := Int.natAbs_mul _ _
        rw [← h2] at h1
        exact Int.natAbs_dvd.mp h1
      rcases hdvd_int with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hden_ne : ((a k : ℝ) * (a (k + 1) : ℝ)) ≠ 0 := by
        exact mul_ne_zero (Int.cast_ne_zero.mpr hk0) (Int.cast_ne_zero.mpr hk10)
      have hcR : (L : ℝ) = ((a k : ℝ) * (a (k + 1) : ℝ)) * (c : ℝ) := by
        exact_mod_cast hc
      rw [hcR]
      field_simp [hden_ne]
  choose c hc using hterm
  refine ⟨∑ k ∈ Finset.range N, if h : k ∈ Finset.range N then c k h else 0, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [hk, ↓reduceDIte, hc k hk]

/--
Erdős [Er88c] notes that if the sequence grows rapidly to infinity (specifically, if
$a_{n+1} \geq C \cdot a_n^2$ for some constant $C > 0$), then the series is irrational.
-/
theorem erdos_1051.variants.rapid_growth (a : ℕ → ℤ) (h_mono : StrictMono a)
    (h_rapid : ∃ C > 0, ∀ n, (a (n + 1) : ℝ) ≥ C * (a n : ℝ) ^ 2) :
    Irrational (ErdosSeries a) := by
  rcases h_rapid with ⟨C, hC_pos, hC_bound⟩
  -- Choose N₀ so that for all n ≥ N₀: a n ≥ 2, C^4 * a n ≥ 1, and C * a n ≥ 2.
  obtain ⟨N₀, hN₀_ge⟩ : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (2 : ℝ) ≤ (a n : ℝ) ∧ (1 : ℝ) ≤ C ^ 4 * (a n : ℝ) ∧ (2 : ℝ) ≤ C * (a n : ℝ) := by
    set M : ℕ := max 2 (max ⌈(1 : ℝ) / C ^ 4⌉₊ ⌈(2 : ℝ) / C⌉₊)
    refine ⟨(Int.natAbs (a 0)) + M, fun n hn => ?_⟩
    have hlin := strictMono_int_linear_growth h_mono n
    have ha_int : (M : ℤ) ≤ a n := by
      have h0 : -(Int.natAbs (a 0) : ℤ) ≤ a 0 := by omega
      omega
    have ha_real : (M : ℝ) ≤ (a n : ℝ) := by exact_mod_cast ha_int
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left 2 _
    have hM1 : (1 : ℝ) / C ^ 4 ≤ (M : ℝ) := by
      exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 2 _))
    have hMC : (2 : ℝ) / C ≤ (M : ℝ) := by
      exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 2 _))
    refine ⟨by linarith, ?_, ?_⟩
    · have hC4 : (0 : ℝ) < C ^ 4 := pow_pos hC_pos 4
      have : (1 : ℝ) / C ^ 4 ≤ (a n : ℝ) := hM1.trans ha_real
      have := mul_le_mul_of_nonneg_left this hC4.le
      rwa [mul_div_cancel₀ _ hC4.ne'] at this
    · have : (2 : ℝ) / C ≤ (a n : ℝ) := hMC.trans ha_real
      have := mul_le_mul_of_nonneg_left this hC_pos.le
      rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
  have h2 : ∀ n, N₀ ≤ n → (2 : ℝ) ≤ (a n : ℝ) := fun n hn => (hN₀_ge n hn).1
  have hstep : ∀ n, N₀ ≤ n → 2 * (a n : ℝ) ≤ (a (n + 1) : ℝ) := by
    intro n hn
    have ha : (0 : ℝ) ≤ (a n : ℝ) := by linarith [h2 n hn]
    have hCa : (2 : ℝ) ≤ C * (a n : ℝ) := (hN₀_ge n hn).2.2
    have hmul : 2 * (a n : ℝ) ≤ (C * (a n : ℝ)) * (a n : ℝ) := mul_le_mul_of_nonneg_right hCa ha
    have hsq : (C * (a n : ℝ)) * (a n : ℝ) = C * (a n : ℝ) ^ 2 := by ring
    linarith [hC_bound n]
  have h74 : ∀ n, N₀ ≤ n → (a n : ℝ) ^ 7 ≤ (a (n + 1) : ℝ) ^ 4 := by
    intro n hn
    have ha : (0 : ℝ) ≤ (a n : ℝ) := by linarith [h2 n hn]
    have hC4a : (1 : ℝ) ≤ C ^ 4 * (a n : ℝ) := (hN₀_ge n hn).2.1
    have h1 : (a n : ℝ) ^ 7 ≤ (C ^ 4 * (a n : ℝ)) * (a n : ℝ) ^ 7 := by
      have := mul_le_mul_of_nonneg_right hC4a (pow_nonneg ha 7)
      simpa using this
    have h2' : (C ^ 4 * (a n : ℝ)) * (a n : ℝ) ^ 7 = (C * (a n : ℝ) ^ 2) ^ 4 := by ring
    have h3 : (C * (a n : ℝ) ^ 2) ^ 4 ≤ (a (n + 1) : ℝ) ^ 4 := by
      exact pow_le_pow_left₀ (by positivity) (hC_bound n) 4
    linarith
  -- Summability of the series
  let f : ℕ → ℝ := fun n => 1 / ((a n : ℝ) * (a (n + 1) : ℝ))
  have h_geom_bound : ∀ N ≥ N₀, ∀ k : ℕ,
      f (N + k) ≤ (1 / 4 : ℝ) ^ k * f N := by
    intro N hN k
    have hstepN : ∀ m, N ≤ m → 2 * (a m : ℝ) ≤ (a (m + 1) : ℝ) := fun m hm => hstep m (hN.trans hm)
    have haN : (0 : ℝ) < (a N : ℝ) := by linarith [h2 N hN]
    have haN1 : (0 : ℝ) < (a (N + 1) : ℝ) := by linarith [h2 (N + 1) (by omega)]
    have hk1 : (2 : ℝ) ^ k * (a N : ℝ) ≤ (a (N + k) : ℝ) := pow_two_mul_le_of_step hstepN k
    have hstepN1 : ∀ m, N + 1 ≤ m → 2 * (a m : ℝ) ≤ (a (m + 1) : ℝ) := fun m hm => hstep m (by omega)
    have hk2 : (2 : ℝ) ^ k * (a (N + 1) : ℝ) ≤ (a (N + k + 1) : ℝ) := by
      have := pow_two_mul_le_of_step hstepN1 k
      rwa [show N + 1 + k = N + k + 1 by omega] at this
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ k * (a N : ℝ)) * ((2 : ℝ) ^ k * (a (N + 1) : ℝ)) := by positivity
    have hden_le : ((2 : ℝ) ^ k * (a N : ℝ)) * ((2 : ℝ) ^ k * (a (N + 1) : ℝ)) ≤
        (a (N + k) : ℝ) * (a (N + k + 1) : ℝ) := by
      exact mul_le_mul hk1 hk2 (by positivity) (by linarith [h2 (N + k) (by omega)])
    have hinv : 1 / ((a (N + k) : ℝ) * (a (N + k + 1) : ℝ)) ≤
        1 / (((2 : ℝ) ^ k * (a N : ℝ)) * ((2 : ℝ) ^ k * (a (N + 1) : ℝ))) :=
      one_div_le_one_div_of_le hden_pos hden_le
    have heq : 1 / (((2 : ℝ) ^ k * (a N : ℝ)) * ((2 : ℝ) ^ k * (a (N + 1) : ℝ))) =
        (1 / 4 : ℝ) ^ k * (1 / ((a N : ℝ) * (a (N + 1) : ℝ))) := by
      have h4 : ((2 : ℝ) ^ k) * ((2 : ℝ) ^ k) = (4 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      rw [one_div_pow]
      field_simp [h4]
      linarith [h4]
    simpa only [f, heq] using hinv
  have h_summable_tail : ∀ N ≥ N₀, Summable (fun k : ℕ => f (N + k)) := by
    intro N hN
    refine Summable.of_nonneg_of_le (fun k => ?_) (h_geom_bound N hN)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (f N))
    have h1 : (0 : ℝ) < (a (N + k) : ℝ) := by linarith [h2 (N + k) (by omega)]
    have h2' : (0 : ℝ) < (a (N + k + 1) : ℝ) := by linarith [h2 (N + k + 1) (by omega)]
    dsimp only [f]
    positivity
  have h_summable : Summable f := (summable_nat_add_iff N₀).mp (by simpa only [Nat.add_comm] using h_summable_tail N₀ le_rfl)
  -- Proof by contradiction
  intro hrat
  rcases hrat with ⟨r, hr⟩
  set p : ℤ := r.num
  set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hq_real : (q : ℝ) * ErdosSeries a = (p : ℝ) := by
    have hrq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
      rw [Rat.cast_def]
    rw [← hr, hrq]
    field_simp [(Nat.cast_pos.mpr hq_pos).ne']
  -- Fixed initial product L_init over [0, N₀)
  set L_init : ℕ := ∏ k ∈ Finset.range N₀, if a k = 0 then (1 : ℕ) else (a k).natAbs
  have hL_init_pos : 0 < L_init := by
    refine Finset.prod_pos fun k _ => ?_
    split_ifs with h
    · norm_num
    · exact Int.natAbs_pos.mpr h
  -- Derive a uniform bound on (a N : ℝ)^2 for all N ≥ N₀
  have h_unif : ∀ N ≥ N₀, C ^ 3 * (a N : ℝ) ^ 2 ≤ (2 * (q : ℝ) * (L_init : ℝ)) ^ 3 := by
    intro N hN
    set L : ℕ := ∏ k ∈ Finset.range (N + 1), if a k = 0 then (1 : ℕ) else (a k).natAbs
    have hL_pos : 0 < L := by
      refine Finset.prod_pos fun k _ => ?_
      split_ifs with h
      · norm_num
      · exact Int.natAbs_pos.mpr h
    -- Split the series at N
    have hsplit : ErdosSeries a = (∑ k ∈ Finset.range N, f k) + (∑' k : ℕ, f (N + k)) := by
      have h0 := (h_summable.sum_add_tsum_nat_add N).symm
      simpa only [ErdosSeries, f, Nat.add_comm] using h0
    -- Show q * L * tail is a positive integer, hence ≥ 1
    obtain ⟨m, hm⟩ := prod_mul_inv_is_int a N
    have hM_eq : (q : ℝ) * (L : ℝ) * (∑' k : ℕ, f (N + k)) = ((p * (L : ℤ) - (q : ℤ) * m : ℤ) : ℝ) := by
      have h1 : (q : ℝ) * (L : ℝ) * ErdosSeries a = (p : ℝ) * (L : ℝ) := by
        calc (q : ℝ) * (L : ℝ) * ErdosSeries a = (L : ℝ) * ((q : ℝ) * ErdosSeries a) := by ring
          _ = (L : ℝ) * (p : ℝ) := by rw [hq_real]
          _ = (p : ℝ) * (L : ℝ) := by ring
      have h2' : (q : ℝ) * (L : ℝ) * (∑ k ∈ Finset.range N, f k) = (q : ℝ) * (m : ℝ) := by
        calc (q : ℝ) * (L : ℝ) * (∑ k ∈ Finset.range N, f k)
            = (q : ℝ) * ((L : ℝ) * (∑ k ∈ Finset.range N, f k)) := by ring
          _ = (q : ℝ) * (m : ℝ) := by rw [hm]
      rw [hsplit, mul_add] at h1
      push_cast
      linarith
    have htail_pos : (0 : ℝ) < ∑' k : ℕ, f (N + k) := by
      have h0_pos : (0 : ℝ) < f (N + 0) := by
        have haN : (0 : ℝ) < (a N : ℝ) := by linarith [h2 N hN]
        have haN1 : (0 : ℝ) < (a (N + 1) : ℝ) := by linarith [h2 (N + 1) (by omega)]
        dsimp only [f]; simp only [add_zero]; positivity
      have hle : f (N + 0) ≤ ∑' k : ℕ, f (N + k) := by
        exact (h_summable_tail N hN).le_tsum 0 fun k _ => by
          have h1 : (0 : ℝ) < (a (N + k) : ℝ) := by linarith [h2 (N + k) (by omega)]
          have h2' : (0 : ℝ) < (a (N + k + 1) : ℝ) := by linarith [h2 (N + k + 1) (by omega)]
          dsimp only [f]; positivity
      linarith
    have hM_pos : (0 : ℝ) < ((p * (L : ℤ) - (q : ℤ) * m : ℤ) : ℝ) := by
      rw [← hM_eq]
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      positivity
    have hM_int_pos : (0 : ℤ) < p * (L : ℤ) - (q : ℤ) * m := by exact_mod_cast hM_pos
    have hM_ge_one : (1 : ℝ) ≤ (q : ℝ) * (L : ℝ) * (∑' k : ℕ, f (N + k)) := by
      rw [hM_eq]
      exact_mod_cast (show (1 : ℤ) ≤ p * (L : ℤ) - (q : ℤ) * m by omega)
    -- Upper bound on tail: ≤ 2 * f N
    have htail_le : ∑' k : ℕ, f (N + k) ≤ 2 * f N := by
      have hsum_geom : ∑' k : ℕ, (1 / 4 : ℝ) ^ k * f N = (4 / 3 : ℝ) * f N := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      have hle := (h_summable_tail N hN).tsum_le_tsum (h_geom_bound N hN)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (f N))
      rw [hsum_geom] at hle
      have hfN_pos : (0 : ℝ) ≤ f N := by
        have haN : (0 : ℝ) < (a N : ℝ) := by linarith [h2 N hN]
        have haN1 : (0 : ℝ) < (a (N + 1) : ℝ) := by linarith [h2 (N + 1) (by omega)]
        dsimp only [f]; positivity
      linarith
    -- Factor L = L_init * (∏_{Ico N₀ N} a k) * a N
    have hL_fac : (L : ℝ) = (L_init : ℝ) * (∏ k ∈ Finset.Ico N₀ N, (a k : ℝ)) * (a N : ℝ) := by
      have h_split1 : L = (∏ k ∈ Finset.range N, if a k = 0 then (1 : ℕ) else (a k).natAbs) *
          (if a N = 0 then (1 : ℕ) else (a N).natAbs) := Finset.prod_range_succ _ N
      have h_split2 : (∏ k ∈ Finset.range N, if a k = 0 then (1 : ℕ) else (a k).natAbs) =
          L_init * (∏ k ∈ Finset.Ico N₀ N, if a k = 0 then (1 : ℕ) else (a k).natAbs) := by
        rw [← Finset.prod_range_mul_prod_Ico _ hN]
      have haN_pos_int : (0 : ℤ) < a N := by
        have := h2 N hN
        exact_mod_cast (show (0 : ℝ) < (a N : ℝ) by linarith)
      have hN_term : ((if a N = 0 then (1 : ℕ) else (a N).natAbs : ℕ) : ℝ) = (a N : ℝ) := by
        have hne : a N ≠ 0 := ne_of_gt haN_pos_int
        simp only [hne, ↓reduceIte]
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg haN_pos_int.le]
      have hIco_eq : ((∏ k ∈ Finset.Ico N₀ N, if a k = 0 then (1 : ℕ) else (a k).natAbs : ℕ) : ℝ) =
          ∏ k ∈ Finset.Ico N₀ N, (a k : ℝ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hkge : N₀ ≤ k := (Finset.mem_Ico.mp hk).1
        have hak_pos : (0 : ℤ) < a k := by
          have := h2 k hkge
          exact_mod_cast (show (0 : ℝ) < (a k : ℝ) by linarith)
        have hne : a k ≠ 0 := ne_of_gt hak_pos
        simp only [hne, ↓reduceIte]
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hak_pos.le]
      rw [h_split1, h_split2, Nat.cast_mul, Nat.cast_mul, hIco_eq, hN_term]
    -- Combine bounds and cancel a N
    have haN_pos : (0 : ℝ) < (a N : ℝ) := by linarith [h2 N hN]
    have haN1_pos : (0 : ℝ) < (a (N + 1) : ℝ) := by linarith [h2 (N + 1) (by omega)]
    have hprod_nonneg : (0 : ℝ) ≤ ∏ k ∈ Finset.Ico N₀ N, (a k : ℝ) := by
      refine Finset.prod_nonneg fun k hk => ?_
      linarith [h2 k (Finset.mem_Ico.mp hk).1]
    have h_step1 : (1 : ℝ) ≤ (2 * (q : ℝ) * (L_init : ℝ)) * (∏ k ∈ Finset.Ico N₀ N, (a k : ℝ)) / (a (N + 1) : ℝ) := by
      have hmul : (q : ℝ) * (L : ℝ) * (∑' k : ℕ, f (N + k)) ≤ (q : ℝ) * (L : ℝ) * (2 * f N) := by
        exact mul_le_mul_of_nonneg_left htail_le (by positivity)
      have hcancel : (q : ℝ) * (L : ℝ) * (2 * f N) =
          (2 * (q : ℝ) * (L_init : ℝ)) * (∏ k ∈ Finset.Ico N₀ N, (a k : ℝ)) / (a (N + 1) : ℝ) := by
        rw [hL_fac]
        dsimp only [f]
        field_simp [haN_pos.ne', haN1_pos.ne']
      linarith
    have h_step2 : (a (N + 1) : ℝ) ≤ (2 * (q : ℝ) * (L_init : ℝ)) * (∏ k ∈ Finset.Ico N₀ N, (a k : ℝ)) := by
      have := mul_le_mul_of_nonneg_right h_step1 haN1_pos.le
      rwa [one_mul, div_mul_cancel₀ _ haN1_pos.ne'] at this
    have h_cube : (a (N + 1) : ℝ) ^ 3 ≤
        (2 * (q : ℝ) * (L_init : ℝ)) ^ 3 * (∏ k ∈ Finset.Ico N₀ N, (a k : ℝ)) ^ 3 := by
      have := pow_le_pow_left₀ haN1_pos.le h_step2 3
      rwa [mul_pow] at this
    have h_prod_cube := prod_ico_cube_le h2 h74 N hN
    have h_aN1_cube : C ^ 3 * (a N : ℝ) ^ 6 ≤ (a (N + 1) : ℝ) ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) (hC_bound N) 3
      have heq : (C * (a N : ℝ) ^ 2) ^ 3 = C ^ 3 * (a N : ℝ) ^ 6 := by ring
      linarith
    have h_comb : C ^ 3 * (a N : ℝ) ^ 6 ≤ (2 * (q : ℝ) * (L_init : ℝ)) ^ 3 * (a N : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_left h_prod_cube (by positivity : (0 : ℝ) ≤ (2 * (q : ℝ) * (L_init : ℝ)) ^ 3)
      linarith
    have haN4_pos : (0 : ℝ) < (a N : ℝ) ^ 4 := pow_pos haN_pos 4
    nlinarith [show C ^ 3 * (a N : ℝ) ^ 6 = (C ^ 3 * (a N : ℝ) ^ 2) * (a N : ℝ) ^ 4 by ring]
  -- Contradiction for sufficiently large N ≥ N₀
  set B : ℕ := ⌈(2 * (q : ℝ) * (L_init : ℝ)) ^ 3 / C ^ 3⌉₊ + 1
  set N : ℕ := max N₀ (Int.natAbs (a 0) + B)
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hlin := strictMono_int_linear_growth h_mono N
  have haN_ge_B : (B : ℝ) ≤ (a N : ℝ) := by
    have h0 : -(Int.natAbs (a 0) : ℤ) ≤ a 0 := by omega
    have hN_B : Int.natAbs (a 0) + B ≤ N := le_max_right _ _
    exact_mod_cast (show (B : ℤ) ≤ a N by omega)
  have hB_gt : (2 * (q : ℝ) * (L_init : ℝ)) ^ 3 / C ^ 3 < (B : ℝ) := by
    have := Nat.le_ceil ((2 * (q : ℝ) * (L_init : ℝ)) ^ 3 / C ^ 3)
    push_cast [B]
    linarith
  have hC3_pos : (0 : ℝ) < C ^ 3 := pow_pos hC_pos 3
  have haN_gt_one : (1 : ℝ) ≤ (a N : ℝ) := by linarith [h2 N hN_ge]
  have h_contra : (2 * (q : ℝ) * (L_init : ℝ)) ^ 3 < C ^ 3 * (a N : ℝ) ^ 2 := by
    have h1 : (2 * (q : ℝ) * (L_init : ℝ)) ^ 3 < C ^ 3 * (a N : ℝ) := by
      have hlt : (2 * (q : ℝ) * (L_init : ℝ)) ^ 3 / C ^ 3 < (a N : ℝ) := lt_of_lt_of_le hB_gt haN_ge_B
      have := mul_lt_mul_of_pos_left hlt hC3_pos
      rwa [mul_div_cancel₀ _ hC3_pos.ne'] at this
    have h2' : (a N : ℝ) ≤ (a N : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left haN_gt_one (by linarith : (0 : ℝ) ≤ (a N : ℝ))
      simpa [sq] using this
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2' hC3_pos.le)
  linarith [h_unif N hN_ge]

end Erdos1051
