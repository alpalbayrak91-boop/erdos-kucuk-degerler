module

public import FormalConjecturesUtil

/-!
# Erdos Problem 270 (Linear Variant): Irrationality of sum_{n >= 1} n! / (2n)!

Scope (what this file proves and does NOT prove):
- PROVES universally (no extra hypotheses, no finite computational check): `Erdos270.erdos_270.variants.linear : Irrational (series id)`,
  matching the exact statement and `series` definition of `FormalConjectures/ErdosProblems/270.lean` in `google-deepmind/formal-conjectures`.
- DOES NOT prove `erdos_270`, `erdos_270.variants.every_value`, or the open conjecture `erdos_270.variants.monotone`.

Method:
Let `linDenom k = ∏ i ∈ Finset.Icc (k + 1) (2 * k), i`. We prove `linDenom (k + 1) = 2 * (2 * k + 1) * linDenom k`,
hence `linDenom k ∣ linDenom N` for `k ≤ N` and `(2 * (2 * N + 1)) ^ m * linDenom N ≤ linDenom (N + m)`.
Assuming `series id = q` for `q : ℚ` with denominator `N = q.den ≥ 1`, multiplying by `N * linDenom N`
yields an integer tail strictly between `0` and `N / (4 * N + 1) < 1`, contradiction.
-/

@[expose] public section

open Filter

namespace Erdos270

/-- The series sum_{n >= 1} 1 / ((n+1)...(n+f(n))), indexed from 0. -/
noncomputable def series (f : ℕ → ℕ) : ℝ :=
  ∑' n : ℕ, (∏ i ∈ Finset.Icc (n + 2) (n + 1 + f (n + 1)), (i : ℝ))⁻¹

private def linDenom (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc (k + 1) (2 * k), i

private lemma linDenom_zero : linDenom 0 = 1 := by
  simp [linDenom]

private lemma linDenom_succ (k : ℕ) : linDenom (k + 1) = 2 * (2 * k + 1) * linDenom k := by
  rcases k with _ | k
  · simp [linDenom]
  · unfold linDenom
    have h1 : Finset.Icc (k + 1 + 1) (2 * (k + 1)) =
        insert (k + 2) (Finset.Icc (k + 3) (2 * k + 2)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : k + 2 ∉ Finset.Icc (k + 3) (2 * k + 2) := by
      simp
    have h2 : Finset.Icc (k + 1 + 1 + 1) (2 * (k + 1 + 1)) =
        insert (2 * k + 4) (insert (2 * k + 3) (Finset.Icc (k + 3) (2 * k + 2))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot2a : 2 * k + 4 ∉ insert (2 * k + 3) (Finset.Icc (k + 3) (2 * k + 2)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2b : 2 * k + 3 ∉ Finset.Icc (k + 3) (2 * k + 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [h1, Finset.prod_insert hnot1, h2, Finset.prod_insert hnot2a, Finset.prod_insert hnot2b]
    ring

private lemma linDenom_pos (k : ℕ) : 0 < linDenom k := by
  induction k with
  | zero => simp [linDenom_zero]
  | succ k ih =>
    rw [linDenom_succ]
    positivity

private lemma linDenom_dvd_of_le {k N : ℕ} (h : k ≤ N) : linDenom k ∣ linDenom N := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih =>
    rw [linDenom_succ]
    exact dvd_mul_of_dvd_right ih _

private lemma linDenom_ge_pow_mul (N m : ℕ) :
    (2 * (2 * N + 1)) ^ m * linDenom N ≤ linDenom (N + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, linDenom_succ, pow_succ']
    have hstep : 2 * (2 * N + 1) ≤ 2 * (2 * (N + m) + 1) := by omega
    calc (2 * (2 * N + 1)) * (2 * (2 * N + 1)) ^ m * linDenom N
        = (2 * (2 * N + 1)) * ((2 * (2 * N + 1)) ^ m * linDenom N) := by ring
      _ ≤ (2 * (2 * (N + m) + 1)) * linDenom (N + m) := Nat.mul_le_mul hstep ih

private lemma series_id_term (n : ℕ) :
    (∏ i ∈ Finset.Icc (n + 2) (n + 1 + id (n + 1)), (i : ℝ))⁻¹ =
      (linDenom (n + 1) : ℝ)⁻¹ := by
  have hset : Finset.Icc (n + 2) (n + 1 + id (n + 1)) = Finset.Icc (n + 1 + 1) (2 * (n + 1)) := by
    simp only [id_eq]
    congr 1
    omega
  rw [hset, linDenom, Nat.cast_prod]

private lemma summable_linDenom_inv : Summable (fun n : ℕ => (linDenom (n + 1) : ℝ)⁻¹) := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hpow : 2 ^ (n + 1) ≤ linDenom (n + 1) := by
    have h := linDenom_ge_pow_mul 0 (n + 1)
    simpa [linDenom_zero] using h
  have hpowR : ((2 : ℝ) ^ (n + 1)) ≤ (linDenom (n + 1) : ℝ) := by
    exact_mod_cast hpow
  have hinv : (linDenom (n + 1) : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (n + 1))⁻¹ :=
    inv_anti₀ (by positivity) hpowR
  have heq : ((2 : ℝ) ^ (n + 1))⁻¹ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    rw [pow_succ', mul_inv, one_div, inv_pow]
  linarith

/-- The case f(n)=n has a positive answer, as observed by Crmaric and Kovac [Ko26]:
sum_{n >= 1} n!/(2n)! is irrational. -/
@[category research solved, question, AMS 11]
theorem erdos_270.variants.linear : Irrational (series id) := by
  rintro ⟨q, hq⟩
  have hseries : series id = ∑' n : ℕ, (linDenom (n + 1) : ℝ)⁻¹ := by
    unfold series
    congr 1
    ext n
    exact series_id_term n
  set N : ℕ := q.den with hN_def
  have hN_pos : 0 < N := q.pos
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hDN_pos : 0 < linDenom N := linDenom_pos N
  have hDN_posR : (0 : ℝ) < (linDenom N : ℝ) := by exact_mod_cast hDN_pos
  have hsplit := summable_linDenom_inv.sum_add_tsum_nat_add N
  have htail_summ : Summable (fun m : ℕ => (linDenom (m + N + 1) : ℝ)⁻¹) :=
    (summable_nat_add_iff N).2 summable_linDenom_inv
  -- Multiply by N * linDenom N to isolate the tail as an integer
  have hq_mul : (N : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    rw [hN_def, Rat.cast_def]
    have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp
  have hlhs : (N : ℝ) * (linDenom N : ℝ) * series id =
      ((q.num * (linDenom N : ℤ) : ℤ) : ℝ) := by
    rw [← hq]
    push_cast
    have : (N : ℝ) * (linDenom N : ℝ) * (q : ℝ) = ((N : ℝ) * (q : ℝ)) * (linDenom N : ℝ) := by
      ring
    rw [this, hq_mul]
  set H : ℕ := ∑ n ∈ Finset.range N, N * (linDenom N / linDenom (n + 1))
  have hhead : (N : ℝ) * (linDenom N : ℝ) * ∑ n ∈ Finset.range N, (linDenom (n + 1) : ℝ)⁻¹ =
      (H : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : n + 1 ≤ N := Finset.mem_range.mp hn
    have hdvd : linDenom (n + 1) ∣ linDenom N := linDenom_dvd_of_le hle
    have hpos : (linDenom (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (linDenom_pos (n + 1)).ne'
    have hdiv : (linDenom N : ℝ) * (linDenom (n + 1) : ℝ)⁻¹ =
        ((linDenom N / linDenom (n + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_div hdvd hpos, div_eq_mul_inv]
    push_cast
    rw [mul_assoc, hdiv]
  set T : ℝ := (N : ℝ) * (linDenom N : ℝ) * ∑' m : ℕ, (linDenom (m + N + 1) : ℝ)⁻¹
  set z : ℤ := q.num * (linDenom N : ℤ) - (H : ℤ)
  have hTz : T = (z : ℝ) := by
    have hsum_eq : (N : ℝ) * (linDenom N : ℝ) * series id =
        (N : ℝ) * (linDenom N : ℝ) * ∑ n ∈ Finset.range N, (linDenom (n + 1) : ℝ)⁻¹ + T := by
      rw [hseries, ← hsplit, mul_add]
    rw [hlhs, hhead] at hsum_eq
    have hcast : (z : ℝ) = ((q.num * (linDenom N : ℤ) : ℤ) : ℝ) - (H : ℝ) := by
      simp [z]
    linarith
  -- Lower bound: 0 < T
  have hT_pos : 0 < T := by
    have hterm0 : (0 : ℝ) < (linDenom (0 + N + 1) : ℝ)⁻¹ := by
      have := linDenom_pos (0 + N + 1)
      positivity
    have htsum_ge : (linDenom (0 + N + 1) : ℝ)⁻¹ ≤
        ∑' m : ℕ, (linDenom (m + N + 1) : ℝ)⁻¹ :=
      htail_summ.le_tsum 0 (fun m _ => by positivity)
    have htsum_pos : 0 < ∑' m : ℕ, (linDenom (m + N + 1) : ℝ)⁻¹ :=
      lt_of_lt_of_le hterm0 htsum_ge
    exact mul_pos (mul_pos hN_posR hDN_posR) htsum_pos
  -- Upper bound: T < 1
  have hT_lt_one : T < 1 := by
    set r : ℝ := (2 * (2 * (N : ℝ) + 1))⁻¹
    have hr_pos : 0 < r := by positivity
    have hr_lt_one : r < 1 := by
      rw [inv_lt_one_iff₀]
      right
      linarith
    have hgeom_r : Summable (fun m : ℕ => r * r ^ m) :=
      (summable_geometric_of_lt_one hr_pos.le hr_lt_one).mul_left r
    have hterm_le : ∀ m : ℕ,
        (linDenom N : ℝ) * (linDenom (m + N + 1) : ℝ)⁻¹ ≤ r * r ^ m := by
      intro m
      have hge := linDenom_ge_pow_mul N (m + 1)
      have hadd : N + (m + 1) = m + N + 1 := by omega
      rw [hadd] at hge
      have hgeR : (2 * (2 * (N : ℝ) + 1)) ^ (m + 1) * (linDenom N : ℝ) ≤
          (linDenom (m + N + 1) : ℝ) := by
        exact_mod_cast hge
      have hmul_pos : 0 < (linDenom (m + N + 1) : ℝ) := by
        exact_mod_cast linDenom_pos (m + N + 1)
      have hbase_pos : 0 < (2 * (2 * (N : ℝ) + 1)) ^ (m + 1) := by positivity
      have hstep : (linDenom N : ℝ) * (linDenom (m + N + 1) : ℝ)⁻¹ ≤
          ((2 * (2 * (N : ℝ) + 1)) ^ (m + 1))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hmul_pos]
        calc (linDenom N : ℝ)
            = ((2 * (2 * (N : ℝ) + 1)) ^ (m + 1))⁻¹ *
                ((2 * (2 * (N : ℝ) + 1)) ^ (m + 1) * (linDenom N : ℝ)) := by
              field_simp
          _ ≤ ((2 * (2 * (N : ℝ) + 1)) ^ (m + 1))⁻¹ * (linDenom (m + N + 1) : ℝ) :=
              mul_le_mul_of_nonneg_left hgeR (by positivity)
      have hrpow : ((2 * (2 * (N : ℝ) + 1)) ^ (m + 1))⁻¹ = r * r ^ m := by
        rw [pow_succ', mul_inv, inv_pow]
      linarith
    have htsum_le : (linDenom N : ℝ) * ∑' m : ℕ, (linDenom (m + N + 1) : ℝ)⁻¹ ≤
        ∑' m : ℕ, r * r ^ m := by
      rw [← tsum_mul_left]
      exact (htail_summ.mul_left (linDenom N : ℝ)).tsum_le_tsum hterm_le hgeom_r
    have hgeom_val : ∑' m : ℕ, r * r ^ m = (4 * (N : ℝ) + 1)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt_one]
      have h1 : (0 : ℝ) < 2 * (2 * (N : ℝ) + 1) := by positivity
      have h2 : (0 : ℝ) < 4 * (N : ℝ) + 1 := by positivity
      have h1r : 1 - r = (4 * (N : ℝ) + 1) * (2 * (2 * (N : ℝ) + 1))⁻¹ := by
        simp only [r]
        field_simp
        ring
      rw [h1r, mul_inv, inv_inv]
      simp only [r]
      field_simp
    have hT_le : T ≤ (N : ℝ) * (4 * (N : ℝ) + 1)⁻¹ := by
      calc T = (N : ℝ) * ((linDenom N : ℝ) * ∑' m : ℕ, (linDenom (m + N + 1) : ℝ)⁻¹) := by ring
        _ ≤ (N : ℝ) * (4 * (N : ℝ) + 1)⁻¹ := by
            rw [← hgeom_val]
            exact mul_le_mul_of_nonneg_left htsum_le hN_posR.le
    have hfrac_lt : (N : ℝ) * (4 * (N : ℝ) + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    exact lt_of_le_of_lt hT_le hfrac_lt
  have hz_pos : 0 < z := Int.cast_pos.mp (hTz ▸ hT_pos)
  have hz_lt_one : z < 1 := by
    have : (z : ℝ) < (1 : ℤ) := by simpa [hTz] using hT_lt_one
    exact Int.cast_lt.mp this
  omega

#print axioms erdos_270.variants.linear

end Erdos270
