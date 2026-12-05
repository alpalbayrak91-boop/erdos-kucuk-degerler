import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Formal Proof of Erdos Problem 1026 (`Erdos1026.erdos_1026` & `upper_bound`)

Upstream target:
`google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/1026.lean`
(blob `7d72ace2436dd0f00c912ab98140a4eef1eb6704`).

What this file proves (universal, zero `sorry`, zero `native_decide`):
1. `Erdos1026.erdos_1026.variants.upper_bound`: `1 ∈ upperBounds admissibleConstants`
   via the `k × k` block-extremal construction `x(q*k + r) = M + (k*q + (k - 1 - r))`.
2. `Erdos1026.weighted_erdos_szekeres_general`: for every `n : ℕ` and every injective
   positive sequence `x : Fin n → ℝ`, there exists `S ∈ monotonicSubsequenceSums x`
   with `(∑ i, x i) / Real.sqrt n ≤ S`, proved via finite coordinate-grid square packing
   (`∑ (x i)^2 ≤ A * B`) and Cauchy–Schwarz (`(∑ x i)^2 ≤ n * ∑ (x i)^2`).
3. `Erdos1026.erdos_1026`: `IsGreatest admissibleConstants 1`.
4. `Erdos1026.erdos_1026.variants.weighted_erdos_szekeres`: the `n = k^2`, `∑ x_i = 1`
   corollary (`1 / k ≤ S`).
5. `Erdos1026.erdos_1026.variants.lower_bound`: `1 / Real.sqrt 2 ∈ admissibleConstants`
   (immediate corollary of `1 ∈ admissibleConstants`; note upstream PR #8293 already
   claims `lower_bound`, whereas `erdos_1026` and `upper_bound` have 0 open PRs).

What this file does NOT prove:
- `Erdos1026.erdos_1026.variants.hanani` (decomposition into `(√2 + o(1))√n` disjoint
  monotonic subsequences) is out of scope for this file.
-/

open Filter

namespace Erdos1026

def monotonicSubsequenceSums {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  {S | ∃ I : Finset (Fin n), (MonotoneOn x ↑I ∨ AntitoneOn x ↑I) ∧ (∑ i ∈ I, x i) = S}

def admissibleConstants : Set ℝ :=
  {c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → ℝ, Function.Injective x →
    (∀ i, 0 < x i) →
    ∃ S ∈ monotonicSubsequenceSums x, (c - ε) / Real.sqrt (n : ℝ) * (∑ i, x i) ≤ S}

private def blockPerm (k : ℕ) (i : Fin (k ^ 2)) : ℕ :=
  k * (i.val / k) + (k - 1 - i.val % k)

private lemma blockPerm_lt {k : ℕ} (hk : 0 < k) (i : Fin (k ^ 2)) :
    blockPerm k i < k ^ 2 := by
  have hi : i.val < k * k := by simpa [pow_two] using i.isLt
  have hq : i.val / k < k := (Nat.div_lt_iff_lt_mul hk).2 hi
  have hr : k - 1 - i.val % k < k := by omega
  unfold blockPerm
  calc
    k * (i.val / k) + (k - 1 - i.val % k)
        < k * (i.val / k) + k := Nat.add_lt_add_left hr _
    _ = k * (i.val / k + 1) := by ring
    _ ≤ k * k := Nat.mul_le_mul_left k hq
    _ = k ^ 2 := by ring

private lemma blockPerm_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (blockPerm k) := by
  intro i j hij
  unfold blockPerm at hij
  have hri : k - 1 - i.val % k < k := by omega
  have hrj : k - 1 - j.val % k < k := by omega
  have hdiv : i.val / k = j.val / k := by
    have h1 := congrArg (· / k) hij
    rw [Nat.mul_add_div hk, Nat.mul_add_div hk, Nat.div_eq_of_lt hri, Nat.div_eq_of_lt hrj] at h1
    omega
  have hmod : i.val % k = j.val % k := by
    have hri_lt : i.val % k < k := Nat.mod_lt _ hk
    have hrj_lt : j.val % k < k := Nat.mod_lt _ hk
    rw [hdiv] at hij
    omega
  apply Fin.ext
  have hdi := Nat.div_add_mod i.val k
  have hdj := Nat.div_add_mod j.val k
  rw [hdiv, hmod] at hdi
  omega

theorem erdos_1026.variants.upper_bound : 1 ∈ upperBounds admissibleConstants := by
  intro c hc
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (c - 1) / 2 with hε_def
  have hε : 0 < ε := by linarith
  have hev := hc ε hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  set k : ℕ := max N 1
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hk_ge_N : N ≤ k ^ 2 := by
    have h1 : N ≤ k := le_max_left N 1
    have h2 : k ≤ k * k := Nat.le_mul_self k
    simpa [pow_two] using le_trans h1 h2
  set M : ℝ := 2 * ((k : ℝ) ^ 2) / (c - 1) + 1 with hM_def
  have hM_pos : 0 < M := by
    have hnum : 0 ≤ 2 * ((k : ℝ) ^ 2) := by positivity
    have hden : 0 < c - 1 := by linarith
    have hdiv : 0 ≤ 2 * ((k : ℝ) ^ 2) / (c - 1) := div_nonneg hnum hden.le
    linarith
  let x : Fin (k ^ 2) → ℝ := fun i => M + (blockPerm k i : ℝ)
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h1 : (blockPerm k i : ℝ) = (blockPerm k j : ℝ) := by
      dsimp [x] at hij
      linarith
    exact blockPerm_injective hk_pos (Nat.cast_injective h1)
  have hx_pos : ∀ i, 0 < x i := by
    intro i
    dsimp [x]
    have : (0 : ℝ) ≤ (blockPerm k i : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨S, ⟨I, hI_mono, rfl⟩, hS_ge⟩ := hN (k ^ 2) hk_ge_N x hx_inj hx_pos
  have hI_card : I.card ≤ k := by
    rcases hI_mono with hInc | hDec
    · let f : Fin (k ^ 2) → Fin k := fun i => ⟨i.val / k, by
        have hi : i.val < k * k := by simpa [pow_two] using i.isLt
        exact (Nat.div_lt_iff_lt_mul hk_pos).2 hi⟩
      have hinj : Set.InjOn f ↑I := by
        intro i hi j hj hfij
        have hdiv : i.val / k = j.val / k := congrArg Fin.val hfij
        have hri : i.val % k < k := Nat.mod_lt _ hk_pos
        have hrj : j.val % k < k := Nat.mod_lt _ hk_pos
        have hdi := Nat.div_add_mod i.val k
        have hdj := Nat.div_add_mod j.val k
        rcases le_total i j with hij | hji
        · have hxle : M + (blockPerm k i : ℝ) ≤ M + (blockPerm k j : ℝ) := hInc hi hj hij
          have hble : blockPerm k i ≤ blockPerm k j := Nat.cast_le.1 (le_of_add_le_add_left hxle)
          unfold blockPerm at hble
          rw [hdiv] at hble hdi
          have hval_le : i.val ≤ j.val := hij
          have hmod_eq : i.val % k = j.val % k := by omega
          apply Fin.ext
          omega
        · have hxle : M + (blockPerm k j : ℝ) ≤ M + (blockPerm k i : ℝ) := hInc hj hi hji
          have hble : blockPerm k j ≤ blockPerm k i := Nat.cast_le.1 (le_of_add_le_add_left hxle)
          unfold blockPerm at hble
          rw [hdiv] at hble hdi
          have hval_le : j.val ≤ i.val := hji
          have hmod_eq : i.val % k = j.val % k := by omega
          apply Fin.ext
          omega
      calc
        I.card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
        _ = k := by simp
    · let g : Fin (k ^ 2) → Fin k := fun i => ⟨i.val % k, Nat.mod_lt _ hk_pos⟩
      have hinj : Set.InjOn g ↑I := by
        intro i hi j hj hgij
        have hmod : i.val % k = j.val % k := congrArg Fin.val hgij
        have hri : k - 1 - i.val % k < k := by omega
        have hrj : k - 1 - j.val % k < k := by omega
        have hdi := Nat.div_add_mod i.val k
        have hdj := Nat.div_add_mod j.val k
        rcases le_total i j with hij | hji
        · have hxge : M + (blockPerm k j : ℝ) ≤ M + (blockPerm k i : ℝ) := hDec hi hj hij
          have hble : blockPerm k j ≤ blockPerm k i := Nat.cast_le.1 (le_of_add_le_add_left hxge)
          unfold blockPerm at hble
          have hdiv_le : i.val / k ≤ j.val / k := Nat.div_le_div_right hij
          have hdiv_eq : i.val / k = j.val / k := by
            by_contra hne
            have hlt_div : i.val / k + 1 ≤ j.val / k := by omega
            have h1 : k * (i.val / k) + (k - 1 - i.val % k) < k * (i.val / k + 1) := by
              have : k * (i.val / k + 1) = k * (i.val / k) + k := by ring
              omega
            have h2 : k * (i.val / k + 1) ≤ k * (j.val / k) := Nat.mul_le_mul_left k hlt_div
            omega
          apply Fin.ext
          rw [hdiv_eq, hmod] at hdi
          omega
        · have hxge : M + (blockPerm k i : ℝ) ≤ M + (blockPerm k j : ℝ) := hDec hj hi hji
          have hble : blockPerm k i ≤ blockPerm k j := Nat.cast_le.1 (le_of_add_le_add_left hxge)
          unfold blockPerm at hble
          have hdiv_le : j.val / k ≤ i.val / k := Nat.div_le_div_right hji
          have hdiv_eq : i.val / k = j.val / k := by
            by_contra hne
            have hlt_div : j.val / k + 1 ≤ i.val / k := by omega
            have h1 : k * (j.val / k) + (k - 1 - j.val % k) < k * (j.val / k + 1) := by
              have : k * (j.val / k + 1) = k * (j.val / k) + k := by ring
              omega
            have h2 : k * (j.val / k + 1) ≤ k * (i.val / k) := Nat.mul_le_mul_left k hlt_div
            omega
          apply Fin.ext
          rw [hdiv_eq, hmod] at hdi
          omega
      calc
        I.card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
        _ = k := by simp
  have hsum_I_le : (∑ i ∈ I, x i) ≤ (k : ℝ) * (M + (k : ℝ) ^ 2) := by
    have h1 : ∀ i ∈ I, x i ≤ M + (k : ℝ) ^ 2 := by
      intro i _
      dsimp [x]
      have hlt_bp : (blockPerm k i : ℝ) ≤ ((k ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.2 (le_of_lt (blockPerm_lt hk_pos i))
      push_cast at hlt_bp
      linarith
    calc
      (∑ i ∈ I, x i) ≤ ∑ _i ∈ I, (M + (k : ℝ) ^ 2) := Finset.sum_le_sum h1
      _ = (I.card : ℝ) * (M + (k : ℝ) ^ 2) := by simp; ring
      _ ≤ (k : ℝ) * (M + (k : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_right (Nat.cast_le.2 hI_card)
        positivity
  have hsum_all_ge : ((k : ℝ) ^ 2) * M ≤ ∑ i : Fin (k ^ 2), x i := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (k ^ 2))), M ≤ x i := by
      intro i _
      dsimp [x]
      have : (0 : ℝ) ≤ (blockPerm k i : ℝ) := Nat.cast_nonneg _
      linarith
    calc
      ((k : ℝ) ^ 2) * M = ∑ _i : Fin (k ^ 2), M := by simp
      _ ≤ ∑ i : Fin (k ^ 2), x i := Finset.sum_le_sum h1
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg k)
  rw [hsqrt] at hS_ge
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
  have hcε_pos : 0 < c - ε := by linarith
  have hlb : (c - ε) * (k : ℝ) * M ≤ (c - ε) / (k : ℝ) * (∑ i : Fin (k ^ 2), x i) := by
    have hdiv_nonneg : 0 ≤ (c - ε) / (k : ℝ) := div_nonneg hcε_pos.le hk_real_pos.le
    calc
      (c - ε) * (k : ℝ) * M = (c - ε) / (k : ℝ) * (((k : ℝ) ^ 2) * M) := by
        field_simp [hk_real_pos.ne']
      _ ≤ (c - ε) / (k : ℝ) * (∑ i : Fin (k ^ 2), x i) :=
        mul_le_mul_of_nonneg_left hsum_all_ge hdiv_nonneg
  have hcomb : (c - ε) * (k : ℝ) * M ≤ (k : ℝ) * (M + (k : ℝ) ^ 2) :=
    le_trans hlb (le_trans hS_ge hsum_I_le)
  have hcomb' : (c - ε) * M ≤ M + (k : ℝ) ^ 2 := by
    nlinarith
  have hcancel : ((c - 1) / 2) * M = (k : ℝ) ^ 2 + (c - 1) / 2 := by
    rw [hM_def]
    have hne : c - 1 ≠ 0 := by linarith
    field_simp [hne]
  have hsub : (c - ε) * M - M = ((c - 1) / 2) * M := by
    rw [hε_def]
    ring
  linarith

private lemma sum_interval_sub {m : ℕ} (u : Fin (m + 1) → ℝ) :
    ∀ (p q : ℕ) (hp : p ≤ q) (hq : q ≤ m),
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => p ≤ i.val ∧ i.val < q),
        (u i.succ - u i.castSucc)) =
      u ⟨q, Nat.lt_succ_of_le hq⟩ - u ⟨p, Nat.lt_succ_of_le (le_trans hp hq)⟩ := by
  intro p q hp hq
  induction q with
  | zero =>
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero hp
    subst hp0
    simp
  | succ q ih =>
    by_cases h : p ≤ q
    · have hq' : q ≤ m := Nat.le_of_succ_le hq
      have hsplit :
          Finset.univ.filter (fun i : Fin m => p ≤ i.val ∧ i.val < q + 1) =
          insert ⟨q, hq⟩ (Finset.univ.filter (fun i : Fin m => p ≤ i.val ∧ i.val < q)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨q, hq⟩ : Fin m) ∉
          Finset.univ.filter (fun i : Fin m => p ≤ i.val ∧ i.val < q) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, ih h hq']
      simp [Fin.succ, Fin.castSucc]
    · have hpq : p = q + 1 := by omega
      subst hpq
      have hempty : Finset.univ.filter (fun i : Fin m => q + 1 ≤ i.val ∧ i.val < q + 1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hempty]
      simp

private lemma sum_grid_interval {m : ℕ} (u : Fin (m + 1) → ℝ) (hu : StrictMono u)
    {p q : Fin (m + 1)} (hpq : p ≤ q) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => u p ≤ u i.castSucc ∧ u i.succ ≤ u q),
      (u i.succ - u i.castSucc)) = u q - u p := by
  have hfilt :
      Finset.univ.filter (fun i : Fin m => u p ≤ u i.castSucc ∧ u i.succ ≤ u q) =
      Finset.univ.filter (fun i : Fin m => p.val ≤ i.val ∧ i.val < q.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hu.le_iff_le, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hfilt]
  exact sum_interval_sub u p.val q.val hpq (Nat.le_of_lt_succ q.isLt)

private lemma sum_grid_total {m : ℕ} (u : Fin (m + 1) → ℝ) :
    (∑ i : Fin m, (u i.succ - u i.castSucc)) = u ⟨m, Nat.lt_succ_self m⟩ - u ⟨0, Nat.zero_lt_succ m⟩ := by
  have hfilt : Finset.univ.filter (fun i : Fin m => 0 ≤ i.val ∧ i.val < m) = Finset.univ := by
    ext i
    simp
  rw [← hfilt]
  exact sum_interval_sub u 0 m (Nat.zero_le m) (le_refl m)

private lemma disjoint_squares_area_le {n : ℕ} (a b x : Fin n → ℝ) (A B : ℝ)
    (hx : ∀ i, 0 < x i)
    (ha_lo : ∀ i, x i ≤ a i) (ha_hi : ∀ i, a i ≤ A)
    (hb_lo : ∀ i, x i ≤ b i) (hb_hi : ∀ i, b i ≤ B)
    (hA : 0 < A) (hB : 0 < B)
    (hdisj : ∀ i j : Fin n, i ≠ j →
      a i ≤ a j - x j ∨ a j ≤ a i - x i ∨ b i ≤ b j - x j ∨ b j ≤ b i - x i) :
    (∑ i : Fin n, (x i) ^ 2) ≤ A * B := by
  let Sx : Finset ℝ := {0, A} ∪ (Finset.univ.image (fun i : Fin n => a i - x i)) ∪ (Finset.univ.image a)
  let Sy : Finset ℝ := {0, B} ∪ (Finset.univ.image (fun i : Fin n => b i - x i)) ∪ (Finset.univ.image b)
  have hSx_card_ge : 2 ≤ Sx.card := by
    have h0 : (0 : ℝ) ∈ Sx := by simp [Sx]
    have hA_mem : A ∈ Sx := by simp [Sx]
    have hsub : ({0, A} : Finset ℝ) ⊆ Sx := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpair : ({0, A} : Finset ℝ).card = 2 := Finset.card_pair hA.ne
    linarith [Finset.card_le_card hsub]
  have hSy_card_ge : 2 ≤ Sy.card := by
    have h0 : (0 : ℝ) ∈ Sy := by simp [Sy]
    have hB_mem : B ∈ Sy := by simp [Sy]
    have hsub : ({0, B} : Finset ℝ) ⊆ Sy := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpair : ({0, B} : Finset ℝ).card = 2 := Finset.card_pair hB.ne
    linarith [Finset.card_le_card hsub]
  obtain ⟨mx, hmx⟩ : ∃ m, Sx.card = m + 1 := ⟨Sx.card - 1, by omega⟩
  obtain ⟨my, hmy⟩ : ∃ m, Sy.card = m + 1 := ⟨Sy.card - 1, by omega⟩
  let u : Fin (mx + 1) → ℝ := fun p => Sx.orderEmbOfFin hmx p
  let v : Fin (my + 1) → ℝ := fun q => Sy.orderEmbOfFin hmy q
  have hu_mono : StrictMono u := (Sx.orderEmbOfFin hmx).strictMono
  have hv_mono : StrictMono v := (Sy.orderEmbOfFin hmy).strictMono
  have hu_mem : ∀ z ∈ Sx, ∃ p : Fin (mx + 1), u p = z := by
    intro z hz
    have : z ∈ Set.range (Sx.orderEmbOfFin hmx) := by
      rw [Finset.range_orderEmbOfFin]
      exact hz
    exact this
  have hv_mem : ∀ z ∈ Sy, ∃ q : Fin (my + 1), v q = z := by
    intro z hz
    have : z ∈ Set.range (Sy.orderEmbOfFin hmy) := by
      rw [Finset.range_orderEmbOfFin]
      exact hz
    exact this
  have hSx_bounds : ∀ z ∈ Sx, 0 ≤ z ∧ z ≤ A := by
    intro z hz
    simp only [Sx, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hz
    rcases hz with ((hz0 | hzA) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rw [hz0]; exact ⟨le_refl 0, hA.le⟩
    · rw [hzA]; exact ⟨hA.le, le_refl A⟩
    · exact ⟨by linarith [ha_lo i], by linarith [ha_hi i, hx i]⟩
    · exact ⟨by linarith [ha_lo i, hx i], ha_hi i⟩
  have hSy_bounds : ∀ z ∈ Sy, 0 ≤ z ∧ z ≤ B := by
    intro z hz
    simp only [Sy, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hz
    rcases hz with ((hz0 | hzB) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rw [hz0]; exact ⟨le_refl 0, hB.le⟩
    · rw [hzB]; exact ⟨hB.le, le_refl B⟩
    · exact ⟨by linarith [hb_lo i], by linarith [hb_hi i, hx i]⟩
    · exact ⟨by linarith [hb_lo i, hx i], hb_hi i⟩
  have hu0 : u ⟨0, Nat.zero_lt_succ mx⟩ = 0 := by
    have h0_mem : (0 : ℝ) ∈ Sx := by simp [Sx]
    obtain ⟨p0, hp0⟩ := hu_mem 0 h0_mem
    have hle : u ⟨0, Nat.zero_lt_succ mx⟩ ≤ u p0 := hu_mono.monotone (Nat.zero_le _)
    have hge : 0 ≤ u ⟨0, Nat.zero_lt_succ mx⟩ :=
      (hSx_bounds _ (Finset.orderEmbOfFin_mem Sx hmx _)).1
    linarith
  have hum : u ⟨mx, Nat.lt_succ_self mx⟩ = A := by
    have hA_mem : A ∈ Sx := by simp [Sx]
    obtain ⟨pA, hpA⟩ := hu_mem A hA_mem
    have hge : u pA ≤ u ⟨mx, Nat.lt_succ_self mx⟩ :=
      hu_mono.monotone (Nat.le_of_lt_succ pA.isLt)
    have hle : u ⟨mx, Nat.lt_succ_self mx⟩ ≤ A :=
      (hSx_bounds _ (Finset.orderEmbOfFin_mem Sx hmx _)).2
    linarith
  have hv0 : v ⟨0, Nat.zero_lt_succ my⟩ = 0 := by
    have h0_mem : (0 : ℝ) ∈ Sy := by simp [Sy]
    obtain ⟨q0, hq0⟩ := hv_mem 0 h0_mem
    have hle : v ⟨0, Nat.zero_lt_succ my⟩ ≤ v q0 := hv_mono.monotone (Nat.zero_le _)
    have hge : 0 ≤ v ⟨0, Nat.zero_lt_succ my⟩ :=
      (hSy_bounds _ (Finset.orderEmbOfFin_mem Sy hmy _)).1
    linarith
  have hvm : v ⟨my, Nat.lt_succ_self my⟩ = B := by
    have hB_mem : B ∈ Sy := by simp [Sy]
    obtain ⟨qB, hqB⟩ := hv_mem B hB_mem
    have hge : v qB ≤ v ⟨my, Nat.lt_succ_self my⟩ :=
      hv_mono.monotone (Nat.le_of_lt_succ qB.isLt)
    have hle : v ⟨my, Nat.lt_succ_self my⟩ ≤ B :=
      (hSy_bounds _ (Finset.orderEmbOfFin_mem Sy hmy _)).2
    linarith
  let Ix : Fin n → Finset (Fin mx) := fun t =>
    Finset.univ.filter (fun i : Fin mx => a t - x t ≤ u i.castSucc ∧ u i.succ ≤ a t)
  let Iy : Fin n → Finset (Fin my) := fun t =>
    Finset.univ.filter (fun j : Fin my => b t - x t ≤ v j.castSucc ∧ v j.succ ≤ b t)
  let C : Fin n → Finset (Fin mx × Fin my) := fun t => Ix t ×ˢ Iy t
  let cellArea : Fin mx × Fin my → ℝ := fun p =>
    (u p.1.succ - u p.1.castSucc) * (v p.2.succ - v p.2.castSucc)
  have hcell_nonneg : ∀ p : Fin mx × Fin my, 0 ≤ cellArea p := by
    intro p
    have h1 : 0 < u p.1.succ - u p.1.castSucc :=
      sub_pos.2 (hu_mono (@Fin.castSucc_lt_succ mx p.1))
    have h2 : 0 < v p.2.succ - v p.2.castSucc :=
      sub_pos.2 (hv_mono (@Fin.castSucc_lt_succ my p.2))
    exact mul_nonneg h1.le h2.le
  have hC_area : ∀ t : Fin n, (x t) ^ 2 = ∑ p ∈ C t, cellArea p := by
    intro t
    have h1 : a t - x t ∈ Sx := by simp [Sx]
    have h2 : a t ∈ Sx := by simp [Sx]
    have h3 : b t - x t ∈ Sy := by simp [Sy]
    have h4 : b t ∈ Sy := by simp [Sy]
    obtain ⟨p1, hp1⟩ := hu_mem _ h1
    obtain ⟨p2, hp2⟩ := hu_mem _ h2
    obtain ⟨q1, hq1⟩ := hv_mem _ h3
    obtain ⟨q2, hq2⟩ := hv_mem _ h4
    have hp12 : p1 ≤ p2 := hu_mono.le_iff_le.1 (by rw [hp1, hp2]; linarith [hx t])
    have hq12 : q1 ≤ q2 := hv_mono.le_iff_le.1 (by rw [hq1, hq2]; linarith [hx t])
    have hsum_x : (∑ i ∈ Ix t, (u i.succ - u i.castSucc)) = x t := by
      have := sum_grid_interval u hu_mono hp12
      rw [hp1, hp2] at this
      simpa [Ix, sub_sub_cancel] using this
    have hsum_y : (∑ j ∈ Iy t, (v j.succ - v j.castSucc)) = x t := by
      have := sum_grid_interval v hv_mono hq12
      rw [hq1, hq2] at this
      simpa [Iy, sub_sub_cancel] using this
    calc
      (x t) ^ 2 = x t * x t := by ring
      _ = (∑ i ∈ Ix t, (u i.succ - u i.castSucc)) * (∑ j ∈ Iy t, (v j.succ - v j.castSucc)) := by
        rw [hsum_x, hsum_y]
      _ = ∑ p ∈ C t, cellArea p := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
  have hC_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) C := by
    intro t₁ _ t₂ _ hne
    change Disjoint (C t₁) (C t₂)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [C, Ix, Iy, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    have hu_lt : u p.1.castSucc < u p.1.succ := hu_mono (@Fin.castSucc_lt_succ mx p.1)
    have hv_lt : v p.2.castSucc < v p.2.succ := hv_mono (@Fin.castSucc_lt_succ my p.2)
    rcases hdisj t₁ t₂ hne with h | h | h | h <;> linarith
  calc
    (∑ t : Fin n, (x t) ^ 2) = ∑ t ∈ Finset.univ, ∑ p ∈ C t, cellArea p := by
      refine Finset.sum_congr rfl fun t _ => hC_area t
    _ = ∑ p ∈ Finset.univ.biUnion C, cellArea p :=
      (Finset.sum_biUnion hC_disj).symm
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin mx × Fin my)), cellArea p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hcell_nonneg p)
    _ = (∑ i : Fin mx, (u i.succ - u i.castSucc)) * (∑ j : Fin my, (v j.succ - v j.castSucc)) := by
      rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    _ = (A - 0) * (B - 0) := by
      rw [sum_grid_total u, sum_grid_total v, hu0, hum, hv0, hvm]
    _ = A * B := by ring

private lemma sq_sum_le_card_mul_sum_sq_fin {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * (∑ i : Fin n, (x i) ^ 2) := by
  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      2 * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2) := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, (x i - x j) ^ 2) =
        (n : ℝ) * (x i) ^ 2 - (2 * x i) * (∑ j : Fin n, x j) + ∑ j : Fin n, (x j) ^ 2 := by
      intro i
      have : ∀ j : Fin n, (x i - x j) ^ 2 = (x i) ^ 2 - (2 * x i) * x j + (x j) ^ 2 := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

theorem weighted_erdos_szekeres_general {n : ℕ} (x : Fin n → ℝ)
    (hx_inj : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    ∃ S ∈ monotonicSubsequenceSums x, (∑ i, x i) / Real.sqrt (n : ℝ) ≤ S := by
  classical
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ⟨∅, Or.inl (fun _ h => by simp at h), by simp⟩, ?_⟩
    simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let incEnd : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.powerset.filter (fun I => i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ MonotoneOn x ↑I)
  let decEnd : Fin n → Finset (Finset (Fin n)) := fun i =>
    Finset.univ.powerset.filter (fun I => i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ AntitoneOn x ↑I)
  have hinc_mem_single : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ incEnd i := by
    intro i
    simp [incEnd, MonotoneOn]
  have hdec_mem_single : ∀ i : Fin n, ({i} : Finset (Fin n)) ∈ decEnd i := by
    intro i
    simp [decEnd, AntitoneOn]
  have hinc_ne : ∀ i : Fin n, (incEnd i).Nonempty := fun i => ⟨{i}, hinc_mem_single i⟩
  have hdec_ne : ∀ i : Fin n, (decEnd i).Nonempty := fun i => ⟨{i}, hdec_mem_single i⟩
  let a : Fin n → ℝ := fun i => (incEnd i).sup' (hinc_ne i) (fun I => ∑ j ∈ I, x j)
  let b : Fin n → ℝ := fun i => (decEnd i).sup' (hdec_ne i) (fun I => ∑ j ∈ I, x j)
  have ha_lo : ∀ i : Fin n, x i ≤ a i := by
    intro i
    have hle := Finset.le_sup' (f := fun I : Finset (Fin n) => ∑ j ∈ I, x j) (hinc_mem_single i)
    rw [Finset.sum_singleton] at hle
    exact hle
  have hb_lo : ∀ i : Fin n, x i ≤ b i := by
    intro i
    have hle := Finset.le_sup' (f := fun I : Finset (Fin n) => ∑ j ∈ I, x j) (hdec_mem_single i)
    rw [Finset.sum_singleton] at hle
    exact hle
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
  let A : ℝ := Finset.univ.sup' hne_univ a
  let B : ℝ := Finset.univ.sup' hne_univ b
  have ha_hi : ∀ i : Fin n, a i ≤ A := fun i => Finset.le_sup' a (Finset.mem_univ i)
  have hb_hi : ∀ i : Fin n, b i ≤ B := fun i => Finset.le_sup' b (Finset.mem_univ i)
  have hA_pos : 0 < A := lt_of_lt_of_le (hx_pos ⟨0, hn_pos⟩) (le_trans (ha_lo _) (ha_hi _))
  have hB_pos : 0 < B := lt_of_lt_of_le (hx_pos ⟨0, hn_pos⟩) (le_trans (hb_lo _) (hb_hi _))
  have hstep_inc : ∀ i j : Fin n, i < j → x i < x j → a i + x j ≤ a j := by
    intro i j hij hxij
    obtain ⟨I, hI_mem, hI_eq⟩ := Finset.exists_mem_eq_sup' (hinc_ne i) (fun I => ∑ u ∈ I, x u)
    have hI_prop := (Finset.mem_filter.1 hI_mem).2
    have hj_notmem : j ∉ I := by
      intro hj
      exact not_lt_of_ge (hI_prop.2.1 j hj) hij
    have hIns_mem : insert j I ∈ incEnd j := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.mem_insert_self j I, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with hu_eq | huI
        · rw [hu_eq]
        · exact le_of_lt (lt_of_le_of_lt (hI_prop.2.1 u huI) hij)
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with hu_eq | huI <;> rcases hv with hv_eq | hvI
        · rw [hu_eq, hv_eq]
        · exfalso
          rw [hu_eq] at huv
          exact not_lt_of_ge huv (lt_of_le_of_lt (hI_prop.2.1 v hvI) hij)
        · rw [hv_eq]
          have hxu : x u ≤ x i := hI_prop.2.2 huI hI_prop.1 (hI_prop.2.1 u huI)
          exact le_of_lt (lt_of_le_of_lt hxu hxij)
        · exact hI_prop.2.2 huI hvI huv
    have hle := Finset.le_sup' (f := fun J : Finset (Fin n) => ∑ u ∈ J, x u) hIns_mem
    rw [Finset.sum_insert hj_notmem] at hle
    change a i + x j ≤ a j
    dsimp [a]
    linarith [hI_eq]
  have hstep_dec : ∀ i j : Fin n, i < j → x j < x i → b i + x j ≤ b j := by
    intro i j hij hxji
    obtain ⟨I, hI_mem, hI_eq⟩ := Finset.exists_mem_eq_sup' (hdec_ne i) (fun I => ∑ u ∈ I, x u)
    have hI_prop := (Finset.mem_filter.1 hI_mem).2
    have hj_notmem : j ∉ I := by
      intro hj
      exact not_lt_of_ge (hI_prop.2.1 j hj) hij
    have hIns_mem : insert j I ∈ decEnd j := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Finset.mem_insert_self j I, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with hu_eq | huI
        · rw [hu_eq]
        · exact le_of_lt (lt_of_le_of_lt (hI_prop.2.1 u huI) hij)
      · intro u hu v hv huv
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
        rcases hu with hu_eq | huI <;> rcases hv with hv_eq | hvI
        · rw [hu_eq, hv_eq]
        · exfalso
          rw [hu_eq] at huv
          exact not_lt_of_ge huv (lt_of_le_of_lt (hI_prop.2.1 v hvI) hij)
        · rw [hv_eq]
          have hxu : x i ≤ x u := hI_prop.2.2 huI hI_prop.1 (hI_prop.2.1 u huI)
          exact le_of_lt (lt_of_lt_of_le hxji hxu)
        · exact hI_prop.2.2 huI hvI huv
    have hle := Finset.le_sup' (f := fun J : Finset (Fin n) => ∑ u ∈ J, x u) hIns_mem
    rw [Finset.sum_insert hj_notmem] at hle
    change b i + x j ≤ b j
    dsimp [b]
    linarith [hI_eq]
  have hdisj : ∀ i j : Fin n, i ≠ j →
      a i ≤ a j - x j ∨ a j ≤ a i - x i ∨ b i ≤ b j - x j ∨ b j ≤ b i - x i := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · rcases lt_or_gt_of_ne (fun h => hne (hx_inj h)) with hxij | hxji
      · exact Or.inl (by linarith [hstep_inc i j hij hxij])
      · exact Or.inr (Or.inr (Or.inl (by linarith [hstep_dec i j hij hxji])))
    · rcases lt_or_gt_of_ne (fun h => hne (hx_inj h)) with hxij | hxji
      · exact Or.inr (Or.inr (Or.inr (by linarith [hstep_dec j i hji hxij])))
      · exact Or.inr (Or.inl (by linarith [hstep_inc j i hji hxji]))
  have hpack : (∑ i : Fin n, (x i) ^ 2) ≤ A * B :=
    disjoint_squares_area_le a b x A B hx_pos ha_lo ha_hi hb_lo hb_hi hA_pos hB_pos hdisj
  set M : ℝ := max A B
  have hM_pos : 0 < M := lt_of_lt_of_le hA_pos (le_max_left A B)
  have hAB_le : A * B ≤ M ^ 2 := by
    have h1 : A ≤ M := le_max_left A B
    have h2 : B ≤ M := le_max_right A B
    nlinarith
  have hcs := sq_sum_le_card_mul_sum_sq_fin x
  have hsq : (∑ i : Fin n, x i) ^ 2 ≤ (Real.sqrt (n : ℝ) * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    calc
      (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * (∑ i : Fin n, (x i) ^ 2) := hcs
      _ ≤ (n : ℝ) * (A * B) := mul_le_mul_of_nonneg_left hpack hn_nonneg
      _ ≤ (n : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_left hAB_le hn_nonneg
  have hsum_le : (∑ i : Fin n, x i) ≤ Real.sqrt (n : ℝ) * M := by
    have h1 : 0 ≤ Real.sqrt (n : ℝ) * M := mul_nonneg (Real.sqrt_nonneg _) hM_pos.le
    nlinarith
  have hdiv_le : (∑ i : Fin n, x i) / Real.sqrt (n : ℝ) ≤ M := by
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn_pos)
    exact (div_le_iff₀ hsq_pos).2 (by linarith)
  have hM_mem : M ∈ monotonicSubsequenceSums x := by
    rcases le_total A B with hAB | hBA
    · have hMB : M = B := max_eq_right hAB
      rw [hMB]
      obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' hne_univ b
      obtain ⟨I, hI_mem, hI_eq⟩ := Finset.exists_mem_eq_sup' (hdec_ne i) (fun J => ∑ u ∈ J, x u)
      refine ⟨I, Or.inr (Finset.mem_filter.1 hI_mem).2.2.2, ?_⟩
      change (∑ u ∈ I, x u) = B
      dsimp [B]
      rw [hi_eq]
      exact hI_eq.symm
    · have hMA : M = A := max_eq_left hBA
      rw [hMA]
      obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' hne_univ a
      obtain ⟨I, hI_mem, hI_eq⟩ := Finset.exists_mem_eq_sup' (hinc_ne i) (fun J => ∑ u ∈ J, x u)
      refine ⟨I, Or.inl (Finset.mem_filter.1 hI_mem).2.2.2, ?_⟩
      change (∑ u ∈ I, x u) = A
      dsimp [A]
      rw [hi_eq]
      exact hI_eq.symm
  exact ⟨M, hM_mem, hdiv_le⟩

theorem one_mem_admissibleConstants : (1 : ℝ) ∈ admissibleConstants := by
  intro ε hε
  refine Filter.Eventually.of_forall fun n x hx_inj hx_pos => ?_
  obtain ⟨S, hS_mem, hS_ge⟩ := weighted_erdos_szekeres_general x hx_inj hx_pos
  refine ⟨S, hS_mem, ?_⟩
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i :=
    Finset.sum_nonneg fun i _ => (hx_pos i).le
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have h1 : (1 - ε) / Real.sqrt (n : ℝ) * (∑ i : Fin n, x i) ≤
      1 / Real.sqrt (n : ℝ) * (∑ i : Fin n, x i) := by
    apply mul_le_mul_of_nonneg_right _ hsum_nonneg
    exact div_le_div_of_nonneg_right (by linarith) hsqrt_nonneg
  have h2 : 1 / Real.sqrt (n : ℝ) * (∑ i : Fin n, x i) = (∑ i : Fin n, x i) / Real.sqrt (n : ℝ) := by
    ring
  linarith

theorem erdos_1026 : IsGreatest admissibleConstants 1 :=
  ⟨one_mem_admissibleConstants, erdos_1026.variants.upper_bound⟩

theorem erdos_1026.variants.weighted_erdos_szekeres (k : ℕ) (_hk : 0 < k) (x : Fin (k ^ 2) → ℝ)
    (hx : Function.Injective x) (hx' : ∀ i, 0 < x i) (hsum : (∑ i, x i) = 1) :
    ∃ S ∈ monotonicSubsequenceSums x, 1 / (k : ℝ) ≤ S := by
  obtain ⟨S, hS_mem, hS_ge⟩ := weighted_erdos_szekeres_general x hx hx'
  refine ⟨S, hS_mem, ?_⟩
  rw [hsum] at hS_ge
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg k)
  rw [hsqrt] at hS_ge
  exact hS_ge

theorem erdos_1026.variants.lower_bound : 1 / Real.sqrt 2 ∈ admissibleConstants := by
  intro ε hε
  refine Filter.Eventually.of_forall fun n x hx_inj hx_pos => ?_
  obtain ⟨S, hS_mem, hS_ge⟩ := weighted_erdos_szekeres_general x hx_inj hx_pos
  refine ⟨S, hS_mem, ?_⟩
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, x i :=
    Finset.sum_nonneg fun i _ => (hx_pos i).le
  have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hle1 : 1 / Real.sqrt 2 ≤ (1 : ℝ) := by
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_one (by linarith)).2 h2
  have h1 : (1 / Real.sqrt 2 - ε) / Real.sqrt (n : ℝ) * (∑ i : Fin n, x i) ≤
      1 / Real.sqrt (n : ℝ) * (∑ i : Fin n, x i) := by
    apply mul_le_mul_of_nonneg_right _ hsum_nonneg
    exact div_le_div_of_nonneg_right (by linarith) hsqrt_nonneg
  have h2 : 1 / Real.sqrt (n : ℝ) * (∑ i : Fin n, x i) = (∑ i : Fin n, x i) / Real.sqrt (n : ℝ) := by
    ring
  linarith

#print axioms erdos_1026
#print axioms erdos_1026.variants.upper_bound
#print axioms erdos_1026.variants.weighted_erdos_szekeres
#print axioms erdos_1026.variants.lower_bound

end Erdos1026
