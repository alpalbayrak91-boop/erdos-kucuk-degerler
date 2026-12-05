import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

/-!
# Ben Green's Open Problem 61 (Erdos-Newman 1977): Non-Asymptotic Divisor Lower Bound

References:
- Ben Green's Open Problem 61:
  https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#section.8
- Upstream FormalConjectures file (zero open PRs as of 2026-12-05):
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/61.lean
- Original lower bound: P. Erdos and D. J. Newman, "Bases for sets of integers",
  Journal of Number Theory 9 (1977), 420-425.

This standalone Lean 4 + Mathlib module proves seven universal, non-asymptotic theorems for any
finite set `A : Finset ℕ` whose sumset `A + A` contains the first `n` nonzero squares
`(Finset.Icc 1 n).image (· ^ 2)`:
1. `green_61_elementary_quad_lower`: `2 * n ≤ A.card * (A.card + 1)`.
2. `green_61_card_ge_two`: for `n ≥ 1`, `2 ≤ A.card`.
3. `two_mul_card_sq_diff_le_divisors`: for every `d ≥ 1`, twice the number of pairs
   `(x, y) ∈ [1, n]^2` with `x^2 + d = y^2` is at most `d.divisors.card`.
4. `green_61_erdos_newman_divisor_bound`: the exact Erdos-Newman cherry/divisor inequality
   `2 * n ^ 2 ≤ A.card ^ 2 * (A.card - 1) * maxDivisorsSq n + 2 * A.card * n`.
5. `green_61_erdos_newman_dichotomy`: `n ≤ 2 * A.card ∨ n ^ 2 ≤ A.card ^ 3 * maxDivisorsSq n`
   (which implies `|A| ≥ n^(2/3 - o(1))` via the standard divisor bound).
6. `green_61_upper_trivial`: `∃ A, squares ⊆ A + A ∧ A.card ≤ n + 1`.
7. `green_61_upper_improved`: for `n ≥ 4`, `∃ A, squares ⊆ A + A ∧ A.card ≤ n`.
-/

open scoped Pointwise

namespace Green61

/-- Maximum number of positive divisors of any integer `d` with `1 ≤ d ≤ n^2`. -/
def maxDivisorsSq (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n ^ 2)).sup (fun d => d.divisors.card)

lemma one_le_maxDivisorsSq (n : ℕ) (hn : 1 ≤ n) : 1 ≤ maxDivisorsSq n := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (n ^ 2) := by
    rw [Finset.mem_Icc]
    exact ⟨le_rfl, by nlinarith⟩
  have hsup := Finset.le_sup (f := fun d : ℕ => d.divisors.card) h1
  simpa [maxDivisorsSq] using hsup

/-- Elementary Cauchy-Schwarz over `ℕ` via `0 ≤ ∑ a, ∑ b, (f a - f b)^2` in `ℤ`. -/
lemma sq_sum_le_card_mul_sum_sq_nat {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, f a) ^ 2 ≤ s.card * ∑ a ∈ s, (f a) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ a ∈ s, ∑ b ∈ s, ((f a : ℤ) - (f b : ℤ)) ^ 2 := by
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp : (∑ a ∈ s, ∑ b ∈ s, ((f a : ℤ) - (f b : ℤ)) ^ 2) =
      2 * ((s.card : ℤ) * (∑ a ∈ s, (f a : ℤ) ^ 2) - (∑ a ∈ s, (f a : ℤ)) ^ 2) := by
    have h1 : ∀ a ∈ s, (∑ b ∈ s, ((f a : ℤ) - (f b : ℤ)) ^ 2) =
        (s.card : ℤ) * (f a : ℤ) ^ 2 - 2 * (f a : ℤ) * (∑ b ∈ s, (f b : ℤ)) +
          ∑ b ∈ s, (f b : ℤ) ^ 2 := by
      intro a _
      have hsub : ∀ b ∈ s, ((f a : ℤ) - (f b : ℤ)) ^ 2 =
          (f a : ℤ) ^ 2 - 2 * (f a : ℤ) * (f b : ℤ) + (f b : ℤ) ^ 2 := fun b _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : (∑ a ∈ s, 2 * (f a : ℤ) * ∑ b ∈ s, (f b : ℤ)) =
        2 * (∑ a ∈ s, (f a : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  have hZ : (∑ a ∈ s, (f a : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ a ∈ s, (f a : ℤ) ^ 2 := by linarith
  have hZ' : (((∑ a ∈ s, f a) ^ 2 : ℕ) : ℤ) ≤ ((s.card * ∑ a ∈ s, (f a) ^ 2 : ℕ) : ℤ) := by
    push_cast
    exact hZ
  exact Int.ofNat_le.mp hZ'

/-- The first `n` nonzero squares have cardinality `n`. -/
theorem card_image_sq_Icc (n : ℕ) :
    ((Finset.Icc 1 n).image (· ^ 2)).card = n := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    nlinarith

/-- Exact identity counting strictly ordered pairs in `X ×ˢ X`. -/
lemma two_mul_card_lt_pairs (X : Finset ℕ) :
    2 * ((X ×ˢ X).filter (fun p => p.1 < p.2)).card + X.card = X.card * X.card := by
  let L := (X ×ˢ X).filter (fun p => p.1 < p.2)
  let G := (X ×ˢ X).filter (fun p => p.2 < p.1)
  let D := (X ×ˢ X).filter (fun p => p.1 = p.2)
  have hLG : L.card = G.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [L, G, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [L, G, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have hD : D.card = X.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
    · intro a ha
      refine ⟨(a, a), ?_, rfl⟩
      simp [D, ha]
  have hdisjLG : Disjoint L G := by
    rw [Finset.disjoint_left]
    intro p hpL hpG
    simp only [L, G, Finset.mem_filter] at hpL hpG
    omega
  have hdisjLGD : Disjoint (L ∪ G) D := by
    rw [Finset.disjoint_left]
    intro p hpLG hpD
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter] at hpLG hpD
    omega
  have hunion : (L ∪ G) ∪ D = X ×ˢ X := by
    ext p
    simp only [L, G, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
      · exact Or.inl (Or.inr ⟨hp, h⟩)
  have hcard : ((L ∪ G) ∪ D).card = (X ×ˢ X).card := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisjLGD, Finset.card_union_of_disjoint hdisjLG,
      Finset.card_product, ← hLG, hD] at hcard
  change 2 * L.card + X.card = X.card * X.card
  omega

/-- Unordered-pair upper bound on the sumset `A + A`. -/
theorem card_add_self_le (A : Finset ℕ) :
    2 * (A + A).card ≤ A.card * (A.card + 1) := by
  let T := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
  let L := (A ×ˢ A).filter (fun p => p.1 < p.2)
  let D := (A ×ˢ A).filter (fun p => p.1 = p.2)
  have hD : D.card = A.card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
    · intro a ha
      refine ⟨(a, a), ?_, rfl⟩
      simp [D, ha]
  have hdisj : Disjoint L D := by
    rw [Finset.disjoint_left]
    intro p hpL hpD
    simp only [L, D, Finset.mem_filter] at hpL hpD
    omega
  have hT_eq : L ∪ D = T := by
    ext p
    simp only [T, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, hlt⟩ | ⟨h, heq⟩)
      · exact ⟨h, le_of_lt hlt⟩
      · exact ⟨h, le_of_eq heq⟩
    · rintro ⟨h, hle⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, heq⟩
  have hTcard : 2 * T.card = A.card * (A.card + 1) := by
    have h1 : 2 * L.card + A.card = A.card * A.card := two_mul_card_lt_pairs A
    have h2 : T.card = L.card + D.card := by
      rw [← hT_eq, Finset.card_union_of_disjoint hdisj]
    rw [hD] at h2
    nlinarith
  have hsub : A + A ⊆ T.image (fun p => p.1 + p.2) := by
    intro c hc
    rcases Finset.mem_add.mp hc with ⟨a, ha, b, hb, rfl⟩
    rw [Finset.mem_image]
    by_cases hab : a ≤ b
    · refine ⟨(a, b), ?_, rfl⟩
      simp only [T, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, hb⟩, hab⟩
    · refine ⟨(b, a), ?_, add_comm b a⟩
      simp only [T, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hb, ha⟩, le_of_not_ge hab⟩
  have hle : (A + A).card ≤ T.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- Elementary quadratic lower bound: if `A + A` contains the first `n` squares,
then `2 * n ≤ |A| * (|A| + 1)`. -/
theorem green_61_elementary_quad_lower (n : ℕ) (A : Finset ℕ)
    (hA : (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A) :
    2 * n ≤ A.card * (A.card + 1) := by
  have h1 : n ≤ (A + A).card := by
    rw [← card_image_sq_Icc n]
    exact Finset.card_le_card hA
  have h2 := card_add_self_le A
  omega

/-- Any `A : Finset ℕ` with `1^2 ∈ A + A` must have at least 2 elements (since `1` is odd). -/
theorem green_61_card_ge_two (n : ℕ) (hn : 1 ≤ n) (A : Finset ℕ)
    (hA : (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A) :
    2 ≤ A.card := by
  have h1 : 1 ∈ A + A := by
    apply hA
    rw [Finset.mem_image]
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by norm_num⟩
  rcases Finset.mem_add.mp h1 with ⟨a, ha, b, hb, hab⟩
  have hne : a ≠ b := by omega
  have hsub : ({a, b} : Finset ℕ) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hne
  exact hcard ▸ Finset.card_le_card hsub

/-- For every positive integer `d`, twice the number of pairs `(x, y) ∈ [1, n]^2`
with `x^2 + d = y^2` is at most the number of divisors of `d`. -/
theorem two_mul_card_sq_diff_le_divisors (n d : ℕ) (hd : 1 ≤ d) :
    2 * (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun p => p.1 ^ 2 + d = p.2 ^ 2)).card ≤ d.divisors.card := by
  let R := ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p => p.1 ^ 2 + d = p.2 ^ 2)
  let U := R.image (fun p => p.2 - p.1)
  let V := R.image (fun p => p.2 + p.1)
  have hfac : ∀ p ∈ R, p.1 < p.2 ∧ (p.2 - p.1) * (p.2 + p.1) = d := by
    intro p hp
    simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hlt : p.1 < p.2 := by nlinarith
    refine ⟨hlt, ?_⟩
    zify [le_of_lt hlt]
    nlinarith
  have hU_sub : U ⊆ d.divisors := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases hfac p hp with ⟨_, hmul⟩
    exact Nat.mem_divisors.mpr ⟨⟨p.2 + p.1, hmul.symm⟩, by omega⟩
  have hV_sub : V ⊆ d.divisors := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
    rcases hfac p hp with ⟨_, hmul⟩
    exact Nat.mem_divisors.mpr ⟨⟨p.2 - p.1, by rw [mul_comm]; exact hmul.symm⟩, by omega⟩
  have hU_card : U.card = R.card := by
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq heq
    dsimp only at heq
    rcases hfac p hp with ⟨hp_lt, hp_mul⟩
    rcases hfac q hq with ⟨hq_lt, hq_mul⟩
    have hu_pos : 0 < p.2 - p.1 := by omega
    have hsum : p.2 + p.1 = q.2 + q.1 := by
      apply Nat.eq_of_mul_eq_mul_left hu_pos
      rw [hp_mul, ← hq_mul, heq]
    exact Prod.ext (by omega) (by omega)
  have hV_card : V.card = R.card := by
    refine Finset.card_image_of_injOn ?_
    intro p hp q hq heq
    dsimp only at heq
    rcases hfac p hp with ⟨hp_lt, hp_mul⟩
    rcases hfac q hq with ⟨hq_lt, hq_mul⟩
    have hv_pos : 0 < p.2 + p.1 := by omega
    have hdiff : p.2 - p.1 = q.2 - q.1 := by
      apply Nat.eq_of_mul_eq_mul_right hv_pos
      rw [hp_mul, ← hq_mul, heq]
    exact Prod.ext (by omega) (by omega)
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro z hzU hzV
    rcases Finset.mem_image.mp hzU with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hzV with ⟨q, hq, hzq⟩
    rcases hfac p hp with ⟨hp_lt, hp_mul⟩
    rcases hfac q hq with ⟨hq_lt, hq_mul⟩
    simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp hq
    have h1 : (p.2 - p.1) ^ 2 < d := by
      have hlt' : p.2 - p.1 < p.2 + p.1 := by omega
      have hpos' : 0 < p.2 - p.1 := by omega
      calc (p.2 - p.1) ^ 2 = (p.2 - p.1) * (p.2 - p.1) := by ring
        _ < (p.2 - p.1) * (p.2 + p.1) := Nat.mul_lt_mul_of_pos_left hlt' hpos'
        _ = d := hp_mul
    have h2 : d < (q.2 + q.1) ^ 2 := by
      have hlt' : q.2 - q.1 < q.2 + q.1 := by omega
      have hpos' : 0 < q.2 + q.1 := by omega
      calc d = (q.2 - q.1) * (q.2 + q.1) := hq_mul.symm
        _ < (q.2 + q.1) * (q.2 + q.1) := Nat.mul_lt_mul_of_pos_right hlt' hpos'
        _ = (q.2 + q.1) ^ 2 := by ring
    rw [hzq] at h2
    omega
  have hsub : U ∪ V ⊆ d.divisors := Finset.union_subset hU_sub hV_sub
  have hle : (U ∪ V).card ≤ d.divisors.card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hU_card, hV_card] at hle
  change 2 * R.card ≤ d.divisors.card
  omega

/-- Exact non-asymptotic Erdos-Newman (1977) divisor-cherry inequality for Ben Green's
Open Problem 61: if `A + A` contains `{1^2, ..., n^2}`, then
`2 * n^2 ≤ |A|^2 * (|A| - 1) * maxDivisorsSq n + 2 * |A| * n`. -/
theorem green_61_erdos_newman_divisor_bound (n : ℕ) (A : Finset ℕ)
    (hA : (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A) :
    2 * n ^ 2 ≤ A.card ^ 2 * (A.card - 1) * maxDivisorsSq n + 2 * A.card * n := by
  classical
  have hrep : ∀ m ∈ Finset.Icc 1 n, ∃ ab : ℕ × ℕ, ab.1 ∈ A ∧ ab.2 ∈ A ∧ ab.1 + ab.2 = m ^ 2 := by
    intro m hm
    have hsq : m ^ 2 ∈ A + A := hA (Finset.mem_image_of_mem (· ^ 2) hm)
    rcases Finset.mem_add.mp hsq with ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), ha, hb, hab⟩
  let fg : ℕ → ℕ × ℕ := fun m =>
    if hm : m ∈ Finset.Icc 1 n then Classical.choose (hrep m hm) else (0, 0)
  let f : ℕ → ℕ := fun m => (fg m).1
  let g : ℕ → ℕ := fun m => (fg m).2
  have hf_mem : ∀ m ∈ Finset.Icc 1 n, f m ∈ A := by
    intro m hm
    simpa only [f, fg, hm, ↓reduceDIte] using (Classical.choose_spec (hrep m hm)).1
  have hg_mem : ∀ m ∈ Finset.Icc 1 n, g m ∈ A := by
    intro m hm
    simpa only [g, fg, hm, ↓reduceDIte] using (Classical.choose_spec (hrep m hm)).2.1
  have hfg_sum : ∀ m ∈ Finset.Icc 1 n, f m + g m = m ^ 2 := by
    intro m hm
    simpa only [f, g, fg, hm, ↓reduceDIte] using (Classical.choose_spec (hrep m hm)).2.2
  let I := Finset.Icc 1 n
  let P := (I ×ˢ I).filter (fun p => f p.1 = f p.2 ∧ p.1 < p.2)
  let S : ℕ → Finset ℕ := fun a => I.filter (fun m => f m = a)
  have hsum_S : ∑ a ∈ A, (S a).card = n := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter I A f
    have h2 : I.filter (fun m => f m ∈ A) = I := by
      rw [Finset.filter_eq_self]
      exact hf_mem
    rw [h2] at h1
    simpa [S, I] using h1
  have hP_eq : 2 * P.card + n = ∑ a ∈ A, (S a).card ^ 2 := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter P A (fun p => f p.1)
    have hP_in : P.filter (fun p => f p.1 ∈ A) = P := by
      rw [Finset.filter_eq_self]
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      exact hf_mem p.1 hp.1.1
    rw [hP_in] at hfib
    have hfiber_eq : ∀ a ∈ A,
        (P.filter (fun p => f p.1 = a)).card =
          ((S a ×ˢ S a).filter (fun p => p.1 < p.2)).card := by
      intro a _
      congr 1
      ext p
      simp only [P, S, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hfeq, hlt⟩, hf1⟩
        exact ⟨⟨⟨h1, hf1⟩, ⟨h2, hfeq.symm.trans hf1⟩⟩, hlt⟩
      · rintro ⟨⟨⟨h1, hf1⟩, ⟨h2, hf2⟩⟩, hlt⟩
        exact ⟨⟨⟨h1, h2⟩, hf1.trans hf2.symm, hlt⟩, hf1⟩
    have hsum_P : P.card = ∑ a ∈ A, ((S a ×ˢ S a).filter (fun p => p.1 < p.2)).card := by
      rw [← hfib]
      exact Finset.sum_congr rfl hfiber_eq
    calc 2 * P.card + n
        = 2 * (∑ a ∈ A, ((S a ×ˢ S a).filter (fun p => p.1 < p.2)).card) +
            ∑ a ∈ A, (S a).card := by rw [hsum_P, hsum_S]
      _ = ∑ a ∈ A, (2 * ((S a ×ˢ S a).filter (fun p => p.1 < p.2)).card + (S a).card) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ a ∈ A, (S a).card ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [sq, two_mul_card_lt_pairs (S a)]
  have hcs : n ^ 2 ≤ A.card * (2 * P.card + n) := by
    have hcsN := sq_sum_le_card_mul_sum_sq_nat A (fun a => (S a).card)
    rw [hsum_S, ← hP_eq] at hcsN
    exact hcsN
  let B := (A ×ˢ A).filter (fun q => q.1 < q.2)
  have hB_card : 2 * B.card = A.card * (A.card - 1) := by
    have h : 2 * B.card + A.card = A.card * A.card := two_mul_card_lt_pairs A
    cases hAc : A.card with
    | zero =>
      rw [hAc] at h
      omega
    | succ k =>
      rw [hAc] at h
      simp only [Nat.add_sub_cancel]
      nlinarith
  have hP_to_B : ∀ p ∈ P, (g p.1, g p.2) ∈ B := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨h1, h2⟩, hfeq, hlt⟩
    simp only [B, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hg_mem p.1 h1, hg_mem p.2 h2⟩, ?_⟩
    have hs1 := hfg_sum p.1 h1
    have hs2 := hfg_sum p.2 h2
    have hsq : p.1 ^ 2 < p.2 ^ 2 := by nlinarith
    omega
  have hP_fib_B : P.card = ∑ q ∈ B, (P.filter (fun p => (g p.1, g p.2) = q)).card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter P B (fun p => (g p.1, g p.2))
    have h2 : P.filter (fun p => (g p.1, g p.2) ∈ B) = P := by
      rw [Finset.filter_eq_self]
      exact hP_to_B
    rw [h2] at h1
    exact h1.symm
  have hfib_le : ∀ q ∈ B,
      2 * (P.filter (fun p => (g p.1, g p.2) = q)).card ≤ maxDivisorsSq n := by
    intro q hq
    let Fq := P.filter (fun p => (g p.1, g p.2) = q)
    by_cases hne : Fq.Nonempty
    · rcases hne with ⟨p0, hp0⟩
      have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      let d := q.2 - q.1
      have hd_pos : 1 ≤ d := by omega
      rcases Finset.mem_filter.mp hp0 with ⟨hp0_P, hp0_g⟩
      rcases Finset.mem_filter.mp hp0_P with ⟨hp0_prod, hp0_feq, hp0_lt⟩
      rcases Finset.mem_product.mp hp0_prod with ⟨hp0_1, hp0_2⟩
      have hg1 : g p0.1 = q.1 := by simpa using congrArg Prod.fst hp0_g
      have hg2 : g p0.2 = q.2 := by simpa using congrArg Prod.snd hp0_g
      have hp0_eq : p0.1 ^ 2 + d = p0.2 ^ 2 := by
        have hs1 := hfg_sum p0.1 hp0_1
        have hs2 := hfg_sum p0.2 hp0_2
        omega
      have hd_le : d ≤ n ^ 2 := by
        have hp0_le : p0.2 ≤ n := (Finset.mem_Icc.mp hp0_2).2
        have hsq_le : p0.2 ^ 2 ≤ n ^ 2 := by nlinarith
        omega
      have hd_mem : d ∈ Finset.Icc 1 (n ^ 2) := Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩
      have hFq_sub : Fq ⊆ (I ×ˢ I).filter (fun p => p.1 ^ 2 + d = p.2 ^ 2) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp_P, hp_g⟩
        rcases Finset.mem_filter.mp hp_P with ⟨hp_prod, hp_feq, hp_lt⟩
        rcases Finset.mem_product.mp hp_prod with ⟨hp_1, hp_2⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hp_1, hp_2⟩, ?_⟩
        have hs1 := hfg_sum p.1 hp_1
        have hs2 := hfg_sum p.2 hp_2
        have hpg1 : g p.1 = q.1 := by simpa using congrArg Prod.fst hp_g
        have hpg2 : g p.2 = q.2 := by simpa using congrArg Prod.snd hp_g
        omega
      have h1 : 2 * Fq.card ≤ d.divisors.card :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hFq_sub)).trans
          (two_mul_card_sq_diff_le_divisors n d hd_pos)
      exact h1.trans (Finset.le_sup (f := fun x : ℕ => x.divisors.card) hd_mem)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [Fq, hne]
  have h4P : 4 * P.card ≤ A.card * (A.card - 1) * maxDivisorsSq n := by
    have h2P : 2 * P.card ≤ B.card * maxDivisorsSq n := by
      calc 2 * P.card
          = ∑ q ∈ B, 2 * (P.filter (fun p => (g p.1, g p.2) = q)).card := by
              rw [hP_fib_B, Finset.mul_sum]
        _ ≤ ∑ _q ∈ B, maxDivisorsSq n := Finset.sum_le_sum hfib_le
        _ = B.card * maxDivisorsSq n := by simp
    calc 4 * P.card = 2 * (2 * P.card) := by ring
      _ ≤ 2 * (B.card * maxDivisorsSq n) := Nat.mul_le_mul_left 2 h2P
      _ = (2 * B.card) * maxDivisorsSq n := by ring
      _ = A.card * (A.card - 1) * maxDivisorsSq n := by rw [hB_card]
  calc 2 * n ^ 2
      ≤ 2 * (A.card * (2 * P.card + n)) := Nat.mul_le_mul_left 2 hcs
    _ = A.card * (4 * P.card) + 2 * A.card * n := by ring
    _ ≤ A.card * (A.card * (A.card - 1) * maxDivisorsSq n) + 2 * A.card * n :=
          Nat.add_le_add_right (Nat.mul_le_mul_left A.card h4P) _
    _ = A.card ^ 2 * (A.card - 1) * maxDivisorsSq n + 2 * A.card * n := by ring

/-- Dichotomy form of the Erdos-Newman lower bound: either `|A| ≥ n / 2` or
`n^2 ≤ |A|^3 * maxDivisorsSq n`. -/
theorem green_61_erdos_newman_dichotomy (n : ℕ) (A : Finset ℕ)
    (hA : (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A) :
    n ≤ 2 * A.card ∨ n ^ 2 ≤ A.card ^ 3 * maxDivisorsSq n := by
  by_cases h : n ≤ 2 * A.card
  · exact Or.inl h
  · right
    have hlt : 2 * A.card < n := lt_of_not_ge h
    have hmain := green_61_erdos_newman_divisor_bound n A hA
    have hterm1 : 2 * A.card * n ≤ n ^ 2 := by nlinarith
    have hterm2 : A.card ^ 2 * (A.card - 1) ≤ A.card ^ 3 := by
      have hsub : A.card - 1 ≤ A.card := Nat.sub_le _ _
      calc A.card ^ 2 * (A.card - 1) ≤ A.card ^ 2 * A.card := Nat.mul_le_mul_left _ hsub
        _ = A.card ^ 3 := by ring
    have hterm3 : A.card ^ 2 * (A.card - 1) * maxDivisorsSq n ≤ A.card ^ 3 * maxDivisorsSq n :=
      Nat.mul_le_mul_right _ hterm2
    omega

/-- Trivial universal upper bound: `{0} ∪ {1^2, ..., n^2}` has size at most `n + 1`. -/
theorem green_61_upper_trivial (n : ℕ) :
    ∃ A : Finset ℕ, (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A ∧ A.card ≤ n + 1 := by
  refine ⟨insert 0 ((Finset.Icc 1 n).image (· ^ 2)), ?_, ?_⟩
  · intro x hx
    exact Finset.mem_add.mpr ⟨0, Finset.mem_insert_self _ _, x, Finset.mem_insert_of_mem hx, zero_add x⟩
  · calc (insert 0 ((Finset.Icc 1 n).image (· ^ 2))).card
        ≤ ((Finset.Icc 1 n).image (· ^ 2)).card + 1 := Finset.card_insert_le _ _
      _ = n + 1 := by rw [card_image_sq_Icc]

/-- Improved universal upper bound for `n ≥ 4`: using `{0, 1, 4, 8}` to generate
`{1, 4, 9, 16}` saves 1 element, giving `A.card ≤ n`. -/
theorem green_61_upper_improved (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Finset ℕ, (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A ∧ A.card ≤ n := by
  let B : Finset ℕ := {0, 1, 4, 8}
  let C : Finset ℕ := (Finset.Icc 5 n).image (· ^ 2)
  refine ⟨B ∪ C, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    by_cases h5 : 5 ≤ k
    · refine Finset.mem_add.mpr ⟨0, by simp [B], k ^ 2, ?_, zero_add _⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem (· ^ 2) (Finset.mem_Icc.mpr ⟨h5, hk.2⟩))
    · have hk1 : 1 ≤ k := hk.1
      have hk4 : k ≤ 4 := by omega
      interval_cases k
      · exact Finset.mem_add.mpr ⟨0, by simp [B], 1, by simp [B], by norm_num⟩
      · exact Finset.mem_add.mpr ⟨0, by simp [B], 4, by simp [B], by norm_num⟩
      · exact Finset.mem_add.mpr ⟨1, by simp [B], 8, by simp [B], by norm_num⟩
      · exact Finset.mem_add.mpr ⟨8, by simp [B], 8, by simp [B], by norm_num⟩
  · have hC : C.card ≤ n - 4 := by
      calc C.card ≤ (Finset.Icc 5 n).card := Finset.card_image_le
        _ = n + 1 - 5 := by simp
        _ = n - 4 := by omega
    have hB : B.card ≤ 4 := by decide
    have hu : (B ∪ C).card ≤ B.card + C.card := Finset.card_union_le B C
    omega

#print axioms green_61_elementary_quad_lower
#print axioms green_61_card_ge_two
#print axioms two_mul_card_sq_diff_le_divisors
#print axioms green_61_erdos_newman_divisor_bound
#print axioms green_61_erdos_newman_dichotomy
#print axioms green_61_upper_trivial
#print axioms green_61_upper_improved

end Green61
