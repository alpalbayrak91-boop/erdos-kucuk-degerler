import Mathlib.InformationTheory.Hamming
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Powerset

/-!
# COI=0 Independent Formal Audit of Ben Green's Open Problem 40 (BLG-12EF2AB5)

- Auditor account: `fsporkulubu9@gmail.com` (`COI=0` vs producer `gugilokan7@gmail.com`)
- Wave / Task: `KOMUTAN-DALGA-20261217-18-fsporkulubu9` / `KOL-9` (`KONU-3-LEAN4-META-DENETIM`)
- Upstream target:
  `google-deepmind/formal-conjectures` `FormalConjectures/GreensOpenProblems/40.lean`
  (live `main` GitHub blob SHA `1e7b9e899fb2377a66399e7a84d000b03fd4c5a4`, 171 lines, 7627 bytes)

## Summary of Kernel-Verified Results (`0 sorry`, `0 native_decide`, `0 custom axioms`, `0 chr(36)`)

1. **Exact Upstream Definition Replication**:
   Verbatim reproduction of `𝔽`, `𝔽₂`, `hammingBall`, `IsCoveringSubspace`, `minDensity`, `f`,
   `hammingBallFinset`, `IsCoveringFinset`, `minDensityFinset`, `f_tilde`, and `f_all`.
2. **Support Bijection & Exact Hamming Ball Volume Formulas**:
   - `natCard_hammingBall_eq_card_hammingBallFinset`
   - `card_hammingBall_eq_sum_choose` (`∑ k ∈ Finset.range (r + 1), n.choose k`)
   - `card_hammingBall_zero`, `card_hammingBall_one`, `card_hammingBall_two`,
     `two_mul_card_hammingBall_two`
3. **Edge-Case & Formalization Hygiene Audit (`n = 0, 1`, `n ≤ r`, `r = 0`, `atTop` vs `nhds`)**:
   - `isCoveringFinset_empty_false` (`∅` never covers, even at `n = 0`)
   - `minDensity_eq_one_of_le`, `minDensityFinset_eq_one_of_le` (hence `n = 0` and `n = 1 ≤ r` give `1`)
   - `minDensity_zero_right`, `minDensityFinset_zero_right`, `f_zero_eq_one`,
     `f_tilde_zero_eq_one`, `f_all_zero_eq_one` (certifying `r = 0` has no pathology in
     `green_40.f_eq_one_for_all` or `green_40.upper_bound`)
   - `atTop_ennreal_eq_pure_top` and `minDensity_ne_top`
4. **Universal Sphere-Covering Lower Bound & Monotonicity Chain**:
   - `one_le_minDensityFinset`, `minDensityFinset_le_minDensity`, `one_le_minDensity`
   - `one_le_f_tilde`, `green_40.f_tilde_le_f` (upstream line 130), `f_le_f_all`
5. **Unconditional Proof of Upstream `research solved` Theorem `green_40.sanity_f_one`**:
   - Complete binary Hamming code kernel construction `hammingSyndrome`,
     `green_40.sanity_f_one : f 1 = 1`, and `f_tilde_one_eq_one : f_tilde 1 = 1`.
6. **Unconditional Proof of Upstream Unlinked `research solved` Theorem `green_40.upper_bound_f_two`**:
   - Self-contained Wiedemann iterated quadratic finite-field tower `WF t` of size `2 ^ (2 ^ t)`
     (with 5-line inductive trace proof of zero-divisor-freeness) combined with the 53-column
     Kaikkonen-Rosendahl `[51, 41]_2` covering-radius-2 P2-distinct witness, proving
     `green_40_f_two_le_2809_div_2048 : f 2 ≤ 2809 / 2048`,
     `green_40.upper_bound_f_two : f 2 ≤ (1.4238 : ℝ≥0∞)`,
     `green_40_f_tilde_two_le_2809_div_2048 : f_tilde 2 ≤ 2809 / 2048`, and conditional
     reductions from `f 2 = 1` (`arbitrary_subsets_sanity_f_tilde_two_of_f_two_eq_one`).
-/

open Filter Fintype
open scoped ENNReal Pointwise NNReal

abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p
abbrev 𝔽₂ (n : ℕ) := 𝔽 2 n

namespace Green40

/-! ## Upstream Definitions (Verbatim from `FormalConjectures/GreensOpenProblems/40.lean`) -/

def hammingBall (n r : ℕ) : Set (𝔽₂ n) :=
  {x | hammingNorm x ≤ r}

def IsCoveringSubspace (n r : ℕ) (V : Submodule (ZMod 2) (𝔽₂ n)) : Prop :=
  (V : Set (𝔽₂ n)) + hammingBall n r = Set.univ

noncomputable def minDensity (n r : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Submodule (ZMod 2) (𝔽₂ n)) (_ : IsCoveringSubspace n r V),
    (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)

noncomputable def f (r : ℕ) : ℝ≥0∞ :=
  liminf (fun n ↦ minDensity n r) atTop

def hammingBallFinset (n r : ℕ) : Finset (𝔽₂ n) :=
  Finset.univ.filter (fun x => hammingNorm x ≤ r)

def IsCoveringFinset (n r : ℕ) (V : Finset (𝔽₂ n)) : Prop :=
  V + hammingBallFinset n r = Finset.univ

noncomputable def minDensityFinset (n r : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Finset (𝔽₂ n)) (_ : IsCoveringFinset n r V),
    (V.card : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞)

noncomputable def f_tilde (r : ℕ) : ℝ≥0∞ :=
  liminf (fun n ↦ minDensityFinset n r) atTop

noncomputable def f_all (r : ℕ) : ℝ≥0∞ :=
  limsup (fun n ↦ minDensity n r) atTop

/-! ## Section 1: Support Bijection & Exact Hamming Ball Cardinality Formulas -/

lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

lemma zmod2_ne_zero_iff (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

def suppOfVec {n : ℕ} (x : 𝔽₂ n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

def vecOfSupp {n : ℕ} (S : Finset (Fin n)) : 𝔽₂ n :=
  fun i => if i ∈ S then 1 else 0

def suppEquiv (n : ℕ) : 𝔽₂ n ≃ Finset (Fin n) where
  toFun := suppOfVec
  invFun := vecOfSupp
  left_inv x := by
    ext i
    by_cases h : x i = 0
    · simp [vecOfSupp, suppOfVec, h]
    · have hx1 : x i = 1 := (zmod2_ne_zero_iff (x i)).mp h
      simp [vecOfSupp, suppOfVec, h, hx1]
  right_inv S := by
    ext i
    by_cases h : i ∈ S <;> simp [suppOfVec, vecOfSupp, h]

lemma hammingNorm_eq_supp_card {n : ℕ} (x : 𝔽₂ n) :
    hammingNorm x = (suppEquiv n x).card := rfl

lemma fintypeCard_F2 (n : ℕ) : Fintype.card (𝔽₂ n) = 2 ^ n := by
  have hc : Fintype.card (ZMod 2) = 2 := rfl
  simp [𝔽₂, 𝔽, hc]

lemma natCard_F2 (n : ℕ) : Nat.card (𝔽₂ n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, fintypeCard_F2]

theorem natCard_hammingBall_eq_card_hammingBallFinset (n r : ℕ) :
    Nat.card (hammingBall n r) = (hammingBallFinset n r).card := by
  have hfin : (hammingBall n r).Finite := Set.toFinite _
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  congr 1
  ext x
  simp [hammingBall, hammingBallFinset]

theorem card_hammingBall_eq_sum_choose (n r : ℕ) :
    Nat.card (hammingBall n r) = ∑ k ∈ Finset.range (r + 1), n.choose k := by
  rw [natCard_hammingBall_eq_card_hammingBallFinset]
  let B := (Finset.range (r + 1)).biUnion
    (fun k => (Finset.univ : Finset (Fin n)).powersetCard k)
  have hmap : hammingBallFinset n r = B.map (suppEquiv n).symm.toEmbedding := by
    ext x
    simp only [hammingBallFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map_equiv, B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · intro hx
      refine ⟨(suppEquiv n x).card, Nat.lt_succ_of_le hx, Finset.subset_univ _, rfl⟩
    · rintro ⟨k, hk, _, hcard⟩
      simp only [Equiv.symm_symm] at hcard
      rw [hammingNorm_eq_supp_card, hcard]
      exact Nat.le_of_lt_succ hk
  rw [hmap, Finset.card_map]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (r + 1)) : Set ℕ)
      (fun k => (Finset.univ : Finset (Fin n)).powersetCard k) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    exact hne (c1.symm.trans c2)
  rw [Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_hammingBall_zero (n : ℕ) : Nat.card (hammingBall n 0) = 1 := by
  rw [card_hammingBall_eq_sum_choose]
  simp

theorem card_hammingBall_one (n : ℕ) : Nat.card (hammingBall n 1) = n + 1 := by
  rw [card_hammingBall_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp [Nat.add_comm]

theorem card_hammingBall_two (n : ℕ) :
    Nat.card (hammingBall n 2) = 1 + n + n.choose 2 := by
  rw [card_hammingBall_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp [Nat.add_assoc]

theorem two_mul_card_hammingBall_two (n : ℕ) :
    2 * Nat.card (hammingBall n 2) = 2 + n * (n + 1) := by
  induction n with
  | zero =>
    rw [card_hammingBall_two]
    decide
  | succ m ih =>
    rw [card_hammingBall_two] at ih ⊢
    have hch : (m + 1).choose 2 = m + m.choose 2 := by
      rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]
    have hsq : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
      rw [Nat.mul_add (m + 1) m 2, Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
    rw [hch, hsq]
    omega

/-! ## Section 2: Universal Sphere-Covering Bound, Edge Cases (`n ≤ r`, `r = 0`), & Filter Audit -/

theorem zero_mem_hammingBall (n r : ℕ) : (0 : 𝔽₂ n) ∈ hammingBall n r := by
  simp [hammingBall]

theorem zero_mem_hammingBallFinset (n r : ℕ) : (0 : 𝔽₂ n) ∈ hammingBallFinset n r := by
  simp [hammingBallFinset]

theorem isCoveringSubspace_top (n r : ℕ) :
    IsCoveringSubspace n r (⊤ : Submodule (ZMod 2) (𝔽₂ n)) := by
  unfold IsCoveringSubspace
  ext x
  simp only [Set.mem_univ, iff_true]
  exact ⟨x, trivial, 0, zero_mem_hammingBall n r, add_zero x⟩

theorem isCoveringFinset_univ (n r : ℕ) :
    IsCoveringFinset n r (Finset.univ : Finset (𝔽₂ n)) := by
  unfold IsCoveringFinset
  ext x
  simp only [Finset.mem_univ, iff_true]
  exact Finset.mem_add.mpr ⟨x, Finset.mem_univ x, 0, zero_mem_hammingBallFinset n r, add_zero x⟩

theorem isCoveringFinset_empty_false (n r : ℕ) :
    ¬ IsCoveringFinset n r (∅ : Finset (𝔽₂ n)) := by
  intro h
  unfold IsCoveringFinset at h
  rw [Finset.empty_add] at h
  have hmem : (0 : 𝔽₂ n) ∈ (Finset.univ : Finset (𝔽₂ n)) := Finset.mem_univ 0
  rw [← h] at hmem
  exact Finset.notMem_empty 0 hmem

private lemma two_pow_ennreal_ne_zero (n : ℕ) : ((2 : ℝ≥0∞) ^ n) ≠ 0 :=
  pow_ne_zero n (by simp)

private lemma two_pow_ennreal_ne_top (n : ℕ) : ((2 : ℝ≥0∞) ^ n) ≠ ⊤ :=
  ENNReal.pow_ne_top (by simp)

theorem one_le_minDensityFinset (n r : ℕ) : 1 ≤ minDensityFinset n r := by
  unfold minDensityFinset
  refine le_iInf₂ fun V hV => ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (two_pow_ennreal_ne_zero n))
    (Or.inl (two_pow_ennreal_ne_top n)), one_mul]
  have hcard : 2 ^ n ≤ V.card * Nat.card (hammingBall n r) := by
    rw [natCard_hammingBall_eq_card_hammingBallFinset]
    have huniv : (Finset.univ : Finset (𝔽₂ n)).card = 2 ^ n := by
      rw [Finset.card_univ, fintypeCard_F2]
    rw [← huniv, ← hV]
    exact Finset.card_add_le
  exact_mod_cast hcard

theorem minDensityFinset_le_minDensity (n r : ℕ) :
    minDensityFinset n r ≤ minDensity n r := by
  refine le_iInf₂ fun V hV => ?_
  have hfin : (V : Set (𝔽₂ n)).Finite := Set.toFinite _
  have hcov : IsCoveringFinset n r hfin.toFinset := by
    unfold IsCoveringFinset
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hx : x ∈ (V : Set (𝔽₂ n)) + hammingBall n r := hV ▸ Set.mem_univ x
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    exact Finset.mem_add.mpr
      ⟨a, hfin.mem_toFinset.mpr ha, b, by simpa [hammingBallFinset, hammingBall] using hb, hab⟩
  have hcard : (hfin.toFinset.card : ℝ≥0∞) = (Nat.card V : ℝ≥0∞) := by
    have h : Nat.card V = hfin.toFinset.card := by
      rw [show Nat.card V = Nat.card (V : Set (𝔽₂ n)) from rfl, Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card _ hfin]
    exact_mod_cast congrArg Nat.cast h.symm
  calc minDensityFinset n r
      ≤ (hfin.toFinset.card : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) /
          (2 ^ n : ℝ≥0∞) :=
        iInf₂_le hfin.toFinset hcov
    _ = (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) /
          (2 ^ n : ℝ≥0∞) := by
        rw [hcard]

theorem one_le_minDensity (n r : ℕ) : 1 ≤ minDensity n r :=
  (one_le_minDensityFinset n r).trans (minDensityFinset_le_minDensity n r)

theorem minDensity_le_ball_card (n r : ℕ) :
    minDensity n r ≤ (Nat.card (hammingBall n r) : ℝ≥0∞) := by
  have hcov := isCoveringSubspace_top n r
  have heq : Nat.card (⊤ : Submodule (ZMod 2) (𝔽₂ n)) = 2 ^ n := by
    rw [Nat.card_congr Submodule.topEquiv.toEquiv, natCard_F2]
  calc minDensity n r
      ≤ (Nat.card (⊤ : Submodule (ZMod 2) (𝔽₂ n)) : ℝ≥0∞) *
          (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) :=
        iInf₂_le ⊤ hcov
    _ = (2 ^ n : ℝ≥0∞) * (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
        have hcast : (Nat.card (⊤ : Submodule (ZMod 2) (𝔽₂ n)) : ℝ≥0∞) = (2 ^ n : ℝ≥0∞) := by
          exact_mod_cast heq
        rw [hcast]
    _ = (Nat.card (hammingBall n r) : ℝ≥0∞) := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (two_pow_ennreal_ne_zero n)
          (two_pow_ennreal_ne_top n)]

theorem minDensity_ne_top (n r : ℕ) : minDensity n r ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (minDensity_le_ball_card n r)

theorem hammingBall_eq_univ_of_le {n r : ℕ} (hnr : n ≤ r) :
    hammingBall n r = Set.univ := by
  ext x
  simp only [hammingBall, Set.mem_univ, iff_true]
  change hammingNorm x ≤ r
  calc hammingNorm x
      ≤ Fintype.card (Fin n) := hammingNorm_le_card_fintype
    _ = n := Fintype.card_fin n
    _ ≤ r := hnr

theorem minDensity_eq_one_of_le {n r : ℕ} (hnr : n ≤ r) :
    minDensity n r = 1 := by
  apply le_antisymm _ (one_le_minDensity n r)
  have hcov : IsCoveringSubspace n r (⊥ : Submodule (ZMod 2) (𝔽₂ n)) := by
    unfold IsCoveringSubspace
    rw [hammingBall_eq_univ_of_le hnr]
    ext x
    simp only [Set.mem_univ, iff_true]
    exact ⟨0, Submodule.zero_mem ⊥, x, trivial, zero_add x⟩
  have hbot : Nat.card (⊥ : Submodule (ZMod 2) (𝔽₂ n)) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_unique
  have hball : Nat.card (hammingBall n r) = 2 ^ n := by
    rw [hammingBall_eq_univ_of_le hnr, Nat.card_coe_set_eq, Set.ncard_univ, natCard_F2]
  calc minDensity n r
      ≤ (Nat.card (⊥ : Submodule (ZMod 2) (𝔽₂ n)) : ℝ≥0∞) *
          (Nat.card (hammingBall n r) : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) :=
        iInf₂_le ⊥ hcov
    _ = 1 * (2 ^ n : ℝ≥0∞) / (2 ^ n : ℝ≥0∞) := by
        have hc1 : (Nat.card (⊥ : Submodule (ZMod 2) (𝔽₂ n)) : ℝ≥0∞) = 1 := by
          exact_mod_cast hbot
        have hc2 : (Nat.card (hammingBall n r) : ℝ≥0∞) = (2 ^ n : ℝ≥0∞) := by
          exact_mod_cast hball
        rw [hc1, hc2]
    _ = 1 := by
        rw [one_mul, ENNReal.div_self (two_pow_ennreal_ne_zero n) (two_pow_ennreal_ne_top n)]

theorem minDensityFinset_eq_one_of_le {n r : ℕ} (hnr : n ≤ r) :
    minDensityFinset n r = 1 :=
  le_antisymm ((minDensityFinset_le_minDensity n r).trans_eq (minDensity_eq_one_of_le hnr))
    (one_le_minDensityFinset n r)

theorem minDensity_zero_left (r : ℕ) : minDensity 0 r = 1 :=
  minDensity_eq_one_of_le (Nat.zero_le r)

theorem minDensity_one_left {r : ℕ} (hr : 1 ≤ r) : minDensity 1 r = 1 :=
  minDensity_eq_one_of_le hr

theorem minDensity_zero_right (n : ℕ) : minDensity n 0 = 1 := by
  apply le_antisymm _ (one_le_minDensity n 0)
  calc minDensity n 0
      ≤ (Nat.card (hammingBall n 0) : ℝ≥0∞) := minDensity_le_ball_card n 0
    _ = 1 := by rw [card_hammingBall_zero]; simp

theorem minDensityFinset_zero_right (n : ℕ) : minDensityFinset n 0 = 1 :=
  le_antisymm ((minDensityFinset_le_minDensity n 0).trans_eq (minDensity_zero_right n))
    (one_le_minDensityFinset n 0)

private lemma liminf_const_ennreal (c : ℝ≥0∞) :
    liminf (fun _ : ℕ ↦ c) atTop = c := by
  rw [Filter.liminf_eq]
  apply le_antisymm
  · refine sSup_le fun a ha => ?_
    rcases Filter.eventually_atTop.mp ha with ⟨N, hN⟩
    exact hN N (le_refl N)
  · exact le_sSup (Filter.Eventually.of_forall fun _ => le_refl c)

private lemma limsup_const_ennreal (c : ℝ≥0∞) :
    limsup (fun _ : ℕ ↦ c) atTop = c := by
  rw [Filter.limsup_eq]
  apply le_antisymm
  · exact sInf_le (Filter.Eventually.of_forall fun _ => le_refl c)
  · refine le_sInf fun a ha => ?_
    rcases Filter.eventually_atTop.mp ha with ⟨N, hN⟩
    exact hN N (le_refl N)

theorem f_zero_eq_one : f 0 = 1 := by
  unfold f
  simp only [minDensity_zero_right]
  exact liminf_const_ennreal 1

theorem f_tilde_zero_eq_one : f_tilde 0 = 1 := by
  unfold f_tilde
  simp only [minDensityFinset_zero_right]
  exact liminf_const_ennreal 1

theorem f_all_zero_eq_one : f_all 0 = 1 := by
  unfold f_all
  simp only [minDensity_zero_right]
  exact limsup_const_ennreal 1

theorem one_le_f_tilde (r : ℕ) : 1 ≤ f_tilde r := by
  unfold f_tilde
  rw [Filter.liminf_eq]
  exact le_sSup (Filter.Eventually.of_forall fun n => one_le_minDensityFinset n r)

theorem green_40.f_tilde_le_f (r : ℕ) : f_tilde r ≤ f r := by
  unfold f_tilde f
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n =>
    minDensityFinset_le_minDensity n r)

theorem f_le_f_all (r : ℕ) : f r ≤ f_all r := by
  unfold f f_all
  exact Filter.liminf_le_limsup

theorem atTop_ennreal_eq_pure_top : (atTop : Filter ℝ≥0∞) = pure ⊤ := by
  rw [(isTop_top (α := ℝ≥0∞)).atTop_eq]
  have hset : Set.Ici (⊤ : ℝ≥0∞) = {⊤} := by
    ext x
    simp only [Set.mem_Ici, Set.mem_singleton_iff, top_le_iff]
  rw [hset, Filter.principal_singleton]

/-! ## Section 3: Surjective Linear Kernel Cardinality & Unconditional Proof of `f 1 = 1` -/

lemma natCard_ker_mul_eq {X Y : Type*} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y]
    (Φ : X →ₗ[ZMod 2] Y) (hsurj : Function.Surjective Φ) :
    Nat.card (LinearMap.ker Φ) * Fintype.card Y = Fintype.card X := by
  classical
  choose sec hsec using hsurj
  let e : LinearMap.ker Φ × Y ≃ X :=
    { toFun := fun p => p.1.1 + sec p.2
      invFun := fun x => ⟨⟨x - sec (Φ x), by
        rw [LinearMap.mem_ker, map_sub, hsec (Φ x), sub_self]⟩, Φ x⟩
      left_inv := fun ⟨⟨k, hk⟩, y⟩ => by
        have hΦ : Φ (k + sec y) = y := by
          rw [map_add, LinearMap.mem_ker.mp hk, zero_add, hsec y]
        ext
        · dsimp
          rw [hΦ, add_sub_cancel_right]
        · dsimp
          exact hΦ
      right_inv := fun x => by
        dsimp
        exact sub_add_cancel x (sec (Φ x)) }
  rw [Nat.card_eq_fintype_card, ← Fintype.card_prod]
  exact Fintype.card_congr e

abbrev NonzeroF2 (m : ℕ) : Type := {v : 𝔽₂ m // v ≠ 0}

lemma card_nonzeroF2 (m : ℕ) : Fintype.card (NonzeroF2 m) = 2 ^ m - 1 := by
  dsimp [NonzeroF2]
  rw [Fintype.card_subtype_compl, fintypeCard_F2]
  rfl

noncomputable def hammingColEquiv (m : ℕ) : Fin (2 ^ m - 1) ≃ NonzeroF2 m :=
  (Fintype.equivFinOfCardEq (card_nonzeroF2 m)).symm

noncomputable def hammingSyndrome (m : ℕ) : 𝔽₂ (2 ^ m - 1) →ₗ[ZMod 2] 𝔽₂ m where
  toFun x := ∑ i : Fin (2 ^ m - 1), x i • (hammingColEquiv m i).1
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

lemma hammingSyndrome_single (m : ℕ) (i : Fin (2 ^ m - 1)) :
    hammingSyndrome m (Pi.single i (1 : ZMod 2)) = (hammingColEquiv m i).1 := by
  classical
  simp only [hammingSyndrome, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma hammingSyndrome_surjective (m : ℕ) : Function.Surjective (hammingSyndrome m) := by
  intro y
  by_cases hy : y = 0
  · subst hy
    exact ⟨0, map_zero _⟩
  · let i := (hammingColEquiv m).symm ⟨y, hy⟩
    refine ⟨Pi.single i (1 : ZMod 2), ?_⟩
    rw [hammingSyndrome_single, Equiv.apply_symm_apply]

lemma hammingNorm_single_le_one {n : ℕ} (i : Fin n) (c : ZMod 2) :
    hammingNorm (Pi.single i c : 𝔽₂ n) ≤ 1 := by
  classical
  have hsub : (Finset.univ.filter (fun j : Fin n => (Pi.single i c : 𝔽₂ n) j ≠ 0)) ⊆ {i} := by
    intro j hj
    rw [Finset.mem_singleton]
    by_contra hji
    have h0 : (Pi.single i c : 𝔽₂ n) j = 0 := by simp [Pi.single_eq_of_ne hji]
    exact (Finset.mem_filter.mp hj).2 h0
  exact (Finset.card_le_card hsub).trans (by simp)

lemma isCoveringSubspace_hamming (m : ℕ) :
    IsCoveringSubspace (2 ^ m - 1) 1 (LinearMap.ker (hammingSyndrome m)) := by
  classical
  unfold IsCoveringSubspace
  ext x
  simp only [Set.mem_univ, iff_true]
  by_cases hy : hammingSyndrome m x = 0
  · refine ⟨x, LinearMap.mem_ker.mpr hy, 0, zero_mem_hammingBall _ _, add_zero x⟩
  · let i := (hammingColEquiv m).symm ⟨hammingSyndrome m x, hy⟩
    let δ : 𝔽₂ (2 ^ m - 1) := Pi.single i (1 : ZMod 2)
    have hδ : δ ∈ hammingBall (2 ^ m - 1) 1 := hammingNorm_single_le_one i 1
    have hker : x - δ ∈ LinearMap.ker (hammingSyndrome m) := by
      rw [LinearMap.mem_ker, map_sub, hammingSyndrome_single, Equiv.apply_symm_apply]
      exact sub_self _
    exact ⟨x - δ, hker, δ, hδ, sub_add_cancel x δ⟩

lemma minDensity_hamming_eq_one {m : ℕ} (_hm : 1 ≤ m) :
    minDensity (2 ^ m - 1) 1 = 1 := by
  apply le_antisymm _ (one_le_minDensity _ _)
  let V := LinearMap.ker (hammingSyndrome m)
  have hcov := isCoveringSubspace_hamming m
  have hcard_mul := natCard_ker_mul_eq (hammingSyndrome m) (hammingSyndrome_surjective m)
  rw [fintypeCard_F2, fintypeCard_F2] at hcard_mul
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hball : Nat.card (hammingBall (2 ^ m - 1) 1) = 2 ^ m := by
    rw [card_hammingBall_one]
    omega
  calc minDensity (2 ^ m - 1) 1
      ≤ (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall (2 ^ m - 1) 1) : ℝ≥0∞) /
          (2 ^ (2 ^ m - 1) : ℝ≥0∞) :=
        iInf₂_le V hcov
    _ = ((Nat.card V * 2 ^ m : ℕ) : ℝ≥0∞) / (2 ^ (2 ^ m - 1) : ℝ≥0∞) := by
        rw [hball]
        push_cast
        rfl
    _ = (2 ^ (2 ^ m - 1) : ℝ≥0∞) / (2 ^ (2 ^ m - 1) : ℝ≥0∞) := by
        have hcast : ((Nat.card V * 2 ^ m : ℕ) : ℝ≥0∞) = (2 ^ (2 ^ m - 1) : ℝ≥0∞) := by
          exact_mod_cast hcard_mul
        rw [hcast]
    _ = 1 := ENNReal.div_self (two_pow_ennreal_ne_zero _) (two_pow_ennreal_ne_top _)

private lemma id_le_two_pow_sub_one (N : ℕ) : N ≤ 2 ^ (N + 1) - 1 := by
  induction N with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
    have hpos : 2 ≤ 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    omega

/-- Unconditional Lean 4 proof of upstream `@[category research solved]` theorem
`Green40.green_40.sanity_f_one` (line 73 of `40.lean`). -/
theorem green_40.sanity_f_one : f 1 = 1 := by
  apply le_antisymm
  · unfold f
    rw [Filter.liminf_eq]
    refine sSup_le fun a ha => ?_
    rcases Filter.eventually_atTop.mp ha with ⟨N, hN⟩
    have hle := hN (2 ^ (N + 1) - 1) (id_le_two_pow_sub_one N)
    rw [minDensity_hamming_eq_one (by omega : 1 ≤ N + 1)] at hle
    exact hle
  · exact (one_le_f_tilde 1).trans (green_40.f_tilde_le_f 1)

theorem f_tilde_one_eq_one : f_tilde 1 = 1 :=
  le_antisymm ((green_40.f_tilde_le_f 1).trans_eq green_40.sanity_f_one) (one_le_f_tilde 1)

/-! ## Section 4: Wiedemann Iterated Quadratic Tower `WF t` & Kaikkonen-Rosendahl `[51, 41]_2` Lift -/

def WF : ℕ → Type
  | 0 => ZMod 2
  | t + 1 => WF t × WF t

instance instFintypeWF : ∀ t : ℕ, Fintype (WF t)
  | 0 => inferInstanceAs (Fintype (ZMod 2))
  | t + 1 => @instFintypeProd (WF t) (WF t) (instFintypeWF t) (instFintypeWF t)

instance instDecidableEqWF : ∀ t : ℕ, DecidableEq (WF t)
  | 0 => inferInstanceAs (DecidableEq (ZMod 2))
  | t + 1 => @instDecidableEqProd (WF t) (WF t) (instDecidableEqWF t) (instDecidableEqWF t)

instance instAddCommGroupWF : ∀ t : ℕ, AddCommGroup (WF t)
  | 0 => inferInstanceAs (AddCommGroup (ZMod 2))
  | t + 1 => @Prod.instAddCommGroup (WF t) (WF t) (instAddCommGroupWF t) (instAddCommGroupWF t)

lemma wfCard : ∀ t : ℕ, Fintype.card (WF t) = 2 ^ (2 ^ t)
  | 0 => rfl
  | t + 1 => by
    change Fintype.card (WF t × WF t) = 2 ^ (2 ^ (t + 1))
    rw [Fintype.card_prod, wfCard t, ← pow_add, pow_succ, mul_two]

lemma wf_add_self : ∀ (t : ℕ) (x : WF t), x + x = 0
  | 0, x => zmod2_add_self x
  | t + 1, (a, b) => Prod.ext (wf_add_self t a) (wf_add_self t b)

instance instModuleWF : ∀ t : ℕ, Module (ZMod 2) (WF t)
  | 0 => inferInstanceAs (Module (ZMod 2) (ZMod 2))
  | t + 1 => @Prod.instModule (ZMod 2) (WF t) (WF t) _
      (instAddCommGroupWF t) (instAddCommGroupWF t) (instModuleWF t) (instModuleWF t)

def wfOne : ∀ t : ℕ, WF t
  | 0 => (1 : ZMod 2)
  | t + 1 => (wfOne t, 0)

def wfAlpha : ∀ t : ℕ, WF t
  | 0 => (1 : ZMod 2)
  | t + 1 => (0, wfOne t)

def wfAlphaInv : ∀ t : ℕ, WF t
  | 0 => (1 : ZMod 2)
  | t + 1 => (wfAlpha t, wfOne t)

def wfMul : ∀ t : ℕ, WF t → WF t → WF t
  | 0, a, b => show ZMod 2 from (a : ZMod 2) * (b : ZMod 2)
  | t + 1, (a, b), (c, d) =>
    (wfMul t a c + wfMul t b d,
     wfMul t a d + wfMul t b c + wfMul t (wfAlpha t) (wfMul t b d))

def wfTr : ∀ t : ℕ, WF t → ZMod 2
  | 0, a => a
  | t + 1, (_, b) => wfTr t (wfMul t (wfAlpha t) b)

lemma wfMul_comm : ∀ (t : ℕ) (x y : WF t), wfMul t x y = wfMul t y x
  | 0, x, y => mul_comm (x : ZMod 2) (y : ZMod 2)
  | t + 1, (a, b), (c, d) => by
    show (wfMul t a c + wfMul t b d,
          wfMul t a d + wfMul t b c + wfMul t (wfAlpha t) (wfMul t b d)) =
         (wfMul t c a + wfMul t d b,
          wfMul t c b + wfMul t d a + wfMul t (wfAlpha t) (wfMul t d b))
    rw [wfMul_comm t a c, wfMul_comm t b d, wfMul_comm t a d, wfMul_comm t b c,
      add_comm (wfMul t d a) (wfMul t c b)]

lemma wfMul_zero_right : ∀ (t : ℕ) (x : WF t), wfMul t x 0 = 0
  | 0, x => mul_zero (x : ZMod 2)
  | t + 1, (a, b) => by
    show (wfMul t a 0 + wfMul t b 0,
          wfMul t a 0 + wfMul t b 0 + wfMul t (wfAlpha t) (wfMul t b 0)) = (0, 0)
    simp [wfMul_zero_right t]

lemma wfMul_zero_left (t : ℕ) (x : WF t) : wfMul t 0 x = 0 := by
  rw [wfMul_comm, wfMul_zero_right]

lemma wfMul_one_left : ∀ (t : ℕ) (x : WF t), wfMul t (wfOne t) x = x
  | 0, x => one_mul (x : ZMod 2)
  | t + 1, (c, d) => by
    show (wfMul t (wfOne t) c + wfMul t 0 d,
          wfMul t (wfOne t) d + wfMul t 0 c + wfMul t (wfAlpha t) (wfMul t 0 d)) = (c, d)
    simp [wfMul_one_left t, wfMul_zero_left t, wfMul_zero_right t]

lemma wfMul_one_right (t : ℕ) (x : WF t) : wfMul t x (wfOne t) = x := by
  rw [wfMul_comm, wfMul_one_left]

lemma wfMul_add : ∀ (t : ℕ) (x y z : WF t),
    wfMul t x (y + z) = wfMul t x y + wfMul t x z
  | 0, x, y, z => mul_add (x : ZMod 2) (y : ZMod 2) (z : ZMod 2)
  | t + 1, (a, b), (c1, d1), (c2, d2) => by
    show (wfMul t a (c1 + c2) + wfMul t b (d1 + d2),
          wfMul t a (d1 + d2) + wfMul t b (c1 + c2) +
            wfMul t (wfAlpha t) (wfMul t b (d1 + d2))) =
         (wfMul t a c1 + wfMul t b d1 + (wfMul t a c2 + wfMul t b d2),
          wfMul t a d1 + wfMul t b c1 + wfMul t (wfAlpha t) (wfMul t b d1) +
            (wfMul t a d2 + wfMul t b c2 + wfMul t (wfAlpha t) (wfMul t b d2)))
    simp only [wfMul_add t]
    refine Prod.ext (add_add_add_comm _ _ _ _) ?_
    rw [add_add_add_comm (wfMul t a d1) (wfMul t a d2) (wfMul t b c1) (wfMul t b c2),
      add_add_add_comm (wfMul t a d1 + wfMul t b c1) (wfMul t a d2 + wfMul t b c2)]

lemma wfAdd_mul (t : ℕ) (x y z : WF t) :
    wfMul t (x + y) z = wfMul t x z + wfMul t y z := by
  rw [wfMul_comm t (x + y) z, wfMul_add t z x y, wfMul_comm t z x, wfMul_comm t z y]

private lemma add_rearrange_fst {M : Type*} [AddCommMonoid M] (p1 p2 p3 p4 p5 : M) :
    (p1 + p2) + ((p3 + p4) + p5) = (p1 + p3) + ((p4 + p2) + p5) := by
  calc (p1 + p2) + ((p3 + p4) + p5)
      = ((p1 + p2) + (p3 + p4)) + p5 := (add_assoc _ _ _).symm
    _ = ((p1 + p3) + (p2 + p4)) + p5 := by rw [add_add_add_comm p1 p2 p3 p4]
    _ = ((p1 + p3) + (p4 + p2)) + p5 := by rw [add_comm p2 p4]
    _ = (p1 + p3) + ((p4 + p2) + p5) := add_assoc _ _ _

private lemma add_rearrange_snd {M : Type*} [AddCommMonoid M]
    (u1 u2 u3 u4 u5 u6 u7 u8 : M) :
    ((u1 + u2) + ((u3 + u4) + u5)) + ((u6 + u7) + u8) =
      (((u1 + u3) + u6) + (u4 + u2)) + ((u7 + u5) + u8) := by
  have hL : (u1 + u2) + ((u3 + u4) + u5) = ((u1 + u3) + (u4 + u2)) + u5 := by
    rw [add_rearrange_fst u1 u2 u3 u4 u5, ← add_assoc]
  rw [hL, ← add_assoc (((u1 + u3) + (u4 + u2)) + u5) (u6 + u7) u8,
    ← add_assoc (((u1 + u3) + u6) + (u4 + u2)) (u7 + u5) u8]
  congr 1
  calc (((u1 + u3) + (u4 + u2)) + u5) + (u6 + u7)
      = ((u1 + u3) + (u4 + u2)) + (u5 + (u6 + u7)) := add_assoc _ _ _
    _ = ((u1 + u3) + (u4 + u2)) + (u6 + (u7 + u5)) := by
        rw [← add_assoc u5 u6 u7, add_comm u5 u6, add_assoc u6 u5 u7, add_comm u5 u7]
    _ = (((u1 + u3) + (u4 + u2)) + u6) + (u7 + u5) := (add_assoc _ _ _).symm
    _ = (((u1 + u3) + u6) + (u4 + u2)) + (u7 + u5) := by
        rw [add_assoc (u1 + u3) (u4 + u2) u6, add_comm (u4 + u2) u6,
          ← add_assoc (u1 + u3) u6 (u4 + u2)]

lemma wfMul_assoc : ∀ (t : ℕ) (x y z : WF t),
    wfMul t (wfMul t x y) z = wfMul t x (wfMul t y z)
  | 0, x, y, z => mul_assoc (x : ZMod 2) (y : ZMod 2) (z : ZMod 2)
  | t + 1, (a, b), (c, d), (e, g) => by
    change (wfMul t (wfMul t a c + wfMul t b d) e +
            wfMul t (wfMul t a d + wfMul t b c + wfMul t (wfAlpha t) (wfMul t b d)) g,
            wfMul t (wfMul t a c + wfMul t b d) g +
            wfMul t (wfMul t a d + wfMul t b c + wfMul t (wfAlpha t) (wfMul t b d)) e +
            wfMul t (wfAlpha t)
              (wfMul t (wfMul t a d + wfMul t b c + wfMul t (wfAlpha t) (wfMul t b d)) g)) =
           (wfMul t a (wfMul t c e + wfMul t d g) +
            wfMul t b (wfMul t c g + wfMul t d e + wfMul t (wfAlpha t) (wfMul t d g)),
            wfMul t a (wfMul t c g + wfMul t d e + wfMul t (wfAlpha t) (wfMul t d g)) +
            wfMul t b (wfMul t c e + wfMul t d g) +
            wfMul t (wfAlpha t)
              (wfMul t b (wfMul t c g + wfMul t d e + wfMul t (wfAlpha t) (wfMul t d g))))
    simp only [wfMul_add t, wfAdd_mul t]
    have hrot : ∀ u v : WF t,
        wfMul t (wfMul t (wfAlpha t) u) v = wfMul t (wfAlpha t) (wfMul t u v) :=
      fun u v => wfMul_assoc t (wfAlpha t) u v
    have hrot2 : ∀ u v : WF t,
        wfMul t u (wfMul t (wfAlpha t) v) = wfMul t (wfAlpha t) (wfMul t u v) := by
      intro u v
      rw [← wfMul_assoc t u (wfAlpha t) v, wfMul_comm t u (wfAlpha t), wfMul_assoc t (wfAlpha t) u v]
    simp only [hrot, hrot2, wfMul_assoc t]
    exact Prod.ext (add_rearrange_fst _ _ _ _ _) (add_rearrange_snd _ _ _ _ _ _ _ _)

lemma wfTr_zero : ∀ t : ℕ, wfTr t 0 = 0
  | 0 => rfl
  | t + 1 => by
    change wfTr t (wfMul t (wfAlpha t) 0) = 0
    rw [wfMul_zero_right, wfTr_zero t]

lemma wfTr_add : ∀ (t : ℕ) (x y : WF t), wfTr t (x + y) = wfTr t x + wfTr t y
  | 0, x, y => rfl
  | t + 1, (a1, b1), (a2, b2) => by
    change wfTr t (wfMul t (wfAlpha t) (b1 + b2)) =
      wfTr t (wfMul t (wfAlpha t) b1) + wfTr t (wfMul t (wfAlpha t) b2)
    rw [wfMul_add, wfTr_add t]

lemma wfTr_sq : ∀ (t : ℕ) (x : WF t), wfTr t (wfMul t x x) = wfTr t x
  | 0, x => by
    let x' : ZMod 2 := x
    change x' * x' = x'
    rcases zmod2_eq_zero_or_one x' with rfl | rfl <;> decide
  | t + 1, (a, b) => by
    change wfTr t (wfMul t (wfAlpha t)
      (wfMul t a b + wfMul t b a + wfMul t (wfAlpha t) (wfMul t b b))) =
      wfTr t (wfMul t (wfAlpha t) b)
    rw [wfMul_comm t b a, wf_add_self t (wfMul t a b), zero_add]
    have hsq : wfMul t (wfAlpha t) (wfMul t (wfAlpha t) (wfMul t b b)) =
        wfMul t (wfMul t (wfAlpha t) b) (wfMul t (wfAlpha t) b) := by
      calc wfMul t (wfAlpha t) (wfMul t (wfAlpha t) (wfMul t b b))
          = wfMul t (wfMul t (wfAlpha t) (wfAlpha t)) (wfMul t b b) := (wfMul_assoc t _ _ _).symm
        _ = wfMul t (wfMul t (wfMul t (wfAlpha t) (wfAlpha t)) b) b := (wfMul_assoc t _ b b).symm
        _ = wfMul t (wfMul t (wfAlpha t) (wfMul t (wfAlpha t) b)) b := by
            rw [wfMul_assoc t (wfAlpha t) (wfAlpha t) b]
        _ = wfMul t (wfMul t (wfMul t (wfAlpha t) b) (wfAlpha t)) b := by
            rw [wfMul_comm t (wfAlpha t) (wfMul t (wfAlpha t) b)]
        _ = wfMul t (wfMul t (wfAlpha t) b) (wfMul t (wfAlpha t) b) := wfMul_assoc t _ _ _
    rw [hsq, wfTr_sq t]

lemma wfTr_alpha : ∀ t : ℕ, wfTr t (wfAlpha t) = 1
  | 0 => rfl
  | t + 1 => by
    change wfTr t (wfMul t (wfAlpha t) (wfOne t)) = 1
    rw [wfMul_one_right, wfTr_alpha t]

lemma wfMul_alpha_alphaInv : ∀ t : ℕ, wfMul t (wfAlpha t) (wfAlphaInv t) = wfOne t
  | 0 => by change (1 : ZMod 2) * 1 = 1; decide
  | t + 1 => by
    show (wfMul t 0 (wfAlpha t) + wfMul t (wfOne t) (wfOne t),
          wfMul t 0 (wfOne t) + wfMul t (wfOne t) (wfAlpha t) +
            wfMul t (wfAlpha t) (wfMul t (wfOne t) (wfOne t))) = (wfOne t, 0)
    rw [wfMul_zero_left, zero_add, wfMul_one_left, wfMul_zero_left, zero_add, wfMul_one_left,
      wfMul_one_right, wf_add_self]

lemma wfTr_alphaInv : ∀ t : ℕ, wfTr t (wfAlphaInv t) = 1
  | 0 => rfl
  | t + 1 => by
    change wfTr t (wfMul t (wfAlpha t) (wfOne t)) = 1
    rw [wfMul_one_right, wfTr_alpha t]

lemma wf_quad_irred (t : ℕ) (y : WF t) :
    wfMul t y y + wfMul t (wfAlpha t) y + wfOne t ≠ 0 := by
  intro h0
  let ai := wfAlphaInv t
  let z := wfMul t ai y
  have hmul : wfMul t (wfMul t ai ai) (wfMul t y y + wfMul t (wfAlpha t) y + wfOne t) = 0 := by
    rw [h0, wfMul_zero_right]
  rw [wfMul_add, wfMul_add, wfMul_one_right] at hmul
  have h1 : wfMul t (wfMul t ai ai) (wfMul t y y) = wfMul t z z := by
    dsimp [z]
    calc wfMul t (wfMul t ai ai) (wfMul t y y)
        = wfMul t (wfMul t (wfMul t ai ai) y) y := (wfMul_assoc t _ y y).symm
      _ = wfMul t (wfMul t ai (wfMul t ai y)) y := by rw [wfMul_assoc t ai ai y]
      _ = wfMul t (wfMul t (wfMul t ai y) ai) y := by rw [wfMul_comm t ai (wfMul t ai y)]
      _ = wfMul t (wfMul t ai y) (wfMul t ai y) := wfMul_assoc t _ ai y
  have h2 : wfMul t (wfMul t ai ai) (wfMul t (wfAlpha t) y) = z := by
    dsimp [z]
    calc wfMul t (wfMul t ai ai) (wfMul t (wfAlpha t) y)
        = wfMul t (wfMul t (wfMul t ai ai) (wfAlpha t)) y := (wfMul_assoc t _ _ y).symm
      _ = wfMul t (wfMul t ai (wfMul t ai (wfAlpha t))) y := by rw [wfMul_assoc t ai ai _]
      _ = wfMul t (wfMul t ai (wfOne t)) y := by
          rw [wfMul_comm t ai (wfAlpha t), wfMul_alpha_alphaInv]
      _ = wfMul t ai y := by rw [wfMul_one_right]
  rw [h1, h2] at hmul
  have htr := congrArg (wfTr t) hmul
  rw [wfTr_zero, wfTr_add, wfTr_add, wfTr_sq, wfTr_sq, zmod2_add_self, zero_add,
    wfTr_alphaInv] at htr
  exact one_ne_zero htr

lemma wfMul_eq_zero : ∀ (t : ℕ) (u v : WF t), wfMul t u v = 0 → u = 0 ∨ v = 0
  | 0, u, v, h => by
    let u' : ZMod 2 := u
    let v' : ZMod 2 := v
    change u' * v' = 0 at h
    change u' = 0 ∨ v' = 0
    rcases zmod2_eq_zero_or_one u' with rfl | rfl
    · exact Or.inl rfl
    · rcases zmod2_eq_zero_or_one v' with rfl | rfl
      · exact Or.inr rfl
      · exfalso; exact absurd h (by decide)
  | t + 1, (a, b), (c, d), h => by
    have h1 : wfMul t a c + wfMul t b d = 0 := congrArg Prod.fst h
    have h2 : wfMul t a d + wfMul t b c + wfMul t (wfAlpha t) (wfMul t b d) = 0 :=
      congrArg Prod.snd h
    have hac_eq : wfMul t a c = wfMul t b d := by
      calc wfMul t a c = wfMul t a c + (wfMul t b d + wfMul t b d) := by
            rw [wf_add_self, add_zero]
        _ = (wfMul t a c + wfMul t b d) + wfMul t b d := (add_assoc _ _ _).symm
        _ = wfMul t b d := by rw [h1, zero_add]
    by_cases hb : b = 0
    · subst hb
      rw [wfMul_zero_left] at hac_eq
      rw [wfMul_zero_left, wfMul_zero_left, wfMul_zero_right, add_zero, add_zero] at h2
      by_cases ha : a = 0
      · subst ha; exact Or.inl rfl
      · have hc0 : c = 0 := (wfMul_eq_zero t a c hac_eq).resolve_left ha
        have hd0 : d = 0 := (wfMul_eq_zero t a d h2).resolve_left ha
        subst hc0; subst hd0; exact Or.inr rfl
    · by_cases hd : d = 0
      · subst hd
        rw [wfMul_zero_right] at hac_eq
        rw [wfMul_zero_right, wfMul_zero_right, wfMul_zero_right, zero_add, add_zero] at h2
        have hc0 : c = 0 := (wfMul_eq_zero t b c h2).resolve_left hb
        subst hc0
        exact Or.inr rfl
      · exfalso
        let k := wfMul t b d
        have hk : k ≠ 0 := fun hk0 =>
          (wfMul_eq_zero t b d hk0).elim hb hd
        have hkinj : Function.Injective (fun y : WF t => wfMul t k y) := by
          intro y1 y2 hy
          dsimp at hy
          have hdiff : wfMul t k (y1 + y2) = 0 := by
            rw [wfMul_add, hy, wf_add_self]
          have hy0 : y1 + y2 = 0 := (wfMul_eq_zero t k (y1 + y2) hdiff).resolve_left hk
          calc y1 = y1 + (y2 + y2) := by rw [wf_add_self, add_zero]
            _ = (y1 + y2) + y2 := (add_assoc _ _ _).symm
            _ = y2 := by rw [hy0, zero_add]
        rcases Finite.surjective_of_injective hkinj (wfMul t a d) with ⟨y, hy⟩
        dsimp at hy
        have h3 : wfMul t (wfMul t a d)
            (wfMul t a d + wfMul t b c + wfMul t (wfAlpha t) k) = 0 := by
          dsimp [k]; rw [h2, wfMul_zero_right]
        have hbc_ad : wfMul t (wfMul t a d) (wfMul t b c) = wfMul t k k := by
          calc wfMul t (wfMul t a d) (wfMul t b c)
              = wfMul t (wfMul t (wfMul t a d) b) c := (wfMul_assoc t _ b c).symm
            _ = wfMul t (wfMul t a (wfMul t d b)) c := by rw [wfMul_assoc t a d b]
            _ = wfMul t (wfMul t (wfMul t d b) a) c := by rw [wfMul_comm t a (wfMul t d b)]
            _ = wfMul t (wfMul t d b) (wfMul t a c) := wfMul_assoc t _ a c
            _ = wfMul t k k := by rw [wfMul_comm t d b, hac_eq]
        rw [wfMul_add, wfMul_add, hbc_ad, ← hy] at h3
        have hfact : wfMul t (wfMul t k y) (wfMul t k y) + wfMul t k k +
            wfMul t (wfMul t k y) (wfMul t (wfAlpha t) k) =
            wfMul t (wfMul t k k) (wfMul t y y + wfMul t (wfAlpha t) y + wfOne t) := by
          rw [wfMul_add, wfMul_add, wfMul_one_right]
          have f1 : wfMul t (wfMul t k y) (wfMul t k y) = wfMul t (wfMul t k k) (wfMul t y y) := by
            calc wfMul t (wfMul t k y) (wfMul t k y)
                = wfMul t (wfMul t (wfMul t k y) k) y := (wfMul_assoc t _ k y).symm
              _ = wfMul t (wfMul t k (wfMul t y k)) y := by rw [wfMul_assoc t k y k]
              _ = wfMul t (wfMul t k (wfMul t k y)) y := by rw [wfMul_comm t y k]
              _ = wfMul t (wfMul t (wfMul t k k) y) y := by rw [← wfMul_assoc t k k y]
              _ = wfMul t (wfMul t k k) (wfMul t y y) := wfMul_assoc t _ y y
          have f2 : wfMul t (wfMul t k y) (wfMul t (wfAlpha t) k) =
              wfMul t (wfMul t k k) (wfMul t (wfAlpha t) y) := by
            calc wfMul t (wfMul t k y) (wfMul t (wfAlpha t) k)
                = wfMul t (wfMul t k y) (wfMul t k (wfAlpha t)) := by
                    rw [wfMul_comm t (wfAlpha t) k]
              _ = wfMul t (wfMul t (wfMul t k y) k) (wfAlpha t) := (wfMul_assoc t _ k _).symm
              _ = wfMul t (wfMul t k (wfMul t y k)) (wfAlpha t) := by rw [wfMul_assoc t k y k]
              _ = wfMul t (wfMul t k (wfMul t k y)) (wfAlpha t) := by rw [wfMul_comm t y k]
              _ = wfMul t (wfMul t (wfMul t k k) y) (wfAlpha t) := by rw [← wfMul_assoc t k k y]
              _ = wfMul t (wfMul t k k) (wfMul t y (wfAlpha t)) := wfMul_assoc t _ y _
              _ = wfMul t (wfMul t k k) (wfMul t (wfAlpha t) y) := by
                    rw [wfMul_comm t y (wfAlpha t)]
          rw [f1, f2, add_assoc, add_comm (wfMul t k k), ← add_assoc]
        rw [hfact] at h3
        have hkk : wfMul t k k ≠ 0 := fun h0 => (wfMul_eq_zero t k k h0).elim hk hk
        have hq0 := (wfMul_eq_zero t _ _ h3).resolve_left hkk
        exact wf_quad_irred t y hq0

lemma wfExists_mul_eq {t : ℕ} {d : WF t} (hd : d ≠ 0) (rhs : WF t) :
    ∃ x : WF t, wfMul t d x = rhs := by
  have hinj : Function.Injective (fun x : WF t => wfMul t d x) := by
    intro x1 x2 hx
    dsimp at hx
    have hdiff : wfMul t d (x1 + x2) = 0 := by
      rw [wfMul_add, hx, wf_add_self]
    have hx0 : x1 + x2 = 0 := (wfMul_eq_zero t d (x1 + x2) hdiff).resolve_left hd
    calc x1 = x1 + (x2 + x2) := by rw [wf_add_self, add_zero]
      _ = (x1 + x2) + x2 := (add_assoc _ _ _).symm
      _ = x2 := by rw [hx0, zero_add]
  exact Finite.surjective_of_injective hinj rhs

/-! ### Kaikkonen-Rosendahl `[51, 41]_2` (`R = 2`) + 2 Zero Columns (`53`-Column P2-Distinct Base) -/

def kr53MaskNat : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 438 | 11 => 403 | 12 => 460 | 13 => 391 | 14 => 502
  | 15 => 247 | 16 => 366 | 17 => 320 | 18 => 60 | 19 => 662
  | 20 => 559 | 21 => 771 | 22 => 897 | 23 => 869 | 24 => 285
  | 25 => 419 | 26 => 628 | 27 => 754 | 28 => 596 | 29 => 86
  | 30 => 15 | 31 => 65 | 32 => 855 | 33 => 520 | 34 => 52
  | 35 => 809 | 36 => 653 | 37 => 797 | 38 => 981 | 39 => 297
  | 40 => 983 | 41 => 183 | 42 => 1004 | 43 => 738 | 44 => 572
  | 45 => 173 | 46 => 846 | 47 => 341 | 48 => 742 | 49 => 881
  | 50 => 212 | _ => 0

def vecOfMask10 (m : ℕ) : 𝔽₂ 10 :=
  fun b => if m.testBit b.val then 1 else 0

def bit01 (x : ZMod 2) : ℕ := if x = 1 then 1 else 0

lemma bit01_le_one (x : ZMod 2) : bit01 x ≤ 1 := by
  dsimp [bit01]; split_ifs <;> omega

def maskOfVec10 (s : 𝔽₂ 10) : ℕ :=
  bit01 (s 0) + 2 * (bit01 (s 1) + 2 * (bit01 (s 2) + 2 * (bit01 (s 3) +
  2 * (bit01 (s 4) + 2 * (bit01 (s 5) + 2 * (bit01 (s 6) + 2 * (bit01 (s 7) +
  2 * (bit01 (s 8) + 2 * bit01 (s 9)))))))))

lemma maskOfVec10_lt (s : 𝔽₂ 10) : maskOfVec10 s < 1024 := by
  have b0 := bit01_le_one (s 0); have b1 := bit01_le_one (s 1)
  have b2 := bit01_le_one (s 2); have b3 := bit01_le_one (s 3)
  have b4 := bit01_le_one (s 4); have b5 := bit01_le_one (s 5)
  have b6 := bit01_le_one (s 6); have b7 := bit01_le_one (s 7)
  have b8 := bit01_le_one (s 8); have b9 := bit01_le_one (s 9)
  unfold maskOfVec10
  omega

lemma vecOfMask10_xor (m1 m2 : ℕ) :
    vecOfMask10 (m1 ^^^ m2) = vecOfMask10 m1 + vecOfMask10 m2 := by
  ext b
  simp only [vecOfMask10, Nat.testBit_xor, Pi.add_apply]
  cases m1.testBit b.val <;> cases m2.testBit b.val <;> decide

private lemma testBit_add_two_mul_zero {a r : ℕ} (ha : a ≤ 1) :
    (a + 2 * r).testBit 0 = (a == 1) := by
  rw [Nat.testBit_zero]
  have hmod : (a + 2 * r) % 2 = a := by omega
  rw [hmod]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> rfl

private lemma testBit_add_two_mul_succ {a r k : ℕ} (ha : a ≤ 1) :
    (a + 2 * r).testBit (k + 1) = r.testBit k := by
  rw [Nat.testBit_succ]
  have hdiv : (a + 2 * r) / 2 = r := by omega
  rw [hdiv]

lemma vecOfMask10_maskOfVec10 (s : 𝔽₂ 10) : vecOfMask10 (maskOfVec10 s) = s := by
  have b0 := bit01_le_one (s 0); have b1 := bit01_le_one (s 1)
  have b2 := bit01_le_one (s 2); have b3 := bit01_le_one (s 3)
  have b4 := bit01_le_one (s 4); have b5 := bit01_le_one (s 5)
  have b6 := bit01_le_one (s 6); have b7 := bit01_le_one (s 7)
  have b8 := bit01_le_one (s 8); have b9 := bit01_le_one (s 9)
  have hbit_eq : ∀ x : ZMod 2, (if (bit01 x == 1) = true then (1 : ZMod 2) else 0) = x := by
    intro x
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
  ext ⟨i, hi⟩
  dsimp [vecOfMask10, maskOfVec10]
  match i with
  | 0 => rw [testBit_add_two_mul_zero b0]; exact hbit_eq (s 0)
  | 1 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_zero b1]; exact hbit_eq (s 1)
  | 2 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_succ b1, testBit_add_two_mul_zero b2]
         exact hbit_eq (s 2)
  | 3 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_succ b1, testBit_add_two_mul_succ b2,
           testBit_add_two_mul_zero b3]; exact hbit_eq (s 3)
  | 4 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_succ b1, testBit_add_two_mul_succ b2,
           testBit_add_two_mul_succ b3, testBit_add_two_mul_zero b4]; exact hbit_eq (s 4)
  | 5 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_succ b1, testBit_add_two_mul_succ b2,
           testBit_add_two_mul_succ b3, testBit_add_two_mul_succ b4, testBit_add_two_mul_zero b5]
         exact hbit_eq (s 5)
  | 6 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_succ b1, testBit_add_two_mul_succ b2,
           testBit_add_two_mul_succ b3, testBit_add_two_mul_succ b4, testBit_add_two_mul_succ b5,
           testBit_add_two_mul_zero b6]; exact hbit_eq (s 6)
  | 7 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_succ b1, testBit_add_two_mul_succ b2,
           testBit_add_two_mul_succ b3, testBit_add_two_mul_succ b4, testBit_add_two_mul_succ b5,
           testBit_add_two_mul_succ b6, testBit_add_two_mul_zero b7]; exact hbit_eq (s 7)
  | 8 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_succ b1, testBit_add_two_mul_succ b2,
           testBit_add_two_mul_succ b3, testBit_add_two_mul_succ b4, testBit_add_two_mul_succ b5,
           testBit_add_two_mul_succ b6, testBit_add_two_mul_succ b7, testBit_add_two_mul_zero b8]
         exact hbit_eq (s 8)
  | 9 => rw [testBit_add_two_mul_succ b0, testBit_add_two_mul_succ b1, testBit_add_two_mul_succ b2,
           testBit_add_two_mul_succ b3, testBit_add_two_mul_succ b4, testBit_add_two_mul_succ b5,
           testBit_add_two_mul_succ b6, testBit_add_two_mul_succ b7, testBit_add_two_mul_succ b8]
         have h9 : (bit01 (s 9)).testBit 0 = (bit01 (s 9) == 1) := by
           simpa using testBit_add_two_mul_zero (r := 0) b9
         rw [h9]; exact hbit_eq (s 9)
  | _ + 10 => omega

private def kr53Packed : ℕ :=
  0xad884eca3a84c18b60ba94d0a0538998554f68d6c8c47b0c6d8a81a80ceaa1294f992a8268bc085c7a8350cac89a2a60a038cf983c6d9db99e50ea1e981a00a01980a02a57982a92c27b87911a85ae7b0eca5b57a04c6998484cbd368a5867d69d384a59250bb0da9db8f68cbeb289896a55c2f6d1c97b65b0bb55a9fa86859a658c750dbdbc11cb19e464970e58580fb19a639476d084bcae50a70ca064c898699f2c95cf58491884d796908ad0613b0a583c10349c4f582b6358168ecd65808ddc5e9dcb1190ebd4c43b6680558fc42688c41b92acbc40511b855c3a878127978c68df5c1850acd5c08a0a665c24ce803b8494695faa94cc5d281ea07800801708802b10c45c0ab80ceec52b8195db82718851804b835c56ca5467d590c4495526cc945b0890a7108c4caa895a56653691757614c46c5f508acc8c2b568c1c0c9c98c0c5d8de5c67d754598f8c34ca94190b609940a8f690942b9d80681f943ace54495e4cdc0eb9fb8694479554390d8c58485429d44cb6cecd554054124884fa2779b9e6c946c3b5cb8a3c96c254e6876c0ac4a986c1590c03b99a8894eac3c1ecacc00ac28ccc01ac0c0280aac18cead2b8bca191dc12b5a50fa084c69887075ca6c594c80d54c6d290691fb0fa18b8d998c4ac05aa780ba5aac5591753a61959c4cb079908cba10b8ea494c554aadd7db6c6912c1d5078cd905a9194a4d25cc9d6c1fc06b6175b70fac680e6558ca4c390461680c94d793a544c0cd39914c15ce4c2b6c54b90194bce4900b298d9902847c4e4c490354d68fb8c588247a8b9e0b1f68379a90f75461758e6816807059506c7c486825067d4550c58a8db1d8d1712ba7c075c868498aac7a0a89cb5b85d95170379ca8aca4c67808701700685b9898dc29702a99b8858c9d7c2d81885f8468d098ba5b704551c937c9246504b01b00489b53a64810b0258acab7dab03b1ecb0c51bd7cd4500501b045029d58c8845503c9b5d1c6f98e656a0e245c50615948b05a0ca8e98c8448114c7acf70651258bc0f244505b919078425d084184024385e58d6cf242548241240843ae5383ca7c64c2599478e88c3802866963815d33826d548c95b407b51305b2860fb26917c53384c15aa16467d9ad574aa219cf9a13048db920a50b93a09385bc7c882c67cb74db2ac23301300cccae348ec983023467cd74b30378c88e8134478d3283b16b9b48dc9078aa9c280386ae0281644282c20b5848b594b48799643a589c7c2e64228481b923cd964064174e652a6760778b2c374c40fa9a2c2285553c91ccb2c02c19643439157cc30695348a85678dccd340341b6734288a5892079dd4048dc491a4ca93c61814695387bc58916d6bacc493cd400cd0857401b204029c69dfc164035c93cbad6c8ab4c445860c54bc37d8b4e890b179a4bc1748cefbc0c8d490bc2444791405c6c3077585d495c443c8bba1bc4442993441440206b15b4b6054883ccb9a9c4750ae6287ae8888c26954717a4d7d04069c25549c1b4d8c99c099b9dea1ba4b647c8e9c3205601a9b949600b4ab9c602c8c593751603a592c7798697204788b59604916855c2a9c52033478d4c5a2025492012004463c3a2340b9a3b5d85b91a78fa463c03c1c853c26c9aa5c56a95c21b46b5f60eae140dc923c4c099cc5d6bcaac9a5dca29ceb2b6d4c83c9ec2c91c40a3c5c81c80a1544bbcd60cc82b96b1b65030848fa25c149a544dbcbaa3c8488f7137c71c6a43658b44487aa09cb513a5e3c6a40a41887a42a17b24997b419cdcedb4060ab13b428d6a4471bb43c6664840c74f1c59ca853c6a956ba660dbcc40ea454c9c9fc862c8c1ab521c478760bb4544ca529d9a971c33486da9211c2a621c11c0cc791b8e07d248671430acad9573c774589f886610c5538dc1364c408a96c65c247529d1b1cba35d538b6d3ca989d7c518530b74361185c694b4f79dc63740a16bc8741ba57427c41847867deb958d734c9607c31839d07447c21827c11811807c0c6e481480883bd038caa6482a4788188048379281734a882785450b47484b978d59c8143854c602ca142c8f141140cc5784955608485913b69ba01037dd74664a102b14101100cc4cde7807810c27820c10c0cc3783081080cc2040cc1cc0d33

private def kr53EntryOk (m entry : ℕ) : Bool :=
  let i := entry % 64
  let j := (entry / 64) % 64
  (i < 53) && (j < 53) && (i != j) && ((kr53MaskNat i ^^^ kr53MaskNat j) == m)

private def kr53Verify : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, m, tbl => kr53EntryOk m tbl && kr53Verify k (m + 1) (tbl / 4096)

private lemma kr53Verify_1024 : kr53Verify 1024 0 kr53Packed = true := by decide

private lemma kr53Verify_sound :
    ∀ (k d m tbl : ℕ), d < k → kr53Verify k m tbl = true →
      kr53EntryOk (m + d) (tbl / 4096 ^ d) = true
  | 0, _, _, _, hd, _ => absurd hd (Nat.not_lt_zero _)
  | k + 1, 0, m, tbl, _, hok => by
    simp only [kr53Verify, Bool.and_eq_true] at hok
    simpa using hok.1
  | k + 1, d + 1, m, tbl, hd, hok => by
    simp only [kr53Verify, Bool.and_eq_true] at hok
    have hd' : d < k := Nat.lt_of_succ_lt_succ hd
    have ih := kr53Verify_sound k d (m + 1) (tbl / 4096) hd' hok.2
    have hm : m + 1 + d = m + (d + 1) := by omega
    have hdiv : tbl / 4096 / 4096 ^ d = tbl / 4096 ^ (d + 1) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rw [hm, hdiv] at ih
    exact ih

def kr53Col (i : Fin 53) : 𝔽₂ 10 :=
  vecOfMask10 (kr53MaskNat i.val)

theorem kr53_p2_distinct (s : 𝔽₂ 10) :
    ∃ i j : Fin 53, i ≠ j ∧ kr53Col i + kr53Col j = s := by
  let m := maskOfVec10 s
  have hm : m < 1024 := maskOfVec10_lt s
  have hok0 := kr53Verify_sound 1024 m 0 kr53Packed hm kr53Verify_1024
  rw [Nat.zero_add] at hok0
  let entry := kr53Packed / 4096 ^ m
  change kr53EntryOk m entry = true at hok0
  simp only [kr53EntryOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hok0
  rcases hok0 with ⟨⟨⟨hi, hj⟩, hne⟩, hxor⟩
  refine ⟨⟨entry % 64, hi⟩, ⟨(entry / 64) % 64, hj⟩,
    fun heq => hne (congrArg Fin.val heq), ?_⟩
  dsimp [kr53Col]
  rw [← vecOfMask10_xor, hxor, vecOfMask10_maskOfVec10]

/-! ### Vandermonde Lifting over `WF t` (`t ≥ 3`) & Unconditional Bounds on `f 2` and `f_tilde 2` -/

lemma card_wf_ge_53 {t : ℕ} (ht : 3 ≤ t) : 53 ≤ 2 ^ (2 ^ t) := by
  have h2t : 8 ≤ 2 ^ t := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  calc 53 ≤ 256 := by decide
    _ = 2 ^ 8 := by decide
    _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by decide) h2t

noncomputable def wfIdxEquiv (t : ℕ) : Fin (53 * 2 ^ (2 ^ t)) ≃ Fin 53 × WF t :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin 53))
    (Fintype.equivFinOfCardEq (wfCard t)).symm)

noncomputable def wfScalarEmb {t : ℕ} (ht : 3 ≤ t) : Fin 53 ↪ WF t :=
  (Fin.castLEEmb (card_wf_ge_53 ht)).trans (Fintype.equivFinOfCardEq (wfCard t)).symm.toEmbedding

noncomputable def krLiftMap {t : ℕ} (ht : 3 ≤ t) :
    𝔽₂ (53 * 2 ^ (2 ^ t)) →ₗ[ZMod 2] 𝔽₂ 10 × WF t × WF t where
  toFun x :=
    ∑ k : Fin (53 * 2 ^ (2 ^ t)),
      let iu := wfIdxEquiv t k
      (x k • kr53Col iu.1, x k • iu.2, x k • wfMul t (wfScalarEmb ht iu.1) iu.2)
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Prod.mk_add_mk, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum,
      Prod.smul_mk]

lemma krLiftMap_single {t : ℕ} (ht : 3 ≤ t) (i : Fin 53) (u : WF t) :
    krLiftMap ht (Pi.single ((wfIdxEquiv t).symm (i, u)) (1 : ZMod 2)) =
      (kr53Col i, u, wfMul t (wfScalarEmb ht i) u) := by
  classical
  let k0 := (wfIdxEquiv t).symm (i, u)
  simp only [krLiftMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single k0]
  · simp [k0]
  · intro k _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hk0
    exact absurd (Finset.mem_univ k0) hk0

lemma hammingNorm_pair_le_two {n : ℕ} (k1 k2 : Fin n) :
    hammingNorm ((Pi.single k1 (1 : ZMod 2) + Pi.single k2 (1 : ZMod 2) : 𝔽₂ n)) ≤ 2 := by
  classical
  let v : 𝔽₂ n := Pi.single k1 1 + Pi.single k2 1
  have hsub : (Finset.univ.filter (fun j : Fin n => v j ≠ 0)) ⊆ {k1, k2} := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    have h0 : v j = 0 := by
      simp [v, Pi.single_eq_of_ne hnot.1, Pi.single_eq_of_ne hnot.2]
    exact (Finset.mem_filter.mp hj).2 h0
  calc hammingNorm v
      ≤ ({k1, k2} : Finset (Fin n)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

lemma krLiftMap_weight2_surj {t : ℕ} (ht : 3 ≤ t) (target : 𝔽₂ 10 × WF t × WF t) :
    ∃ δ : 𝔽₂ (53 * 2 ^ (2 ^ t)), δ ∈ hammingBall (53 * 2 ^ (2 ^ t)) 2 ∧
      krLiftMap ht δ = target := by
  classical
  rcases target with ⟨s, u, v⟩
  rcases kr53_p2_distinct s with ⟨i, j, hij, hs⟩
  let ai := wfScalarEmb ht i
  let aj := wfScalarEmb ht j
  have haij : ai + aj ≠ 0 := by
    intro h0
    have heq : ai = aj := by
      calc ai = ai + (aj + aj) := by rw [wf_add_self, add_zero]
        _ = (ai + aj) + aj := (add_assoc _ _ _).symm
        _ = aj := by rw [h0, zero_add]
    exact hij ((wfScalarEmb ht).injective heq)
  rcases wfExists_mul_eq haij (v + wfMul t aj u) with ⟨x, hx⟩
  let y := u + x
  let k1 := (wfIdxEquiv t).symm (i, x)
  let k2 := (wfIdxEquiv t).symm (j, y)
  let δ : 𝔽₂ (53 * 2 ^ (2 ^ t)) := Pi.single k1 1 + Pi.single k2 1
  refine ⟨δ, hammingNorm_pair_le_two k1 k2, ?_⟩
  dsimp [δ]
  rw [map_add, krLiftMap_single, krLiftMap_single]
  have hxy : x + y = u := by
    dsimp [y]
    calc x + (u + x) = u + (x + x) := add_left_comm x u x
      _ = u := by rw [wf_add_self, add_zero]
  have hv : wfMul t ai x + wfMul t aj y = v := by
    dsimp [y]
    rw [wfMul_add]
    calc wfMul t ai x + (wfMul t aj u + wfMul t aj x)
        = (wfMul t ai x + wfMul t aj x) + wfMul t aj u := by
            rw [add_comm (wfMul t aj u) (wfMul t aj x), ← add_assoc]
      _ = wfMul t (ai + aj) x + wfMul t aj u := by rw [wfAdd_mul]
      _ = (v + wfMul t aj u) + wfMul t aj u := by rw [hx]
      _ = v + (wfMul t aj u + wfMul t aj u) := add_assoc _ _ _
      _ = v := by rw [wf_add_self, add_zero]
  simp only [Prod.mk_add_mk, hs, hxy, hv]

lemma isCoveringSubspace_krLift {t : ℕ} (ht : 3 ≤ t) :
    IsCoveringSubspace (53 * 2 ^ (2 ^ t)) 2 (LinearMap.ker (krLiftMap ht)) := by
  classical
  unfold IsCoveringSubspace
  ext x
  simp only [Set.mem_univ, iff_true]
  rcases krLiftMap_weight2_surj ht (krLiftMap ht x) with ⟨δ, hδ, hmap⟩
  refine ⟨x - δ, ?_, δ, hδ, sub_add_cancel x δ⟩
  rw [LinearMap.mem_ker, map_sub, hmap, sub_self]

lemma minDensity_krLift_le {t : ℕ} (ht : 3 ≤ t) :
    minDensity (53 * 2 ^ (2 ^ t)) 2 ≤
      (Nat.card (hammingBall (53 * 2 ^ (2 ^ t)) 2) : ℝ≥0∞) /
        ((1024 * (2 ^ (2 ^ t)) * (2 ^ (2 ^ t)) : ℕ) : ℝ≥0∞) := by
  let q := 2 ^ (2 ^ t)
  let V := LinearMap.ker (krLiftMap ht)
  have hsurj : Function.Surjective (krLiftMap ht) := fun y =>
    let ⟨δ, _, hδ⟩ := krLiftMap_weight2_surj ht y; ⟨δ, hδ⟩
  have hcard_mul := natCard_ker_mul_eq (krLiftMap ht) hsurj
  have hcod : Fintype.card (𝔽₂ 10 × WF t × WF t) = 1024 * q * q := by
    rw [Fintype.card_prod, Fintype.card_prod, fintypeCard_F2, wfCard, wfCard]
    dsimp [q]
    have h10 : 2 ^ 10 = 1024 := by decide
    rw [h10, ← Nat.mul_assoc]
  rw [hcod, fintypeCard_F2] at hcard_mul
  calc minDensity (53 * q) 2
      ≤ (Nat.card V : ℝ≥0∞) * (Nat.card (hammingBall (53 * q) 2) : ℝ≥0∞) /
          (2 ^ (53 * q) : ℝ≥0∞) :=
        iInf₂_le V (isCoveringSubspace_krLift ht)
    _ = (Nat.card (hammingBall (53 * q) 2) : ℝ≥0∞) / ((1024 * q * q : ℕ) : ℝ≥0∞) := by
        have h2pow : (2 ^ (53 * q) : ℝ≥0∞) = (Nat.card V : ℝ≥0∞) * ((1024 * q * q : ℕ) : ℝ≥0∞) := by
          have hc : ((2 ^ (53 * q) : ℕ) : ℝ≥0∞) = ((Nat.card V * (1024 * q * q) : ℕ) : ℝ≥0∞) :=
            congrArg Nat.cast hcard_mul.symm
          simpa using hc
        have hV_ne0 : (Nat.card V : ℝ≥0∞) ≠ 0 := by
          intro h0
          have : (2 ^ (53 * q) : ℝ≥0∞) = 0 := by rw [h2pow, h0, zero_mul]
          exact two_pow_ennreal_ne_zero _ this
        have hV_netop : (Nat.card V : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        rw [h2pow, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hV_ne0) (Or.inl hV_netop),
          mul_assoc (Nat.card V : ℝ≥0∞)⁻¹,
          ← mul_assoc ((1024 * q * q : ℕ) : ℝ≥0∞)⁻¹,
          mul_comm ((1024 * q * q : ℕ) : ℝ≥0∞)⁻¹ (Nat.card V : ℝ≥0∞),
          mul_assoc (Nat.card V : ℝ≥0∞)⁻¹,
          ← mul_assoc (Nat.card V : ℝ≥0∞)⁻¹ (Nat.card V : ℝ≥0∞),
          ENNReal.inv_mul_cancel hV_ne0 hV_netop, one_mul, ← ENNReal.div_eq_inv_mul]

lemma minDensity_krLift_le_sharp {t : ℕ} (ht : 3 ≤ t) :
    minDensity (53 * 2 ^ (2 ^ t)) 2 ≤
      (((2809 : ℝ≥0) / 2048 + 1 / ((32 * 2 ^ (2 ^ t) : ℕ) : ℝ≥0)) : ℝ≥0∞) := by
  let q := 2 ^ (2 ^ t)
  have hq : 256 ≤ q := by
    have h2 : 8 ≤ 2 ^ t := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    calc 256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by decide) h2
  have hbase := minDensity_krLift_le ht
  have hnat : 2 * Nat.card (hammingBall (53 * q) 2) ≤ 2809 * q * q + 64 * q := by
    have h2 := two_mul_card_hammingBall_two (53 * q)
    have hsq : 53 * q * (53 * q) = 2809 * (q * q) := by
      calc 53 * q * (53 * q) = 53 * (q * (53 * q)) := Nat.mul_assoc 53 q (53 * q)
        _ = 53 * (53 * (q * q)) := by rw [← Nat.mul_assoc q 53 q, Nat.mul_comm q 53, Nat.mul_assoc 53 q q]
        _ = (53 * 53) * (q * q) := (Nat.mul_assoc 53 53 (q * q)).symm
        _ = 2809 * (q * q) := by rfl
    rw [Nat.mul_add (53 * q) (53 * q) 1, Nat.mul_one, hsq, ← Nat.mul_assoc 2809 q q] at h2
    omega
  have hrat : ((Nat.card (hammingBall (53 * q) 2) : ℝ≥0) / ((1024 * q * q : ℕ) : ℝ≥0)) ≤
      (2809 : ℝ≥0) / 2048 + 1 / ((32 * q : ℕ) : ℝ≥0) := by
    have hq_pos : (0 : ℝ≥0) < (q : ℝ≥0) := by exact_mod_cast (by omega : 0 < q)
    have h32_pos : (0 : ℝ≥0) < ((32 * q : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 0 < 32 * q)
    have h1024_pos : (0 : ℝ≥0) < ((1024 * q * q : ℕ) : ℝ≥0) := by
      have hp : 0 < 1024 * q * q := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      exact_mod_cast hp
    have h2048_pos : (0 : ℝ≥0) < (2048 : ℝ≥0) := by exact_mod_cast (by decide : 0 < 2048)
    rw [div_add_div _ _ (ne_of_gt h2048_pos) (ne_of_gt h32_pos),
      div_le_div_iff₀ h1024_pos (mul_pos h2048_pos h32_pos)]
    have hmul_nat : Nat.card (hammingBall (53 * q) 2) * (2048 * (32 * q)) ≤
        (2809 * (32 * q) + 2048 * 1) * (1024 * q * q) := by
      have hfactor1 : Nat.card (hammingBall (53 * q) 2) * (2048 * (32 * q)) =
          (2 * Nat.card (hammingBall (53 * q) 2)) * (32768 * q) := by
        calc Nat.card (hammingBall (53 * q) 2) * (2048 * (32 * q))
            = Nat.card (hammingBall (53 * q) 2) * ((2 * 32768) * q) := by
                rw [← Nat.mul_assoc 2048 32 q]; rfl
          _ = Nat.card (hammingBall (53 * q) 2) * (2 * (32768 * q)) := by
                rw [Nat.mul_assoc 2 32768 q]
          _ = (Nat.card (hammingBall (53 * q) 2) * 2) * (32768 * q) :=
                (Nat.mul_assoc _ 2 _).symm
          _ = (2 * Nat.card (hammingBall (53 * q) 2)) * (32768 * q) := by
                rw [Nat.mul_comm _ 2]
      have hfactor2 : (2809 * q * q + 64 * q) * (32768 * q) =
          (2809 * (32 * q) + 2048 * 1) * (1024 * q * q) := by
        have h32k : 32768 * q = 32 * (1024 * q) := by
          rw [← Nat.mul_assoc 32 1024 q]
        have h1024qq : 1024 * q * q = q * (1024 * q) := Nat.mul_comm (1024 * q) q
        rw [h32k, h1024qq, ← Nat.mul_assoc (2809 * q * q + 64 * q) 32 (1024 * q),
          ← Nat.mul_assoc (2809 * (32 * q) + 2048 * 1) q (1024 * q)]
        congr 1
        rw [Nat.add_mul, Nat.add_mul]
        have hL1 : 2809 * q * q * 32 = 2809 * (32 * q) * q := by
          calc 2809 * q * q * 32 = 2809 * (q * (q * 32)) := by simp only [Nat.mul_assoc]
            _ = 2809 * (q * (32 * q)) := by rw [Nat.mul_comm q 32]
            _ = 2809 * (32 * (q * q)) := by rw [Nat.mul_left_comm q 32 q]
            _ = 2809 * (32 * q) * q := by simp only [Nat.mul_assoc]
        have hL2 : 64 * q * 32 = 2048 * 1 * q := by
          calc 64 * q * 32 = 64 * (q * 32) := Nat.mul_assoc 64 q 32
            _ = 64 * (32 * q) := by rw [Nat.mul_comm q 32]
            _ = (64 * 32) * q := (Nat.mul_assoc 64 32 q).symm
            _ = 2048 * 1 * q := rfl
        rw [hL1, hL2]
      rw [hfactor1, ← hfactor2]
      exact Nat.mul_le_mul_right _ hnat
    exact_mod_cast hmul_nat
  have hcast1 : (Nat.card (hammingBall (53 * q) 2) : ℝ≥0∞) / ((1024 * q * q : ℕ) : ℝ≥0∞) =
      (((Nat.card (hammingBall (53 * q) 2) : ℝ≥0) / ((1024 * q * q : ℕ) : ℝ≥0)) : ℝ≥0∞) := by
    have hne : ((1024 * q * q : ℕ) : ℝ≥0) ≠ 0 := by
      have hp : 0 < 1024 * q * q := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      exact ne_of_gt (by exact_mod_cast hp)
    rw [ENNReal.coe_div hne]
    simp
  refine hbase.trans ?_
  dsimp [q] at hcast1 hrat
  rw [hcast1, ENNReal.coe_le_coe]
  exact hrat

private lemma id_lt_two_pow_add_three (N : ℕ) : N < 2 ^ (N + 3) := by
  induction N with
  | zero => decide
  | succ k ih =>
    have hp : 2 ^ (k + 4) = 2 ^ (k + 3) * 2 := Nat.pow_succ 2 (k + 3)
    omega

private lemma id_le_kr_len (N : ℕ) : N ≤ 53 * 2 ^ (2 ^ (N + 3)) := by
  have h1 := id_lt_two_pow_add_three N
  have h2 : 2 ^ (N + 3) ≤ 2 ^ (2 ^ (N + 3)) := Nat.le_of_lt Nat.lt_two_pow_self
  omega

/-- Sharp unconditional Kaikkonen-Rosendahl + Wiedemann-tower upper bound
`f 2 ≤ 2809 / 2048 = 1.37158203125 < 1.4238`. -/
theorem green_40_f_two_le_2809_div_2048 : f 2 ≤ (2809 : ℝ≥0∞) / 2048 := by
  have hfor : ∀ k : ℕ, f 2 ≤
      (((2809 : ℝ≥0) / 2048 + 1 / ((32 * 2 ^ (2 ^ (k + 3)) : ℕ) : ℝ≥0)) : ℝ≥0∞) := by
    intro k
    unfold f
    rw [Filter.liminf_eq]
    refine sSup_le fun a ha => ?_
    rcases Filter.eventually_atTop.mp ha with ⟨N, hN⟩
    let t := max (N + 3) (k + 3)
    have ht3 : 3 ≤ t := by omega
    have hNt : N ≤ 53 * 2 ^ (2 ^ t) := by
      calc N ≤ 53 * 2 ^ (2 ^ (N + 3)) := id_le_kr_len N
        _ ≤ 53 * 2 ^ (2 ^ t) := Nat.mul_le_mul_left 53
            (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
    have hkt : (32 * 2 ^ (2 ^ (k + 3)) : ℕ) ≤ 32 * 2 ^ (2 ^ t) :=
      Nat.mul_le_mul_left 32
        (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
    have hpos_k : (0 : ℝ≥0) < ((32 * 2 ^ (2 ^ (k + 3)) : ℕ) : ℝ≥0) := by
      have hp : 0 < 32 * 2 ^ (2 ^ (k + 3)) :=
        Nat.mul_pos (by decide) (Nat.two_pow_pos _)
      exact_mod_cast hp
    have hdiv_nn : (1 : ℝ≥0) / ((32 * 2 ^ (2 ^ t) : ℕ) : ℝ≥0) ≤
        1 / ((32 * 2 ^ (2 ^ (k + 3)) : ℕ) : ℝ≥0) :=
      one_div_le_one_div_of_le hpos_k (by exact_mod_cast hkt)
    have hmono : (((2809 : ℝ≥0) / 2048 + 1 / ((32 * 2 ^ (2 ^ t) : ℕ) : ℝ≥0)) : ℝ≥0∞) ≤
        (((2809 : ℝ≥0) / 2048 + 1 / ((32 * 2 ^ (2 ^ (k + 3)) : ℕ) : ℝ≥0)) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (add_le_add_left hdiv_nn _)
    exact (hN _ hNt).trans ((minDensity_krLift_le_sharp ht3).trans hmono)
  have hfin : f 2 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hfor 0)
  lift f 2 to ℝ≥0 using hfin with y hy
  have hc : (2809 : ℝ≥0∞) / 2048 = (((2809 : ℝ≥0) / 2048 : ℝ≥0) : ℝ≥0∞) := by
    have h2048 : ((2048 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    rw [Nat.cast_ofNat] at h2048
    rw [ENNReal.coe_div h2048, ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [hc, ENNReal.coe_le_coe]
  by_contra hgt
  push Not at hgt
  let δ : ℝ≥0 := y - (2809 : ℝ≥0) / 2048
  have hδ : 0 < δ := tsub_pos_of_lt hgt
  obtain ⟨M, hM⟩ := Archimedean.arch (1 : ℝ≥0) hδ
  rw [nsmul_eq_mul] at hM
  have hstep := hfor M
  rw [← hy, ENNReal.coe_le_coe] at hstep
  have hsub_le : δ ≤ 1 / ((32 * 2 ^ (2 ^ (M + 3)) : ℕ) : ℝ≥0) :=
    tsub_le_iff_left.mpr (by simpa [add_comm] using hstep)
  have hden_pos : (0 : ℝ≥0) < ((32 * 2 ^ (2 ^ (M + 3)) : ℕ) : ℝ≥0) := by
    have hp : 0 < 32 * 2 ^ (2 ^ (M + 3)) :=
      Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    exact_mod_cast hp
  have hmul_le : ((32 * 2 ^ (2 ^ (M + 3)) : ℕ) : ℝ≥0) * δ ≤ 1 := by
    calc ((32 * 2 ^ (2 ^ (M + 3)) : ℕ) : ℝ≥0) * δ
        ≤ ((32 * 2 ^ (2 ^ (M + 3)) : ℕ) : ℝ≥0) * (1 / ((32 * 2 ^ (2 ^ (M + 3)) : ℕ) : ℝ≥0)) :=
          mul_le_mul_of_nonneg_left hsub_le (zero_le _)
      _ = 1 := mul_one_div_cancel (ne_of_gt hden_pos)
  have hM_lt_nat : M < 32 * 2 ^ (2 ^ (M + 3)) := by
    have h1 := id_lt_two_pow_add_three M
    have h2 : 2 ^ (M + 3) ≤ 2 ^ (2 ^ (M + 3)) := Nat.le_of_lt Nat.lt_two_pow_self
    omega
  have hM_lt : (M : ℝ≥0) * δ < ((32 * 2 ^ (2 ^ (M + 3)) : ℕ) : ℝ≥0) * δ :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hM_lt_nat) hδ
  exact not_lt_of_ge hmul_le (hM.trans_lt hM_lt)

lemma nnrat_14238_eq : (1.4238 : ℚ≥0) = (14238 : ℚ≥0) / (10 ^ 4 : ℚ≥0) := by
  apply NNRat.coe_inj.mp
  change Rat.ofScientific 14238 true 4 = _
  rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div, NNRat.coe_div]
  push_cast
  rfl

lemma q_bound_2809_2048 : (2809 : ℚ≥0) / 2048 ≤ (1.4238 : ℚ≥0) := by
  rw [nnrat_14238_eq]
  have hp1 : (0 : ℚ≥0) < ((2048 : ℕ) : ℚ≥0) := Nat.cast_pos.mpr (by decide)
  have hp2 : (0 : ℚ≥0) < ((10000 : ℕ) : ℚ≥0) := Nat.cast_pos.mpr (by decide)
  rw [Nat.cast_ofNat] at hp1 hp2
  have h10 : (10 : ℚ≥0) ^ 4 = 10000 := by
    have hn : ((10 ^ 4 : ℕ) : ℚ≥0) = ((10000 : ℕ) : ℚ≥0) := congrArg Nat.cast (by decide)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hn
    exact hn
  rw [h10, div_le_div_iff₀ hp1 hp2]
  have hmul : ((2809 * 10000 : ℕ) : ℚ≥0) ≤ ((14238 * 2048 : ℕ) : ℚ≥0) :=
    Nat.cast_le.mpr (by decide)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat,
    Nat.cast_ofNat] at hmul
  exact hmul

lemma bound_2809_div_2048_le_14238 : (2809 : ℝ≥0∞) / 2048 ≤ (1.4238 : ℝ≥0∞) := by
  have hr : (((2809 : ℚ≥0) / 2048 : ℚ≥0) : ℝ≥0) ≤ ((1.4238 : ℚ≥0) : ℝ≥0) :=
    NNRat.cast_le.mpr q_bound_2809_2048
  rw [NNRat.cast_div, NNRat.cast_ofNat, NNRat.cast_ofNat] at hr
  have he : (((2809 : ℝ≥0) / 2048 : ℝ≥0) : ℝ≥0∞) ≤ (((1.4238 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.mpr hr
  have h2048_nat : ((2048 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  rw [Nat.cast_ofNat] at h2048_nat
  rw [ENNReal.coe_div h2048_nat, ENNReal.coe_ofNat, ENNReal.coe_ofNat] at he
  exact he

/-- Unconditional Lean 4 proof of upstream unlinked `@[category research solved]` theorem
`Green40.green_40.upper_bound_f_two` (line 98 of `40.lean`). -/
theorem green_40.upper_bound_f_two : f 2 ≤ (1.4238 : ℝ≥0∞) :=
  green_40_f_two_le_2809_div_2048.trans bound_2809_div_2048_le_14238

theorem green_40_f_tilde_two_le_2809_div_2048 : f_tilde 2 ≤ (2809 : ℝ≥0∞) / 2048 :=
  (green_40.f_tilde_le_f 2).trans green_40_f_two_le_2809_div_2048

theorem green_40_f_tilde_two_le_14238 : f_tilde 2 ≤ (1.4238 : ℝ≥0∞) :=
  (green_40.f_tilde_le_f 2).trans green_40.upper_bound_f_two

/-- Logical corollary audit: upstream `green_40.f_two_eq_one` (`f 2 = 1`, line 93) immediately
implies the unlinked `research solved` theorem `green_40.variants.arbitrary_subsets_sanity_f_tilde_two`
(`f_tilde 2 = 1`, line 125) via the sphere-covering lower bound `1 ≤ f_tilde 2 ≤ f 2`. -/
theorem arbitrary_subsets_sanity_f_tilde_two_of_f_two_eq_one (h : f 2 = 1) :
    f_tilde 2 = 1 :=
  le_antisymm ((green_40.f_tilde_le_f 2).trans_eq h) (one_le_f_tilde 2)

theorem upper_bound_f_two_of_f_two_eq_one (h : f 2 = 1) :
    f 2 ≤ (1.4238 : ℝ≥0∞) := by
  rw [h]
  have hle : (1 : ℝ≥0∞) ≤ (2809 : ℝ≥0∞) / 2048 := by
    have h2048 : ((2048 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    rw [Nat.cast_ofNat] at h2048
    have hr : (1 : ℝ≥0) ≤ (2809 : ℝ≥0) / 2048 := by
      have hp : (0 : ℝ≥0) < ((2048 : ℕ) : ℝ≥0) := Nat.cast_pos.mpr (by decide)
      rw [Nat.cast_ofNat] at hp
      rw [le_div_iff₀ hp, one_mul]
      have hn : ((2048 : ℕ) : ℝ≥0) ≤ ((2809 : ℕ) : ℝ≥0) := Nat.cast_le.mpr (by decide)
      rw [Nat.cast_ofNat, Nat.cast_ofNat] at hn
      exact hn
    have he : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (((2809 : ℝ≥0) / 2048 : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr hr
    rw [ENNReal.coe_one, ENNReal.coe_div h2048, ENNReal.coe_ofNat, ENNReal.coe_ofNat] at he
    exact he
  exact hle.trans bound_2809_div_2048_le_14238

#print axioms natCard_hammingBall_eq_card_hammingBallFinset
#print axioms card_hammingBall_eq_sum_choose
#print axioms card_hammingBall_two
#print axioms isCoveringFinset_empty_false
#print axioms minDensity_eq_one_of_le
#print axioms f_zero_eq_one
#print axioms f_tilde_zero_eq_one
#print axioms f_all_zero_eq_one
#print axioms one_le_f_tilde
#print axioms green_40.f_tilde_le_f
#print axioms f_le_f_all
#print axioms atTop_ennreal_eq_pure_top
#print axioms green_40.sanity_f_one
#print axioms f_tilde_one_eq_one
#print axioms kr53_p2_distinct
#print axioms green_40_f_two_le_2809_div_2048
#print axioms green_40.upper_bound_f_two
#print axioms green_40_f_tilde_two_le_2809_div_2048
#print axioms arbitrary_subsets_sanity_f_tilde_two_of_f_two_eq_one

end Green40
