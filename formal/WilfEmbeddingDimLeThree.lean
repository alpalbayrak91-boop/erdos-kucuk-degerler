import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace AddSubmonoid

/-- An additive submonoid `S : AddSubmonoid ℕ` is a numerical semigroup when `ℕ \ S` is finite. -/
def IsNumericalSemigroup (S : AddSubmonoid ℕ) : Prop :=
  (S : Set ℕ)ᶜ.Finite

/-- Conductor `c(S) = min {c ∈ ℕ : ∀ m ≥ c, m ∈ S}`. -/
noncomputable def conductor (S : AddSubmonoid ℕ) : ℕ :=
  sInf {c : ℕ | ∀ m : ℕ, c ≤ m → m ∈ S}

/-- Embedding dimension `e(S) = |S_{>0} \ (S_{>0} + S_{>0})|`, counting minimal positive
generators of `S`. -/
noncomputable def embeddingDim (S : AddSubmonoid ℕ) : ℕ :=
  {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}.ncard

end AddSubmonoid

namespace WilfNumericalSemigroupConjecture

open AddSubmonoid

/-- Count `n(S)` of elements in `S` strictly below `conductor S`. -/
noncomputable def sporadicCount (S : AddSubmonoid ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.range (conductor S)).filter (fun x => x ∈ S)).card

section Helpers

private lemma mem_of_conductor_le {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S)
    {m : ℕ} (hm : conductor S ≤ m) : m ∈ S := by
  let A : Set ℕ := {c : ℕ | ∀ k : ℕ, c ≤ k → k ∈ S}
  have hA_ne : A.Nonempty := by
    refine ⟨hS.toFinset.sup id + 1, fun k hk => ?_⟩
    by_contra hkS
    have hkF : k ∈ hS.toFinset := hS.mem_toFinset.mpr hkS
    have hle : k ≤ hS.toFinset.sup id := Finset.le_sup (f := id) hkF
    omega
  exact Nat.sInf_mem hA_ne m hm

/-- Pseudo-Frobenius numbers of `S`. -/
private def PF (S : AddSubmonoid ℕ) : Set ℕ :=
  {g : ℕ | g ∉ S ∧ ∀ s : ℕ, s ∈ S → 0 < s → g + s ∈ S}

private lemma pf_subset_compl (S : AddSubmonoid ℕ) : PF S ⊆ (S : Set ℕ)ᶜ := fun _ hg => hg.1

private lemma pf_finite {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S) : (PF S).Finite :=
  hS.subset (pf_subset_compl S)

/-- Fröberg–Gottlieb–Häggkvist bound: `conductor S ≤ ((PF S).ncard + 1) * sporadicCount S`. -/
private lemma conductor_le_pf_add_one_mul_sporadic {S : AddSubmonoid ℕ}
    (hS : IsNumericalSemigroup S) :
    conductor S ≤ ((PF S).ncard + 1) * sporadicCount S := by
  classical
  let Sfin : Finset ℕ := (Finset.range (conductor S)).filter (fun x => x ∈ S)
  let Gfin : Finset ℕ := (Finset.range (conductor S)).filter (fun x => x ∉ S)
  let PFfin : Finset ℕ := (pf_finite hS).toFinset
  have hsplit : Sfin.card + Gfin.card = conductor S := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (conductor S))
      (p := fun x => x ∈ S)
    simpa [Sfin, Gfin] using h
  have hGsub : Gfin ⊆ (PFfin ×ˢ Sfin).image (fun p => p.1 - p.2) := by
    intro g hg
    simp only [Gfin, Finset.mem_filter, Finset.mem_range] at hg
    let T : Finset ℕ := (Finset.range (conductor S)).filter (fun x => x ∉ S ∧ ∃ s ∈ S, x = g + s)
    have hgT : g ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      exact ⟨hg.1, hg.2, 0, S.zero_mem, by omega⟩
    let f := T.max' ⟨g, hgT⟩
    have hfT : f ∈ T := Finset.max'_mem T ⟨g, hgT⟩
    have hf_ge : ∀ x ∈ T, x ≤ f := fun x hx => Finset.le_max' T x hx
    simp only [T, Finset.mem_filter, Finset.mem_range] at hfT
    rcases hfT with ⟨hf_lt, hf_notS, s, hsS, hfg⟩
    have hf_pf : f ∈ PF S := by
      refine ⟨hf_notS, fun t htS htpos => ?_⟩
      by_contra hnot
      have hft_lt : f + t < conductor S := by
        by_contra hge
        exact hnot (mem_of_conductor_le hS (by omega))
      have hftT : f + t ∈ T := by
        simp only [T, Finset.mem_filter, Finset.mem_range]
        exact ⟨hft_lt, hnot, s + t, S.add_mem hsS htS, by omega⟩
      have hle := hf_ge (f + t) hftT
      omega
    rw [Finset.mem_image]
    refine ⟨(f, s), Finset.mem_product.mpr ⟨(pf_finite hS).mem_toFinset.mpr hf_pf, ?_⟩, by omega⟩
    simp only [Sfin, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hsS⟩
  have hGcard : Gfin.card ≤ PFfin.card * Sfin.card := by
    calc Gfin.card ≤ ((PFfin ×ˢ Sfin).image (fun p => p.1 - p.2)).card := Finset.card_le_card hGsub
      _ ≤ (PFfin ×ˢ Sfin).card := Finset.card_image_le
      _ = PFfin.card * Sfin.card := Finset.card_product PFfin Sfin
  have hPFcard : PFfin.card = (PF S).ncard := by
    rw [← Set.ncard_coe_finset PFfin]
    simp [PFfin]
  have hScard : Sfin.card = sporadicCount S := by
    simp only [Sfin, sporadicCount]
  rw [hPFcard, hScard] at hGcard
  rw [hScard] at hsplit
  calc conductor S = sporadicCount S + Gfin.card := hsplit.symm
    _ ≤ sporadicCount S + (PF S).ncard * sporadicCount S := Nat.add_le_add_left hGcard _
    _ = ((PF S).ncard + 1) * sporadicCount S := by ring

/-- Minimal generating set of `S`. -/
private def MinGen (S : AddSubmonoid ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ x ∈ S ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ x = a + b}

private lemma mem_closure_minGen {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S) :
    x ∈ AddSubmonoid.closure (MinGen S) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · exact AddSubmonoid.zero_mem _
    · by_cases hmin : x ∈ MinGen S
      · exact AddSubmonoid.subset_closure hmin
      · simp only [MinGen, Set.mem_ofPred_eq, not_and, not_not] at hmin
        obtain ⟨a, b, ha, hb, haS, hbS, rfl⟩ := hmin hxpos hx
        exact AddSubmonoid.add_mem _ (ih a (by omega) haS) (ih b (by omega) hbS)

private lemma minGen_finite {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S) :
    (MinGen S).Finite := by
  classical
  have hpos : ∃ m : ℕ, 0 < m ∧ m ∈ S := ⟨conductor S + 1, by omega, mem_of_conductor_le hS (by omega)⟩
  let m := Nat.find hpos
  have hm_pos : 0 < m := (Nat.find_spec hpos).1
  have hm_S : m ∈ S := (Nat.find_spec hpos).2
  have hinj : Set.InjOn (fun x => x % m) (MinGen S) := by
    intro x hx y hy hmod
    by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this hy hx hmod.symm (Ne.symm hne) (by omega)
    have hdvd : m ∣ (y - x) := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      rcases q with _ | q
      · simp at hq; omega
      · exact Nat.succ_pos q
    have hqm_S : q * m ∈ S := by
      simpa [nsmul_eq_mul] using S.nsmul_mem hm_S q
    exact hy.2.2 ⟨x, q * m, hx.1, Nat.mul_pos hq_pos hm_pos, hx.2.1, hqm_S, by rw [Nat.mul_comm]; omega⟩
  have hmaps : Set.MapsTo (fun x => x % m) (MinGen S) (Set.Iio m) := fun x _ => Nat.mod_lt x hm_pos
  exact Set.Finite.of_finite_image ((Set.finite_Iio m).subset (Set.image_subset_iff.mpr hmaps)) hinj

private lemma minGen_nonempty {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S) :
    (MinGen S).Nonempty := by
  classical
  have hpos : ∃ m : ℕ, 0 < m ∧ m ∈ S := ⟨conductor S + 1, by omega, mem_of_conductor_le hS (by omega)⟩
  let m := Nat.find hpos
  refine ⟨m, (Nat.find_spec hpos).1, (Nat.find_spec hpos).2, ?_⟩
  rintro ⟨a, b, ha, hb, haS, _, hab⟩
  have hle : m ≤ a := Nat.find_min' hpos ⟨ha, haS⟩
  omega

private lemma closure_singleton_mem {a x : ℕ} (hx : x ∈ AddSubmonoid.closure ({a} : Set ℕ)) :
    ∃ u : ℕ, x = u * a := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    exact ⟨1, by omega⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ ihy ihz =>
    rcases ihy with ⟨u, rfl⟩
    rcases ihz with ⟨v, rfl⟩
    exact ⟨u + v, by ring⟩

private lemma closure_pair_mem {a b x : ℕ} (hx : x ∈ AddSubmonoid.closure ({a, b} : Set ℕ)) :
    ∃ u v : ℕ, x = u * a + v * b := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl
    · exact ⟨1, 0, by ring⟩
    · exact ⟨0, 1, by ring⟩
  | zero => exact ⟨0, 0, by ring⟩
  | add y z _ _ ihy ihz =>
    rcases ihy with ⟨u₁, v₁, rfl⟩
    rcases ihz with ⟨u₂, v₂, rfl⟩
    exact ⟨u₁ + u₂, v₁ + v₂, by ring⟩

private lemma closure_triple_mem {a b c x : ℕ} (hx : x ∈ AddSubmonoid.closure ({a, b, c} : Set ℕ)) :
    ∃ u v w : ℕ, x = u * a + v * b + w * c := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by ring⟩
    · exact ⟨0, 1, 0, by ring⟩
    · exact ⟨0, 0, 1, by ring⟩
  | zero => exact ⟨0, 0, 0, by ring⟩
  | add y z _ _ ihy ihz =>
    rcases ihy with ⟨u₁, v₁, w₁, rfl⟩
    rcases ihz with ⟨u₂, v₂, w₂, rfl⟩
    exact ⟨u₁ + u₂, v₁ + v₂, w₁ + w₂, by ring⟩

private lemma linear_comb_mem_three {S : AddSubmonoid ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (u v w : ℕ) :
    u * a + v * b + w * c ∈ S := by
  have h1 : u * a ∈ S := by simpa [nsmul_eq_mul] using S.nsmul_mem ha u
  have h2 : v * b ∈ S := by simpa [nsmul_eq_mul] using S.nsmul_mem hb v
  have h3 : w * c ∈ S := by simpa [nsmul_eq_mul] using S.nsmul_mem hc w
  exact S.add_mem (S.add_mem h1 h2) h3

/-- Herzog's core corner lemma: if `c₂ b = r₂₁ a + r₂₃ c` and `c₃ c = r₃₁ a + r₃₂ b` are minimal
relations with `r₂₁ > 0` and `r₃₁ > 0`, then `|PF S| ≤ 2`. -/
private lemma pf_ncard_le_two_of_pos_rel {S : AddSubmonoid ℕ} {a b c : ℕ}
    (ha_pos : 0 < a) (_hb_pos : 0 < b) (_hc_pos : 0 < c)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (hgen : ∀ x ∈ S, ∃ u v w : ℕ, x = u * a + v * b + w * c)
    {c₂ r₂₁ r₂₃ c₃ r₃₁ r₃₂ : ℕ}
    (hc₂_pos : 0 < c₂) (hc₃_pos : 0 < c₃)
    (hrel₂ : c₂ * b = r₂₁ * a + r₂₃ * c)
    (hrel₃ : c₃ * c = r₃₁ * a + r₃₂ * b)
    (hmin₂ : ∀ k : ℕ, 0 < k → k < c₂ → ∀ u w : ℕ, k * b ≠ u * a + w * c)
    (hmin₃ : ∀ k : ℕ, 0 < k → k < c₃ → ∀ u v : ℕ, k * c ≠ u * a + v * b)
    (hr₂₁ : 0 < r₂₁) (hr₃₁ : 0 < r₃₁)
    (hr₂₃_lt : r₂₃ < c₃) (hr₃₂_lt : r₃₂ < c₂) :
    (PF S).ncard ≤ 2 := by
  let P₁ : ℕ := (c₂ - 1) * b + (c₃ - r₂₃ - 1) * c
  let P₂ : ℕ := (c₂ - r₃₂ - 1) * b + (c₃ - 1) * c
  have hP₁_not : ∀ u v w : ℕ, 0 < u → P₁ ≠ u * a + v * b + w * c := by
    intro u v w hu heq
    dsimp only [P₁] at heq
    by_cases hv : c₂ - 1 ≤ v
    · by_cases hw : c₃ - r₂₃ - 1 ≤ w
      · have h1 := Nat.mul_le_mul_right b hv
        have h2 := Nat.mul_le_mul_right c hw
        have h3 := Nat.mul_pos hu ha_pos
        omega
      · have hk1 : 0 < c₃ - r₂₃ - 1 - w := by omega
        have hk2 : c₃ - r₂₃ - 1 - w < c₃ := by omega
        refine hmin₃ (c₃ - r₂₃ - 1 - w) hk1 hk2 u (v - (c₂ - 1)) ?_
        zify [hv, show w ≤ c₃ - r₂₃ - 1 by omega] at heq ⊢
        linarith
    · by_cases hw : c₃ - r₂₃ - 1 ≤ w
      · have hk1 : 0 < c₂ - 1 - v := by omega
        have hk2 : c₂ - 1 - v < c₂ := by omega
        refine hmin₂ (c₂ - 1 - v) hk1 hk2 u (w - (c₃ - r₂₃ - 1)) ?_
        zify [hw, show v ≤ c₂ - 1 by omega] at heq ⊢
        linarith
      · set x := c₂ - 1 - v
        set y := c₃ - r₂₃ - 1 - w
        have hx1 : 0 < x := by omega
        have hx2 : x < c₂ := by omega
        have hy1 : 0 < y := by omega
        have hy2 : r₂₃ + y < c₃ := by omega
        have hxy : x * b + y * c = u * a := by
          dsimp only [x, y]
          zify [show v ≤ c₂ - 1 by omega, show w ≤ c₃ - r₂₃ - 1 by omega] at heq ⊢
          linarith
        have hcomb : r₂₁ * a + (r₂₃ + y) * c = u * a + (c₂ - x) * b := by
          zify [show x ≤ c₂ by omega] at hrel₂ hxy ⊢
          linarith
        by_cases hur : r₂₁ ≤ u
        · refine hmin₃ (r₂₃ + y) (by omega) hy2 (u - r₂₁) (c₂ - x) ?_
          zify [hur, show x ≤ c₂ by omega] at hcomb ⊢
          linarith
        · refine hmin₂ (c₂ - x) (by omega) (by omega) (r₂₁ - u) (r₂₃ + y) ?_
          zify [show u ≤ r₂₁ by omega, show x ≤ c₂ by omega] at hcomb ⊢
          linarith
  have hP₂_not : ∀ u v w : ℕ, 0 < u → P₂ ≠ u * a + v * b + w * c := by
    intro u v w hu heq
    dsimp only [P₂] at heq
    by_cases hw : c₃ - 1 ≤ w
    · by_cases hv : c₂ - r₃₂ - 1 ≤ v
      · have h1 := Nat.mul_le_mul_right b hv
        have h2 := Nat.mul_le_mul_right c hw
        have h3 := Nat.mul_pos hu ha_pos
        omega
      · have hk1 : 0 < c₂ - r₃₂ - 1 - v := by omega
        have hk2 : c₂ - r₃₂ - 1 - v < c₂ := by omega
        refine hmin₂ (c₂ - r₃₂ - 1 - v) hk1 hk2 u (w - (c₃ - 1)) ?_
        zify [hw, show v ≤ c₂ - r₃₂ - 1 by omega] at heq ⊢
        linarith
    · by_cases hv : c₂ - r₃₂ - 1 ≤ v
      · have hk1 : 0 < c₃ - 1 - w := by omega
        have hk2 : c₃ - 1 - w < c₃ := by omega
        refine hmin₃ (c₃ - 1 - w) hk1 hk2 u (v - (c₂ - r₃₂ - 1)) ?_
        zify [hv, show w ≤ c₃ - 1 by omega] at heq ⊢
        linarith
      · set x := c₂ - r₃₂ - 1 - v
        set y := c₃ - 1 - w
        have hx1 : 0 < x := by omega
        have hx2 : r₃₂ + x < c₂ := by omega
        have hy1 : 0 < y := by omega
        have hy2 : y < c₃ := by omega
        have hxy : x * b + y * c = u * a := by
          dsimp only [x, y]
          zify [show v ≤ c₂ - r₃₂ - 1 by omega, show w ≤ c₃ - 1 by omega] at heq ⊢
          linarith
        have hcomb : r₃₁ * a + (r₃₂ + x) * b = u * a + (c₃ - y) * c := by
          zify [show y ≤ c₃ by omega] at hrel₃ hxy ⊢
          linarith
        by_cases hur : r₃₁ ≤ u
        · refine hmin₂ (r₃₂ + x) (by omega) hx2 (u - r₃₁) (c₃ - y) ?_
          zify [hur, show y ≤ c₃ by omega] at hcomb ⊢
          linarith
        · refine hmin₃ (c₃ - y) (by omega) (by omega) (r₃₁ - u) (r₃₂ + x) ?_
          zify [show u ≤ r₃₁ by omega, show y ≤ c₃ by omega] at hcomb ⊢
          linarith
  have hsub : PF S ⊆ ({P₁ - a, P₂ - a} : Set ℕ) := by
    intro f hf
    obtain ⟨u, v, w, hfrep⟩ := hgen (f + a) (hf.2 a haS ha_pos)
    have hu0 : u = 0 := by
      by_contra hu
      have hfS : f ∈ S := by
        have : f = (u - 1) * a + v * b + w * c := by
          zify [show 1 ≤ u by omega] at hfrep ⊢
          linarith
        rw [this]
        exact linear_comb_mem_three haS hbS hcS _ _ _
      exact hf.1 hfS
    subst hu0
    simp only [zero_mul, zero_add] at hfrep
    have hv_lt : v < c₂ := by
      by_contra hv
      have hfS : f ∈ S := by
        have : f = (r₂₁ - 1) * a + (v - c₂) * b + (w + r₂₃) * c := by
          zify [show c₂ ≤ v by omega, show 1 ≤ r₂₁ by omega] at hfrep hrel₂ ⊢
          linarith
        rw [this]
        exact linear_comb_mem_three haS hbS hcS _ _ _
      exact hf.1 hfS
    have hw_lt : w < c₃ := by
      by_contra hw
      have hfS : f ∈ S := by
        have : f = (r₃₁ - 1) * a + (v + r₃₂) * b + (w - c₃) * c := by
          zify [show c₃ ≤ w by omega, show 1 ≤ r₃₁ by omega] at hfrep hrel₃ ⊢
          linarith
        rw [this]
        exact linear_comb_mem_three haS hbS hcS _ _ _
      exact hf.1 hfS
    have hnot_both : ¬ (c₂ - r₃₂ ≤ v ∧ c₃ - r₂₃ ≤ w) := by
      rintro ⟨hv2, hw2⟩
      have hfS : f ∈ S := by
        have : f = (r₂₁ + r₃₁ - 1) * a + (v - (c₂ - r₃₂)) * b + (w - (c₃ - r₂₃)) * c := by
          zify [hv2, hw2, show r₃₂ ≤ c₂ by omega, show r₂₃ ≤ c₃ by omega, show 1 ≤ r₂₁ + r₃₁ by omega] at hfrep hrel₂ hrel₃ ⊢
          linarith
        rw [this]
        exact linear_comb_mem_three haS hbS hcS _ _ _
      exact hf.1 hfS
    by_cases hw1 : w < c₃ - r₂₃
    · left
      have hle : f + a ≤ P₁ := by
        rw [hfrep]
        exact Nat.add_le_add (Nat.mul_le_mul_right b (by omega)) (Nat.mul_le_mul_right c (by omega))
      have heq : f + a = P₁ := by
        by_contra hne
        have hs_pos : 0 < (c₂ - 1 - v) * b + (c₃ - r₂₃ - 1 - w) * c := by
          have hlt : f + a < P₁ := lt_of_le_of_ne hle hne
          dsimp only [P₁] at hlt
          zify [show v ≤ c₂ - 1 by omega, show w ≤ c₃ - r₂₃ - 1 by omega] at hfrep hlt ⊢
          linarith
        have hsS : (c₂ - 1 - v) * b + (c₃ - r₂₃ - 1 - w) * c ∈ S := by
          simpa using linear_comb_mem_three haS hbS hcS 0 (c₂ - 1 - v) (c₃ - r₂₃ - 1 - w)
        obtain ⟨u', v', w', hrep'⟩ := hgen (f + ((c₂ - 1 - v) * b + (c₃ - r₂₃ - 1 - w) * c)) (hf.2 _ hsS hs_pos)
        refine hP₁_not (u' + 1) v' w' (by omega) ?_
        dsimp only [P₁]
        zify [show v ≤ c₂ - 1 by omega, show w ≤ c₃ - r₂₃ - 1 by omega] at hfrep hrep' ⊢
        linarith
      omega
    · right
      have hv1 : v < c₂ - r₃₂ := by omega
      have hle : f + a ≤ P₂ := by
        rw [hfrep]
        exact Nat.add_le_add (Nat.mul_le_mul_right b (by omega)) (Nat.mul_le_mul_right c (by omega))
      have heq : f + a = P₂ := by
        by_contra hne
        have hs_pos : 0 < (c₂ - r₃₂ - 1 - v) * b + (c₃ - 1 - w) * c := by
          have hlt : f + a < P₂ := lt_of_le_of_ne hle hne
          dsimp only [P₂] at hlt
          zify [show v ≤ c₂ - r₃₂ - 1 by omega, show w ≤ c₃ - 1 by omega] at hfrep hlt ⊢
          linarith
        have hsS : (c₂ - r₃₂ - 1 - v) * b + (c₃ - 1 - w) * c ∈ S := by
          simpa using linear_comb_mem_three haS hbS hcS 0 (c₂ - r₃₂ - 1 - v) (c₃ - 1 - w)
        obtain ⟨u', v', w', hrep'⟩ := hgen (f + ((c₂ - r₃₂ - 1 - v) * b + (c₃ - 1 - w) * c)) (hf.2 _ hsS hs_pos)
        refine hP₂_not (u' + 1) v' w' (by omega) ?_
        dsimp only [P₂]
        zify [show v ≤ c₂ - r₃₂ - 1 by omega, show w ≤ c₃ - 1 by omega] at hfrep hrep' ⊢
        linarith
      exact Set.mem_singleton_iff.mpr (by omega)
  calc (PF S).ncard ≤ ({P₁ - a, P₂ - a} : Set ℕ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ ({P₂ - a} : Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
    _ = 2 := by rw [Set.ncard_singleton]

/-- Herzog (1970): every 3-generated numerical semigroup has type `|PF(S)| ≤ 2`. -/
private lemma pf_ncard_le_two_of_three_gen {S : AddSubmonoid ℕ} {a b c : ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (hgen : ∀ x ∈ S, ∃ u v w : ℕ, x = u * a + v * b + w * c) :
    (PF S).ncard ≤ 2 := by
  classical
  have hex₂ : ∃ k : ℕ, 0 < k ∧ ∃ u w : ℕ, k * b = u * a + w * c :=
    ⟨a, ha_pos, b, 0, by ring⟩
  set c₂ := Nat.find hex₂
  have hc₂_pos : 0 < c₂ := (Nat.find_spec hex₂).1
  have hmin₂ : ∀ k : ℕ, 0 < k → k < c₂ → ∀ u w : ℕ, k * b ≠ u * a + w * c := by
    intro k hk1 hk2 u w heq
    exact Nat.find_min hex₂ hk2 ⟨hk1, u, w, heq⟩
  have hex_r₂₃ : ∃ w : ℕ, ∃ u : ℕ, c₂ * b = u * a + w * c := by
    rcases (Nat.find_spec hex₂).2 with ⟨u, w, h⟩
    exact ⟨w, u, h⟩
  set r₂₃ := Nat.find hex_r₂₃
  obtain ⟨r₂₁, hrel₂⟩ : ∃ u : ℕ, c₂ * b = u * a + r₂₃ * c := Nat.find_spec hex_r₂₃
  have hmin_r₂₃ : ∀ w < r₂₃, ∀ u : ℕ, c₂ * b ≠ u * a + w * c := by
    intro w hw u heq
    exact Nat.find_min hex_r₂₃ hw ⟨u, heq⟩
  have hex₃ : ∃ k : ℕ, 0 < k ∧ ∃ u v : ℕ, k * c = u * a + v * b :=
    ⟨a, ha_pos, c, 0, by ring⟩
  set c₃ := Nat.find hex₃
  have hc₃_pos : 0 < c₃ := (Nat.find_spec hex₃).1
  have hmin₃ : ∀ k : ℕ, 0 < k → k < c₃ → ∀ u v : ℕ, k * c ≠ u * a + v * b := by
    intro k hk1 hk2 u v heq
    exact Nat.find_min hex₃ hk2 ⟨hk1, u, v, heq⟩
  have hex_r₃₂ : ∃ v : ℕ, ∃ u : ℕ, c₃ * c = u * a + v * b := by
    rcases (Nat.find_spec hex₃).2 with ⟨u, v, h⟩
    exact ⟨v, u, h⟩
  set r₃₂ := Nat.find hex_r₃₂
  obtain ⟨r₃₁, hrel₃⟩ : ∃ u : ℕ, c₃ * c = u * a + r₃₂ * b := Nat.find_spec hex_r₃₂
  have hmin_r₃₂ : ∀ v < r₃₂, ∀ u : ℕ, c₃ * c ≠ u * a + v * b := by
    intro v hv u heq
    exact Nat.find_min hex_r₃₂ hv ⟨u, heq⟩
  by_cases hpos : 0 < r₂₁ ∧ 0 < r₃₁
  · have hr₂₃_lt : r₂₃ < c₃ := by
      by_contra hge
      have hsub : c₂ * b = (r₂₁ + r₃₁) * a + r₃₂ * b + (r₂₃ - c₃) * c := by
        zify [show c₃ ≤ r₂₃ by omega] at hrel₂ hrel₃ ⊢
        linarith
      rcases Nat.eq_zero_or_pos r₃₂ with hr0 | hrpos
      · rw [hr0, zero_mul, add_zero] at hsub
        exact hmin_r₂₃ (r₂₃ - c₃) (by omega) (r₂₁ + r₃₁) hsub
      · by_cases hlt : r₃₂ < c₂
        · refine hmin₂ (c₂ - r₃₂) (by omega) (by omega) (r₂₁ + r₃₁) (r₂₃ - c₃) ?_
          zify [show r₃₂ ≤ c₂ by omega] at hsub ⊢
          linarith
        · have h1 := Nat.mul_le_mul_right b (show c₂ ≤ r₃₂ by omega)
          have h2 := Nat.mul_pos (show 0 < r₂₁ + r₃₁ by omega) ha_pos
          omega
    have hr₃₂_lt : r₃₂ < c₂ := by
      by_contra hge
      have hsub : c₃ * c = (r₃₁ + r₂₁) * a + r₂₃ * c + (r₃₂ - c₂) * b := by
        zify [show c₂ ≤ r₃₂ by omega] at hrel₂ hrel₃ ⊢
        linarith
      rcases Nat.eq_zero_or_pos r₂₃ with hr0 | hrpos
      · rw [hr0, zero_mul, add_zero] at hsub
        exact hmin_r₃₂ (r₃₂ - c₂) (by omega) (r₃₁ + r₂₁) hsub
      · by_cases hlt : r₂₃ < c₃
        · refine hmin₃ (c₃ - r₂₃) (by omega) (by omega) (r₃₁ + r₂₁) (r₃₂ - c₂) ?_
          zify [show r₂₃ ≤ c₃ by omega] at hsub ⊢
          linarith
        · have h1 := Nat.mul_le_mul_right c (show c₃ ≤ r₂₃ by omega)
          have h2 := Nat.mul_pos (show 0 < r₃₁ + r₂₁ by omega) ha_pos
          omega
    exact pf_ncard_le_two_of_pos_rel ha_pos hb_pos hc_pos haS hbS hcS hgen
      hc₂_pos hc₃_pos hrel₂ hrel₃ hmin₂ hmin₃ hpos.1 hpos.2 hr₂₃_lt hr₃₂_lt
  · -- At least one of r₂₁, r₃₁ is 0, which forces c₂ * b = c₃ * c.
    have hbc_eq : c₂ * b = c₃ * c := by
      by_cases hr₂₁0 : r₂₁ = 0
      · rw [hr₂₁0, zero_mul, zero_add] at hrel₂
        have hr₂₃_pos : 0 < r₂₃ := by
          by_contra h0
          have hr0 : r₂₃ = 0 := by omega
          rw [hr0, zero_mul] at hrel₂
          have := Nat.mul_pos hc₂_pos hb_pos
          omega
        have hr₂₃_ge : c₃ ≤ r₂₃ := by
          by_contra hlt
          exact hmin₃ r₂₃ hr₂₃_pos (by omega) 0 c₂ (by simp [hrel₂])
        have hsub : c₂ * b = r₃₁ * a + r₃₂ * b + (r₂₃ - c₃) * c := by
          zify [hr₂₃_ge] at hrel₂ hrel₃ ⊢
          linarith
        rcases Nat.eq_zero_or_pos r₃₂ with hr0 | hrpos
        · rw [hr0, zero_mul, add_zero] at hsub
          exact absurd hsub (hmin_r₂₃ (r₂₃ - c₃) (by omega) r₃₁)
        · by_cases hlt : r₃₂ < c₂
          · exfalso
            refine hmin₂ (c₂ - r₃₂) (by omega) (by omega) r₃₁ (r₂₃ - c₃) ?_
            zify [show r₃₂ ≤ c₂ by omega] at hsub ⊢
            linarith
          · have h1 := Nat.mul_le_mul_right b (show c₂ ≤ r₃₂ by omega)
            have hzero : (r₂₃ - c₃) * c = 0 := by omega
            have hdiff0 : r₂₃ - c₃ = 0 := (Nat.mul_eq_zero.mp hzero).resolve_right (by omega)
            have heq : r₂₃ = c₃ := by omega
            rw [hrel₂, heq]
      · have hr₃₁0 : r₃₁ = 0 := by omega
        rw [hr₃₁0, zero_mul, zero_add] at hrel₃
        have hr₃₂_pos : 0 < r₃₂ := by
          by_contra h0
          have hr0 : r₃₂ = 0 := by omega
          rw [hr0, zero_mul] at hrel₃
          have := Nat.mul_pos hc₃_pos hc_pos
          omega
        have hr₃₂_ge : c₂ ≤ r₃₂ := by
          by_contra hlt
          exact hmin₂ r₃₂ hr₃₂_pos (by omega) 0 c₃ (by simp [hrel₃])
        have hsub : c₃ * c = r₂₁ * a + r₂₃ * c + (r₃₂ - c₂) * b := by
          zify [hr₃₂_ge] at hrel₂ hrel₃ ⊢
          linarith
        rcases Nat.eq_zero_or_pos r₂₃ with hr0 | hrpos
        · rw [hr0, zero_mul, add_zero] at hsub
          exact absurd hsub (hmin_r₃₂ (r₃₂ - c₂) (by omega) r₂₁)
        · by_cases hlt : r₂₃ < c₃
          · exfalso
            refine hmin₃ (c₃ - r₂₃) (by omega) (by omega) r₂₁ (r₃₂ - c₂) ?_
            zify [show r₂₃ ≤ c₃ by omega] at hsub ⊢
            linarith
          · have h1 := Nat.mul_le_mul_right c (show c₃ ≤ r₂₃ by omega)
            have hzero : (r₃₂ - c₂) * b = 0 := by omega
            have hdiff0 : r₃₂ - c₂ = 0 := (Nat.mul_eq_zero.mp hzero).resolve_right (by omega)
            have heq : r₃₂ = c₂ := by omega
            rw [hrel₃, heq]
    -- Now find the minimal relation for `a` in ⟨b, c⟩ and permute `b` or `c` to first position.
    have hex₁ : ∃ k : ℕ, 0 < k ∧ ∃ v w : ℕ, k * a = v * b + w * c :=
      ⟨b, hb_pos, a, 0, by ring⟩
    set c₁ := Nat.find hex₁
    have hc₁_pos : 0 < c₁ := (Nat.find_spec hex₁).1
    have hmin₁ : ∀ k : ℕ, 0 < k → k < c₁ → ∀ v w : ℕ, k * a ≠ v * b + w * c := by
      intro k hk1 hk2 v w heq
      exact Nat.find_min hex₁ hk2 ⟨hk1, v, w, heq⟩
    have hex_r₁₃ : ∃ w : ℕ, ∃ v : ℕ, c₁ * a = v * b + w * c := by
      rcases (Nat.find_spec hex₁).2 with ⟨v, w, h⟩
      exact ⟨w, v, h⟩
    set r₁₃ := Nat.find hex_r₁₃
    obtain ⟨r₁₂, hrel₁⟩ : ∃ v : ℕ, c₁ * a = v * b + r₁₃ * c := Nat.find_spec hex_r₁₃
    have hr₁₃_lt : r₁₃ < c₃ := by
      by_contra hge
      have hsub : c₁ * a = (r₁₂ + c₂) * b + (r₁₃ - c₃) * c := by
        zify [show c₃ ≤ r₁₃ by omega] at hrel₁ hbc_eq ⊢
        linarith
      exact Nat.find_min hex_r₁₃ (by omega : r₁₃ - c₃ < r₁₃) ⟨r₁₂ + c₂, hsub⟩
    by_cases hr₁₂_pos : 0 < r₁₂
    · -- Permute (a, b, c) -> (b, a, c): both b-coefficients are > 0!
      have hgen' : ∀ x ∈ S, ∃ u v w : ℕ, x = u * b + v * a + w * c := by
        intro x hx
        obtain ⟨u, v, w, h⟩ := hgen x hx
        exact ⟨v, u, w, by linarith⟩
      have hmin₃' : ∀ k : ℕ, 0 < k → k < c₃ → ∀ u v : ℕ, k * c ≠ u * b + v * a := by
        intro k hk1 hk2 u v heq
        exact hmin₃ k hk1 hk2 v u (by linarith)
      exact pf_ncard_le_two_of_pos_rel hb_pos ha_pos hc_pos hbS haS hcS hgen'
        hc₁_pos hc₃_pos hrel₁ (by rw [← hbc_eq]; ring) hmin₁ hmin₃' hr₁₂_pos hc₂_pos hr₁₃_lt hc₁_pos
    · -- r₁₂ = 0, so c₁ * a = r₁₃ * c with r₁₃ > 0! Permute (a, b, c) -> (c, a, b).
      have hr₁₂0 : r₁₂ = 0 := by omega
      have hr₁₃_pos : 0 < r₁₃ := by
        by_contra h0
        have hr0 : r₁₃ = 0 := by omega
        rw [hr₁₂0, hr0, zero_mul, zero_mul, add_zero] at hrel₁
        have := Nat.mul_pos hc₁_pos ha_pos
        omega
      have hgen' : ∀ x ∈ S, ∃ u v w : ℕ, x = u * c + v * a + w * b := by
        intro x hx
        obtain ⟨u, v, w, h⟩ := hgen x hx
        exact ⟨w, u, v, by linarith⟩
      have hmin₁' : ∀ k : ℕ, 0 < k → k < c₁ → ∀ u w : ℕ, k * a ≠ u * c + w * b := by
        intro k hk1 hk2 u w heq
        exact hmin₁ k hk1 hk2 w u (by linarith)
      have hmin₂' : ∀ k : ℕ, 0 < k → k < c₂ → ∀ u v : ℕ, k * b ≠ u * c + v * a := by
        intro k hk1 hk2 u v heq
        exact hmin₂ k hk1 hk2 v u (by linarith)
      have hrel₁' : c₁ * a = r₁₃ * c + 0 * b := by rw [hr₁₂0, zero_mul, zero_add] at hrel₁; omega
      exact pf_ncard_le_two_of_pos_rel hc_pos ha_pos hb_pos hcS haS hbS hgen'
        hc₁_pos hc₂_pos hrel₁' (by rw [hbc_eq]; ring) hmin₁' hmin₂' hr₁₃_pos hc₃_pos hc₂_pos hc₁_pos

end Helpers

/-- **Fröberg–Gottlieb–Häggkvist Theorem** [FGH87, Theorem 20]: Every numerical semigroup
`S ≤ ℕ` with embedding dimension `e(S) ≤ 3` satisfies `c(S) ≤ e(S) * n(S)`. -/
theorem wilf_conjecture_embedding_dim_le_three {S : AddSubmonoid ℕ} (hS : IsNumericalSemigroup S)
    (he : embeddingDim S ≤ 3) :
    conductor S ≤ embeddingDim S * sporadicCount S := by
  have hfin : (MinGen S).Finite := minGen_finite hS
  have hne : (MinGen S).Nonempty := minGen_nonempty hS
  have hpos : 0 < (MinGen S).ncard := (Set.ncard_pos hfin).mpr hne
  have he_eq : embeddingDim S = (MinGen S).ncard := rfl
  rw [he_eq] at he ⊢
  have hcases : (MinGen S).ncard = 1 ∨ (MinGen S).ncard = 2 ∨ (MinGen S).ncard = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · -- e(S) = 1 => S = ⊤, conductor = 0
    obtain ⟨a, ha_eq⟩ := Set.ncard_eq_one.mp h1
    have ha_mem : a ∈ MinGen S := by rw [ha_eq]; exact Set.mem_singleton a
    have ha1 : a = 1 := by
      by_contra hne1
      have ha2 : 2 ≤ a := by have := ha_mem.1; omega
      have hle_mul : conductor S ≤ conductor S * a := Nat.le_mul_of_pos_right _ ha_mem.1
      have h1_mem : conductor S * a + 1 ∈ S := mem_of_conductor_le hS (by omega)
      have h1_cl : conductor S * a + 1 ∈ AddSubmonoid.closure ({a} : Set ℕ) := by
        rw [← ha_eq]; exact mem_closure_minGen h1_mem
      obtain ⟨u, hu⟩ := closure_singleton_mem h1_cl
      have hmod : (conductor S * a + 1) % a = (u * a) % a := congrArg (· % a) hu
      simp [Nat.mul_mod_left, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < a)] at hmod
    subst ha1
    have htop : ∀ m : ℕ, m ∈ S := fun m => by
      simpa [nsmul_eq_mul] using S.nsmul_mem ha_mem.2.1 m
    have hc0 : conductor S = 0 := Nat.sInf_eq_zero.mpr (Or.inl fun m _ => htop m)
    rw [hc0]
    exact Nat.zero_le _
  · -- e(S) = 2 => |PF S| ≤ 1
    obtain ⟨a, b, _, hpair⟩ := Set.ncard_eq_two.mp h2
    have ha_mem : a ∈ MinGen S := by rw [hpair]; simp
    have hb_mem : b ∈ MinGen S := by rw [hpair]; simp
    have hpf1 : (PF S).ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff_eq (pf_finite hS)]
      by_cases hemp : PF S = ∅
      · exact Or.inl hemp
      · right
        obtain ⟨f₀, hf₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
        refine ⟨f₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hf₀, fun f hf => ?_⟩⟩
        have hrep : ∀ g ∈ PF S, ∃ v : ℕ, g + a = v * b := by
          intro g hg
          have hga : g + a ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := by
            rw [← hpair]; exact mem_closure_minGen (hg.2 a ha_mem.2.1 ha_mem.1)
          obtain ⟨u, v, huv⟩ := closure_pair_mem hga
          rcases u with _ | u
          · exact ⟨v, by simpa using huv⟩
          · exfalso
            have hgS : g ∈ S := by
              rw [Nat.add_one_mul] at huv
              have : g = u * a + v * b := by omega
              rw [this]
              exact S.add_mem (by simpa [nsmul_eq_mul] using S.nsmul_mem ha_mem.2.1 u)
                (by simpa [nsmul_eq_mul] using S.nsmul_mem hb_mem.2.1 v)
            exact hg.1 hgS
        obtain ⟨v₀, hv₀⟩ := hrep f₀ hf₀
        obtain ⟨v, hv⟩ := hrep f hf
        by_contra hne
        rcases lt_or_gt_of_ne (show v ≠ v₀ by intro h; rw [h] at hv; omega) with hlt | hgt
        · have hsS : (v₀ - v) * b ∈ S := by
            simpa [nsmul_eq_mul] using S.nsmul_mem hb_mem.2.1 (v₀ - v)
          have hf₀S : f₀ ∈ S := by
            have : f₀ = f + (v₀ - v) * b := by
              zify [show v ≤ v₀ by omega] at hv hv₀ ⊢; linarith
            rw [this]
            exact hf.2 _ hsS (Nat.mul_pos (by omega) hb_mem.1)
          exact hf₀.1 hf₀S
        · have hsS : (v - v₀) * b ∈ S := by
            simpa [nsmul_eq_mul] using S.nsmul_mem hb_mem.2.1 (v - v₀)
          have hfS : f ∈ S := by
            have : f = f₀ + (v - v₀) * b := by
              zify [show v₀ ≤ v by omega] at hv hv₀ ⊢; linarith
            rw [this]
            exact hf₀.2 _ hsS (Nat.mul_pos (by omega) hb_mem.1)
          exact hf.1 hfS
    have hbound := conductor_le_pf_add_one_mul_sporadic hS
    rw [h2]
    exact le_trans hbound (Nat.mul_le_mul_right _ (by omega))
  · -- e(S) = 3 => |PF S| ≤ 2
    obtain ⟨a, b, c, _, _, _, htriple⟩ := Set.ncard_eq_three.mp h3
    have ha_mem : a ∈ MinGen S := by rw [htriple]; simp
    have hb_mem : b ∈ MinGen S := by rw [htriple]; simp
    have hc_mem : c ∈ MinGen S := by rw [htriple]; simp
    have hgen : ∀ x ∈ S, ∃ u v w : ℕ, x = u * a + v * b + w * c := by
      intro x hx
      have hcl : x ∈ AddSubmonoid.closure ({a, b, c} : Set ℕ) := by
        rw [← htriple]; exact mem_closure_minGen hx
      exact closure_triple_mem hcl
    have hpf2 : (PF S).ncard ≤ 2 :=
      pf_ncard_le_two_of_three_gen ha_mem.1 hb_mem.1 hc_mem.1 ha_mem.2.1 hb_mem.2.1 hc_mem.2.1 hgen
    have hbound := conductor_le_pf_add_one_mul_sporadic hS
    rw [h3]
    exact le_trans hbound (Nat.mul_le_mul_right _ (by omega))

end WilfNumericalSemigroupConjecture
