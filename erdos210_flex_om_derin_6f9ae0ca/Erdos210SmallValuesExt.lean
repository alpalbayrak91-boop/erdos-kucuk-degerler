import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Erdos Problem 210: Exact Small Values `f 3 = 3`, `f 4 = 3`, `f 5 = 4`, `f 6 = 3` and `f 8 <= 4`

Extension module for `FLEX-OM-DERIN-6F9AE0CA` (OEIS A003034) using the exact
`EuclideanGeometry.ordinaryLines` and `Erdos210.f` definitions from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/210.lean`).

Proves with zero `sorry`, zero `native_decide`, and only standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):
- `erdos_210_f3 : f 3 = 3`
- `erdos_210_f4 : f 4 = 3`
- `erdos_210_f5 : f 5 = 4`
- `erdos_210_f6 : f 6 = 3` (complete quadrilateral upper bound + mod-3 Sylvester-Gallai lower bound)
- `erdos_210_f8_le_four : f 8 ≤ 4` (affine rational projection of Boroczky's 8-point configuration)
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SylvesterGallaiExt

open RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private noncomputable def areaSq (u v : V) : ℝ :=
  ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2

private lemma areaSq_nonneg (u v : V) : 0 ≤ areaSq u v := by
  have h := abs_real_inner_le_norm u v
  have := pow_le_pow_left₀ (abs_nonneg ⟪u, v⟫) h 2
  dsimp [areaSq]
  nlinarith [sq_abs ⟪u, v⟫]

private lemma areaSq_comm (u v : V) : areaSq u v = areaSq v u := by
  simp only [areaSq, real_inner_comm v u]
  ring

private lemma areaSq_smul (u v : V) (t : ℝ) :
    areaSq (t • u) v = t ^ 2 * areaSq u v := by
  simp [areaSq, norm_smul, real_inner_smul_left, mul_pow]
  ring

private lemma areaSq_shear (u v : V) (t : ℝ) : areaSq u (v + t • u) = areaSq u v := by
  simp only [areaSq, norm_add_sq_real, inner_add_right, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_self_eq_norm_sq,
    real_inner_comm v u]
  ring

private lemma areaSq_zero_iff {u v : V} (hu : u ≠ 0) :
    areaSq u v = 0 ↔ ∃ t : ℝ, v = t • u := by
  have hn : 0 < ‖u‖ ^ 2 := by positivity
  constructor
  · intro h
    refine ⟨⟪u, v⟫ / ‖u‖ ^ 2, ?_⟩
    have hz : ‖v - (⟪u, v⟫ / ‖u‖ ^ 2) • u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real]
      simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm v u]
      dsimp [areaSq] at h
      field_simp
      rw [← real_inner_comm u v] at h
      nlinarith
    have : v - (⟪u, v⟫ / ‖u‖ ^ 2) • u = 0 :=
      norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hz)
    exact sub_eq_zero.mp this
  · rintro ⟨t, rfl⟩
    simp [areaSq, norm_smul, real_inner_smul_right, mul_pow]
    ring

private lemma mem_line {a b x : V} :
    x ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨t, by simpa [add_comm] using ht.symm⟩

private noncomputable def heightSq (p a b : V) : ℝ :=
  areaSq (b - a) (p - a) / ‖b - a‖ ^ 2

private lemma areaSq_pos {p a b : V} (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b]) :
    0 < areaSq (b - a) (p - a) := by
  refine lt_of_le_of_ne (areaSq_nonneg _ _) ?_
  intro h
  obtain ⟨t, ht⟩ := (areaSq_zero_iff (sub_ne_zero.mpr hab.symm)).mp h.symm
  apply hp
  exact mem_line.mpr ⟨t, by rw [← ht]; abel⟩

private lemma off_line {a b p x y : V} (hp : p ∉ line[ℝ, a, b])
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) (hxy : x ≠ y) :
    x ∉ line[ℝ, p, y] := by
  intro h
  have hc := collinear_insert_of_mem_affineSpan_pair h
  have hp' : p ∈ line[ℝ, x, y] :=
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
  exact hp ((affineSpan_pair_le_of_mem_of_mem hx hy) hp')

private lemma areaSq_triangle (p x y : V) :
    areaSq (y - p) (x - p) = areaSq (x - y) (p - y) := by
  have h₁ : x - p = (x - y) + (y - p) := by abel
  have h₂ : p - y = -(y - p) := by abel
  rw [h₁]
  have he := areaSq_shear (y - p) (x - y) 1
  simp only [one_smul] at he
  rw [he, areaSq_comm, h₂]
  simp only [areaSq, norm_neg, inner_neg_right, neg_sq]

private lemma heightSq_lt {a b p x y : V} (hab : a ≠ b) (hp : p ∉ line[ℝ, a, b])
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b])
    (hs : 0 ≤ ⟪x - p, b - a⟫ * ⟪y - p, b - a⟫)
    (ho : ⟪x - p, b - a⟫ ^ 2 ≤ ⟪y - p, b - a⟫ ^ 2) :
    heightSq x p y < heightSq p a b := by
  obtain ⟨s, hx'⟩ := mem_line.mp hx
  obtain ⟨t, hy'⟩ := mem_line.mp hy
  let v := b - a
  let A := areaSq v (p - a)
  let X := ⟪x - p, v⟫
  let Y := ⟪y - p, v⟫
  have hv : 0 < ‖v‖ ^ 2 := by
    have : v ≠ 0 := sub_ne_zero.mpr hab.symm
    positivity
  have hA : 0 < A := areaSq_pos hab hp
  have hy₀ : y - p ≠ 0 := sub_ne_zero.mpr (fun h => hp (h ▸ hy))
  have hypos : 0 < ‖y - p‖ ^ 2 := by positivity
  have hd : Y - X = (t - s) * ‖v‖ ^ 2 := by
    dsimp [X, Y]
    rw [← inner_sub_left]
    have : y - p - (x - p) = (t - s) • v := by rw [hx', hy']; module
    rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have ha : areaSq (y - p) (x - p) = (s - t) ^ 2 * A := by
    rw [areaSq_triangle]
    have h₁ : x - y = (s - t) • v := by rw [hx', hy']; module
    have h₂ : p - y = (p - a) + (-t) • v := by rw [hy']; module
    rw [h₁, h₂, areaSq_smul, areaSq_shear]
  have hn : ‖y - p‖ ^ 2 * ‖v‖ ^ 2 = A + Y ^ 2 := by
    have h : areaSq v (y - p) = A := by
      have : y - p = -(p - a) + t • v := by rw [hy']; module
      rw [this, areaSq_shear]
      change areaSq v (-(p - a)) = areaSq v (p - a)
      simp only [areaSq, norm_neg, inner_neg_right, neg_sq]
    dsimp [areaSq, A, Y] at h ⊢
    rw [← real_inner_comm v (y - p)] at h
    linarith
  have hXY : X ^ 2 ≤ X * Y := by
    nlinarith [sq_nonneg (X * Y - X ^ 2)]
  have hstrict : (Y - X) ^ 2 < A + Y ^ 2 := by nlinarith
  rw [heightSq, heightSq, div_lt_div_iff₀ hypos hv]
  have heq : areaSq (y - p) (x - p) * ‖v‖ ^ 2 * ‖v‖ ^ 2 = A * (Y - X) ^ 2 := by
    rw [ha, hd]
    ring
  have hmul := mul_lt_mul_of_pos_left hstrict hA
  rw [← hn, ← heq] at hmul
  nlinarith

private lemma same_side_pair (f : Fin 3 → ℝ) :
    ∃ i j, i ≠ j ∧ 0 ≤ f i * f j ∧ (f i) ^ 2 ≤ (f j) ^ 2 := by
  have hsign : 0 ≤ f 0 * f 1 ∨ 0 ≤ f 1 * f 2 ∨ 0 ≤ f 0 * f 2 := by
    rcases le_total 0 (f 0) with h₀ | h₀ <;>
      rcases le_total 0 (f 1) with h₁ | h₁ <;>
        rcases le_total 0 (f 2) with h₂ | h₂ <;>
          first | (left; nlinarith) | (right; left; nlinarith) | (right; right; nlinarith)
  have hpair (i j : Fin 3) (hij : i ≠ j) (hs : 0 ≤ f i * f j) :
      ∃ i j, i ≠ j ∧ 0 ≤ f i * f j ∧ (f i) ^ 2 ≤ (f j) ^ 2 := by
    rcases le_total ((f i) ^ 2) ((f j) ^ 2) with ho | ho
    · exact ⟨i, j, hij, hs, ho⟩
    · exact ⟨j, i, hij.symm, by simpa [mul_comm] using hs, ho⟩
  rcases hsign with h | h | h
  · exact hpair 0 1 (by decide) h
  · exact hpair 1 2 (by decide) h
  · exact hpair 0 2 (by decide) h

private lemma exists_off_line (s : Finset V) (hs : ¬ Collinear ℝ (s : Set V)) :
    ∃ p ∈ s, ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ p ∉ line[ℝ, a, b] := by
  classical
  by_contra! h
  apply hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using collinear_empty ℝ V
  by_cases hall : ∀ b ∈ s, b = a
  · exact (collinear_singleton ℝ a).subset (by simpa using hall)
  push Not at hall
  obtain ⟨b, hb, hba⟩ := hall
  rw [collinear_iff_of_mem ha]
  refine ⟨b - a, ?_⟩
  intro p hp
  obtain ⟨t, ht⟩ := mem_line.mp (h p hp a ha b hb hba.symm)
  exact ⟨t, by simpa [vadd_eq_add, add_comm] using ht⟩

theorem exists_ordinary_line (s : Finset V) (hs : ¬ Collinear ℝ (s : Set V)) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∀ p ∈ s, p ∈ line[ℝ, a, b] → p = a ∨ p = b := by
  classical
  let T := (s ×ˢ s ×ˢ s).filter
    (fun q : V × V × V => q.2.1 ≠ q.2.2 ∧ q.1 ∉ line[ℝ, q.2.1, q.2.2])
  have hT (p a b : V) : (p, a, b) ∈ T ↔
      p ∈ s ∧ a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ p ∉ line[ℝ, a, b] := by
    simp [T, and_assoc]
  obtain ⟨p, hp, a, ha, b, hb, hab, hpab⟩ := exists_off_line s hs
  have hne : T.Nonempty := ⟨(p, a, b), (hT p a b).mpr ⟨hp, ha, hb, hab, hpab⟩⟩
  obtain ⟨⟨p, a, b⟩, hmem, hmin⟩ :=
    T.exists_min_image (fun q => heightSq q.1 q.2.1 q.2.2) hne
  obtain ⟨hp, ha, hb, hab, hpab⟩ := (hT p a b).mp hmem
  refine ⟨a, ha, b, hb, hab, ?_⟩
  intro c hc hcL
  by_contra! h
  let q : Fin 3 → V := ![a, b, c]
  have hqS (i) : q i ∈ s := by fin_cases i <;> assumption
  have hqL (i) : q i ∈ line[ℝ, a, b] := by
    fin_cases i
    · exact left_mem_affineSpan_pair ℝ a b
    · exact right_mem_affineSpan_pair ℝ a b
    · exact hcL
  have hq : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
  let f : Fin 3 → ℝ := fun i => ⟪q i - p, b - a⟫
  obtain ⟨i, j, hij, hsign, horder⟩ := same_side_pair f
  have hpj : p ≠ q j := fun he => hpab (he ▸ hqL j)
  have hnew : (q i, p, q j) ∈ T := (hT _ _ _).mpr
    ⟨hqS i, hp, hqS j, hpj, off_line hpab (hqL i) (hqL j) (fun he => hij (hq he))⟩
  exact (not_lt_of_ge (hmin _ hnew))
    (heightSq_lt hab hpab (hqL i) (hqL j) hsign horder)

end SylvesterGallaiExt

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def ordinaryLines (s : Finset V) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (s.filter fun p => p ∈ L).card = 2

open scoped Classical in
theorem mem_ordinaryLines {s : Finset V} {L : AffineSubspace ℝ V} :
    L ∈ ordinaryLines s ↔
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ line[ℝ, a, b] = L) ∧
        (s.filter fun p => p ∈ L).card = 2 := by
  classical
  simp only [ordinaryLines, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩, hc⟩
    exact ⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩
  · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩
    exact ⟨⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩, hc⟩

theorem ordinaryLines_nonempty {s : Finset V} (hs : ¬ Collinear ℝ (s : Set V)) :
    (ordinaryLines s).Nonempty := by
  classical
  obtain ⟨a, ha, b, hb, hab, h⟩ := SylvesterGallaiExt.exists_ordinary_line s hs
  refine ⟨line[ℝ, a, b], mem_ordinaryLines.mpr ⟨⟨a, ha, b, hb, hab, rfl⟩, ?_⟩⟩
  have heq : (s.filter fun p => p ∈ line[ℝ, a, b]) = {a, b} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun hp => h p hp.1 hp.2
    · intro hp
      rcases hp with hp | hp
      · subst p
        exact ⟨ha, left_mem_affineSpan_pair ℝ a b⟩
      · subst p
        exact ⟨hb, right_mem_affineSpan_pair ℝ a b⟩
  simp [heq, hab]

end EuclideanGeometry

namespace Erdos210Ext

open EuclideanGeometry
open scoped Classical

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

private theorem f_le {n : ℕ} {s : Finset ℝ²} (hn : s.card = n)
    (hs : ¬ Collinear ℝ (s : Set ℝ²)) : f n ≤ (ordinaryLines s).card :=
  csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨s, hn, hs, rfl⟩

private noncomputable def pt (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

private lemma pt_mem_line {x1 y1 x2 y2 x3 y3 : ℝ} (t : ℝ)
    (hx : x1 + t * (x2 - x1) = x3) (hy : y1 + t * (y2 - y1) = y3) :
    pt x3 y3 ∈ line[ℝ, pt x1 y1, pt x2 y2] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨t, ?_⟩
  ext i
  fin_cases i <;> simp [pt, AffineMap.lineMap_apply] <;> linarith

/-! ### General Reusable Combinatorial Lower-Bound Lemmas -/

/-- If `s` is noncollinear and `L = line[ℝ, u, v]` splits `s` into `A = s ∩ L` and `B = s \ L`,
then `B.card * (A.card + 1 - B.card) ≤ (ordinaryLines s).card`. -/
private lemma line_split_lower_bound {s : Finset ℝ²} (hs_ncol : ¬ Collinear ℝ (s : Set ℝ²))
    (u v : ℝ²) :
    let A := s.filter fun p => p ∈ line[ℝ, u, v]
    let B := s.filter fun p => p ∉ line[ℝ, u, v]
    A.card + B.card = s.card ∧ 1 ≤ B.card ∧
      B.card * (A.card + 1 - B.card) ≤ (ordinaryLines s).card := by
  classical
  intro A B
  have hAB : A.card + B.card = s.card :=
    Finset.card_filter_add_card_filter_not (fun p => p ∈ line[ℝ, u, v])
  have hB_pos : 1 ≤ B.card := by
    by_contra! hB0
    have hBe : B = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hs_ncol
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨u, v - u, ?_⟩
    intro p hp
    have hp' : p ∈ s := Finset.mem_coe.mp hp
    have hpL : p ∈ line[ℝ, u, v] := by
      by_contra hnot
      have : p ∈ B := Finset.mem_filter.mpr ⟨hp', hnot⟩
      rw [hBe] at this
      exact Finset.notMem_empty p this
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
    refine ⟨t, ?_⟩
    simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm
  have hA_inter (p : ℝ²) (hpB : p ∈ B) (q : ℝ²) (_hqp : q ≠ p) :
      (A.filter fun x => x ∈ line[ℝ, p, q]).card ≤ 1 := by
    have hpnot : p ∉ line[ℝ, u, v] := (Finset.mem_filter.mp hpB).2
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    by_contra hxy
    have hxA : x ∈ line[ℝ, u, v] := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hyA : y ∈ line[ℝ, u, v] := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    have hxL : x ∈ line[ℝ, p, q] := (Finset.mem_filter.mp hx).2
    have hyL : y ∈ line[ℝ, p, q] := (Finset.mem_filter.mp hy).2
    have heq1 : line[ℝ, x, y] = line[ℝ, u, v] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxA hyA hxy
    have heq2 : line[ℝ, x, y] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hxy
    have hpL : p ∈ line[ℝ, u, v] := by
      rw [← heq1, heq2]
      exact left_mem_affineSpan_pair ℝ p q
    exact hpnot hpL
  let goodA (p : ℝ²) : Finset ℝ² :=
    A.filter fun x => ∀ q ∈ B, q ≠ p → x ∉ line[ℝ, p, q]
  let ordFrom (p : ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    (goodA p).image fun x => line[ℝ, p, x]
  have hgoodA_card (p : ℝ²) (hpB : p ∈ B) : A.card + 1 - B.card ≤ (goodA p).card := by
    have hsub : A \ goodA p ⊆ (B.erase p).biUnion fun q => A.filter fun x => x ∈ line[ℝ, p, q] := by
      intro x hx
      obtain ⟨hxA, hxnot⟩ := Finset.mem_sdiff.mp hx
      simp only [goodA, Finset.mem_filter, not_and, not_forall, not_not] at hxnot
      obtain ⟨q, hqB, hqp, hxq⟩ := hxnot hxA
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hqB⟩,
        Finset.mem_filter.mpr ⟨hxA, hxq⟩⟩
    have hbad : (A \ goodA p).card ≤ B.card - 1 := by
      calc
        (A \ goodA p).card ≤ ((B.erase p).biUnion fun q =>
            A.filter fun x => x ∈ line[ℝ, p, q]).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ B.erase p, (A.filter fun x => x ∈ line[ℝ, p, q]).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ B.erase p, 1 := by
          refine Finset.sum_le_sum fun q hq => ?_
          exact hA_inter p hpB q (Finset.mem_erase.mp hq).1
        _ = (B.erase p).card := by simp
        _ = B.card - 1 := Finset.card_erase_of_mem hpB
    have hpart : (A \ goodA p).card + (goodA p).card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
    omega
  have hline_filter (p : ℝ²) (hpB : p ∈ B) (x : ℝ²) (hxG : x ∈ goodA p) :
      s.filter (fun z => z ∈ line[ℝ, p, x]) = {p, x} := by
    have hps : p ∈ s := (Finset.mem_filter.mp hpB).1
    have hpnot : p ∉ line[ℝ, u, v] := (Finset.mem_filter.mp hpB).2
    have hxA : x ∈ A := (Finset.mem_filter.mp hxG).1
    have hxs : x ∈ s := (Finset.mem_filter.mp hxA).1
    have hxL : x ∈ line[ℝ, u, v] := (Finset.mem_filter.mp hxA).2
    have hxgood : ∀ q ∈ B, q ≠ p → x ∉ line[ℝ, p, q] := (Finset.mem_filter.mp hxG).2
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzs, hzline⟩
      by_cases hzL : z ∈ line[ℝ, u, v]
      · right
        by_contra hzx
        have heq1 : line[ℝ, x, z] = line[ℝ, u, v] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hzL (Ne.symm hzx)
        have heq2 : line[ℝ, x, z] = line[ℝ, p, x] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ p x) hzline
            (Ne.symm hzx)
        have hpL : p ∈ line[ℝ, u, v] := by
          rw [← heq1, heq2]
          exact left_mem_affineSpan_pair ℝ p x
        exact hpnot hpL
      · left
        by_contra hzp
        have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hzs, hzL⟩
        have heq : line[ℝ, p, z] = line[ℝ, p, x] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p x) hzline
            (Ne.symm hzp)
        have hx_in : x ∈ line[ℝ, p, z] := by
          rw [heq]
          exact right_mem_affineSpan_pair ℝ p x
        exact hxgood z hzB hzp hx_in
    · rintro (hz | hz)
      · rw [hz]; exact ⟨hps, left_mem_affineSpan_pair ℝ p x⟩
      · rw [hz]; exact ⟨hxs, right_mem_affineSpan_pair ℝ p x⟩
  have hordFrom_sub (p : ℝ²) (hpB : p ∈ B) : ordFrom p ⊆ ordinaryLines s := by
    intro M hM
    obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.mp hM
    have hps : p ∈ s := (Finset.mem_filter.mp hpB).1
    have hpnot : p ∉ line[ℝ, u, v] := (Finset.mem_filter.mp hpB).2
    have hxA : x ∈ A := (Finset.mem_filter.mp hxG).1
    have hxs : x ∈ s := (Finset.mem_filter.mp hxA).1
    have hxL : x ∈ line[ℝ, u, v] := (Finset.mem_filter.mp hxA).2
    have hpx : p ≠ x := fun he => hpnot (he ▸ hxL)
    refine mem_ordinaryLines.mpr ⟨⟨p, hps, x, hxs, hpx, rfl⟩, ?_⟩
    rw [hline_filter p hpB x hxG]
    simp [hpx]
  have hordFrom_card (p : ℝ²) (hpB : p ∈ B) : (ordFrom p).card = (goodA p).card := by
    apply Finset.card_image_of_injOn
    intro x hxG y hyG hxy
    dsimp only at hxy
    have hy_in : y ∈ s.filter (fun z => z ∈ line[ℝ, p, x]) := by
      have hyA : y ∈ A := (Finset.mem_filter.mp hyG).1
      have hys : y ∈ s := (Finset.mem_filter.mp hyA).1
      refine Finset.mem_filter.mpr ⟨hys, ?_⟩
      rw [hxy]
      exact right_mem_affineSpan_pair ℝ p y
    rw [hline_filter p hpB x hxG] at hy_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with rfl | rfl
    · exfalso
      exact (Finset.mem_filter.mp hpB).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hyG).1).2
    · rfl
  have hdisj : Set.PairwiseDisjoint (B : Set ℝ²) ordFrom := by
    intro p1 hp1 p2 hp2 hne
    change Disjoint (ordFrom p1) (ordFrom p2)
    rw [Finset.disjoint_left]
    intro M hM1 hM2
    obtain ⟨x1, hx1G, rfl⟩ := Finset.mem_image.mp hM1
    obtain ⟨x2, _, hM2eq⟩ := Finset.mem_image.mp hM2
    have hp2_in : p2 ∈ s.filter (fun z => z ∈ line[ℝ, p1, x1]) := by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp2).1, ?_⟩
      rw [← hM2eq]
      exact left_mem_affineSpan_pair ℝ p2 x2
    rw [hline_filter p1 hp1 x1 hx1G] at hp2_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp2_in
    rcases hp2_in with h21 | h2x
    · exact hne h21.symm
    · have hx1L : x1 ∈ line[ℝ, u, v] :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx1G).1).2
      exact (Finset.mem_filter.mp hp2).2 (h2x ▸ hx1L)
  refine ⟨hAB, hB_pos, ?_⟩
  calc
    B.card * (A.card + 1 - B.card) = ∑ _p ∈ B, (A.card + 1 - B.card) := by simp
    _ ≤ ∑ p ∈ B, (ordFrom p).card := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [hordFrom_card p hp]
      exact hgoodA_card p hp
    _ = (B.biUnion ordFrom).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (ordinaryLines s).card := Finset.card_le_card (Finset.biUnion_subset.mpr hordFrom_sub)

/-- Ordered-pair double counting when every line contains at most 2 points. -/
private lemma ordered_pair_count_le2 {s : Finset ℝ²}
    (hmax : ∀ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
      (s.filter fun p => p ∈ L).card ≤ 2) :
    s.card * s.card - s.card = 2 * (ordinaryLines s).card := by
  classical
  let P : Finset (ℝ² × ℝ²) := (s ×ˢ s).filter fun p => p.1 ≠ p.2
  let lines : Finset (AffineSubspace ℝ ℝ²) := P.image fun p => line[ℝ, p.1, p.2]
  have hP_card : P.card = s.card * s.card - s.card := by
    have hP_off : P = s.offDiag := by
      ext ⟨a, b⟩
      simp [P, Finset.mem_offDiag, and_assoc]
    rw [hP_off, Finset.offDiag_card]
  have hord_eq : ordinaryLines s = lines := by
    ext L
    simp only [mem_ordinaryLines, lines, P, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩
      exact ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩
      refine ⟨⟨a, ha, b, hb, hab, rfl⟩, ?_⟩
      have hge : 2 ≤ (s.filter fun p => p ∈ line[ℝ, a, b]).card := by
        have hsub : ({a, b} : Finset ℝ²) ⊆ s.filter fun p => p ∈ line[ℝ, a, b] := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · rw [hx]; exact Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ℝ a b⟩
          · rw [hx]; exact Finset.mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ℝ a b⟩
        calc 2 = ({a, b} : Finset ℝ²).card := by simp [hab]
          _ ≤ (s.filter fun p => p ∈ line[ℝ, a, b]).card := Finset.card_le_card hsub
      have hle := hmax line[ℝ, a, b] (Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩)
      exact Nat.le_antisymm hle hge
  have hfiber (L : AffineSubspace ℝ ℝ²) (hL : L ∈ lines) :
      (P.filter fun p => line[ℝ, p.1, p.2] = L).card = 2 := by
    obtain ⟨⟨u, v⟩, huvP, rfl⟩ := Finset.mem_image.mp hL
    have heq : (P.filter fun p => line[ℝ, p.1, p.2] = line[ℝ, u, v]) =
        (s.filter fun x => x ∈ line[ℝ, u, v]).offDiag := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hline⟩
        refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩, hab⟩
        · rw [← hline]; exact left_mem_affineSpan_pair ℝ a b
        · rw [← hline]; exact right_mem_affineSpan_pair ℝ a b
      · rintro ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩
        exact ⟨⟨⟨ha, hb⟩, hab⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hab⟩
    have hc2 : (s.filter fun x => x ∈ line[ℝ, u, v]).card = 2 := by
      have hmem : line[ℝ, u, v] ∈ ordinaryLines s := by
        rw [hord_eq]
        exact Finset.mem_image.mpr ⟨(u, v), huvP, rfl⟩
      exact (mem_ordinaryLines.mp hmem).2
    rw [heq, Finset.offDiag_card, hc2]
  have hsum : P.card = ∑ L ∈ lines, (P.filter fun p => line[ℝ, p.1, p.2] = L).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro p hp
    exact Finset.mem_image_of_mem _ hp
  rw [← hP_card, hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm, hord_eq]

/-- Ordered-pair double counting when every line contains at most 3 points. -/
private lemma ordered_pair_count_le3 {s : Finset ℝ²}
    (hmax : ∀ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
      (s.filter fun p => p ∈ L).card ≤ 3) :
    ∃ t3 : ℕ, s.card * s.card - s.card = 2 * (ordinaryLines s).card + 6 * t3 := by
  classical
  let P : Finset (ℝ² × ℝ²) := (s ×ˢ s).filter fun p => p.1 ≠ p.2
  let lines : Finset (AffineSubspace ℝ ℝ²) := P.image fun p => line[ℝ, p.1, p.2]
  have hord_eq : ordinaryLines s = lines.filter fun L => (s.filter fun p => p ∈ L).card = 2 := by
    ext L
    simp only [mem_ordinaryLines, Finset.mem_filter, lines, P, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩
      exact ⟨⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩, hc⟩
    · rintro ⟨⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab⟩, rfl⟩, hc⟩
      exact ⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩
  have hP_card : P.card = s.card * s.card - s.card := by
    have hP_off : P = s.offDiag := by
      ext ⟨a, b⟩
      simp [P, Finset.mem_offDiag, and_assoc]
    rw [hP_off, Finset.offDiag_card]
  have hfiber (L : AffineSubspace ℝ ℝ²) (hL : L ∈ lines) :
      (P.filter fun p => line[ℝ, p.1, p.2] = L).card =
        (s.filter fun x => x ∈ L).card * (s.filter fun x => x ∈ L).card -
          (s.filter fun x => x ∈ L).card := by
    obtain ⟨⟨u, v⟩, huvP, rfl⟩ := Finset.mem_image.mp hL
    have heq : (P.filter fun p => line[ℝ, p.1, p.2] = line[ℝ, u, v]) =
        (s.filter fun x => x ∈ line[ℝ, u, v]).offDiag := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hline⟩
        refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩, hab⟩
        · rw [← hline]; exact left_mem_affineSpan_pair ℝ a b
        · rw [← hline]; exact right_mem_affineSpan_pair ℝ a b
      · rintro ⟨⟨ha, haL⟩, ⟨hb, hbL⟩, hab⟩
        exact ⟨⟨⟨ha, hb⟩, hab⟩, affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hab⟩
    rw [heq, Finset.offDiag_card]
  have hline_card_ge2 (L : AffineSubspace ℝ ℝ²) (hL : L ∈ lines) :
      2 ≤ (s.filter fun x => x ∈ L).card := by
    obtain ⟨⟨u, v⟩, huvP, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨huvs, huv⟩ := Finset.mem_filter.mp huvP
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huvs
    have hsub : ({u, v} : Finset ℝ²) ⊆ s.filter fun x => x ∈ line[ℝ, u, v] := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact Finset.mem_filter.mpr ⟨hu, left_mem_affineSpan_pair ℝ u v⟩
      · rw [hx]; exact Finset.mem_filter.mpr ⟨hv, right_mem_affineSpan_pair ℝ u v⟩
    calc 2 = ({u, v} : Finset ℝ²).card := by simp [huv]
      _ ≤ (s.filter fun x => x ∈ line[ℝ, u, v]).card := Finset.card_le_card hsub
  have hsum : P.card = ∑ L ∈ lines, (P.filter fun p => line[ℝ, p.1, p.2] = L).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro p hp
    exact Finset.mem_image_of_mem _ hp
  let L3 : Finset (AffineSubspace ℝ ℝ²) :=
    lines.filter fun L => (s.filter fun p => p ∈ L).card = 3
  refine ⟨L3.card, ?_⟩
  rw [← hP_card, hsum, ← Finset.sum_filter_add_sum_filter_not lines
    (fun L => (s.filter fun p => p ∈ L).card = 2)]
  have h1 : ∑ L ∈ lines.filter (fun L => (s.filter fun p => p ∈ L).card = 2),
      (P.filter fun p => line[ℝ, p.1, p.2] = L).card = 2 * (ordinaryLines s).card := by
    have hval : ∀ L ∈ lines.filter (fun L => (s.filter fun p => p ∈ L).card = 2),
        (P.filter fun p => line[ℝ, p.1, p.2] = L).card = 2 := by
      intro L hL
      obtain ⟨hLmem, hL2⟩ := Finset.mem_filter.mp hL
      rw [hfiber L hLmem, hL2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_comm, hord_eq]
  have h2 : ∑ L ∈ lines.filter (fun L => ¬ (s.filter fun p => p ∈ L).card = 2),
      (P.filter fun p => line[ℝ, p.1, p.2] = L).card = 6 * L3.card := by
    have hfilt : lines.filter (fun L => ¬ (s.filter fun p => p ∈ L).card = 2) = L3 := by
      ext L
      simp only [L3, Finset.mem_filter]
      constructor
      · rintro ⟨hLmem, hne2⟩
        have hge2 := hline_card_ge2 L hLmem
        have hle3 := hmax L hLmem
        exact ⟨hLmem, by omega⟩
      · rintro ⟨hLmem, h3⟩
        exact ⟨hLmem, by omega⟩
    rw [hfilt]
    have hval : ∀ L ∈ L3, (P.filter fun p => line[ℝ, p.1, p.2] = L).card = 6 := by
      intro L hL
      obtain ⟨hLmem, hL3⟩ := Finset.mem_filter.mp hL
      rw [hfiber L hLmem, hL3]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2]

/-- Helper to exclude any pair belonging to a collinear triple from `ordinaryLines`. -/
private lemma not_ord_of_triple_gen {N : ℕ} {pts : Fin N → ℝ²}
    (hinj : Function.Injective pts) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hk : pts k ∈ line[ℝ, pts i, pts j]) :
    ∀ a b : Fin N, a ∈ ({i, j, k} : Finset (Fin N)) → b ∈ ({i, j, k} : Finset (Fin N)) →
      a ≠ b → line[ℝ, pts a, pts b] ∉ ordinaryLines (Finset.univ.image pts) := by
  classical
  intro a b ha hb hab hord
  have hmem (u : Fin N) (hu : u ∈ ({i, j, k} : Finset (Fin N))) :
      pts u ∈ line[ℝ, pts i, pts j] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact hk
  have hline : line[ℝ, pts a, pts b] = line[ℝ, pts i, pts j] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (hmem a ha) (hmem b hb)
      (fun he => hab (hinj he))
  have hcard : ((Finset.univ.image pts).filter fun p => p ∈ line[ℝ, pts i, pts j]).card = 2 := by
    rw [← hline]
    exact (mem_ordinaryLines.mp hord).2
  have hsub : ({pts i, pts j, pts k} : Finset ℝ²) ⊆
      (Finset.univ.image pts).filter fun p => p ∈ line[ℝ, pts i, pts j] := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem pts (Finset.mem_univ _), left_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem pts (Finset.mem_univ _), right_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem pts (Finset.mem_univ _), hk⟩
  have h3 : ({pts i, pts j, pts k} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact fun he => hjk (hinj he)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun he => hij (hinj he), fun he => hik (hinj he)⟩
  have hle := Finset.card_le_card hsub
  omega

/-! ### Exact Value 1: `f 3 = 3` -/

private noncomputable def t3Pt : Fin 3 → ℝ²
  | 0 => pt 0 0
  | 1 => pt 1 0
  | 2 => pt 0 1

private lemma t3Pt_injective : Function.Injective t3Pt := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num [t3Pt, pt] at h0; done)
    | (exfalso; have h1 := congrArg (fun p : ℝ² => p 1) h; norm_num [t3Pt, pt] at h1)

private noncomputable def t3Set : Finset ℝ² := Finset.univ.image t3Pt

private lemma t3Set_card : t3Set.card = 3 := by
  rw [t3Set, Finset.card_image_of_injective _ t3Pt_injective, Finset.card_univ, Fintype.card_fin]

private lemma t3Set_not_collinear : ¬ Collinear ℝ (t3Set : Set ℝ²) := by
  intro h
  have h01 : t3Pt 0 ≠ t3Pt 1 := fun he => by have := t3Pt_injective he; contradiction
  have hmem : t3Pt 2 ∈ line[ℝ, t3Pt 0, t3Pt 1] :=
    h.mem_affineSpan_of_mem_of_ne
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem t3Pt (Finset.mem_univ 0)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem t3Pt (Finset.mem_univ 1)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem t3Pt (Finset.mem_univ 2))) h01
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have h1 := congrArg (fun p : ℝ² => p 1) ht
  norm_num [t3Pt, pt, AffineMap.lineMap_apply] at h1

private lemma ordinaryLines_t3_card_eq_three {s : Finset ℝ²}
    (hs_card : s.card = 3) (hs_ncol : ¬ Collinear ℝ (s : Set ℝ²)) :
    (ordinaryLines s).card = 3 := by
  classical
  have hmax : ∀ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
      (s.filter fun p => p ∈ L).card ≤ 2 := by
    intro L hL
    by_contra! h3
    obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp hL
    dsimp only at h3
    obtain ⟨hAB, hB_pos, _⟩ := line_split_lower_bound hs_ncol u v
    omega
  have hcnt := ordered_pair_count_le2 hmax
  rw [hs_card] at hcnt
  omega

theorem erdos_210_f3 : f 3 = 3 := by
  apply Nat.le_antisymm
  · have hle := f_le t3Set_card t3Set_not_collinear
    rw [ordinaryLines_t3_card_eq_three t3Set_card t3Set_not_collinear] at hle
    exact hle
  · have hne : {m : ℕ | ∃ s : Finset ℝ²,
        s.card = 3 ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}.Nonempty :=
      ⟨(ordinaryLines t3Set).card, t3Set, t3Set_card, t3Set_not_collinear, rfl⟩
    refine le_csInf hne ?_
    rintro m ⟨s, hs_card, hs_ncol, rfl⟩
    rw [ordinaryLines_t3_card_eq_three hs_card hs_ncol]

/-! ### Exact Value 2: `f 4 = 3` -/

private noncomputable def np4Pt : Fin 4 → ℝ²
  | 0 => pt 0 0
  | 1 => pt 1 0
  | 2 => pt 2 0
  | 3 => pt 0 1

private lemma np4Pt_injective : Function.Injective np4Pt := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num [np4Pt, pt] at h0; done)
    | (exfalso; have h1 := congrArg (fun p : ℝ² => p 1) h; norm_num [np4Pt, pt] at h1)

private noncomputable def np4Set : Finset ℝ² := Finset.univ.image np4Pt

private lemma np4Set_card : np4Set.card = 4 := by
  rw [np4Set, Finset.card_image_of_injective _ np4Pt_injective, Finset.card_univ, Fintype.card_fin]

private lemma np4Set_not_collinear : ¬ Collinear ℝ (np4Set : Set ℝ²) := by
  intro h
  have h01 : np4Pt 0 ≠ np4Pt 1 := fun he => by have := np4Pt_injective he; contradiction
  have hmem : np4Pt 3 ∈ line[ℝ, np4Pt 0, np4Pt 1] :=
    h.mem_affineSpan_of_mem_of_ne
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem np4Pt (Finset.mem_univ 0)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem np4Pt (Finset.mem_univ 1)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem np4Pt (Finset.mem_univ 3))) h01
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have h1 := congrArg (fun p : ℝ² => p 1) ht
  norm_num [np4Pt, pt, AffineMap.lineMap_apply] at h1

private lemma ordinaryLines_np4_le_three : (ordinaryLines np4Set).card ≤ 3 := by
  classical
  let S : Finset (AffineSubspace ℝ ℝ²) :=
    {line[ℝ, np4Pt 0, np4Pt 3], line[ℝ, np4Pt 1, np4Pt 3], line[ℝ, np4Pt 2, np4Pt 3]}
  have hsub : ordinaryLines np4Set ⊆ S := by
    have ht012 := not_ord_of_triple_gen np4Pt_injective (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
      (by simpa [np4Pt] using pt_mem_line (2 : ℝ) (by norm_num) (by norm_num))
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have hij : i ≠ j := fun he => hab (congrArg np4Pt he)
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (ht012 _ _ (by decide) (by decide) hij hL).elim
      | (simp [S]; done)
      | (rw [AffineSubspace.affineSpan_pair_comm]; simp [S])
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem erdos_210_f4 : f 4 = 3 := by
  apply Nat.le_antisymm
  · exact (f_le np4Set_card np4Set_not_collinear).trans ordinaryLines_np4_le_three
  · have hne : {m : ℕ | ∃ s : Finset ℝ²,
        s.card = 4 ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}.Nonempty :=
      ⟨(ordinaryLines np4Set).card, np4Set, np4Set_card, np4Set_not_collinear, rfl⟩
    refine le_csInf hne ?_
    rintro m ⟨s, hs_card, hs_ncol, rfl⟩
    classical
    by_cases h3 : ∃ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
        3 ≤ (s.filter fun p => p ∈ L).card
    · obtain ⟨L, hL, hA3⟩ := h3
      obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp hL
      dsimp only at *
      obtain ⟨hAB, hB_pos, hlb⟩ := line_split_lower_bound hs_ncol u v
      have hB1 : (s.filter fun p => p ∉ line[ℝ, u, v]).card = 1 := by omega
      have hA3eq : (s.filter fun p => p ∈ line[ℝ, u, v]).card = 3 := by omega
      rw [hB1, hA3eq] at hlb
      omega
    · push Not at h3
      have hmax : ∀ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
          (s.filter fun p => p ∈ L).card ≤ 2 := fun L hL => Nat.lt_succ_iff.mp (h3 L hL)
      have hcnt := ordered_pair_count_le2 hmax
      rw [hs_card] at hcnt
      omega

/-! ### Exact Value 3: `f 5 = 4` -/

private noncomputable def np5Pt : Fin 5 → ℝ²
  | 0 => pt 0 0
  | 1 => pt 1 0
  | 2 => pt 2 0
  | 3 => pt 3 0
  | 4 => pt 0 1

private lemma np5Pt_injective : Function.Injective np5Pt := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num [np5Pt, pt] at h0; done)
    | (exfalso; have h1 := congrArg (fun p : ℝ² => p 1) h; norm_num [np5Pt, pt] at h1)

private noncomputable def np5Set : Finset ℝ² := Finset.univ.image np5Pt

private lemma np5Set_card : np5Set.card = 5 := by
  rw [np5Set, Finset.card_image_of_injective _ np5Pt_injective, Finset.card_univ, Fintype.card_fin]

private lemma np5Set_not_collinear : ¬ Collinear ℝ (np5Set : Set ℝ²) := by
  intro h
  have h01 : np5Pt 0 ≠ np5Pt 1 := fun he => by have := np5Pt_injective he; contradiction
  have hmem : np5Pt 4 ∈ line[ℝ, np5Pt 0, np5Pt 1] :=
    h.mem_affineSpan_of_mem_of_ne
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem np5Pt (Finset.mem_univ 0)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem np5Pt (Finset.mem_univ 1)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem np5Pt (Finset.mem_univ 4))) h01
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have h1 := congrArg (fun p : ℝ² => p 1) ht
  norm_num [np5Pt, pt, AffineMap.lineMap_apply] at h1

private lemma ordinaryLines_np5_le_four : (ordinaryLines np5Set).card ≤ 4 := by
  classical
  let S : Finset (AffineSubspace ℝ ℝ²) :=
    {line[ℝ, np5Pt 0, np5Pt 4], line[ℝ, np5Pt 1, np5Pt 4],
     line[ℝ, np5Pt 2, np5Pt 4], line[ℝ, np5Pt 3, np5Pt 4]}
  have hsub : ordinaryLines np5Set ⊆ S := by
    have ht012 := not_ord_of_triple_gen np5Pt_injective (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
      (by simpa [np5Pt] using pt_mem_line (2 : ℝ) (by norm_num) (by norm_num))
    have ht013 := not_ord_of_triple_gen np5Pt_injective (i := 0) (j := 1) (k := 3)
      (by decide) (by decide) (by decide)
      (by simpa [np5Pt] using pt_mem_line (3 : ℝ) (by norm_num) (by norm_num))
    have ht123 := not_ord_of_triple_gen np5Pt_injective (i := 1) (j := 2) (k := 3)
      (by decide) (by decide) (by decide)
      (by simpa [np5Pt] using pt_mem_line (2 : ℝ) (by norm_num) (by norm_num))
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have hij : i ≠ j := fun he => hab (congrArg np5Pt he)
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (ht012 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht013 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht123 _ _ (by decide) (by decide) hij hL).elim
      | (simp [S]; done)
      | (rw [AffineSubspace.affineSpan_pair_comm]; simp [S])
  have hS4 : S.card ≤ 4 := by
    calc S.card ≤ ({line[ℝ, np5Pt 1, np5Pt 4], line[ℝ, np5Pt 2, np5Pt 4],
          line[ℝ, np5Pt 3, np5Pt 4]} : Finset (AffineSubspace ℝ ℝ²)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
      _ = 4 := rfl
  exact (Finset.card_le_card hsub).trans hS4

theorem erdos_210_f5 : f 5 = 4 := by
  apply Nat.le_antisymm
  · exact (f_le np5Set_card np5Set_not_collinear).trans ordinaryLines_np5_le_four
  · have hne : {m : ℕ | ∃ s : Finset ℝ²,
        s.card = 5 ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}.Nonempty :=
      ⟨(ordinaryLines np5Set).card, np5Set, np5Set_card, np5Set_not_collinear, rfl⟩
    refine le_csInf hne ?_
    rintro m ⟨s, hs_card, hs_ncol, rfl⟩
    classical
    by_cases h3 : ∃ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
        3 ≤ (s.filter fun p => p ∈ L).card
    · obtain ⟨L, hL, hA3⟩ := h3
      obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp hL
      dsimp only at *
      obtain ⟨hAB, hB_pos, hlb⟩ := line_split_lower_bound hs_ncol u v
      have hBcases : (s.filter fun p => p ∉ line[ℝ, u, v]).card = 1 ∨
          (s.filter fun p => p ∉ line[ℝ, u, v]).card = 2 := by omega
      rcases hBcases with hB1 | hB2
      · have hA4 : (s.filter fun p => p ∈ line[ℝ, u, v]).card = 4 := by omega
        rw [hB1, hA4] at hlb; omega
      · have hA3eq : (s.filter fun p => p ∈ line[ℝ, u, v]).card = 3 := by omega
        rw [hB2, hA3eq] at hlb; omega
    · push Not at h3
      have hmax : ∀ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
          (s.filter fun p => p ∈ L).card ≤ 2 := fun L hL => Nat.lt_succ_iff.mp (h3 L hL)
      have hcnt := ordered_pair_count_le2 hmax
      rw [hs_card] at hcnt
      omega

/-! ### Exact Value 4: `f 6 = 3` (Complete Quadrilateral + Mod-3 Sylvester-Gallai) -/

private noncomputable def q6Pt : Fin 6 → ℝ²
  | 0 => pt 0 0
  | 1 => pt 6 0
  | 2 => pt 4 0
  | 3 => pt 0 6
  | 4 => pt 0 8
  | 5 => pt 2 4

private lemma q6Pt_injective : Function.Injective q6Pt := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num [q6Pt, pt] at h0; done)
    | (exfalso; have h1 := congrArg (fun p : ℝ² => p 1) h; norm_num [q6Pt, pt] at h1)

private noncomputable def q6Set : Finset ℝ² := Finset.univ.image q6Pt

private lemma q6Set_card : q6Set.card = 6 := by
  rw [q6Set, Finset.card_image_of_injective _ q6Pt_injective, Finset.card_univ, Fintype.card_fin]

private lemma q6Set_not_collinear : ¬ Collinear ℝ (q6Set : Set ℝ²) := by
  intro h
  have h01 : q6Pt 0 ≠ q6Pt 1 := fun he => by have := q6Pt_injective he; contradiction
  have hmem : q6Pt 3 ∈ line[ℝ, q6Pt 0, q6Pt 1] :=
    h.mem_affineSpan_of_mem_of_ne
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem q6Pt (Finset.mem_univ 0)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem q6Pt (Finset.mem_univ 1)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem q6Pt (Finset.mem_univ 3))) h01
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have h1 := congrArg (fun p : ℝ² => p 1) ht
  norm_num [q6Pt, pt, AffineMap.lineMap_apply] at h1

private lemma ordinaryLines_q6_le_three : (ordinaryLines q6Set).card ≤ 3 := by
  classical
  let S : Finset (AffineSubspace ℝ ℝ²) :=
    {line[ℝ, q6Pt 0, q6Pt 5], line[ℝ, q6Pt 1, q6Pt 4], line[ℝ, q6Pt 2, q6Pt 3]}
  have hsub : ordinaryLines q6Set ⊆ S := by
    have ht012 := not_ord_of_triple_gen q6Pt_injective (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide)
      (by simpa [q6Pt] using pt_mem_line (2 / 3 : ℝ) (by norm_num) (by norm_num))
    have ht034 := not_ord_of_triple_gen q6Pt_injective (i := 0) (j := 3) (k := 4)
      (by decide) (by decide) (by decide)
      (by simpa [q6Pt] using pt_mem_line (4 / 3 : ℝ) (by norm_num) (by norm_num))
    have ht135 := not_ord_of_triple_gen q6Pt_injective (i := 1) (j := 3) (k := 5)
      (by decide) (by decide) (by decide)
      (by simpa [q6Pt] using pt_mem_line (2 / 3 : ℝ) (by norm_num) (by norm_num))
    have ht245 := not_ord_of_triple_gen q6Pt_injective (i := 2) (j := 4) (k := 5)
      (by decide) (by decide) (by decide)
      (by simpa [q6Pt] using pt_mem_line (1 / 2 : ℝ) (by norm_num) (by norm_num))
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have hij : i ≠ j := fun he => hab (congrArg q6Pt he)
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (ht012 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht034 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht135 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht245 _ _ (by decide) (by decide) hij hL).elim
      | (simp [S]; done)
      | (rw [AffineSubspace.affineSpan_pair_comm]; simp [S])
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem erdos_210_f6 : f 6 = 3 := by
  apply Nat.le_antisymm
  · exact (f_le q6Set_card q6Set_not_collinear).trans ordinaryLines_q6_le_three
  · have hne : {m : ℕ | ∃ s : Finset ℝ²,
        s.card = 6 ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}.Nonempty :=
      ⟨(ordinaryLines q6Set).card, q6Set, q6Set_card, q6Set_not_collinear, rfl⟩
    refine le_csInf hne ?_
    rintro m ⟨s, hs_card, hs_ncol, rfl⟩
    classical
    by_cases h4 : ∃ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
        4 ≤ (s.filter fun p => p ∈ L).card
    · obtain ⟨L, hL, hA4⟩ := h4
      obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_image.mp hL
      dsimp only at *
      obtain ⟨hAB, hB_pos, hlb⟩ := line_split_lower_bound hs_ncol u v
      have hBcases : (s.filter fun p => p ∉ line[ℝ, u, v]).card = 1 ∨
          (s.filter fun p => p ∉ line[ℝ, u, v]).card = 2 := by omega
      rcases hBcases with hB1 | hB2
      · have hA5 : (s.filter fun p => p ∈ line[ℝ, u, v]).card = 5 := by omega
        rw [hB1, hA5] at hlb; omega
      · have hA4eq : (s.filter fun p => p ∈ line[ℝ, u, v]).card = 4 := by omega
        rw [hB2, hA4eq] at hlb; omega
    · push Not at h4
      have hmax : ∀ L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]),
          (s.filter fun p => p ∈ L).card ≤ 3 := fun L hL => Nat.lt_succ_iff.mp (h4 L hL)
      obtain ⟨t3, hcnt⟩ := ordered_pair_count_le3 hmax
      have hpos : 1 ≤ (ordinaryLines s).card := (ordinaryLines_nonempty hs_ncol).card_pos
      rw [hs_card] at hcnt
      omega

/-! ### Exact Upper Bound 5: `f 8 ≤ 4` (Affine Integer Realization of Boroczky-8) -/

private noncomputable def b8Pt : Fin 8 → ℝ²
  | 0 => pt 6 6
  | 1 => pt 30 (-30)
  | 2 => pt (-10) 10
  | 3 => pt 30 30
  | 4 => pt 30 0
  | 5 => pt 0 15
  | 6 => pt 10 10
  | 7 => pt (-30) 30

private lemma b8Pt_injective : Function.Injective b8Pt := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; have h0 := congrArg (fun p : ℝ² => p 0) h; norm_num [b8Pt, pt] at h0; done)
    | (exfalso; have h1 := congrArg (fun p : ℝ² => p 1) h; norm_num [b8Pt, pt] at h1)

private noncomputable def b8Set : Finset ℝ² := Finset.univ.image b8Pt

private lemma b8Set_card : b8Set.card = 8 := by
  rw [b8Set, Finset.card_image_of_injective _ b8Pt_injective, Finset.card_univ, Fintype.card_fin]

private lemma b8Set_not_collinear : ¬ Collinear ℝ (b8Set : Set ℝ²) := by
  intro h
  have h01 : b8Pt 0 ≠ b8Pt 1 := fun he => by have := b8Pt_injective he; contradiction
  have hmem : b8Pt 2 ∈ line[ℝ, b8Pt 0, b8Pt 1] :=
    h.mem_affineSpan_of_mem_of_ne
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem b8Pt (Finset.mem_univ 0)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem b8Pt (Finset.mem_univ 1)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem b8Pt (Finset.mem_univ 2))) h01
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have h0 := congrArg (fun p : ℝ² => p 0) ht
  have h1 := congrArg (fun p : ℝ² => p 1) ht
  norm_num [b8Pt, pt, AffineMap.lineMap_apply] at h0 h1
  linarith

private lemma ordinaryLines_b8_le_four : (ordinaryLines b8Set).card ≤ 4 := by
  classical
  let S : Finset (AffineSubspace ℝ ℝ²) :=
    {line[ℝ, b8Pt 0, b8Pt 7], line[ℝ, b8Pt 1, b8Pt 6],
     line[ℝ, b8Pt 2, b8Pt 6], line[ℝ, b8Pt 3, b8Pt 7]}
  have hsub : ordinaryLines b8Set ⊆ S := by
    have ht015 := not_ord_of_triple_gen b8Pt_injective (i := 0) (j := 1) (k := 5)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (-1 / 4 : ℝ) (by norm_num) (by norm_num))
    have ht024 := not_ord_of_triple_gen b8Pt_injective (i := 0) (j := 2) (k := 4)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (-3 / 2 : ℝ) (by norm_num) (by norm_num))
    have ht036 := not_ord_of_triple_gen b8Pt_injective (i := 0) (j := 3) (k := 6)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (1 / 6 : ℝ) (by norm_num) (by norm_num))
    have ht127 := not_ord_of_triple_gen b8Pt_injective (i := 1) (j := 2) (k := 7)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (3 / 2 : ℝ) (by norm_num) (by norm_num))
    have ht134 := not_ord_of_triple_gen b8Pt_injective (i := 1) (j := 3) (k := 4)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (1 / 2 : ℝ) (by norm_num) (by norm_num))
    have ht235 := not_ord_of_triple_gen b8Pt_injective (i := 2) (j := 3) (k := 5)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (1 / 4 : ℝ) (by norm_num) (by norm_num))
    have ht456 := not_ord_of_triple_gen b8Pt_injective (i := 4) (j := 5) (k := 6)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (2 / 3 : ℝ) (by norm_num) (by norm_num))
    have ht457 := not_ord_of_triple_gen b8Pt_injective (i := 4) (j := 5) (k := 7)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (2 : ℝ) (by norm_num) (by norm_num))
    have ht467 := not_ord_of_triple_gen b8Pt_injective (i := 4) (j := 6) (k := 7)
      (by decide) (by decide) (by decide)
      (by simpa [b8Pt] using pt_mem_line (3 : ℝ) (by norm_num) (by norm_num))
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    have hij : i ≠ j := fun he => hab (congrArg b8Pt he)
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact (ht015 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht024 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht036 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht127 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht134 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht235 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht456 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht457 _ _ (by decide) (by decide) hij hL).elim
      | exact (ht467 _ _ (by decide) (by decide) hij hL).elim
      | (simp [S]; done)
      | (rw [AffineSubspace.affineSpan_pair_comm]; simp [S])
  have hS4 : S.card ≤ 4 := by
    calc S.card ≤ ({line[ℝ, b8Pt 1, b8Pt 6], line[ℝ, b8Pt 2, b8Pt 6],
          line[ℝ, b8Pt 3, b8Pt 7]} : Finset (AffineSubspace ℝ ℝ²)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
      _ = 4 := rfl
  exact (Finset.card_le_card hsub).trans hS4

theorem erdos_210_f8_le_four : f 8 ≤ 4 :=
  (f_le b8Set_card b8Set_not_collinear).trans ordinaryLines_b8_le_four


end Erdos210Ext
