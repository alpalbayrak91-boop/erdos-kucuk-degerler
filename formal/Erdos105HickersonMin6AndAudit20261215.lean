import Mathlib.Geometry.Euclidean.Triangle

/-!
# Erdos Problem 105: Hickerson Counterexample, General-Position Dichotomy, and Minimality of n = 6

COI=0 referee formalization for `IS-BLG-95EAF956` (`Erdos105.erdos_105.variants.hickerson` from
`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/105.lean`).

## Main Results
1. `Erdos105.erdos_105.variants.hickerson`: Exact upstream theorem signature disproving the
   `n - 2` bound via the minimum-cardinality integer witness (`|A| = 6, |B| = 4`).
2. `Erdos105.erdos_105_general_position_n_sub_two_true`: Under `NonTrilinear A` (no three points
   of `A` collinear), the `n - 2` statement holds unconditionally for all `|A| = |B| + 2`.
3. `Erdos105.erdos_105_min_card_six` and `Erdos105.erdos_105_card_le_five_true`: Over all of
   `EuclideanSpace ℝ (Fin 2)`, any counterexample with `Disjoint A B`, `A.card = B.card + 2`,
   and `¬ Collinear ℝ (A : Set ℝ²)` satisfies `4 ≤ B.card` and `6 ≤ A.card`. Hence no
   counterexample exists for `|A| ≤ 5`, proving `(|A|, |B|) = (6, 4)` is the global minimum.

Zero `sorry`, zero `admit`, zero `decide`, zero `native_decide`.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open EuclideanGeometry

namespace Erdos105

/-! ### Section 1: Elementary Affine Line Algebra in `ℝ²` -/

private lemma mem_line_iff_coord {u v w : ℝ²} :
    w ∈ line[ℝ, u, v] ↔ ∃ t : ℝ, ∀ i : Fin 2, (1 - t) * u i + t * v i = w i := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    have hi := congrArg (fun p : ℝ² => p i) ht
    simpa [AffineMap.lineMap_apply_module] using hi
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext i
    simpa [AffineMap.lineMap_apply_module] using ht i

private lemma left_mem_line (u v : ℝ²) : u ∈ line[ℝ, u, v] := by
  rw [mem_line_iff_coord]
  exact ⟨0, fun i => by ring⟩

private lemma right_mem_line (u v : ℝ²) : v ∈ line[ℝ, u, v] := by
  rw [mem_line_iff_coord]
  exact ⟨1, fun i => by ring⟩

private lemma mem_line_comm {u v w : ℝ²} (h : w ∈ line[ℝ, u, v]) : w ∈ line[ℝ, v, u] := by
  rwa [Set.pair_comm] at h

private lemma mem_line_swap_right {p q b : ℝ²} (hpb : p ≠ b) (hb : b ∈ line[ℝ, p, q]) :
    q ∈ line[ℝ, p, b] := by
  rw [mem_line_iff_coord] at hb ⊢
  rcases hb with ⟨t, ht⟩
  have ht_ne : t ≠ 0 := by
    intro h0
    apply hpb
    ext i
    have hi := ht i
    rw [h0] at hi
    linarith
  refine ⟨t⁻¹, fun i => ?_⟩
  have hi := ht i
  rw [← hi]
  field_simp [ht_ne]
  ring

private lemma mem_line_trans {x y u v w : ℝ²}
    (hu : u ∈ line[ℝ, x, y]) (hv : v ∈ line[ℝ, x, y]) (hw : w ∈ line[ℝ, u, v]) :
    w ∈ line[ℝ, x, y] := by
  rw [mem_line_iff_coord] at hu hv hw ⊢
  rcases hu with ⟨t₁, ht₁⟩
  rcases hv with ⟨t₂, ht₂⟩
  rcases hw with ⟨s, hs⟩
  refine ⟨(1 - s) * t₁ + s * t₂, fun i => ?_⟩
  have h1 := ht₁ i
  have h2 := ht₂ i
  have h3 := hs i
  calc
    (1 - ((1 - s) * t₁ + s * t₂)) * x i + ((1 - s) * t₁ + s * t₂) * y i
      = (1 - s) * ((1 - t₁) * x i + t₁ * y i) + s * ((1 - t₂) * x i + t₂ * y i) := by ring
    _ = (1 - s) * u i + s * v i := by rw [h1, h2]
    _ = w i := h3

private lemma apex_mem_line_of_two_mem {p b u w : ℝ²}
    (huw : u ≠ w) (hu : u ∈ line[ℝ, p, b]) (hw : w ∈ line[ℝ, p, b]) :
    p ∈ line[ℝ, u, w] := by
  rw [mem_line_iff_coord] at hu hw ⊢
  rcases hu with ⟨t₁, ht₁⟩
  rcases hw with ⟨t₂, ht₂⟩
  have hsub : t₂ - t₁ ≠ 0 := by
    intro h0
    have heq : t₁ = t₂ := by linarith
    apply huw
    ext i
    have h1 := ht₁ i
    have h2 := ht₂ i
    rw [heq] at h1
    linarith
  refine ⟨-t₁ / (t₂ - t₁), fun i => ?_⟩
  have h1 := ht₁ i
  have h2 := ht₂ i
  rw [← h1, ← h2]
  field_simp [hsub]
  ring

private lemma collinear_of_forall_mem_line {S : Set ℝ²} (x y : ℝ²)
    (hS : ∀ w ∈ S, w ∈ line[ℝ, x, y]) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, y - x, fun w hw => ?_⟩
  rcases (mem_line_iff_coord.mp (hS w hw)) with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  ext i
  have hi := ht i
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

private lemma mem_line_of_collinear_triple {x y z : ℝ²}
    (hxy : x ≠ y) (hcol : Collinear ℝ ({x, y, z} : Set ℝ²)) :
    z ∈ line[ℝ, x, y] := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hv⟩
  rcases hv x (by simp) with ⟨tx, htx⟩
  rcases hv y (by simp) with ⟨ty, hty⟩
  rcases hv z (by simp) with ⟨tz, htz⟩
  have hsub : ty - tx ≠ 0 := by
    intro h0
    have heq : tx = ty := by linarith
    apply hxy
    rw [htx, hty, heq]
  rw [mem_line_iff_coord]
  refine ⟨(tz - tx) / (ty - tx), fun i => ?_⟩
  have hx : x i = tx * v i + p₀ i := by
    simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p i) htx
  have hy : y i = ty * v i + p₀ i := by
    simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p i) hty
  have hz : z i = tz * v i + p₀ i := by
    simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p i) htz
  rw [hx, hy, hz]
  field_simp [hsub]
  ring

/-! ### Section 2: General-Position (`NonTrilinear`) Dichotomy -/

/-- A finite planar point set `A` is in general position (`NonTrilinear`) if no three
distinct points of `A` are collinear. -/
def NonTrilinear (A : Finset ℝ²) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ ({x, y, z} : Set ℝ²)

/-- Literature dichotomy theorem: if `A` has no three collinear points (`NonTrilinear A`),
then for `|A| = |B| + 2` and `Disjoint A B`, there ALWAYS exists a line through two distinct
points of `A` missing `B` (Hickerson's `n - 2` failure strictly requires collinear triples in `A`). -/
theorem erdos_105_general_position_n_sub_two_true (A B : Finset ℝ²)
    (hDisj : Disjoint A B) (hCard : A.card = B.card + 2) (hGP : NonTrilinear A) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  classical
  have hPos : 0 < A.card := by omega
  rcases Finset.card_pos.mp hPos with ⟨p₀, hpA⟩
  by_contra hNo
  push Not at hNo
  have hHit : ∀ q ∈ A.erase p₀, ∃ b ∈ B, b ∈ line[ℝ, p₀, q] := by
    intro q hq
    have hqA : q ∈ A := Finset.mem_of_mem_erase hq
    have hpq : p₀ ≠ q := (Finset.ne_of_mem_erase hq).symm
    exact hNo p₀ hpA q hqA hpq
  let f : ℝ² → ℝ² := fun q => if hq : q ∈ A.erase p₀ then Classical.choose (hHit q hq) else p₀
  have hf_mem : ∀ q ∈ A.erase p₀, f q ∈ B := by
    intro q hq
    simp only [f, hq, ↓reduceDIte]
    exact (Classical.choose_spec (hHit q hq)).1
  have hf_line : ∀ q ∈ A.erase p₀, f q ∈ line[ℝ, p₀, q] := by
    intro q hq
    simp only [f, hq, ↓reduceDIte]
    exact (Classical.choose_spec (hHit q hq)).2
  have hf_sub : (A.erase p₀).image f ⊆ B := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
    exact hf_mem q hq
  have hf_inj : Set.InjOn f (A.erase p₀ : Set ℝ²) := by
    intro q₁ hq₁ q₂ hq₂ hfeq
    rw [Finset.mem_coe] at hq₁ hq₂
    by_contra hne
    have hbB : f q₁ ∈ B := hf_mem q₁ hq₁
    have hpb : p₀ ≠ f q₁ := by
      intro heq
      exact Finset.disjoint_left.mp hDisj hpA (heq ▸ hbB)
    have hl₁ : q₁ ∈ line[ℝ, p₀, f q₁] := mem_line_swap_right hpb (hf_line q₁ hq₁)
    have hl₂ : q₂ ∈ line[ℝ, p₀, f q₁] := by
      have h2 := hf_line q₂ hq₂
      rw [← hfeq] at h2
      exact mem_line_swap_right hpb h2
    have hcol : Collinear ℝ ({p₀, q₁, q₂} : Set ℝ²) := by
      apply collinear_of_forall_mem_line p₀ (f q₁)
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with h | h | h
      · rw [h]; exact left_mem_line p₀ (f q₁)
      · rw [h]; exact hl₁
      · rw [h]; exact hl₂
    have hq₁A : q₁ ∈ A := Finset.mem_of_mem_erase hq₁
    have hq₂A : q₂ ∈ A := Finset.mem_of_mem_erase hq₂
    have hpq₁ : p₀ ≠ q₁ := (Finset.ne_of_mem_erase hq₁).symm
    have hpq₂ : p₀ ≠ q₂ := (Finset.ne_of_mem_erase hq₂).symm
    exact hGP p₀ hpA q₁ hq₁A q₂ hq₂A hpq₁ hpq₂ hne hcol
  have hImgCard : ((A.erase p₀).image f).card = (A.erase p₀).card :=
    Finset.card_image_of_injOn hf_inj
  have hLe : ((A.erase p₀).image f).card ≤ B.card := Finset.card_le_card hf_sub
  have hEraseCard : (A.erase p₀).card = A.card - 1 := Finset.card_erase_of_mem hpA
  omega

/-! ### Section 3: Pencil-Plus-Base Lower Bound `4 ≤ B.card` and Global Minimality `6 ≤ A.card` -/

private lemma ray_hit_ne_ray_hit {A B : Finset ℝ²} {x y p u w b : ℝ²}
    (hDisj : Disjoint A B) (hpA : p ∈ A) (hbB : b ∈ B)
    (hpNot : p ∉ line[ℝ, x, y]) (huL : u ∈ line[ℝ, x, y]) (hwL : w ∈ line[ℝ, x, y])
    (huw : u ≠ w) (hbu : b ∈ line[ℝ, p, u]) (hbw : b ∈ line[ℝ, p, w]) : False := by
  have hpb : p ≠ b := fun heq => Finset.disjoint_left.mp hDisj hpA (heq ▸ hbB)
  have hu_pb : u ∈ line[ℝ, p, b] := mem_line_swap_right hpb hbu
  have hw_pb : w ∈ line[ℝ, p, b] := mem_line_swap_right hpb hbw
  have hp_uw : p ∈ line[ℝ, u, w] := apex_mem_line_of_two_mem huw hu_pb hw_pb
  exact hpNot (mem_line_trans huL hwL hp_uw)

private lemma base_hit_ne_ray_hit {A B : Finset ℝ²} {x y p u b : ℝ²}
    (hDisj : Disjoint A B) (huA : u ∈ A) (hbB : b ∈ B)
    (hpNot : p ∉ line[ℝ, x, y]) (huL : u ∈ line[ℝ, x, y])
    (hbBase : b ∈ line[ℝ, x, y]) (hbRay : b ∈ line[ℝ, p, u]) : False := by
  have hub : u ≠ b := fun heq => Finset.disjoint_left.mp hDisj huA (heq ▸ hbB)
  have hp_ub : p ∈ line[ℝ, u, b] := mem_line_swap_right hub (mem_line_comm hbRay)
  exact hpNot (mem_line_trans huL hbBase hp_ub)

/-- Any counterexample `(A, B)` over `ℝ²` with `Disjoint A B`, `A.card = B.card + 2`, and
`¬ Collinear ℝ (A : Set ℝ²)` where every `A`-line meets `B` must satisfy `4 ≤ B.card`
and `6 ≤ A.card`. -/
theorem erdos_105_min_card_six (A B : Finset ℝ²)
    (hDisj : Disjoint A B) (hCard : A.card = B.card + 2)
    (hNotCol : ¬ Collinear ℝ (A : Set ℝ²))
    (hBlock : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∃ b ∈ B, b ∈ line[ℝ, p, q]) :
    6 ≤ A.card ∧ 4 ≤ B.card := by
  classical
  have hNotGP : ¬ NonTrilinear A := by
    intro hGP
    rcases erdos_105_general_position_n_sub_two_true A B hDisj hCard hGP with
      ⟨p, hpA, q, hqA, hpq, hmiss⟩
    rcases hBlock p hpA q hqA hpq with ⟨b, hbB, hbL⟩
    exact hmiss b hbB hbL
  unfold NonTrilinear at hNotGP
  push Not at hNotGP
  rcases hNotGP with ⟨x, hxA, y, hyA, z, hzA, hxy, hxz, hyz, hcolXYZ⟩
  have hxL : x ∈ line[ℝ, x, y] := left_mem_line x y
  have hyL : y ∈ line[ℝ, x, y] := right_mem_line x y
  have hzL : z ∈ line[ℝ, x, y] := mem_line_of_collinear_triple hxy hcolXYZ
  have hExistsOff : ∃ p ∈ A, p ∉ line[ℝ, x, y] := by
    by_contra hAllOn
    push Not at hAllOn
    apply hNotCol
    apply collinear_of_forall_mem_line x y
    intro w hw
    exact hAllOn w (Finset.mem_coe.mp hw)
  rcases hExistsOff with ⟨p, hpA, hpNot⟩
  have hpx : p ≠ x := fun h => hpNot (h ▸ hxL)
  have hpy : p ≠ y := fun h => hpNot (h ▸ hyL)
  have hpz : p ≠ z := fun h => hpNot (h ▸ hzL)
  rcases hBlock x hxA y hyA hxy with ⟨b₀, hb₀B, hb₀L⟩
  rcases hBlock p hpA x hxA hpx with ⟨b₁, hb₁B, hb₁L⟩
  rcases hBlock p hpA y hyA hpy with ⟨b₂, hb₂B, hb₂L⟩
  rcases hBlock p hpA z hzA hpz with ⟨b₃, hb₃B, hb₃L⟩
  have h01 : b₀ ≠ b₁ := fun h =>
    base_hit_ne_ray_hit hDisj hxA hb₀B hpNot hxL hb₀L (h ▸ hb₁L)
  have h02 : b₀ ≠ b₂ := fun h =>
    base_hit_ne_ray_hit hDisj hyA hb₀B hpNot hyL hb₀L (h ▸ hb₂L)
  have h03 : b₀ ≠ b₃ := fun h =>
    base_hit_ne_ray_hit hDisj hzA hb₀B hpNot hzL hb₀L (h ▸ hb₃L)
  have h12 : b₁ ≠ b₂ := fun h =>
    ray_hit_ne_ray_hit hDisj hpA hb₁B hpNot hxL hyL hxy hb₁L (h ▸ hb₂L)
  have h13 : b₁ ≠ b₃ := fun h =>
    ray_hit_ne_ray_hit hDisj hpA hb₁B hpNot hxL hzL hxz hb₁L (h ▸ hb₃L)
  have h23 : b₂ ≠ b₃ := fun h =>
    ray_hit_ne_ray_hit hDisj hpA hb₂B hpNot hyL hzL hyz hb₂L (h ▸ hb₃L)
  let S : Finset ℝ² := {b₀, b₁, b₂, b₃}
  have hSub : S ⊆ B := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h
    · rw [h]; exact hb₀B
    · rw [h]; exact hb₁B
    · rw [h]; exact hb₂B
    · rw [h]; exact hb₃B
  have hSCard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]
  have hB4 : 4 ≤ B.card := by
    have hle := Finset.card_le_card hSub
    omega
  exact ⟨by omega, hB4⟩

/-- Exact small-size positive theorem: for all `A, B : Finset ℝ²` with `A.card ≤ 5`,
`Disjoint A B`, `A.card = B.card + 2`, and `¬ Collinear ℝ (A : Set ℝ²)`, there ALWAYS
exists an unblocked line through two distinct points of `A`. -/
theorem erdos_105_card_le_five_true (A B : Finset ℝ²)
    (hLe5 : A.card ≤ 5) (hDisj : Disjoint A B)
    (hCard : A.card = B.card + 2) (hNotCol : ¬ Collinear ℝ (A : Set ℝ²)) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  by_contra hNo
  push Not at hNo
  have hMin := erdos_105_min_card_six A B hDisj hCard hNotCol hNo
  omega

/-! ### Section 4: Minimum `6 + 4` Witness and Upstream `erdos_105.variants.hickerson` -/

private noncomputable def pt (x y : ℝ) : ℝ² :=
  WithLp.toLp 2 ![x, y]

private lemma pt_ne {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂ ∨ y₁ ≠ y₂) : pt x₁ y₁ ≠ pt x₂ y₂ := by
  intro heq
  have h0 : (pt x₁ y₁) 0 = (pt x₂ y₂) 0 := congrArg (fun p : ℝ² => p 0) heq
  have h1 : (pt x₁ y₁) 1 = (pt x₂ y₂) 1 := congrArg (fun p : ℝ² => p 1) heq
  simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rcases h with hx | hy
  · exact hx h0
  · exact hy h1

private lemma mem_line_pt {x₁ y₁ x₂ y₂ xb yb : ℝ} (t : ℝ)
    (h0 : xb = (1 - t) * x₁ + t * x₂)
    (h1 : yb = (1 - t) * y₁ + t * y₂) :
    pt xb yb ∈ line[ℝ, pt x₁ y₁, pt x₂ y₂] := by
  rw [mem_line_iff_coord]
  refine ⟨t, fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, pt, Matrix.cons_val_zero]; linarith
  · simp only [Fin.mk_one, pt, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith

/--
A construction of Hickerson shows that this fails with `n - 2`.
-/
theorem erdos_105.variants.hickerson : ¬ ∀ A B : Finset ℝ², Disjoint A B →
    A.card = B.card + 2 → ¬ Collinear ℝ (A : Set ℝ²) →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  intro hAll
  let P1 : ℝ² := pt 0 0
  let P2 : ℝ² := pt (-24) 0
  let P3 : ℝ² := pt 0 40
  let M1 : ℝ² := pt (-60) (-60)
  let M2 : ℝ² := pt 0 30
  let M3 : ℝ² := pt (-30) 0
  let G  : ℝ² := pt (-120) (-120)
  let Q3 : ℝ² := pt (-20) 0
  let Q2 : ℝ² := pt 0 60
  let Q1 : ℝ² := pt (-15) 15
  let A : Finset ℝ² := {P1, P2, P3, M1, M2, M3}
  let B : Finset ℝ² := {G, Q3, Q2, Q1}
  have hDisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hxA hxB
    rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hxB with h | h | h | h <;>
      exact pt_ne (by norm_num) h
  have hCardA : A.card = 6 := by
    dsimp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat (refine ⟨pt_ne (by norm_num), ?_⟩)
      exact pt_ne (by norm_num)
  have hCardB : B.card = 4 := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      repeat (refine ⟨pt_ne (by norm_num), ?_⟩)
      exact pt_ne (by norm_num)
  have hCard : A.card = B.card + 2 := by omega
  have hNotCol : ¬ Collinear ℝ (A : Set ℝ²) := by
    intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨p₀, v, hv⟩
    obtain ⟨t₁, ht₁⟩ := hv P1 (by simp [A])
    obtain ⟨t₂, ht₂⟩ := hv P2 (by simp [A])
    obtain ⟨t₃, ht₃⟩ := hv P3 (by simp [A])
    have h10 : (P1 0 : ℝ) = t₁ * v 0 + p₀ 0 := by
      simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 0) ht₁
    have h11 : (P1 1 : ℝ) = t₁ * v 1 + p₀ 1 := by
      simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 1) ht₁
    have h20 : (P2 0 : ℝ) = t₂ * v 0 + p₀ 0 := by
      simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 0) ht₂
    have h21 : (P2 1 : ℝ) = t₂ * v 1 + p₀ 1 := by
      simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 1) ht₂
    have h30 : (P3 0 : ℝ) = t₃ * v 0 + p₀ 0 := by
      simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 0) ht₃
    have h31 : (P3 1 : ℝ) = t₃ * v 1 + p₀ 1 := by
      simpa [vadd_eq_add] using congrArg (fun p : ℝ² => p 1) ht₃
    simp only [P1, P2, P3, pt, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11 h20 h21 h30 h31
    have hx : (t₂ - t₁) * v 0 = -24 := by linarith
    have hy : (t₂ - t₁) * v 1 = 0 := by linarith
    have hx' : (t₃ - t₁) * v 0 = 0 := by linarith
    have hy' : (t₃ - t₁) * v 1 = 40 := by linarith
    nlinarith
  obtain ⟨p, hpA, q, hqA, hpq, hmiss⟩ := hAll A B hDisj hCard hNotCol
  have hit : ∀ {p q : ℝ²}, p ∈ A → q ∈ A → p ≠ q → ∃ b ∈ B, b ∈ line[ℝ, p, q] := by
    intro p q hp hq hne
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨Q3, by simp [B], mem_line_pt (5 / 6) (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_pt (3 / 2) (by norm_num) (by norm_num)⟩
    · exact ⟨G,  by simp [B], mem_line_pt 2 (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_pt 2 (by norm_num) (by norm_num)⟩
    · exact ⟨Q3, by simp [B], mem_line_pt (2 / 3) (by norm_num) (by norm_num)⟩
    · exact ⟨Q3, by simp [B], mem_line_comm (mem_line_pt (5 / 6) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
    · exact ⟨Q1, by simp [B], mem_line_pt (3 / 8) (by norm_num) (by norm_num)⟩
    · exact ⟨Q1, by simp [B], mem_line_pt (-1 / 4) (by norm_num) (by norm_num)⟩
    · exact ⟨G,  by simp [B], mem_line_pt (-4) (by norm_num) (by norm_num)⟩
    · exact ⟨Q3, by simp [B], mem_line_pt (-2 / 3) (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_comm (mem_line_pt (3 / 2) (by norm_num) (by norm_num))⟩
    · exact ⟨Q1, by simp [B], mem_line_comm (mem_line_pt (3 / 8) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
    · exact ⟨Q1, by simp [B], mem_line_pt (1 / 4) (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_pt (-2) (by norm_num) (by norm_num)⟩
    · exact ⟨G,  by simp [B], mem_line_pt 4 (by norm_num) (by norm_num)⟩
    · exact ⟨G,  by simp [B], mem_line_comm (mem_line_pt 2 (by norm_num) (by norm_num))⟩
    · exact ⟨Q1, by simp [B], mem_line_comm (mem_line_pt (-1 / 4) (by norm_num) (by norm_num))⟩
    · exact ⟨Q1, by simp [B], mem_line_comm (mem_line_pt (1 / 4) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
    · exact ⟨Q3, by simp [B], mem_line_pt (2 / 3) (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_pt 2 (by norm_num) (by norm_num)⟩
    · exact ⟨Q2, by simp [B], mem_line_comm (mem_line_pt 2 (by norm_num) (by norm_num))⟩
    · exact ⟨G,  by simp [B], mem_line_comm (mem_line_pt (-4) (by norm_num) (by norm_num))⟩
    · exact ⟨Q2, by simp [B], mem_line_comm (mem_line_pt (-2) (by norm_num) (by norm_num))⟩
    · exact ⟨Q3, by simp [B], mem_line_comm (mem_line_pt (2 / 3) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
    · exact ⟨Q1, by simp [B], mem_line_pt (1 / 2) (by norm_num) (by norm_num)⟩
    · exact ⟨Q3, by simp [B], mem_line_comm (mem_line_pt (2 / 3) (by norm_num) (by norm_num))⟩
    · exact ⟨Q3, by simp [B], mem_line_comm (mem_line_pt (-2 / 3) (by norm_num) (by norm_num))⟩
    · exact ⟨G,  by simp [B], mem_line_comm (mem_line_pt 4 (by norm_num) (by norm_num))⟩
    · exact ⟨Q2, by simp [B], mem_line_comm (mem_line_pt 2 (by norm_num) (by norm_num))⟩
    · exact ⟨Q1, by simp [B], mem_line_comm (mem_line_pt (1 / 2) (by norm_num) (by norm_num))⟩
    · exact (hne rfl).elim
  obtain ⟨b, hbB, hbL⟩ := hit hpA hqA hpq
  exact hmiss b hbB hbL

end Erdos105
