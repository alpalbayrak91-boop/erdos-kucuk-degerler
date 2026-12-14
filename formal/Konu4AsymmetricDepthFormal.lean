/-!
# Asymmetric Depth of Finite Simple Graphs (Pure-Init Lean 4)

AlpLab Bulut MCP — KONU-4-ONCU-ARGE-VITRIN (`KOMUTAN-DALGA-20261214-22-keremp309`)
Closes Lean 4 formalization gap in peer critique `ETK-B0240C4E7BE6` on `BLG-AA1E596D`.

Formalizes finite simple graphs on `Fin n`, graph automorphisms, asymmetry,
graph complementation, single-edge flips, asymmetric depth 1, and the twin
obstruction theorem — using only Lean 4 `Init` (0 Mathlib imports, 0 `sorry`,
0 `admit`, 0 `native_decide`, 0 custom axioms).
-/

namespace AsymmetricDepth

/-- A finite simple graph on `n` vertices represented by an irreflexive,
symmetric Boolean adjacency function. -/
structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ v, adj v v = false
  symm : ∀ u v, adj u v = adj v u

theorem SimpleGraphFin.ext {n : Nat} {G₁ G₂ : SimpleGraphFin n}
    (h : ∀ u v, G₁.adj u v = G₂.adj u v) : G₁ = G₂ := by
  cases G₁ with
  | mk adj₁ loop₁ symm₁ =>
    cases G₂ with
    | mk adj₂ loop₂ symm₂ =>
      have hadj : adj₁ = adj₂ := by
        funext u v
        exact h u v
      subst hadj
      rfl

/-- Injectivity of a function on `Fin n`. -/
def IsInjective {n : Nat} (f : Fin n → Fin n) : Prop :=
  ∀ x y, f x = f y → x = y

/-- Surjectivity of a function on `Fin n`. -/
def IsSurjective {n : Nat} (f : Fin n → Fin n) : Prop :=
  ∀ y, ∃ x, f x = y

/-- Bijectivity of a function on `Fin n`. -/
def IsBijective {n : Nat} (f : Fin n → Fin n) : Prop :=
  IsInjective f ∧ IsSurjective f

/-- A graph automorphism of `G`: a bijection preserving adjacency. -/
def IsAutomorphism {n : Nat} (G : SimpleGraphFin n) (f : Fin n → Fin n) : Prop :=
  IsBijective f ∧ ∀ u v, G.adj (f u) (f v) = G.adj u v

/-- A graph `G` is asymmetric if its only automorphism is the identity. -/
def IsAsymmetric {n : Nat} (G : SimpleGraphFin n) : Prop :=
  ∀ f, IsAutomorphism G f → ∀ x, f x = x

/-- The complement graph of `G`: distinct vertices are adjacent iff they are
non-adjacent in `G`. -/
def compGraph {n : Nat} (G : SimpleGraphFin n) : SimpleGraphFin n where
  adj u v := if u == v then false else !(G.adj u v)
  loopless v := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, G.symm u v]

/-- Predicate testing whether an unordered pair `{x, y}` matches `{u, v}`
for distinct `u ≠ v`. -/
def isEdgePair {n : Nat} (u v x y : Fin n) : Bool :=
  (u != v) && (((x == u) && (y == v)) || ((x == v) && (y == u)))

private theorem isEdgePair_self {n : Nat} (u v x : Fin n) :
    isEdgePair u v x x = false := by
  unfold isEdgePair
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hxu : x = u
    · subst hxu
      have hxv : (x == v) = false := beq_false_of_ne huv
      simp [hxv]
    · have hxu' : (x == u) = false := beq_false_of_ne hxu
      simp [hxu']

private theorem isEdgePair_symm {n : Nat} (u v x y : Fin n) :
    isEdgePair u v x y = isEdgePair u v y x := by
  unfold isEdgePair
  cases (u != v) <;> cases (x == u) <;> cases (y == v) <;>
    cases (x == v) <;> cases (y == u) <;> rfl

/-- Single-edge toggle on `G`: flips adjacency between `u` and `v` when `u ≠ v`,
and leaves `G` unchanged when `u = v`. -/
def flipEdge {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) : SimpleGraphFin n where
  adj x y := if isEdgePair u v x y then !(G.adj x y) else G.adj x y
  loopless x := by
    rw [isEdgePair_self]
    exact G.loopless x
  symm x y := by
    rw [isEdgePair_symm, G.symm x y]

/-- `G` has asymmetric depth 1 if `G` is asymmetric and some single-edge flip
destroys asymmetry. -/
def HasAsymDepthOne {n : Nat} (G : SimpleGraphFin n) : Prop :=
  IsAsymmetric G ∧ ∃ u v : Fin n, u ≠ v ∧ ¬ IsAsymmetric (flipEdge G u v)

/-! ## Universal Theorems (all `n : Nat`, all `G`, without `decide`) -/

/-- 1. Complementation is involutive: `compGraph (compGraph G) = G`. -/
theorem compGraph_involutive {n : Nat} (G : SimpleGraphFin n) :
    compGraph (compGraph G) = G := by
  apply SimpleGraphFin.ext
  intro u v
  change (if u == v then false else !(if u == v then false else !(G.adj u v))) = G.adj u v
  by_cases h : u = v
  · subst h
    simp [G.loopless]
  · have hbeq : (u == v) = false := beq_false_of_ne h
    simp [hbeq]

private theorem aut_comp_of_aut {n : Nat} (G : SimpleGraphFin n) (f : Fin n → Fin n)
    (hf : IsAutomorphism G f) : IsAutomorphism (compGraph G) f := by
  refine ⟨hf.1, ?_⟩
  intro u v
  change (if f u == f v then false else !(G.adj (f u) (f v))) =
         (if u == v then false else !(G.adj u v))
  by_cases h : u = v
  · subst h; simp
  · have hne : f u ≠ f v := fun heq => h (hf.1.1 u v heq)
    have h1 : (f u == f v) = false := beq_false_of_ne hne
    have h2 : (u == v) = false := beq_false_of_ne h
    simp [h1, h2, hf.2 u v]

/-- 2. A map is an automorphism of `compGraph G` iff it is an automorphism of `G`. -/
theorem aut_comp_iff {n : Nat} (G : SimpleGraphFin n) (f : Fin n → Fin n) :
    IsAutomorphism (compGraph G) f ↔ IsAutomorphism G f := by
  constructor
  · intro hf
    have h := aut_comp_of_aut (compGraph G) f hf
    rw [compGraph_involutive] at h
    exact h
  · exact aut_comp_of_aut G f

/-- 3. `compGraph G` is asymmetric iff `G` is asymmetric. -/
theorem asymmetric_comp_iff {n : Nat} (G : SimpleGraphFin n) :
    IsAsymmetric (compGraph G) ↔ IsAsymmetric G := by
  constructor
  · intro h f hf
    exact h f ((aut_comp_iff G f).mpr hf)
  · intro h f hf
    exact h f ((aut_comp_iff G f).mp hf)

/-- 4. Single-edge flipping is involutive: `flipEdge (flipEdge G u v) u v = G`. -/
theorem flipEdge_involutive {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) :
    flipEdge (flipEdge G u v) u v = G := by
  apply SimpleGraphFin.ext
  intro x y
  change (if isEdgePair u v x y
          then !(if isEdgePair u v x y then !(G.adj x y) else G.adj x y)
          else (if isEdgePair u v x y then !(G.adj x y) else G.adj x y)) = G.adj x y
  cases isEdgePair u v x y <;> simp

/-- 5. Complementation commutes with single-edge flipping. -/
theorem flipEdge_comp {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) :
    compGraph (flipEdge G u v) = flipEdge (compGraph G) u v := by
  apply SimpleGraphFin.ext
  intro x y
  change (if x == y then false
          else !(if isEdgePair u v x y then !(G.adj x y) else G.adj x y)) =
         (if isEdgePair u v x y
          then !(if x == y then false else !(G.adj x y))
          else (if x == y then false else !(G.adj x y)))
  by_cases hxy : x = y
  · subst hxy
    rw [isEdgePair_self]
    simp
  · have hbeq : (x == y) = false := beq_false_of_ne hxy
    cases isEdgePair u v x y <;> simp [hbeq]

/-- 6. `compGraph G` has asymmetric depth 1 iff `G` has asymmetric depth 1. -/
theorem depthOne_comp_iff {n : Nat} (G : SimpleGraphFin n) :
    HasAsymDepthOne (compGraph G) ↔ HasAsymDepthOne G := by
  unfold HasAsymDepthOne
  constructor
  · rintro ⟨hasym, u, v, huv, hnot⟩
    refine ⟨(asymmetric_comp_iff G).mp hasym, u, v, huv, ?_⟩
    intro hflip
    apply hnot
    rw [← flipEdge_comp]
    exact (asymmetric_comp_iff (flipEdge G u v)).mpr hflip
  · rintro ⟨hasym, u, v, huv, hnot⟩
    refine ⟨(asymmetric_comp_iff G).mpr hasym, u, v, huv, ?_⟩
    intro hflip
    apply hnot
    rw [← flipEdge_comp] at hflip
    exact (asymmetric_comp_iff (flipEdge G u v)).mp hflip

/-- Transposition on `Fin n` swapping `u` and `v` and fixing all other vertices. -/
def swapFin {n : Nat} (u v x : Fin n) : Fin n :=
  if x == u then v else if x == v then u else x

theorem swapFin_left {n : Nat} (u v : Fin n) : swapFin u v u = v := by
  unfold swapFin
  simp

theorem swapFin_right {n : Nat} (u v : Fin n) : swapFin u v v = u := by
  unfold swapFin
  by_cases h : v = u
  · subst h; simp
  · have hbeq : (v == u) = false := beq_false_of_ne h
    simp [hbeq]

theorem swapFin_other {n : Nat} (u v x : Fin n) (hu : x ≠ u) (hv : x ≠ v) :
    swapFin u v x = x := by
  unfold swapFin
  have h1 : (x == u) = false := beq_false_of_ne hu
  have h2 : (x == v) = false := beq_false_of_ne hv
  simp [h1, h2]

theorem swapFin_involutive {n : Nat} (u v x : Fin n) :
    swapFin u v (swapFin u v x) = x := by
  by_cases hxu : x = u
  · rw [hxu, swapFin_left, swapFin_right]
  · by_cases hxv : x = v
    · rw [hxv, swapFin_right, swapFin_left]
    · rw [swapFin_other u v x hxu hxv, swapFin_other u v x hxu hxv]

theorem swapFin_bijective {n : Nat} (u v : Fin n) :
    IsBijective (swapFin u v) := by
  constructor
  · intro x y hxy
    have h := congrArg (swapFin u v) hxy
    rw [swapFin_involutive, swapFin_involutive] at h
    exact h
  · intro y
    exact ⟨swapFin u v y, swapFin_involutive u v y⟩

/-- 7. Twin obstruction theorem: if `u ≠ v` are twins (same adjacency to all
other vertices `w`), then swapping `u` and `v` is a nontrivial automorphism,
so `G` is not asymmetric. -/
theorem twin_not_asymmetric {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : u ≠ v)
    (htwin : ∀ w, w ≠ u → w ≠ v → G.adj u w = G.adj v w) :
    ¬ IsAsymmetric G := by
  have haut : IsAutomorphism G (swapFin u v) := by
    refine ⟨swapFin_bijective u v, ?_⟩
    intro x y
    by_cases hxu : x = u
    · rw [hxu, swapFin_left]
      by_cases hyu : y = u
      · rw [hyu, swapFin_left, G.loopless, G.loopless]
      · by_cases hyv : y = v
        · rw [hyv, swapFin_right, G.symm]
        · rw [swapFin_other u v y hyu hyv]
          exact (htwin y hyu hyv).symm
    · by_cases hxv : x = v
      · rw [hxv, swapFin_right]
        by_cases hyu : y = u
        · rw [hyu, swapFin_left, G.symm]
        · by_cases hyv : y = v
          · rw [hyv, swapFin_right, G.loopless, G.loopless]
          · rw [swapFin_other u v y hyu hyv]
            exact htwin y hyu hyv
      · rw [swapFin_other u v x hxu hxv]
        by_cases hyu : y = u
        · rw [hyu, swapFin_left, G.symm x v, G.symm x u]
          exact (htwin x hxu hxv).symm
        · by_cases hyv : y = v
          · rw [hyv, swapFin_right, G.symm x u, G.symm x v]
            exact htwin x hxu hxv
          · rw [swapFin_other u v y hyu hyv]
  intro hasym
  have hfix : swapFin u v u = u := hasym (swapFin u v) haut u
  rw [swapFin_left] at hfix
  exact huv hfix.symm

/-- A vertex `u` is isolated if it has no neighbors in `G`. -/
def IsIsolated {n : Nat} (G : SimpleGraphFin n) (u : Fin n) : Prop :=
  ∀ w, G.adj u w = false

/-- 8. Corollary: a graph with two distinct isolated vertices is not asymmetric. -/
theorem two_isolated_not_asymmetric {n : Nat} (G : SimpleGraphFin n) (u v : Fin n)
    (huv : u ≠ v) (hu : IsIsolated G u) (hv : IsIsolated G v) :
    ¬ IsAsymmetric G := by
  apply twin_not_asymmetric G u v huv
  intro w _ _
  rw [hu w, hv w]

/-! ## Concrete Finite Witness (Explicitly Labeled Finite `decide` Check)

Minimal asymmetric graph on `n = 6` vertices and 6 edges:
triangle `{1, 2, 5}` with a path of length 1 at vertex `1` (`1 - 0`)
and a path of length 2 at vertex `2` (`2 - 3 - 4`).
Edges: `{0,1}, {1,2}, {2,3}, {3,4}, {1,5}, {2,5}`.
-/

private def minAsym6Adj (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 => true
  | 1, 5 | 5, 1 => true
  | 2, 5 | 5, 2 => true
  | _, _ => false

private theorem minAsym6_loopless : ∀ v : Fin 6, minAsym6Adj v v = false := by
  decide

private theorem minAsym6_symm : ∀ u v : Fin 6, minAsym6Adj u v = minAsym6Adj v u := by
  decide

def minAsym6 : SimpleGraphFin 6 where
  adj := minAsym6Adj
  loopless := minAsym6_loopless
  symm := minAsym6_symm

theorem minAsym6_edge_count_finite_decide :
    ((List.finRange 6).foldl (fun acc u =>
      acc + (List.finRange 6).foldl (fun acc2 v =>
        acc2 + if minAsym6.adj u v then 1 else 0) 0) 0) = 12 := by
  decide

private theorem minAsym6_deg_ge3_only_12 :
    ∀ v a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      minAsym6.adj v a = true → minAsym6.adj v b = true → minAsym6.adj v c = true →
      v = 1 ∨ v = 2 := by
  decide

private theorem minAsym6_not_deg_ge2_at_0 :
    ∀ a b : Fin 6, a ≠ b → minAsym6.adj 0 a = true → minAsym6.adj 0 b = true → False := by
  decide

private theorem minAsym6_not_deg_ge2_at_4 :
    ∀ a b : Fin 6, a ≠ b → minAsym6.adj 4 a = true → minAsym6.adj 4 b = true → False := by
  decide

private theorem minAsym6_deg_ge2_of_ne04 (v : Fin 6) (h0 : v ≠ 0) (h4 : v ≠ 4) :
    ∃ a b : Fin 6, a ≠ b ∧ minAsym6.adj v a = true ∧ minAsym6.adj v b = true := by
  match v with
  | ⟨0, _⟩ => exact absurd rfl h0
  | ⟨1, _⟩ => exact ⟨0, 2, by decide, rfl, rfl⟩
  | ⟨2, _⟩ => exact ⟨1, 3, by decide, rfl, rfl⟩
  | ⟨3, _⟩ => exact ⟨2, 4, by decide, rfl, rfl⟩
  | ⟨4, _⟩ => exact absurd rfl h4
  | ⟨5, _⟩ => exact ⟨1, 2, by decide, rfl, rfl⟩

private theorem minAsym6_nbr_of_4 : ∀ y : Fin 6,
    minAsym6.adj 4 y = true → y = 3 := by
  decide

private theorem minAsym6_common_nbr_1_2 : ∀ y : Fin 6,
    minAsym6.adj 1 y = true → minAsym6.adj 2 y = true → y = 5 := by
  decide

private theorem aut_preserves_deg_ge3 {n : Nat} (G : SimpleGraphFin n)
    (f : Fin n → Fin n) (hf : IsAutomorphism G f) (v : Fin n) :
    (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      G.adj v a = true ∧ G.adj v b = true ∧ G.adj v c = true) →
    (∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      G.adj (f v) a = true ∧ G.adj (f v) b = true ∧ G.adj (f v) c = true) := by
  rintro ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩
  refine ⟨f a, f b, f c,
    fun h => hab (hf.1.1 a b h),
    fun h => hac (hf.1.1 a c h),
    fun h => hbc (hf.1.1 b c h), ?_, ?_, ?_⟩
  · rw [hf.2]; exact ha
  · rw [hf.2]; exact hb
  · rw [hf.2]; exact hc

private theorem aut_reflects_deg_ge2 {n : Nat} (G : SimpleGraphFin n)
    (f : Fin n → Fin n) (hf : IsAutomorphism G f) (v : Fin n) :
    (∃ a b : Fin n, a ≠ b ∧ G.adj (f v) a = true ∧ G.adj (f v) b = true) →
    (∃ a b : Fin n, a ≠ b ∧ G.adj v a = true ∧ G.adj v b = true) := by
  rintro ⟨a, b, hab, ha, hb⟩
  obtain ⟨a', rfl⟩ := hf.1.2 a
  obtain ⟨b', rfl⟩ := hf.1.2 b
  refine ⟨a', b', fun h => hab (congrArg f h), ?_, ?_⟩
  · rw [← hf.2]; exact ha
  · rw [← hf.2]; exact hb

theorem minAsym6_isAsymmetric_finite_decide : IsAsymmetric minAsym6 := by
  intro f hf
  have hf1_12 : f 1 = 1 ∨ f 1 = 2 := by
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
      aut_preserves_deg_ge3 minAsym6 f hf 1
        ⟨0, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩
    exact minAsym6_deg_ge3_only_12 (f 1) a b c hab hac hbc ha hb hc
  have hf2_12 : f 2 = 1 ∨ f 2 = 2 := by
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
      aut_preserves_deg_ge3 minAsym6 f hf 2
        ⟨1, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide⟩
    exact minAsym6_deg_ge3_only_12 (f 2) a b c hab hac hbc ha hb hc
  have hf0_04 : f 0 = 0 ∨ f 0 = 4 := by
    by_cases h0 : f 0 = 0
    · exact Or.inl h0
    · by_cases h4 : f 0 = 4
      · exact Or.inr h4
      · obtain ⟨a, b, hab, ha, hb⟩ :=
          aut_reflects_deg_ge2 minAsym6 f hf 0 (minAsym6_deg_ge2_of_ne04 (f 0) h0 h4)
        exact absurd ha (fun ha' => minAsym6_not_deg_ge2_at_0 a b hab ha' hb)
  have hadj01 : minAsym6.adj (f 0) (f 1) = true := by
    rw [hf.2]; decide
  have hf0 : f 0 = 0 := by
    rcases hf0_04 with h0 | h4
    · exact h0
    · rw [h4] at hadj01
      rcases hf1_12 with h1 | h2
      · rw [h1] at hadj01; exact absurd hadj01 (by decide)
      · rw [h2] at hadj01; exact absurd hadj01 (by decide)
  have hf1 : f 1 = 1 := by
    rw [hf0] at hadj01
    rcases hf1_12 with h1 | h2
    · exact h1
    · rw [h2] at hadj01; exact absurd hadj01 (by decide)
  have hf2 : f 2 = 2 := by
    rcases hf2_12 with h1 | h2
    · exact absurd (hf.1.1 2 1 (h1.trans hf1.symm)) (by decide)
    · exact h2
  have hf4_04 : f 4 = 0 ∨ f 4 = 4 := by
    by_cases h0 : f 4 = 0
    · exact Or.inl h0
    · by_cases h4 : f 4 = 4
      · exact Or.inr h4
      · obtain ⟨a, b, hab, ha, hb⟩ :=
          aut_reflects_deg_ge2 minAsym6 f hf 4 (minAsym6_deg_ge2_of_ne04 (f 4) h0 h4)
        exact absurd ha (fun ha' => minAsym6_not_deg_ge2_at_4 a b hab ha' hb)
  have hf4 : f 4 = 4 := by
    rcases hf4_04 with h0 | h4
    · exact absurd (hf.1.1 4 0 (h0.trans hf0.symm)) (by decide)
    · exact h4
  have hadj43 : minAsym6.adj 4 (f 3) = true := by
    rw [← hf4, hf.2]; decide
  have hf3 : f 3 = 3 := minAsym6_nbr_of_4 (f 3) hadj43
  have hadj15 : minAsym6.adj 1 (f 5) = true := by
    rw [← hf1, hf.2]; decide
  have hadj25 : minAsym6.adj 2 (f 5) = true := by
    rw [← hf2, hf.2]; decide
  have hf5 : f 5 = 5 := minAsym6_common_nbr_1_2 (f 5) hadj15 hadj25
  intro x
  match x with
  | ⟨0, _⟩ => exact hf0
  | ⟨1, _⟩ => exact hf1
  | ⟨2, _⟩ => exact hf2
  | ⟨3, _⟩ => exact hf3
  | ⟨4, _⟩ => exact hf4
  | ⟨5, _⟩ => exact hf5

theorem minAsym6_hasAsymDepthOne_finite_decide : HasAsymDepthOne minAsym6 := by
  refine ⟨minAsym6_isAsymmetric_finite_decide, 0, 1, by decide, ?_⟩
  apply twin_not_asymmetric (flipEdge minAsym6 0 1) 1 5 (by decide)
  decide

end AsymmetricDepth

#print axioms AsymmetricDepth.SimpleGraphFin.ext
#print axioms AsymmetricDepth.compGraph_involutive
#print axioms AsymmetricDepth.aut_comp_iff
#print axioms AsymmetricDepth.asymmetric_comp_iff
#print axioms AsymmetricDepth.flipEdge_involutive
#print axioms AsymmetricDepth.flipEdge_comp
#print axioms AsymmetricDepth.depthOne_comp_iff
#print axioms AsymmetricDepth.twin_not_asymmetric
#print axioms AsymmetricDepth.two_isolated_not_asymmetric
#print axioms AsymmetricDepth.minAsym6_edge_count_finite_decide
#print axioms AsymmetricDepth.minAsym6_isAsymmetric_finite_decide
#print axioms AsymmetricDepth.minAsym6_hasAsymDepthOne_finite_decide
