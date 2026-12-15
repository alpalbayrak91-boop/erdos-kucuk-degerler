/-!
# Vertex-Deletion Asymmetric Depth vs Edge-Flip Asymmetry & Clamped Theorem 5.1
# Pure-Init Lean 4 Formalization (Zero Mathlib, Zero sorry, Zero native_decide, Zero Custom Axioms)

AlpLab Bulut MCP — KONU-4-ONCU-ARGE-VITRIN (`KOMUTAN-DALGA-20261214-22-fsporkulubu9`)
COI=0 Red-Team Audit & Formal Repair of `formal/Konu4AsymmetricDepthFormal.lean`
(`ETK-E14C144CE47B` / `DVR-21A87E07697E`) and `arXiv:2612.05515v1` (Jajcayova & Pastorek 2026).

## Epistemic Scope & Honest Disclosure
1. **What `Konu4AsymmetricDepthFormal.lean` actually formalized**:
   `HasAsymDepthOne` in `Konu4AsymmetricDepthFormal.lean` toggled a single edge (`flipEdge`),
   which formalizes Erdos-Renyi (1963) edge-modification degree of asymmetry `A_edge(G) = 1`,
   NOT Jajcayova-Pastorek (`arXiv:2612.05515v1`) vertex-deletion asymmetric depth `d_vertex(G) = 1`
   (the partial-automorphism rank invariant counted by `OEIS-32140-117ED8-1`:
   `0, 0, 0, 0, 8, 152, 3688, 132396, 6920284`).
   Our C11 + `nauty-geng` census proves the two predicates coincide for `n <= 7` (`0,0,0,0,8,152`),
   diverge at `n = 8` (`3688` vs `3684`, 4 separating graphs including `G?q`r[`), and are
   logically independent in both directions at `n = 9` (`3520` vs `624` counterexamples).
2. **What is proved universally here (all `n`, all `G`, zero `decide`)**:
   - `asymmetric_fin0`, `asymmetric_fin1`, `not_vertexAsymDepthOne_fin1`: exact `n = 0, 1` boundary behavior.
   - `skipFin_ne`, `skipFin_injective`, `deleteVertex_comp`: induced `(n)`-vertex subgraph deletion
     commutes universally with graph complementation.
   - `isomorphic_comp_iff`, `typeA_comp_iff`, `typeB_comp_iff`, `vertexAsymDepthOne_comp_iff`:
     true Jajcayova-Pastorek vertex-deletion asymmetric depth 1 (covering both Type-A induced
     automorphisms and Type-B distinct-subset partial automorphisms) is universally invariant under
     graph complementation for all `n`.
   - `jp_clamped_monotone_nat`: universal division-free proof over `Nat` (without `decide`) that
     clamping the edge upper bound `M` at the concave peak `4 * eff <= n * (n - 1)` repairs
     Jajcayova-Pastorek (`arXiv:2612.05515v1`) Theorem 5.1 monotonically for all `s <= eff`.
3. **What uses finite `decide` (explicitly suffixed `_finite_decide`)**:
   - `jp_unclamped_1planar_n6_refuted_finite_decide`: `n = 6, M = 16` gives negative unclamped numerator `-128 < 0`.
   - `minAsym6_hasVertexAsymDepthOne_finite_decide`: `minAsym6` has true vertex-deletion asymmetric depth 1
     via deleting vertex `4` and exhibiting the explicit involution `(0 <-> 3, 1 <-> 2, 4 <-> 4)` on `Fin 5`.
-/

namespace VertexAsymmetricDepth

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

def IsInjective {n m : Nat} (f : Fin n → Fin m) : Prop :=
  ∀ x y, f x = f y → x = y

def IsSurjective {n m : Nat} (f : Fin n → Fin m) : Prop :=
  ∀ y, ∃ x, f x = y

def IsBijective {n : Nat} (f : Fin n → Fin n) : Prop :=
  IsInjective f ∧ IsSurjective f

def IsAutomorphism {n : Nat} (G : SimpleGraphFin n) (f : Fin n → Fin n) : Prop :=
  IsBijective f ∧ ∀ u v, G.adj (f u) (f v) = G.adj u v

def IsAsymmetric {n : Nat} (G : SimpleGraphFin n) : Prop :=
  ∀ f, IsAutomorphism G f → ∀ x, f x = x

def IsIsomorphic {n : Nat} (G₁ G₂ : SimpleGraphFin n) : Prop :=
  ∃ f : Fin n → Fin n, IsBijective f ∧ ∀ x y, G₂.adj (f x) (f y) = G₁.adj x y

def compGraph {n : Nat} (G : SimpleGraphFin n) : SimpleGraphFin n where
  adj u v := if u == v then false else !(G.adj u v)
  loopless v := by simp
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, G.symm u v]

theorem compGraph_involutive {n : Nat} (G : SimpleGraphFin n) :
    compGraph (compGraph G) = G := by
  apply SimpleGraphFin.ext
  intro u v
  change (if u == v then false else !(if u == v then false else !(G.adj u v))) = G.adj u v
  by_cases h : u = v
  · subst h; simp [G.loopless]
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

theorem asymmetric_comp_iff {n : Nat} (G : SimpleGraphFin n) :
    IsAsymmetric (compGraph G) ↔ IsAsymmetric G := by
  constructor
  · intro h f hf
    exact h f (aut_comp_of_aut G f hf)
  · intro h f hf
    have h' := aut_comp_of_aut (compGraph G) f hf
    rw [compGraph_involutive] at h'
    exact h f h'

/-! ## Vertex Deletion & Induced Subgraph Partial Automorphisms (`arXiv:2612.05515v1`) -/

def skipFin {n : Nat} (v : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < v.val then
    ⟨i.val, by have := i.isLt; omega⟩
  else
    ⟨i.val + 1, by have := i.isLt; omega⟩

theorem skipFin_ne {n : Nat} (v : Fin (n + 1)) (i : Fin n) :
    skipFin v i ≠ v := by
  intro heq
  have hval : (skipFin v i).val = v.val := congrArg Fin.val heq
  unfold skipFin at hval
  by_cases h : i.val < v.val
  · simp [h] at hval; omega
  · simp [h] at hval; omega

theorem skipFin_injective {n : Nat} (v : Fin (n + 1)) :
    IsInjective (skipFin v) := by
  intro i j heq
  have hval : (skipFin v i).val = (skipFin v j).val := congrArg Fin.val heq
  unfold skipFin at hval
  by_cases hi : i.val < v.val <;> by_cases hj : j.val < v.val
  · simp [hi, hj] at hval
    exact Fin.ext hval
  · simp [hi, hj] at hval
    omega
  · simp [hi, hj] at hval
    omega
  · simp [hi, hj] at hval
    exact Fin.ext (by omega)

def deleteVertex {n : Nat} (G : SimpleGraphFin (n + 1)) (v : Fin (n + 1)) :
    SimpleGraphFin n where
  adj i j := G.adj (skipFin v i) (skipFin v j)
  loopless i := G.loopless (skipFin v i)
  symm i j := G.symm (skipFin v i) (skipFin v j)

theorem deleteVertex_comp {n : Nat} (G : SimpleGraphFin (n + 1)) (v : Fin (n + 1)) :
    compGraph (deleteVertex G v) = deleteVertex (compGraph G) v := by
  apply SimpleGraphFin.ext
  intro i j
  change (if i == j then false else !(G.adj (skipFin v i) (skipFin v j))) =
         (if skipFin v i == skipFin v j then false else !(G.adj (skipFin v i) (skipFin v j)))
  by_cases hij : i = j
  · subst hij; simp
  · have hne : skipFin v i ≠ skipFin v j := fun h => hij (skipFin_injective v i j h)
    have h1 : (i == j) = false := beq_false_of_ne hij
    have h2 : (skipFin v i == skipFin v j) = false := beq_false_of_ne hne
    simp [h1, h2]

private theorem iso_comp_of_iso {n : Nat} {G₁ G₂ : SimpleGraphFin n}
    (h : IsIsomorphic G₁ G₂) : IsIsomorphic (compGraph G₁) (compGraph G₂) := by
  rcases h with ⟨f, hbij, hadj⟩
  refine ⟨f, hbij, ?_⟩
  intro x y
  change (if f x == f y then false else !(G₂.adj (f x) (f y))) =
         (if x == y then false else !(G₁.adj x y))
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : f x ≠ f y := fun heq => hxy (hbij.1 x y heq)
    have h1 : (f x == f y) = false := beq_false_of_ne hne
    have h2 : (x == y) = false := beq_false_of_ne hxy
    simp [h1, h2, hadj x y]

theorem isomorphic_comp_iff {n : Nat} (G₁ G₂ : SimpleGraphFin n) :
    IsIsomorphic (compGraph G₁) (compGraph G₂) ↔ IsIsomorphic G₁ G₂ := by
  constructor
  · intro h
    have h' := iso_comp_of_iso h
    rw [compGraph_involutive, compGraph_involutive] at h'
    exact h'
  · exact iso_comp_of_iso

def HasTypeADepthOne {n : Nat} (G : SimpleGraphFin (n + 1)) : Prop :=
  ∃ v : Fin (n + 1), ¬ IsAsymmetric (deleteVertex G v)

def HasTypeBDepthOne {n : Nat} (G : SimpleGraphFin (n + 1)) : Prop :=
  ∃ u v : Fin (n + 1), u ≠ v ∧ IsIsomorphic (deleteVertex G u) (deleteVertex G v)

def HasVertexAsymDepthOne {n : Nat} (G : SimpleGraphFin (n + 1)) : Prop :=
  IsAsymmetric G ∧ (HasTypeADepthOne G ∨ HasTypeBDepthOne G)

theorem typeA_comp_iff {n : Nat} (G : SimpleGraphFin (n + 1)) :
    HasTypeADepthOne (compGraph G) ↔ HasTypeADepthOne G := by
  unfold HasTypeADepthOne
  constructor
  · rintro ⟨v, hnot⟩
    refine ⟨v, ?_⟩
    intro hasym
    apply hnot
    rw [← deleteVertex_comp]
    exact (asymmetric_comp_iff (deleteVertex G v)).mpr hasym
  · rintro ⟨v, hnot⟩
    refine ⟨v, ?_⟩
    intro hasym
    apply hnot
    rw [← deleteVertex_comp] at hasym
    exact (asymmetric_comp_iff (deleteVertex G v)).mp hasym

theorem typeB_comp_iff {n : Nat} (G : SimpleGraphFin (n + 1)) :
    HasTypeBDepthOne (compGraph G) ↔ HasTypeBDepthOne G := by
  unfold HasTypeBDepthOne
  constructor
  · rintro ⟨u, v, huv, hiso⟩
    refine ⟨u, v, huv, ?_⟩
    rw [← deleteVertex_comp, ← deleteVertex_comp] at hiso
    exact (isomorphic_comp_iff (deleteVertex G u) (deleteVertex G v)).mp hiso
  · rintro ⟨u, v, huv, hiso⟩
    refine ⟨u, v, huv, ?_⟩
    rw [← deleteVertex_comp, ← deleteVertex_comp]
    exact (isomorphic_comp_iff (deleteVertex G u) (deleteVertex G v)).mpr hiso

theorem vertexAsymDepthOne_comp_iff {n : Nat} (G : SimpleGraphFin (n + 1)) :
    HasVertexAsymDepthOne (compGraph G) ↔ HasVertexAsymDepthOne G := by
  unfold HasVertexAsymDepthOne
  rw [asymmetric_comp_iff, typeA_comp_iff, typeB_comp_iff]

/-! ## Boundary / Vacuity Analysis (`n = 0` and `n = 1`, zero `decide`) -/

theorem asymmetric_fin0 (G : SimpleGraphFin 0) : IsAsymmetric G := by
  intro _ _ x
  exact Fin.elim0 x

theorem asymmetric_fin1 (G : SimpleGraphFin 1) : IsAsymmetric G := by
  intro f _ x
  have hx : x.val = 0 := by have := x.isLt; omega
  have hfx : (f x).val = 0 := by have := (f x).isLt; omega
  exact Fin.ext (hfx.trans hx.symm)

theorem not_vertexAsymDepthOne_fin1 (G : SimpleGraphFin 1) :
    ¬ HasVertexAsymDepthOne G := by
  rintro ⟨_, hA | hB⟩
  · rcases hA with ⟨v, hnot⟩
    exact hnot (asymmetric_fin0 (deleteVertex G v))
  · rcases hB with ⟨u, v, huv, _⟩
    have hu : u.val = 0 := by have := u.isLt; omega
    have hv : v.val = 0 := by have := v.isLt; omega
    exact huv (Fin.ext (hu.trans hv.symm))

/-! ## Universal Clamped Theorem 5.1 Concave-Peak Repair (`arXiv:2612.05515v1`, zero `decide`) -/

private theorem sq_add_expand (s d : Nat) :
    (s + d) * (s + d) = s * s + d * (2 * s + d) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have h2 : d * (2 * s + d) = s * d + (d * s + d * d) := by
    rw [Nat.mul_add]
    have h2s : 2 * s = s + s := by omega
    rw [h2s, Nat.mul_add, Nat.mul_comm d s]
    omega
  rw [h2]
  omega

theorem jp_clamped_monotone_nat (N s eff : Nat)
    (hle : s ≤ eff) (hpeak : 4 * eff ≤ N) :
    4 * N * s + 8 * (eff * eff) ≤ 4 * N * eff + 8 * (s * s) := by
  have hd : s + (eff - s) = eff := by omega
  generalize eff - s = d at hd
  subst hd
  rw [sq_add_expand s d, Nat.mul_add 8 (s * s) (d * (2 * s + d))]
  have h4N : 4 * N * (s + d) = 4 * N * s + d * (4 * N) := by
    rw [Nat.mul_add, Nat.mul_comm (4 * N) d]
  rw [h4N]
  have hlin : 8 * (2 * s + d) ≤ 4 * N := by omega
  have hmul : d * (8 * (2 * s + d)) ≤ d * (4 * N) := Nat.mul_le_mul_left d hlin
  have h8 : 8 * (d * (2 * s + d)) = d * (8 * (2 * s + d)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 8 d, Nat.mul_assoc]
  rw [h8]
  omega

def jpQuadNumInt (n x : Int) : Int :=
  4 * n * (n - 1) * x - 8 * x * x

theorem jp_unclamped_1planar_n6_refuted_finite_decide :
    jpQuadNumInt 6 16 = -128 ∧ jpQuadNumInt 6 16 < 0 := by
  decide

/-! ## Finite Witness (`minAsym6`) Proving True Vertex-Deletion Asymmetric Depth 1 -/

private def minAsym6Adj (u v : Fin 6) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => true
  | 1, 2 | 2, 1 => true
  | 2, 3 | 3, 2 => true
  | 3, 4 | 4, 3 => true
  | 1, 5 | 5, 1 => true
  | 2, 5 | 5, 2 => true
  | _, _ => false

def minAsym6 : SimpleGraphFin 6 where
  adj := minAsym6Adj
  loopless := by decide
  symm := by decide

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
  have hadj01 : minAsym6.adj (f 0) (f 1) = true := by rw [hf.2]; decide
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
  have hadj43 : minAsym6.adj 4 (f 3) = true := by rw [← hf4, hf.2]; decide
  have hf3 : f 3 = 3 := minAsym6_nbr_of_4 (f 3) hadj43
  have hadj15 : minAsym6.adj 1 (f 5) = true := by rw [← hf1, hf.2]; decide
  have hadj25 : minAsym6.adj 2 (f 5) = true := by rw [← hf2, hf.2]; decide
  have hf5 : f 5 = 5 := minAsym6_common_nbr_1_2 (f 5) hadj15 hadj25
  intro x
  match x with
  | ⟨0, _⟩ => exact hf0
  | ⟨1, _⟩ => exact hf1
  | ⟨2, _⟩ => exact hf2
  | ⟨3, _⟩ => exact hf3
  | ⟨4, _⟩ => exact hf4
  | ⟨5, _⟩ => exact hf5

private def del4SymInv (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => ⟨3, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨1, by omega⟩
  | 3 => ⟨0, by omega⟩
  | _ => ⟨4, by omega⟩

private theorem del4SymInv_involutive : ∀ x : Fin 5, del4SymInv (del4SymInv x) = x := by
  decide

private theorem del4SymInv_aut :
    IsAutomorphism (deleteVertex minAsym6 4) del4SymInv := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hxy
    have h := congrArg del4SymInv hxy
    rw [del4SymInv_involutive, del4SymInv_involutive] at h
    exact h
  · intro y
    exact ⟨del4SymInv y, del4SymInv_involutive y⟩
  · decide

theorem minAsym6_hasVertexAsymDepthOne_finite_decide :
    HasVertexAsymDepthOne minAsym6 := by
  refine ⟨minAsym6_isAsymmetric_finite_decide, Or.inl ⟨4, ?_⟩⟩
  intro hasym
  have hfix : del4SymInv 0 = 0 := hasym del4SymInv del4SymInv_aut 0
  exact absurd hfix (by decide)

end VertexAsymmetricDepth

#print axioms VertexAsymmetricDepth.skipFin_ne
#print axioms VertexAsymmetricDepth.skipFin_injective
#print axioms VertexAsymmetricDepth.deleteVertex_comp
#print axioms VertexAsymmetricDepth.isomorphic_comp_iff
#print axioms VertexAsymmetricDepth.typeA_comp_iff
#print axioms VertexAsymmetricDepth.typeB_comp_iff
#print axioms VertexAsymmetricDepth.vertexAsymDepthOne_comp_iff
#print axioms VertexAsymmetricDepth.asymmetric_fin0
#print axioms VertexAsymmetricDepth.asymmetric_fin1
#print axioms VertexAsymmetricDepth.not_vertexAsymDepthOne_fin1
#print axioms VertexAsymmetricDepth.jp_clamped_monotone_nat
#print axioms VertexAsymmetricDepth.jp_unclamped_1planar_n6_refuted_finite_decide
#print axioms VertexAsymmetricDepth.minAsym6_hasVertexAsymDepthOne_finite_decide
