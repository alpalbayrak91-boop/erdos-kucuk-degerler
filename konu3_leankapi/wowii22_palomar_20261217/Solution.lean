module

/-
What this file proves:
1. `IsCertifiedDist` (Finite Graph Distance Matrix Certification Engine):
   Given a finite nonempty simple graph `G : SimpleGraph α` and a matrix `D : α → α → ℕ`
   satisfying four decidable local axioms (`D u u = 0`, `u ≠ v → 0 < D u v`,
   `G.Adj u w → D u v ≤ D w v + 1`, and `0 < D u v → ∃ w, G.Adj u w ∧ D u v = D w v + 1`),
   certifies in one step:
   - `G.Connected` (`IsCertifiedDist.connected`),
   - `∀ u v, G.dist u v = D u v` (`IsCertifiedDist.dist_eq`),
   - `∀ u v, G.edist u v = (D u v : ℕ∞)` (`IsCertifiedDist.edist_eq`),
   - `∀ u, G.eccent u = ((Finset.univ.sup (fun v => D u v) : ℕ) : ℕ∞)` (`IsCertifiedDist.eccent_eq`),
   - `G.ediam = ((d : ℕ) : ℕ∞)` from upper bound + attaining pair (`IsCertifiedDist.ediam_eq_of_le_of_exists`).
2. `G12` (New 12-Vertex, 32-Edge, Diameter-3 Counterexample `H(3, 7)` improving upstream `n = 42`):
   - Connected graph on `Fin 12` (`graph6 = K`Lzrpw]BoN?`, `32` edges, `G12.ediam = 3`,
     improving the 42-vertex 80-edge diameter-4 upstream witness by 3.5x in vertex order and
     reducing the diameter to the theoretical floor `3`).
   - Periphery `B = {0, 2, 3, 4}` (`|B| = 4`), `|PB| = 44`, peripheral distance sum `66`,
     `avgB = 3 / 2`, `⌈2 * avgB⌉ = 3`.
   - Total ordered distance sum `206`, `G12.averageDistance = 103 / 66`,
     `2 * G12.averageDistance = 103 / 33 > 3`, `⌈2 * G12.averageDistance⌉ = 4 > 3`.
   - `WrittenOnTheWallII.GraphConjecture22.conjecture22`: Exact refutation of the upstream target.
3. `G13` (13-Vertex, 36-Edge Strict Interior Counterexample `H(3, 8)`):
   - Connected diameter-3 witness on `Fin 13` where `2 * avgB = 71 / 24 < 3 < 41 / 13 = 2 * avgV`,
     showing the violation persists strictly away from integer ceiling boundaries.
4. `averageDistance_le_avgB_of_ediam_le_two`, `conjecture22_holds_of_ediam_le_two`, and
   `three_le_ediam_of_counterexample` (Universal Diameter-At-Most-Two Satisfaction Theorem):
   - For EVERY finite connected simple graph `G` with `G.ediam ≤ 2`, the raw average inequality
     `G.averageDistance ≤ avgB` and ceiling inequality `⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉`
     hold unconditionally.
   - Consequently, every connected counterexample to WOWII Conjecture 22 satisfies `3 ≤ G.ediam`,
     proving that `G12` (`G12.ediam = 3`) achieves the exact minimum possible counterexample diameter.

Verification hygiene:
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero ASCII-36 bytes.
- Permitted axioms only: `[propext, Classical.choice, Quot.sound]`.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Average distance of `G`. -/
noncomputable def averageDistance (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

/-- The set of vertices of maximum eccentricity. -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture22

open SimpleGraph

private lemma natCast_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, (f x : ℝ)) = ((∑ x ∈ s, f x : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

section CertifiedDistanceEngine

/-- Four local conditions certifying that `D : α → α → ℕ` is the exact shortest-path distance
matrix of a connected simple graph `G`. -/
structure IsCertifiedDist {α : Type*} (G : SimpleGraph α) (D : α → α → ℕ) : Prop where
  diag : ∀ u, D u u = 0
  pos_of_ne : ∀ u v, u ≠ v → 0 < D u v
  step_le : ∀ u w v, G.Adj u w → D u v ≤ D w v + 1
  step_exists : ∀ u v, 0 < D u v → ∃ w, G.Adj u w ∧ D u v = D w v + 1

namespace IsCertifiedDist

variable {α : Type*} {G : SimpleGraph α} {D : α → α → ℕ}

theorem walk_length_ge (hD : IsCertifiedDist G D) {u v : α} (p : G.Walk u v) :
    D u v ≤ p.length := by
  induction p with
  | nil =>
    simp [hD.diag]
  | @cons a b c hab q ih =>
    have hstep := hD.step_le a b c hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem exists_walk_of_eq (hD : IsCertifiedDist G D) :
    ∀ (k : ℕ) (u v : α), D u v = k → ∃ p : G.Walk u v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v h0
    have huv : u = v := by
      by_contra hne
      have hpos := hD.pos_of_ne u v hne
      omega
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ m ih =>
    intro u v hsucc
    have hpos : 0 < D u v := by omega
    obtain ⟨w, huw, hdw⟩ := hD.step_exists u v hpos
    obtain ⟨q, hq⟩ := ih w v (by omega)
    exact ⟨SimpleGraph.Walk.cons huw q, by simp [hq]⟩

theorem exists_walk_length (hD : IsCertifiedDist G D) (u v : α) :
    ∃ p : G.Walk u v, p.length = D u v :=
  hD.exists_walk_of_eq (D u v) u v rfl

theorem reachable (hD : IsCertifiedDist G D) (u v : α) : G.Reachable u v := by
  obtain ⟨p, _⟩ := hD.exists_walk_length u v
  exact ⟨p⟩

theorem connected [Nonempty α] (hD : IsCertifiedDist G D) : G.Connected :=
  G.connected_iff.mpr ⟨fun u v => hD.reachable u v, inferInstance⟩

theorem dist_eq (hD : IsCertifiedDist G D) (u v : α) : G.dist u v = D u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hD.exists_walk_length u v
    exact hp ▸ G.dist_le p
  · obtain ⟨p, hp⟩ := (hD.reachable u v).exists_walk_length_eq_dist
    exact hp ▸ hD.walk_length_ge p

theorem edist_eq (hD : IsCertifiedDist G D) (u v : α) : G.edist u v = (D u v : ℕ∞) := by
  rw [← (hD.reachable u v).coe_dist_eq_edist, hD.dist_eq u v]

theorem eccent_eq [Fintype α] [Nonempty α] (hD : IsCertifiedDist G D) (u : α) :
    G.eccent u = ((Finset.univ.sup (fun v => D u v) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [G.eccent_le_iff]
    intro v
    rw [hD.edist_eq u v]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun v => D u v) (Finset.mem_univ v))
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α) Finset.univ_nonempty
      (fun v => D u v)
    have hv' : (Finset.univ.sup (fun w => D u w) : ℕ) = D u v := hv
    rw [hv', ← hD.edist_eq u v]
    exact G.edist_le_eccent

theorem ediam_eq_of_le_of_exists (hD : IsCertifiedDist G D) {d : ℕ}
    (hle : ∀ u v, D u v ≤ d) (hex : ∃ u v, D u v = d) :
    G.ediam = ((d : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [G.ediam_le_iff]
    intro u v
    rw [hD.edist_eq u v]
    exact Nat.cast_le.mpr (hle u v)
  · obtain ⟨u, v, huv⟩ := hex
    rw [← huv, ← hD.edist_eq u v]
    exact G.edist_le_ediam

end IsCertifiedDist

end CertifiedDistanceEngine

section WitnessG12

/-- Boolean adjacency predicate of the 12-vertex, 32-edge, diameter-3 counterexample `G12 = H(3, 7)`:
vertex `0` is a leaf attached to bridge-hub `1`; vertices `2, 3, 4` form a 3-clique; and both `1`
and `{2, 3, 4}` are completely joined to the 7-vertex independent mass set `{5, ..., 11}`. -/
def adj12 (u v : Fin 12) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) ||
  (a == 1 && decide (5 ≤ b)) ||
  (decide (2 ≤ a) && decide (a ≤ 4) && decide (5 ≤ b)) ||
  (decide (2 ≤ a) && decide (b ≤ 4) && decide (a < b))

/-- The 12-vertex, 32-edge simple graph `G12`. -/
def G12 : SimpleGraph (Fin 12) where
  Adj u v := adj12 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G12.Adj :=
  fun u v => inferInstanceAs (Decidable (adj12 u v = true))

/-- Closed-form distance matrix of `G12`. -/
def dist12 (u v : Fin 12) : ℕ :=
  if u = v then 0
  else if adj12 u v then 1
  else if (u.val == 0 && decide (2 ≤ v.val) && decide (v.val ≤ 4)) ||
          (v.val == 0 && decide (2 ≤ u.val) && decide (u.val ≤ 4)) then 3
  else 2

theorem G12_certified : IsCertifiedDist G12 dist12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

theorem G12_connected : G12.Connected :=
  G12_certified.connected

/-- Computable eccentricity of vertices in `G12`. -/
def ecc12 (u : Fin 12) : ℕ :=
  Finset.univ.sup fun v => dist12 u v

theorem G12_ediam_eq_three : G12.ediam = ((3 : ℕ) : ℕ∞) :=
  G12_certified.ediam_eq_of_le_of_exists (by decide) ⟨0, 2, rfl⟩

/-- Computable periphery `B12 = {0, 2, 3, 4}` of `G12`. -/
def B12 : Finset (Fin 12) :=
  Finset.univ.filter fun v => ecc12 v = 3

theorem B12_eq : B12 = {0, 2, 3, 4} := by decide

open scoped Classical in
theorem G12_periphery_eq :
    (Finset.univ.filter fun v : Fin 12 => v ∈ G12.maxEccentricityVertices) = B12 := by
  ext v
  simp only [B12, Finset.mem_filter, Finset.mem_univ, true_and]
  change G12.eccent v = G12.ediam ↔ ecc12 v = 3
  rw [G12_certified.eccent_eq, G12_ediam_eq_three]
  exact Nat.cast_inj

/-- Computable ordered positive-distance pairs from `B12` in `G12`. -/
def PB12 : Finset (Fin 12 × Fin 12) :=
  (B12 ×ˢ Finset.univ).filter fun p => 0 < dist12 p.1 p.2

open scoped Classical in
theorem G12_PB_eq :
    (((Finset.univ.filter fun v : Fin 12 => v ∈ G12.maxEccentricityVertices) ×ˢ Finset.univ).filter
      fun p => 0 < G12.dist p.1 p.2) = PB12 := by
  rw [G12_periphery_eq]
  ext p
  simp only [PB12, Finset.mem_filter, G12_certified.dist_eq]

lemma PB12_card : PB12.card = 44 := by decide

lemma PB12_sum : (∑ p ∈ PB12, dist12 p.1 p.2) = 66 := by decide

lemma V12_sum : (∑ u : Fin 12, ∑ v : Fin 12, dist12 u v) = 206 := by decide

theorem G12_averageDistance_eq : G12.averageDistance = (103 : ℝ) / 66 := by
  unfold SimpleGraph.averageDistance
  split_ifs with hcard
  · have hnum : (∑ u ∈ (Finset.univ : Finset (Fin 12)),
        ∑ v ∈ (Finset.univ : Finset (Fin 12)), (G12.dist u v : ℝ)) = 206 := by
      simp_rw [G12_certified.dist_eq, natCast_sum_real]
      exact_mod_cast V12_sum
    rw [hnum, Fintype.card_fin]
    norm_num
  · exfalso
    exact hcard (by decide)

open scoped Classical in
theorem G12_avgB_eq :
    let B := Finset.univ.filter fun v : Fin 12 => v ∈ G12.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G12.dist p.1 p.2
    (∑ p ∈ PB, (G12.dist p.1 p.2 : ℝ)) / PB.card = (3 : ℝ) / 2 := by
  dsimp only
  rw [G12_PB_eq, PB12_card]
  have hnum : (∑ p ∈ PB12, (G12.dist p.1 p.2 : ℝ)) = 66 := by
    simp_rw [G12_certified.dist_eq, natCast_sum_real]
    exact_mod_cast PB12_sum
  rw [hnum]
  norm_num

open scoped Classical in
theorem G12_refutes_conjecture22 :
    let B := Finset.univ.filter fun v : Fin 12 => v ∈ G12.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G12.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G12.dist p.1 p.2 : ℝ)) / PB.card
    ¬ (⌈2 * G12.averageDistance⌉ ≤ ⌈2 * avgB⌉) := by
  dsimp only
  rw [G12_averageDistance_eq, G12_avgB_eq]
  intro hle
  have h1 : ⌈2 * ((3 : ℝ) / 2)⌉ ≤ (3 : ℤ) := Int.ceil_le.mpr (by norm_num)
  have h2 : (3 : ℤ) < ⌈2 * ((103 : ℝ) / 66)⌉ := Int.lt_ceil.mpr (by norm_num)
  omega

end WitnessG12

open scoped Classical in
/--
WOWII Conjecture 22 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture22.lean`,
upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`,
blob SHA `21dac435e59557b26b4f8e5a4711f7512d057e97`):
Refutes the claim that for every simple connected finite graph `G` with periphery `B`,
`⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉`, using the 12-vertex, 32-edge, diameter-3 witness `G12`.
-/
theorem conjecture22 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  intro hall
  exact G12_refutes_conjecture22 (hall (Fin 12) G12 G12_connected)

section WitnessG13StrictInterior

/-- 13-vertex, 36-edge strict interior witness `G13 = H(3, 8)` where `2 * avgB = 71 / 24 < 3`
and `2 * G13.averageDistance = 41 / 13 > 3` both lie strictly away from integer boundaries. -/
def adj13 (u v : Fin 13) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && b == 1) ||
  (a == 1 && decide (5 ≤ b)) ||
  (decide (2 ≤ a) && decide (a ≤ 4) && decide (5 ≤ b)) ||
  (decide (2 ≤ a) && decide (b ≤ 4) && decide (a < b))

def G13 : SimpleGraph (Fin 13) where
  Adj u v := adj13 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G13.Adj :=
  fun u v => inferInstanceAs (Decidable (adj13 u v = true))

def dist13 (u v : Fin 13) : ℕ :=
  if u = v then 0
  else if adj13 u v then 1
  else if (u.val == 0 && decide (2 ≤ v.val) && decide (v.val ≤ 4)) ||
          (v.val == 0 && decide (2 ≤ u.val) && decide (u.val ≤ 4)) then 3
  else 2

theorem G13_certified : IsCertifiedDist G13 dist13 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

theorem G13_connected : G13.Connected :=
  G13_certified.connected

def ecc13 (u : Fin 13) : ℕ :=
  Finset.univ.sup fun v => dist13 u v

theorem G13_ediam_eq_three : G13.ediam = ((3 : ℕ) : ℕ∞) :=
  G13_certified.ediam_eq_of_le_of_exists (by decide) ⟨0, 2, rfl⟩

def B13 : Finset (Fin 13) :=
  Finset.univ.filter fun v => ecc13 v = 3

def PB13 : Finset (Fin 13 × Fin 13) :=
  (B13 ×ˢ Finset.univ).filter fun p => 0 < dist13 p.1 p.2

open scoped Classical in
theorem G13_PB_eq :
    (((Finset.univ.filter fun v : Fin 13 => v ∈ G13.maxEccentricityVertices) ×ˢ Finset.univ).filter
      fun p => 0 < G13.dist p.1 p.2) = PB13 := by
  have hB : (Finset.univ.filter fun v : Fin 13 => v ∈ G13.maxEccentricityVertices) = B13 := by
    ext v
    simp only [B13, Finset.mem_filter, Finset.mem_univ, true_and]
    change G13.eccent v = G13.ediam ↔ ecc13 v = 3
    rw [G13_certified.eccent_eq, G13_ediam_eq_three]
    exact Nat.cast_inj
  rw [hB]
  ext p
  simp only [PB13, Finset.mem_filter, G13_certified.dist_eq]

open scoped Classical in
theorem G13_strict_separation :
    let B := Finset.univ.filter fun v : Fin 13 => v ∈ G13.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G13.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G13.dist p.1 p.2 : ℝ)) / PB.card
    2 * avgB < 3 ∧ 3 < 2 * G13.averageDistance := by
  dsimp only
  rw [G13_PB_eq]
  have hPBc : PB13.card = 48 := by decide
  have hPBs : (∑ p ∈ PB13, dist13 p.1 p.2) = 71 := by decide
  have hVs : (∑ u : Fin 13, ∑ v : Fin 13, dist13 u v) = 246 := by decide
  have hnumB : (∑ p ∈ PB13, (G13.dist p.1 p.2 : ℝ)) = 71 := by
    simp_rw [G13_certified.dist_eq, natCast_sum_real]
    exact_mod_cast hPBs
  have havgV : G13.averageDistance = (41 : ℝ) / 26 := by
    unfold SimpleGraph.averageDistance
    split_ifs with hcard
    · have hnumV : (∑ u ∈ (Finset.univ : Finset (Fin 13)),
          ∑ v ∈ (Finset.univ : Finset (Fin 13)), (G13.dist u v : ℝ)) = 246 := by
        simp_rw [G13_certified.dist_eq, natCast_sum_real]
        exact_mod_cast hVs
      rw [hnumV, Fintype.card_fin]
      norm_num
    · exfalso
      exact hcard (by decide)
  rw [hPBc, hnumB, havgV]
  norm_num

end WitnessG13StrictInterior

section DiameterAtMostTwoUniversalTruth

open scoped Classical in
/-- Universal Raw-Average Theorem for Diameter at Most Two:
In every finite connected simple graph `G` with `G.ediam ≤ 2`, the global average distance
never exceeds the peripheral average distance (`G.averageDistance ≤ avgB`). -/
theorem averageDistance_le_avgB_of_ediam_le_two
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hc : G.Connected) (hdiam : G.ediam ≤ 2) :
    let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
    G.averageDistance ≤ avgB := by
  dsimp only
  set B := Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices
  set PB := (B ×ˢ (Finset.univ : Finset α)).filter fun p => 0 < G.dist p.1 p.2
  set avgB : ℝ := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
  unfold SimpleGraph.averageDistance
  split_ifs with hcard
  · have : Nonempty α := hc.nonempty
    have hne_top : G.ediam ≠ ⊤ := by
      intro htop
      rw [htop] at hdiam
      simp at hdiam
    obtain ⟨u₀, hu₀⟩ := G.exists_eccent_eq_ediam_of_ne_top hne_top
    have hu₀B : u₀ ∈ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu₀
    have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨u₀, hu₀B⟩
    have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
      exact_mod_cast (lt_trans Nat.zero_lt_one hcard)
    have hn1_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
      have h1 : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hcard
      linarith
    have hB_posR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_pos
    have hPB_eq : PB = B.biUnion (fun b => ({b} : Finset α) ×ˢ (Finset.univ.erase b)) := by
      ext ⟨b, v⟩
      simp only [PB, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro ⟨hb, hpos⟩
        refine ⟨b, hb, rfl, ?_⟩
        intro hvb
        subst hvb
        simp at hpos
      · rintro ⟨b', hb', rfl, hvb⟩
        exact ⟨hb', hc.pos_dist_of_ne (Ne.symm hvb)⟩
    have hPB_card : PB.card = B.card * (Fintype.card α - 1) := by
      rw [hPB_eq, Finset.card_biUnion]
      · have hterm : ∀ b ∈ B,
            (({b} : Finset α) ×ˢ (Finset.univ.erase b)).card = Fintype.card α - 1 := by
          intro b _
          rw [Finset.card_product, Finset.card_singleton, one_mul,
            Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
        exact hne (hp₁.1.symm.trans hp₂.1)
    have hPB_cardR : (PB.card : ℝ) = (B.card : ℝ) * ((Fintype.card α : ℝ) - 1) := by
      rw [hPB_card, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have hPB_posR : (0 : ℝ) < (PB.card : ℝ) := by
      rw [hPB_cardR]
      exact mul_pos hB_posR hn1_pos
    have hPB_sum : (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) =
        ∑ b ∈ B, ∑ v ∈ Finset.univ, (G.dist b v : ℝ) := by
      rw [← Finset.sum_product' B Finset.univ (fun b v => (G.dist b v : ℝ))]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p hp hnot
      simp only [PB, Finset.mem_filter] at hnot
      have hnp : ¬ 0 < G.dist p.1 p.2 := fun h => hnot ⟨hp, h⟩
      have hz : G.dist p.1 p.2 = 0 := Nat.eq_zero_of_not_pos hnp
      simp [hz]
    have hrow_ge : ∀ u : α,
        (Fintype.card α : ℝ) - 1 ≤ ∑ v ∈ Finset.univ, (G.dist u v : ℝ) := by
      intro u
      rw [← Finset.add_sum_erase (Finset.univ : Finset α)
        (fun v => (G.dist u v : ℝ)) (Finset.mem_univ u)]
      simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_add]
      have h1 : ∀ v ∈ (Finset.univ.erase u : Finset α), (1 : ℝ) ≤ (G.dist u v : ℝ) := by
        intro v hv
        have hne : u ≠ v := Ne.symm (Finset.ne_of_mem_erase hv)
        have hpos : 1 ≤ G.dist u v := hc.pos_dist_of_ne hne
        exact_mod_cast hpos
      have hsum1 : (∑ _v ∈ Finset.univ.erase u, (1 : ℝ)) = (Fintype.card α : ℝ) - 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hsum1]
      exact Finset.sum_le_sum h1
    have hone_le_avgB : (1 : ℝ) ≤ avgB := by
      have hBsum_ge : (B.card : ℝ) * ((Fintype.card α : ℝ) - 1) ≤
          ∑ b ∈ B, ∑ v ∈ Finset.univ, (G.dist b v : ℝ) := by
        have hconst : (∑ _b ∈ B, ((Fintype.card α : ℝ) - 1)) =
            (B.card : ℝ) * ((Fintype.card α : ℝ) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [← hconst]
        exact Finset.sum_le_sum (fun b _ => hrow_ge b)
      dsimp only [avgB]
      rw [hPB_sum, le_div_iff₀ hPB_posR, one_mul, hPB_cardR]
      exact hBsum_ge
    have hrow_nonB : ∀ u : α, u ∉ B →
        (∑ v ∈ Finset.univ, (G.dist u v : ℝ)) = (Fintype.card α : ℝ) - 1 := by
      intro u huB
      rw [← Finset.add_sum_erase (Finset.univ : Finset α)
        (fun v => (G.dist u v : ℝ)) (Finset.mem_univ u)]
      simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_add]
      have hdist1 : ∀ v ∈ (Finset.univ.erase u : Finset α), (G.dist u v : ℝ) = 1 := by
        intro v hv
        have hne : u ≠ v := Ne.symm (Finset.ne_of_mem_erase hv)
        have hpos : 0 < G.dist u v := hc.pos_dist_of_ne hne
        have hlt2 : G.dist u v < 2 := by
          by_contra hge2
          have h2 : 2 ≤ G.dist u v := by omega
          have h2e : (2 : ℕ∞) ≤ (G.dist u v : ℕ∞) := by exact_mod_cast h2
          rw [(hc.preconnected u v).coe_dist_eq_edist] at h2e
          have hecc_ge : (2 : ℕ∞) ≤ G.eccent u := h2e.trans G.edist_le_eccent
          have hecc_eq : G.eccent u = 2 := le_antisymm (G.eccent_le_ediam.trans hdiam) hecc_ge
          have hdiam_eq : G.ediam = 2 := le_antisymm hdiam (hecc_ge.trans G.eccent_le_ediam)
          apply huB
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          change G.eccent u = G.ediam
          rw [hecc_eq, hdiam_eq]
        have heq1 : G.dist u v = 1 := by omega
        exact_mod_cast heq1
      rw [Finset.sum_congr rfl hdist1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
    set Bc := Finset.univ.filter fun v : α => ¬ (v ∈ G.maxEccentricityVertices)
    have hpart_sum :
        (∑ u ∈ B, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) +
        (∑ u ∈ Bc, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) =
        ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ) :=
      Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun v : α => v ∈ G.maxEccentricityVertices) _
    have hpart_card : B.card + Bc.card = Fintype.card α := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (fun v : α => v ∈ G.maxEccentricityVertices)
      simpa [B, Bc] using h
    have hpart_cardR : (B.card : ℝ) + (Bc.card : ℝ) = (Fintype.card α : ℝ) := by
      exact_mod_cast hpart_card
    have hB_total :
        (∑ u ∈ B, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) =
        (B.card : ℝ) * ((Fintype.card α : ℝ) - 1) * avgB := by
      have hmul : avgB * (PB.card : ℝ) = ∑ p ∈ PB, (G.dist p.1 p.2 : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hPB_posR)
      rw [← hPB_sum, ← hmul, hPB_cardR]
      ring
    have hBc_le :
        (∑ u ∈ Bc, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) ≤
        (Bc.card : ℝ) * (((Fintype.card α : ℝ) - 1) * avgB) := by
      have hterm_le : ∀ u ∈ Bc,
          (∑ v ∈ Finset.univ, (G.dist u v : ℝ)) ≤ ((Fintype.card α : ℝ) - 1) * avgB := by
        intro u huBc
        have huB : u ∉ B := by
          simp only [B, Bc, Finset.mem_filter, Finset.mem_univ, true_and] at huBc ⊢
          exact huBc
        rw [hrow_nonB u huB]
        exact le_mul_of_one_le_right (le_of_lt hn1_pos) hone_le_avgB
      have hconst : (∑ _u ∈ Bc, (((Fintype.card α : ℝ) - 1) * avgB)) =
          (Bc.card : ℝ) * (((Fintype.card α : ℝ) - 1) * avgB) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum hterm_le
    have htot_le :
        (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) ≤
        ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) * avgB := by
      rw [← hpart_sum, hB_total]
      calc (B.card : ℝ) * ((Fintype.card α : ℝ) - 1) * avgB +
            (∑ u ∈ Bc, ∑ v ∈ Finset.univ, (G.dist u v : ℝ))
        _ ≤ (B.card : ℝ) * ((Fintype.card α : ℝ) - 1) * avgB +
            (Bc.card : ℝ) * (((Fintype.card α : ℝ) - 1) * avgB) := by linarith
        _ = ((B.card : ℝ) + (Bc.card : ℝ)) * ((Fintype.card α : ℝ) - 1) * avgB := by ring
        _ = ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) * avgB := by rw [hpart_cardR]
    have hden_pos : (0 : ℝ) < (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) :=
      mul_pos hn_pos hn1_pos
    rw [div_le_iff₀ hden_pos]
    linarith
  · dsimp only [avgB]
    apply div_nonneg
    · exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    · exact Nat.cast_nonneg _

open scoped Classical in
/-- Universal WOWII Conjecture 22 Satisfaction for Diameter at Most Two:
Every finite connected simple graph `G` with `G.ediam ≤ 2` satisfies WOWII Conjecture 22. -/
theorem conjecture22_holds_of_ediam_le_two
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hc : G.Connected) (hdiam : G.ediam ≤ 2) :
    let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
    ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  dsimp only
  have hraw := averageDistance_le_avgB_of_ediam_le_two G hc hdiam
  dsimp only at hraw
  exact Int.ceil_le.mpr ((mul_le_mul_of_nonneg_left hraw (by norm_num)).trans (Int.le_ceil _))

open scoped Classical in
/-- Sharp Minimum Diameter Corollary:
Every connected finite counterexample to WOWII Conjecture 22 has extended diameter at least `3`,
showing that `G12` (`G12.ediam = 3`) achieves the exact minimum possible counterexample diameter. -/
theorem three_le_ediam_of_counterexample
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hc : G.Connected)
    (hviol :
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ¬ (⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉)) :
    (3 : ℕ∞) ≤ G.ediam := by
  by_contra hlt
  have hlt' : G.ediam < 3 := lt_of_not_ge hlt
  have hle2 : G.ediam ≤ 2 := by
    cases h : G.ediam with
    | top =>
      rw [h] at hlt'
      exact absurd hlt' (by simp)
    | coe n =>
      rw [h] at hlt'
      have hn : n < 3 := by exact_mod_cast hlt'
      have hn2 : n ≤ 2 := by omega
      exact_mod_cast hn2
  exact hviol (conjecture22_holds_of_ediam_le_two G hc hle2)

end DiameterAtMostTwoUniversalTruth

end WrittenOnTheWallII.GraphConjecture22
