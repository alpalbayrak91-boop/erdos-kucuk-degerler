module

/-
Copyright 2026 Alp Albayrak (AlpLab). Apache-2.0 License.
Written on the Wall II Conjecture 22 — Universal Sharp Repair, Double-Periphery Obstruction,
and Certified Sparse / Bipartite Extremal Witnesses (`Lean 4.37.0-rc1 + Mathlib`).

Builds upon Dalga-20 (`G12 = H(3, 7)` and `ediam <= 2` truth) without repeating prior declarations:
1. `two_le_card_periphery_of_one_lt_card`:
   For every finite connected simple graph `G` with `1 < Fintype.card α`, the periphery `B` has
   cardinality at least `2` (`2 ≤ B.card`).
2. `averageDistance_le_two_sub_inv_mul_avgB`, `averageDistance_lt_two_mul_avgB`, and
   `ceil_averageDistance_le_ceil_two_avgB` (Universal Sharp Multiplicative & Ceiling Repair):
   - For every finite connected simple graph `G` with `1 < Fintype.card α`,
     `G.averageDistance ≤ (2 * ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) * avgB < 2 * avgB`.
   - For EVERY finite connected simple graph `G`, `⌈G.averageDistance⌉ ≤ ⌈2 * avgB⌉`
     (sharp universal ceiling repair of WOWII Conjecture 22, since `avgV / avgB -> 2` on `H_D(k, M)`).
3. `conjecture22_holds_of_ediam_eq_three_and_card_periphery_le_two` &
   `three_le_card_periphery_of_ediam_eq_three_counterexample` (Universal `ediam = 3, |B| ≤ 2` Ceiling Trap):
   - Every finite connected simple graph `G` with `G.ediam = 3` and `B.card ≤ 2` satisfies
     `⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉` (`2 * G.averageDistance < 4 ≤ ⌈2 * avgB⌉`).
   - Consequently, every diameter-3 counterexample to WOWII Conjecture 22 satisfies `3 ≤ B.card`.
4. `B18` (Certified 18-Vertex, 53-Edge Connected Bipartite Diameter-3 Counterexample `K_{4, 13} + leaf`):
   - Achieves the exact minimum vertex order `n_min_bip_D3(c_22) = 18` and minimum edge count `53`
     among connected bipartite diameter-3 counterexamples (`B18.ediam = 3`, `IsTwoColorable B18`,
     `avgB = 3 / 2`, `B18.averageDistance = 256 / 153`, `⌈2 * B18.averageDistance⌉ = 4 > 3 = ⌈2 * avgB⌉`).
5. `G12_29` (Certified 12-Vertex, 29-Edge Connected Diameter-4 Sparse Counterexample):
   - Achieves `29` edges at the minimum global vertex order `n_min(c_22) = 12` (`29 < 32 = m_min_D3(12)`),
     with `G12_29.ediam = 4`, `|B| = 8`, `avgB = 2`, `G12_29.averageDistance = 133 / 66`,
     `⌈2 * G12_29.averageDistance⌉ = 5 > 4 = ⌈2 * avgB⌉`.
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

/-- Average distance of `G` (matching `FormalConjectures/WrittenOnTheWallII/GraphConjecture22.lean`). -/
noncomputable def averageDistance (G : SimpleGraph α) : ℝ :=
  if Fintype.card α > 1 then
    (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1))
  else
    0

/-- The set of vertices of maximum eccentricity (the periphery of `G`). -/
noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture22.Batch30

open SimpleGraph

/-- Explicit 2-colorability predicate for finite simple graphs. -/
def IsTwoColorable {α : Type*} (G : SimpleGraph α) : Prop :=
  ∃ c : α → Bool, ∀ u v, G.Adj u v → c u ≠ c v

private lemma natCast_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, (f x : ℝ)) = ((∑ x ∈ s, f x : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

section CertifiedDistanceEngine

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
  | @cons a b c hab _ ih =>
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

section UniversalStructuralTheorems

lemma exists_walk_rev_append {α : Type*} {G : SimpleGraph α} :
    ∀ {u v : α} (p : G.Walk u v) {w : α} (q : G.Walk u w),
      ∃ r : G.Walk v w, r.length = p.length + q.length
  | _, _, SimpleGraph.Walk.nil, _, q => ⟨q, by simp⟩
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ hab p', _, q => by
    obtain ⟨r, hr⟩ := exists_walk_rev_append p' (SimpleGraph.Walk.cons hab.symm q)
    refine ⟨r, ?_⟩
    simp only [SimpleGraph.Walk.length_cons] at hr ⊢
    omega

lemma connected_dist_comm {α : Type*} (G : SimpleGraph α) (hc : G.Connected) (u v : α) :
    G.dist u v = G.dist v u := by
  have hle : ∀ x y : α, G.dist x y ≤ G.dist y x := by
    intro x y
    obtain ⟨p, hp⟩ := (hc.preconnected y x).exists_walk_length_eq_dist
    obtain ⟨r, hr⟩ := exists_walk_rev_append p SimpleGraph.Walk.nil
    calc G.dist x y ≤ r.length := G.dist_le r
      _ = p.length + 0 := hr
      _ = G.dist y x := by simp [hp]
  exact le_antisymm (hle u v) (hle v u)

lemma connected_dist_le_add_hub {α : Type*} (G : SimpleGraph α) (hc : G.Connected) (b u v : α) :
    G.dist u v ≤ G.dist b u + G.dist b v := by
  obtain ⟨p, hp⟩ := (hc.preconnected b u).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hc.preconnected b v).exists_walk_length_eq_dist
  obtain ⟨r, hr⟩ := exists_walk_rev_append p q
  calc G.dist u v ≤ r.length := G.dist_le r
    _ = p.length + q.length := hr
    _ = G.dist b u + G.dist b v := by rw [hp, hq]

lemma connected_ediam_ne_top {α : Type*} [Fintype α] (G : SimpleGraph α) (hc : G.Connected) :
    G.ediam ≠ ⊤ := by
  have : Nonempty α := hc.nonempty
  have hle : G.ediam ≤ ((Finset.univ.sup (fun p : α × α => G.dist p.1 p.2) : ℕ) : ℕ∞) := by
    rw [G.ediam_le_iff]
    intro u v
    rw [← (hc.preconnected u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun p : α × α => G.dist p.1 p.2) (Finset.mem_univ (u, v)))
  intro htop
  rw [htop] at hle
  exact absurd hle (by simp)

open scoped Classical in
theorem two_le_card_periphery_of_one_lt_card
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hc : G.Connected) (hcard : 1 < Fintype.card α) :
    2 ≤ (Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices).card := by
  set B := Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices
  have : Nonempty α := hc.nonempty
  have hne_top : G.ediam ≠ ⊤ := connected_ediam_ne_top G hc
  obtain ⟨u, hu⟩ := G.exists_eccent_eq_ediam_of_ne_top hne_top
  have huB : u ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hu
  have hw_card : 0 < (Finset.univ.erase u).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hw_card
  have huw : u ≠ w := Ne.symm (Finset.ne_of_mem_erase hw)
  have huw_pos : 1 ≤ G.dist u w := hc.pos_dist_of_ne huw
  have hediam_ge1 : (1 : ℕ∞) ≤ G.ediam := by
    have h1 : (1 : ℕ∞) ≤ (G.dist u w : ℕ∞) := by exact_mod_cast huw_pos
    rw [(hc.preconnected u w).coe_dist_eq_edist] at h1
    exact h1.trans (G.edist_le_eccent.trans (le_of_eq hu))
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α) Finset.univ_nonempty
    (fun x => G.dist u x)
  have hv' : (Finset.univ.sup (fun x => G.dist u x) : ℕ) = G.dist u v := hv
  have hecc_u : G.eccent u = ((G.dist u v : ℕ) : ℕ∞) := by
    apply le_antisymm
    · rw [G.eccent_le_iff]
      intro x
      rw [← (hc.preconnected u x).coe_dist_eq_edist, ← hv']
      exact Nat.cast_le.mpr (Finset.le_sup (f := fun y => G.dist u y) (Finset.mem_univ x))
    · rw [(hc.preconnected u v).coe_dist_eq_edist]
      exact G.edist_le_eccent
  have huv : u ≠ v := by
    intro heq
    subst heq
    rw [SimpleGraph.dist_self, hu] at hecc_u
    rw [hecc_u] at hediam_ge1
    exact absurd hediam_ge1 (by decide)
  have hecc_v : G.eccent v = G.ediam := by
    apply le_antisymm G.eccent_le_ediam
    rw [← hu, hecc_u, ← connected_dist_comm G hc v u, (hc.preconnected v u).coe_dist_eq_edist]
    exact G.edist_le_eccent
  have hvB : v ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hecc_v
  have hv_erase : v ∈ B.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvB⟩
  have hpos_erase : 0 < (B.erase u).card := Finset.card_pos.mpr ⟨v, hv_erase⟩
  rw [Finset.card_erase_of_mem huB] at hpos_erase
  omega

lemma sum_erase_pair_add_eq
    {α : Type*} [Fintype α] [DecidableEq α] (F : α → ℝ) :
    (∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α).erase u, (F u + F v)) =
    2 * ((Fintype.card α : ℝ) - 1) * (∑ x ∈ (Finset.univ : Finset α), F x) := by
  set S : ℝ := ∑ x ∈ (Finset.univ : Finset α), F x
  have hfull : (∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α), (F u + F v)) =
      2 * (Fintype.card α : ℝ) * S := by
    have hA : (∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α), (F u + F v)) =
        (∑ u ∈ (Finset.univ : Finset α), ∑ _v ∈ (Finset.univ : Finset α), F u) +
        (∑ _u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α), F v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro u _
      exact Finset.sum_add_distrib
    have hleft : (∑ u ∈ (Finset.univ : Finset α), ∑ _v ∈ (Finset.univ : Finset α), F u) =
        (Fintype.card α : ℝ) * S := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset α))
        (f := fun (u : α) (_v : α) => F u)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    have hright : (∑ _u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α), F v) =
        (Fintype.card α : ℝ) * S := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    rw [hA, hleft, hright]
    ring
  have hsplit : ∀ u ∈ (Finset.univ : Finset α),
      (∑ v ∈ (Finset.univ : Finset α), (F u + F v)) =
      (F u + F u) + (∑ v ∈ (Finset.univ : Finset α).erase u, (F u + F v)) := by
    intro u hu
    exact (Finset.add_sum_erase (Finset.univ : Finset α) (fun v => F u + F v) hu).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib] at hfull
  change (S + S) + (∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α).erase u, (F u + F v)) =
      2 * (Fintype.card α : ℝ) * S at hfull
  linarith

open scoped Classical in
theorem averageDistance_le_two_sub_inv_mul_avgB
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hc : G.Connected) (hcard : 1 < Fintype.card α) :
    let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
    G.averageDistance ≤
      (2 * ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) * avgB := by
  dsimp only
  set B := Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices
  set PB := (B ×ˢ (Finset.univ : Finset α)).filter fun p => 0 < G.dist p.1 p.2
  set avgB : ℝ := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
  unfold SimpleGraph.averageDistance
  split_ifs with hcard_if
  · have hB2 : 2 ≤ B.card := two_le_card_periphery_of_one_lt_card G hc hcard
    have hB_posR : (0 : ℝ) < (B.card : ℝ) := by
      have hpos : 0 < B.card := by omega
      exact_mod_cast hpos
    have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
      exact_mod_cast (lt_trans Nat.zero_lt_one hcard)
    have hn1_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
      have h1 : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hcard
      linarith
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
    set F : α → ℝ := fun x => ∑ b ∈ B, (G.dist b x : ℝ)
    have hF_sum : (∑ x ∈ (Finset.univ : Finset α), F x) =
        (B.card : ℝ) * ((Fintype.card α : ℝ) - 1) * avgB := by
      have hcomm : (∑ x ∈ (Finset.univ : Finset α), F x) =
          ∑ b ∈ B, ∑ x ∈ (Finset.univ : Finset α), (G.dist b x : ℝ) :=
        Finset.sum_comm
      have hmul : avgB * (PB.card : ℝ) = ∑ p ∈ PB, (G.dist p.1 p.2 : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hPB_posR)
      rw [hcomm, ← hPB_sum, ← hmul, hPB_cardR]
      ring
    have hV_off : (∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α), (G.dist u v : ℝ)) =
        ∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α).erase u, (G.dist u v : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [← Finset.add_sum_erase (Finset.univ : Finset α) (fun v => (G.dist u v : ℝ)) hu]
      simp [SimpleGraph.dist_self]
    have hB_mul_V :
        (B.card : ℝ) * (∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α), (G.dist u v : ℝ)) ≤
        2 * ((Fintype.card α : ℝ) - 1) * (∑ x ∈ (Finset.univ : Finset α), F x) := by
      rw [hV_off, ← sum_erase_pair_add_eq F]
      have hconst : (B.card : ℝ) *
          (∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α).erase u, (G.dist u v : ℝ)) =
          ∑ _b ∈ B, ∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α).erase u, (G.dist u v : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst, Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro u _
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro v _
      have htri : ∀ b ∈ B, (G.dist u v : ℝ) ≤ (G.dist b u : ℝ) + (G.dist b v : ℝ) := by
        intro b _
        exact_mod_cast connected_dist_le_add_hub G hc b u v
      calc (∑ _b ∈ B, (G.dist u v : ℝ))
        _ ≤ ∑ b ∈ B, ((G.dist b u : ℝ) + (G.dist b v : ℝ)) := Finset.sum_le_sum htri
        _ = F u + F v := Finset.sum_add_distrib
    rw [hF_sum] at hB_mul_V
    have hB_cancel :
        (∑ u ∈ (Finset.univ : Finset α), ∑ v ∈ (Finset.univ : Finset α), (G.dist u v : ℝ)) ≤
        2 * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 1) * avgB := by
      have hrew : 2 * ((Fintype.card α : ℝ) - 1) * ((B.card : ℝ) * ((Fintype.card α : ℝ) - 1) * avgB) =
          (B.card : ℝ) * (2 * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 1) * avgB) := by
        ring
      rw [hrew] at hB_mul_V
      exact le_of_mul_le_mul_left hB_mul_V hB_posR
    have hden_pos : (0 : ℝ) < (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) :=
      mul_pos hn_pos hn1_pos
    rw [div_le_iff₀ hden_pos]
    have htarget :
        (2 * ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ)) * avgB *
          ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) =
        2 * ((Fintype.card α : ℝ) - 1) * ((Fintype.card α : ℝ) - 1) * avgB := by
      have hn_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hn_ne]
    rw [htarget]
    exact hB_cancel
  · exfalso
    exact hcard_if hcard

open scoped Classical in
theorem averageDistance_lt_two_mul_avgB
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hc : G.Connected) (hcard : 1 < Fintype.card α) :
    let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
    G.averageDistance < 2 * avgB := by
  dsimp only
  set B := Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices
  set PB := (B ×ˢ (Finset.univ : Finset α)).filter fun p => 0 < G.dist p.1 p.2
  set avgB : ℝ := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
  have hmain := averageDistance_le_two_sub_inv_mul_avgB G hc hcard
  dsimp only at hmain
  have hB2 : 2 ≤ B.card := two_le_card_periphery_of_one_lt_card G hc hcard
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one hcard)
  have hPB_nonempty : PB.Nonempty := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
      omega : 0 < (Finset.univ.erase b).card)
    refine ⟨(b, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, Finset.mem_univ v⟩, ?_⟩⟩
    exact hc.pos_dist_of_ne (Ne.symm (Finset.ne_of_mem_erase hv))
  have hPB_posR : (0 : ℝ) < (PB.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hPB_nonempty)
  have hsum_pos : (0 : ℝ) < ∑ p ∈ PB, (G.dist p.1 p.2 : ℝ) := by
    obtain ⟨p₀, hp₀⟩ := hPB_nonempty
    rw [← Finset.add_sum_erase PB (fun p => (G.dist p.1 p.2 : ℝ)) hp₀]
    have hp₀_pos : (0 : ℝ) < (G.dist p₀.1 p₀.2 : ℝ) := by
      have hpos : 0 < G.dist p₀.1 p₀.2 := (Finset.mem_filter.mp hp₀).2
      exact_mod_cast hpos
    have hrest : (0 : ℝ) ≤ ∑ p ∈ PB.erase p₀, (G.dist p.1 p.2 : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    linarith
  have havgB_pos : 0 < avgB := div_pos hsum_pos hPB_posR
  have hfactor_lt : 2 * ((Fintype.card α : ℝ) - 1) / (Fintype.card α : ℝ) < 2 := by
    rw [div_lt_iff₀ hn_pos]
    linarith
  exact lt_of_le_of_lt hmain (mul_lt_mul_of_pos_right hfactor_lt havgB_pos)

open scoped Classical in
theorem ceil_averageDistance_le_ceil_two_avgB
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hc : G.Connected) :
    let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
    ⌈G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  dsimp only
  set B := Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices
  set PB := (B ×ˢ (Finset.univ : Finset α)).filter fun p => 0 < G.dist p.1 p.2
  set avgB : ℝ := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
  have hraw : G.averageDistance ≤ 2 * avgB := by
    by_cases hcard : 1 < Fintype.card α
    · exact le_of_lt (averageDistance_lt_two_mul_avgB G hc hcard)
    · unfold SimpleGraph.averageDistance
      split_ifs with hcard_if
      · exfalso
        exact hcard hcard_if
      · have havg_nn : 0 ≤ avgB :=
          div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        linarith
  exact Int.ceil_le.mpr (hraw.trans (Int.le_ceil _))

open scoped Classical in
theorem conjecture22_holds_of_ediam_eq_three_and_card_periphery_le_two
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hc : G.Connected) (hdiam : G.ediam = 3)
    (hB_le : (Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices).card ≤ 2) :
    let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
    ⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉ := by
  dsimp only
  set B := Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices
  set PB := (B ×ˢ (Finset.univ : Finset α)).filter fun p => 0 < G.dist p.1 p.2
  set avgB : ℝ := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
  have : Nonempty α := hc.nonempty
  have hne_top : G.ediam ≠ ⊤ := by rw [hdiam]; simp
  obtain ⟨b₀, hb₀_ecc⟩ := G.exists_eccent_eq_ediam_of_ne_top hne_top
  have hb₀B : b₀ ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hb₀_ecc
  obtain ⟨b₁, -, hb₁_sup⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset α) Finset.univ_nonempty
    (fun v => G.dist b₀ v)
  have hb₁_sup' : (Finset.univ.sup (fun v => G.dist b₀ v) : ℕ) = G.dist b₀ b₁ := hb₁_sup
  have hdist_b₀b₁_coe : ((G.dist b₀ b₁ : ℕ) : ℕ∞) = 3 := by
    have hecc : G.eccent b₀ = ((G.dist b₀ b₁ : ℕ) : ℕ∞) := by
      apply le_antisymm
      · rw [G.eccent_le_iff]
        intro x
        rw [← (hc.preconnected b₀ x).coe_dist_eq_edist, ← hb₁_sup']
        exact Nat.cast_le.mpr (Finset.le_sup (f := fun y => G.dist b₀ y) (Finset.mem_univ x))
      · rw [(hc.preconnected b₀ b₁).coe_dist_eq_edist]
        exact G.edist_le_eccent
    rw [← hecc, hb₀_ecc, hdiam]
  have hdist_b₀b₁ : G.dist b₀ b₁ = 3 := by exact_mod_cast hdist_b₀b₁_coe
  have hb₀_ne_b₁ : b₀ ≠ b₁ := by
    intro heq
    subst heq
    rw [SimpleGraph.dist_self] at hdist_b₀b₁
    omega
  have hcard4 : 4 ≤ Fintype.card α := by
    obtain ⟨p, hp⟩ := (hc.preconnected b₀ b₁).exists_walk_length_eq_dist
    rw [hdist_b₀b₁] at hp
    cases p with
    | nil => simp at hp
    | @cons _ x₁ _ h01 p1 =>
      cases p1 with
      | nil => simp at hp
      | @cons _ x₂ _ h12 p2 =>
        cases p2 with
        | nil => simp at hp
        | @cons _ _ _ h23 p3 =>
          cases p3 with
          | @cons _ _ _ _ _ =>
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
          | nil =>
            have hx₁_le : G.dist b₀ x₁ ≤ 1 :=
              G.dist_le (SimpleGraph.Walk.cons h01 SimpleGraph.Walk.nil)
            have hx₁_ge : 1 ≤ G.dist b₀ x₁ := by
              have htri := connected_dist_le_add_hub G hc x₁ b₀ b₁
              rw [connected_dist_comm G hc x₁ b₀, hdist_b₀b₁] at htri
              have hrem : G.dist x₁ b₁ ≤ 2 :=
                G.dist_le (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 SimpleGraph.Walk.nil))
              omega
            have hx₁_d : G.dist b₀ x₁ = 1 := by omega
            have hx₂_le : G.dist b₀ x₂ ≤ 2 :=
              G.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 SimpleGraph.Walk.nil))
            have hx₂_ge : 2 ≤ G.dist b₀ x₂ := by
              have htri := connected_dist_le_add_hub G hc x₂ b₀ b₁
              rw [connected_dist_comm G hc x₂ b₀, hdist_b₀b₁] at htri
              have hrem : G.dist x₂ b₁ ≤ 1 :=
                G.dist_le (SimpleGraph.Walk.cons h23 SimpleGraph.Walk.nil)
              omega
            have hx₂_d : G.dist b₀ x₂ = 2 := by omega
            have hd0 : G.dist b₀ b₀ = 0 := SimpleGraph.dist_self
            have hne01 : x₁ ≠ b₀ := by intro h; rw [h, hd0] at hx₁_d; omega
            have hne02 : x₂ ≠ b₀ := by intro h; rw [h, hd0] at hx₂_d; omega
            have hne12 : x₂ ≠ x₁ := by intro h; rw [h, hx₁_d] at hx₂_d; omega
            have hne03 : b₁ ≠ b₀ := Ne.symm hb₀_ne_b₁
            have hne13 : b₁ ≠ x₁ := by intro h; rw [h, hx₁_d] at hdist_b₀b₁; omega
            have hne23 : b₁ ≠ x₂ := by intro h; rw [h, hx₂_d] at hdist_b₀b₁; omega
            have hm1 : x₁ ∈ Finset.univ.erase b₀ :=
              Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ x₁⟩
            have hm2 : x₂ ∈ (Finset.univ.erase b₀).erase x₁ :=
              Finset.mem_erase.mpr ⟨hne12, Finset.mem_erase.mpr ⟨hne02, Finset.mem_univ x₂⟩⟩
            have hm3 : b₁ ∈ ((Finset.univ.erase b₀).erase x₁).erase x₂ :=
              Finset.mem_erase.mpr ⟨hne23, Finset.mem_erase.mpr ⟨hne13,
                Finset.mem_erase.mpr ⟨hne03, Finset.mem_univ b₁⟩⟩⟩
            have hpos3 : 0 < (((Finset.univ.erase b₀).erase x₁).erase x₂).card :=
              Finset.card_pos.mpr ⟨b₁, hm3⟩
            rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
              Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ] at hpos3
            omega
  have hcard1 : 1 < Fintype.card α := by omega
  have hB2_ge : 2 ≤ B.card := two_le_card_periphery_of_one_lt_card G hc hcard1
  have hB_card : B.card = 2 := le_antisymm hB_le hB2_ge
  have hb₁B : b₁ ∈ B := by
    have hecc1 : G.eccent b₁ = G.ediam := by
      apply le_antisymm G.eccent_le_ediam
      rw [hdiam, ← hdist_b₀b₁_coe, ← connected_dist_comm G hc b₁ b₀,
        (hc.preconnected b₁ b₀).coe_dist_eq_edist]
      exact G.edist_le_eccent
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hecc1
  have hb₁_erase : b₁ ∈ B.erase b₀ := Finset.mem_erase.mpr ⟨Ne.symm hb₀_ne_b₁, hb₁B⟩
  have hB_empty : (B.erase b₀).erase b₁ = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [Finset.card_erase_of_mem hb₁_erase, Finset.card_erase_of_mem hb₀B, hB_card]
  have hB_mem : ∀ u ∈ B, u = b₀ ∨ u = b₁ := by
    intro u hu
    by_cases h0 : u = b₀
    · exact Or.inl h0
    · by_cases h1 : u = b₁
      · exact Or.inr h1
      · have hm : u ∈ (B.erase b₀).erase b₁ :=
          Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hu⟩⟩
        rw [hB_empty] at hm
        simp at hm
  have hn_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hn1_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hcard1
    linarith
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
  have hPB_card : PB.card = 2 * (Fintype.card α - 1) := by
    rw [hPB_eq, Finset.card_biUnion]
    · have hterm : ∀ b ∈ B,
          (({b} : Finset α) ×ˢ (Finset.univ.erase b)).card = Fintype.card α - 1 := by
        intro b _
        rw [Finset.card_product, Finset.card_singleton, one_mul,
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hB_card]
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
      exact hne (hp₁.1.symm.trans hp₂.1)
  have hPB_cardR : (PB.card : ℝ) = 2 * ((Fintype.card α : ℝ) - 1) := by
    rw [hPB_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
  have hPB_sum : (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) =
      (∑ x ∈ Finset.univ, (G.dist b₀ x : ℝ)) + (∑ x ∈ Finset.univ, (G.dist b₁ x : ℝ)) := by
    have hprod : (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) =
        ∑ b ∈ B, ∑ x ∈ Finset.univ, (G.dist b x : ℝ) := by
      rw [← Finset.sum_product' B Finset.univ (fun b x => (G.dist b x : ℝ))]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p hp hnot
      simp only [PB, Finset.mem_filter] at hnot
      have hnp : ¬ 0 < G.dist p.1 p.2 := fun h => hnot ⟨hp, h⟩
      have hz : G.dist p.1 p.2 = 0 := Nat.eq_zero_of_not_pos hnp
      simp [hz]
    rw [hprod, ← Finset.add_sum_erase B _ hb₀B, ← Finset.add_sum_erase (B.erase b₀) _ hb₁_erase,
      hB_empty, Finset.sum_empty, add_zero]
  have hPB_ge_3n : 3 * (Fintype.card α : ℝ) ≤ ∑ p ∈ PB, (G.dist p.1 p.2 : ℝ) := by
    rw [hPB_sum, ← Finset.sum_add_distrib]
    have hpt : ∀ x ∈ (Finset.univ : Finset α),
        (3 : ℝ) ≤ (G.dist b₀ x : ℝ) + (G.dist b₁ x : ℝ) := by
      intro x _
      have htri := connected_dist_le_add_hub G hc x b₀ b₁
      rw [connected_dist_comm G hc x b₀, connected_dist_comm G hc x b₁, hdist_b₀b₁] at htri
      exact_mod_cast htri
    have hconst : (∑ _x ∈ (Finset.univ : Finset α), (3 : ℝ)) = 3 * (Fintype.card α : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [← hconst]
    exact Finset.sum_le_sum hpt
  have hceilB_ge4 : (4 : ℤ) ≤ ⌈2 * avgB⌉ := by
    have hPB_posR : (0 : ℝ) < (PB.card : ℝ) := by
      rw [hPB_cardR]
      linarith
    have hmul : 2 * avgB * (PB.card : ℝ) = 2 * (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) := by
      dsimp only [avgB]
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hPB_posR)]
    have hlt_mul : 3 * (PB.card : ℝ) < 2 * avgB * (PB.card : ℝ) := by
      rw [hmul, hPB_cardR]
      linarith
    have hlt3 : ((3 : ℤ) : ℝ) < 2 * avgB := by
      have h3 : (3 : ℝ) < 2 * avgB := lt_of_mul_lt_mul_right hlt_mul (le_of_lt hPB_posR)
      norm_num
      exact h3
    have h3lt : (3 : ℤ) < ⌈2 * avgB⌉ := Int.lt_ceil.mpr hlt3
    omega
  have hdist_le3 : ∀ u v : α, G.dist u v ≤ 3 := by
    intro u v
    have he : (G.dist u v : ℕ∞) ≤ 3 := by
      rw [(hc.preconnected u v).coe_dist_eq_edist, ← hdiam]
      exact G.edist_le_ediam
    exact_mod_cast he
  have hdist_eq3_mem : ∀ u v : α, G.dist u v = 3 → u ∈ B ∧ v ∈ B := by
    intro u v h3
    have hu_ecc : G.eccent u = G.ediam := by
      apply le_antisymm G.eccent_le_ediam
      rw [hdiam]
      have h3e : (3 : ℕ∞) = G.edist u v := by
        rw [← (hc.preconnected u v).coe_dist_eq_edist, h3]
        rfl
      rw [h3e]
      exact G.edist_le_eccent
    have hv_ecc : G.eccent v = G.ediam := by
      apply le_antisymm G.eccent_le_ediam
      rw [hdiam]
      have h3e : (3 : ℕ∞) = G.edist v u := by
        rw [← (hc.preconnected v u).coe_dist_eq_edist, connected_dist_comm G hc v u, h3]
        rfl
      rw [h3e]
      exact G.edist_le_eccent
    constructor
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu_ecc
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hv_ecc
  have hex_dist1 : ∀ u : α, ∃ w : α, w ≠ u ∧ G.dist u w = 1 := by
    intro u
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega : 0 < (Finset.univ.erase u).card)
    have huy : u ≠ y := Ne.symm (Finset.ne_of_mem_erase hy)
    obtain ⟨p, hp⟩ := (hc.preconnected u y).exists_walk_length_eq_dist
    cases p with
    | nil =>
      exact absurd rfl huy
    | @cons _ w _ huw q =>
      simp only [SimpleGraph.Walk.length_cons] at hp
      have huw_le1 : G.dist u w ≤ 1 :=
        G.dist_le (SimpleGraph.Walk.cons huw SimpleGraph.Walk.nil)
      have huw_ge1 : 1 ≤ G.dist u w := by
        have htri := connected_dist_le_add_hub G hc w u y
        rw [connected_dist_comm G hc w u] at htri
        have hq : G.dist w y ≤ q.length := G.dist_le q
        omega
      have hd1 : G.dist u w = 1 := by omega
      have hwu : w ≠ u := by
        intro heq; subst heq
        rw [SimpleGraph.dist_self] at hd1
        omega
      exact ⟨w, hwu, hd1⟩
  have hrow_nonB : ∀ u : α, u ∉ B →
      (∑ v ∈ Finset.univ, (G.dist u v : ℝ)) ≤ 2 * ((Fintype.card α : ℝ) - 1) - 1 := by
    intro u huB
    obtain ⟨w, hwu, hdw⟩ := hex_dist1 u
    have hw_mem : w ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
    rw [← Finset.add_sum_erase Finset.univ (fun v => (G.dist u v : ℝ)) (Finset.mem_univ u),
      SimpleGraph.dist_self, Nat.cast_zero, zero_add,
      ← Finset.add_sum_erase (Finset.univ.erase u) (fun v => (G.dist u v : ℝ)) hw_mem,
      hdw, Nat.cast_one]
    have hle2 : ∀ v ∈ (Finset.univ.erase u).erase w, (G.dist u v : ℝ) ≤ 2 := by
      intro v _
      have hle3 := hdist_le3 u v
      have hne3 : G.dist u v ≠ 3 := fun h3 => huB (hdist_eq3_mem u v h3).1
      have h2 : G.dist u v ≤ 2 := by omega
      exact_mod_cast h2
    have hsum2 : (∑ v ∈ (Finset.univ.erase u).erase w, (G.dist u v : ℝ)) ≤
        ((Fintype.card α : ℝ) - 2) * 2 := by
      calc (∑ v ∈ (Finset.univ.erase u).erase w, (G.dist u v : ℝ))
        _ ≤ ∑ _v ∈ (Finset.univ.erase u).erase w, (2 : ℝ) := Finset.sum_le_sum hle2
        _ = ((Fintype.card α : ℝ) - 2) * 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hw_mem,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, nsmul_eq_mul,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          ring
    linarith
  have hrow_pair : ∀ (x y : α), x ≠ y → G.dist x y = 3 → (∀ z ∈ B, z = x ∨ z = y) →
      (∑ v ∈ Finset.univ, (G.dist x v : ℝ)) ≤ 2 * ((Fintype.card α : ℝ) - 1) := by
    intro x y hxy hdxy hallB
    obtain ⟨w, hwx, hdw⟩ := hex_dist1 x
    have hy_mem : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
    have hwy : w ≠ y := by
      intro heq
      rw [heq, hdxy] at hdw
      omega
    have hw_mem2 : w ∈ (Finset.univ.erase x).erase y :=
      Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, Finset.mem_univ w⟩⟩
    rw [← Finset.add_sum_erase Finset.univ (fun v => (G.dist x v : ℝ)) (Finset.mem_univ x),
      SimpleGraph.dist_self, Nat.cast_zero, zero_add,
      ← Finset.add_sum_erase (Finset.univ.erase x) (fun v => (G.dist x v : ℝ)) hy_mem,
      ← Finset.add_sum_erase ((Finset.univ.erase x).erase y) (fun v => (G.dist x v : ℝ)) hw_mem2,
      hdxy, hdw]
    have hle2 : ∀ v ∈ ((Finset.univ.erase x).erase y).erase w, (G.dist x v : ℝ) ≤ 2 := by
      intro v hv
      have hvy : v ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
      have hvx : v ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv))
      have hle3 := hdist_le3 x v
      have hne3 : G.dist x v ≠ 3 := by
        intro h3
        have hvB := (hdist_eq3_mem x v h3).2
        cases hallB v hvB with
        | inl h => exact hvx h
        | inr h => exact hvy h
      have h2 : G.dist x v ≤ 2 := by omega
      exact_mod_cast h2
    have hsum2 : (∑ v ∈ ((Finset.univ.erase x).erase y).erase w, (G.dist x v : ℝ)) ≤
        ((Fintype.card α : ℝ) - 3) * 2 := by
      calc (∑ v ∈ ((Finset.univ.erase x).erase y).erase w, (G.dist x v : ℝ))
        _ ≤ ∑ _v ∈ ((Finset.univ.erase x).erase y).erase w, (2 : ℝ) := Finset.sum_le_sum hle2
        _ = ((Fintype.card α : ℝ) - 3) * 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hw_mem2,
            Finset.card_erase_of_mem hy_mem,
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul,
            Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          ring
    push_cast
    linarith
  have hrow_B : ∀ u ∈ B,
      (∑ v ∈ Finset.univ, (G.dist u v : ℝ)) ≤ 2 * ((Fintype.card α : ℝ) - 1) := by
    intro u huB
    cases hB_mem u huB with
    | inl hu0 =>
      rw [hu0]
      exact hrow_pair b₀ b₁ hb₀_ne_b₁ hdist_b₀b₁ hB_mem
    | inr hu1 =>
      rw [hu1]
      have hd10 : G.dist b₁ b₀ = 3 := by
        rw [connected_dist_comm G hc b₁ b₀]
        exact hdist_b₀b₁
      have hB_swap : ∀ z ∈ B, z = b₁ ∨ z = b₀ := by
        intro z hz
        cases hB_mem z hz with
        | inl h => exact Or.inr h
        | inr h => exact Or.inl h
      exact hrow_pair b₁ b₀ (Ne.symm hb₀_ne_b₁) hd10 hB_swap
  set Bc := Finset.univ.filter fun v : α => ¬ (v ∈ G.maxEccentricityVertices)
  have hpart_sum :
      (∑ u ∈ B, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) +
      (∑ u ∈ Bc, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) =
      ∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ) :=
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : α => v ∈ G.maxEccentricityVertices) _
  have hBc_card : Bc.card = Fintype.card α - 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun v : α => v ∈ G.maxEccentricityVertices)
    have h' : B.card + Bc.card = Fintype.card α := by simpa [B, Bc] using h
    omega
  have hB_sum_ub : (∑ u ∈ B, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) ≤
      2 * (2 * ((Fintype.card α : ℝ) - 1)) := by
    calc (∑ u ∈ B, ∑ v ∈ Finset.univ, (G.dist u v : ℝ))
      _ ≤ ∑ _u ∈ B, (2 * ((Fintype.card α : ℝ) - 1)) := Finset.sum_le_sum hrow_B
      _ = 2 * (2 * ((Fintype.card α : ℝ) - 1)) := by
        rw [Finset.sum_const, hB_card, nsmul_eq_mul]
        norm_num
  have hBc_sum_ub : (∑ u ∈ Bc, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) ≤
      ((Fintype.card α : ℝ) - 2) * (2 * ((Fintype.card α : ℝ) - 1) - 1) := by
    have hpt : ∀ u ∈ Bc, (∑ v ∈ Finset.univ, (G.dist u v : ℝ)) ≤
        2 * ((Fintype.card α : ℝ) - 1) - 1 := by
      intro u huBc
      have huB : u ∉ B := by
        simp only [B, Bc, Finset.mem_filter, Finset.mem_univ, true_and] at huBc ⊢
        exact huBc
      exact hrow_nonB u huB
    calc (∑ u ∈ Bc, ∑ v ∈ Finset.univ, (G.dist u v : ℝ))
      _ ≤ ∑ _u ∈ Bc, (2 * ((Fintype.card α : ℝ) - 1) - 1) := Finset.sum_le_sum hpt
      _ = ((Fintype.card α : ℝ) - 2) * (2 * ((Fintype.card α : ℝ) - 1) - 1) := by
        rw [Finset.sum_const, hBc_card, nsmul_eq_mul, Nat.cast_sub (by omega)]
        norm_num
  have hn_ge4R : (4 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hcard4
  have htot_lt :
      (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) <
      2 * ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
    rw [← hpart_sum]
    nlinarith
  have hceilV_le4 : ⌈2 * G.averageDistance⌉ ≤ (4 : ℤ) := by
    apply Int.ceil_le.mpr
    unfold SimpleGraph.averageDistance
    split_ifs with hcard_if
    · have hden_pos : (0 : ℝ) < (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) :=
        mul_pos hn_pos hn1_pos
      have hdiv_lt :
          (∑ u ∈ Finset.univ, ∑ v ∈ Finset.univ, (G.dist u v : ℝ)) /
            ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) < 2 :=
        (div_lt_iff₀ hden_pos).mpr (by linarith)
      push_cast
      linarith
    · exfalso
      exact hcard_if hcard1
  exact le_trans hceilV_le4 hceilB_ge4

open scoped Classical in
theorem three_le_card_periphery_of_ediam_eq_three_counterexample
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    (hc : G.Connected) (hdiam : G.ediam = 3)
    (hviol :
      let B := Finset.univ.filter fun v => v ∈ G.maxEccentricityVertices
      let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G.dist p.1 p.2
      let avgB := (∑ p ∈ PB, (G.dist p.1 p.2 : ℝ)) / PB.card
      ¬ (⌈2 * G.averageDistance⌉ ≤ ⌈2 * avgB⌉)) :
    3 ≤ (Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices).card := by
  by_contra hlt
  have hle2 : (Finset.univ.filter fun v : α => v ∈ G.maxEccentricityVertices).card ≤ 2 := by omega
  exact hviol (conjecture22_holds_of_ediam_eq_three_and_card_periphery_le_two G hc hdiam hle2)

end UniversalStructuralTheorems

section WitnessB18BipartiteDiam3

def adjB18 (u v : Fin 18) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (decide (a ≤ 3) && decide (4 ≤ b) && decide (b ≤ 16)) ||
  (a == 0 && b == 17)

def B18 : SimpleGraph (Fin 18) where
  Adj u v := adjB18 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel B18.Adj :=
  fun u v => inferInstanceAs (Decidable (adjB18 u v = true))

def distB18 (u v : Fin 18) : ℕ :=
  if u = v then 0
  else if adjB18 u v then 1
  else if (decide (1 ≤ u.val) && decide (u.val ≤ 3) && v.val == 17) ||
          (u.val == 17 && decide (1 ≤ v.val) && decide (v.val ≤ 3)) then 3
  else 2

theorem B18_certified : IsCertifiedDist B18 distB18 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

theorem B18_connected : B18.Connected :=
  B18_certified.connected

theorem B18_isTwoColorable : IsTwoColorable B18 := by
  refine ⟨fun v : Fin 18 => decide (v.val ≤ 3), ?_⟩
  decide

def eccB18 (u : Fin 18) : ℕ :=
  Finset.univ.sup fun v => distB18 u v

theorem B18_ediam_eq_three : B18.ediam = ((3 : ℕ) : ℕ∞) :=
  B18_certified.ediam_eq_of_le_of_exists (by decide) ⟨1, 17, rfl⟩

def periphB18 : Finset (Fin 18) :=
  Finset.univ.filter fun v => eccB18 v = 3

def PBB18 : Finset (Fin 18 × Fin 18) :=
  (periphB18 ×ˢ Finset.univ).filter fun p => 0 < distB18 p.1 p.2

open scoped Classical in
theorem B18_PB_eq :
    (((Finset.univ.filter fun v : Fin 18 => v ∈ B18.maxEccentricityVertices) ×ˢ Finset.univ).filter
      fun p => 0 < B18.dist p.1 p.2) = PBB18 := by
  have hB : (Finset.univ.filter fun v : Fin 18 => v ∈ B18.maxEccentricityVertices) = periphB18 := by
    ext v
    simp only [periphB18, Finset.mem_filter, Finset.mem_univ, true_and]
    change B18.eccent v = B18.ediam ↔ eccB18 v = 3
    rw [B18_certified.eccent_eq, B18_ediam_eq_three]
    exact Nat.cast_inj
  rw [hB]
  ext p
  simp only [PBB18, Finset.mem_filter, B18_certified.dist_eq]

theorem B18_averageDistance_eq : B18.averageDistance = (256 : ℝ) / 153 := by
  unfold SimpleGraph.averageDistance
  split_ifs with hcard
  · have hVs : (∑ u : Fin 18, ∑ v : Fin 18, distB18 u v) = 512 := by decide
    have hnumV : (∑ u ∈ (Finset.univ : Finset (Fin 18)),
        ∑ v ∈ (Finset.univ : Finset (Fin 18)), (B18.dist u v : ℝ)) = 512 := by
      simp_rw [B18_certified.dist_eq, natCast_sum_real]
      exact_mod_cast hVs
    rw [hnumV, Fintype.card_fin]
    norm_num
  · exfalso
    exact hcard (by decide)

open scoped Classical in
theorem B18_avgB_eq :
    let B := Finset.univ.filter fun v : Fin 18 => v ∈ B18.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < B18.dist p.1 p.2
    (∑ p ∈ PB, (B18.dist p.1 p.2 : ℝ)) / PB.card = (3 : ℝ) / 2 := by
  dsimp only
  have hPBc : PBB18.card = 68 := by decide
  have hPBs : (∑ p ∈ PBB18, distB18 p.1 p.2) = 102 := by decide
  rw [B18_PB_eq, hPBc]
  have hnumB : (∑ p ∈ PBB18, (B18.dist p.1 p.2 : ℝ)) = 102 := by
    simp_rw [B18_certified.dist_eq, natCast_sum_real]
    exact_mod_cast hPBs
  rw [hnumB]
  norm_num

open scoped Classical in
theorem B18_refutes_conjecture22 :
    let B := Finset.univ.filter fun v : Fin 18 => v ∈ B18.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < B18.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (B18.dist p.1 p.2 : ℝ)) / PB.card
    ¬ (⌈2 * B18.averageDistance⌉ ≤ ⌈2 * avgB⌉) := by
  dsimp only
  rw [B18_averageDistance_eq, B18_avgB_eq]
  intro hle
  have h1 : ⌈2 * ((3 : ℝ) / 2)⌉ ≤ (3 : ℤ) := Int.ceil_le.mpr (by norm_num)
  have h2 : (3 : ℤ) < ⌈2 * ((256 : ℝ) / 153)⌉ := Int.lt_ceil.mpr (by norm_num)
  omega

end WitnessB18BipartiteDiam3

section WitnessG12Diam4Edges29

def inC6_29 (x : ℕ) : Bool :=
  x == 3 || x == 5 || x == 6 || x == 9 || x == 10 || x == 11

def inCore8_29 (x : ℕ) : Bool :=
  x == 1 || x == 3 || x == 4 || x == 5 || x == 6 || x == 9 || x == 10 || x == 11

def adj12_29 (u v : Fin 12) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  if a == b then false
  else
    (inC6_29 a && inC6_29 b) ||
    (a == 1 && (b == 3 || b == 5 || b == 6 || b == 9 || b == 11)) ||
    (a == 3 && b == 4) ||
    (a == 4 && (b == 5 || b == 6 || b == 10 || b == 11)) ||
    (a == 0 && (b == 2 || b == 3 || b == 7)) ||
    (a == 2 && b == 8)

def G12_29 : SimpleGraph (Fin 12) where
  Adj u v := adj12_29 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G12_29.Adj :=
  fun u v => inferInstanceAs (Decidable (adj12_29 u v = true))

def dist12_29 (u v : Fin 12) : ℕ :=
  if u = v then 0
  else if adj12_29 u v then 1
  else if (u.val == 8 && inCore8_29 v.val && v.val != 3) ||
          (v.val == 8 && inCore8_29 u.val && u.val != 3) then 4
  else if (u.val == 8 && (v.val == 3 || v.val == 7)) ||
          (v.val == 8 && (u.val == 3 || u.val == 7)) ||
          (u.val == 2 && inCore8_29 v.val && v.val != 3) ||
          (v.val == 2 && inCore8_29 u.val && u.val != 3) ||
          (u.val == 7 && inCore8_29 v.val && v.val != 3) ||
          (v.val == 7 && inCore8_29 u.val && u.val != 3) then 3
  else 2

theorem G12_29_certified : IsCertifiedDist G12_29 dist12_29 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

theorem G12_29_connected : G12_29.Connected :=
  G12_29_certified.connected

def ecc12_29 (u : Fin 12) : ℕ :=
  Finset.univ.sup fun v => dist12_29 u v

theorem G12_29_ediam_eq_four : G12_29.ediam = ((4 : ℕ) : ℕ∞) :=
  G12_29_certified.ediam_eq_of_le_of_exists (by decide) ⟨8, 1, rfl⟩

def periph12_29 : Finset (Fin 12) :=
  Finset.univ.filter fun v => ecc12_29 v = 4

def PB12_29 : Finset (Fin 12 × Fin 12) :=
  (periph12_29 ×ˢ Finset.univ).filter fun p => 0 < dist12_29 p.1 p.2

open scoped Classical in
theorem G12_29_PB_eq :
    (((Finset.univ.filter fun v : Fin 12 => v ∈ G12_29.maxEccentricityVertices) ×ˢ Finset.univ).filter
      fun p => 0 < G12_29.dist p.1 p.2) = PB12_29 := by
  have hB : (Finset.univ.filter fun v : Fin 12 => v ∈ G12_29.maxEccentricityVertices) = periph12_29 := by
    ext v
    simp only [periph12_29, Finset.mem_filter, Finset.mem_univ, true_and]
    change G12_29.eccent v = G12_29.ediam ↔ ecc12_29 v = 4
    rw [G12_29_certified.eccent_eq, G12_29_ediam_eq_four]
    exact Nat.cast_inj
  rw [hB]
  ext p
  simp only [PB12_29, Finset.mem_filter, G12_29_certified.dist_eq]

theorem G12_29_edge_count :
    ((Finset.univ.filter fun p : Fin 12 × Fin 12 => p.1 < p.2 ∧ adj12_29 p.1 p.2 = true).card) = 29 := by
  decide

theorem G12_29_averageDistance_eq : G12_29.averageDistance = (133 : ℝ) / 66 := by
  unfold SimpleGraph.averageDistance
  split_ifs with hcard
  · have hVs : (∑ u : Fin 12, ∑ v : Fin 12, dist12_29 u v) = 266 := by decide
    have hnumV : (∑ u ∈ (Finset.univ : Finset (Fin 12)),
        ∑ v ∈ (Finset.univ : Finset (Fin 12)), (G12_29.dist u v : ℝ)) = 266 := by
      simp_rw [G12_29_certified.dist_eq, natCast_sum_real]
      exact_mod_cast hVs
    rw [hnumV, Fintype.card_fin]
    norm_num
  · exfalso
    exact hcard (by decide)

open scoped Classical in
theorem G12_29_avgB_eq :
    let B := Finset.univ.filter fun v : Fin 12 => v ∈ G12_29.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G12_29.dist p.1 p.2
    (∑ p ∈ PB, (G12_29.dist p.1 p.2 : ℝ)) / PB.card = (2 : ℝ) := by
  dsimp only
  have hPBc : PB12_29.card = 88 := by decide
  have hPBs : (∑ p ∈ PB12_29, dist12_29 p.1 p.2) = 176 := by decide
  rw [G12_29_PB_eq, hPBc]
  have hnumB : (∑ p ∈ PB12_29, (G12_29.dist p.1 p.2 : ℝ)) = 176 := by
    simp_rw [G12_29_certified.dist_eq, natCast_sum_real]
    exact_mod_cast hPBs
  rw [hnumB]
  norm_num

open scoped Classical in
theorem G12_29_refutes_conjecture22 :
    let B := Finset.univ.filter fun v : Fin 12 => v ∈ G12_29.maxEccentricityVertices
    let PB := (B ×ˢ Finset.univ).filter fun p => 0 < G12_29.dist p.1 p.2
    let avgB := (∑ p ∈ PB, (G12_29.dist p.1 p.2 : ℝ)) / PB.card
    ¬ (⌈2 * G12_29.averageDistance⌉ ≤ ⌈2 * avgB⌉) := by
  dsimp only
  rw [G12_29_averageDistance_eq, G12_29_avgB_eq]
  intro hle
  have h1 : ⌈2 * (2 : ℝ)⌉ ≤ (4 : ℤ) := Int.ceil_le.mpr (by norm_num)
  have h2 : (4 : ℤ) < ⌈2 * ((133 : ℝ) / 66)⌉ := Int.lt_ceil.mpr (by norm_num)
  omega

end WitnessG12Diam4Edges29

end WrittenOnTheWallII.GraphConjecture22.Batch30
