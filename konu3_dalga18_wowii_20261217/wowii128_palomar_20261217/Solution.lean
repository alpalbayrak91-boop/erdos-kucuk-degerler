module

/-
What this file proves (KANIT KURALI (b) — Scope and Hygiene Declaration):
1. (a) Upstream Target Refutation (`WrittenOnTheWallII.GraphConjecture128.conjecture128`):
   Exact refutation of Written on the Wall II Conjecture 128
   (`FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean`, blob SHA
   `7ce0aefd3ea5406a4d1929e38de4d337a6149f21`, commit `00fdbb38f765e295e3fed5d834dfa8746f3c17c2`),
   witnessed by the 6-vertex double star `DoubleStar 2` (`S_{2,2}`) with balanced bipartition
   `card(X) = 3 <= 3 = card(Xᶜ)`, `matchingNumber = 2`, `degreeSequence = [1, 1, 1, 1, 3, 3]`,
   `freq 1 = 4`, `Xᶜ.sup degree = 3`, and `min(min(4, 4), 3) = 3 > 2`.
2. (b) Infinite Double-Star Family `DoubleStar k` (`k >= 2`, `2k + 2` vertices) and Impossibility
   of Any Finite Multiplicative Repair:
   - `DoubleStar_connected`, `DoubleStar_bipartite_left`, `DoubleStar_bipartite_right`,
     and `DoubleStar_sides_balanced` (`card(X) = k + 1 = card(Xᶜ)`).
   - `DoubleStar_matchingNumber`: `(DoubleStar k).matchingNumber = 2` for every `k >= 1`.
   - `DoubleStar_freq_one` (`freq 1 = 2 * k`), `DoubleStar_sup_degree_compl` (`Xᶜ.sup degree = k + 1`),
     `DoubleStar_degreeSequence_getD` (`d.getD 0 0 = 1` and `d.getD 1 0 = 1`),
     `DoubleStar_rhs_eq` (`RHS = k + 1` for every `k >= 1`), and
     `DoubleStar_two_degreeSequence` (`degreeSequence (DoubleStar 2) = [1, 1, 1, 1, 3, 3]`).
   - `DoubleStar_additive_gap`: exact additive violation `RHS - matchingNumber = k - 1` (`k >= 2`),
     together with `unbounded_additive_violation_conjecture128` (exceeding any real bound `M`).
   - `DoubleStar_multiplicative_ratio`: exact ratio `RHS / matchingNumber = (k + 1) / 2` (`k >= 1`),
     together with `no_multiplicative_repair_conjecture128` proving that NO finite constant `C : ℝ`
     can repair Conjecture 128 into `RHS(G, X) <= C * G.matchingNumber`.
3. (c) Universal Small-Side Satisfaction Theorem and Exact Minimum Order `n_min = 6`:
   - `bipartite_matchingNumber_le_card_left`: `G.matchingNumber <= X.card` for every bipartite `(G, X)`.
   - `bipartite_sup_degree_compl_le_card_left` and `bipartite_rhs_le_card_left`:
     `RHS(G, X) <= Xᶜ.sup degree <= X.card` for every bipartite `(G, X)`.
   - `small_side_matchingNumber_eq_card`: for every connected bipartite `(G, X)` with `X.card <= 2`
     and `X.card <= Xᶜ.card`, the small side is completely saturated (`G.matchingNumber = X.card`).
   - `small_side_satisfies_conjecture128` and `small_side_one_or_two_satisfies_conjecture128`:
     for every connected bipartite `(G, X)` with `X.card <= 2` (and specifically `1 <= X.card <= 2`)
     and `X.card <= Xᶜ.card`, Conjecture 128 holds unconditionally.
   - `no_counterexample_card_le_five`: for every connected bipartite `(G, X)` on at most `5`
     vertices (`Fintype.card α <= 5`) with `X.card <= Xᶜ.card`, Conjecture 128 holds unconditionally,
     establishing `n_min = 6` (and `card(X)_min = 3`) as the exact minimum counterexample threshold.

What this file does NOT prove:
- It does not classify all non-isomorphic counterexamples for `n >= 6` or `X.card >= 3` beyond
  proving that `X.card <= 2` and `n <= 5` have zero counterexamples while `DoubleStar k` (`k >= 2`)
  gives an infinite counterexample family starting at `n = 6`, `X.card = 3`.
- Proof hygiene: `0 sorry`, `0 admit`, `0 native_decide`, `0 decide`, `0 custom axiom`.
- `#print axioms` on every theorem uses only `[propext, Classical.choice, Quot.sound]`.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

open scoped Classical in
/-- `matchingNumber G` is the size of a maximum matching of `G`. -/
noncomputable def matchingNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  let matchings := { M : Subgraph G | M.IsMatching }
  sSup (Set.image (fun M => (M.edgeSet.toFinset.card : ℝ)) matchings)

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture128

open SimpleGraph

/-- Natural-number right-hand side of WOWII Conjecture 128 for `(G, X)`:
`min(min(freq(d_0), freq(d_1)), sup_{v ∈ Xᶜ} deg(v))`. -/
noncomputable def wowii128RHS {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (X : Finset α) : ℕ :=
  let d := degreeSequence G
  let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
  min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v)

section MatchingFoundations

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
lemma card_add_card_compl_eq (X : Finset α) : X.card + Xᶜ.card = Fintype.card α := by
  have h1 : Finset.univ.filter (fun u : α => u ∈ X) = X := by
    ext u; simp
  have h2 : Finset.univ.filter (fun u : α => u ∉ X) = Xᶜ := by
    ext u; simp
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (fun u => u ∈ X)
  rw [h1, h2, Finset.card_univ] at hsum
  exact hsum

omit [DecidableEq α] [DecidableRel G.Adj] in
open scoped Classical in
lemma matchingSet_bddAbove :
    BddAbove (Set.image (fun M : Subgraph G => (M.edgeSet.toFinset.card : ℝ))
      { M : Subgraph G | M.IsMatching }) := by
  refine ⟨(Fintype.card (Sym2 α) : ℝ), ?_⟩
  rintro _ ⟨M, _, rfl⟩
  dsimp only
  exact Nat.cast_le.mpr M.edgeSet.toFinset.card_le_univ

open scoped Classical in
theorem matchingNumber_nonneg : (0 : ℝ) ≤ G.matchingNumber := by
  unfold SimpleGraph.matchingNumber
  have hbot : (⊥ : Subgraph G).IsMatching := fun _ hv => False.elim hv
  have h0 : ((⊥ : Subgraph G).edgeSet.toFinset.card : ℝ) = 0 := by simp
  rw [← h0]
  exact le_csSup (matchingSet_bddAbove G) ⟨⊥, hbot, rfl⟩

open scoped Classical in
lemma le_matchingNumber_of_isMatching (M : Subgraph G) (hM : M.IsMatching) :
    (M.edgeSet.toFinset.card : ℝ) ≤ G.matchingNumber := by
  unfold SimpleGraph.matchingNumber
  exact le_csSup (matchingSet_bddAbove G) ⟨M, hM, rfl⟩

omit [DecidableEq α] in
open scoped Classical in
lemma matchingNumber_le_of_forall (B : ℕ)
    (hB : ∀ M : Subgraph G, M.IsMatching → M.edgeSet.toFinset.card ≤ B) :
    G.matchingNumber ≤ (B : ℝ) := by
  unfold SimpleGraph.matchingNumber
  apply csSup_le
  · exact ⟨0, ⊥, fun _ hv => False.elim hv, by simp⟩
  · rintro _ ⟨M, hM, rfl⟩
    dsimp only
    exact Nat.cast_le.mpr (hB M hM)

omit [DecidableEq α] [DecidableRel G.Adj] in
open scoped Classical in
/-- Vertex-cover upper bound on matching size: if every edge of `G` meets `S`, then every
matching of `G` has at most `S.card` edges. -/
theorem matching_card_le_vertexCover {S : Finset α}
    (hcov : ∀ u v : α, G.Adj u v → u ∈ S ∨ v ∈ S)
    (M : Subgraph G) (hM : M.IsMatching) :
    M.edgeSet.toFinset.card ≤ S.card := by
  have hex_sym2 : ∀ e_val : Sym2 α, e_val ∈ M.edgeSet → ∃ x : α, x ∈ S ∧ x ∈ e_val := by
    refine Sym2.ind (fun u v huv => ?_)
    rw [Subgraph.mem_edgeSet] at huv
    rcases hcov u v (M.adj_sub huv) with hu | hv
    · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
    · exact ⟨v, hv, Sym2.mem_mk_right u v⟩
  have hex : ∀ e : M.edgeSet.toFinset, ∃ x : α, x ∈ S ∧ x ∈ e.1 :=
    fun e => hex_sym2 e.1 (Set.mem_toFinset.mp e.2)
  let f : M.edgeSet.toFinset → S := fun e =>
    ⟨Classical.choose (hex e), (Classical.choose_spec (hex e)).1⟩
  have hf : Function.Injective f := by
    intro e₁ e₂ hfeq
    have hx : Classical.choose (hex e₁) = Classical.choose (hex e₂) := congrArg Subtype.val hfeq
    set x := Classical.choose (hex e₁)
    have h1 : x ∈ e₁.1 := (Classical.choose_spec (hex e₁)).2
    have h2 : x ∈ e₂.1 := hx ▸ (Classical.choose_spec (hex e₂)).2
    obtain ⟨y₁, hy₁⟩ := Sym2.mem_iff_exists.mp h1
    obtain ⟨y₂, hy₂⟩ := Sym2.mem_iff_exists.mp h2
    have he₁ : e₁.1 ∈ M.edgeSet := Set.mem_toFinset.mp e₁.2
    have he₂ : e₂.1 ∈ M.edgeSet := Set.mem_toFinset.mp e₂.2
    rw [hy₁, Subgraph.mem_edgeSet] at he₁
    rw [hy₂, Subgraph.mem_edgeSet] at he₂
    have hy : y₁ = y₂ := hM.eq_of_adj_left he₁ he₂
    apply Subtype.ext
    rw [hy₁, hy₂, hy]
  have hcard := Fintype.card_le_of_injective f hf
  simpa using hcard

open scoped Classical in
/-- A single edge `G.Adj u v` witnesses `1 ≤ G.matchingNumber`. -/
theorem one_le_matchingNumber_of_adj {u v : α} (hadj : G.Adj u v) :
    (1 : ℝ) ≤ G.matchingNumber := by
  have huv : u ≠ v := G.ne_of_adj hadj
  let M : Subgraph G := {
    verts := {u, v}
    Adj := fun a b => (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    adj_sub := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hadj
      · exact hadj.symm
    edge_vert := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    symm := ⟨by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩⟩
  }
  have hM : M.IsMatching := by
    intro x hx
    simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨v, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro y (⟨_, rfl⟩ | ⟨hvu, _⟩)
      · rfl
      · exact absurd hvu huv
    · refine ⟨u, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rintro y (⟨hvu, _⟩ | ⟨_, rfl⟩)
      · exact absurd hvu.symm huv
      · rfl
  have he : s(u, v) ∈ M.edgeSet.toFinset := by
    rw [Set.mem_toFinset, Subgraph.mem_edgeSet]
    exact Or.inl ⟨rfl, rfl⟩
  have hcard : 1 ≤ M.edgeSet.toFinset.card := Finset.one_le_card.mpr ⟨s(u, v), he⟩
  have hle := le_matchingNumber_of_isMatching G M hM
  have h1 : (1 : ℝ) ≤ (M.edgeSet.toFinset.card : ℝ) := by exact_mod_cast hcard
  exact h1.trans hle

open scoped Classical in
/-- Two vertex-disjoint edges `G.Adj u₁ v₁` and `G.Adj u₂ v₂` witness `2 ≤ G.matchingNumber`. -/
theorem two_le_matchingNumber_of_disjoint_edges {u₁ v₁ u₂ v₂ : α}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂)
    (hu1u2 : u₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂) (hv1u2 : v₁ ≠ u₂) (hv1v2 : v₁ ≠ v₂) :
    (2 : ℝ) ≤ G.matchingNumber := by
  have hu1v1 : u₁ ≠ v₁ := G.ne_of_adj h1
  have hu2v2 : u₂ ≠ v₂ := G.ne_of_adj h2
  let M : Subgraph G := {
    verts := {u₁, v₁, u₂, v₂}
    Adj := fun a b =>
      (a = u₁ ∧ b = v₁) ∨ (a = v₁ ∧ b = u₁) ∨
      (a = u₂ ∧ b = v₂) ∨ (a = v₂ ∧ b = u₂)
    adj_sub := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h1
      · exact h1.symm
      · exact h2
      · exact h2.symm
    edge_vert := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    symm := ⟨by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  }
  have hM : M.IsMatching := by
    intro x hx
    simp only [M, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨v₁, Or.inl ⟨rfl, rfl⟩, ?_⟩
      rintro y (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · rfl
      · exact absurd h hu1v1
      · exact absurd h hu1u2
      · exact absurd h hu1v2
    · refine ⟨u₁, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
      rintro y (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · exact absurd h.symm hu1v1
      · rfl
      · exact absurd h hv1u2
      · exact absurd h hv1v2
    · refine ⟨v₂, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      rintro y (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩)
      · exact absurd h.symm hu1u2
      · exact absurd h.symm hv1u2
      · rfl
      · exact absurd h hu2v2
    · refine ⟨u₂, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      rintro y (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩)
      · exact absurd h.symm hu1v2
      · exact absurd h.symm hv1v2
      · exact absurd h.symm hu2v2
      · rfl
  have he1 : s(u₁, v₁) ∈ M.edgeSet.toFinset := by
    rw [Set.mem_toFinset, Subgraph.mem_edgeSet]
    exact Or.inl ⟨rfl, rfl⟩
  have he2 : s(u₂, v₂) ∈ M.edgeSet.toFinset := by
    rw [Set.mem_toFinset, Subgraph.mem_edgeSet]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hne : (s(u₁, v₁) : Sym2 α) ≠ s(u₂, v₂) := by
    intro heq
    have hmem : u₁ ∈ (s(u₂, v₂) : Sym2 α) := heq ▸ Sym2.mem_mk_left u₁ v₁
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact hu1u2 rfl
    · exact hu1v2 rfl
  have hsub : ({s(u₁, v₁), s(u₂, v₂)} : Finset (Sym2 α)) ⊆ M.edgeSet.toFinset := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact he1
    · exact he2
  have hcard : 2 ≤ M.edgeSet.toFinset.card := by
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    exact hc
  have hle := le_matchingNumber_of_isMatching G M hM
  have h2r : (2 : ℝ) ≤ (M.edgeSet.toFinset.card : ℝ) := by exact_mod_cast hcard
  exact h2r.trans hle

end MatchingFoundations

section UniversalSmallSideTheory

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- In any graph whose complement `Xᶜ` is independent, `X` is a vertex cover, so
`G.matchingNumber ≤ X.card`. -/
theorem bipartite_matchingNumber_le_card_left (X : Finset α)
    (hXc : ∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) :
    G.matchingNumber ≤ (X.card : ℝ) := by
  apply matchingNumber_le_of_forall G X.card
  intro M hM
  apply matching_card_le_vertexCover G _ M hM
  intro u v hadj
  by_contra hnot
  push Not at hnot
  exact hXc u hnot.1 v hnot.2 hadj

/-- In any graph whose complement `Xᶜ` is independent, every `v ∈ Xᶜ` has all its neighbors in `X`,
so `Xᶜ.sup (fun v => G.degree v) ≤ X.card`. -/
theorem bipartite_sup_degree_compl_le_card_left (X : Finset α)
    (hXc : ∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) :
    (Xᶜ.sup fun v => G.degree v) ≤ X.card := by
  apply Finset.sup_le
  intro v hv
  have hvnot : v ∉ X := Finset.mem_compl.mp hv
  have hsub : G.neighborFinset v ⊆ X := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_contra hwnot
    exact hXc v hvnot w hwnot hw
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card hsub

/-- For every `(G, X)` with `Xᶜ` independent, `wowii128RHS G X ≤ X.card`. -/
theorem bipartite_rhs_le_card_left (X : Finset α)
    (hXc : ∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) :
    wowii128RHS G X ≤ X.card := by
  unfold wowii128RHS
  exact (min_le_right _ _).trans (bipartite_sup_degree_compl_le_card_left G X hXc)

/-- Exact matching saturation for small sides (`X.card ≤ 2` and `X.card ≤ Xᶜ.card`) in any
connected bipartite graph `(G, X)`: `G.matchingNumber = X.card`. -/
theorem small_side_matchingNumber_eq_card (X : Finset α)
    (hconn : G.Connected)
    (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hXc : ∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v)
    (hcard_le_two : X.card ≤ 2)
    (hle : X.card ≤ Xᶜ.card) :
    G.matchingNumber = (X.card : ℝ) := by
  have hupper : G.matchingNumber ≤ (X.card : ℝ) := bipartite_matchingNumber_le_card_left G X hXc
  have hcases : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hnn : (0 : ℝ) ≤ G.matchingNumber := matchingNumber_nonneg G
    rw [h0] at hupper ⊢
    norm_num at hupper ⊢
    linarith
  · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
    have hx : x ∈ X := by rw [hx_eq]; exact Finset.mem_singleton_self x
    have hXc_pos : 0 < Xᶜ.card := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hXc_pos
    have hxy : x ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ hx)
    obtain ⟨w, hadj⟩ := (hconn.preconnected x y).nonempty_neighborSet_left hxy
    rw [SimpleGraph.mem_neighborSet] at hadj
    have hlow : (1 : ℝ) ≤ G.matchingNumber := one_le_matchingNumber_of_adj G hadj
    rw [h1] at hupper ⊢
    norm_num at hupper ⊢
    linarith
  · obtain ⟨x₁, x₂, hx12, hx_eq⟩ := Finset.card_eq_two.mp h2
    have hx₁ : x₁ ∈ X := by rw [hx_eq]; exact Finset.mem_insert_self x₁ {x₂}
    have hx₂ : x₂ ∈ X := by
      rw [hx_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x₂))
    have hXc_ge : 2 ≤ Xᶜ.card := by omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < Xᶜ.card by omega)
    have hx1y0 : x₁ ≠ y₀ := fun h => (Finset.mem_compl.mp hy₀) (h ▸ hx₁)
    have hx2y0 : x₂ ≠ y₀ := fun h => (Finset.mem_compl.mp hy₀) (h ▸ hx₂)
    obtain ⟨y₁, hy1adj⟩ := (hconn.preconnected x₁ y₀).nonempty_neighborSet_left hx1y0
    obtain ⟨y₂, hy2adj⟩ := (hconn.preconnected x₂ y₀).nonempty_neighborSet_left hx2y0
    rw [SimpleGraph.mem_neighborSet] at hy1adj hy2adj
    have hy₁not : y₁ ∉ X := fun h => hX x₁ hx₁ y₁ h hy1adj
    have hy₂not : y₂ ∉ X := fun h => hX x₂ hx₂ y₂ h hy2adj
    have hlow : (2 : ℝ) ≤ G.matchingNumber := by
      by_cases hy12 : y₁ ≠ y₂
      · exact two_le_matchingNumber_of_disjoint_edges G hy1adj hy2adj
          hx12 (fun h => hy₂not (h ▸ hx₁)) (fun h => hy₁not (h.symm ▸ hx₂)) hy12
      · push Not at hy12
        subst hy12
        have hy₁mem : y₁ ∈ Xᶜ := Finset.mem_compl.mpr hy₁not
        have herase_card : 0 < (Xᶜ.erase y₁).card := by
          have he := Finset.card_erase_add_one hy₁mem
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp herase_card
        have hzne : z ≠ y₁ := (Finset.mem_erase.mp hz).1
        have hznot : z ∉ X := Finset.mem_compl.mp (Finset.mem_erase.mp hz).2
        have hzx1 : z ≠ x₁ := fun h => hznot (h ▸ hx₁)
        obtain ⟨w, hwadj⟩ := (hconn.preconnected z x₁).nonempty_neighborSet_left hzx1
        rw [SimpleGraph.mem_neighborSet] at hwadj
        have hwX : w ∈ X := by
          by_contra hwnot
          exact hXc z hznot w hwnot hwadj
        rw [hx_eq, Finset.mem_insert, Finset.mem_singleton] at hwX
        rcases hwX with rfl | rfl
        · exact two_le_matchingNumber_of_disjoint_edges G hwadj.symm hy2adj
            hx12 (fun h => hy₁not (h ▸ hx₁)) (fun h => hznot (h.symm ▸ hx₂)) hzne
        · exact two_le_matchingNumber_of_disjoint_edges G hy1adj hwadj.symm
            hx12 (fun h => hznot (h ▸ hx₁)) (fun h => hy₁not (h.symm ▸ hx₂)) hzne.symm
    rw [h2] at hupper ⊢
    norm_num at hupper ⊢
    linarith

/-- Universal Small-Side Satisfaction Theorem (`X.card ≤ 2`):
Every connected bipartite graph `(G, X)` with `X.card ≤ 2` and `X.card ≤ Xᶜ.card` satisfies
WOWII Conjecture 128 unconditionally. -/
theorem small_side_satisfies_conjecture128 (X : Finset α)
    (hconn : G.Connected)
    (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hXc : ∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v)
    (hcard_le_two : X.card ≤ 2)
    (hle : X.card ≤ Xᶜ.card) :
    let d := degreeSequence G
    let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
    ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
      G.matchingNumber := by
  change ((wowii128RHS G X : ℕ) : ℝ) ≤ G.matchingNumber
  have hrhs : ((wowii128RHS G X : ℕ) : ℝ) ≤ (X.card : ℝ) := by
    exact_mod_cast bipartite_rhs_le_card_left G X hXc
  have hmatch : G.matchingNumber = (X.card : ℝ) :=
    small_side_matchingNumber_eq_card G X hconn hX hXc hcard_le_two hle
  linarith

/-- Universal Small-Side Satisfaction Theorem (`1 ≤ X.card ≤ 2` formulation):
Every connected bipartite graph `(G, X)` with `1 ≤ X.card`, `X.card ≤ 2`, and `X.card ≤ Xᶜ.card`
satisfies WOWII Conjecture 128 unconditionally. -/
theorem small_side_one_or_two_satisfies_conjecture128 (X : Finset α)
    (hconn : G.Connected)
    (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hXc : ∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v)
    (_hcard_ge_one : 1 ≤ X.card)
    (hcard_le_two : X.card ≤ 2)
    (hle : X.card ≤ Xᶜ.card) :
    let d := degreeSequence G
    let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
    ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
      G.matchingNumber :=
  small_side_satisfies_conjecture128 G X hconn hX hXc hcard_le_two hle

/-- Exact Minimum Counterexample Order Theorem (`n_min = 6`):
Every connected bipartite graph `(G, X)` on `Fintype.card α ≤ 5` vertices with `X.card ≤ Xᶜ.card`
satisfies WOWII Conjecture 128 unconditionally. -/
theorem no_counterexample_card_le_five (X : Finset α)
    (hcard : Fintype.card α ≤ 5)
    (hconn : G.Connected)
    (hX : ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v)
    (hXc : ∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v)
    (hle : X.card ≤ Xᶜ.card) :
    let d := degreeSequence G
    let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
    ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
      G.matchingNumber := by
  have hsum : X.card + Xᶜ.card = Fintype.card α := card_add_card_compl_eq X
  have hle2 : X.card ≤ 2 := by omega
  exact small_side_satisfies_conjecture128 G X hconn hX hXc hle2 hle

end UniversalSmallSideTheory

section DoubleStarFamilyAndRefutation

/-- Adjacency predicate of the `(2k + 2)`-vertex double star `DoubleStar k`:
centers `0` and `1` are adjacent, `0` has `k` leaves `2 .. k + 1`, and `1` has `k` leaves
`k + 2 .. 2k + 1`. -/
def DoubleStarAdj (k : ℕ) (i j : Fin (2 * k + 2)) : Prop :=
  (i.val = 0 ∧ (j.val = 1 ∨ (2 ≤ j.val ∧ j.val < k + 2))) ∨
  (j.val = 0 ∧ (i.val = 1 ∨ (2 ≤ i.val ∧ i.val < k + 2))) ∨
  (i.val = 1 ∧ k + 2 ≤ j.val) ∨
  (j.val = 1 ∧ k + 2 ≤ i.val)

/-- The `(2k + 2)`-vertex double star `DoubleStar k` (`S_{k,k}`). -/
def DoubleStar (k : ℕ) : SimpleGraph (Fin (2 * k + 2)) where
  Adj := DoubleStarAdj k
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun i h => by
    rcases h with ⟨h1, h2 | ⟨h2, _⟩⟩ | ⟨h1, h2 | ⟨h2, _⟩⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

lemma DoubleStar_adj_iff (k : ℕ) (i j : Fin (2 * k + 2)) :
    (DoubleStar k).Adj i j ↔ DoubleStarAdj k i j := Iff.rfl

instance instDecidableRelDoubleStar (k : ℕ) : DecidableRel (DoubleStar k).Adj := by
  intro i j; rw [DoubleStar_adj_iff]; unfold DoubleStarAdj; infer_instance

/-- Left colour class `X = {0} ∪ {k + 2, ..., 2k + 1}` of `DoubleStar k`. -/
def DoubleStarLeft (k : ℕ) : Finset (Fin (2 * k + 2)) :=
  Finset.univ.filter (fun i => i.val = 0 ∨ k + 2 ≤ i.val)

/-- Every `DoubleStar k` (`k ≥ 0`) is connected. -/
theorem DoubleStar_connected (k : ℕ) : (DoubleStar k).Connected := by
  let c0 : Fin (2 * k + 2) := ⟨0, by omega⟩
  let c1 : Fin (2 * k + 2) := ⟨1, by omega⟩
  have hne : Nonempty (Fin (2 * k + 2)) := ⟨c0⟩
  have hc01 : (DoubleStar k).Adj c0 c1 :=
    (DoubleStar_adj_iff k c0 c1).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  refine ⟨fun u w => ?_⟩
  have hreach : ∀ x : Fin (2 * k + 2), (DoubleStar k).Reachable c0 x := by
    intro x
    by_cases hx0 : x.val = 0
    · have : x = c0 := Fin.ext hx0
      subst this
      exact SimpleGraph.Reachable.refl c0
    · by_cases hx1 : x.val = 1
      · have : x = c1 := Fin.ext hx1
        subst this
        exact hc01.reachable
      · by_cases hx2 : x.val < k + 2
        · have hadj : (DoubleStar k).Adj c0 x :=
            (DoubleStar_adj_iff k c0 x).mpr (Or.inl ⟨rfl, Or.inr ⟨by omega, hx2⟩⟩)
          exact hadj.reachable
        · have hadj : (DoubleStar k).Adj c1 x :=
            (DoubleStar_adj_iff k c1 x).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
          exact hc01.reachable.trans hadj.reachable
  exact (hreach u).symm.trans (hreach w)

/-- `DoubleStarLeft k` is an independent set in `DoubleStar k`. -/
theorem DoubleStar_bipartite_left (k : ℕ) :
    ∀ u ∈ DoubleStarLeft k, ∀ v ∈ DoubleStarLeft k, ¬ (DoubleStar k).Adj u v := by
  intro u hu v hv hadj
  simp only [DoubleStarLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  rw [DoubleStar_adj_iff] at hadj
  rcases hadj with ⟨h1, h2 | ⟨h2, h3⟩⟩ | ⟨h1, h2 | ⟨h2, h3⟩⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- `(DoubleStarLeft k)ᶜ` is an independent set in `DoubleStar k`. -/
theorem DoubleStar_bipartite_right (k : ℕ) :
    ∀ u ∉ DoubleStarLeft k, ∀ v ∉ DoubleStarLeft k, ¬ (DoubleStar k).Adj u v := by
  intro u hu v hv hadj
  simp only [DoubleStarLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  rw [DoubleStar_adj_iff] at hadj
  rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

/-- Both sides `DoubleStarLeft k` and `(DoubleStarLeft k)ᶜ` have cardinality `k + 1`. -/
theorem DoubleStar_sides_balanced (k : ℕ) :
    (DoubleStarLeft k).card = k + 1 ∧ (DoubleStarLeft k)ᶜ.card = k + 1 := by
  let R : Finset (Fin (2 * k + 2)) := (DoubleStarLeft k)ᶜ
  have hcompl_card : R.card = k + 1 := by
    let e : Fin (k + 1) ≃ R := {
      toFun := fun t => ⟨⟨t.val + 1, by omega⟩, by
        dsimp [R]
        rw [Finset.mem_compl]
        simp only [DoubleStarLeft, Finset.mem_filter, Finset.mem_univ, true_and]
        omega⟩
      invFun := fun x => ⟨x.1.val - 1, by
        have hx := Finset.mem_compl.mp x.2
        simp only [DoubleStarLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hlt := x.1.isLt
        omega⟩
      left_inv := fun t => by
        apply Fin.ext; dsimp
      right_inv := fun x => by
        apply Subtype.ext; apply Fin.ext; dsimp
        have hx := Finset.mem_compl.mp x.2
        simp only [DoubleStarLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        omega
    }
    have hc := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_coe] at hc
    exact hc.symm
  have hsum : (DoubleStarLeft k).card + (DoubleStarLeft k)ᶜ.card = 2 * k + 2 := by
    have hs := card_add_card_compl_eq (DoubleStarLeft k)
    rw [Fintype.card_fin] at hs
    exact hs
  dsimp [R] at hcompl_card
  exact ⟨by omega, hcompl_card⟩

theorem DoubleStar_card_left_le_compl (k : ℕ) :
    (DoubleStarLeft k).card ≤ (DoubleStarLeft k)ᶜ.card := by
  have hb := DoubleStar_sides_balanced k
  omega

/-- Exact vertex degrees in `DoubleStar k`: centers `0` and `1` have degree `k + 1`, and every
leaf `v` (`2 ≤ v.val`) has degree `1`. -/
theorem DoubleStar_degree (k : ℕ) (v : Fin (2 * k + 2)) :
    (DoubleStar k).degree v = if v.val < 2 then k + 1 else 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv0 : v.val = 0
  · have hset : (DoubleStar k).neighborFinset v = (DoubleStarLeft k)ᶜ := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, DoubleStar_adj_iff, DoubleStarAdj,
        Finset.mem_compl, DoubleStarLeft, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hset, (DoubleStar_sides_balanced k).2]
    have hlt : v.val < 2 := by omega
    simp [hlt]
  · by_cases hv1 : v.val = 1
    · have hset : (DoubleStar k).neighborFinset v = DoubleStarLeft k := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, DoubleStar_adj_iff, DoubleStarAdj,
          DoubleStarLeft, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hset, (DoubleStar_sides_balanced k).1]
      have hlt : v.val < 2 := by omega
      simp [hlt]
    · have hge2 : ¬ v.val < 2 := by omega
      by_cases hleft : v.val < k + 2
      · let c0 : Fin (2 * k + 2) := ⟨0, by omega⟩
        have hset : (DoubleStar k).neighborFinset v = {c0} := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, DoubleStar_adj_iff, DoubleStarAdj,
            Finset.mem_singleton, Fin.ext_iff, c0]
          omega
        rw [hset, Finset.card_singleton]
        simp [hge2]
      · let c1 : Fin (2 * k + 2) := ⟨1, by omega⟩
        have hset : (DoubleStar k).neighborFinset v = {c1} := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, DoubleStar_adj_iff, DoubleStarAdj,
            Finset.mem_singleton, Fin.ext_iff, c1]
          omega
        rw [hset, Finset.card_singleton]
        simp [hge2]

/-- For every `k ≥ 1`, `(DoubleStar k).matchingNumber = 2`. -/
theorem DoubleStar_matchingNumber (k : ℕ) (hk : 1 ≤ k) :
    (DoubleStar k).matchingNumber = 2 := by
  let c0 : Fin (2 * k + 2) := ⟨0, by omega⟩
  let c1 : Fin (2 * k + 2) := ⟨1, by omega⟩
  let l0 : Fin (2 * k + 2) := ⟨2, by omega⟩
  let r0 : Fin (2 * k + 2) := ⟨k + 2, by omega⟩
  have hc01 : c0 ≠ c1 := fun h => by
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hupper : (DoubleStar k).matchingNumber ≤ 2 := by
    have hle := matchingNumber_le_of_forall (DoubleStar k) ({c0, c1} : Finset (Fin (2 * k + 2))).card
      (fun M hM => matching_card_le_vertexCover (DoubleStar k) (by
        intro u v hadj
        rw [DoubleStar_adj_iff] at hadj
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c0, c1]
        rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega) M hM)
    rw [Finset.card_pair hc01] at hle
    norm_num at hle ⊢
    exact hle
  have hadj1 : (DoubleStar k).Adj c0 l0 :=
    (DoubleStar_adj_iff k c0 l0).mpr (Or.inl ⟨rfl, Or.inr ⟨by show 2 ≤ 2; omega, by show 2 < k + 2; omega⟩⟩)
  have hadj2 : (DoubleStar k).Adj c1 r0 :=
    (DoubleStar_adj_iff k c1 r0).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by show k + 2 ≤ k + 2; omega⟩)))
  have hlow : (2 : ℝ) ≤ (DoubleStar k).matchingNumber :=
    two_le_matchingNumber_of_disjoint_edges (DoubleStar k) hadj1 hadj2
      hc01
      (fun h => by have hv : (0 : ℕ) = k + 2 := congrArg Fin.val h; omega)
      (fun h => by have hv : (2 : ℕ) = 1 := congrArg Fin.val h; omega)
      (fun h => by have hv : (2 : ℕ) = k + 2 := congrArg Fin.val h; omega)
  linarith

/-- For every `k ≥ 1`, `DoubleStar k` has `2 * k` leaves (`freq 1 = 2 * k`). -/
theorem DoubleStar_freq_one (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun v : Fin (2 * k + 2) => (DoubleStar k).degree v = 1).card = 2 * k := by
  let c0 : Fin (2 * k + 2) := ⟨0, by omega⟩
  let c1 : Fin (2 * k + 2) := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := fun h => by
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let Centers : Finset (Fin (2 * k + 2)) := {c0, c1}
  have hset : (Finset.univ.filter fun v : Fin (2 * k + 2) => (DoubleStar k).degree v = 1) = Centersᶜ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DoubleStar_degree,
      Finset.mem_compl, Centers, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c0, c1]
    split_ifs with hlt <;> omega
  rw [hset]
  have hsum : Centers.card + Centersᶜ.card = 2 * k + 2 := by
    have hs := card_add_card_compl_eq Centers
    rw [Fintype.card_fin] at hs
    exact hs
  have hcenters : Centers.card = 2 := Finset.card_pair hc01
  omega

/-- For every `k : ℕ`, `(DoubleStarLeft k)ᶜ.sup (fun v => (DoubleStar k).degree v) = k + 1`. -/
theorem DoubleStar_sup_degree_compl (k : ℕ) :
    ((DoubleStarLeft k)ᶜ.sup fun v => (DoubleStar k).degree v) = k + 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    rw [DoubleStar_degree]
    split_ifs <;> omega
  · let c1 : Fin (2 * k + 2) := ⟨1, by omega⟩
    have hc1 : c1 ∈ (DoubleStarLeft k)ᶜ := by
      rw [Finset.mem_compl]
      simp only [DoubleStarLeft, Finset.mem_filter, Finset.mem_univ, true_and, c1]
      omega
    have hdeg1 : (DoubleStar k).degree c1 = k + 1 := by
      rw [DoubleStar_degree]
      simp [c1]
    rw [← hdeg1]
    exact Finset.le_sup (f := fun v => (DoubleStar k).degree v) hc1

lemma sorted_getD_zero_one_eq_one {d : List ℕ}
    (hsort : d.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ d, 1 ≤ x)
    (hcnt : 2 ≤ d.count 1) :
    d.getD 0 0 = 1 ∧ d.getD 1 0 = 1 := by
  rcases d with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hcnt
  · have hle : [a].count 1 ≤ [a].length := List.count_le_length
    simp at hle
    omega
  · rw [List.pairwise_cons] at hsort
    rcases hsort with ⟨ha_le, hsort_rest⟩
    have hab : a ≤ b := ha_le b (by simp)
    rw [List.pairwise_cons] at hsort_rest
    rcases hsort_rest with ⟨hb_le, _⟩
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hb1 : 1 ≤ b := hpos b (by simp)
    have hb_eq : b = 1 := by
      by_contra hne
      have hb2 : 2 ≤ b := by omega
      have hnotmem : (1 : ℕ) ∉ rest := by
        intro h1
        have := hb_le 1 h1
        omega
      have hrest0 : rest.count 1 = 0 := List.count_eq_zero.mpr hnotmem
      have hb_ne : b ≠ 1 := by omega
      by_cases ha_eq : a = 1 <;> simp [ha_eq, hb_ne, hrest0] at hcnt
    have ha_eq : a = 1 := by omega
    simp [ha_eq, hb_eq]

/-- For every `k ≥ 1`, the two smallest entries of `degreeSequence (DoubleStar k)` are both `1`. -/
theorem DoubleStar_degreeSequence_getD (k : ℕ) (hk : 1 ≤ k) :
    (degreeSequence (DoubleStar k)).getD 0 0 = 1 ∧
    (degreeSequence (DoubleStar k)).getD 1 0 = 1 := by
  generalize hds : degreeSequence (DoubleStar k) = ds
  have hsort : ds.Pairwise (· ≤ ·) := by
    rw [← hds]; exact Multiset.pairwise_sort _ _
  have hcoeds : (↑ds : Multiset ℕ) =
      Finset.univ.val.map (fun v : Fin (2 * k + 2) => (DoubleStar k).degree v) := by
    rw [← hds]; exact Multiset.sort_eq _ _
  have hpos : ∀ x ∈ ds, 1 ≤ x := by
    intro x hx
    have hxm : x ∈ (↑ds : Multiset ℕ) := hx
    rw [hcoeds] at hxm
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hxm
    rw [DoubleStar_degree]
    split_ifs <;> omega
  have hcount_eq : ds.count 1 =
      (Finset.univ.filter fun v : Fin (2 * k + 2) => (DoubleStar k).degree v = 1).card := by
    have h1 : ds.count 1 = (↑ds : Multiset ℕ).count 1 := (Multiset.coe_count 1 ds).symm
    rw [h1, hcoeds, Multiset.count_map]
    simp only [← Finset.filter_val, Finset.card_val, eq_comm]
  have hcnt : 2 ≤ ds.count 1 := by
    rw [hcount_eq, DoubleStar_freq_one k hk]
    omega
  exact sorted_getD_zero_one_eq_one hsort hpos hcnt

/-- Explicit degree sequence of the 6-vertex witness `DoubleStar 2`: `[1, 1, 1, 1, 3, 3]`. -/
theorem DoubleStar_two_degreeSequence :
    degreeSequence (DoubleStar 2) = [1, 1, 1, 1, 3, 3] := by
  generalize hds : degreeSequence (DoubleStar 2) = ds
  have hlen : ds.length = 6 := by
    rw [← hds]
    change ((Finset.univ.val.map fun v : Fin 6 => (DoubleStar 2).degree v).sort (· ≤ ·)).length = 6
    rw [Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hsort : ds.Pairwise (· ≤ ·) := by
    rw [← hds]; exact Multiset.pairwise_sort _ _
  have hcoeds : (↑ds : Multiset ℕ) =
      Finset.univ.val.map (fun v : Fin 6 => (DoubleStar 2).degree v) := by
    rw [← hds]; exact Multiset.sort_eq _ _
  have hmem : ∀ x ∈ ds, x = 1 ∨ x = 3 := by
    intro x hx
    have hxm : x ∈ (↑ds : Multiset ℕ) := hx
    rw [hcoeds] at hxm
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hxm
    rw [DoubleStar_degree]
    split_ifs <;> omega
  have hcnt : ds.count 1 = 4 := by
    have h1 : ds.count 1 = (↑ds : Multiset ℕ).count 1 := (Multiset.coe_count 1 ds).symm
    have h2 : (Multiset.filter (fun v : Fin 6 => 1 = (DoubleStar 2).degree v) Finset.univ.val).card =
        (Finset.univ.filter fun v : Fin 6 => (DoubleStar 2).degree v = 1).card := by
      simp only [← Finset.filter_val, Finset.card_val, eq_comm]
    rw [h1, hcoeds, Multiset.count_map, h2, DoubleStar_freq_one 2 (by omega)]
  clear hds hcoeds
  rcases ds with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  have hm0 := hmem d0 (by simp)
  have hm1 := hmem d1 (by simp)
  have hm2 := hmem d2 (by simp)
  have hm3 := hmem d3 (by simp)
  have hm4 := hmem d4 (by simp)
  have hm5 := hmem d5 (by simp)
  have hs0 := (List.pairwise_cons.mp hsort)
  have h01 : d0 ≤ d1 := hs0.1 d1 (by simp)
  have hs1 := (List.pairwise_cons.mp hs0.2)
  have h12 : d1 ≤ d2 := hs1.1 d2 (by simp)
  have hs2 := (List.pairwise_cons.mp hs1.2)
  have h23 : d2 ≤ d3 := hs2.1 d3 (by simp)
  have hs3 := (List.pairwise_cons.mp hs2.2)
  have h34 : d3 ≤ d4 := hs3.1 d4 (by simp)
  have hs4 := (List.pairwise_cons.mp hs3.2)
  have h45 : d4 ≤ d5 := hs4.1 d5 (by simp)
  have hd3 : d3 = 1 := by
    rcases hm3 with h3 | h3
    · exact h3
    · have hd4 : d4 = 3 := by omega
      have hd5 : d5 = 3 := by omega
      subst h3; subst hd4; subst hd5
      have hle3 : [d0, d1, d2].count 1 ≤ [d0, d1, d2].length := List.count_le_length
      rw [show ([d0, d1, d2, 3, 3, 3] : List ℕ) = [d0, d1, d2] ++ [3, 3, 3] from rfl,
        List.count_append] at hcnt
      have h333 : ([3, 3, 3] : List ℕ).count 1 = 0 := List.count_eq_zero.mpr (by simp)
      rw [h333] at hcnt
      simp at hle3
      omega
  have hd0 : d0 = 1 := by omega
  have hd1 : d1 = 1 := by omega
  have hd2 : d2 = 1 := by omega
  subst hd0; subst hd1; subst hd2; subst hd3
  have htail : [d4, d5].count 1 = 0 := by
    rw [show ([1, 1, 1, 1, d4, d5] : List ℕ) = [1, 1, 1, 1] ++ [d4, d5] from rfl,
      List.count_append] at hcnt
    have h1111 : ([1, 1, 1, 1] : List ℕ).count 1 = 4 := by simp
    omega
  have hnot : (1 : ℕ) ∉ [d4, d5] := List.count_eq_zero.mp htail
  have hd4ne : d4 ≠ 1 := fun h => hnot (by simp [h])
  have hd5ne : d5 ≠ 1 := fun h => hnot (by simp [h])
  have hd4 : d4 = 3 := by omega
  have hd5 : d5 = 3 := by omega
  simp [hd4, hd5]

/-- Exact right-hand side of WOWII Conjecture 128 on `DoubleStar k` (`k ≥ 1`): `RHS = k + 1`. -/
theorem DoubleStar_rhs_eq (k : ℕ) (hk : 1 ≤ k) :
    wowii128RHS (DoubleStar k) (DoubleStarLeft k) = k + 1 := by
  unfold wowii128RHS
  dsimp only
  obtain ⟨hd0, hd1⟩ := DoubleStar_degreeSequence_getD k hk
  rw [hd0, hd1, DoubleStar_freq_one k hk, DoubleStar_sup_degree_compl k]
  omega

/-- Exact additive violation of `DoubleStar k` (`k ≥ 2`):
`RHS(DoubleStar k, DoubleStarLeft k) - (DoubleStar k).matchingNumber = k - 1`. -/
theorem DoubleStar_additive_gap (k : ℕ) (hk : 2 ≤ k) :
    ((wowii128RHS (DoubleStar k) (DoubleStarLeft k) : ℕ) : ℝ) -
      (DoubleStar k).matchingNumber = (k : ℝ) - 1 := by
  rw [DoubleStar_rhs_eq k (by omega), DoubleStar_matchingNumber k (by omega)]
  push_cast
  ring

/-- Exact multiplicative ratio on `DoubleStar k` (`k ≥ 1`):
`RHS(DoubleStar k, DoubleStarLeft k) / (DoubleStar k).matchingNumber = (k + 1) / 2`. -/
theorem DoubleStar_multiplicative_ratio (k : ℕ) (hk : 1 ≤ k) :
    ((wowii128RHS (DoubleStar k) (DoubleStarLeft k) : ℕ) : ℝ) /
      (DoubleStar k).matchingNumber = ((k : ℝ) + 1) / 2 := by
  rw [DoubleStar_rhs_eq k hk, DoubleStar_matchingNumber k hk]
  push_cast
  ring

/-- Unbounded additive violation: for every real threshold `M`, there exists `k ≥ 2` such that
`DoubleStar k` violates WOWII Conjecture 128 by strictly more than `M`. -/
theorem unbounded_additive_violation_conjecture128 (M : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧
      (DoubleStar k).matchingNumber + M <
        ((wowii128RHS (DoubleStar k) (DoubleStarLeft k) : ℕ) : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M + 1)
  let k := max 2 n
  have hk2 : 2 ≤ k := le_max_left 2 n
  have hkn : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 2 n
  refine ⟨k, hk2, ?_⟩
  rw [DoubleStar_rhs_eq k (by omega), DoubleStar_matchingNumber k (by omega)]
  push_cast
  linarith

/-- Impossibility of Any Finite Multiplicative Repair:
There is NO real constant `C : ℝ` such that `RHS(G, X) ≤ C * G.matchingNumber` holds for all
connected bipartite graphs `(G, X)` with `X.card ≤ Xᶜ.card`. -/
theorem no_multiplicative_repair_conjecture128 :
    ¬ ∃ C : ℝ, ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        C * G.matchingNumber := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  let k := max 2 n
  have hk2 : 2 ≤ k := le_max_left 2 n
  have hkn : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right 2 n
  have hinst := hC (Fin (2 * k + 2)) (DoubleStar k) (DoubleStarLeft k)
    (DoubleStar_connected k)
    (DoubleStar_bipartite_left k)
    (DoubleStar_bipartite_right k)
    (DoubleStar_card_left_le_compl k)
  change ((wowii128RHS (DoubleStar k) (DoubleStarLeft k) : ℕ) : ℝ) ≤
    C * (DoubleStar k).matchingNumber at hinst
  rw [DoubleStar_rhs_eq k (by omega), DoubleStar_matchingNumber k (by omega)] at hinst
  push_cast at hinst
  linarith

/--
WOWII Conjecture 128 (FormalConjectures/WrittenOnTheWallII/GraphConjecture128.lean,
blob SHA 7ce0aefd3ea5406a4d1929e38de4d337a6149f21, commit 00fdbb38f765e295e3fed5d834dfa8746f3c17c2):
Refuted by the 6-vertex double star `DoubleStar 2` (`S_{2,2}`: connected, bipartite with
`|X| = 3 ≤ 3 = |Xᶜ|`, `matchingNumber = 2`, `degreeSequence = [1, 1, 1, 1, 3, 3]`, `freq 1 = 4`,
`Xᶜ.sup degree = 3`, and `min(min(4, 4), 3) = 3 > 2`).
-/
theorem conjecture128 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
      (X : Finset α), G.Connected → (∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v) →
      (∀ u ∉ X, ∀ v ∉ X, ¬ G.Adj u v) → X.card ≤ Xᶜ.card →
      let d := degreeSequence G
      let freq : ℕ → ℕ := fun k => (Finset.univ.filter fun v => G.degree v = k).card
      ((min (min (freq (d.getD 0 0)) (freq (d.getD 1 0))) (Xᶜ.sup fun v => G.degree v) : ℕ) : ℝ) ≤
        G.matchingNumber := by
  intro hall
  have h2 := hall (Fin 6) (DoubleStar 2) (DoubleStarLeft 2)
    (DoubleStar_connected 2)
    (DoubleStar_bipartite_left 2)
    (DoubleStar_bipartite_right 2)
    (DoubleStar_card_left_le_compl 2)
  change ((wowii128RHS (DoubleStar 2) (DoubleStarLeft 2) : ℕ) : ℝ) ≤
    (DoubleStar 2).matchingNumber at h2
  rw [DoubleStar_rhs_eq 2 (by omega), DoubleStar_matchingNumber 2 (by omega)] at h2
  norm_num at h2

end DoubleStarFamilyAndRefutation

end WrittenOnTheWallII.GraphConjecture128
