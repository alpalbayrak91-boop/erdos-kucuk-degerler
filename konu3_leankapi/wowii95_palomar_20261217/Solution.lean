module

/-
Written on the Wall II - Conjecture 95 (DeLaVina, Graffiti.pc)
Upstream target: FormalConjectures/WrittenOnTheWallII/GraphConjecture95.lean
  HEAD commit: a7990fd952c136995473b4196aeb42fbe4eed81b
  Blob SHA:    f1356847afefa3459a3cc09071d8d3dbcf977540

Main results formalized in this module:
1. `indepNum_add_one_le_largestInducedForestSize`:
   For every finite connected simple graph `G` on `1 < Fintype.card α` vertices,
   `G.indepNum + 1 ≤ G.largestInducedForestSize` (extending a maximum independent
   set `I` by one outside vertex `w` yields an induced star-plus-isolates forest).
2. `path_le_largestInducedForestSize` and `indepNum_add_path_div_two_le_card`:
   Every induced path induces an acyclic subgraph (`G.path ≤ G.largestInducedForestSize`)
   and packs `G.path / 2` vertex-disjoint edges (`G.indepNum + G.path / 2 ≤ Fintype.card α`).
3. `conjecture95_holds_of_path_le_seven`:
   WOWII Conjecture 95 holds for every finite connected simple graph with `G.path ≤ 7`.
4. `conjecture95_holds_of_card_le_ten`:
   WOWII Conjecture 95 holds universally for every finite connected simple graph on
   `Fintype.card α ≤ 10` vertices (purely analytic proof covering all 11,989,764 connected
   graphs of order at most 10 without finite graph enumeration).
5. `WrittenOnTheWallII.GraphConjecture95.conjecture95` and `minimum_counterexample_order_eleven`:
   Refutes WOWII Conjecture 95 via the 11-vertex, 17-edge connected bipartite graph `G11`,
   establishing exact invariants `G11.indepNum = 7`, `G11.largestInducedForestSize = 8`,
   `G11.path = 8`, and `⌈(G11.largestInducedForestSize : ℝ) - Real.log G11.path⌉ = 6`,
   and proving that `n_min = 11` is the sharp minimum counterexample order.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.NormNum

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedForestSize G` is the size of a largest induced forest of `G`. -/
noncomputable def largestInducedForestSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsAcyclic ∧ s.card = n }

/-- Check if a list of vertices forms an induced path in `G`. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The path number of a graph: The number of vertices of a largest induced path of the graph. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture95

open SimpleGraph

section ExponentialAndLogBounds

private lemma pow_le_of_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih hab ha (pow_nonneg (le_trans ha hab) k)

private lemma exp_nat_mul_eq_pow (n : ℕ) (x : ℝ) :
    Real.exp ((n : ℝ) * x) = (Real.exp x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.exp_add, ih, pow_succ]

/-- Algebraic upper bound `exp 2 < 8` via `1 - 1/16 < exp(-1/16)` and `(16/15)^32 < 8`. -/
theorem exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : (-1 / 16 : ℝ) + 1 < Real.exp (-1 / 16) :=
    Real.add_one_lt_exp (by norm_num)
  have hneg : Real.exp (-1 / 16 : ℝ) = (Real.exp (1 / 16))⁻¹ := by
    have hrew : (-1 / 16 : ℝ) = -(1 / 16 : ℝ) := by norm_num
    rw [hrew, Real.exp_neg]
  have hsum : (-1 / 16 : ℝ) + 1 = 15 / 16 := by norm_num
  rw [hsum, hneg] at h1
  have hpos : 0 < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
  have hmul : (15 / 16 : ℝ) * Real.exp (1 / 16) < (Real.exp (1 / 16))⁻¹ * Real.exp (1 / 16) :=
    mul_lt_mul_of_pos_right h1 hpos
  rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
  have hexp16 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
    have hmul2 := mul_lt_mul_of_pos_left hmul (by norm_num : (0 : ℝ) < 16 / 15)
    have hleft : (16 / 15 : ℝ) * ((15 / 16 : ℝ) * Real.exp (1 / 16)) = Real.exp (1 / 16) := by
      rw [← mul_assoc]
      norm_num
    rw [hleft, mul_one] at hmul2
    exact hmul2.le
  have hpow : (Real.exp (1 / 16 : ℝ)) ^ 32 ≤ ((16 : ℝ) / 15) ^ 32 :=
    pow_le_of_nonneg_le hpos.le hexp16 32
  have hrew2 : (2 : ℝ) = ((32 : ℕ) : ℝ) * (1 / 16 : ℝ) := by norm_num
  rw [hrew2, exp_nat_mul_eq_pow]
  exact lt_of_le_of_lt hpow (by norm_num)

/-- Algebraic lower bound `7 < exp 2` via `1 + 1/32 < exp(1/32)` and `7 < (33/32)^64`. -/
theorem seven_lt_exp_two : (7 : ℝ) < Real.exp 2 := by
  have h1 : (1 / 32 : ℝ) + 1 < Real.exp (1 / 32) :=
    Real.add_one_lt_exp (by norm_num)
  have hsum : (1 / 32 : ℝ) + 1 = 33 / 32 := by norm_num
  rw [hsum] at h1
  have hpow : ((33 : ℝ) / 32) ^ 64 ≤ (Real.exp (1 / 32 : ℝ)) ^ 64 :=
    pow_le_of_nonneg_le (by norm_num) h1.le 64
  have hrew2 : (2 : ℝ) = ((64 : ℕ) : ℝ) * (1 / 32 : ℝ) := by norm_num
  rw [hrew2, exp_nat_mul_eq_pow]
  exact lt_of_lt_of_le (by norm_num) hpow

/-- Algebraic lower bound `10 < exp 3` via `1 + 1/3 < exp(1/3)` and `10 < (4/3)^9`. -/
theorem ten_lt_exp_three : (10 : ℝ) < Real.exp 3 := by
  have h1 : (1 / 3 : ℝ) + 1 < Real.exp (1 / 3) :=
    Real.add_one_lt_exp (by norm_num)
  have hsum : (1 / 3 : ℝ) + 1 = 4 / 3 := by norm_num
  rw [hsum] at h1
  have hpow : ((4 : ℝ) / 3) ^ 9 ≤ (Real.exp (1 / 3 : ℝ)) ^ 9 :=
    pow_le_of_nonneg_le (by norm_num) h1.le 9
  have hrew3 : (3 : ℝ) = ((9 : ℕ) : ℝ) * (1 / 3 : ℝ) := by norm_num
  rw [hrew3, exp_nat_mul_eq_pow]
  exact lt_of_lt_of_le (by norm_num) hpow

theorem two_lt_log_of_eight_le {k : ℕ} (hk : 8 ≤ k) : (2 : ℝ) < Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact Nat.cast_pos.mpr this
  rw [Real.lt_log_iff_exp_lt hk_pos]
  have hk_real : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact lt_of_lt_of_le exp_two_lt_eight hk_real

theorem log_lt_two_of_le_seven {k : ℕ} (hk : k ≤ 7) : Real.log (k : ℝ) < 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [Nat.cast_zero, Real.log_zero]
    norm_num
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hpos
    rw [Real.log_lt_iff_lt_exp hk_pos]
    have hk_real : (k : ℝ) ≤ 7 := by exact_mod_cast hk
    exact lt_of_le_of_lt hk_real seven_lt_exp_two

theorem log_lt_three_of_le_ten {k : ℕ} (hk : k ≤ 10) : Real.log (k : ℝ) < 3 := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [Nat.cast_zero, Real.log_zero]
    norm_num
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hpos
    rw [Real.log_lt_iff_lt_exp hk_pos]
    have hk_real : (k : ℝ) ≤ 10 := by exact_mod_cast hk
    exact lt_of_le_of_lt hk_real ten_lt_exp_three

end ExponentialAndLogBounds

section StructuralForestAndPathTheory

lemma induce_empty_isAcyclic {α : Type*} (G : SimpleGraph α) :
    (G.induce ((∅ : Finset α) : Set α)).IsAcyclic := by
  intro v
  exact False.elim (by simpa using v.2)

lemma nonempty_inducedForestSizes {α : Type*} (G : SimpleGraph α) :
    ({ n : ℕ | ∃ s : Finset α, (G.induce (s : Set α)).IsAcyclic ∧ s.card = n }).Nonempty :=
  ⟨0, ∅, induce_empty_isAcyclic G, Finset.card_empty⟩

lemma bddAbove_inducedForestSizes {α : Type*} [Fintype α] (G : SimpleGraph α) :
    BddAbove { n : ℕ | ∃ s : Finset α, (G.induce (s : Set α)).IsAcyclic ∧ s.card = n } := by
  refine ⟨Fintype.card α, ?_⟩
  rintro n ⟨s, -, rfl⟩
  exact Finset.card_le_univ s

theorem card_le_largestInducedForestSize_of_isAcyclic {α : Type*} [Fintype α]
    (G : SimpleGraph α) (s : Finset α) (hs : (G.induce (s : Set α)).IsAcyclic) :
    s.card ≤ G.largestInducedForestSize :=
  le_csSup (bddAbove_inducedForestSizes G) ⟨s, hs, rfl⟩

theorem largestInducedForestSize_le_of_forall {α : Type*} [Fintype α]
    (G : SimpleGraph α) (k : ℕ)
    (hk : ∀ s : Finset α, (G.induce (s : Set α)).IsAcyclic → s.card ≤ k) :
    G.largestInducedForestSize ≤ k :=
  csSup_le (nonempty_inducedForestSizes G) (by rintro n ⟨s, hs, rfl⟩; exact hk s hs)

/-- Any graph in which every edge is incident to a fixed center vertex `c₀` is acyclic. -/
theorem isAcyclic_of_star_center {V : Type*} (H : SimpleGraph V) (c₀ : V)
    (hstar : ∀ x y : V, H.Adj x y → x = c₀ ∨ y = c₀) : H.IsAcyclic := by
  intro v p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ u₁ _ h1 p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | @cons _ u₂ _ h2 p₂ =>
      cases p₂ with
      | nil => simp at hlen
      | @cons _ u₃ _ h3 q =>
        have hnodup : (u₁ :: u₂ :: q.support).Nodup := by
          simpa using hp.support_nodup
        have hv_mem : v ∈ q.support := Walk.end_mem_support q
        have hu3_mem : u₃ ∈ q.support := Walk.start_mem_support q
        have hnodup1 : u₁ ∉ u₂ :: q.support := (List.nodup_cons.mp hnodup).1
        have hnodup2 : u₂ ∉ q.support := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
        have h12 : u₁ ≠ u₂ := fun h => hnodup1 (by simp [h])
        have h13 : u₁ ≠ u₃ := fun h => hnodup1 (List.mem_cons_of_mem _ (h ▸ hu3_mem))
        have h2v : u₂ ≠ v := fun h => hnodup2 (h ▸ hv_mem)
        rcases hstar v u₁ h1 with rfl | rfl
        · rcases hstar u₁ u₂ h2 with rfl | rfl
          · exact H.ne_of_adj h1 rfl
          · exact h2v rfl
        · rcases hstar u₂ u₃ h3 with h2c | h3c
          · exact h12 h2c.symm
          · exact h13 h3c.symm

theorem indepNum_le_card {α : Type*} [Fintype α] (G : SimpleGraph α) :
    G.indepNum ≤ Fintype.card α := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  exact Finset.card_le_univ I

theorem one_le_largestInducedForestSize_of_nonempty {α : Type*} [Fintype α] [Nonempty α]
    (G : SimpleGraph α) : 1 ≤ G.largestInducedForestSize := by
  classical
  let v₀ : α := Classical.arbitrary α
  have hacyc : (G.induce (({v₀} : Finset α) : Set α)).IsAcyclic := by
    apply isAcyclic_of_star_center _ ⟨v₀, by simp⟩
    intro x _ _
    left
    ext
    have hx : x.1 ∈ ({v₀} : Finset α) := Finset.mem_coe.mp x.2
    exact Finset.mem_singleton.mp hx
  have hle := card_le_largestInducedForestSize_of_isAcyclic G {v₀} hacyc
  simpa using hle

/--
Universal forest-independence gap (`U202`): For every finite connected simple graph `G`
on `1 < Fintype.card α` vertices, `G.indepNum + 1 ≤ G.largestInducedForestSize`.
-/
theorem indepNum_add_one_le_largestInducedForestSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hconn : G.Connected) (hcard : 1 < Fintype.card α) :
    G.indepNum + 1 ≤ G.largestInducedForestSize := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hex_notMem : ∃ w : α, w ∉ I := by
    by_contra! hall
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hcard
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ hadj _ =>
      exact hI.isIndepSet (Finset.mem_coe.mpr (hall u)) (Finset.mem_coe.mpr (hall w))
        (G.ne_of_adj hadj) hadj
  obtain ⟨w, hw⟩ := hex_notMem
  let s : Finset α := insert w I
  have hs_card : s.card = G.indepNum + 1 := by
    rw [Finset.card_insert_of_notMem hw, hI.card_eq]
  have hs_acyc : (G.induce (s : Set α)).IsAcyclic := by
    apply isAcyclic_of_star_center _ ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_self w I)⟩
    intro x y hxy
    by_cases hxw : x.1 = w
    · exact Or.inl (Subtype.ext hxw)
    · by_cases hyw : y.1 = w
      · exact Or.inr (Subtype.ext hyw)
      · exfalso
        have hx_mem : x.1 ∈ insert w I := Finset.mem_coe.mp x.2
        have hy_mem : y.1 ∈ insert w I := Finset.mem_coe.mp y.2
        have hxI : x.1 ∈ I := (Finset.mem_insert.mp hx_mem).resolve_left hxw
        have hyI : y.1 ∈ I := (Finset.mem_insert.mp hy_mem).resolve_left hyw
        exact hI.isIndepSet (Finset.mem_coe.mpr hxI) (Finset.mem_coe.mpr hyI)
          (G.ne_of_adj hxy) hxy
  rw [← hs_card]
  exact card_le_largestInducedForestSize_of_isAcyclic G s hs_acyc

/-- An explicit induced path witnesses a lower bound for `G.path`. -/
theorem length_le_path_of_isInducedPath {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (l : List α) (hl : G.isInducedPath l) :
    l.length ≤ G.path := by
  classical
  unfold SimpleGraph.path
  let inducedPaths := Finset.univ.filter (fun s : Finset α =>
    ∃ l' : List α, l'.toFinset = s ∧ G.isInducedPath l')
  have hmem : l.toFinset ∈ inducedPaths := by
    simp [inducedPaths]
    exact ⟨l, rfl, hl⟩
  have hcard : l.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨l.toFinset, hmem, rfl⟩
  change l.length ≤ (inducedPaths.image Finset.card).max.getD 0
  rw [← List.toFinset_card_of_nodup hl.1]
  have hle := Finset.le_max hcard
  cases hmax : (inducedPaths.image Finset.card).max with
  | bot => simp [hmax] at hle
  | coe m =>
    rw [hmax] at hle
    have hleNat : l.toFinset.card ≤ m := WithBot.coe_le_coe.mp hle
    simpa [hmax, Option.getD] using hleNat

/-- When `0 < G.path`, there exists an induced path of length `G.path`. -/
theorem exists_isInducedPath_of_path_pos {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hpos : 0 < G.path) :
    ∃ l : List α, G.isInducedPath l ∧ l.length = G.path := by
  classical
  have hpos' := hpos
  unfold SimpleGraph.path at hpos' ⊢
  let inducedPaths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ G.isInducedPath l)
  change 0 < (inducedPaths.image Finset.card).max.getD 0 at hpos'
  change ∃ l : List α, G.isInducedPath l ∧
    l.length = (inducedPaths.image Finset.card).max.getD 0
  cases hmax : (inducedPaths.image Finset.card).max with
  | bot =>
    simp [hmax, Option.getD] at hpos'
  | coe m =>
    have hmem_m : m ∈ inducedPaths.image Finset.card := Finset.mem_of_max hmax
    obtain ⟨s, hs, hscard⟩ := Finset.mem_image.mp hmem_m
    obtain ⟨-, l, rfl, hl⟩ := Finset.mem_filter.mp hs
    refine ⟨l, hl, ?_⟩
    rw [List.toFinset_card_of_nodup hl.1] at hscard
    simpa [hmax, Option.getD] using hscard

theorem path_le_card {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) :
    G.path ≤ Fintype.card α := by
  classical
  rcases Nat.eq_zero_or_pos G.path with h0 | hpos
  · omega
  · obtain ⟨l, hl, hlen⟩ := exists_isInducedPath_of_path_pos G hpos
    rw [← hlen, ← List.toFinset_card_of_nodup hl.1]
    exact Finset.card_le_univ l.toFinset

private lemma walk_support_zero {V : Type*} {H : SimpleGraph V} {a b : V} (p : H.Walk a b) :
    p.support[0]'(by rw [p.length_support]; omega) = a := by
  cases p <;> rfl

private lemma walk_support_last {V : Type*} {H : SimpleGraph V} {a b : V} (p : H.Walk a b) :
    p.support[p.length]'(by rw [p.length_support]; omega) = b := by
  induction p with
  | nil => rfl
  | @cons _ _ _ _ q ih =>
    simp [Walk.length_cons, Walk.support_cons, ih]

private lemma walk_adj_support_getElem {V : Type*} {H : SimpleGraph V}
    {a b : V} (p : H.Walk a b) (i : ℕ) (hi : i + 1 < p.support.length) :
    H.Adj (p.support[i]'(Nat.lt_of_succ_lt hi)) (p.support[i + 1]'hi) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons _ _ _ hadj q ih =>
    cases i with
    | zero =>
      cases q with
      | nil => simpa using hadj
      | cons _ _ => simpa using hadj
    | succ j =>
      have hj : j + 1 < q.support.length := by simpa using hi
      simpa using ih j hj

private lemma cycle_support_inj_lt_length {V : Type*} {H : SimpleGraph V} {v : V}
    (c : H.Walk v v) (hc : c.IsCycle) {i j : ℕ} (hi : i < c.length) (hj : j < c.length)
    (heq : c.support[i]'(by rw [c.length_support]; omega) =
           c.support[j]'(by rw [c.length_support]; omega)) :
    i = j := by
  cases c with
  | nil => simp at hi
  | @cons _ u _ hadj q =>
    have hq_nodup : q.support.Nodup := by simpa using hc.support_nodup
    have hlen_c : (Walk.cons hadj q).length = q.length + 1 := rfl
    let φ : ℕ → ℕ := fun k => if k = 0 then q.length else k - 1
    have hφ_lt : ∀ k, k < q.length + 1 → φ k < q.support.length := by
      intro k hk
      rw [q.length_support]
      dsimp [φ]
      split_ifs <;> omega
    have hφ_eq : ∀ (k : ℕ) (hk : k < q.length + 1),
        (Walk.cons hadj q).support[k]'(by rw [(Walk.cons hadj q).length_support]; exact Nat.lt_succ_of_lt hk) =
          q.support[φ k]'(hφ_lt k hk) := by
      intro k hk
      cases k with
      | zero =>
        dsimp [φ]
        change v = q.support[q.length]'(hφ_lt 0 hk)
        exact (walk_support_last q).symm
      | succ k' =>
        dsimp [φ]
        rfl
    have hi' : i < q.length + 1 := by simpa [hlen_c] using hi
    have hj' : j < q.length + 1 := by simpa [hlen_c] using hj
    have hq_eq : q.support[φ i]'(hφ_lt i hi') = q.support[φ j]'(hφ_lt j hj') := by
      rw [← hφ_eq i hi', ← hφ_eq j hj']
      exact heq
    have hφ_idx_eq : φ i = φ j :=
      (hq_nodup.getElem_inj_iff (hi := hφ_lt i hi') (hj := hφ_lt j hj')).mp hq_eq
    dsimp [φ] at hφ_idx_eq
    split_ifs at hφ_idx_eq <;> omega

/-- Any graph admitting an injective integer labeling under which edges connect only
consecutive labels is acyclic. -/
theorem isAcyclic_of_consecutive_index {V : Type*} (H : SimpleGraph V) (f : V → ℕ)
    (hf_inj : Function.Injective f)
    (hadj : ∀ x y : V, H.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) : H.IsAcyclic := by
  intro v c hc
  let m := c.length
  have hm : 3 ≤ m := hc.three_le_length
  let g : Fin m → V := fun i => c.support[i.val]'(by rw [c.length_support]; omega)
  have hg_inj : Function.Injective g := by
    intro i j hij
    ext
    exact cycle_support_inj_lt_length c hc i.isLt j.isLt hij
  let next : Fin m → Fin m := fun i =>
    ⟨if i.val + 1 < m then i.val + 1 else 0, by split_ifs <;> omega⟩
  let prev : Fin m → Fin m := fun i =>
    ⟨if i.val = 0 then m - 1 else i.val - 1, by split_ifs <;> omega⟩
  have hnext_prev : ∀ i : Fin m, next (prev i) = i := by
    intro i
    ext
    dsimp [next, prev]
    have hi := i.isLt
    split_ifs <;> omega
  have hprev_ne_next : ∀ i : Fin m, prev i ≠ next i := by
    intro i h
    have hv : (prev i).val = (next i).val := congrArg Fin.val h
    dsimp [prev, next] at hv
    have hi := i.isLt
    split_ifs at hv <;> omega
  have hadj_next : ∀ i : Fin m, H.Adj (g i) (g (next i)) := by
    intro i
    have hi := i.isLt
    have hstep : H.Adj (c.support[i.val]'(by rw [c.length_support]; omega))
        (c.support[i.val + 1]'(by rw [c.length_support]; omega)) :=
      walk_adj_support_getElem c i.val (by rw [c.length_support]; omega)
    by_cases hlt : i.val + 1 < m
    · have hgn : g (next i) = c.support[i.val + 1]'(by rw [c.length_support]; omega) := by
        dsimp [g, next]
        simp [hlt]
      rw [hgn]
      exact hstep
    · have heqm : i.val + 1 = c.length := by omega
      have hgn : g (next i) = c.support[0]'(by rw [c.length_support]; omega) := by
        dsimp [g, next]
        simp [hlt]
      have h0 : c.support[0]'(by rw [c.length_support]; omega) = v := walk_support_zero c
      have hlast : c.support[i.val + 1]'(by rw [c.length_support]; omega) = v := by
        simp [heqm]
      rw [hgn, h0, ← hlast]
      exact hstep
  have hne_univ : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let vals : Finset ℕ := Finset.univ.image (fun i : Fin m => f (g i))
  have hvals_ne : vals.Nonempty := hne_univ.image _
  have hmax_mem : vals.max' hvals_ne ∈ vals := Finset.max'_mem vals hvals_ne
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp hmax_mem
  have hmax_le : ∀ j : Fin m, f (g j) ≤ f (g i₀) := by
    intro j
    rw [hi₀]
    exact Finset.le_max' vals (f (g j)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let j₁ := prev i₀
  let j₂ := next i₀
  have hadj1 : H.Adj (g i₀) (g j₁) := by
    have h := hadj_next j₁
    rw [hnext_prev i₀] at h
    exact h.symm
  have hadj2 : H.Adj (g i₀) (g j₂) := hadj_next i₀
  have hle1 : f (g j₁) ≤ f (g i₀) := hmax_le j₁
  have hle2 : f (g j₂) ≤ f (g i₀) := hmax_le j₂
  have heq1 : f (g j₁) + 1 = f (g i₀) := by
    rcases hadj (g i₀) (g j₁) hadj1 with h | h <;> omega
  have heq2 : f (g j₂) + 1 = f (g i₀) := by
    rcases hadj (g i₀) (g j₂) hadj2 with h | h <;> omega
  have hfg_eq : f (g j₁) = f (g j₂) := by omega
  exact hprev_ne_next i₀ (hg_inj (hf_inj hfg_eq))

/-- Every induced path induces an acyclic subgraph on its vertex set. -/
theorem induce_isInducedPath_isAcyclic {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) {l : List α} (hl : G.isInducedPath l) :
    (G.induce (l.toFinset : Set α)).IsAcyclic := by
  let V := (l.toFinset : Set α)
  let idx : V → Fin l.length := fun x =>
    Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_coe.mp x.2)))
  have hidx_get : ∀ x : V, l.get (idx x) = x.1 := fun x =>
    Classical.choose_spec (List.mem_iff_get.mp (List.mem_toFinset.mp (Finset.mem_coe.mp x.2)))
  apply isAcyclic_of_consecutive_index _ (fun x : V => (idx x).val)
  · intro x y hxy
    have hfin : idx x = idx y := Fin.ext hxy
    apply Subtype.ext
    rw [← hidx_get x, ← hidx_get y, hfin]
  · intro x y hxy
    have hadjG : G.Adj (l.get (idx x)) (l.get (idx y)) := by
      rw [hidx_get x, hidx_get y]
      exact hxy
    exact (hl.2 (idx x) (idx y)).mp hadjG

/-- Universal path-forest inequality: `G.path ≤ G.largestInducedForestSize`. -/
theorem path_le_largestInducedForestSize {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : G.path ≤ G.largestInducedForestSize := by
  classical
  rcases Nat.eq_zero_or_pos G.path with h0 | hpos
  · omega
  · obtain ⟨l, hl, hlen⟩ := exists_isInducedPath_of_path_pos G hpos
    have hacyc := induce_isInducedPath_isAcyclic G hl
    have hle := card_le_largestInducedForestSize_of_isAcyclic G l.toFinset hacyc
    rw [List.toFinset_card_of_nodup hl.1, hlen] at hle
    exact hle

/-- Disjoint-edge packing along an induced path: `G.indepNum + G.path / 2 ≤ Fintype.card α`. -/
theorem indepNum_add_path_div_two_le_card {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : G.indepNum + G.path / 2 ≤ Fintype.card α := by
  classical
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rcases Nat.eq_zero_or_pos G.path with h0 | hpos
  · rw [h0, Nat.zero_div, add_zero, ← hI.card_eq]
    exact Finset.card_le_univ I
  · obtain ⟨l, hl, hlen⟩ := exists_isInducedPath_of_path_pos G hpos
    let k := l.length
    let ψ : Fin (k / 2) → α := fun t =>
      let i₀ : Fin k := ⟨2 * t.val, by omega⟩
      let i₁ : Fin k := ⟨2 * t.val + 1, by omega⟩
      if l.get i₀ ∈ I then l.get i₁ else l.get i₀
    have hψ_notMem : ∀ t : Fin (k / 2), ψ t ∉ I := by
      intro t
      let i₀ : Fin k := ⟨2 * t.val, by omega⟩
      let i₁ : Fin k := ⟨2 * t.val + 1, by omega⟩
      have hadj : G.Adj (l.get i₀) (l.get i₁) := (hl.2 i₀ i₁).mpr (Or.inl rfl)
      dsimp [ψ]
      split_ifs with h0mem
      · intro h1mem
        exact hI.isIndepSet (Finset.mem_coe.mpr h0mem) (Finset.mem_coe.mpr h1mem)
          (G.ne_of_adj hadj) hadj
      · exact h0mem
    have hψ_inj : Function.Injective ψ := by
      intro t s hts
      dsimp [ψ] at hts
      split_ifs at hts with ht hs hs
      · have hfin := hl.1.injective_get hts
        have hv : 2 * t.val + 1 = 2 * s.val + 1 := congrArg Fin.val hfin
        ext; omega
      · have hfin := hl.1.injective_get hts
        have hv : 2 * t.val + 1 = 2 * s.val := congrArg Fin.val hfin
        omega
      · have hfin := hl.1.injective_get hts
        have hv : 2 * t.val = 2 * s.val + 1 := congrArg Fin.val hfin
        omega
      · have hfin := hl.1.injective_get hts
        have hv : 2 * t.val = 2 * s.val := congrArg Fin.val hfin
        ext; omega
    have hsub : Finset.univ.image ψ ⊆ Finset.univ \ I := by
      intro x hx
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hψ_notMem t⟩
    have hcard_img : (Finset.univ.image ψ).card = k / 2 := by
      rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_fin]
    have hle_sdiff : k / 2 ≤ (Finset.univ \ I).card := by
      rw [← hcard_img]
      exact Finset.card_le_card hsub
    have hpart : (Finset.univ \ I).card + I.card = Fintype.card α := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    have hk_eq : k = G.path := hlen
    have hI_eq : I.card = G.indepNum := hI.card_eq
    omega

/--
Sharp path threshold theorem (`U202`): WOWII Conjecture 95 holds for every finite connected
simple graph `G` satisfying `G.path ≤ 7`.
-/
theorem conjecture95_holds_of_path_le_seven {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected) (hpath : G.path ≤ 7) :
    (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := by
  have : Nonempty α := hconn.nonempty
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos
  by_cases hcard1 : Fintype.card α = 1
  · have hind_le : G.indepNum ≤ 1 := by
      have h := indepNum_le_card G
      omega
    have hfor_ge : 1 ≤ G.largestInducedForestSize :=
      one_le_largestInducedForestSize_of_nonempty G
    have hpath_le1 : G.path ≤ 1 := by
      have h := path_le_card G
      omega
    have hlog_eq : Real.log (G.path : ℝ) = 0 := by
      have hp01 : G.path = 0 ∨ G.path = 1 := by omega
      rcases hp01 with hp | hp <;> simp [hp, Real.log_zero, Real.log_one]
    rw [hlog_eq, sub_zero]
    have hlt : (((G.indepNum : ℤ) - 1 : ℤ) : ℝ) < (G.largestInducedForestSize : ℝ) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      have h1 : (G.indepNum : ℝ) - 1 ≤ 1 - 1 :=
        sub_le_sub_right (by exact_mod_cast hind_le) 1
      have h2 : (1 : ℝ) - 1 < (1 : ℝ) := by norm_num
      have h3 : (1 : ℝ) ≤ (G.largestInducedForestSize : ℝ) := by exact_mod_cast hfor_ge
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    have hceil : (G.indepNum : ℤ) - 1 < ⌈(G.largestInducedForestSize : ℝ)⌉ :=
      Int.lt_ceil.mpr hlt
    omega
  · have hcard_gt1 : 1 < Fintype.card α := by omega
    have hgap : G.indepNum + 1 ≤ G.largestInducedForestSize :=
      indepNum_add_one_le_largestInducedForestSize G hconn hcard_gt1
    have hlog : Real.log (G.path : ℝ) < 2 := log_lt_two_of_le_seven hpath
    have hlt : (((G.indepNum : ℤ) - 1 : ℤ) : ℝ) <
        (G.largestInducedForestSize : ℝ) - Real.log G.path := by
      have hgap_r : (G.indepNum : ℝ) + 1 ≤ (G.largestInducedForestSize : ℝ) := by
        exact_mod_cast hgap
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, lt_sub_iff_add_lt]
      have h1 : ((G.indepNum : ℝ) - 1) + Real.log (G.path : ℝ) < ((G.indepNum : ℝ) - 1) + 2 :=
        add_lt_add_of_le_of_lt le_rfl hlog
      have h2 : ((G.indepNum : ℝ) - 1) + 2 = (G.indepNum : ℝ) + 1 := by
        have h2eq : (2 : ℝ) = 1 + 1 := by norm_num
        rw [h2eq, ← add_assoc, sub_add_cancel]
      rw [h2] at h1
      exact lt_of_lt_of_le h1 hgap_r
    have hceil : (G.indepNum : ℤ) - 1 <
        ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := Int.lt_ceil.mpr hlt
    omega

/--
Sharp order threshold theorem (`U202`): WOWII Conjecture 95 holds universally for every
finite connected simple graph `G` on `Fintype.card α ≤ 10` vertices.
-/
theorem conjecture95_holds_of_card_le_ten {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected)
    (hcard : Fintype.card α ≤ 10) :
    (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := by
  by_cases hpath7 : G.path ≤ 7
  · exact conjecture95_holds_of_path_le_seven G hconn hpath7
  · have hpath8 : 8 ≤ G.path := by omega
    have hpath10 : G.path ≤ 10 := le_trans (path_le_card G) hcard
    have hpack : G.indepNum + G.path / 2 ≤ Fintype.card α :=
      indepNum_add_path_div_two_le_card G
    have hfor : G.path ≤ G.largestInducedForestSize :=
      path_le_largestInducedForestSize G
    have hgap2 : G.indepNum + 2 ≤ G.largestInducedForestSize := by omega
    have hlog3 : Real.log (G.path : ℝ) < 3 := log_lt_three_of_le_ten hpath10
    have hlt : (((G.indepNum : ℤ) - 1 : ℤ) : ℝ) <
        (G.largestInducedForestSize : ℝ) - Real.log G.path := by
      have hgap2_r : (G.indepNum : ℝ) + 2 ≤ (G.largestInducedForestSize : ℝ) := by
        exact_mod_cast hgap2
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, lt_sub_iff_add_lt]
      have h1 : ((G.indepNum : ℝ) - 1) + Real.log (G.path : ℝ) < ((G.indepNum : ℝ) - 1) + 3 :=
        add_lt_add_of_le_of_lt le_rfl hlog3
      have h2 : ((G.indepNum : ℝ) - 1) + 3 = (G.indepNum : ℝ) + 2 := by
        have h3eq : (3 : ℝ) = 1 + 2 := by norm_num
        rw [h3eq, ← add_assoc, sub_add_cancel]
      rw [h2] at h1
      exact lt_of_lt_of_le h1 hgap2_r
    have hceil : (G.indepNum : ℤ) - 1 <
        ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := Int.lt_ceil.mpr hlt
    omega

end StructuralForestAndPathTheory

section WitnessG11

/-- The 17 undirected edges of the 11-vertex connected counterexample `G11`. -/
def edgePairs11 : List (Fin 11 × Fin 11) :=
  [(0, 6), (0, 7),
   (1, 6), (1, 7), (1, 8), (1, 9),
   (2, 7), (2, 8),
   (3, 8), (3, 9),
   (4, 8), (4, 9),
   (5, 9),
   (6, 10), (7, 10), (8, 10), (9, 10)]

/-- Symmetric adjacency predicate for `G11`. -/
def adj11 (u v : Fin 11) : Bool :=
  decide ((u, v) ∈ edgePairs11) || decide ((v, u) ∈ edgePairs11)

/-- The 11-vertex, 17-edge connected bipartite counterexample graph `G11`. -/
def G11 : SimpleGraph (Fin 11) where
  Adj u v := adj11 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G11.Adj := fun u v => by
  change Decidable (adj11 u v = true)
  infer_instance

/-- Every vertex of `G11` is reachable from vertex `10` in at most two edges. -/
lemma g11_reachable_from_ten (v : Fin 11) : G11.Reachable 10 v :=
  match v with
  | ⟨0, _⟩ => ⟨Walk.cons (by decide : G11.Adj 10 6) (Walk.cons (by decide : G11.Adj 6 0) Walk.nil)⟩
  | ⟨1, _⟩ => ⟨Walk.cons (by decide : G11.Adj 10 6) (Walk.cons (by decide : G11.Adj 6 1) Walk.nil)⟩
  | ⟨2, _⟩ => ⟨Walk.cons (by decide : G11.Adj 10 7) (Walk.cons (by decide : G11.Adj 7 2) Walk.nil)⟩
  | ⟨3, _⟩ => ⟨Walk.cons (by decide : G11.Adj 10 8) (Walk.cons (by decide : G11.Adj 8 3) Walk.nil)⟩
  | ⟨4, _⟩ => ⟨Walk.cons (by decide : G11.Adj 10 8) (Walk.cons (by decide : G11.Adj 8 4) Walk.nil)⟩
  | ⟨5, _⟩ => ⟨Walk.cons (by decide : G11.Adj 10 9) (Walk.cons (by decide : G11.Adj 9 5) Walk.nil)⟩
  | ⟨6, _⟩ => Adj.reachable (by decide : G11.Adj 10 6)
  | ⟨7, _⟩ => Adj.reachable (by decide : G11.Adj 10 7)
  | ⟨8, _⟩ => Adj.reachable (by decide : G11.Adj 10 8)
  | ⟨9, _⟩ => Adj.reachable (by decide : G11.Adj 10 9)
  | ⟨10, _⟩ => Reachable.refl 10
  | ⟨n + 11, h⟩ => absurd h (by omega)

/-- `G11` is connected. -/
theorem g11_connected : G11.Connected :=
  Connected.mk fun u v => (g11_reachable_from_ten u).symm.trans (g11_reachable_from_ten v)

/-- The 7-element independent set `{0, 1, 2, 3, 4, 5, 10}` of `G11`. -/
def indepSet11 : Finset (Fin 11) := {0, 1, 2, 3, 4, 5, 10}

theorem g11_seven_le_indepNum : 7 ≤ G11.indepNum := by
  have hind : G11.IsIndepSet (indepSet11 : Set (Fin 11)) := by
    intro u hu v hv hne
    have hu' : u ∈ indepSet11 := Finset.mem_coe.mp hu
    have hv' : v ∈ indepSet11 := Finset.mem_coe.mp hv
    revert hu' hv' hne
    revert u v
    decide
  have hle := hind.card_le_indepNum
  have hcard : indepSet11.card = 7 := by decide
  omega

/-- The 8-vertex induced path `[6, 0, 7, 2, 8, 4, 9, 5]` of `G11`. -/
def pathList11 : List (Fin 11) := [6, 0, 7, 2, 8, 4, 9, 5]

theorem g11_eight_le_path : 8 ≤ G11.path := by
  have hpath : G11.isInducedPath pathList11 := by
    refine ⟨by decide, ?_⟩
    intro i j
    revert i j
    decide
  have hle := length_le_path_of_isInducedPath G11 pathList11 hpath
  simpa [pathList11] using hle

/-- Any 4-cycle `a - b - c - d - a` with `a ≠ c` and `b ≠ d` certifies non-acyclicity. -/
lemma not_isAcyclic_of_four_cycle {V : Type*} (H : SimpleGraph V)
    (a b c d : V) (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (h4 : H.Adj d a) :
    ¬H.IsAcyclic := by
  intro hacyc
  have hab : a ≠ b := H.ne_of_adj h1
  have hbc : b ≠ c := H.ne_of_adj h2
  have hcd : c ≠ d := H.ne_of_adj h3
  have hda : d ≠ a := H.ne_of_adj h4
  let p : H.Walk a a := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))
  have hne_sym : ∀ {x y z w : V}, (x = z ∧ y = w → False) → (x = w ∧ y = z → False) →
      s(x, y) ≠ s(z, w) := by
    intro x y z w hfirst hsecond heq
    rcases Sym2.eq_iff.mp heq with h | h
    · exact hfirst h
    · exact hsecond h
  have he12 : s(a, b) ≠ s(b, c) := hne_sym (fun h => hab h.1) (fun h => hac h.1)
  have he13 : s(a, b) ≠ s(c, d) := hne_sym (fun h => hac h.1) (fun h => hbc h.2)
  have he14 : s(a, b) ≠ s(d, a) := hne_sym (fun h => hda h.1.symm) (fun h => hbd h.2)
  have he23 : s(b, c) ≠ s(c, d) := hne_sym (fun h => hbc h.1) (fun h => hbd h.1)
  have he24 : s(b, c) ≠ s(d, a) := hne_sym (fun h => hbd h.1) (fun h => hab h.1.symm)
  have he34 : s(c, d) ≠ s(d, a) := hne_sym (fun h => hcd h.1) (fun h => hac h.1.symm)
  have htrail : p.IsTrail := by
    rw [Walk.isTrail_def]
    change [s(a, b), s(b, c), s(c, d), s(d, a)].Nodup
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | hmem2
      · exact he12 h
      · rcases List.mem_cons.mp hmem2 with h | hmem3
        · exact he13 h
        · exact he14 (List.mem_singleton.mp hmem3)
    · intro hmem
      rcases List.mem_cons.mp hmem with h | hmem2
      · exact he23 h
      · exact he24 (List.mem_singleton.mp hmem2)
    · intro hmem
      exact he34 (List.mem_singleton.mp hmem)
  have hsupp : p.support.tail.Nodup := by
    change [b, c, d, a].Nodup
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, ?_, List.nodup_singleton _⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | hmem2
      · exact hbc h
      · rcases List.mem_cons.mp hmem2 with h | hmem3
        · exact hbd h
        · exact hab (List.mem_singleton.mp hmem3).symm
    · intro hmem
      rcases List.mem_cons.mp hmem with h | hmem2
      · exact hcd h
      · exact hac (List.mem_singleton.mp hmem2).symm
    · intro hmem
      exact hda (List.mem_singleton.mp hmem)
  have hcyc : p.IsCycle := (Walk.isCycle_def p).mpr ⟨htrail, by simp [p], hsupp⟩
  exact hacyc p hcyc

lemma not_induce_isAcyclic_of_four_cycle {α : Type*} (G : SimpleGraph α) (s : Finset α)
    (a b c d : α) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) :
    ¬(G.induce (s : Set α)).IsAcyclic :=
  not_isAcyclic_of_four_cycle (G.induce (s : Set α))
    ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩
    ⟨c, Finset.mem_coe.mpr hc⟩ ⟨d, Finset.mem_coe.mpr hd⟩
    (fun h => hac (congrArg Subtype.val h))
    (fun h => hbd (congrArg Subtype.val h))
    h1 h2 h3 h4

private lemma not_three_notMem_of_nine_le_card {s : Finset (Fin 11)} (hs : 9 ≤ s.card)
    (x y z : Fin 11) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∉ s) (hy : y ∉ s) (hz : z ∉ s) : False := by
  have hcomp : (Finset.univ \ s).card + s.card = 11 := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  have hsub : ({x, y, z} : Finset (Fin 11)) ⊆ Finset.univ \ s := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩
  have h3 : ({x, y, z} : Finset (Fin 11)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]),
        Finset.card_singleton]
  have hle : ({x, y, z} : Finset (Fin 11)).card ≤ (Finset.univ \ s).card :=
    Finset.card_le_card hsub
  omega

/-- Structural pigeonhole upper bound: every acyclic induced subgraph of `G11` has at most
8 vertices. -/
theorem g11_induce_acyclic_card_le_eight (s : Finset (Fin 11))
    (hs : (G11.induce (s : Set (Fin 11))).IsAcyclic) : s.card ≤ 8 := by
  by_contra! hgt
  have h9 : 9 ≤ s.card := by omega
  have hw1 : ∃ w₁ : Fin 11, (w₁ = 3 ∨ w₁ = 4 ∨ w₁ = 8 ∨ w₁ = 9) ∧ w₁ ∉ s := by
    by_contra! hall
    exact not_induce_isAcyclic_of_four_cycle G11 s 3 8 4 9
      (hall 3 (by simp)) (hall 8 (by simp)) (hall 4 (by simp)) (hall 9 (by simp))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs
  obtain ⟨w₁, hw1_in, hw1_not⟩ := hw1
  have hne_w1 : ∀ u : Fin 11, u ≠ 3 → u ≠ 4 → u ≠ 8 → u ≠ 9 → w₁ ≠ u := by
    intro u h3 h4 h8 h9 hwu
    rcases hw1_in with rfl | rfl | rfl | rfl
    · exact h3 hwu.symm
    · exact h4 hwu.symm
    · exact h8 hwu.symm
    · exact h9 hwu.symm
  have hb_star : ∃ b : Fin 11, (b = 8 ∨ b = 9) ∧ b ∈ s := by
    by_cases h8 : (8 : Fin 11) ∈ s
    · exact ⟨8, Or.inl rfl, h8⟩
    · by_cases h9s : (9 : Fin 11) ∈ s
      · exact ⟨9, Or.inr rfl, h9s⟩
      · have hmem : ∀ u : Fin 11, u ≠ 8 → u ≠ 9 → u ∈ s := by
          intro u hu8 hu9
          by_contra hnu
          exact not_three_notMem_of_nine_le_card h9 8 9 u (by decide) hu8.symm hu9.symm h8 h9s hnu
        exact False.elim (not_induce_isAcyclic_of_four_cycle G11 s 0 6 1 7
          (hmem 0 (by decide) (by decide)) (hmem 6 (by decide) (by decide))
          (hmem 1 (by decide) (by decide)) (hmem 7 (by decide) (by decide))
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs)
  obtain ⟨b, hb_or, hb_mem⟩ := hb_star
  by_cases h6 : (6 : Fin 11) ∈ s
  · by_cases h7 : (7 : Fin 11) ∈ s
    · by_cases h0 : (0 : Fin 11) ∈ s
      · by_cases h1 : (1 : Fin 11) ∈ s
        · exact not_induce_isAcyclic_of_four_cycle G11 s 0 6 1 7
            h0 h6 h1 h7 (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) hs
        · have h10 : (10 : Fin 11) ∈ s := by
            by_contra h10n
            exact not_three_notMem_of_nine_le_card h9 w₁ 1 10
              (hne_w1 1 (by decide) (by decide) (by decide) (by decide))
              (hne_w1 10 (by decide) (by decide) (by decide) (by decide))
              (by decide) hw1_not h1 h10n
          exact not_induce_isAcyclic_of_four_cycle G11 s 0 6 10 7
            h0 h6 h10 h7 (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) hs
      · have h1 : (1 : Fin 11) ∈ s := by
          by_contra h1n
          exact not_three_notMem_of_nine_le_card h9 w₁ 0 1
            (hne_w1 0 (by decide) (by decide) (by decide) (by decide))
            (hne_w1 1 (by decide) (by decide) (by decide) (by decide))
            (by decide) hw1_not h0 h1n
        have h10 : (10 : Fin 11) ∈ s := by
          by_contra h10n
          exact not_three_notMem_of_nine_le_card h9 w₁ 0 10
            (hne_w1 0 (by decide) (by decide) (by decide) (by decide))
            (hne_w1 10 (by decide) (by decide) (by decide) (by decide))
            (by decide) hw1_not h0 h10n
        exact not_induce_isAcyclic_of_four_cycle G11 s 1 6 10 7
          h1 h6 h10 h7 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) hs
    · have h1 : (1 : Fin 11) ∈ s := by
        by_contra h1n
        exact not_three_notMem_of_nine_le_card h9 w₁ 7 1
          (hne_w1 7 (by decide) (by decide) (by decide) (by decide))
          (hne_w1 1 (by decide) (by decide) (by decide) (by decide))
          (by decide) hw1_not h7 h1n
      have h10 : (10 : Fin 11) ∈ s := by
        by_contra h10n
        exact not_three_notMem_of_nine_le_card h9 w₁ 7 10
          (hne_w1 7 (by decide) (by decide) (by decide) (by decide))
          (hne_w1 10 (by decide) (by decide) (by decide) (by decide))
          (by decide) hw1_not h7 h10n
      rcases hb_or with rfl | rfl
      · exact not_induce_isAcyclic_of_four_cycle G11 s 1 6 10 8
          h1 h6 h10 hb_mem (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) hs
      · exact not_induce_isAcyclic_of_four_cycle G11 s 1 6 10 9
          h1 h6 h10 hb_mem (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) hs
  · have h7 : (7 : Fin 11) ∈ s := by
      by_contra h7n
      exact not_three_notMem_of_nine_le_card h9 w₁ 6 7
        (hne_w1 6 (by decide) (by decide) (by decide) (by decide))
        (hne_w1 7 (by decide) (by decide) (by decide) (by decide))
        (by decide) hw1_not h6 h7n
    have h1 : (1 : Fin 11) ∈ s := by
      by_contra h1n
      exact not_three_notMem_of_nine_le_card h9 w₁ 6 1
        (hne_w1 6 (by decide) (by decide) (by decide) (by decide))
        (hne_w1 1 (by decide) (by decide) (by decide) (by decide))
        (by decide) hw1_not h6 h1n
    have h10 : (10 : Fin 11) ∈ s := by
      by_contra h10n
      exact not_three_notMem_of_nine_le_card h9 w₁ 6 10
        (hne_w1 6 (by decide) (by decide) (by decide) (by decide))
        (hne_w1 10 (by decide) (by decide) (by decide) (by decide))
        (by decide) hw1_not h6 h10n
    rcases hb_or with rfl | rfl
    · exact not_induce_isAcyclic_of_four_cycle G11 s 1 7 10 8
        h1 h7 h10 hb_mem (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hs
    · exact not_induce_isAcyclic_of_four_cycle G11 s 1 7 10 9
        h1 h7 h10 hb_mem (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hs

theorem g11_largestInducedForestSize_le_eight : G11.largestInducedForestSize ≤ 8 :=
  largestInducedForestSize_le_of_forall G11 8 g11_induce_acyclic_card_le_eight

theorem g11_path_eq_eight : G11.path = 8 := by
  have h1 := g11_eight_le_path
  have h2 := path_le_largestInducedForestSize G11
  have h3 := g11_largestInducedForestSize_le_eight
  omega

theorem g11_largestInducedForestSize_eq_eight : G11.largestInducedForestSize = 8 := by
  have h1 := g11_eight_le_path
  have h2 := path_le_largestInducedForestSize G11
  have h3 := g11_largestInducedForestSize_le_eight
  omega

theorem g11_indepNum_eq_seven : G11.indepNum = 7 := by
  have h1 := g11_seven_le_indepNum
  have h2 := indepNum_add_path_div_two_le_card G11
  have h3 := g11_path_eq_eight
  have hcard : Fintype.card (Fin 11) = 11 := Fintype.card_fin 11
  omega

theorem g11_ceil_rhs_eq_six :
    ⌈(G11.largestInducedForestSize : ℝ) - Real.log G11.path⌉ = 6 := by
  rw [g11_largestInducedForestSize_eq_eight, g11_path_eq_eight]
  have hlog_gt : (2 : ℝ) < Real.log ((8 : ℕ) : ℝ) := two_lt_log_of_eight_le (by decide)
  have hlog_lt : Real.log ((8 : ℕ) : ℝ) < 3 := log_lt_three_of_le_ten (by decide)
  have hle6 : ⌈((8 : ℕ) : ℝ) - Real.log ((8 : ℕ) : ℝ)⌉ ≤ 6 := by
    rw [Int.ceil_le]
    have hsub : ((8 : ℕ) : ℝ) - Real.log ((8 : ℕ) : ℝ) < ((8 : ℕ) : ℝ) - 2 :=
      sub_lt_sub_left hlog_gt _
    exact le_trans hsub.le (by norm_num)
  have hgt5 : (5 : ℤ) < ⌈((8 : ℕ) : ℝ) - Real.log ((8 : ℕ) : ℝ)⌉ := by
    rw [Int.lt_ceil]
    have hsub : ((8 : ℕ) : ℝ) - 3 < ((8 : ℕ) : ℝ) - Real.log ((8 : ℕ) : ℝ) :=
      sub_lt_sub_left hlog_lt _
    exact lt_of_le_of_lt (by norm_num) hsub
  omega

theorem g11_violates_conjecture95 :
    ¬ ((G11.indepNum : ℤ) ≤ ⌈(G11.largestInducedForestSize : ℝ) - Real.log G11.path⌉) := by
  rw [g11_indepNum_eq_seven, g11_ceil_rhs_eq_six]
  omega

end WitnessG11

open scoped Classical in
/--
WOWII Conjecture 95 (`FormalConjectures/WrittenOnTheWallII/GraphConjecture95.lean`,
upstream HEAD `a7990fd952c136995473b4196aeb42fbe4eed81b`, blob SHA
`f1356847afefa3459a3cc09071d8d3dbcf977540`):
Refutes the claim that for every simple connected graph `G`,
`indepNum G <= ceil(largestInducedForestSize G - log(path G))`.
-/
theorem conjecture95 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected →
      (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log G.path⌉ := by
  intro hall
  exact g11_violates_conjecture95 (hall (Fin 11) G11 g11_connected)

open scoped Classical in
/-- Sharp extremal order dichotomy (`n_min = 11`): Conjecture 95 holds for every connected
simple graph on at most 10 vertices, and fails on the 11-vertex connected graph `G11`. -/
theorem minimum_counterexample_order_eleven :
    (∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → Fintype.card α ≤ 10 →
      (G.indepNum : ℤ) ≤ ⌈(G.largestInducedForestSize : ℝ) - Real.log (SimpleGraph.path G)⌉) ∧
    (G11.Connected ∧
      ¬ ((G11.indepNum : ℤ) ≤
        ⌈(G11.largestInducedForestSize : ℝ) - Real.log (SimpleGraph.path G11)⌉)) :=
  ⟨fun _ _ _ G _ hconn hcard => conjecture95_holds_of_card_le_ten G hconn hcard,
   g11_connected, g11_violates_conjecture95⟩

end WrittenOnTheWallII.GraphConjecture95
