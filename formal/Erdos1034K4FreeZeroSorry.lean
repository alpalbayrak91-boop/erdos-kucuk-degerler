/-
Copyright 2026 AlpLab Bulut. All rights reserved.
Released under Apache 2.0 license.
Universal symbolic proof of Erdos1034.erdos_1034.variants.k4_free
(Ma-Tang 2025 / Erdos-Laskar tripartite cyclic-shift construction): for every eps > 0
and all sufficiently large n, there exists a K4-free graph G on Fin n with > n^2/4 edges
in which every triangle T has at most (2*sqrt 3 - 3 + eps)*n vertices joined to >= 2 vertices of T.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Finset

namespace Erdos1034

/--
`JoinedToTwo G T Y` holds when every vertex of `Y` is joined to at least two (distinct)
vertices of `T`.
-/
def JoinedToTwo {V : Type*} (G : SimpleGraph V) (T Y : Finset V) : Prop :=
  ∀ y ∈ Y, ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj y u ∧ G.Adj y v

section K4FreeConstruction

/-- Adjacency relation for the K4-free tripartite construction on `Fin n` with parts
`A1 = [0, a)`, `A2 = [a, a + b)`, `B = [a + b, n)`. -/
def elAdj (n a b r : ℕ) (u v : Fin n) : Prop :=
  (u.val < a + b ∧ a + b ≤ v.val) ∨
  (a + b ≤ u.val ∧ v.val < a + b) ∨
  (u.val < a ∧ a ≤ v.val ∧ v.val < a + b ∧ (v.val - a + (b - u.val)) % b < r) ∨
  (v.val < a ∧ a ≤ u.val ∧ u.val < a + b ∧ (u.val - a + (b - v.val)) % b < r)

/-- The K4-free tripartite graph on `Fin n`. -/
def elGraph (n a b r : ℕ) : SimpleGraph (Fin n) where
  Adj := elAdj n a b r
  symm := ⟨fun _ _ h => by
    unfold elAdj at h ⊢
    rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h => by
    unfold elAdj at h
    rcases h with h | h | h | h <;> omega⟩

private lemma mod_shift_cancel {b x j : ℕ} (hx : x < b) (hj : j < b) :
    ((x + j) % b + (b - x)) % b = j := by
  have h1 : ((x + j) % b + (b - x)) % b = (x + j + (b - x)) % b := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : x + j + (b - x) = j + b := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma mod_shift_inv {b x y : ℕ} (hx : x < b) (hy : y < b) :
    (x + (y + (b - x)) % b) % b = y := by
  have h1 : (x + (y + (b - x)) % b) % b = (x + (y + (b - x))) % b := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : x + (y + (b - x)) = y + b := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private lemma sub_mod_inj {b v1 v2 : ℕ} (hv1 : v1 < b) (hv2 : v2 < b)
    (h : (b - v1) % b = (b - v2) % b) : v1 = v2 := by
  by_cases h1 : v1 = 0
  · subst h1
    simp only [Nat.sub_zero, Nat.mod_self] at h
    by_cases h2 : v2 = 0
    · exact h2.symm
    · have hlt : b - v2 < b := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
  · by_cases h2 : v2 = 0
    · subst h2
      simp only [Nat.sub_zero, Nat.mod_self] at h
      have hlt : b - v1 < b := by omega
      rw [Nat.mod_eq_of_lt hlt] at h
      omega
    · have hlt1 : b - v1 < b := by omega
      have hlt2 : b - v2 < b := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h
      omega

private lemma card_filter_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun v : Fin n => v.val < k)).card = k := by
  have hfin : k = (Finset.univ : Finset (Fin k)).card := by simp
  conv_rhs => rw [hfin]
  refine Finset.card_bij (fun (v : Fin n) hv => ⟨v.val, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u _ v _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j _
    have hj := j.isLt
    refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, ?_⟩
    rfl

private lemma card_filter_ge (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun v : Fin n => k ≤ v.val)).card = n - k := by
  have hfin : n - k = (Finset.univ : Finset (Fin (n - k))).card := by simp
  conv_rhs => rw [hfin]
  refine Finset.card_bij
    (fun (v : Fin n) hv => ⟨v.val - k, by have := v.isLt; have := (Finset.mem_filter.mp hv).2; omega⟩)
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u hu v hv h
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hval : u.val - k = v.val - k := Fin.mk.inj h
    exact Fin.ext (by omega)
  · intro j _
    have hj := j.isLt
    refine ⟨⟨k + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
    ext; dsimp; omega

private lemma card_filter_interval (n a b : ℕ) (hab : a + b ≤ n) :
    (Finset.univ.filter (fun v : Fin n => a ≤ v.val ∧ v.val < a + b)).card = b := by
  have hfin : b = (Finset.univ : Finset (Fin b)).card := by simp
  conv_rhs => rw [hfin]
  refine Finset.card_bij
    (fun (v : Fin n) hv => ⟨v.val - a, by have := (Finset.mem_filter.mp hv).2; omega⟩)
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u hu v hv h
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hval : u.val - a = v.val - a := Fin.mk.inj h
    exact Fin.ext (by omega)
  · intro j _
    have hj := j.isLt
    refine ⟨⟨a + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
    ext; dsimp; omega

private lemma card_A1_in_A2 {n a b r : ℕ} (hab : a ≤ b) (hkn : a + b ≤ n) (hra : r ≤ a)
    (x : Fin n) (hx : x.val < a) :
    (Finset.univ.filter (fun v : Fin n =>
      a ≤ v.val ∧ v.val < a + b ∧ (v.val - a + (b - x.val)) % b < r)).card = r := by
  have hfin : r = (Finset.univ : Finset (Fin r)).card := by simp
  conv_rhs => rw [hfin]
  refine Finset.card_bij
    (fun (v : Fin n) hv => ⟨(v.val - a + (b - x.val)) % b, (Finset.mem_filter.mp hv).2.2.2⟩)
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro u hu v hv h
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hmod : (u.val - a + (b - x.val)) % b = (v.val - a + (b - x.val)) % b :=
      Fin.mk.inj h
    have h1 := mod_shift_inv (b := b) (x := x.val) (y := u.val - a) (by omega) (by omega)
    have h2 := mod_shift_inv (b := b) (x := x.val) (y := v.val - a) (by omega) (by omega)
    rw [hmod] at h1
    exact Fin.ext (by omega)
  · intro j _
    have hj := j.isLt
    have hb : 0 < b := by omega
    have hmod_lt : (x.val + j.val) % b < b := Nat.mod_lt _ hb
    refine ⟨⟨a + (x.val + j.val) % b, by omega⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega, ?_⟩
      dsimp only
      have hsub : a + (x.val + j.val) % b - a = (x.val + j.val) % b := by omega
      rw [hsub, mod_shift_cancel (by omega) (by omega)]
      exact hj
    · ext
      dsimp only
      have hsub : a + (x.val + j.val) % b - a = (x.val + j.val) % b := by omega
      rw [hsub, mod_shift_cancel (by omega) (by omega)]

private lemma card_A2_in_A1_le {n a b r : ℕ} (hab : a ≤ b) (hr : 0 < r)
    (y : Fin n) (hy1 : a ≤ y.val) (hy2 : y.val < a + b) :
    (Finset.univ.filter (fun v : Fin n =>
      v.val < a ∧ (y.val - a + (b - v.val)) % b < r)).card ≤ r := by
  have hfin : r = (Finset.univ : Finset (Fin r)).card := by simp
  conv_rhs => rw [hfin]
  let f : Fin n → Fin r := fun v =>
    if h : (y.val - a + (b - v.val)) % b < r then ⟨(y.val - a + (b - v.val)) % b, h⟩
    else ⟨0, hr⟩
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  intro u hu v hv hEq
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  have hval : (y.val - a + (b - u.val)) % b = (y.val - a + (b - v.val)) % b := by
    have h1 : (f u).val = (f v).val := congrArg Fin.val hEq
    simp only [f, hu'.2, hv'.2, ↓reduceDIte] at h1
    exact h1
  have hadd : ((y.val - a + (b - u.val)) % b + (b - (y.val - a))) % b =
      ((y.val - a + (b - v.val)) % b + (b - (y.val - a))) % b := by rw [hval]
  have hsimp : ∀ w : ℕ, ((y.val - a + (b - w)) % b + (b - (y.val - a))) % b = (b - w) % b := by
    intro w
    have h1 : ((y.val - a + (b - w)) % b + (b - (y.val - a))) % b =
        (y.val - a + (b - w) + (b - (y.val - a))) % b := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : y.val - a + (b - w) + (b - (y.val - a)) = (b - w) + b := by omega
    rw [h2, Nat.add_mod_right]
  rw [hsimp u.val, hsimp v.val] at hadd
  exact Fin.ext (sub_mod_inj (by omega) (by omega) hadd)

open scoped Classical in
private lemma degree_B {n a b r : ℕ} (hkn : a + b ≤ n) (z : Fin n) (hz : a + b ≤ z.val) :
    (elGraph n a b r).degree z = a + b := by
  rw [SimpleGraph.degree]
  have hset : (elGraph n a b r).neighborFinset z =
      Finset.univ.filter (fun v : Fin n => v.val < a + b) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [elGraph, elAdj, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rcases h with h | h | h | h <;> omega
    · intro h; exact Or.inr (Or.inl ⟨hz, h⟩)
  rw [hset]
  exact card_filter_lt n (a + b) hkn

open scoped Classical in
private lemma degree_A1 {n a b r : ℕ} (hab : a ≤ b) (hkn : a + b ≤ n) (hra : r ≤ a)
    (x : Fin n) (hx : x.val < a) :
    (elGraph n a b r).degree x = (n - (a + b)) + r := by
  rw [SimpleGraph.degree]
  have hset : (elGraph n a b r).neighborFinset x =
      (Finset.univ.filter (fun v : Fin n => a + b ≤ v.val)) ∪
      (Finset.univ.filter (fun v : Fin n =>
        a ≤ v.val ∧ v.val < a + b ∧ (v.val - a + (b - x.val)) % b < r)) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [elGraph, elAdj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rcases h with h | h | h | h
      · exact Or.inl h.2
      · omega
      · exact Or.inr ⟨h.2.1, h.2.2.1, h.2.2.2⟩
      · omega
    · intro h; rcases h with h | h
      · exact Or.inl ⟨by omega, h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hx, h.1, h.2.1, h.2.2⟩))
  have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n => a + b ≤ v.val))
      (Finset.univ.filter (fun v : Fin n =>
        a ≤ v.val ∧ v.val < a + b ∧ (v.val - a + (b - x.val)) % b < r)) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2; omega
  rw [hset, Finset.card_union_of_disjoint hdisj, card_filter_ge n (a + b) hkn,
    card_A1_in_A2 hab hkn hra x hx]

open scoped Classical in
private lemma degree_A2_eq {n a b r : ℕ}
    (hkn : a + b ≤ n) (y : Fin n) (hy1 : a ≤ y.val) (hy2 : y.val < a + b) :
    (elGraph n a b r).degree y =
      (n - (a + b)) +
      (Finset.univ.filter (fun v : Fin n =>
        v.val < a ∧ (y.val - a + (b - v.val)) % b < r)).card := by
  rw [SimpleGraph.degree]
  have hset : (elGraph n a b r).neighborFinset y =
      (Finset.univ.filter (fun v : Fin n => a + b ≤ v.val)) ∪
      (Finset.univ.filter (fun v : Fin n =>
        v.val < a ∧ (y.val - a + (b - v.val)) % b < r)) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    simp only [elGraph, elAdj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rcases h with h | h | h | h
      · exact Or.inl h.2
      · omega
      · omega
      · exact Or.inr ⟨h.1, h.2.2.2⟩
    · intro h; rcases h with h | h
      · exact Or.inl ⟨hy2, h⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, hy1, hy2, h.2⟩))
  have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n => a + b ≤ v.val))
      (Finset.univ.filter (fun v : Fin n =>
        v.val < a ∧ (y.val - a + (b - v.val)) % b < r)) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2; omega
  rw [hset, Finset.card_union_of_disjoint hdisj, card_filter_ge n (a + b) hkn]

open scoped Classical in
private lemma card_edgeFinset_elGraph {n a b r : ℕ} (hab : a ≤ b) (hkn : a + b ≤ n) (hra : r ≤ a) :
    #(elGraph n a b r).edgeFinset = (a + b) * (n - (a + b)) + a * r := by
  have hshake := (elGraph n a b r).sum_degrees_eq_twice_card_edges
  let A1 : Finset (Fin n) := Finset.univ.filter (fun v => v.val < a)
  let A2 : Finset (Fin n) := Finset.univ.filter (fun v => a ≤ v.val ∧ v.val < a + b)
  let B : Finset (Fin n) := Finset.univ.filter (fun v => a + b ≤ v.val)
  have hpart : (Finset.univ : Finset (Fin n)) = A1 ∪ A2 ∪ B := by
    ext v
    simp only [A1, A2, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    omega
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
  have hdisj12B : Disjoint (A1 ∪ A2) B := by
    rw [Finset.disjoint_left]
    intro v hv hB
    simp only [A1, A2, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv hB
    omega
  have hsum_split : ∑ v : Fin n, (elGraph n a b r).degree v =
      (∑ v ∈ A1, (elGraph n a b r).degree v) +
      (∑ v ∈ A2, (elGraph n a b r).degree v) +
      (∑ v ∈ B, (elGraph n a b r).degree v) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj12B, Finset.sum_union hdisj12]
  have hsumB : ∑ v ∈ B, (elGraph n a b r).degree v = (n - (a + b)) * (a + b) := by
    rw [Finset.sum_congr rfl (fun v hv => degree_B hkn v (Finset.mem_filter.mp hv).2)]
    rw [Finset.sum_const, smul_eq_mul, card_filter_ge n (a + b) hkn]
  have hsumA1 : ∑ v ∈ A1, (elGraph n a b r).degree v = a * ((n - (a + b)) + r) := by
    rw [Finset.sum_congr rfl (fun v hv => degree_A1 hab hkn hra v (Finset.mem_filter.mp hv).2)]
    rw [Finset.sum_const, smul_eq_mul, card_filter_lt n a (by omega)]
  have hdouble : ∑ y ∈ A2, (Finset.univ.filter (fun x : Fin n =>
      x.val < a ∧ (y.val - a + (b - x.val)) % b < r)).card = a * r := by
    have h1 : ∀ y ∈ A2, (Finset.univ.filter (fun x : Fin n =>
        x.val < a ∧ (y.val - a + (b - x.val)) % b < r)).card =
        ∑ x ∈ A1, if (y.val - a + (b - x.val)) % b < r then 1 else 0 := by
      intro y _
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
    have hstep1 : (∑ y ∈ A2, (Finset.univ.filter (fun x : Fin n =>
        x.val < a ∧ (y.val - a + (b - x.val)) % b < r)).card) =
        ∑ y ∈ A2, ∑ x ∈ A1, if (y.val - a + (b - x.val)) % b < r then 1 else 0 :=
      Finset.sum_congr rfl h1
    rw [hstep1, Finset.sum_comm]
    have h2 : ∀ x ∈ A1, (∑ y ∈ A2, if (y.val - a + (b - x.val)) % b < r then 1 else 0) = r := by
      intro x hx
      rw [← Finset.card_filter]
      have hfeq : A2.filter (fun y => (y.val - a + (b - x.val)) % b < r) =
          Finset.univ.filter (fun y : Fin n =>
            a ≤ y.val ∧ y.val < a + b ∧ (y.val - a + (b - x.val)) % b < r) := by
        ext y
        simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      rw [hfeq]
      exact card_A1_in_A2 hab hkn hra x (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, card_filter_lt n a (by omega)]
  have hsumA2 : ∑ y ∈ A2, (elGraph n a b r).degree y = b * (n - (a + b)) + a * r := by
    have hdeg : ∀ y ∈ A2, (elGraph n a b r).degree y = (n - (a + b)) +
        (Finset.univ.filter (fun x : Fin n =>
          x.val < a ∧ (y.val - a + (b - x.val)) % b < r)).card := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      exact degree_A2_eq hkn y hy'.1 hy'.2
    rw [Finset.sum_congr rfl hdeg, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      card_filter_interval n a b hkn, hdouble]
  have htotal : 2 * #(elGraph n a b r).edgeFinset = 2 * ((a + b) * (n - (a + b)) + a * r) := by
    rw [← hshake, hsum_split, hsumA1, hsumA2, hsumB]
    set m := n - (a + b)
    ring
  omega

private def partNum (a b : ℕ) (v : Fin n) : ℕ :=
  if v.val < a then 0 else if v.val < a + b then 1 else 2

private lemma partNum_lt_three (a b : ℕ) (v : Fin n) : partNum a b v < 3 := by
  unfold partNum; split_ifs <;> omega

private lemma partNum_ne_of_adj {n a b r : ℕ} {u v : Fin n} (h : (elGraph n a b r).Adj u v) :
    partNum a b u ≠ partNum a b v := by
  unfold partNum
  change elAdj n a b r u v at h
  unfold elAdj at h
  rcases h with h | h | h | h <;> (split_ifs <;> omega)

private lemma elGraph_cliqueFree_four (n a b r : ℕ) : (elGraph n a b r).CliqueFree 4 := by
  intro t ht
  let f : Fin n → Fin 3 := fun v => ⟨partNum a b v, partNum_lt_three a b v⟩
  have hlt : (Finset.univ : Finset (Fin 3)).card < t.card := by
    rw [ht.card_eq]; simp
  obtain ⟨u, hu, v, hv, huv, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun x _ => Finset.mem_univ (f x))
  have hpart : partNum a b u = partNum a b v := congrArg Fin.val heq
  exact partNum_ne_of_adj (ht.isClique hu hv huv) hpart

private lemma triangle_has_all_parts {n a b r : ℕ} {T : Finset (Fin n)}
    (hT : (elGraph n a b r).IsNClique 3 T) :
    ∃ x0 ∈ T, ∃ x1 ∈ T, ∃ x2 ∈ T,
      x0.val < a ∧ (a ≤ x1.val ∧ x1.val < a + b) ∧ a + b ≤ x2.val ∧
      T = {x0, x1, x2} := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hT.card_eq
  have hcl := hT.isClique
  have hp_uv := partNum_ne_of_adj (hcl (by simp) (by simp) huv)
  have hp_uw := partNum_ne_of_adj (hcl (by simp) (by simp) huw)
  have hp_vw := partNum_ne_of_adj (hcl (by simp) (by simp) hvw)
  have hlu := partNum_lt_three a b u
  have hlv := partNum_lt_three a b v
  have hlw := partNum_lt_three a b w
  have hval_of_part : ∀ x : Fin n,
      (partNum a b x = 0 → x.val < a) ∧
      (partNum a b x = 1 → a ≤ x.val ∧ x.val < a + b) ∧
      (partNum a b x = 2 → a + b ≤ x.val) := by
    intro x; unfold partNum
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; split_ifs at h <;> omega)
  -- Find which of u, v, w has partNum 0, 1, 2
  have hex : ∀ p : ℕ, p < 3 → ∃ x ∈ ({u, v, w} : Finset (Fin n)), partNum a b x = p := by
    intro p hp
    by_cases h1 : partNum a b u = p
    · exact ⟨u, by simp, h1⟩
    · by_cases h2 : partNum a b v = p
      · exact ⟨v, by simp, h2⟩
      · exact ⟨w, by simp, by omega⟩
  obtain ⟨x0, hx0, hp0⟩ := hex 0 (by omega)
  obtain ⟨x1, hx1, hp1⟩ := hex 1 (by omega)
  obtain ⟨x2, hx2, hp2⟩ := hex 2 (by omega)
  refine ⟨x0, hx0, x1, hx1, x2, hx2, (hval_of_part x0).1 hp0, (hval_of_part x1).2.1 hp1,
    (hval_of_part x2).2.2 hp2, ?_⟩
  have hsub : ({x0, x1, x2} : Finset (Fin n)) ⊆ {u, v, w} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hne01 : x0 ≠ x1 := fun h => by rw [h] at hp0; omega
  have hne02 : x0 ≠ x2 := fun h => by rw [h] at hp0; omega
  have hne12 : x1 ≠ x2 := fun h => by rw [h] at hp1; omega
  have hcard : ({x0, x1, x2} : Finset (Fin n)).card = ({u, v, w} : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
      Finset.card_pair hne12,
      Finset.card_insert_of_notMem (by simp [huv, huw]),
      Finset.card_pair hvw]
  exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)).symm

private lemma joinedToTwo_card_le {n a b r : ℕ} (hab : a ≤ b) (hkn : a + b ≤ n)
    (hr : 0 < r) (hra : r ≤ a) {T Y : Finset (Fin n)}
    (hT : (elGraph n a b r).IsNClique 3 T) (hY : JoinedToTwo (elGraph n a b r) T Y) :
    Y.card ≤ (n - (a + b)) + 2 * r := by
  obtain ⟨x0, _, x1, _, x2, _, hx0, ⟨hx1a, hx1b⟩, hx2, hTeq⟩ := triangle_has_all_parts hT
  let SB : Finset (Fin n) := Finset.univ.filter (fun y => a + b ≤ y.val)
  let SA1 : Finset (Fin n) := Finset.univ.filter (fun y =>
    y.val < a ∧ (x1.val - a + (b - y.val)) % b < r)
  let SA2 : Finset (Fin n) := Finset.univ.filter (fun y =>
    a ≤ y.val ∧ y.val < a + b ∧ (y.val - a + (b - x0.val)) % b < r)
  have hsub : Y ⊆ SB ∪ SA1 ∪ SA2 := by
    intro y hy
    obtain ⟨p, hpT, q, hqT, hpq, hadj_p, hadj_q⟩ := hY y hy
    rw [hTeq] at hpT hqT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpT hqT
    simp only [SB, SA1, SA2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hyB : a + b ≤ y.val
    · exact Or.inl (Or.inl hyB)
    · by_cases hyA1 : y.val < a
      · refine Or.inl (Or.inr ⟨hyA1, ?_⟩)
        have hnot0 : ¬ (elGraph n a b r).Adj y x0 := by
          change ¬ elAdj n a b r y x0; unfold elAdj; omega
        have hp_ne : p ≠ x0 := fun h => hnot0 (h ▸ hadj_p)
        have hq_ne : q ≠ x0 := fun h => hnot0 (h ▸ hadj_q)
        have hadj_x1 : (elGraph n a b r).Adj y x1 := by
          rcases hpT with rfl | rfl | rfl
          · exact absurd rfl hp_ne
          · exact hadj_p
          · rcases hqT with rfl | rfl | rfl
            · exact absurd rfl hq_ne
            · exact hadj_q
            · exact absurd rfl hpq
        change elAdj n a b r y x1 at hadj_x1
        unfold elAdj at hadj_x1
        rcases hadj_x1 with h | h | h | h <;> omega
      · refine Or.inr ⟨by omega, by omega, ?_⟩
        have hnot1 : ¬ (elGraph n a b r).Adj y x1 := by
          change ¬ elAdj n a b r y x1; unfold elAdj; omega
        have hp_ne : p ≠ x1 := fun h => hnot1 (h ▸ hadj_p)
        have hq_ne : q ≠ x1 := fun h => hnot1 (h ▸ hadj_q)
        have hadj_x0 : (elGraph n a b r).Adj y x0 := by
          rcases hpT with rfl | rfl | rfl
          · exact hadj_p
          · exact absurd rfl hp_ne
          · rcases hqT with rfl | rfl | rfl
            · exact hadj_q
            · exact absurd rfl hq_ne
            · exact absurd rfl hpq
        change elAdj n a b r y x0 at hadj_x0
        unfold elAdj at hadj_x0
        rcases hadj_x0 with h | h | h | h <;> omega
  have hcardB : SB.card = n - (a + b) := card_filter_ge n (a + b) hkn
  have hcardA1 : SA1.card ≤ r := card_A2_in_A1_le hab hr x1 hx1a hx1b
  have hcardA2 : SA2.card = r := card_A1_in_A2 hab hkn hra x0 hx0
  have hle1 : Y.card ≤ (SB ∪ SA1 ∪ SA2).card := Finset.card_le_card hsub
  have hle2 : (SB ∪ SA1 ∪ SA2).card ≤ (SB ∪ SA1).card + SA2.card := Finset.card_union_le _ _
  have hle3 : (SB ∪ SA1).card ≤ SB.card + SA1.card := Finset.card_union_le _ _
  omega

end K4FreeConstruction

/--
Erdos suggested that the answer is different if `G` has no `K_4`. Ma and Tang construct a
`K_4`-free graph with `n` vertices and `> n^2 / 4` edges in which every triangle has at most
`(2 * sqrt 3 - 3 + o(1)) * n` vertices adjacent to at least two of its vertices.
-/
theorem erdos_1034.variants.k4_free (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (n : ℝ) ^ 2 / 4 < (G.edgeSet.ncard : ℝ) ∧
        ∀ T : Finset (Fin n), G.IsNClique 3 T → ∀ Y : Finset (Fin n),
          JoinedToTwo G T Y → (Y.card : ℝ) ≤ (2 * Real.sqrt 3 - 3 + ε) * (n : ℝ) := by
  classical
  refine Filter.eventually_atTop.mpr ⟨max 20 (Nat.ceil (10 / ε)), fun n hn => ?_⟩
  have hn20 : 20 ≤ n := le_trans (le_max_left _ _) hn
  have hnceil : Nat.ceil (10 / ε) ≤ n := le_trans (le_max_right _ _) hn
  set k : ℕ := Nat.floor ((n : ℝ) / Real.sqrt 3)
  set a : ℕ := k / 2
  set b : ℕ := k - a
  set d : ℕ := 2 * k - n
  set r : ℕ := d ^ 2 / (4 * a) + 1
  have hs_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hs_sq, hs_pos]
  have hk_le : (k : ℝ) ≤ (n : ℝ) / Real.sqrt 3 := Nat.floor_le (by positivity)
  have hk_gt : (n : ℝ) / Real.sqrt 3 - 1 < (k : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) / Real.sqrt 3)
    linarith
  have hk_mul_le : (k : ℝ) * Real.sqrt 3 ≤ (n : ℝ) := (le_div_iff₀ hs_pos).mp hk_le
  have hk_mul_gt : (n : ℝ) - Real.sqrt 3 < (k : ℝ) * Real.sqrt 3 := by
    have h1 := (div_lt_iff₀ hs_pos).mp (show (n : ℝ) / Real.sqrt 3 < (k : ℝ) + 1 by linarith)
    linarith
  have hn_real : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
  have h5k_lt_3n : 5 * k < 3 * n := by
    have h3s : (5 : ℝ) < 3 * Real.sqrt 3 := by nlinarith only [hs_sq, hs_pos]
    have hreal : (5 : ℝ) * (k : ℝ) < 3 * (n : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith only [hk_mul_le, h3s, hs_pos, hk0, hn_real]
    exact_mod_cast hreal
  have h2k_ge_n : n ≤ 2 * k := by
    have h10s : 10 * Real.sqrt 3 < 18 := by nlinarith only [hs_sq, hs_pos]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hreal : (n : ℝ) < 2 * (k : ℝ) + 1 := by
      nlinarith only [hk_mul_gt, h10s, hs_pos, hn_real, hk0]
    have hnat : n < 2 * k + 1 := by exact_mod_cast hreal
    omega
  have hk_ge_10 : 10 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have hab_sum : a + b = k := by omega
  have hab : a ≤ b := by omega
  have ha_ge5 : 5 ≤ a := by omega
  have h4a_pos : 0 < 4 * a := by omega
  have hr_pos : 0 < r := Nat.succ_pos _
  have hra : r ≤ a := by
    have hd_bound : 5 * d < n := by omega
    have ha_n : n ≤ 4 * a + 3 := by omega
    have ha1 : a = (a - 1) + 1 := by omega
    have hsq : d ^ 2 < 4 * a * (a - 1) := by nlinarith only [hd_bound, ha_n, ha_ge5, ha1, hn20]
    have hdiv : d ^ 2 / (4 * a) < a - 1 := by
      rw [Nat.div_lt_iff_lt_mul h4a_pos]
      nlinarith only [hsq]
    omega
  refine ⟨elGraph n a b r, elGraph_cliqueFree_four n a b r, ?_, ?_⟩
  · have hncard : (elGraph n a b r).edgeSet.ncard = #(elGraph n a b r).edgeFinset := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hncard, card_edgeFinset_elGraph hab (by omega) hra, hab_sum]
    have hdiv_gt : d ^ 2 < 4 * a * r := by
      simpa [r, mul_comm] using Nat.lt_mul_div_succ (d ^ 2) h4a_pos
    have hident : n ^ 2 = 4 * (k * (n - k)) + d ^ 2 := by
      have hnk : n = k + (n - k) := by omega
      have h2k : 2 * k = n + d := by omega
      nlinarith only [hnk, h2k]
    have hdist : 4 * (k * (n - k) + a * r) = 4 * (k * (n - k)) + 4 * a * r := by ring
    have hnat_lt : n ^ 2 < 4 * (k * (n - k) + a * r) := by omega
    have hreal_lt : ((n ^ 2 : ℕ) : ℝ) < ((4 * (k * (n - k) + a * r) : ℕ) : ℝ) := by
      exact_mod_cast hnat_lt
    push_cast at hreal_lt ⊢
    linarith
  · intro T hT Y hY
    have hnat := joinedToTwo_card_le hab (by omega) hr_pos hra hT hY
    rw [hab_sum] at hnat
    have hle1 : (Y.card : ℝ) ≤ ((n : ℝ) - (k : ℝ)) + 2 * (r : ℝ) := by
      have hnat_real : (Y.card : ℝ) ≤ ((n - k + 2 * r : ℕ) : ℝ) := by exact_mod_cast hnat
      have hsub : ((n - k + 2 * r : ℕ) : ℝ) = ((n : ℝ) - (k : ℝ)) + 2 * (r : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hkn]
        push_cast; ring
      linarith
    have hr_le : (r : ℝ) ≤ ((2 * (k : ℝ) - (n : ℝ)) ^ 2) / (4 * (a : ℝ)) + 1 := by
      have hdiv_mul : (d ^ 2 / (4 * a)) * (4 * a) ≤ d ^ 2 := Nat.div_mul_le_self _ _
      have hdiv_mul_real : ((d ^ 2 / (4 * a) : ℕ) : ℝ) * (4 * (a : ℝ)) ≤ ((d ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hdiv_mul
      have h4a_real_pos : (0 : ℝ) < 4 * (a : ℝ) := by positivity
      have hdiv_le : ((d ^ 2 / (4 * a) : ℕ) : ℝ) ≤ ((d ^ 2 : ℕ) : ℝ) / (4 * (a : ℝ)) :=
        (le_div_iff₀ h4a_real_pos).mpr hdiv_mul_real
      have hd_cast : ((d : ℕ) : ℝ) = 2 * (k : ℝ) - (n : ℝ) := by
        rw [Nat.cast_sub h2k_ge_n]; push_cast; ring
      have hr_cast : (r : ℝ) = ((d ^ 2 / (4 * a) : ℕ) : ℝ) + 1 := by
        simp only [r, Nat.cast_add, Nat.cast_one]
      rw [hr_cast]
      have hsq_cast : ((d ^ 2 : ℕ) : ℝ) = (2 * (k : ℝ) - (n : ℝ)) ^ 2 := by
        rw [Nat.cast_pow, hd_cast]
      rw [hsq_cast] at hdiv_le
      linarith
    have h2a_ge : (k : ℝ) - 1 ≤ 2 * (a : ℝ) := by
      have : k - 1 ≤ 2 * a := by omega
      have hreal : ((k - 1 : ℕ) : ℝ) ≤ ((2 * a : ℕ) : ℝ) := by exact_mod_cast this
      have hk1 : 1 ≤ k := by omega
      rw [Nat.cast_sub hk1] at hreal
      push_cast at hreal
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_10
      linarith
    have hfrac_le : ((2 * (k : ℝ) - (n : ℝ)) ^ 2) / (2 * (a : ℝ)) ≤
        ((2 * (k : ℝ) - (n : ℝ)) ^ 2) / ((k : ℝ) - 1) := by
      exact div_le_div_of_nonneg_left (sq_nonneg _) hk1_pos h2a_ge
    have hmain : ((2 * (k : ℝ) - (n : ℝ)) ^ 2) / ((k : ℝ) - 1) ≤
        (2 * Real.sqrt 3 - 4) * (n : ℝ) + (k : ℝ) + 8 := by
      rw [div_le_iff₀ hk1_pos]
      have herr : (Real.sqrt 3 * (k : ℝ) - (n : ℝ)) ^ 2 ≤ 3 := by
        nlinarith only [hk_mul_le, hk_mul_gt, hs_sq, hs_pos]
      have hk_real10 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_10
      have hident : (2 * (k : ℝ) - (n : ℝ)) ^ 2 -
          ((2 * Real.sqrt 3 - 4) * (n : ℝ) + (k : ℝ) + 8) * ((k : ℝ) - 1) =
          (Real.sqrt 3 * (k : ℝ) - (n : ℝ)) ^ 2 - 7 * (k : ℝ) +
          (2 * Real.sqrt 3 - 4) * (n : ℝ) + 8 := by
        ring_nf
        rw [hs_sq]
      nlinarith only [hident, herr, hk_real10, hs_lt2, hn_real]
    have h2frac : 2 * (((2 * (k : ℝ) - (n : ℝ)) ^ 2) / (4 * (a : ℝ))) =
        ((2 * (k : ℝ) - (n : ℝ)) ^ 2) / (2 * (a : ℝ)) := by ring
    have heps_n : (10 : ℝ) ≤ ε * (n : ℝ) := by
      have h1 : (10 : ℝ) / ε ≤ (Nat.ceil (10 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (10 / ε) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnceil
      have h3 : (10 : ℝ) / ε ≤ (n : ℝ) := le_trans h1 h2
      have h4 := (div_le_iff₀ hε).mp h3
      linarith
    linarith

end Erdos1034

#print axioms Erdos1034.erdos_1034.variants.k4_free
