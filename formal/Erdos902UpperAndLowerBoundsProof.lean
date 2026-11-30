/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-
Standalone Lean 4 (v4.37.0-rc1 + Mathlib) formal proof of Erdős Problem 902:
- Erdos902.f_le_of_choose_mul_lt (Erdős 1963 finite probabilistic criterion)
- Erdos902.erdos_902.variants.erdos_upper (Erdős 1963 asymptotic upper bound, NO open PR upstream)
- Erdos902.erdos_902.variants.erdos_lower (Erdős 1963 lower bound 2^(n+1)-1 <= f(n))
- Erdos902.erdos_902.variants.f_two (exact value f(2) = 7)
Definitions and theorem statements match google-deepmind/formal-conjectures verbatim:
  FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean (SHA 3b87886e)
  FormalConjectures/ErdosProblems/902.lean (SHA b3402d78)
-/

/-!
# Erdős Problem 902: Core Definitions

Definitions copied verbatim from `google-deepmind/formal-conjectures`
(`FormalConjecturesForMathlib/Combinatorics/Digraph/Tournament.lean` and
`FormalConjectures/ErdosProblems/902.lean`).
-/

namespace Digraph

/-- A **tournament** is a directed graph in which every pair of distinct vertices is connected
by exactly one directed edge. -/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u))

end Digraph

namespace Erdos902

/-- `HasPropertyS G n` is Schütte's property `S_n`: every set `E` of `n` vertices is dominated by
a vertex outside it, that is, some vertex `x ∉ E` has an edge to every vertex of `E`. -/
def HasPropertyS {V : Type*} (G : Digraph V) (n : ℕ) : Prop :=
  ∀ E : Finset V, E.card = n → ∃ x ∉ E, ∀ e ∈ E, G.Adj x e

/-- `f(n)`: the least number of vertices of a tournament with property `S_n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n}


open Filter

private abbrev Pair (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

private def toTournament {m : ℕ} (σ : Pair m → Bool) : Digraph (Fin m) where
  Adj u v :=
    if h : u < v then σ ⟨(u, v), h⟩ = true
    else if h' : v < u then σ ⟨(v, u), h'⟩ = false
    else False

private lemma toTournament_isTournament {m : ℕ} (σ : Pair m → Bool) :
    (toTournament σ).IsTournament := by
  constructor
  · intro v
    simp [toTournament]
  · intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · have h' : ¬ v < u := not_lt.mpr (le_of_lt h)
      simp [toTournament, h, h']
    · have h' : ¬ u < v := not_lt.mpr (le_of_lt h)
      simp [toTournament, h, h']

private def mkPair {m : ℕ} {x e : Fin m} (h : x ≠ e) : Pair m :=
  if hlt : x < e then ⟨(x, e), hlt⟩
  else ⟨(e, x), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

private def winBit {m : ℕ} (x e : Fin m) : Bool :=
  decide (x < e)

private lemma toTournament_adj_iff {m : ℕ} (σ : Pair m → Bool) {x e : Fin m} (h : x ≠ e) :
    (toTournament σ).Adj x e ↔ σ (mkPair h) = winBit x e := by
  by_cases hlt : x < e
  · simp [toTournament, mkPair, winBit, hlt]
  · have hgt : e < x := lt_of_le_of_ne (not_lt.mp hlt) h.symm
    simp [toTournament, mkPair, winBit, hlt, hgt]

private abbrev isCross {m : ℕ} (E : Finset (Fin m)) (p : Pair m) : Prop :=
  (p.1.1 ∈ E ∧ p.1.2 ∉ E) ∨ (p.1.1 ∉ E ∧ p.1.2 ∈ E)

private def pairEquiv {m : ℕ} (E : Finset (Fin m)) :
    Pair m ≃ ({x : Fin m // x ∉ E} × {e : Fin m // e ∈ E}) ⊕ {p : Pair m // ¬ isCross E p} where
  toFun p :=
    if h1 : p.1.1 ∈ E ∧ p.1.2 ∉ E then
      Sum.inl (⟨p.1.2, h1.2⟩, ⟨p.1.1, h1.1⟩)
    else if h2 : p.1.1 ∉ E ∧ p.1.2 ∈ E then
      Sum.inl (⟨p.1.1, h2.1⟩, ⟨p.1.2, h2.2⟩)
    else
      Sum.inr ⟨p, by tauto⟩
  invFun
    | Sum.inl (x, e) => mkPair (show x.1 ≠ e.1 from fun h => x.2 (h ▸ e.2))
    | Sum.inr p => p.1
  left_inv p := by
    by_cases h1 : p.1.1 ∈ E ∧ p.1.2 ∉ E
    · simp only [h1]
      unfold mkPair
      have hnot : ¬ p.1.2 < p.1.1 := not_lt.mpr (le_of_lt p.2)
      simp [hnot]
    · by_cases h2 : p.1.1 ∉ E ∧ p.1.2 ∈ E
      · simp only [h2]
        unfold mkPair
        simp [p.2]
      · simp [h1, h2]
  right_inv s := by
    cases s with
    | inl xe =>
      rcases xe with ⟨⟨x, hx⟩, ⟨e, he⟩⟩
      dsimp only
      have hne : x ≠ e := fun h => hx (h ▸ he)
      by_cases hlt : x < e
      · have hmk : mkPair hne = ⟨(x, e), hlt⟩ := by simp [mkPair, hlt]
        rw [hmk]
        have h1 : ¬ (x ∈ E ∧ e ∉ E) := fun h => hx h.1
        have h2 : x ∉ E ∧ e ∈ E := ⟨hx, he⟩
        simp [h2]
      · have hgt : e < x := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        have hmk : mkPair hne = ⟨(e, x), hgt⟩ := by simp [mkPair, hlt]
        rw [hmk]
        have h1 : e ∈ E ∧ x ∉ E := ⟨he, hx⟩
        simp [h1]
    | inr p =>
      rcases p with ⟨p, hp⟩
      dsimp only
      have h1 : ¬ (p.1.1 ∈ E ∧ p.1.2 ∉ E) := fun h => hp (Or.inl h)
      have h2 : ¬ (p.1.1 ∉ E ∧ p.1.2 ∈ E) := fun h => hp (Or.inr h)
      simp [h1, h2]

open scoped Classical in
private lemma card_badSet_mul {m n : ℕ} (E : Finset (Fin m)) (hE : E.card = n) :
    (Finset.univ.filter (fun σ : Pair m → Bool =>
        ¬ ∃ x ∉ E, ∀ e ∈ E, (toTournament σ).Adj x e)).card * (2 ^ n) ^ (m - n) =
      (2 ^ n - 1) ^ (m - n) * Fintype.card (Pair m → Bool) := by
  let A := {x : Fin m // x ∉ E}
  let B := {e : Fin m // e ∈ E}
  let C := {p : Pair m // ¬ isCross E p}
  let eEquiv : (Pair m → Bool) ≃ ((A → (B → Bool)) × (C → Bool)) :=
    (Equiv.arrowCongr (pairEquiv E) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow (A × B) C Bool).trans
        (Equiv.prodCongr (Equiv.curry A B Bool) (Equiv.refl (C → Bool))))
  let target : A → (B → Bool) := fun x e => winBit x.1 e.1
  have hiff : ∀ σ : Pair m → Bool,
      (¬ ∃ x ∉ E, ∀ e ∈ E, (toTournament σ).Adj x e) ↔
        ∀ x : A, (eEquiv σ).1 x ≠ target x := by
    intro σ
    constructor
    · intro hbad x heq
      apply hbad
      refine ⟨x.1, x.2, fun e he => ?_⟩
      have hne : x.1 ≠ e := fun h => x.2 (h ▸ he)
      rw [toTournament_adj_iff σ hne]
      have hval := congrFun heq ⟨e, he⟩
      simpa [eEquiv, target, pairEquiv] using hval
    · intro hne ⟨x, hx, hdom⟩
      apply hne ⟨x, hx⟩
      funext ⟨e, he⟩
      have hxne : x ≠ e := fun h => hx (h ▸ he)
      have hadj := (toTournament_adj_iff σ hxne).mp (hdom e he)
      simpa [eEquiv, target, pairEquiv] using hadj
  have hcardA : Fintype.card A = m - n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hE]
  have hcardB : Fintype.card B = n := by
    rw [Fintype.card_coe, hE]
  have hbad_card : (Finset.univ.filter (fun σ : Pair m → Bool =>
      ¬ ∃ x ∉ E, ∀ e ∈ E, (toTournament σ).Adj x e)).card =
      (2 ^ n - 1) ^ (m - n) * 2 ^ Fintype.card C := by
    have h1 : (Finset.univ.filter (fun σ : Pair m → Bool =>
        ¬ ∃ x ∉ E, ∀ e ∈ E, (toTournament σ).Adj x e)).card =
        Fintype.card {σ : Pair m → Bool // ¬ ∃ x ∉ E, ∀ e ∈ E, (toTournament σ).Adj x e} :=
      (Fintype.card_subtype _).symm
    rw [h1]
    let splitEquiv : {p : (A → (B → Bool)) × (C → Bool) // ∀ x : A, p.1 x ≠ target x} ≃
        ((∀ x : A, {g : B → Bool // g ≠ target x}) × (C → Bool)) :=
      { toFun := fun p => (fun x => ⟨p.1.1 x, p.2 x⟩, p.1.2)
        invFun := fun q => ⟨(fun x => (q.1 x).1, q.2), fun x => (q.1 x).2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    let subEquiv : {σ : Pair m → Bool // ¬ ∃ x ∉ E, ∀ e ∈ E, (toTournament σ).Adj x e} ≃
        ((∀ x : A, {g : B → Bool // g ≠ target x}) × (C → Bool)) :=
      (Equiv.subtypeEquiv eEquiv (fun σ => hiff σ)).trans splitEquiv
    rw [Fintype.card_congr subEquiv, Fintype.card_prod, Fintype.card_pi]
    have hneq : ∀ x : A, Fintype.card {g : B → Bool // g ≠ target x} = 2 ^ n - 1 := by
      intro x
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun,
        Fintype.card_bool, hcardB]
    simp only [hneq, Finset.prod_const, Finset.card_univ, hcardA, Fintype.card_fun, Fintype.card_bool]
  have htot_card : Fintype.card (Pair m → Bool) = (2 ^ n) ^ (m - n) * 2 ^ Fintype.card C := by
    rw [Fintype.card_congr eEquiv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, hcardA, hcardB]
  rw [hbad_card, htot_card]
  ring

/-- **Explicit finite probabilistic criterion (Erdős 1963).** If `n ≤ m` and
`Nat.choose m n * (2 ^ n - 1) ^ (m - n) < (2 ^ n) ^ (m - n)`, then there exists a tournament on
`m` vertices with property `S_n`, and hence `f n ≤ m`. -/
lemma exists_tournament_of_choose_mul_lt {n m : ℕ} (_hnm : n ≤ m)
    (hprob : m.choose n * (2 ^ n - 1) ^ (m - n) < (2 ^ n) ^ (m - n)) :
    ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n := by
  classical
  let bad : Finset (Fin m) → Finset (Pair m → Bool) := fun E =>
    Finset.univ.filter (fun σ => ¬ ∃ x ∉ E, ∀ e ∈ E, (toTournament σ).Adj x e)
  let U := (Finset.powersetCard n (Finset.univ : Finset (Fin m))).biUnion bad
  have htot_pos : 0 < Fintype.card (Pair m → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    positivity
  have hU_mul_lt : U.card * (2 ^ n) ^ (m - n) < Fintype.card (Pair m → Bool) * (2 ^ n) ^ (m - n) := by
    calc U.card * (2 ^ n) ^ (m - n)
        ≤ (∑ E ∈ Finset.powersetCard n (Finset.univ : Finset (Fin m)), (bad E).card) * (2 ^ n) ^ (m - n) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ E ∈ Finset.powersetCard n (Finset.univ : Finset (Fin m)), (bad E).card * (2 ^ n) ^ (m - n) :=
          Finset.sum_mul _ _ _
      _ = ∑ E ∈ Finset.powersetCard n (Finset.univ : Finset (Fin m)),
            (2 ^ n - 1) ^ (m - n) * Fintype.card (Pair m → Bool) := by
          refine Finset.sum_congr rfl fun E hE => ?_
          exact card_badSet_mul E (Finset.mem_powersetCard.mp hE).2
      _ = m.choose n * ((2 ^ n - 1) ^ (m - n) * Fintype.card (Pair m → Bool)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ = (m.choose n * (2 ^ n - 1) ^ (m - n)) * Fintype.card (Pair m → Bool) := by ring
      _ < (2 ^ n) ^ (m - n) * Fintype.card (Pair m → Bool) :=
          Nat.mul_lt_mul_of_pos_right hprob htot_pos
      _ = Fintype.card (Pair m → Bool) * (2 ^ n) ^ (m - n) := by ring
  have hU_lt : U.card < (Finset.univ : Finset (Pair m → Bool)).card := by
    rw [Finset.card_univ]
    exact Nat.lt_of_mul_lt_mul_right hU_mul_lt
  have hne : (Finset.univ \ U).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    have hsub : Finset.univ ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp h
    exact not_le_of_gt hU_lt (Finset.card_le_card hsub)
  obtain ⟨σ, hσ⟩ := hne
  rw [Finset.mem_sdiff] at hσ
  refine ⟨toTournament σ, toTournament_isTournament σ, fun E hE => ?_⟩
  by_contra hnot
  apply hσ.2
  rw [Finset.mem_biUnion]
  refine ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hE⟩, ?_⟩
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hnot

/-- **Explicit finite probabilistic criterion (Erdős 1963).** If `n ≤ m` and
`Nat.choose m n * (2 ^ n - 1) ^ (m - n) < (2 ^ n) ^ (m - n)`, then there exists a tournament on
`m` vertices with property `S_n`, and hence `f n ≤ m`. -/
theorem f_le_of_choose_mul_lt {n m : ℕ} (hnm : n ≤ m)
    (hprob : m.choose n * (2 ^ n - 1) ^ (m - n) < (2 ^ n) ^ (m - n)) :
    f n ≤ m :=
  Nat.sInf_le ⟨hnm, exists_tournament_of_choose_mul_lt hnm hprob⟩

/-- For every `n : ℕ`, there exists a finite tournament with Schütte's property `S_n`. -/
lemma exists_tournament_hasPropertyS (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ HasPropertyS G n := by
  have hr : 0 ≤ (1 - (1 : ℝ) / (2 : ℝ) ^ n) := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [sub_nonneg, div_le_one (by positivity)]
    exact h2
  have hlt1 : 1 - (1 : ℝ) / (2 : ℝ) ^ n < 1 := by
    have : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
    linarith
  have hlim : Tendsto (fun k : ℕ => ((k + n : ℕ) : ℝ) ^ n * (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ k) atTop (nhds 0) := by
    have hbase : Tendsto (fun k : ℕ => ((k : ℝ) ^ n * (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ k)) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one n hr hlt1
    have hshift : Tendsto (fun k : ℕ => ((k : ℝ) + (n : ℝ)) ^ n * (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ k) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun k : ℕ => (2 : ℝ) ^ n * ((k : ℝ) ^ n * (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ k)) ?_
        (by simpa using hbase.const_mul ((2 : ℝ) ^ n))
      filter_upwards [eventually_ge_atTop n] with k hk
      rw [Real.norm_of_nonneg (by positivity)]
      have hkn : (k : ℝ) + (n : ℝ) ≤ 2 * (k : ℝ) := by
        have : (n : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hpow : ((k : ℝ) + (n : ℝ)) ^ n ≤ (2 : ℝ) ^ n * (k : ℝ) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hkn n
      nlinarith [mul_le_mul_of_nonneg_right hpow (pow_nonneg hr k)]
    simpa [Nat.cast_add] using hshift
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨k + n, Nat.le_add_left n k, exists_tournament_of_choose_mul_lt (Nat.le_add_left n k) ?_⟩
  have hchoose : ((k + n).choose n : ℝ) ≤ ((k + n : ℕ) : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_pow (k + n) n
  have hbound : ((k + n).choose n : ℝ) * (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ k < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hr k)) hk
  have hcast : (((k + n).choose n * (2 ^ n - 1) ^ k : ℕ) : ℝ) < (((2 ^ n) ^ k : ℕ) : ℝ) := by
    have hsub : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ k := by positivity
    have h1 : (1 - (1 : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ n - 1 := by field_simp
    push_cast [hsub]
    calc ((k + n).choose n : ℝ) * ((2 : ℝ) ^ n - 1) ^ k
        = ((k + n).choose n : ℝ) * ((1 - (1 : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n) ^ k := by rw [h1]
      _ = (((k + n).choose n : ℝ) * (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ k) * ((2 : ℝ) ^ n) ^ k := by
          rw [mul_pow]; ring
      _ < 1 * ((2 : ℝ) ^ n) ^ k := mul_lt_mul_of_pos_right hbound h2pos
      _ = ((2 : ℝ) ^ n) ^ k := one_mul _
  have hnat : (k + n).choose n * (2 ^ n - 1) ^ k < (2 ^ n) ^ k := by exact_mod_cast hcast
  simpa [Nat.add_sub_cancel] using hnat

/-- **Erdős (1963) asymptotic upper bound:** `limsup_n f(n) * 2^(-n) * n^(-2) <= log 2`
(`FormalConjectures/ErdosProblems/902.lean`). -/
theorem erdos_902.variants.erdos_upper :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (Real.log 2 + ε) * n ^ 2 * 2 ^ n := by
  intro ε hε
  set c : ℝ := Real.log 2 + ε
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by linarith
  have h1 : Tendsto (fun n : ℕ => Real.log c / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 2 * Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp := (hlog.comp tendsto_natCast_atTop_atTop).const_mul 2
    simpa [mul_div_assoc] using hcomp
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (2 : ℝ) / (n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (by positivity)]
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hnum : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith [mul_le_mul_of_nonneg_left h2pow (sq_nonneg (n : ℝ))]
  have hsum : Tendsto (fun n : ℕ =>
      Real.log c / (n : ℝ) + 2 * Real.log (n : ℝ) / (n : ℝ) +
        ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n)) atTop (nhds 0) := by
    simpa using (h1.add h2).add h3
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      Real.log c / (n : ℝ) + 2 * Real.log (n : ℝ) / (n : ℝ) +
        ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) < ε :=
    hsum.eventually (gt_mem_nhds hε)
  filter_upwards [hev_lt, eventually_ge_atTop 4] with n hlt hn4
  set M : ℝ := c * (n : ℝ) ^ 2 * (2 : ℝ) ^ n
  set m : ℕ := ⌊M⌋₊
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM_nonneg : 0 ≤ M := by positivity
  have hm_le : (m : ℝ) ≤ M := Nat.floor_le hM_nonneg
  have hM_lt : M < (m : ℝ) + 1 := Nat.lt_floor_add_one M
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hnm : n ≤ m := by
    apply Nat.le_floor
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hn4r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    have hcn2 : (n : ℝ) ≤ c * (n : ℝ) ^ 2 := by nlinarith
    have hmul : c * (n : ℝ) ^ 2 * 1 ≤ c * (n : ℝ) ^ 2 * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left h2n (by positivity)
    dsimp [M]
    linarith
  have hm_pos : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < n) hnm)
  have hbound : (m.choose n : ℝ) * (1 - (1 : ℝ) / 2 ^ n) ^ (m - n) < 1 := by
    have hchoose : (m.choose n : ℝ) ≤ (m : ℝ) ^ n := by
      exact_mod_cast Nat.choose_le_pow m n
    have hpow_eq : (m : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (m : ℝ)) := by
      rw [Real.exp_natCast_mul, Real.exp_log hm_pos]
    have h1m : 1 - (1 : ℝ) / 2 ^ n ≤ Real.exp (-(1 / (2 : ℝ) ^ n)) := by
      have h := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ n))
      linarith
    have h1m_nonneg : 0 ≤ 1 - (1 : ℝ) / (2 : ℝ) ^ n := by
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [sub_nonneg, div_le_one (by positivity)]
      exact h2ge
    have hpow2 : (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ (m - n) ≤
        Real.exp (-((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
      calc (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ (m - n)
          ≤ (Real.exp (-(1 / (2 : ℝ) ^ n))) ^ (m - n) := pow_le_pow_left₀ h1m_nonneg h1m _
        _ = Real.exp ((m - n : ℕ) * (-(1 / (2 : ℝ) ^ n))) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp (-((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n) := by ring_nf
    have hlog_le : Real.log (m : ℝ) ≤ Real.log c + 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
      have hle := Real.log_le_log hm_pos hm_le
      have hM_log : Real.log M = Real.log c + 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 := by
        rw [show M = (c * (n : ℝ) ^ 2) * (2 : ℝ) ^ n by rfl,
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast
        ring
      linarith
    have hexp_neg : (n : ℝ) * Real.log (m : ℝ) - ((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n < 0 := by
      have hmn_cast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub hnm
      rw [hmn_cast]
      have hlt_mul : (n : ℝ) * Real.log c + 2 * (n : ℝ) * Real.log (n : ℝ) +
          ((n : ℝ) + 1) / (2 : ℝ) ^ n < ε * (n : ℝ) ^ 2 := by
        have hmul := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos hn_pos)
        have heq : (Real.log c / (n : ℝ) + 2 * Real.log (n : ℝ) / (n : ℝ) +
            ((n : ℝ) + 1) / ((n : ℝ) ^ 2 * (2 : ℝ) ^ n)) * (n : ℝ) ^ 2 =
            (n : ℝ) * Real.log c + 2 * (n : ℝ) * Real.log (n : ℝ) +
              ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
          field_simp
        linarith
      have hdiv_gt : ((m : ℝ) - (n : ℝ)) / (2 : ℝ) ^ n >
          c * (n : ℝ) ^ 2 - ((n : ℝ) + 1) / (2 : ℝ) ^ n := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [gt_iff_lt, sub_lt_iff_lt_add, ← add_div]
        have hM_eq : c * (n : ℝ) ^ 2 = M / (2 : ℝ) ^ n := by
          dsimp [M]; field_simp
        rw [hM_eq]
        exact div_lt_div_of_pos_right (by linarith) h2pos
      have hnlog : (n : ℝ) * Real.log (m : ℝ) ≤
          (n : ℝ) * Real.log c + 2 * (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) ^ 2 * Real.log 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_le (le_of_lt hn_pos)]
      dsimp [c] at hdiv_gt
      linarith
    calc (m.choose n : ℝ) * (1 - (1 : ℝ) / (2 : ℝ) ^ n) ^ (m - n)
        ≤ (m : ℝ) ^ n * Real.exp (-((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
          exact mul_le_mul hchoose hpow2 (by positivity) (by positivity)
      _ = Real.exp ((n : ℝ) * Real.log (m : ℝ) - ((m - n : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
          rw [hpow_eq, ← Real.exp_add]; ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hprob : m.choose n * (2 ^ n - 1) ^ (m - n) < (2 ^ n) ^ (m - n) := by
    have hcast : ((m.choose n * (2 ^ n - 1) ^ (m - n) : ℕ) : ℝ) < (((2 ^ n) ^ (m - n) : ℕ) : ℝ) := by
      have hsub : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (m - n) := by positivity
      have h1 : (1 - (1 : ℝ) / 2 ^ n) * (2 : ℝ) ^ n = (2 : ℝ) ^ n - 1 := by field_simp
      push_cast [hsub]
      calc (m.choose n : ℝ) * ((2 : ℝ) ^ n - 1) ^ (m - n)
          = (m.choose n : ℝ) * ((1 - (1 : ℝ) / 2 ^ n) * (2 : ℝ) ^ n) ^ (m - n) := by rw [h1]
        _ = ((m.choose n : ℝ) * (1 - (1 : ℝ) / 2 ^ n) ^ (m - n)) * ((2 : ℝ) ^ n) ^ (m - n) := by
            rw [mul_pow]; ring
        _ < 1 * ((2 : ℝ) ^ n) ^ (m - n) := mul_lt_mul_of_pos_right hbound h2pos
        _ = ((2 : ℝ) ^ n) ^ (m - n) := one_mul _
    exact_mod_cast hcast
  have hf_le : f n ≤ m := f_le_of_choose_mul_lt hnm hprob
  exact le_trans (by exact_mod_cast hf_le) hm_le



open scoped Classical in
private lemma sum_inDeg_mul_two {V : Type*} [Fintype V] (G : Digraph V) (hG : G.IsTournament) :
    2 * ∑ v : V, (Finset.univ.filter (fun u : V => G.Adj u v)).card =
      Fintype.card V * (Fintype.card V - 1) := by
  have hcomm : ∑ v : V, (Finset.univ.filter (fun u : V => G.Adj u v)).card =
      ∑ u : V, (Finset.univ.filter (fun v : V => G.Adj u v)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_add : (∑ v : V, (Finset.univ.filter (fun u : V => G.Adj u v)).card) +
      (∑ v : V, (Finset.univ.filter (fun u : V => G.Adj v u)).card) =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ v : V,
        (Finset.univ.filter (fun u : V => G.Adj u v)).card +
          (Finset.univ.filter (fun u : V => G.Adj v u)).card =
          Fintype.card V - 1 := by
      intro v
      have hdisj : Disjoint (Finset.univ.filter (fun u : V => G.Adj u v))
          (Finset.univ.filter (fun u : V => G.Adj v u)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
        have hne : u ≠ v := fun h => hG.1 v (h ▸ hu1)
        exact (hG.2 u v hne).mp hu1 hu2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : (Finset.univ.filter (fun u : V => G.Adj u v)) ∪
          (Finset.univ.filter (fun u : V => G.Adj v u)) = Finset.univ.erase v := by
        ext u
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true]
        constructor
        · rintro (h | h)
          · exact fun heq => hG.1 v (heq ▸ h)
          · exact fun heq => hG.1 v (heq ▸ h)
        · intro hne
          by_cases h : G.Adj u v
          · exact Or.inl h
          · exact Or.inr ((hG.2 v u hne.symm).mpr h)
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    simp only [hpair, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  omega

open scoped Classical in
private lemma exists_inDeg_le_half {V : Type*} [Fintype V] (hpos : 0 < Fintype.card V)
    (G : Digraph V) (hG : G.IsTournament) :
    ∃ v : V, 2 * (Finset.univ.filter (fun u : V => G.Adj u v)).card ≤ Fintype.card V - 1 := by
  by_contra h
  push Not at h
  have hsum_ge : ∑ _v : V, Fintype.card V ≤
      ∑ v : V, 2 * (Finset.univ.filter (fun u : V => G.Adj u v)).card := by
    apply Finset.sum_le_sum
    intro v _
    have hv := h v
    omega
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
    sum_inDeg_mul_two G hG] at hsum_ge
  have hlt : Fintype.card V * (Fintype.card V - 1) < Fintype.card V * Fintype.card V :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hpos zero_lt_one) hpos
  omega

open scoped Classical in
private lemma tournament_propertyS_card_ge :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : Digraph V),
      n ≤ Fintype.card V → G.IsTournament → HasPropertyS G n →
        2 ^ (n + 1) - 1 ≤ Fintype.card V
  | 0, V, _, G, _, _, hS => by
      obtain ⟨x, _, _⟩ := hS ∅ Finset.card_empty
      have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
      omega
  | n + 1, V, _, G, hcard, hG, hS => by
      have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v, hv⟩ := exists_inDeg_le_half hpos G hG
      let Sin : Finset V := Finset.univ.filter (fun u : V => G.Adj u v)
      let Nin := {u : V // G.Adj u v}
      have hNin_card : Fintype.card Nin = Sin.card := by
        rw [Fintype.card_subtype]
      let G' : Digraph Nin := ⟨fun a b => G.Adj a.1 b.1⟩
      have hG' : G'.IsTournament := by
        refine ⟨fun a => hG.1 a.1, fun a b hab => ?_⟩
        exact hG.2 a.1 b.1 (fun h => hab (Subtype.ext h))
      have hS' : HasPropertyS G' n := by
        intro E hE
        let Emap : Finset V := E.map ⟨Subtype.val, Subtype.val_injective⟩
        have hv_not : v ∉ Emap := by
          simp only [Emap, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro a _ hav
          exact hG.1 a.1 (hav.symm ▸ a.2)
        let E' : Finset V := insert v Emap
        have hE'card : E'.card = n + 1 := by
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hE]
        obtain ⟨x, hx_not, hx_dom⟩ := hS E' hE'card
        have hxv : G.Adj x v := hx_dom v (Finset.mem_insert_self v Emap)
        refine ⟨⟨x, hxv⟩, ?_, fun e he => ?_⟩
        · intro hxE
          apply hx_not
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxv⟩, hxE, rfl⟩)
        · exact hx_dom e.1 (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨e, he, rfl⟩))
      have hn_le_in : n ≤ Fintype.card Nin := by
        rw [hNin_card]
        by_contra hlt
        push Not at hlt
        have hSin_sub : Sin ⊆ Finset.univ.erase v := by
          intro u hu
          simp only [Sin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_true] at hu ⊢
          exact fun heq => hG.1 v (heq ▸ hu)
        have hrem_card : n - Sin.card ≤ ((Finset.univ.erase v) \ Sin).card := by
          rw [Finset.card_sdiff_of_subset hSin_sub, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ]
          omega
        obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hrem_card
        let E0 : Finset V := Sin ∪ t
        have hdisj : Disjoint Sin t := by
          rw [Finset.disjoint_left]
          intro u huSin hut
          exact (Finset.mem_sdiff.mp (ht_sub hut)).2 huSin
        have hE0_card : E0.card = n := by
          rw [Finset.card_union_of_disjoint hdisj, ht_card]
          omega
        have hv_not : v ∉ E0 := by
          intro hvE0
          rcases Finset.mem_union.mp hvE0 with hvSin | hvt
          · exact (Finset.mem_erase.mp (hSin_sub hvSin)).1 rfl
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (ht_sub hvt)).1).1 rfl
        have hE'card : (insert v E0).card = n + 1 := by
          rw [Finset.card_insert_of_notMem hv_not, hE0_card]
        obtain ⟨x, hx_not, hx_dom⟩ := hS (insert v E0) hE'card
        have hxv : G.Adj x v := hx_dom v (Finset.mem_insert_self v E0)
        have hxSin : x ∈ Sin := by simp [Sin, hxv]
        exact hx_not (Finset.mem_insert_of_mem (Finset.mem_union_left t hxSin))
      have hih := tournament_propertyS_card_ge n G' hn_le_in hG' hS'
      rw [hNin_card] at hih
      dsimp only [Sin] at hih
      have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      omega

/-- **Erdős (1963) lower bound:** `2^(n + 1) - 1 <= f(n)` for every `n`
(`FormalConjectures/ErdosProblems/902.lean`). -/
theorem erdos_902.variants.erdos_lower (n : ℕ) : 2 ^ (n + 1) - 1 ≤ f n := by
  obtain ⟨m0, hm0⟩ := exists_tournament_hasPropertyS n
  apply le_csInf ⟨m0, hm0⟩
  rintro m ⟨hnm, G, hG, hS⟩
  have h := tournament_propertyS_card_ge n G (by simpa using hnm) hG hS
  simpa using h

/-- Exact value `f(2) = 7` (`FormalConjectures/ErdosProblems/902.lean`). -/
theorem erdos_902.variants.f_two : f 2 = 7 := by
  apply le_antisymm
  · refine Nat.sInf_le ⟨by norm_num, ⟨fun a b => b - a ∈ ({1, 2, 4} : Finset (Fin 7))⟩,
      ⟨by decide, by decide⟩, ?_⟩
    intro E hE
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
    have key : ∀ a b : Fin 7, a ≠ b → ∃ x, x ≠ a ∧ x ≠ b ∧
        a - x ∈ ({1, 2, 4} : Finset (Fin 7)) ∧ b - x ∈ ({1, 2, 4} : Finset (Fin 7)) := by
      decide
    obtain ⟨x, hxa, hxb, ha, hb⟩ := key a b hab
    refine ⟨x, by simp [hxa, hxb], fun e he => ?_⟩
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ha
    · rw [Finset.mem_singleton.mp he]
      exact hb
  · exact erdos_902.variants.erdos_lower 2


end Erdos902

#print axioms Erdos902.f_le_of_choose_mul_lt
#print axioms Erdos902.erdos_902.variants.erdos_upper
#print axioms Erdos902.erdos_902.variants.erdos_lower
#print axioms Erdos902.erdos_902.variants.f_two
