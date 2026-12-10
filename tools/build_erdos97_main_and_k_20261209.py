#!/usr/bin/env python3
"""Builds formal/Erdos97MainAndKEquidistant.lean directly from Erdos97ThreeUnitDistanceZeroSorry.lean."""
from pathlib import Path

SRC = Path("/home/alp/workspace/agent-hub/projects/formal/Erdos97ThreeUnitDistanceZeroSorry.lean")
DST = Path("/home/alp/workspace/agent-hub/projects/formal/Erdos97MainAndKEquidistant.lean")

lines = SRC.read_text(encoding="utf-8").splitlines()

if not lines[49].startswith("private noncomputable def c2r"):
    raise RuntimeError(f"Unexpected line 50: {lines[49]}")
if not lines[218].startswith("private lemma products_of_rotations"):
    raise RuntimeError(f"Unexpected line 219: {lines[218]}")
if not lines[544].startswith("private lemma digit_bounds"):
    raise RuntimeError(f"Unexpected line 545: {lines[544]}")
if not lines[664].startswith("private noncomputable def Cval"):
    raise RuntimeError(f"Unexpected line 665: {lines[664]}")
if not lines[1020].startswith("private noncomputable def cFun"):
    raise RuntimeError(f"Unexpected line 1021: {lines[1020]}")
if not lines[1104].startswith("private lemma exists_separated_radii_gen"):
    raise RuntimeError(f"Unexpected line 1105: {lines[1104]}")
if not lines[1636].startswith("/-! ### 7. Final theorem -/"):
    raise RuntimeError(f"Unexpected line 1637: {lines[1636]}")

sec1 = "\n".join(lines[49:151])
sec3 = "\n".join(lines[218:452])

sec4_digit_bounds = (
    "\n".join(lines[544:663])
    .replace(
        "private lemma digit_bounds {s t : Finset (Fin 9)} (hne : s ≠ t) :",
        "private lemma digit_bounds {N : ℕ} {s t : Finset (Fin N)} (hne : s ≠ t) :",
    )
    .replace("Fin 9", "Fin N")
)

# Transform Section 5 (lines 665..1020, 0-indexed 664..1019)
sec5_raw = "\n".join(lines[664:1001])
sec5_tail = """    have hsum : ∑ e : MLE d, ‖corrW e ε - 1‖ < cmin / (2 * ((q : ℝ) - 1)) * ε ^ 2 := by
      have hne : (Finset.univ : Finset (MLE d)).Nonempty := by
        have : Nonempty (MLE d) := Fintype.card_pos_iff.mp (card_MLE_pos d)
        exact Finset.univ_nonempty
      calc ∑ e : MLE d, ‖corrW e ε - 1‖
          < ∑ _e : MLE d, (cmin / (2 * ((q : ℝ) - 1) * (Fintype.card (MLE d) : ℝ))) * ε ^ 2 :=
            Finset.sum_lt_sum_of_nonempty hne (fun e _ => (hce e).2.2.2)
        _ = (Fintype.card (MLE d) : ℝ) * ((cmin / (2 * ((q : ℝ) - 1) * (Fintype.card (MLE d) : ℝ))) * ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = cmin / (2 * ((q : ℝ) - 1)) * ε ^ 2 := by
            have hc : (Fintype.card (MLE d) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (card_MLE_pos d)
            have hqne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1
            field_simp
    have hmul : 2 * (((q : ℝ) - 1) * ∑ e : MLE d, ‖corrW e ε - 1‖) < cmin * ε ^ 2 := by
      have h1 : (2 * ((q : ℝ) - 1)) * (∑ e : MLE d, ‖corrW e ε - 1‖) <
          (2 * ((q : ℝ) - 1)) * (cmin / (2 * ((q : ℝ) - 1)) * ε ^ 2) :=
        mul_lt_mul_of_pos_left hsum (by positivity)
      have h2 : (2 * ((q : ℝ) - 1)) * (cmin / (2 * ((q : ℝ) - 1)) * ε ^ 2) = cmin * ε ^ 2 := by
        have hqne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1
        field_simp
      linarith
    have := hHh i j hij
    linarith
  haveI : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot (le_refl 0)
  exact hall.exists"""

sec5 = (
    (sec5_raw + "\n" + sec5_tail)
    .replace("def Cval (s : Finset (Fin 9))", "def Cval {N : ℕ} (s : Finset (Fin N))")
    .replace("def Dval (s : Finset (Fin 9))", "def Dval {N : ℕ} (s : Finset (Fin N))")
    .replace("def seedPt (ε : ℝ) : ML5L ⊕ ML5R → ℂ", "def seedPt {d : ℕ} (ε : ℝ) : MLL d ⊕ MLR d → ℂ")
    .replace("lemma seedPt_inl_re (ε : ℝ) (A : ML5L)", "lemma seedPt_inl_re {d : ℕ} (ε : ℝ) (A : MLL d)")
    .replace("lemma seedPt_inl_im (ε : ℝ) (A : ML5L)", "lemma seedPt_inl_im {d : ℕ} (ε : ℝ) (A : MLL d)")
    .replace("lemma seedPt_inr_re (ε : ℝ) (B : ML5R)", "lemma seedPt_inr_re {d : ℕ} (ε : ℝ) (B : MLR d)")
    .replace("lemma seedPt_inr_im (ε : ℝ) (B : ML5R)", "lemma seedPt_inr_im {d : ℕ} (ε : ℝ) (B : MLR d)")
    .replace("lemma seed_edge_norm_sq (ε : ℝ) (e : ML5E)", "lemma seed_edge_norm_sq {d : ℕ} (ε : ℝ) (e : MLE d)")
    .replace("def corrW (e : ML5E) (ε : ℝ)", "def corrW {d : ℕ} (e : MLE d) (ε : ℝ)")
    .replace("private lemma seed_exists_good_eps :", "private lemma seed_exists_good_eps (d q : ℕ) (hq : 2 ≤ q) :")
    .replace(
        "  classical\n  -- Helper:",
        "  classical\n  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by\n    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq\n    linarith\n  -- Helper:",
    )
    .replace(
        "haveI : Nonempty (ML5L ⊕ ML5R) := ⟨Sum.inl ⟨{0, 1, 2, 3}, by decide⟩⟩",
        "haveI : Nonempty (MLL d ⊕ MLR d) := ⟨Sum.inl (nonempty_MLL d).some⟩",
    )
    .replace("5 * ∑ e : ML5E, ‖corrW e ε - 1‖", "(((q : ℝ) - 1) * ∑ e : MLE d, ‖corrW e ε - 1‖)")
    .replace("cmin / (10 * (Fintype.card ML5E : ℝ))", "(cmin / (2 * ((q : ℝ) - 1) * (Fintype.card (MLE d) : ℝ)))")
    .replace("card_ML5E_pos", "(card_MLE_pos d)")
    .replace("Fintype.card ML5E", "Fintype.card (MLE d)")
    .replace("ML5L", "MLL d")
    .replace("ML5R", "MLR d")
    .replace("ML5E", "MLE d")
)

sec6_deriv = "\n".join(lines[1020:1104])
sec6_sep = (
    "\n".join(lines[1104:1636])
    .replace("(hEne : Nonempty E) (hLne : Nonempty L) (hRne : Nonempty R)",
             "(hEne : Nonempty E) (hLne : Nonempty L) (hRne : Nonempty R) (q : ℕ)")
    .replace("(6 - 1 : ℝ)", "((q : ℝ) - 1)")
    .replace("5 * ∑ e : E, ‖w0 e - 1‖", "(((q : ℝ) - 1) * ∑ e : E, ‖w0 e - 1‖)")
    .replace("5 * ∑ e : E, ‖wRot ρ e - 1‖", "(((q : ℝ) - 1) * ∑ e : E, ‖wRot ρ e - 1‖)")
    .replace("Fin 6", "Fin q")
    .replace("have h := hρU.2.2.2 i j hij; convert h using 2; norm_num", "exact hρU.2.2.2 i j hij")
)

HEADER = """/-
Copyright 2025 The Formal Conjectures Authors (problem statements, Apache-2.0).
Proofs by AlpLab (2026, Apache-2.0).

Scope of verification (FormalConjectures/ErdosProblems/97.lean):
- Proves:
  1. `Erdos97.exists_convexIndep_hasNUnitDistanceProperty` (arbitrary `k : ℕ`, `HasNUnitDistanceProperty (k + 1) A`)
  2. `Erdos97.erdos_97` (live upstream signature)
  3. `Erdos97.erdos_97.variants.k_equidistant` (live upstream signature)
  4. `Erdos97.erdos_97.variants.three_unit_distance` (IS-LEANKAPI-E97-3UD)
  5. `Erdos97.erdos_97.variants.three_equidistant`
  6. `Erdos97.isCut_no_unit_rhombus` and `Erdos97.isCut_hasNUnitDistance_card_ge` (`2 * (k * (k - 1) + 1) ≤ V.card`)
- Does NOT prove `Erdos97.erdos_97.variants.three_unit_distance_cut_min` (`n = 20`; this file establishes `14 ≤ V.card`).
-/
import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

open EuclideanGeometry
open Real

namespace Erdos97

def HasNEquidistantPointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ n

def HasNEquidistantPointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNEquidistantPointsAt n A p

def HasNEquidistantProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNEquidistantPointsOn n A A

def HasNUnitDistancePointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  (A.filter fun q ↦ dist p q = 1).card ≥ n

def HasNUnitDistancePointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNUnitDistancePointsAt n A p

def HasNUnitDistanceProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNUnitDistancePointsOn n A A

def IsCut (V A B : Finset ℝ²) : Prop :=
  A ∪ B = V ∧ Disjoint A B ∧
  Disjoint (convexHull ℝ (A : Set ℝ²)) (convexHull ℝ (B : Set ℝ²))

section UniversalUnitDistanceProof

open scoped BigOperators ComplexConjugate Topology

/-! ### 1. Embedding `ℂ → ℝ²` and support-functional convexity -/
"""

SEC2 = """
/-! ### 2. Parametric minimum-degree deletion lemma for arbitrary `k : ℕ` -/

private lemma exists_min_deg (k : ℕ) (P : Finset ℝ²)
    (h : 2 * k * P.card < ∑ p ∈ P, (P.filter fun q => dist p q = 1).card) :
    ∃ A : Finset ℝ², A ⊆ P ∧ A.Nonempty ∧ HasNUnitDistanceProperty (k + 1) A := by
  classical
  induction hcard : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    by_cases hall : ∀ p ∈ P, (P.filter fun q => dist p q = 1).card ≥ k + 1
    · refine ⟨P, Finset.Subset.rfl, ?_, hall⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at h
    · push Not at hall
      rcases hall with ⟨v, hvP, hvdeg⟩
      let P' := P.erase v
      have hcard' : P'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hvP
      have hsum_drop :
          ∑ p ∈ P, (P.filter fun q => dist p q = 1).card ≤
            (∑ p ∈ P', (P'.filter fun q => dist p q = 1).card) + 2 * k := by
        rw [← Finset.add_sum_erase _ _ hvP]
        have hterm : ∀ p ∈ P',
            (P.filter fun q => dist p q = 1).card ≤
              (P'.filter fun q => dist p q = 1).card + if dist p v = 1 then 1 else 0 := by
          intro p _
          have hsub : P.filter (fun q => dist p q = 1) ⊆
              (P'.filter (fun q => dist p q = 1)) ∪
                (if dist p v = 1 then {v} else ∅) := by
            intro q hq
            rw [Finset.mem_filter] at hq
            by_cases hqv : q = v
            · subst hqv
              rw [Finset.mem_union]
              right
              simp [hq.2]
            · rw [Finset.mem_union]
              left
              exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqv, hq.1⟩, hq.2⟩
          calc (P.filter fun q => dist p q = 1).card
              ≤ ((P'.filter fun q => dist p q = 1) ∪
                  (if dist p v = 1 then {v} else ∅)).card := Finset.card_le_card hsub
            _ ≤ (P'.filter fun q => dist p q = 1).card +
                  (if dist p v = 1 then ({v} : Finset ℝ²) else ∅).card := Finset.card_union_le _ _
            _ = (P'.filter fun q => dist p q = 1).card + if dist p v = 1 then 1 else 0 := by
                split_ifs <;> simp
        have hsum1 := Finset.sum_le_sum hterm
        rw [Finset.sum_add_distrib] at hsum1
        have hsum_if : (∑ p ∈ P', if dist p v = 1 then 1 else 0) ≤
            (P.filter fun q => dist v q = 1).card := by
          rw [← Finset.card_filter]
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨Finset.mem_of_mem_erase hp.1, by rw [dist_comm]; exact hp.2⟩
        change (P.filter fun q => dist v q = 1).card +
          ∑ p ∈ P', (P.filter fun q => dist p q = 1).card ≤ _
        omega
      have hP'card : P'.card + 1 = P.card := Finset.card_erase_add_one hvP
      have hmul : 2 * k * P.card = 2 * k * P'.card + 2 * k := by
        rw [← hP'card]; ring
      have h' : 2 * k * P'.card < ∑ p ∈ P', (P'.filter fun q => dist p q = 1).card := by
        omega
      rcases ih P'.card hcard' P' h' rfl with ⟨A, hAP', hAne, hAk⟩
      exact ⟨A, hAP'.trans (Finset.erase_subset v P), hAne, hAk⟩

/-! ### 3. Polymorphic products of rotations lemma -/
"""

SEC4_HEAD = """
/-! ### 4. Parametric middle-levels graph `(d, d + 1)` over `Fin (2 * d + 1)` and base-5 digits -/

private abbrev MLL (d : ℕ) := {s : Finset (Fin (2 * d + 1)) // s.card = d}
private abbrev MLR (d : ℕ) := {s : Finset (Fin (2 * d + 1)) // s.card = d + 1}
private abbrev MLE (d : ℕ) := {p : MLL d × MLR d // p.1.1 ⊆ p.2.1}

private lemma card_MLL_eq_MLR (d : ℕ) : Fintype.card (MLL d) = Fintype.card (MLR d) := by
  refine Fintype.card_congr ?_
  exact
    { toFun := fun s => ⟨s.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega⟩
      invFun := fun t => ⟨t.1ᶜ, by rw [Finset.card_compl, Fintype.card_fin, t.2]; omega⟩
      left_inv := fun s => by ext1; exact compl_compl s.1
      right_inv := fun t => by ext1; exact compl_compl t.1 }

private lemma card_MLE_eq (d : ℕ) : Fintype.card (MLE d) = (d + 1) * Fintype.card (MLL d) := by
  classical
  have h1 : Fintype.card (MLE d) =
      ∑ s : MLL d, (Finset.univ.filter fun t : MLR d => s.1 ⊆ t.1).card := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => (Finset.card_filter _ _).symm
  rw [h1]
  have hdeg : ∀ s : MLL d, (Finset.univ.filter fun t : MLR d => s.1 ⊆ t.1).card = d + 1 := by
    intro s
    have hcompl : s.1ᶜ.card = d + 1 := by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega
    refine Eq.trans ?_ hcompl
    apply Finset.card_bij (fun t _ => (t.1 \\ s.1).min' (by
      rw [Finset.sdiff_nonempty]
      intro hsub
      have := Finset.card_le_card hsub
      rw [s.2, t.2] at this; omega))
    · intro t ht
      have hmem := Finset.min'_mem (t.1 \\ s.1) (by
        rw [Finset.sdiff_nonempty]; intro hsub; have := Finset.card_le_card hsub
        rw [s.2, t.2] at this; omega)
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hmem).2
    · intro t1 ht1 t2 ht2 hEq
      have hst1 : s.1 ⊆ t1.1 := (Finset.mem_filter.mp ht1).2
      have hst2 : s.1 ⊆ t2.1 := (Finset.mem_filter.mp ht2).2
      have hc1 : (t1.1 \\ s.1).card = 1 := by rw [Finset.card_sdiff_of_subset hst1, t1.2, s.2]; omega
      have hc2 : (t2.1 \\ s.1).card = 1 := by rw [Finset.card_sdiff_of_subset hst2, t2.2, s.2]; omega
      rcases Finset.card_eq_one.mp hc1 with ⟨x1, hx1⟩
      rcases Finset.card_eq_one.mp hc2 with ⟨x2, hx2⟩
      have hm1 : (t1.1 \\ s.1).min' (by rw [hx1]; exact Finset.singleton_nonempty _) = x1 := by simp [hx1]
      have hm2 : (t2.1 \\ s.1).min' (by rw [hx2]; exact Finset.singleton_nonempty _) = x2 := by simp [hx2]
      rw [hm1, hm2] at hEq
      ext1
      rw [← Finset.sdiff_union_of_subset hst1, ← Finset.sdiff_union_of_subset hst2, hx1, hx2, hEq]
    · intro x hx
      have hxns : x ∉ s.1 := Finset.mem_compl.mp hx
      let t : MLR d := ⟨insert x s.1, by rw [Finset.card_insert_of_notMem hxns, s.2]⟩
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_insert x s.1⟩, ?_⟩
      have hdiff : t.1 \\ s.1 = {x} := by
        ext y; simp [t, hxns]
      simp [hdiff]
  rw [Finset.sum_congr rfl fun s _ => hdeg s, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private lemma nonempty_MLL (d : ℕ) : Nonempty (MLL d) := by
  let f : Fin d ↪ Fin (2 * d + 1) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
  refine ⟨⟨Finset.univ.map f, ?_⟩⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma nonempty_MLR (d : ℕ) : Nonempty (MLR d) := by
  let f : Fin (d + 1) ↪ Fin (2 * d + 1) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
  refine ⟨⟨Finset.univ.map f, ?_⟩⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_MLL_pos (d : ℕ) : 0 < Fintype.card (MLL d) := by
  haveI := nonempty_MLL d
  exact Fintype.card_pos

private lemma card_MLE_pos (d : ℕ) : 0 < Fintype.card (MLE d) := by
  rw [card_MLE_eq d]
  exact Nat.mul_pos (by omega) (card_MLL_pos d)

private def digitX {N : ℕ} (s : Finset (Fin N)) : ℝ := ∑ j ∈ s, (5 : ℝ) ^ j.val
private def digitT {N : ℕ} (s : Finset (Fin N)) : ℝ := 1 + ∑ j ∈ s, (25 : ℝ) ^ j.val

private lemma digitT_pos {N : ℕ} (s : Finset (Fin N)) : 0 < digitT s := by
  unfold digitT
  have : 0 ≤ ∑ j ∈ s, (25 : ℝ) ^ j.val := Finset.sum_nonneg fun _ _ => by positivity
  linarith

private lemma digit_edge {d : ℕ} (e : MLE d) :
    digitT e.1.2.1 - digitT e.1.1.1 = (digitX e.1.2.1 - digitX e.1.1.1) ^ 2 ∧
    0 < digitX e.1.2.1 - digitX e.1.1.1 := by
  have hst : e.1.1.1 ⊆ e.1.2.1 := e.2
  have hcard : (e.1.2.1 \\ e.1.1.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset hst, e.1.2.2, e.1.1.2]; omega
  rcases Finset.card_eq_one.mp hcard with ⟨j, hj⟩
  have hjns : j ∉ e.1.1.1 := (Finset.mem_sdiff.mp (by rw [hj]; exact Finset.mem_singleton_self j)).2
  have ht : e.1.2.1 = insert j e.1.1.1 := by
    rw [← Finset.sdiff_union_of_subset hst, hj, Finset.singleton_union]
  have hX : digitX e.1.2.1 - digitX e.1.1.1 = (5 : ℝ) ^ j.val := by
    simp only [digitX, ht, Finset.sum_insert hjns]; ring
  have hT : digitT e.1.2.1 - digitT e.1.1.1 = (25 : ℝ) ^ j.val := by
    simp only [digitT, ht, Finset.sum_insert hjns]; ring
  rw [hX, hT]
  refine ⟨?_, by positivity⟩
  have : (25 : ℝ) = (5 : ℝ) ^ 2 := by norm_num
  rw [this, ← pow_mul, ← pow_mul, mul_comm]
"""

TAIL = """
/-! ### 7. Universal `(k + 1)`-unit-distance convex polygon theorem and upstream corollaries -/

theorem exists_convexIndep_hasNUnitDistanceProperty (k : ℕ) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty (k + 1) A := by
  classical
  let d : ℕ := 2 * k
  let q : ℕ := 2 * k + 2
  have hq : 2 ≤ q := by omega
  rcases seed_exists_good_eps d q hq with
    ⟨ε, _, hb_ne0, hb_lt1, hb_inj0, hw0_norm, hw0_unit, hw0_im, hHh0⟩
  have hsimple : Function.Injective (fun e : MLE d => (e.1.1, e.1.2)) := by
    intro e1 e2 h; exact Subtype.ext (Prod.ext (congr_arg Prod.fst h) (congr_arg Prod.snd h))
  have hEne : Nonempty (MLE d) := Fintype.card_pos_iff.mp (card_MLE_pos d)
  have hLne : Nonempty (MLL d) := nonempty_MLL d
  have hRne : Nonempty (MLR d) := nonempty_MLR d
  rcases exists_separated_radii_gen (fun e : MLE d => e.1.1) (fun e : MLE d => e.1.2)
      hsimple hEne hLne hRne q (seedPt ε) (fun e => corrW e ε)
      hb_ne0 hb_lt1 hb_inj0 hw0_norm hw0_unit hw0_im hHh0 with
    ⟨b, w, hb_ne, hb_le, hb_inj, hw_norm, hw_unit, hHh, hW_inj⟩
  have hprod := products_of_rotations (fun e : MLE d => e.1.1) (fun e : MLE d => e.1.2)
    hsimple q hq b hb_ne hb_le hb_inj w hw_norm hw_unit hHh hW_inj
  dsimp only at hprod
  set P : Finset ℂ := Finset.univ.image (fun x : (MLL d ⊕ MLR d) × (MLE d → Fin q) =>
    b x.1 * ∏ e : MLE d, w e ^ (x.2 e).val)
  set PR : Finset ℝ² := P.image c2r
  have hPR_card : PR.card = Fintype.card (MLL d ⊕ MLR d) * q ^ Fintype.card (MLE d) := by
    rw [Finset.card_image_of_injective _ c2r_injective, hprod.1]
  have hdeg_gt : 2 * k * PR.card < ∑ p ∈ PR, (PR.filter fun p' => dist p p' = 1).card := by
    have hLpos : 0 < Fintype.card (MLL d) := card_MLL_pos d
    have hEpos : 0 < Fintype.card (MLE d) := card_MLE_pos d
    have hV : Fintype.card (MLL d ⊕ MLR d) = 2 * Fintype.card (MLL d) := by
      rw [Fintype.card_sum, card_MLL_eq_MLR d]; ring
    have hE : Fintype.card (MLE d) = (2 * k + 1) * Fintype.card (MLL d) := by
      simpa [d] using card_MLE_eq d
    have hpow : q ^ Fintype.card (MLE d) = (2 * k + 2) * q ^ (Fintype.card (MLE d) - 1) := by
      have h1 : Fintype.card (MLE d) = (Fintype.card (MLE d) - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ]
      dsimp [q]; ring
    have hq_pos : 0 < q := by omega
    have hpow_pos : 0 < q ^ (Fintype.card (MLE d) - 1) := pow_pos hq_pos _
    have hq_sub : q - 1 = 2 * k + 1 := by omega
    let M : ℕ := Fintype.card (MLL d) * q ^ (Fintype.card (MLE d) - 1)
    have hM_pos : 0 < M := Nat.mul_pos hLpos hpow_pos
    have h1 : 2 * k * PR.card = (8 * k ^ 2 + 8 * k) * M := by
      dsimp [M]; rw [hPR_card, hV, hpow]; ring
    have h2 : 2 * Fintype.card (MLE d) * (q - 1) * q ^ (Fintype.card (MLE d) - 1) =
        (8 * k ^ 2 + 8 * k + 2) * M := by
      dsimp [M]; rw [hE, hq_sub]; ring
    have hlt_coeff : 8 * k ^ 2 + 8 * k < 8 * k ^ 2 + 8 * k + 2 := by omega
    have h3 : 2 * k * PR.card < 2 * Fintype.card (MLE d) * (q - 1) * q ^ (Fintype.card (MLE d) - 1) := by
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right hlt_coeff hM_pos
    exact lt_of_lt_of_le h3 hprod.2.2
  rcases exists_min_deg k PR hdeg_gt with ⟨A, hAPR, hAne, hAk1⟩
  have hPR_conv : ConvexIndep (PR : Set ℝ²) := convexIndep_of_Hh hprod.2.1
  have hA_conv : ConvexIndep (A : Set ℝ²) := convexIndep_subset (Finset.coe_subset.mpr hAPR) hPR_conv
  exact ⟨A, hAne, hA_conv, hAk1⟩

private lemma hasNEquidistantProperty_of_unit {n : ℕ} {A : Finset ℝ²}
    (h : HasNUnitDistanceProperty n A) : HasNEquidistantProperty n A :=
  fun p hp => ⟨1, by norm_num, h p hp⟩

private lemma hasNUnitDistanceProperty_mono {m n : ℕ} {A : Finset ℝ²}
    (hmn : m ≤ n) (h : HasNUnitDistanceProperty n A) : HasNUnitDistanceProperty m A :=
  fun p hp => le_trans hmn (h p hp)

end UniversalUnitDistanceProof

theorem erdos_97 :
    ¬ ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty 4 A := by
  intro hall
  rcases exists_convexIndep_hasNUnitDistanceProperty 3 with ⟨A, hne, hconv, h4⟩
  exact hall A hne hconv (hasNEquidistantProperty_of_unit h4)

theorem erdos_97.variants.three_equidistant :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNEquidistantProperty 3 A := by
  rcases exists_convexIndep_hasNUnitDistanceProperty 2 with ⟨A, hne, hconv, h3⟩
  exact ⟨A, hne, hconv, hasNEquidistantProperty_of_unit h3⟩

theorem erdos_97.variants.k_equidistant :
    ¬ ∃ k : ℕ, ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty k A := by
  rintro ⟨k, hk⟩
  rcases exists_convexIndep_hasNUnitDistanceProperty k with ⟨A, hne, hconv, hk1⟩
  exact hk A hne hconv
    (hasNEquidistantProperty_of_unit (hasNUnitDistanceProperty_mono (Nat.le_succ k) hk1))

theorem erdos_97.variants.three_unit_distance :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ HasNUnitDistanceProperty 3 A :=
  exists_convexIndep_hasNUnitDistanceProperty 2

/-! ### 8. Euclidean Rhombus Midpoint Cut Obstruction (`K_{2,2}`-freeness) and Universal `2(k(k-1)+1)` Cut Lower Bound -/

section CutLowerBounds

private lemma sq_dist_eq_one_coords {x y : ℝ²} (h : dist x y = 1) :
    (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
  have hsq : dist x y ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two] at hsq
  simpa only [Real.dist_eq, sq_abs] using hsq

theorem isCut_no_unit_rhombus {V A B : Finset ℝ²} (hcut : IsCut V A B)
    {a1 a2 b1 b2 : ℝ²} (ha1 : a1 ∈ A) (ha2 : a2 ∈ A) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B)
    (ha : a1 ≠ a2) (hb : b1 ≠ b2) :
    ¬ (dist a1 b1 = 1 ∧ dist a1 b2 = 1 ∧ dist a2 b1 = 1 ∧ dist a2 b2 = 1) := by
  rintro ⟨h11, h12, h21, h22⟩
  have e11 := sq_dist_eq_one_coords h11
  have e12 := sq_dist_eq_one_coords h12
  have e21 := sq_dist_eq_one_coords h21
  have e22 := sq_dist_eq_one_coords h22
  have hu_nz : (a1 0 - a2 0) ^ 2 + (a1 1 - a2 1) ^ 2 ≠ 0 := by
    intro h0
    apply ha
    ext i; fin_cases i
    · nlinarith [sq_nonneg (a1 0 - a2 0), sq_nonneg (a1 1 - a2 1)]
    · nlinarith [sq_nonneg (a1 0 - a2 0), sq_nonneg (a1 1 - a2 1)]
  have hv_nz : (b1 0 - b2 0) ^ 2 + (b1 1 - b2 1) ^ 2 ≠ 0 := by
    intro h0
    apply hb
    ext i; fin_cases i
    · nlinarith [sq_nonneg (b1 0 - b2 0), sq_nonneg (b1 1 - b2 1)]
    · nlinarith [sq_nonneg (b1 0 - b2 0), sq_nonneg (b1 1 - b2 1)]
  set u0 : ℝ := a1 0 - a2 0
  set u1 : ℝ := a1 1 - a2 1
  set v0 : ℝ := b1 0 - b2 0
  set v1 : ℝ := b1 1 - b2 1
  set w0 : ℝ := a1 0 + a2 0 - (b1 0 + b2 0)
  set w1 : ℝ := a1 1 + a2 1 - (b1 1 + b2 1)
  have huv : u0 * v0 + u1 * v1 = 0 := by
    dsimp [u0, u1, v0, v1]; linarith
  have huw : u0 * w0 + u1 * w1 = 0 := by
    dsimp [u0, u1, w0, w1]; linarith
  have hvw : v0 * w0 + v1 * w1 = 0 := by
    dsimp [v0, v1, w0, w1]; linarith
  have hdet_sq : (u0 * v1 - u1 * v0) ^ 2 = (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by
    linear_combination -((u0 * v0 + u1 * v1) * huv)
  have hdet_nz : u0 * v1 - u1 * v0 ≠ 0 := by
    intro hd
    have hprod_nz : (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) ≠ 0 := mul_ne_zero hu_nz hv_nz
    rw [hd, zero_pow (by norm_num)] at hdet_sq
    exact hprod_nz hdet_sq.symm
  have hw0 : w0 = 0 := by
    have hc : (u0 * v1 - u1 * v0) * w0 = 0 := by
      linear_combination v1 * huw - u1 * hvw
    exact (mul_eq_zero.mp hc).resolve_left hdet_nz
  have hw1 : w1 = 0 := by
    have hc : (u0 * v1 - u1 * v0) * w1 = 0 := by
      linear_combination -v0 * huw + u0 * hvw
    exact (mul_eq_zero.mp hc).resolve_left hdet_nz
  let mA : ℝ² := (1 / 2 : ℝ) • a1 + (1 / 2 : ℝ) • a2
  let mB : ℝ² := (1 / 2 : ℝ) • b1 + (1 / 2 : ℝ) • b2
  have hm_eq : mA = mB := by
    ext i; fin_cases i
    · simp only [mA, mB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [w0] at hw0; linarith
    · simp only [mA, mB, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp [w1] at hw1; linarith
  have hmA : mA ∈ convexHull ℝ (A : Set ℝ²) :=
    (convex_convexHull ℝ (A : Set ℝ²)) (subset_convexHull ℝ (A : Set ℝ²) ha1)
      (subset_convexHull ℝ (A : Set ℝ²) ha2) (by norm_num) (by norm_num) (by norm_num)
  have hmB : mB ∈ convexHull ℝ (B : Set ℝ²) :=
    (convex_convexHull ℝ (B : Set ℝ²)) (subset_convexHull ℝ (B : Set ℝ²) hb1)
      (subset_convexHull ℝ (B : Set ℝ²) hb2) (by norm_num) (by norm_num) (by norm_num)
  rw [hm_eq] at hmA
  exact Set.disjoint_left.mp hcut.2.2 hmA hmB

private lemma isCut_side_card_ge {V A B : Finset ℝ²} (hcut : IsCut V A B)
    (k : ℕ) (hk : 1 ≤ k) (hA : A.Nonempty)
    (hAB : HasNUnitDistancePointsOn k B A) (hBA : HasNUnitDistancePointsOn k A B) :
    k * (k - 1) + 1 ≤ A.card := by
  classical
  rcases hA with ⟨a0, ha0⟩
  let N : Finset ℝ² := B.filter (fun b => dist a0 b = 1)
  have hN_card : k ≤ N.card := hAB a0 ha0
  let F : ℝ² → Finset ℝ² := fun b => (A.erase a0).filter (fun a => dist b a = 1)
  have hF_card : ∀ b ∈ N, k - 1 ≤ (F b).card := by
    intro b hbN
    have hbB : b ∈ B := (Finset.mem_filter.mp hbN).1
    have hdegB : k ≤ (A.filter fun a => dist b a = 1).card := hBA b hbB
    have hsub : A.filter (fun a => dist b a = 1) ⊆ insert a0 (F b) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      by_cases ha_eq : a = a0
      · subst ha_eq; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha_eq, ha.1⟩, ha.2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le a0 (F b))
    omega
  have hdisj : (N : Set ℝ²).PairwiseDisjoint F := by
    intro b1 hb1 b2 hb2 hne
    rw [Finset.disjoint_left]
    intro a haF1 haF2
    rw [Finset.mem_coe] at hb1 hb2
    have hb1_filt := Finset.mem_filter.mp hb1
    have hb2_filt := Finset.mem_filter.mp hb2
    have ha1_filt := Finset.mem_filter.mp haF1
    have ha2_filt := Finset.mem_filter.mp haF2
    have ha_er := Finset.mem_erase.mp ha1_filt.1
    exact isCut_no_unit_rhombus hcut ha0 ha_er.2 hb1_filt.1 hb2_filt.1 ha_er.1.symm hne
      ⟨hb1_filt.2, hb2_filt.2, by rw [dist_comm]; exact ha1_filt.2, by rw [dist_comm]; exact ha2_filt.2⟩
  have hbi_sub : N.biUnion F ⊆ A.erase a0 := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨b, _, hab⟩
    exact (Finset.mem_filter.mp hab).1
  have hsum_le : N.card * (k - 1) ≤ (A.erase a0).card := by
    calc N.card * (k - 1)
        = ∑ _b ∈ N, (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ N, (F b).card := Finset.sum_le_sum hF_card
      _ = (N.biUnion F).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (A.erase a0).card := Finset.card_le_card hbi_sub
  have hmul_le : k * (k - 1) ≤ N.card * (k - 1) := Nat.mul_le_mul_right (k - 1) hN_card
  have hA_er : (A.erase a0).card + 1 = A.card := Finset.card_erase_add_one ha0
  omega

theorem isCut_hasNUnitDistance_card_ge {V A B : Finset ℝ²} (hcut : IsCut V A B)
    (k : ℕ) (hk : 1 ≤ k) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : HasNUnitDistancePointsOn k B A) (hBA : HasNUnitDistancePointsOn k A B) :
    2 * (k * (k - 1) + 1) ≤ V.card := by
  have hcut_symm : IsCut V B A :=
    ⟨by rw [Finset.union_comm]; exact hcut.1, hcut.2.1.symm, hcut.2.2.symm⟩
  have h1 : k * (k - 1) + 1 ≤ A.card := isCut_side_card_ge hcut k hk hA hAB hBA
  have h2 : k * (k - 1) + 1 ≤ B.card := isCut_side_card_ge hcut_symm k hk hB hBA hAB
  have hV : V.card = A.card + B.card := by
    rw [← hcut.1, Finset.card_union_of_disjoint hcut.2.1]
  omega

theorem isCut_two_unit_card_ge_six {V A B : Finset ℝ²} (hcut : IsCut V A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : HasNUnitDistancePointsOn 2 B A) (hBA : HasNUnitDistancePointsOn 2 A B) :
    6 ≤ V.card := by
  simpa using isCut_hasNUnitDistance_card_ge hcut 2 (by norm_num) hA hB hAB hBA

theorem isCut_three_unit_card_ge_fourteen {V A B : Finset ℝ²} (hcut : IsCut V A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : HasNUnitDistancePointsOn 3 B A) (hBA : HasNUnitDistancePointsOn 3 A B) :
    14 ≤ V.card := by
  simpa using isCut_hasNUnitDistance_card_ge hcut 3 (by norm_num) hA hB hAB hBA

end CutLowerBounds

end Erdos97
"""

out = "\n".join([HEADER, sec1, SEC2, sec3, SEC4_HEAD, sec4_digit_bounds, "\n/-! ### 5. Seed points and O(eps^3) rotation corrections -/\n", sec5, "\n/-! ### 6. Mixed derivative and radius separation -/\n", sec6_deriv, sec6_sep, TAIL])
if chr(36) in out:
    raise RuntimeError("Forbidden ASCII-36 byte detected!")
body = "\n".join(out.splitlines()[25:])
for bad in ["sorry", "admit", "native_decide", "decide", "set_option"]:
    if bad in body:
        raise RuntimeError(f"Forbidden token {bad} in body!")
DST.write_text(out, encoding="utf-8")
print(f"Wrote {DST} ({len(out)} chars, {len(out.splitlines())} lines)")
