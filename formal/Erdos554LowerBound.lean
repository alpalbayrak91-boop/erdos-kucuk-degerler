-- SPDX-License-Identifier: MIT
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 554 — Bondy–Erdős (1973) / Erdős–Graham (1975) Lower Bound

What this file proves:
- Universal lower bound `∀ n ≥ 1, ∀ k ≥ 1, n * 2^k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1))`
  matching the exact upstream `Erdos554.erdos_554.variants.lower_bound` signature in
  `google-deepmind/formal-conjectures/FormalConjectures/ErdosProblems/554.lean`.
- Multicolor Ramsey existence for finite complete graphs (`ramsey_complete_exists`), proving
  nonemptiness of the `sInf` set in `multicolourGraphRamsey`.
- Explicit `k`-edge-coloring of `K_{n * 2^k}` via quotient-block bit-differentiation
  with no monochromatic `C_{2n+1}` in any color class.

What this file does NOT prove:
- The open conjecture `erdos_554` (`R_k(C_{2n+1}) / R_k(K_3) → 0`).
- The upper bounds (`2n(k+2)!`, ACJMR26) or Day–Johnson / Jenssen–Skokan asymptotic theorems.
- Does not use `sorry`, `native_decide`, or finite-only `decide` checks.
-/

open SimpleGraph

namespace Erdos554LowerBound

/-- Exact upstream definition from `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey`. -/
noncomputable def multicolourGraphRamsey {α : Type*} [Fintype α] (k : ℕ) (G : SimpleGraph α) : ℕ :=
  sInf {n : ℕ | ∀ C : TopEdgeLabeling (Fin n) (Fin k), ∃ i, G.IsContained (C.labelGraph i)}

/-- Pullback of a `TopEdgeLabeling` along an injection preserves non-containment. -/
lemma copy_of_pullback {V W K α : Type*} {G : SimpleGraph α} (C : TopEdgeLabeling W K)
    (f : V ↪ W) (i : K) (h : G.IsContained ((C.pullback f).labelGraph i)) :
    G.IsContained (C.labelGraph i) := by
  rcases h with ⟨φ⟩
  refine ⟨⟨⟨f ∘ φ.toHom, ?_⟩, f.injective.comp φ.injective⟩⟩
  intro a b hab
  have h' := (TopEdgeLabeling.labelGraph_adj (φ a) (φ b)).mp (φ.toHom.map_rel' hab)
  rcases h' with ⟨hne, hcol⟩
  rw [TopEdgeLabeling.labelGraph_adj]
  exact ⟨f.injective.ne hne, hcol⟩

/-- Any graph `G` on `Fin m` is contained in `H` if `completeGraph (Fin m)` is contained in `H`. -/
lemma isContained_of_completeGraph {V : Type*} {m : ℕ} {G : SimpleGraph (Fin m)}
    {H : SimpleGraph V} (h : (completeGraph (Fin m)).IsContained H) : G.IsContained H := by
  rcases h with ⟨φ⟩
  refine ⟨⟨⟨φ.toHom, fun hab => φ.toHom.map_rel' (G.ne_of_adj hab)⟩, φ.injective⟩⟩

/-- Multicolor Ramsey existence for complete graphs: for `k ≥ 1` and any clique sizes `r : Fin k → ℕ`,
there exists `N` such that every `k`-coloring of `K_N` has a color-`i` clique of size `r i`. -/
theorem ramsey_complete_exists (k : ℕ) (hk : 1 ≤ k) :
    ∀ (s : ℕ) (r : Fin k → ℕ), (∑ i : Fin k, r i) = s →
      ∃ N : ℕ, ∀ C : TopEdgeLabeling (Fin N) (Fin k),
        ∃ i : Fin k, (completeGraph (Fin (r i))).IsContained (C.labelGraph i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro r hs
    by_cases h0 : ∃ i : Fin k, r i = 0
    · rcases h0 with ⟨i, hi⟩
      refine ⟨0, fun C => ⟨i, ?_⟩⟩
      refine ⟨⟨⟨fun x => Fin.elim0 (hi ▸ x), fun {a} _ _ => Fin.elim0 (hi ▸ a)⟩,
        fun x => Fin.elim0 (hi ▸ x)⟩⟩
    · push Not at h0
      by_cases h1 : ∃ i : Fin k, r i = 1
      · rcases h1 with ⟨i, hi⟩
        refine ⟨1, fun C => ⟨i, ?_⟩⟩
        refine ⟨⟨⟨fun _ => ⟨0, by omega⟩, fun {a b} hab => by
          exfalso
          have ha : a.val < 1 := by omega
          have hb : b.val < 1 := by omega
          exact hab (Fin.ext (by omega))⟩, fun a b _ => by
          have ha : a.val < 1 := by omega
          have hb : b.val < 1 := by omega
          ext; omega⟩⟩
      · push Not at h1
        have hge2 : ∀ i : Fin k, 2 ≤ r i := fun i => by
          have := h0 i; have := h1 i; omega
        have hrec : ∀ j : Fin k, ∃ Nj : ℕ, ∀ C : TopEdgeLabeling (Fin Nj) (Fin k),
            ∃ i : Fin k, (completeGraph (Fin (Function.update r j (r j - 1) i))).IsContained (C.labelGraph i) := by
          intro j
          have hsum_lt : (∑ i : Fin k, Function.update r j (r j - 1) i) < s := by
            rw [← hs]
            refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
            · by_cases hij : i = j
              · subst hij; simp only [Function.update_self]; have := hge2 i; omega
              · simp [Function.update_of_ne hij]
            · simp only [Function.update_self]; have := hge2 j; omega
          exact ih _ hsum_lt (Function.update r j (r j - 1)) rfl
        choose Nvec hNvec using hrec
        refine ⟨1 + ∑ j : Fin k, Nvec j, fun C => ?_⟩
        let v0 : Fin (1 + ∑ j : Fin k, Nvec j) := ⟨0, by omega⟩
        let S : Fin k → Finset (Fin (1 + ∑ j : Fin k, Nvec j)) :=
          fun j => (Finset.univ.erase v0).filter (fun v => ∃ hv : v ≠ v0, C.get v0 v hv.symm = j)
        have hsumS : ∑ j : Fin k, (S j).card = ∑ j : Fin k, Nvec j := by
          have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k)) S := by
            intro j1 _ j2 _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [S, Finset.mem_filter] at hv1 hv2
            rcases hv1.2 with ⟨hv, hc1⟩
            rcases hv2.2 with ⟨_, hc2⟩
            exact hne (hc1.symm.trans hc2)
          have hunion : Finset.univ.biUnion S = Finset.univ.erase v0 := by
            ext v
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_filter,
              Finset.mem_erase, and_true]
            constructor
            · rintro ⟨_, hv, _⟩; exact hv
            · intro hv
              exact ⟨C.get v0 v hv.symm, hv, hv, rfl⟩
          rw [← Finset.card_biUnion (fun a ha b hb hab => hdisj ha hb hab), hunion,
            Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_univ, Fintype.card_fin]
          omega
        have hexj : ∃ j : Fin k, Nvec j ≤ (S j).card := by
          by_contra hall
          push Not at hall
          have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hlt := Finset.sum_lt_sum_of_nonempty hne_univ (fun j _ => hall j)
          omega
        rcases hexj with ⟨j, hj⟩
        let eS : Fin (S j).card ≃ S j := (Finset.equivFin (S j)).symm
        let ι : Fin (Nvec j) ↪ Fin (1 + ∑ i : Fin k, Nvec i) :=
          (Fin.castLEEmb hj).trans ⟨fun t => (eS t).1, Subtype.val_injective.comp eS.injective⟩
        have hι_mem : ∀ t : Fin (Nvec j), ι t ∈ S j := fun t => (eS (Fin.castLEEmb hj t)).2
        obtain ⟨i, hi⟩ := hNvec j (C.pullback ι)
        by_cases hij : i = j
        · subst hij
          have heq : Function.update r i (r i - 1) i = r i - 1 := Function.update_self i (r i - 1) r
          rw [heq] at hi
          rcases hi with ⟨φ⟩
          refine ⟨i, ⟨⟨⟨fun x => if hx : x.val < r i - 1 then ι (φ ⟨x.val, hx⟩) else v0, ?_⟩, ?_⟩⟩⟩
          · intro a b hab
            by_cases ha : a.val < r i - 1 <;> by_cases hb : b.val < r i - 1
            · rw [dite_eq_left ha, dite_eq_left hb]
              have hab' : (⟨a.val, ha⟩ : Fin (r i - 1)) ≠ ⟨b.val, hb⟩ := by
                intro h; exact hab (Fin.ext (by simpa using congrArg Fin.val h))
              have hφ := (TopEdgeLabeling.labelGraph_adj _ _).mp (φ.toHom.map_rel' hab')
              rcases hφ with ⟨hneφ, hcolφ⟩
              rw [TopEdgeLabeling.labelGraph_adj]
              exact ⟨ι.injective.ne hneφ, hcolφ⟩
            · rw [dite_eq_left ha, dite_eq_right hb]
              have hmem := hι_mem (φ ⟨a.val, ha⟩)
              simp only [S, Finset.mem_filter, Finset.mem_erase] at hmem
              rcases hmem.2 with ⟨hv, hcol⟩
              rw [TopEdgeLabeling.labelGraph_adj]
              refine ⟨hv, ?_⟩
              rw [EdgeLabeling.get_comm]
              exact hcol
            · rw [dite_eq_right ha, dite_eq_left hb]
              have hmem := hι_mem (φ ⟨b.val, hb⟩)
              simp only [S, Finset.mem_filter, Finset.mem_erase] at hmem
              rcases hmem.2 with ⟨hv, hcol⟩
              rw [TopEdgeLabeling.labelGraph_adj]
              exact ⟨hv.symm, hcol⟩
            · exfalso
              have ha' : a.val = r i - 1 := by have := a.isLt; have := hge2 i; omega
              have hb' : b.val = r i - 1 := by have := b.isLt; have := hge2 i; omega
              exact hab (Fin.ext (by omega))
          · intro a b hab
            change (if hx : a.val < r i - 1 then ι (φ ⟨a.val, hx⟩) else v0) =
              (if hx : b.val < r i - 1 then ι (φ ⟨b.val, hx⟩) else v0) at hab
            by_cases ha : a.val < r i - 1 <;> by_cases hb : b.val < r i - 1
            · rw [dite_eq_left ha, dite_eq_left hb] at hab
              have h1 := φ.injective (ι.injective hab)
              exact Fin.ext (by simpa using congrArg Fin.val h1)
            · rw [dite_eq_left ha, dite_eq_right hb] at hab
              exfalso
              have hmem := hι_mem (φ ⟨a.val, ha⟩)
              rw [hab] at hmem
              simp only [S, Finset.mem_filter, Finset.mem_erase] at hmem
              exact hmem.1.1 rfl
            · rw [dite_eq_right ha, dite_eq_left hb] at hab
              exfalso
              have hmem := hι_mem (φ ⟨b.val, hb⟩)
              rw [← hab] at hmem
              simp only [S, Finset.mem_filter, Finset.mem_erase] at hmem
              exact hmem.1.1 rfl
            · have ha' : a.val = r i - 1 := by have := a.isLt; have := hge2 i; omega
              have hb' : b.val = r i - 1 := by have := b.isLt; have := hge2 i; omega
              exact Fin.ext (by omega)
        · have heq : Function.update r j (r j - 1) i = r i := Function.update_of_ne hij (r j - 1) r
          rw [heq] at hi
          exact ⟨i, copy_of_pullback C ι i hi⟩

/-- Two distinct naturals `< 2^m` differ at some bit position `< m`. -/
lemma exists_diff_bit {m a b : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ m) (hab : a ≠ b) :
    ∃ j : ℕ, j < m ∧ a.testBit j ≠ b.testBit j := by
  by_contra hall
  push Not at hall
  apply hab
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hjm : j < m
  · exact hall j hjm
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

/-- Helper: in `cycleGraph (2 * n + 1)` with `n ≥ 1`, vertex `t` is adjacent to `t + 1`. -/
lemma cycleGraph_adj_succ_odd (n : ℕ) (hn : 1 ≤ n) (t : Fin (2 * n + 1)) :
    (cycleGraph (2 * n + 1)).Adj t (t + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    exact (cycleGraph_adj (n := 2 * m + 1)).mpr (Or.inr (by simp))

/-- Quotient bound: for `x : Fin (n * 2^k)` with `k ≥ 1`, `x.val / (2 * n) < 2^(k - 1)`. -/
lemma quotient_lt_pow {n k : ℕ} (hk : 1 ≤ k) (x : Fin (n * 2 ^ k)) :
    x.val / (2 * n) < 2 ^ (k - 1) := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hx : x.val < (2 * n) * 2 ^ (k - 1) := by
    calc x.val < n * 2 ^ k := x.isLt
      _ = n * (2 * 2 ^ (k - 1)) := by rw [hpow]
      _ = (2 * n) * 2 ^ (k - 1) := by ring
  exact Nat.div_lt_of_lt_mul hx

/-- Explicit Bondy–Erdős / Erdős–Graham `k`-edge-coloring of `K_{n * 2^k}` with no
monochromatic `C_{2n+1}`. -/
noncomputable def bondyErdosColoring (n k : ℕ) (hk : 1 ≤ k) :
    TopEdgeLabeling (Fin (n * 2 ^ k)) (Fin k) :=
  EdgeLabeling.mk
    (fun x y _ =>
      if hq : x.val / (2 * n) = y.val / (2 * n) then
        ⟨0, by omega⟩
      else
        let h := exists_diff_bit (quotient_lt_pow hk x) (quotient_lt_pow hk y) hq
        ⟨Nat.find h + 1, by have := (Nat.find_spec h).1; omega⟩)
    (by
      intro x y _
      by_cases hq : x.val / (2 * n) = y.val / (2 * n)
      · rw [dite_eq_left hq, dite_eq_left hq.symm]
      · have hq' : y.val / (2 * n) ≠ x.val / (2 * n) := Ne.symm hq
        rw [dite_eq_right hq, dite_eq_right hq']
        ext; dsimp only; congr 1
        have h1 := exists_diff_bit (quotient_lt_pow hk x) (quotient_lt_pow hk y) hq
        have h2 := exists_diff_bit (quotient_lt_pow hk y) (quotient_lt_pow hk x) hq'
        have hiff : ∀ j : ℕ,
            (j < k - 1 ∧ (x.val / (2 * n)).testBit j ≠ (y.val / (2 * n)).testBit j) ↔
            (j < k - 1 ∧ (y.val / (2 * n)).testBit j ≠ (x.val / (2 * n)).testBit j) :=
          fun _ => ⟨fun ⟨ha, hb⟩ => ⟨ha, Ne.symm hb⟩, fun ⟨ha, hb⟩ => ⟨ha, Ne.symm hb⟩⟩
        exact ((Nat.find_eq_iff h1).mpr
          ⟨(hiff _).mpr (Nat.find_spec h2), fun m hm => mt (hiff m).mp (Nat.find_min h2 hm)⟩).symm)

/-- Color 0 in `bondyErdosColoring` forces equal quotients modulo `2 * n`. -/
lemma bondyErdosColoring_get_eq_zero {n k : ℕ} (hk : 1 ≤ k) {x y : Fin (n * 2 ^ k)}
    (hne : x ≠ y) (h : ((bondyErdosColoring n k hk).get x y hne).val = 0) :
    x.val / (2 * n) = y.val / (2 * n) := by
  rw [bondyErdosColoring, EdgeLabeling.get_mk] at h
  by_contra hq
  rw [dite_eq_right hq] at h
  dsimp only at h
  omega

/-- Color `j + 1` in `bondyErdosColoring` forces bit `j` of the quotient to flip. -/
lemma bondyErdosColoring_get_eq_succ {n k : ℕ} (hk : 1 ≤ k) {x y : Fin (n * 2 ^ k)}
    (hne : x ≠ y) {j : ℕ} (h : ((bondyErdosColoring n k hk).get x y hne).val = j + 1) :
    (x.val / (2 * n)).testBit j ≠ (y.val / (2 * n)).testBit j := by
  rw [bondyErdosColoring, EdgeLabeling.get_mk] at h
  by_cases hq : x.val / (2 * n) = y.val / (2 * n)
  · rw [dite_eq_left hq] at h
    dsimp only at h
    omega
  · rw [dite_eq_right hq] at h
    dsimp only at h
    have hspec := (Nat.find_spec (exists_diff_bit (quotient_lt_pow hk x) (quotient_lt_pow hk y) hq)).2
    have hj : Nat.find (exists_diff_bit (quotient_lt_pow hk x) (quotient_lt_pow hk y) hq) = j := by
      omega
    rwa [hj] at hspec

/-- The Bondy–Erdős coloring of `K_{n * 2^k}` contains no monochromatic `C_{2n+1}`. -/
theorem bondyErdosColoring_no_odd_cycle (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (c : Fin k) :
    ¬ (cycleGraph (2 * n + 1)).IsContained ((bondyErdosColoring n k hk).labelGraph c) := by
  rintro ⟨φ⟩
  by_cases hc : c.val = 0
  · -- Color 0: every edge preserves `x.val / (2 * n)`
    have hstep : ∀ t : Fin (2 * n + 1),
        (φ t).val / (2 * n) = (φ (t + 1)).val / (2 * n) := by
      intro t
      have hadj := (TopEdgeLabeling.labelGraph_adj (φ t) (φ (t + 1))).mp
        (φ.toHom.map_rel' (cycleGraph_adj_succ_odd n hn t))
      rcases hadj with ⟨hne, hcol⟩
      exact bondyErdosColoring_get_eq_zero hk hne (by rw [hcol, hc])
    have hconst : ∀ m : ℕ, (hm : m < 2 * n + 1) →
        (φ ⟨m, hm⟩).val / (2 * n) = (φ 0).val / (2 * n) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' : m < 2 * n + 1 := by omega
        have hsucc : (⟨m, hm'⟩ : Fin (2 * n + 1)) + 1 = ⟨m + 1, hm⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
        rw [← hsucc, ← hstep ⟨m, hm'⟩, ih hm']
    let g : Fin (2 * n + 1) → Fin (2 * n) := fun t => ⟨(φ t).val % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hmod : (φ a).val % (2 * n) = (φ b).val % (2 * n) := congrArg Fin.val hab
      have hdiv : (φ a).val / (2 * n) = (φ b).val / (2 * n) := by
        rw [hconst a.val a.isLt, hconst b.val b.isLt]
      have hval : (φ a).val = (φ b).val := by
        rw [← Nat.div_add_mod (φ a).val (2 * n), ← Nat.div_add_mod (φ b).val (2 * n), hdiv, hmod]
      exact φ.injective (Fin.ext hval)
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard
    omega
  · -- Color c.val = j + 1: bit j of `x.val / (2 * n)` flips along every edge
    let j := c.val - 1
    have hj : j + 1 = c.val := by omega
    have hflip : ∀ t : Fin (2 * n + 1),
        ((φ t).val / (2 * n)).testBit j ≠ ((φ (t + 1)).val / (2 * n)).testBit j := by
      intro t
      have hadj := (TopEdgeLabeling.labelGraph_adj (φ t) (φ (t + 1))).mp
        (φ.toHom.map_rel' (cycleGraph_adj_succ_odd n hn t))
      rcases hadj with ⟨hne, hcol⟩
      exact bondyErdosColoring_get_eq_succ hk hne (by rw [hcol, hj])
    let b : Fin (2 * n + 1) → Bool := fun t => ((φ t).val / (2 * n)).testBit j
    have halt : ∀ m : ℕ, (hm : m < 2 * n + 1) →
        b ⟨m, hm⟩ = if m % 2 = 0 then b 0 else !(b 0) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' : m < 2 * n + 1 := by omega
        have hsucc : (⟨m, hm'⟩ : Fin (2 * n + 1)) + 1 = ⟨m + 1, hm⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
        have hne_b : b ⟨m, hm'⟩ ≠ b ⟨m + 1, hm⟩ := by
          rw [← hsucc]; exact hflip ⟨m, hm'⟩
        have ihm := ih hm'
        by_cases hpar : m % 2 = 0
        · have hpar1 : (m + 1) % 2 ≠ 0 := by omega
          simp only [hpar, ite_true] at ihm
          simp only [hpar1, ite_false]
          rw [ihm] at hne_b
          cases hb0 : b 0 <;> cases hbm : b ⟨m + 1, hm⟩ <;> simp_all
        · have hpar1 : (m + 1) % 2 = 0 := by omega
          simp only [hpar, ite_false] at ihm
          simp only [hpar1, ite_true]
          rw [ihm] at hne_b
          cases hb0 : b 0 <;> cases hbm : b ⟨m + 1, hm⟩ <;> simp_all
    have heven : b ⟨2 * n, by omega⟩ = b 0 := by
      simpa [Nat.mul_mod_right] using halt (2 * n) (by omega)
    have hwrap : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) + 1 = 0 := by
      ext; simp [Fin.val_add]
    have hne_end : b ⟨2 * n, by omega⟩ ≠ b 0 := by
      rw [← hwrap]; exact hflip ⟨2 * n, by omega⟩
    exact hne_end heven

/-- Bondy–Erdős (1973) / Erdős–Graham (1975) lower bound:
`n * 2^k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1))` for all `n ≥ 1, k ≥ 1`. -/
theorem erdos_554_lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, 1 ≤ k →
      n * 2 ^ k + 1 ≤ multicolourGraphRamsey k (cycleGraph (2 * n + 1)) := by
  intro n hn k hk
  let S : Set ℕ := {m : ℕ | ∀ C : TopEdgeLabeling (Fin m) (Fin k),
    ∃ i, (cycleGraph (2 * n + 1)).IsContained (C.labelGraph i)}
  have hne : S.Nonempty := by
    obtain ⟨N, hN⟩ := ramsey_complete_exists k hk (∑ _ : Fin k, (2 * n + 1)) (fun _ => 2 * n + 1) rfl
    exact ⟨N, fun C => by
      obtain ⟨i, hi⟩ := hN C
      exact ⟨i, isContained_of_completeGraph hi⟩⟩
  have hmem : multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ∈ S := Nat.sInf_mem hne
  by_contra hlt
  push Not at hlt
  have hle : multicolourGraphRamsey k (cycleGraph (2 * n + 1)) ≤ n * 2 ^ k := by omega
  obtain ⟨i, hi⟩ := hmem ((bondyErdosColoring n k hk).pullback (Fin.castLEEmb hle))
  exact bondyErdosColoring_no_odd_cycle n k hn hk i (copy_of_pullback _ _ i hi)

#print axioms erdos_554_lower_bound

end Erdos554LowerBound
