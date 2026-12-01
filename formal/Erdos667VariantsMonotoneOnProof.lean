import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup

/-!
# Erdos Problem 667 — `Erdos667.erdos_667.variants.monotoneOn`

Upstream target: `google-deepmind/formal-conjectures`
`FormalConjectures/ErdosProblems/667.lean` (sha `0503d51e25ac5212c3f21e961e8a77933f59edf0`).
Proves that `c p` is monotone (hence `MonotoneOn` on `Set.Icc 1 (Nat.choose (p - 1) 2 + 1)`).
-/

open SimpleGraph Filter

namespace Erdos667

def LocallyDense (p q : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ s : Finset (Fin n), s.card = p → q ≤ (G.induce s).edgeSet.ncard

open Classical in
noncomputable def H (p q n : ℕ) : ℕ :=
  Nat.findGreatest
    (fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) n

noncomputable def c (p q : ℕ) : ℝ :=
  liminf (fun n : ℕ => Real.log (H p q n) / Real.log n) atTop

private lemma locallyDense_mono {p q₁ q₂ n : ℕ} (hq : q₁ ≤ q₂) {G : SimpleGraph (Fin n)}
    (hG : LocallyDense p q₂ G) : LocallyDense p q₁ G :=
  fun s hs => le_trans hq (hG s hs)

private lemma H_mono (p : ℕ) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (n : ℕ) :
    H p q₁ n ≤ H p q₂ n := by
  classical
  unfold H
  refine Nat.findGreatest_mono (fun m hm G hG => hm G (locallyDense_mono hq hG)) le_rfl

private lemma one_le_H (p q n : ℕ) (hn : 1 ≤ n) : 1 ≤ H p q n := by
  classical
  unfold H
  refine Nat.le_findGreatest hn (fun G _ hcf => ?_)
  have hv : G.IsNClique 1 ({⟨0, by omega⟩} : Finset (Fin n)) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨by simp, by simp⟩
  exact hcf _ hv

private lemma H_le (p q n : ℕ) : H p q n ≤ n := by
  classical
  exact Nat.findGreatest_le n

private lemma ratio_nonneg (p q n : ℕ) (hn : 2 ≤ n) :
    0 ≤ Real.log (H p q n) / Real.log n := by
  have h1 : (1 : ℝ) ≤ H p q n := by exact_mod_cast one_le_H p q n (by omega)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  exact div_nonneg (Real.log_nonneg h1) (le_of_lt (Real.log_pos hn1))

private lemma ratio_le_one (p q n : ℕ) (hn : 2 ≤ n) :
    Real.log (H p q n) / Real.log n ≤ 1 := by
  have hpos : (0 : ℝ) < H p q n := by
    have := one_le_H p q n (by omega)
    exact_mod_cast (by omega : 0 < H p q n)
  have hle : (H p q n : ℝ) ≤ n := by exact_mod_cast H_le p q n
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  rw [div_le_one hlog_pos]
  exact Real.log_le_log hpos hle

theorem c_mono (p : ℕ) : Monotone (c p) := by
  intro q₁ q₂ hq
  unfold c
  refine Filter.liminf_le_liminf ?_ ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < H p q₁ n := by
      have := one_le_H p q₁ n (by omega)
      exact_mod_cast (by omega : 0 < H p q₁ n)
    have hle : (H p q₁ n : ℝ) ≤ H p q₂ n := by exact_mod_cast H_mono p hq n
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos hle) (le_of_lt (Real.log_pos hn1))
  · refine ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨2, fun n hn => ratio_nonneg p q₁ n hn⟩)⟩
  · exact Filter.IsBoundedUnder.isCoboundedUnder_ge
      ⟨1, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨2, fun n hn => ratio_le_one p q₂ n hn⟩)⟩

theorem erdos_667.variants.monotoneOn (p : ℕ) :
    MonotoneOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1)) :=
  (c_mono p).monotoneOn _

#print axioms erdos_667.variants.monotoneOn

end Erdos667
