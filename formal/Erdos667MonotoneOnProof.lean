import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Positivity

/-!
# Erdos Problem 667 — `Erdos667.erdos_667.variants.monotoneOn`

Upstream target: `google-deepmind/formal-conjectures`
`FormalConjectures/ErdosProblems/667.lean` (sha `0503d51e25ac5212c3f21e961e8a77933f59edf0`).
Proves that the clique growth exponent `c(p, q) = liminf_{n -> infty} log H(n; p, q) / log n`
is nondecreasing (`MonotoneOn`) in `q` on `[1, C(p-1, 2) + 1]`.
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

theorem locallyDense_antitone {p q₁ q₂ n : ℕ} (hq : q₁ ≤ q₂) {G : SimpleGraph (Fin n)}
    (hG : LocallyDense p q₂ G) : LocallyDense p q₁ G :=
  fun s hs => le_trans hq (hG s hs)

theorem H_mono_q (p : ℕ) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) (n : ℕ) :
    H p q₁ n ≤ H p q₂ n := by
  classical
  unfold H
  apply Nat.findGreatest_mono
  · intro m hm G hG
    exact hm G (locallyDense_antitone hq hG)
  · exact le_rfl

theorem H_pos_of_pos (p q : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ H p q n := by
  classical
  unfold H
  apply Nat.le_findGreatest hn
  intro G _ hcf
  have h1 : G.IsNClique 1 ({⟨0, hn⟩} : Finset (Fin n)) := by
    rw [SimpleGraph.isNClique_iff]
    exact ⟨by simp, by simp⟩
  exact hcf _ h1

theorem H_le_self (p q n : ℕ) : H p q n ≤ n := by
  classical
  exact Nat.findGreatest_le n

theorem ratio_boundedUnder_le (p q : ℕ) :
    atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ => Real.log (H p q n) / Real.log n) := by
  refine ⟨1, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hn
  rw [div_le_one hlogn_pos]
  have hH_pos : 1 ≤ H p q n := H_pos_of_pos p q (by omega)
  have hH_le : H p q n ≤ n := H_le_self p q n
  apply Real.log_le_log
  · exact_mod_cast hH_pos
  · exact_mod_cast hH_le

theorem ratio_coboundedUnder_ge (p q : ℕ) :
    atTop.IsCoboundedUnder (· ≥ ·) (fun n : ℕ => Real.log (H p q n) / Real.log n) :=
  (ratio_boundedUnder_le p q).isCoboundedUnder_ge

theorem ratio_boundedUnder_ge (p q : ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (fun n : ℕ => Real.log (H p q n) / Real.log n) := by
  refine ⟨0, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply div_nonneg
  · apply Real.log_nonneg
    have hH_pos : 1 ≤ H p q n := H_pos_of_pos p q (by omega)
    exact_mod_cast hH_pos
  · apply Real.log_nonneg
    have : 1 ≤ n := by omega
    exact_mod_cast this

theorem c_mono (p : ℕ) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) : c p q₁ ≤ c p q₂ := by
  unfold c
  apply liminf_le_liminf
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlogn_pos : 0 ≤ Real.log (n : ℝ) := by
      apply Real.log_nonneg
      have : 1 ≤ n := by omega
      exact_mod_cast this
    apply div_le_div_of_nonneg_right _ hlogn_pos
    have hH1 : 1 ≤ H p q₁ n := H_pos_of_pos p q₁ (by omega)
    have hH_mono : H p q₁ n ≤ H p q₂ n := H_mono_q p hq n
    apply Real.log_le_log
    · exact_mod_cast hH1
    · exact_mod_cast hH_mono
  · exact ratio_boundedUnder_ge p q₁
  · exact ratio_coboundedUnder_ge p q₂

theorem erdos_667.variants.monotoneOn (p : ℕ) :
    MonotoneOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1)) :=
  fun _ _ _ _ hq => c_mono p hq

end Erdos667
