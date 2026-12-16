-- SPDX-License-Identifier: MIT
-- Erdos Problem 136: Pure-Init Lean 4 Formalization (IS-E136-P28-SAT-02, keremp309)
-- Zero Mathlib imports, 0 sorry, universal (decide-free) structural theorems

namespace Erdos136P28S11Part2

def finSum : (m : Nat) -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | m + 1, f => finSum m f + f m

theorem finSum_const (m c : Nat) :
    finSum m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih, Nat.succ_mul]

theorem finSum_ge_of_forall_ge_one (m : Nat) (f : Nat -> Nat)
    (h : forall i, i < m -> f i >= 1) :
    finSum m f >= m := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem finSum_eq_m_of_forall_ge_one (m : Nat) (f : Nat -> Nat)
    (hge : forall i, i < m -> f i >= 1)
    (hsum : finSum m f = m) :
    forall i, i < m -> f i = 1 := by
  induction m with
  | zero =>
    intro i hi
    omega
  | succ m ih =>
    simp only [finSum] at hsum
    have hprev := finSum_ge_of_forall_ge_one m f (fun i hi => hge i (Nat.lt_succ_of_lt hi))
    have hm := hge m (Nat.lt_succ_self m)
    have hfm : f m = 1 := by omega
    have hsum_m : finSum m f = m := by omega
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · exact ih (fun j hj => hge j (Nat.lt_succ_of_lt hj)) hsum_m i hlt
    · rw [heq]; exact hfm

/-- 1. In (n=14, k=12), every vertex v has m(v) = z(v) + 1. Combined with chord isolation
    (z(v) = 0 -> m(v) = 0), this forces z(v) >= 1 and m(v) >= 2 at every vertex. -/
theorem n14_k12_z_ge_one_and_m_ge_two
    (z m : Nat)
    (hcons : m = z + 1)
    (hchord : z = 0 -> m = 0) :
    z >= 1 /\ m >= 2 := by
  have hz : z >= 1 := by
    by_cases h0 : z = 0
    · have hm0 := hchord h0
      omega
    · omega
  exact ⟨hz, by omega⟩

/-- 2. P28-1 Isolated-Vertex Bijection Theorem:
    Since z(v) >= 1 for all v < 14 and finSum 14 z = 14, every vertex has z(v) = 1 and m(v) = 2. -/
theorem p28_1_isolated_vertex_bijection
    (z m : Nat -> Nat)
    (hcons : forall v, v < 14 -> m v = z v + 1)
    (hchord : forall v, v < 14 -> z v = 0 -> m v = 0)
    (hsum : finSum 14 z = 14) :
    forall v, v < 14 -> z v = 1 /\ m v = 2 := by
  have hge1 : forall v, v < 14 -> z v >= 1 := by
    intro v hv
    exact (n14_k12_z_ge_one_and_m_ge_two (z v) (m v) (hcons v hv) (hchord v hv)).1
  have hzeq1 := finSum_eq_m_of_forall_ge_one 14 z hge1 hsum
  intro v hv
  have hz := hzeq1 v hv
  have hc := hcons v hv
  exact ⟨hz, by omega⟩

/-- 3. S(11, 10) P=14 and P=15 exact algebraic parameter identities. -/
theorem s11_k10_p14_p15_identities :
    (2 * 14 + 27 = 11 * 10 / 2 /\ 3 * 14 + 2 * 27 + 14 = 10 * 11) /\
    (2 * 15 + 25 = 11 * 10 / 2 /\ 3 * 15 + 2 * 25 + 15 = 10 * 11) := by
  omega

/-- 4. Chord capacity monotonicity: if each color j hosts at most cap j chords
    (where cap j = b j if iso j > 0 else 0), total hosted chords <= sum cap. -/
theorem finSum_le_of_forall_le (m : Nat) (f g : Nat -> Nat)
    (hle : forall i, i < m -> f i <= g i) :
    finSum m f <= finSum m g := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => hle i (Nat.lt_succ_of_lt hi))
    have h2 := hle m (Nat.lt_succ_self m)
    omega

end Erdos136P28S11Part2
