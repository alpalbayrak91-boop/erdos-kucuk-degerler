-- SPDX-License-Identifier: MIT
/-
Package: STRAT-771F8478E7 (EYLEM-183436) | Topic: KONU-4-ONCU-ARGE-VITRIN | Account: mulayimabi98
Model: Gemini 4 Carbon
Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero Mathlib, zero sorry, zero decide).
-/

namespace AlpLab.Ramsey3VertexRewireSoundness

def b2n (b : Bool) : Nat :=
  if b then 1 else 0

def IsTriangleFree {V : Type} (adj : V → V → Prop) : Prop :=
  ∀ x y z : V, adj x y → adj y z → ¬ adj x z

def IsKIndepEmbedding {V : Type} (adj : V → V → Prop) (k : Nat) (emb : Fin k → V) : Prop :=
  (∀ i j : Fin k, emb i = emb j → i = j) ∧
  (∀ i j : Fin k, ¬ adj (emb i) (emb j))

theorem triangle_free_triple_not_all_three {V : Type}
    (adj : V → V → Prop) (u v w : V)
    (htf : IsTriangleFree adj) :
    ¬ (adj u v ∧ adj v w ∧ adj u w) := by
  rintro ⟨huv, hvw, huw⟩
  exact htf u v w huv hvw huw

theorem three_vertex_triangle_free_edge_sum_le_two
    (e_uv e_uw e_vw : Bool)
    (htf : ¬ (e_uv = true ∧ e_uw = true ∧ e_vw = true)) :
    b2n e_uv + b2n e_uw + b2n e_vw ≤ 2 := by
  cases e_uv <;> cases e_uw <;> cases e_vw <;> simp [b2n] at htf ⊢

inductive Branch6 where
  | k2_uv : Branch6
  | k2_uw : Branch6
  | k2_vw : Branch6
  | p3_u  : Branch6
  | p3_v  : Branch6
  | p3_w  : Branch6

def branch6Edges : Branch6 → Bool × Bool × Bool
  | Branch6.k2_uv => (true, false, false)
  | Branch6.k2_uw => (false, true, false)
  | Branch6.k2_vw => (false, false, true)
  | Branch6.p3_u  => (true, true, false)
  | Branch6.p3_v  => (true, false, true)
  | Branch6.p3_w  => (false, true, true)

theorem branch6_edge_count_valid (b : Branch6) :
    1 ≤ b2n (branch6Edges b).1 + b2n (branch6Edges b).2.1 + b2n (branch6Edges b).2.2 ∧
    b2n (branch6Edges b).1 + b2n (branch6Edges b).2.1 + b2n (branch6Edges b).2.2 ≤ 2 := by
  cases b <;> simp [branch6Edges, b2n]

theorem six_branch_exhausts_nonempty_triangle_free_triple
    (e_uv e_uw e_vw : Bool)
    (hlo : 1 ≤ b2n e_uv + b2n e_uw + b2n e_vw)
    (hhi : b2n e_uv + b2n e_uw + b2n e_vw ≤ 2) :
    ∃ b : Branch6, branch6Edges b = (e_uv, e_uw, e_vw) := by
  cases e_uv <;> cases e_uw <;> cases e_vw
  · simp [b2n] at hlo
  · exact ⟨Branch6.k2_vw, rfl⟩
  · exact ⟨Branch6.k2_uw, rfl⟩
  · exact ⟨Branch6.p3_w, rfl⟩
  · exact ⟨Branch6.k2_uv, rfl⟩
  · exact ⟨Branch6.p3_v, rfl⟩
  · exact ⟨Branch6.p3_u, rfl⟩
  · simp [b2n] at hhi

theorem seven_topology_full_triangle_free_partition
    (e_uv e_uw e_vw : Bool)
    (htf : b2n e_uv + b2n e_uw + b2n e_vw ≤ 2) :
    (e_uv, e_uw, e_vw) = (false, false, false) ∨
    ∃ b : Branch6, branch6Edges b = (e_uv, e_uw, e_vw) := by
  cases h0 : b2n e_uv + b2n e_uw + b2n e_vw with
  | zero =>
      left
      cases e_uv <;> cases e_uw <;> cases e_vw <;> simp [b2n] at h0 ⊢
  | succ _ =>
      right
      apply six_branch_exhausts_nonempty_triangle_free_triple
      · omega
      · exact htf

theorem stratum3_empty_of_internal_edge {V : Type}
    (adj : V → V → Prop) (u v w : V) (k : Nat)
    (hedge : adj u v ∨ adj u w ∨ adj v w)
    (emb : Fin k → V)
    (hind : IsKIndepEmbedding adj k emb) :
    ¬ ((∃ i : Fin k, emb i = u) ∧ (∃ j : Fin k, emb j = v) ∧ (∃ l : Fin k, emb l = w)) := by
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨l, hl⟩⟩
  rcases hedge with huv | huw | hvw
  · rw [← hi, ← hj] at huv
    exact hind.2 i j huv
  · rw [← hi, ← hl] at huw
    exact hind.2 i l huw
  · rw [← hj, ← hl] at hvw
    exact hind.2 j l hvw

theorem channelled_pair_indicator_exact
    (ax ay p u8 : Bool)
    (hp : p = (ax || ay))
    (hu : u8 = !p) :
    (u8 = true ↔ (ax = false ∧ ay = false)) ∧
    (b2n u8 = if (ax = false ∧ ay = false) then 1 else 0) := by
  subst hp
  subst hu
  cases ax <;> cases ay <;> simp [b2n]

theorem pair_indicator_lp_strictly_tighter
    (D ax ay p : Nat)
    (_hax : ax ≤ p)
    (_hay : ay ≤ p)
    (hpD : p ≤ D)
    (hoverlap : D < ax + ay) :
    p < ax + ay ∧ D - (ax + ay) = 0 := by
  omega

def min2 (a b : Nat) : Nat :=
  if a ≤ b then a else b

def min6 (f : Branch6 → Nat) : Nat :=
  min2 (min2 (min2 (f Branch6.k2_uv) (f Branch6.k2_uw)) (f Branch6.k2_vw))
       (min2 (min2 (f Branch6.p3_u) (f Branch6.p3_v)) (f Branch6.p3_w))

theorem min2_le_left (a b : Nat) : min2 a b ≤ a := by
  unfold min2; split <;> omega

theorem min2_le_right (a b : Nat) : min2 a b ≤ b := by
  unfold min2; split <;> omega

theorem min6_le_branch (f : Branch6 → Nat) (b : Branch6) :
    min6 f ≤ f b := by
  have l1 := min2_le_left (min2 (min2 (f Branch6.k2_uv) (f Branch6.k2_uw)) (f Branch6.k2_vw))
                          (min2 (min2 (f Branch6.p3_u) (f Branch6.p3_v)) (f Branch6.p3_w))
  have r1 := min2_le_right (min2 (min2 (f Branch6.k2_uv) (f Branch6.k2_uw)) (f Branch6.k2_vw))
                           (min2 (min2 (f Branch6.p3_u) (f Branch6.p3_v)) (f Branch6.p3_w))
  have l2a := min2_le_left (min2 (f Branch6.k2_uv) (f Branch6.k2_uw)) (f Branch6.k2_vw)
  have l2b := min2_le_right (min2 (f Branch6.k2_uv) (f Branch6.k2_uw)) (f Branch6.k2_vw)
  have l3a := min2_le_left (f Branch6.k2_uv) (f Branch6.k2_uw)
  have l3b := min2_le_right (f Branch6.k2_uv) (f Branch6.k2_uw)
  have r2a := min2_le_left (min2 (f Branch6.p3_u) (f Branch6.p3_v)) (f Branch6.p3_w)
  have r2b := min2_le_right (min2 (f Branch6.p3_u) (f Branch6.p3_v)) (f Branch6.p3_w)
  have r3a := min2_le_left (f Branch6.p3_u) (f Branch6.p3_v)
  have r3b := min2_le_right (f Branch6.p3_u) (f Branch6.p3_v)
  unfold min6
  cases b <;> omega

theorem le_min2_of_le (c a b : Nat) (ha : c ≤ a) (hb : c ≤ b) : c ≤ min2 a b := by
  unfold min2; split <;> omega

theorem le_min6_of_forall (c : Nat) (f : Branch6 → Nat)
    (h : ∀ b : Branch6, c ≤ f b) :
    c ≤ min6 f := by
  unfold min6
  apply le_min2_of_le
  · apply le_min2_of_le
    · apply le_min2_of_le
      · exact h Branch6.k2_uv
      · exact h Branch6.k2_uw
    · exact h Branch6.k2_vw
  · apply le_min2_of_le
    · apply le_min2_of_le
      · exact h Branch6.p3_u
      · exact h Branch6.p3_v
    · exact h Branch6.p3_w

theorem six_branch_min_lb_ub_soundness
    (lb obj ub : Branch6 → Nat)
    (hlb : ∀ b : Branch6, lb b ≤ obj b)
    (hub : ∀ b : Branch6, obj b ≤ ub b) :
    min6 lb ≤ min6 obj ∧
    min6 obj ≤ min6 ub ∧
    (∀ b : Branch6, min6 lb ≤ obj b) := by
  have h_min_lb : min6 lb ≤ min6 obj := by
    apply le_min6_of_forall
    intro b
    have hle1 : min6 lb ≤ lb b := min6_le_branch lb b
    have hle2 : lb b ≤ obj b := hlb b
    omega
  have h_min_ub : min6 obj ≤ min6 ub := by
    apply le_min6_of_forall
    intro b
    have hle1 : min6 obj ≤ obj b := min6_le_branch obj b
    have hle2 : obj b ≤ ub b := hub b
    omega
  refine ⟨h_min_lb, h_min_ub, ?_⟩
  intro b
  have hle3 : min6 obj ≤ obj b := min6_le_branch obj b
  omega

theorem threshold_refutation_exact_optimal_soundness
    (lb obj : Branch6 → Nat) (best_ub : Nat)
    (hwitness : ∃ b_star : Branch6, obj b_star ≤ best_ub)
    (hlb : ∀ b : Branch6, lb b ≤ obj b)
    (hrefute : ∀ b : Branch6, best_ub ≤ lb b ∨ ¬ (obj b < best_ub)) :
    min6 obj = best_ub := by
  rcases hwitness with ⟨b_star, hstar⟩
  have h_upper : min6 obj ≤ best_ub := by
    have hm := min6_le_branch obj b_star
    omega
  have h_lower : best_ub ≤ min6 obj := by
    apply le_min6_of_forall
    intro b
    have hlb_b := hlb b
    rcases hrefute b with hge | hnotlt <;> omega
  omega

#print axioms triangle_free_triple_not_all_three
#print axioms three_vertex_triangle_free_edge_sum_le_two
#print axioms branch6_edge_count_valid
#print axioms six_branch_exhausts_nonempty_triangle_free_triple
#print axioms seven_topology_full_triangle_free_partition
#print axioms stratum3_empty_of_internal_edge
#print axioms channelled_pair_indicator_exact
#print axioms pair_indicator_lp_strictly_tighter
#print axioms six_branch_min_lb_ub_soundness
#print axioms threshold_refutation_exact_optimal_soundness

end AlpLab.Ramsey3VertexRewireSoundness
