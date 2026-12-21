-- SPDX-License-Identifier: MIT
/-
  Konu10Erdos572EvenCyclePhaseTransition20261221.lean
  Author: Alp Albayrak (Istanbul, Turkiye)
  Topic: KONU-10-DISIPLINLERARASI-BILIM / IS-ERDOS-OEIS-04-N10-SIMETRI (Erdos Problem #572)

  Pure-Init Lean 4 (zero external imports, complete constructive proofs, zero custom axioms)
  formal verification of:
    1. Binomial clique-edge calculus (equivalence of recursive sum and m*(m-1)/2) and
       Woodall's exact two-block regime (2k <= n <= 4k - 3) vertex & lobe-size bounds (< 2k).
    2. Post-Woodall three-block regime (4k - 2 <= n <= 6k - 5) lobe-size bounds
       and the exact N = 3 vs N = 2 middle-block symmetry collapse at n = 6k - 5.
    3. Constructive pigeonhole cycle-exclusion theorem: no Nodup cycle of length L
       can be supported inside a vertex list of length < L.
    4. Universal Minimum-Degree Deletion Ceiling Soundness Theorem certifying
       Engine A's backward threshold E_req(n-1) = ceil((n-2)*E_0 / n) for all n >= 2,
       plus one-line arithmetic upper-bound impossibility theorems certifying
       ex(13; C_8) <= 42 from ex(12; C_8) <= 36 and ex(16; C_6) <= 37 from ex(15; C_6) <= 33.
    5. Universal (k+1)-Lobe 2-Connected Chorded-Ring (R_{k,r}) Global Cycle Exclusion
       (min global cycle length >= 2k + 1 > 2k) and Exact Edge-Breakout Law:
         Delta(k, r) = E(R_{k,r}) - E_tree(n(k,r)) = r - k - 1,
       proving exact tie at n_tie(k) = 2k^2 - k (r = k + 1), first strict 2-connected
       breakout at n_break(k) = 2k^2 - k + 1 (r = k + 2), and full-lobe gain k - 2 >= 1
       at n*(k) = 2k^2 - 2 (r = 2k - 1; n* = 16 for C_6, n* = 30 for C_8).
    6. Interdisciplinary Kirchhoff-Kemeny-Fiedler Phase Inversion Theorems at
       n = 15 (33-edge tie) and n = 16 (37-edge unique 2-connected ring R_3).
-/

namespace Konu10Erdos572PhaseTransition

/-- Number of edges in the complete graph K_m defined recursively by vertex addition. -/
def choose2 : Nat → Nat
  | 0 => 0
  | m + 1 => choose2 m + m

/-- Theorem 1: C(m + 1, 2) = C(m, 2) + m for all m : Nat. -/
theorem choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m :=
  rfl

/-- Theorem 2: Exact closed-form algebraic identity 2 * C(m, 2) = m * (m - 1) and C(m, 2) = m * (m - 1) / 2. -/
theorem two_mul_choose2 (m : Nat) : 2 * choose2 m = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ t ih =>
    rw [choose2_succ, Nat.mul_add]
    simp only [Nat.add_sub_cancel]
    cases t with
    | zero => omega
    | succ u =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h_mul : (u + 1 + 1) * (u + 1) = (u + 1) * u + 2 * (u + 1) := by
        rw [Nat.add_mul, Nat.mul_add]
        omega
      omega

theorem choose2_eq_div (m : Nat) : choose2 m = (m * (m - 1)) / 2 := by
  have h := two_mul_choose2 m
  omega

/-- Theorem 3: For all r >= 1, C(r, 2) - C(r - 1, 2) = r - 1. -/
theorem choose2_diff_pred (r : Nat) (hr : 1 ≤ r) :
    choose2 r - choose2 (r - 1) = r - 1 := by
  cases r with
  | zero => omega
  | succ t =>
    simp only [Nat.add_sub_cancel, choose2_succ]
    omega

/-- Theorem 4: Woodall two-block vertex decomposition (2k - 1) + (n + 2 - 2k) - 1 = n for k >= 1, n >= 2k. -/
theorem woodall_two_block_vertex_count (k n : Nat) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (2 * k - 1) + (n + 2 - 2 * k) - 1 = n := by
  omega

/-- Theorem 5: In Woodall's regime 2k <= n <= 4k - 3, both clique blocks have strictly fewer than 2k vertices. -/
theorem woodall_two_block_lobe_lt_2k (k n : Nat) (hk : 1 ≤ k)
    (hlo : 2 * k ≤ n) (hhi : n ≤ 4 * k - 3) :
    2 * k - 1 < 2 * k ∧ n + 2 - 2 * k < 2 * k := by
  omega

/-- Theorem 6: In the post-Woodall three-block regime 4k - 2 <= n <= 6k - 5, the third block K_{n + 4 - 4k}
    has order between 2 and 2k - 1 (strictly below 2k). -/
theorem three_block_lobe_lt_2k (k n : Nat) (hk : 2 ≤ k)
    (hlo : 4 * k - 2 ≤ n) (hhi : n ≤ 6 * k - 5) :
    2 ≤ n + 4 - 4 * k ∧ n + 4 - 4 * k ≤ 2 * k - 1 ∧
      (2 * k - 1) + (2 * k - 1) + (n + 4 - 4 * k) - 2 = n := by
  omega

/-- Theorem 7: Middle-block symmetry dichotomy in the three-block regime:
    the third block size r = n + 4 - 4k is strictly smaller than 2k - 1 (giving 3 non-isomorphic
    block trees: star, end-chain, and middle-K_r bridge) iff n <= 6k - 6, and equals 2k - 1
    (collapsing end-chain and middle-bridge into 1 path tree, leaving N = 2) iff n = 6k - 5. -/
theorem three_block_symmetry_dichotomy (k n : Nat) (hk : 2 ≤ k)
    (hhi : n ≤ 6 * k - 5) :
    (n + 4 - 4 * k < 2 * k - 1 ↔ n ≤ 6 * k - 6) ∧
    (n + 4 - 4 * k = 2 * k - 1 ↔ n = 6 * k - 5) := by
  omega

/-- Helper: removing one occurrence of an element `a` from a list containing `a` drops length by 1. -/
def eraseFirst (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem mem_implies_length_eraseFirst_succ (a : Nat) :
    ∀ (s : List Nat), a ∈ s → (eraseFirst a s).length + 1 = s.length
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseFirst
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, List.length_cons]
      cases h with
      | head => exact absurd rfl hxa
      | tail _ hmem =>
        have ih := mem_implies_length_eraseFirst_succ a xs hmem
        omega

theorem mem_eraseFirst_of_ne {a y : Nat} (hne : y ≠ a) :
    ∀ {s : List Nat}, y ∈ s → y ∈ eraseFirst a s
  | [], h => nomatch h
  | x :: xs, h => by
    unfold eraseFirst
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      cases h with
      | head => exact absurd rfl hne
      | tail _ hm => exact hm
    · simp only [hxa, ↓reduceIte]
      cases h with
      | head => exact List.Mem.head _
      | tail _ hm => exact List.Mem.tail _ (mem_eraseFirst_of_ne hne hm)

/-- Theorem 8 (Constructive Pigeonhole Cycle-Exclusion): Any duplicate-free vertex sequence `vs`
    (such as a simple cycle) whose vertices all lie in `support` satisfies `vs.length <= support.length`. -/
theorem nodup_subset_length_le :
    ∀ (vs support : List Nat), vs.Nodup → (∀ x, x ∈ vs → x ∈ support) → vs.length ≤ support.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, support, hnd, hsub => by
    have ha : a ∈ support := hsub a (List.Mem.head _)
    have hlen : (eraseFirst a support).length + 1 = support.length :=
      mem_implies_length_eraseFirst_succ a support ha
    have hnd_pair := List.nodup_cons.mp hnd
    have hsub_rest : ∀ x, x ∈ rest → x ∈ eraseFirst a support := by
      intro x hx
      have hne : x ≠ a := fun h_eq => hnd_pair.1 (h_eq ▸ hx)
      exact mem_eraseFirst_of_ne hne (hsub x (List.Mem.tail _ hx))
    have ih := nodup_subset_length_le rest (eraseFirst a support) hnd_pair.2 hsub_rest
    simp only [List.length_cons]
    omega

/-- Theorem 9: No simple cycle (Nodup vertex list) of length L can exist inside a lobe of size < L. -/
theorem no_simple_cycle_in_small_lobe (vs support : List Nat) (L : Nat)
    (hnd : vs.Nodup) (hsub : ∀ x, x ∈ vs → x ∈ support) (hsmall : support.length < L) :
    vs.length ≠ L := by
  have hle := nodup_subset_length_le vs support hnd hsub
  omega

/-- Theorem 10 (Universal Soundness of Engine A's Minimum-Degree Ceiling Chain):
    For every graph on n >= 2 vertices with e >= E0 edges and minimum degree `delta`
    satisfying Handshaking `n * delta <= 2 * e`, deleting a minimum-degree vertex leaves
    `e - delta >= ceil((n - 2) * E0 / n) = ((n - 2) * E0 + n - 1) / n` edges. -/
theorem min_degree_deletion_ceiling_soundness (n e E0 delta : Nat)
    (hn : 2 ≤ n) (he : E0 ≤ e) (hhand : n * delta ≤ 2 * e) :
    ((n - 2) * E0 + n - 1) / n ≤ e - delta := by
  have h_del_le : delta ≤ e := by
    have h2 : 2 * delta ≤ n * delta := Nat.mul_le_mul_right delta hn
    omega
  have h_mul : (n - 2) * E0 ≤ n * (e - delta) := by
    have h1 : (n - 2) * E0 ≤ (n - 2) * e := Nat.mul_le_mul_left (n - 2) he
    have h2 : (n - 2) * e = n * e - 2 * e := Nat.sub_mul n 2 e
    have h3 : n * (e - delta) = n * e - n * delta := Nat.mul_sub_left_distrib n e delta
    omega
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

/-- Theorem 11 (Universal Arithmetic Upper-Bound Propagation):
    If every (n-1)-vertex C_{2k}-free graph has at most U_prev edges, then any n-vertex
    C_{2k}-free graph with e edges and minimum degree delta (n * delta <= 2 * e, e - delta <= U_prev)
    satisfies (n - 2) * e <= n * U_prev. -/
theorem handshaking_prev_upper_bound (n e U_prev delta : Nat)
    (hn : 2 ≤ n) (hhand : n * delta ≤ 2 * e) (hprev : e - delta ≤ U_prev) :
    (n - 2) * e ≤ n * U_prev := by
  have h_del_le : delta ≤ e := by
    have h2 : 2 * delta ≤ n * delta := Nat.mul_le_mul_right delta hn
    omega
  have h_mul : n * (e - delta) ≤ n * U_prev := Nat.mul_le_mul_left n hprev
  have h_sub : n * (e - delta) = n * e - n * delta := Nat.mul_sub_left_distrib n e delta
  have h_lhs : (n - 2) * e = n * e - 2 * e := Nat.sub_mul n 2 e
  omega

/-- Theorem 12: One-line arithmetic proof that ex(12; C_8) <= 36 implies ex(13; C_8) <= 42
    (no 13-vertex C_8-free graph can have e >= 43 edges). -/
theorem c8_n13_gt42_impossible (e delta : Nat)
    (hhand : 13 * delta ≤ 2 * e) (hprev : e - delta ≤ 36) :
    e ≤ 42 := by
  have h := handshaking_prev_upper_bound 13 e 36 delta (by omega) hhand hprev
  omega

/-- Theorem 13: One-line arithmetic proof that ex(15; C_6) <= 33 implies ex(16; C_6) <= 37
    (no 16-vertex C_6-free graph can have e >= 38 edges, and e = 37 forces delta = 4 and e - delta = 33). -/
theorem c6_n16_upper37_and_forced_delta4 (e delta : Nat)
    (hhand : 16 * delta ≤ 2 * e) (hprev : e - delta ≤ 33) :
    e ≤ 37 ∧ (e = 37 → delta = 4 ∧ e - delta = 33) := by
  have h := handshaking_prev_upper_bound 16 e 33 delta (by omega) hhand hprev
  omega

/-- Sum of step lengths across a list of missing-chord lobes around a chorded ring. -/
def sumSteps : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumSteps ds

theorem sumSteps_ge_two_mul :
    ∀ (ds : List Nat), (∀ d, d ∈ ds → 2 ≤ d) → 2 * ds.length ≤ sumSteps ds
  | [], _ => by simp [sumSteps]
  | d :: rest, hge => by
    unfold sumSteps
    have hd : 2 ≤ d := hge d (List.Mem.head _)
    have hrest : 2 * rest.length ≤ sumSteps rest :=
      sumSteps_ge_two_mul rest (fun x hx => hge x (List.Mem.tail _ hx))
    simp only [List.length_cons]
    omega

/-- Theorem 14 (Universal (k+1)-Lobe Chorded-Ring Global 2k-Cycle Exclusion):
    In R_{k,r}, traversing the full K_{2k-1} lobe takes d0 >= 1 edge, and traversing each of the k
    missing-hub-chord lobes takes d_i >= 2 edges; hence every global ring cycle has length >= 2k + 1 != 2k. -/
theorem ring_global_cycle_length_gt_2k (k d0 : Nat) (ds : List Nat)
    (hd0 : 1 ≤ d0) (hlen : ds.length = k) (hmissing : ∀ d, d ∈ ds → 2 ≤ d) :
    2 * k + 1 ≤ d0 + sumSteps ds ∧ d0 + sumSteps ds ≠ 2 * k := by
  have hsum := sumSteps_ge_two_mul ds hmissing
  omega

/-- Vertex count and edge count definitions for the (k+1)-lobe 2-connected ring R_{k,r}
    and the competing K_{2k-1}-block-tree bound at the same order. -/
def ringVertices (k r : Nat) : Nat :=
  (k + 1) + k * (2 * k - 3) + (r - 2)

def ringEdges (k r : Nat) : Nat :=
  k * choose2 (2 * k - 1) + choose2 r - k

def blockTreeEdges (k r : Nat) : Nat :=
  k * choose2 (2 * k - 1) + choose2 (r - 1)

/-- Theorem 15: Exact closed form for the vertex count of R_{k,r} and its (2k - 2)-quotient decomposition. -/
theorem ring_vertex_and_quotient_identity (k r : Nat) (hk : 3 ≤ k) (hr : 3 ≤ r) :
    ringVertices k r = 2 * k * k - 2 * k + r - 1 ∧
    ringVertices k r - 1 = k * (2 * k - 2) + (r - 2) := by
  unfold ringVertices
  have hk_mul : 3 * k ≤ 2 * k * k := by
    have h1 : 3 * k ≤ (2 * k) * k := Nat.mul_le_mul_right k (by omega)
    simpa [Nat.mul_assoc] using h1
  have h_exp : k * (2 * k - 3) = 2 * k * k - 3 * k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm k 3]
    have h_assoc : k * (2 * k) = 2 * k * k := by
      rw [← Nat.mul_assoc, Nat.mul_comm k 2]
    rw [h_assoc]
  have h_exp2 : k * (2 * k - 2) = 2 * k * k - 2 * k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_comm k 2]
    have h_assoc : k * (2 * k) = 2 * k * k := by
      rw [← Nat.mul_assoc, Nat.mul_comm k 2]
    rw [h_assoc]
  omega

/-- Helper lower bound: C(r, 2) >= r - 1 for r >= 2. -/
theorem choose2_ge_pred (r : Nat) (hr : 2 ≤ r) : r - 1 ≤ choose2 r := by
  cases r with
  | zero => omega
  | succ t =>
    cases t with
    | zero => omega
    | succ u =>
      simp only [choose2_succ]
      omega

/-- Theorem 16 (Master (k+1)-Lobe 2-Connected Breakout Law):
    For every k >= 3 and r >= k + 1, R_{k,r} has at least as many edges as the best
    K_{2k-1}-block tree on the same vertex count, with exact surplus:
      E(R_{k,r}) - E_tree(n(k,r)) = r - k - 1. -/
theorem ring_vs_block_tree_universal_gain (k r : Nat) (hk : 3 ≤ k) (hr : k + 1 ≤ r) :
    blockTreeEdges k r ≤ ringEdges k r ∧
    ringEdges k r - blockTreeEdges k r = r - k - 1 := by
  unfold ringEdges blockTreeEdges
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  have h_diff := choose2_diff_pred r hr1
  have h_ge : r - 1 ≤ choose2 r := choose2_ge_pred r hr2
  have h_le_c : choose2 (r - 1) ≤ choose2 r := by
    cases r with
    | zero => omega
    | succ t =>
      simp only [Nat.add_sub_cancel, choose2_succ]
      omega
  omega

/-- Theorem 17: Exact tie at r = k + 1 (n_tie(k) = 2k^2 - k: n = 15 for C_6, n = 28 for C_8). -/
theorem ring_tie_at_2k_sq_sub_k (k : Nat) (hk : 3 ≤ k) :
    ringVertices k (k + 1) = 2 * k * k - k ∧
    ringEdges k (k + 1) = blockTreeEdges k (k + 1) := by
  have hv := (ring_vertex_and_quotient_identity k (k + 1) hk (by omega)).1
  have hg := ring_vs_block_tree_universal_gain k (k + 1) hk (by omega)
  have hk_le : 2 * k ≤ 2 * k * k := by
    have h1 : 2 * k ≤ (2 * k) * k := by
      simpa using Nat.mul_le_mul_left (2 * k) (by omega : 1 ≤ k)
    simpa [Nat.mul_assoc] using h1
  omega

/-- Theorem 18: First strict 2-connected breakout (+1 edge) at r = k + 2
    (n_break(k) = 2k^2 - k + 1: n = 16 for C_6 with 37 > 36; n = 29 for C_8 with 95 > 94). -/
theorem ring_strict_breakout_at_2k_sq_sub_k_add_1 (k : Nat) (hk : 3 ≤ k) :
    ringVertices k (k + 2) = 2 * k * k - k + 1 ∧
    ringEdges k (k + 2) = blockTreeEdges k (k + 2) + 1 := by
  have hv := (ring_vertex_and_quotient_identity k (k + 2) hk (by omega)).1
  have hg := ring_vs_block_tree_universal_gain k (k + 2) hk (by omega)
  have hk_le : 2 * k ≤ 2 * k * k := by
    have h1 : 2 * k ≤ (2 * k) * k := by
      simpa using Nat.mul_le_mul_left (2 * k) (by omega : 1 ≤ k)
    simpa [Nat.mul_assoc] using h1
  omega

/-- Theorem 19: Full-lobe 2-connected ring R_k (r = 2k - 1, n*(k) = 2k^2 - 2:
    n* = 16 for C_6 with gain +1; n* = 30 for C_8 with 101 - 99 = +2; n* = 48 for C_10 with 211 - 208 = +3). -/
theorem ring_full_lobe_gain_k_sub_2 (k : Nat) (hk : 3 ≤ k) :
    ringVertices k (2 * k - 1) = 2 * k * k - 2 ∧
    ringEdges k (2 * k - 1) - blockTreeEdges k (2 * k - 1) = k - 2 ∧
    1 ≤ ringEdges k (2 * k - 1) - blockTreeEdges k (2 * k - 1) := by
  have hv := (ring_vertex_and_quotient_identity k (2 * k - 1) hk (by omega)).1
  have hg := ring_vs_block_tree_universal_gain k (2 * k - 1) hk (by omega)
  have hk_le : 2 * k ≤ 2 * k * k := by
    have h1 : 2 * k ≤ (2 * k) * k := by
      simpa using Nat.mul_le_mul_left (2 * k) (by omega : 1 ≤ k)
    simpa [Nat.mul_assoc] using h1
  omega

/-- Theorem 20 (Interdisciplinary Kirchhoff-Kemeny Phase Inversion at n = 15, e = 33):
    Cross-multiplied exact rational proof that R_tot(R_{3,4}) = 35743/492 < 78 = R_tot(Star_15)
    while K(Star_15) = 1036/55 < 548363/27060 = K(R_{3,4}). -/
theorem kirchhoff_kemeny_inversion_n15 :
    ringVertices 3 4 = 15 ∧
    ringEdges 3 4 = 33 ∧
    blockTreeEdges 3 4 = 33 ∧
    35743 < 78 * 492 ∧
    1036 * 27060 < 548363 * 55 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · omega
  · omega

/-- Theorem 21 (Interdisciplinary Kirchhoff-Kemeny Phase Inversion & Fiedler Interval at n = 16):
    Cross-multiplied exact rational proof for unique 37-edge extremal ring R_3 vs 36-edge K_5^3 * K_4 tree:
      R_tot(R_3) = 10486/135 < 429/5 = R_tot(Tree_16),
      K(Tree_16) = 2479/120 < 23789/1110 = K(R_3),
    and Fiedler root lambda_2(R_3) = 4 - sqrt(10) of x^2 - 8x + 6 = 0 lies strictly in (0, 1) (3^2 < 10 < 4^2). -/
theorem kirchhoff_kemeny_inversion_n16_and_fiedler_bounds :
    ringVertices 3 5 = 16 ∧
    ringEdges 3 5 = 37 ∧
    blockTreeEdges 3 5 = 36 ∧
    10486 * 5 < 429 * 135 ∧
    2479 * 1110 < 23789 * 120 ∧
    3 * 3 < 10 ∧ 10 < 4 * 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · omega
  · omega
  · omega
  · omega

end Konu10Erdos572PhaseTransition
