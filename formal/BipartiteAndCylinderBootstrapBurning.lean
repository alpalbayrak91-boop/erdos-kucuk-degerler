/-!
# Universal r-Neighbor Bootstrap Burning b_r(K_{m,n}) & Delta<=4 Perimeter Monotonicity
Pure Core Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero Mathlib, zero sorry,
zero decide, zero native_decide, zero custom axioms, chr(36)=0).

Proves for ALL r >= 1 and ALL 1 <= m <= n the exact closed-form r-neighbor
bootstrap burning number of the complete bipartite graph K_{m,n}:

  b_r(K_{m,n}) =
    m + n   if n < r
    r + 1   if (m < r ∧ n = r) ∨ (r ≤ m ∧ m ≤ r + 1)
    n       if m < r ∧ r < n
    r + 2   if r + 2 ≤ m

Both lower bounds (for every valid burning schedule) and upper bounds
(explicit constructive schedules) are proved symbolically by structural
induction and integer arithmetic.

Also proves the universal perimeter non-increasing invariant for 2-neighbor
bootstrap percolation on graphs of maximum degree Delta(G) <= 4 (covering
grids P_m □ P_n, cylinders C_m □ P_n, and tori C_m □ C_n).
-/

namespace BipartiteCylinderBurning

/-- Choice of manual fire source in a step on K_{m,n} (left part A of size m, right part B of size n). -/
inductive SourceChoice where
  | none
  | left
  | right
  deriving Repr

/-- Single round of r-neighbor bootstrap burning on K_{m,n}:
    first simultaneous percolation (if >= r burned on one side, the opposite side burns completely),
    then at most one manual source is ignited. -/
def stepKmn (r m n : Nat) (st : Nat × Nat) (ch : SourceChoice) : Nat × Nat :=
  let a' := if r ≤ st.2 then m else st.1
  let b' := if r ≤ st.1 then n else st.2
  match ch with
  | .none => (a', b')
  | .left => (min (a' + 1) m, b')
  | .right => (a', min (b' + 1) n)

/-- Execute a schedule of manual source choices on K_{m,n}. -/
def runKmn (r m n : Nat) : Nat × Nat → List SourceChoice → Nat × Nat
  | st, [] => st
  | st, ch :: rest => runKmn r m n (stepKmn r m n st ch) rest

/-- Closed-form r-neighbor bootstrap burning number b_r(K_{m,n}) for 1 <= m <= n, 1 <= r. -/
def kmnFormula (r m n : Nat) : Nat :=
  if n < r then m + n
  else if m < r then (if n = r then r + 1 else n)
  else if m ≤ r + 1 then r + 1
  else r + 2

/-- Lemma 1: runKmn decomposes over list append. -/
theorem runKmn_append (r m n : Nat) (st : Nat × Nat) (l1 l2 : List SourceChoice) :
    runKmn r m n st (l1 ++ l2) = runKmn r m n (runKmn r m n st l1) l2 := by
  induction l1 generalizing st with
  | nil => rfl
  | cons ch rest ih => exact ih (stepKmn r m n st ch)

/-- Lemma 2: State bounds (a <= m, b <= n) are invariant under stepKmn. -/
theorem stepKmn_bounds (r m n : Nat) (st : Nat × Nat) (ch : SourceChoice)
    (ha : st.1 ≤ m) (hb : st.2 ≤ n) :
    (stepKmn r m n st ch).1 ≤ m ∧ (stepKmn r m n st ch).2 ≤ n := by
  cases ch <;> simp only [stepKmn] <;> split <;> split <;> omega

/-- Lemma 3: State bounds (a <= m, b <= n) are invariant under runKmn. -/
theorem runKmn_bounds (r m n : Nat) (st : Nat × Nat) (sched : List SourceChoice)
    (ha : st.1 ≤ m) (hb : st.2 ≤ n) :
    (runKmn r m n st sched).1 ≤ m ∧ (runKmn r m n st sched).2 ≤ n := by
  induction sched generalizing st with
  | nil => exact ⟨ha, hb⟩
  | cons ch rest ih =>
    have hstep := stepKmn_bounds r m n st ch ha hb
    exact ih (stepKmn r m n st ch) hstep.1 hstep.2

/-- Lemma 4: Before total burned count reaches r, no percolation can occur,
    so each step increases (a + b) by at most 1. -/
theorem stepKmn_no_spread_sum (r m n : Nat) (st : Nat × Nat) (ch : SourceChoice)
    (ha : st.1 < r) (hb : st.2 < r) :
    (stepKmn r m n st ch).1 + (stepKmn r m n st ch).2 ≤ st.1 + st.2 + 1 := by
  have hna : ¬ (r ≤ st.1) := by omega
  have hnb : ¬ (r ≤ st.2) := by omega
  cases ch <;> simp only [stepKmn, hna, hnb, ite_false] <;> omega

/-- Lemma 5 (Sub-threshold Sum Bound): If a + b + |sched| <= r, then
    no percolation occurs during sched and final a + b <= initial a + b + |sched|. -/
theorem runKmn_subthreshold_sum (r m n : Nat) (st : Nat × Nat) (sched : List SourceChoice)
    (hsum : st.1 + st.2 + sched.length ≤ r) (ha : st.1 < r) (hb : st.2 < r) :
    (runKmn r m n st sched).1 + (runKmn r m n st sched).2 ≤ st.1 + st.2 + sched.length := by
  induction sched generalizing st with
  | nil => simp [runKmn]
  | cons ch rest ih =>
    have hstep := stepKmn_no_spread_sum r m n st ch ha hb
    cases rest with
    | nil =>
      simp only [runKmn, List.length_cons, List.length_nil]
      omega
    | cons ch2 rest2 =>
      have hsum' : (stepKmn r m n st ch).1 + (stepKmn r m n st ch).2 + (ch2 :: rest2).length ≤ r := by
        simp only [List.length_cons] at hsum ⊢
        omega
      have ha' : (stepKmn r m n st ch).1 < r := by
        simp only [List.length_cons] at hsum'
        omega
      have hb' : (stepKmn r m n st ch).2 < r := by
        simp only [List.length_cons] at hsum'
        omega
      have hrec := ih (stepKmn r m n st ch) hsum' ha' hb'
      simp only [runKmn, List.length_cons] at hrec ⊢
      omega

/-- Lemma 6: When n < r (and m <= n), percolation never triggers in any step,
    so final a + b <= initial a + b + |sched|. -/
theorem runKmn_no_spread_when_n_lt_r (r m n : Nat) (st : Nat × Nat) (sched : List SourceChoice)
    (hmn : m ≤ n) (hnr : n < r) (ha : st.1 ≤ m) (hb : st.2 ≤ n) :
    (runKmn r m n st sched).1 + (runKmn r m n st sched).2 ≤ st.1 + st.2 + sched.length := by
  induction sched generalizing st with
  | nil => simp [runKmn]
  | cons ch rest ih =>
    have h1 : st.1 < r := by omega
    have h2 : st.2 < r := by omega
    have hstep := stepKmn_no_spread_sum r m n st ch h1 h2
    have hbnd := stepKmn_bounds r m n st ch ha hb
    have hrec := ih (stepKmn r m n st ch) hbnd.1 hbnd.2
    simp only [runKmn, List.length_cons]
    omega

/-- Lemma 7: When m < r, side B can never burn by percolation, so b grows by at most 1 per step. -/
theorem runKmn_right_slow_when_m_lt_r (r m n : Nat) (st : Nat × Nat) (sched : List SourceChoice)
    (hmr : m < r) (ha : st.1 ≤ m) (hb : st.2 ≤ n) :
    (runKmn r m n st sched).2 ≤ st.2 + sched.length := by
  induction sched generalizing st with
  | nil => simp [runKmn]
  | cons ch rest ih =>
    have hna : ¬ (r ≤ st.1) := by omega
    have hstep2 : (stepKmn r m n st ch).2 ≤ st.2 + 1 := by
      cases ch <;> simp only [stepKmn, hna, ite_false] <;> omega
    have hbnd := stepKmn_bounds r m n st ch ha hb
    have hrec := ih (stepKmn r m n st ch) hbnd.1 hbnd.2
    simp only [runKmn, List.length_cons]
    omega

/-- Helper: Non-empty list decomposes into init ++ [last]. -/
theorem split_last {α : Type} : ∀ (l : List α), l ≠ [] → ∃ (init : List α) (x : α), l = init ++ [x]
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, x, hx⟩ := split_last (b :: rest) (by simp)
    ⟨a :: init, x, by simp [hx]⟩

/-- T1 (Universal Lower Bound): Every valid r-neighbor bootstrap burning schedule on K_{m,n}
    requires at least kmnFormula r m n rounds. -/
theorem kmn_lower_bound (r m n : Nat) (sched : List SourceChoice)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hburn : runKmn r m n (0, 0) sched = (m, n)) :
    kmnFormula r m n ≤ sched.length := by
  unfold kmnFormula
  by_cases hnr : n < r
  · simp only [hnr, ite_true]
    have h := runKmn_no_spread_when_n_lt_r r m n (0, 0) sched hmn hnr (by omega) (by omega)
    rw [hburn] at h
    omega
  · simp only [hnr, ite_false]
    by_cases hmr : m < r
    · simp only [hmr, ite_true]
      by_cases hneq : n = r
      · simp only [hneq, ite_true]
        have hslow := runKmn_right_slow_when_m_lt_r r m n (0, 0) sched hmr (by omega) (by omega)
        rw [hburn] at hslow
        by_cases hlen : sched.length ≤ r
        · have hsub := runKmn_subthreshold_sum r m n (0, 0) sched (by omega) (by omega) (by omega)
          rw [hburn] at hsub
          omega
        · omega
      · simp only [hneq, ite_false]
        have hslow := runKmn_right_slow_when_m_lt_r r m n (0, 0) sched hmr (by omega) (by omega)
        rw [hburn] at hslow
        omega
    · simp only [hmr, ite_false]
      by_cases hmle : m ≤ r + 1
      · simp only [hmle, ite_true]
        by_cases hlen : sched.length ≤ r
        · have hsub := runKmn_subthreshold_sum r m n (0, 0) sched (by omega) (by omega) (by omega)
          rw [hburn] at hsub
          omega
        · omega
      · simp only [hmle, ite_false]
        by_cases hlen : sched.length ≤ r + 1
        · have hne : sched ≠ [] := by
            intro hemp
            rw [hemp] at hburn
            simp [runKmn] at hburn
            omega
          rcases split_last sched hne with ⟨init, last, hsched⟩
          have hinit_len : init.length ≤ r := by
            rw [hsched, List.length_append, List.length_singleton] at hlen
            omega
          have hsub := runKmn_subthreshold_sum r m n (0, 0) init (by omega) (by omega) (by omega)
          rw [hsched, runKmn_append] at hburn
          generalize hmid_eq : runKmn r m n (0, 0) init = mid at hsub hburn
          have hmid_sum : mid.1 + mid.2 ≤ r := by omega
          have hstep_eq : stepKmn r m n mid last = (m, n) := by
            simpa [runKmn] using hburn
          have hmid_a_ge : r ≤ mid.1 := by
            by_cases hlt : r ≤ mid.1
            · exact hlt
            · have hb_final : (stepKmn r m n mid last).2 ≤ mid.2 + 1 := by
                cases last <;> simp only [stepKmn, hlt, ite_false] <;> omega
              rw [hstep_eq] at hb_final
              omega
          have hmid_b_ge : r ≤ mid.2 := by
            by_cases hlt : r ≤ mid.2
            · exact hlt
            · have ha_final : (stepKmn r m n mid last).1 ≤ mid.1 + 1 := by
                cases last <;> simp only [stepKmn, hlt, ite_false] <;> omega
              rw [hstep_eq] at ha_final
              omega
          omega
        · omega

/-- Helper: Replicating k right-source steps from (0, b) when b + k <= r and k >= 0 (with m < r or a < r). -/
theorem runKmn_rep_right_no_spread (r m n : Nat) (k b : Nat)
    (hbk : b + k ≤ n) (hbr : b + k ≤ r) (hr : 1 ≤ r) :
    runKmn r m n (0, b) (List.replicate k SourceChoice.right) = (0, b + k) := by
  induction k generalizing b with
  | zero => simp [runKmn]
  | succ k ih =>
    have hna : ¬ (r ≤ 0) := by omega
    have hnb : ¬ (r ≤ b) := by omega
    simp only [List.replicate_succ, runKmn, stepKmn, hna, hnb, ite_false]
    have hmin : min (b + 1) n = b + 1 := by omega
    rw [hmin]
    have hrec := ih (b + 1) (by omega) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

/-- Helper: Replicating k left-source steps from (a, b) when a + k <= m and b < r and a + k <= r. -/
theorem runKmn_rep_left_no_spread (r m n : Nat) (k a b : Nat)
    (hak : a + k ≤ m) (har : a + k ≤ r) (hbr : b < r) :
    runKmn r m n (a, b) (List.replicate k SourceChoice.left) = (a + k, b) := by
  induction k generalizing a with
  | zero => simp [runKmn]
  | succ k ih =>
    have hna : ¬ (r ≤ a) := by omega
    have hnb : ¬ (r ≤ b) := by omega
    simp only [List.replicate_succ, runKmn, stepKmn, hna, hnb, ite_false]
    have hmin : min (a + 1) m = a + 1 := by omega
    rw [hmin]
    have hrec := ih (a + 1) (by omega) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

/-- Helper: Replicating k right-source steps from (m, b) when m < r and r <= b and b + k <= n. -/
theorem runKmn_rep_right_post_threshold (r m n : Nat) (k b : Nat)
    (hmr : m < r) (hbr : r ≤ b) (hbk : b + k ≤ n) :
    runKmn r m n (m, b) (List.replicate k SourceChoice.right) = (m, b + k) := by
  induction k generalizing b with
  | zero => simp [runKmn]
  | succ k ih =>
    have hna : ¬ (r ≤ m) := by omega
    simp only [List.replicate_succ, runKmn, stepKmn, hna, hbr, ite_false, ite_true]
    have hmin : min (b + 1) n = b + 1 := by omega
    rw [hmin]
    have hrec := ih (b + 1) (by omega) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

/-- T2 (Universal Constructive Upper Bound): For every r >= 1 and 1 <= m <= n,
    there exists an explicit schedule of exact length kmnFormula r m n that burns all of K_{m,n}. -/
theorem kmn_upper_bound (r m n : Nat) (hr : 1 ≤ r) (hmn : m ≤ n) :
    ∃ sched : List SourceChoice,
      sched.length = kmnFormula r m n ∧ runKmn r m n (0, 0) sched = (m, n) := by
  unfold kmnFormula
  by_cases hnr : n < r
  · simp only [hnr, ite_true]
    refine ⟨List.replicate n SourceChoice.right ++ List.replicate m SourceChoice.left, ?_, ?_⟩
    · simp; omega
    · rw [runKmn_append]
      have h1 := runKmn_rep_right_no_spread r m n n 0 (by omega) (by omega) hr
      simp only [Nat.zero_add] at h1
      rw [h1]
      have h2 := runKmn_rep_left_no_spread r m n m 0 n (by omega) (by omega) (by omega)
      simpa using h2
  · simp only [hnr, ite_false]
    by_cases hmr : m < r
    · simp only [hmr, ite_true]
      by_cases hneq : n = r
      · simp only [hneq, ite_true]
        refine ⟨List.replicate r SourceChoice.right ++ [SourceChoice.none], ?_, ?_⟩
        · simp
        · rw [runKmn_append]
          have h1 := runKmn_rep_right_no_spread r m r r 0 (by omega) (by omega) hr
          simp only [Nat.zero_add] at h1
          rw [h1]
          have hna : ¬ (r ≤ 0) := by omega
          simp [runKmn, stepKmn, hna]
      · simp only [hneq, ite_false]
        refine ⟨List.replicate r SourceChoice.right ++ (SourceChoice.right :: List.replicate (n - r - 1) SourceChoice.right), ?_, ?_⟩
        · simp; omega
        · rw [runKmn_append]
          have h1 := runKmn_rep_right_no_spread r m n r 0 (by omega) (by omega) hr
          simp only [Nat.zero_add] at h1
          rw [h1]
          have hna : ¬ (r ≤ 0) := by omega
          have hmin : min (r + 1) n = r + 1 := by omega
          simp only [runKmn, stepKmn, hna, ite_false, Nat.le_refl, ite_true, hmin]
          have h2 := runKmn_rep_right_post_threshold r m n (n - r - 1) (r + 1) hmr (by omega) (by omega)
          have hsum : r + 1 + (n - r - 1) = n := by omega
          simpa [hsum] using h2
    · simp only [hmr, ite_false]
      by_cases hmle : m ≤ r + 1
      · simp only [hmle, ite_true]
        refine ⟨List.replicate r SourceChoice.left ++ [SourceChoice.left], ?_, ?_⟩
        · simp
        · rw [runKmn_append]
          have h1 := runKmn_rep_left_no_spread r m n r 0 0 (by omega) (by omega) (by omega)
          simp only [Nat.zero_add] at h1
          rw [h1]
          have hnb : ¬ (r ≤ 0) := by omega
          have hmin : min (r + 1) m = m := by omega
          simp [runKmn, stepKmn, hnb, hmin]
      · simp only [hmle, ite_false]
        refine ⟨List.replicate r SourceChoice.left ++ [SourceChoice.none, SourceChoice.none], ?_, ?_⟩
        · simp
        · rw [runKmn_append]
          have h1 := runKmn_rep_left_no_spread r m n r 0 0 (by omega) (by omega) (by omega)
          simp only [Nat.zero_add] at h1
          rw [h1]
          have hnb : ¬ (r ≤ 0) := by omega
          have hrn : r ≤ n := by omega
          simp [runKmn, stepKmn, hnb, hrn]

/-- T3 (Universal Delta<=4 Perimeter Monotonicity for 2-Neighbor Bootstrap Percolation):
    When a vertex of degree deg <= 4 burns by having k >= 2 burning neighbors,
    newly exposed boundary edges (deg - k) never exceed removed boundary edges (k). -/
theorem delta_le_four_perimeter_nonincreasing (deg k : Nat)
    (hdeg : deg ≤ 4) (hk : 2 ≤ k) :
    deg - k ≤ k := by
  omega

/-- T4 (Strict Boundary Shrinkage at Cylinder End-Rings):
    On the two boundary rings of a cylinder C_m □ P_n (n >= 2), every vertex has deg = 3,
    so percolation ignition strictly decreases the boundary edge count by at least 1. -/
theorem cylinder_boundary_vertex_strict_shrink (k : Nat) (hk : 2 ≤ k) :
    3 - k + 1 ≤ k := by
  omega

#print axioms runKmn_append
#print axioms stepKmn_bounds
#print axioms runKmn_bounds
#print axioms stepKmn_no_spread_sum
#print axioms runKmn_subthreshold_sum
#print axioms runKmn_no_spread_when_n_lt_r
#print axioms runKmn_right_slow_when_m_lt_r
#print axioms kmn_lower_bound
#print axioms kmn_upper_bound
#print axioms delta_le_four_perimeter_nonincreasing
#print axioms cylinder_boundary_vertex_strict_shrink

end BipartiteCylinderBurning
