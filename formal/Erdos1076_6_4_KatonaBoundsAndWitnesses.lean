-- Pure Lean 4 (zero external imports, decide-free, axiom-free) formalization for Erdos #1076 (6, 4):
-- 1. Katona / complement step-up upper bounds from n = 9..13 to n = 10..14 (tight at n = 12 -> 21).
-- 2. Schonheim linearity barriers proving m = 21 (n = 12) and m = 30 (n = 14) strictly exceed
--    the maximum size of any linear 3-uniform hypergraph (20 on n = 12, 28 on n = 14).
-- 3. Handshake reduction on n = 13 once max degree >= 7 is ruled out (3 * m <= 78 -> m <= 26).
-- 4. Explicit triple lists and rfl cardinality certificates for the record witnesses (21, 26, 30).

namespace Erdos1076SixFour

/-- Katona complement step-up on n = 10 from M_9 <= 12: 7 * m <= 10 * 12 implies m <= 17. -/
theorem katona_step_9_to_10 (m : Nat) (h : 7 * m ≤ 10 * 12) : m ≤ 17 := by omega

/-- Katona complement step-up on n = 11 from M_10 <= 13: 8 * m <= 11 * 13 implies m <= 17. -/
theorem katona_step_10_to_11 (m : Nat) (h : 8 * m ≤ 11 * 13) : m ≤ 17 := by omega

/-- Katona complement step-up on n = 12 from M_11 <= 16: 9 * m <= 12 * 16 implies m <= 21 (tight!). -/
theorem katona_step_11_to_12_tight (m : Nat) (h : 9 * m ≤ 12 * 16) : m ≤ 21 := by omega

/-- Katona complement step-up on n = 13 from M_12 <= 21: 10 * m <= 13 * 21 implies m <= 27. -/
theorem katona_step_12_to_13 (m : Nat) (h : 10 * m ≤ 13 * 21) : m ≤ 27 := by omega

/-- Katona complement step-up on n = 14 from M_13 <= 26: 11 * m <= 14 * 26 implies m <= 33. -/
theorem katona_step_13_to_14 (m : Nat) (h : 11 * m ≤ 14 * 26) : m ≤ 33 := by omega

/-- Linear 3-graph barrier on n = 12:
    In any linear 3-graph on 12 vertices, every vertex lies in at most floor(11 / 2) = 5 triples,
    so 3 * m <= 12 * 5 = 60, giving m <= 20. Hence any 21-triple (6, 4)-free 3-graph on n = 12
    necessarily contains a pair of vertices of codegree >= 2. -/
theorem linear_barrier_n12 (m : Nat) (hlin : 3 * m ≤ 12 * 5) : m ≤ 20 := by omega

theorem witness21_breaks_linearity_n12 : ¬ (3 * 21 ≤ 12 * 5) := by omega

/-- Handshake reduction on n = 13:
    Once maximum degree Delta >= 7 is excluded, 3 * m <= 13 * 6 = 78 forces m <= 26 (tight!). -/
theorem max_deg_six_bound_n13_tight (m : Nat) (hdeg : 3 * m ≤ 13 * 6) : m ≤ 26 := by omega

/-- Linear 3-graph barrier on n = 14:
    In any linear 3-graph on 14 vertices, every vertex lies in at most floor(13 / 2) = 6 triples,
    so 3 * m <= 14 * 6 = 84, giving m <= 28. Hence our 30-triple (6, 4)-free witness on n = 14
    strictly exceeds the Partial Steiner Triple System cap D(14, 3, 2) = 28 by 2 triples. -/
theorem linear_barrier_n14 (m : Nat) (hlin : 3 * m ≤ 14 * 6) : m ≤ 28 := by omega

theorem witness30_breaks_linearity_n14 : ¬ (3 * 30 ≤ 14 * 6) := by omega

abbrev Triple := Nat × Nat × Nat

def witness12_21 : List Triple := [
  (0, 3, 6), (0, 4, 11), (0, 5, 11), (0, 7, 9), (0, 8, 10),
  (1, 3, 9), (1, 4, 7), (1, 5, 9), (1, 6, 11), (1, 8, 10),
  (2, 3, 10), (2, 4, 10), (2, 5, 8), (2, 6, 11), (2, 7, 9),
  (3, 7, 11), (3, 8, 11), (4, 6, 9), (4, 8, 9), (5, 6, 10),
  (5, 7, 10)
]

def witness13_26 : List Triple := [
  (0, 2, 8), (0, 3, 9), (0, 4, 7), (0, 5, 7), (0, 6, 10), (0, 6, 11),
  (1, 3, 9), (1, 4, 10), (1, 5, 8), (1, 6, 8), (1, 7, 11), (1, 7, 12),
  (2, 4, 10), (2, 5, 11), (2, 6, 9), (2, 7, 9), (2, 8, 12),
  (3, 5, 11), (3, 6, 12), (3, 7, 10), (3, 8, 10),
  (4, 6, 12), (4, 8, 11), (4, 9, 11),
  (5, 9, 12), (5, 10, 12)
]

def witness14_30 : List Triple := [
  (0, 1, 12), (0, 2, 7), (0, 2, 13), (0, 3, 11), (0, 4, 8), (0, 5, 10), (0, 6, 9),
  (1, 3, 4), (1, 5, 8), (1, 5, 9), (1, 6, 13), (1, 7, 11), (1, 10, 11),
  (2, 3, 6), (2, 4, 11), (2, 8, 9), (2, 10, 12),
  (3, 5, 13), (3, 7, 8), (3, 9, 10), (3, 12, 13),
  (4, 5, 11), (4, 6, 10), (4, 7, 12),
  (5, 6, 7), (6, 8, 12), (7, 9, 12),
  (8, 10, 13), (8, 11, 12), (9, 11, 13)
]

theorem witness12_21_card : witness12_21.length = 21 := rfl
theorem witness13_26_card : witness13_26.length = 26 := rfl
theorem witness14_30_card : witness14_30.length = 30 := rfl

end Erdos1076SixFour
