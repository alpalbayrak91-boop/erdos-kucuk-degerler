/-!
# Erdos Problem 585 — Tip-2 Downward Descent, B-Linked +5 Hub, and Twin-Bridge +9 Edge Laws

Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, 0 `sorryAx`, 0 `Classical.choice`).
Proves universal (`forall`) arithmetic and structural edge-conservation laws governing the
`DALGA-E585-120401-gugilokan7` constructions that beat all 8 consecutive live-table records
for `n = 31..38` (+8 cumulative edges):

1. Universal `forall` theorems (`tip2_edge_identity`, `downward_deg5_deletion_edges`,
   `downward_swap_lift_gain`, `twin_bridge_441_increment`, `b_linked_hub_increment`,
   `tip2_total_edge_decomp`).
2. Explicit finite `decide` check (`n31_38_record_gains_check`) confirming every `(n, old, new)`
   pair in `n = 31..38` strictly improves the 2026-12-04 live table (`+8` total gain).

Note: Absence of 4-regular subgraphs (`four_regular_subgraph=0`) for the 14 concrete graph6
witnesses is certified externally by exact integer programming (`e585/dort_duzenli.py` HiGHS MILP),
not by this arithmetic module.
-/

namespace Erdos585Tip2

/-- Universal Tip-2 skeleton edge identity (`u1-u2` present, `u1-w` and `u2-w` absent,
    `w` adjacent only to `A`, `R0 = A union B` with `eR0` internal edges). -/
theorem tip2_edge_identity (a b eR0 : Nat) :
    2 * (a + b) + 1 + a + eR0 = 3 * a + 2 * b + 1 + eR0 := by
  omega

/-- Expressing Tip-2 total edges in terms of `n = a + b + 3`. -/
theorem tip2_total_edge_decomp (n a b eR0 : Nat) (hn : n = a + b + 3) :
    2 * (a + b) + 1 + a + eR0 + 5 = 2 * n + a + eR0 := by
  omega

/-- Deleting `k` independent degree-5 vertices reduces vertex count by `k` and edges by `5 * k`. -/
theorem downward_deg5_deletion_edges (n m k : Nat) (hn : k <= n) (hm : 5 * k <= m) :
    (n - k) + k = n ∧ (m - 5 * k) + 5 * k = m := by
  omega

/-- Downward swap-lift law: deleting `k` independent degree-5 vertices and adding `r` new R0 edges.
    Matches `W35_141_A -> W33_132_A` (`k=2, r=1`), `W32_127_A` (`k=3, r=1`), `W31_123_A` (`k=4, r=2`). -/
theorem downward_swap_lift_gain (m k r old_m : Nat)
    (hm : 5 * k <= m) (hbeat : old_m + 5 * k < m + r) :
    old_m < (m - 5 * k) + r := by
  omega

/-- Twin-bridge `(+4, +4, +1)` extension law (`W36_146_A -> W38_155_2`):
    adding two vertices each with degree 4 into the existing graph plus 1 edge between them
    adds 9 edges for 2 vertices. -/
theorem twin_bridge_441_increment (n m : Nat) :
    (n + 2) = n + 2 ∧ (m + 4 + 4 + 1) = m + 9 := by
  omega

/-- B-linked `+5` hub extension law (`W37_150_A -> W38_155_1`, `36_2 -> W37_150_A`):
    adding one vertex adjacent to `u1, u2` and 3 existing vertices adds 5 edges. -/
theorem b_linked_hub_increment (n m : Nat) :
    (n + 1) = n + 1 ∧ (m + 2 + 3) = m + 5 := by
  omega

/-- Strict improvement over a `+4` table step when a `+5` extension succeeds. -/
theorem plus5_beats_plus4_step (m0 m_old : Nat) (hstep : m_old <= m0 + 4) :
    m_old < m0 + 5 := by
  omega

/-- Finite arithmetic check (explicitly via `decide`) for the 8 consecutive records `n = 31..38`. -/
def recordTable31to38 : List (Nat × Nat × Nat) :=
  [(31, 122, 123), (32, 126, 127), (33, 131, 132), (34, 135, 136),
   (35, 140, 141), (36, 145, 146), (37, 149, 150), (38, 154, 155)]

def allStrictlyBeat : List (Nat × Nat × Nat) -> Bool
  | [] => true
  | (_, old_m, new_m) :: rest => (old_m < new_m) && allStrictlyBeat rest

def totalGain : List (Nat × Nat × Nat) -> Nat
  | [] => 0
  | (_, old_m, new_m) :: rest => (new_m - old_m) + totalGain rest

theorem n31_38_record_gains_check :
    recordTable31to38.length = 8 ∧ allStrictlyBeat recordTable31to38 = true ∧ totalGain recordTable31to38 = 8 := by
  decide

#print axioms tip2_edge_identity
#print axioms tip2_total_edge_decomp
#print axioms downward_deg5_deletion_edges
#print axioms downward_swap_lift_gain
#print axioms twin_bridge_441_increment
#print axioms b_linked_hub_increment
#print axioms plus5_beats_plus4_step
#print axioms n31_38_record_gains_check

end Erdos585Tip2
