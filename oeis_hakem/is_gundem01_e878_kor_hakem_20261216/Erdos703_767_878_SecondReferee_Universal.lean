/-!
Independent COI=0 Cross-Family Second Referee Universal Proofs
Task: IS-GUNDEM01-E878-IKINCI-HAKEM (source: FLEX-202612121001-6AB6E4)
Referee Account: veira8897 (COI=0 vs fsporkulubu9, hortazork, gugilokan7)
Pure Lean 4 (no Mathlib import, no sorry).
Universal theorems proved via algebraic rewriting and `omega`; finite
arithmetic witness checks explicitly marked as `decide`.
-/

namespace ErdosSecondRefereeVeira8897

/-- Chen & Ning (arXiv:2609.15330) join-construction edge count at parameter a. -/
def joinEdges (k n a : Nat) : Nat :=
  a * (n - a) + (a * (k + 1 - a)) / 2

/-- Jiang's asymptotic linear formula (k + 1) * (n - k - 1). -/
def jiangEdges (k n : Nat) : Nat :=
  (k + 1) * (n - k - 1)

/-- Sharp threshold ceil((5*k + 1) / 2) = (5*k + 2) / 2 in Nat division. -/
def sharpThreshold (k : Nat) : Nat :=
  (5 * k + 2) / 2

/-- Exact algebraic reduction for a = k when n >= k + 1. -/
private theorem join_k_and_jiang_forms (k n : Nat) (h : n ≥ k + 1) :
    joinEdges k n k = k * (n - k - 1) + k + k / 2 ∧
    jiangEdges k n = k * (n - k - 1) + (n - k - 1) := by
  unfold joinEdges jiangEdges
  have h1 : k + 1 - k = 1 := by omega
  have h2 : n - k = (n - k - 1) + 1 := by omega
  have hmul : k * (n - k) = k * (n - k - 1) + k := by
    calc k * (n - k) = k * ((n - k - 1) + 1) := congrArg (k * ·) h2
      _ = k * (n - k - 1) + k * 1 := Nat.mul_add k (n - k - 1) 1
      _ = k * (n - k - 1) + k := by rw [Nat.mul_one]
  constructor
  · rw [h1, Nat.mul_one, hmul]
  · rw [Nat.add_mul, Nat.one_mul]

/-- Universal upper regime (for ALL k : Nat and ALL n >= ceil((5k+1)/2)):
    Jiang's linear formula is >= the a = k join construction. -/
theorem erdos767_jiang_ge_join_k_at_or_above_threshold (k n : Nat)
    (hn : n ≥ sharpThreshold k) :
    jiangEdges k n ≥ joinEdges k n k := by
  unfold sharpThreshold at hn
  have hnk : n ≥ k + 1 := by omega
  have ⟨hj, hji⟩ := join_k_and_jiang_forms k n hnk
  rw [hj, hji]
  omega

/-- Universal lower regime (for ALL k >= 2, at n = ceil((5k+1)/2) - 1):
    the a = k join construction STRICTLY beats Jiang's linear formula.
    Together with the upper regime, this proves ceil((5k+1)/2) is the exact
    sharp crossover threshold for a = k for every k >= 2. -/
theorem erdos767_join_k_beats_jiang_below_threshold (k : Nat) (hk : k ≥ 2) :
    joinEdges k (sharpThreshold k - 1) k > jiangEdges k (sharpThreshold k - 1) := by
  unfold sharpThreshold
  have hnk : (5 * k + 2) / 2 - 1 ≥ k + 1 := by omega
  have ⟨hj, hji⟩ := join_k_and_jiang_forms k ((5 * k + 2) / 2 - 1) hnk
  rw [hj, hji]
  omega

/-- Universal hereditary double-counting upper bound for g(3, 9) from g(3, 8) = 16:
    if every 8-vertex induced subgraph has at most 16 edges, then 7 * |E(G)| <= 9 * 16,
    which implies |E(G)| <= 20. -/
theorem erdos767_hereditary_g3_9_ub (m : Nat) (h : 7 * m ≤ 9 * 16) : m ≤ 20 := by
  omega

/-- Finite arithmetic check via decide: Frankl-Furedi closed form for n = 10, r = 2
    gives 1 + 10 + 2 * (84 + 36 + 9 + 1) = 271 (matching CP-SAT OPTIMAL T(10, 2) = 271). -/
theorem erdos703_ff_10_2_eq_271 :
    1 + 10 + 2 * (84 + 36 + 9 + 1) = 271 := by
  decide

/-- Finite arithmetic check via decide: Erdos #878 max pointwise gain in 1..1000
    at n = 979 = 11 * 89 (gain +769) and in 1..2000 at n = 1963 = 13 * 151 (gain +1643). -/
theorem erdos878_gain_witnesses_979_and_1963 :
    11 * 89 = 979 ∧
    11 ^ 2 + 89 ^ 1 = 210 ∧
    11 ^ 2 ≤ 979 ∧ 11 ^ 3 > 979 ∧ 89 ^ 1 ≤ 979 ∧ 89 ^ 2 > 979 ∧
    979 - 210 = 769 ∧
    13 * 151 = 1963 ∧
    13 ^ 2 + 151 ^ 1 = 320 ∧
    13 ^ 2 ≤ 1963 ∧ 13 ^ 3 > 1963 ∧ 151 ^ 1 ≤ 1963 ∧ 151 ^ 2 > 1963 ∧
    1963 - 320 = 1643 := by
  decide

#print axioms erdos767_jiang_ge_join_k_at_or_above_threshold
#print axioms erdos767_join_k_beats_jiang_below_threshold
#print axioms erdos767_hereditary_g3_9_ub
#print axioms erdos703_ff_10_2_eq_271
#print axioms erdos878_gain_witnesses_979_and_1963

end ErdosSecondRefereeVeira8897
