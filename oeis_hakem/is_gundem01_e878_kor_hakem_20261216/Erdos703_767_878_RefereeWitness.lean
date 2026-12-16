/-!
COI=0 Blind Referee Formal Witness & Counterexample Proofs
Task: IS-GUNDEM01-E878-KOR-HAKEM (FLEX-202612121001-6AB6E4)
Pure Lean 4 (no Mathlib import, no sorry).
Note: Finite arithmetic witnesses use `decide`; the infinite family refutation
`erdos767_lewin_beats_jiang_all_k_ge_4` is a universal theorem (for all k >= 4)
proved via algebraic expansion and `omega`.
-/

namespace ErdosReferee20261216

def joinEdges (k n a : Nat) : Nat :=
  a * (n - a) + (a * (k + 1 - a)) / 2

def jiangEdges (k n : Nat) : Nat :=
  (k + 1) * (n - k - 1)

theorem erdos767_lewin_beats_jiang_all_k_ge_4 (k : Nat) (hk : k ≥ 4) :
    joinEdges k (2 * k + 2) k > jiangEdges k (2 * k + 2) := by
  unfold joinEdges jiangEdges
  have h1 : 2 * k + 2 - k = k + 2 := by omega
  have h2 : k + 1 - k = 1 := by omega
  have h3 : k + 2 - 1 = k + 1 := by omega
  rw [h1, h2, h3, Nat.mul_one]
  have hdiv : k / 2 ≥ 2 := by omega
  have hexp1 : k * (k + 2) = k * k + 2 * k := by
    rw [Nat.mul_add, Nat.mul_comm k 2]
  have hexp2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [hexp1, hexp2]
  omega

theorem erdos767_lewin_k4_n10_concrete :
    joinEdges 4 10 4 = 26 ∧ jiangEdges 4 10 = 25 ∧ joinEdges 4 10 4 > jiangEdges 4 10 := by
  decide

theorem erdos878_f28_lt_28 :
    2 ^ 4 + 7 ^ 1 = 23 ∧ 2 ^ 4 ≤ 28 ∧ 2 ^ 5 > 28 ∧ 7 ^ 1 ≤ 28 ∧ 7 ^ 2 > 28 ∧ 23 < 28 := by
  decide

theorem erdos878_f30_eq_68 :
    2 ^ 4 + 3 ^ 3 + 5 ^ 2 = 68 ∧ 2 ^ 5 > 30 ∧ 3 ^ 4 > 30 ∧ 5 ^ 3 > 30 := by
  decide

theorem erdos878_barreto_210_witness :
    Nat.gcd 125 128 = 1 ∧
    Nat.gcd 125 189 = 1 ∧
    Nat.gcd 128 189 = 1 ∧
    125 = 5 ^ 3 ∧ 128 = 2 ^ 7 ∧ 189 = 3 ^ 3 * 7 ∧
    125 ≤ 210 ∧ 128 ≤ 210 ∧ 189 ≤ 210 ∧
    2 ^ 7 + 3 ^ 4 + 5 ^ 3 + 7 ^ 2 = 383 ∧
    125 + 128 + 189 = 442 ∧
    442 > 383 := by
  decide

end ErdosReferee20261216
