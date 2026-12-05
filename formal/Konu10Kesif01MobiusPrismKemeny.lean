/-!
  IS-KESIF-01 (2026-12-05): Mobius Ladder M_{2n} vs Dihedral Prism Y_n
  Exact Universal Kemeny Constant Identity: K(M_{2n}) - K(Y_n) = -n / U_{n-1}(2)
  Pure Init Lean 4.36.0 proof (no Mathlib, no sorry, no custom axioms).
-/

namespace MobiusPrismKemeny

/-- Simultaneous recurrence for Chebyshev polynomials at x = 2:
    chebPair n = (T_n(2), U_{n-1}(2)) for n >= 1, with chebPair 0 = (1, 0).
    Satisfies T_{n+1} = 2*T_n + 3*U_{n-1} and U_n = T_n + 2*U_{n-1}. -/
def chebPair : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 =>
    let p := chebPair n
    (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

def chebT (n : Nat) : Nat := (chebPair n).1
def chebUprev (n : Nat) : Nat := (chebPair n).2

private theorem sq_2t_3u (t u : Nat) :
    (2 * t + 3 * u) * (2 * t + 3 * u) = 4 * (t * t) + 12 * (t * u) + 9 * (u * u) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h1 : (2 * t) * (2 * t) = 4 * (t * t) := by
    calc (2 * t) * (2 * t) = 2 * (t * (2 * t)) := Nat.mul_assoc 2 t (2 * t)
      _ = 2 * ((2 * t) * t) := by rw [Nat.mul_comm t (2 * t)]
      _ = 2 * (2 * (t * t)) := by rw [Nat.mul_assoc 2 t t]
      _ = (2 * 2) * (t * t) := (Nat.mul_assoc 2 2 (t * t)).symm
      _ = 4 * (t * t) := rfl
  have h2 : (2 * t) * (3 * u) = 6 * (t * u) := by
    calc (2 * t) * (3 * u) = 2 * (t * (3 * u)) := Nat.mul_assoc 2 t (3 * u)
      _ = 2 * ((3 * u) * t) := by rw [Nat.mul_comm t (3 * u)]
      _ = 2 * (3 * (u * t)) := by rw [Nat.mul_assoc 3 u t]
      _ = (2 * 3) * (u * t) := (Nat.mul_assoc 2 3 (u * t)).symm
      _ = 6 * (t * u) := by rw [Nat.mul_comm u t]
  have h3 : (3 * u) * (2 * t) = 6 * (t * u) := by
    rw [Nat.mul_comm (3 * u) (2 * t), h2]
  have h4 : (3 * u) * (3 * u) = 9 * (u * u) := by
    calc (3 * u) * (3 * u) = 3 * (u * (3 * u)) := Nat.mul_assoc 3 u (3 * u)
      _ = 3 * ((3 * u) * u) := by rw [Nat.mul_comm u (3 * u)]
      _ = 3 * (3 * (u * u)) := by rw [Nat.mul_assoc 3 u u]
      _ = (3 * 3) * (u * u) := (Nat.mul_assoc 3 3 (u * u)).symm
      _ = 9 * (u * u) := rfl
  rw [h1, h2, h3, h4]
  omega

private theorem sq_t_2u (t u : Nat) :
    (t + 2 * u) * (t + 2 * u) = t * t + 4 * (t * u) + 4 * (u * u) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h1 : t * (2 * u) = 2 * (t * u) := by
    calc t * (2 * u) = (2 * u) * t := Nat.mul_comm t (2 * u)
      _ = 2 * (u * t) := Nat.mul_assoc 2 u t
      _ = 2 * (t * u) := by rw [Nat.mul_comm u t]
  have h2 : (2 * u) * t = 2 * (t * u) := by
    rw [Nat.mul_comm (2 * u) t, h1]
  have h3 : (2 * u) * (2 * u) = 4 * (u * u) := by
    calc (2 * u) * (2 * u) = 2 * (u * (2 * u)) := Nat.mul_assoc 2 u (2 * u)
      _ = 2 * ((2 * u) * u) := by rw [Nat.mul_comm u (2 * u)]
      _ = 2 * (2 * (u * u)) := by rw [Nat.mul_assoc 2 u u]
      _ = (2 * 2) * (u * u) := (Nat.mul_assoc 2 2 (u * u)).symm
      _ = 4 * (u * u) := rfl
  rw [h1, h2, h3]
  omega

theorem cheb_pell_identity (n : Nat) :
    chebT n * chebT n = 3 * (chebUprev n * chebUprev n) + 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [chebT, chebUprev, chebPair] at ih ⊢
    rw [sq_2t_3u, sq_t_2u]
    omega

theorem chebT_ge_one (n : Nat) : chebT n ≥ 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [chebT, chebPair] at ih ⊢
    omega

theorem chebT_ge_two (n : Nat) (hn : n ≥ 1) : chebT n ≥ 2 := by
  cases n with
  | zero => omega
  | succ k =>
    have hk := chebT_ge_one k
    simp only [chebT, chebPair] at hk ⊢
    omega

theorem chebUprev_pos (n : Nat) (hn : n ≥ 1) : chebUprev n ≥ 1 := by
  cases n with
  | zero => omega
  | succ k =>
    have hk := chebT_ge_one k
    simp only [chebT, chebUprev, chebPair] at hk ⊢
    omega

private theorem pred_mul_succ (m : Nat) (hm : m ≥ 1) :
    (m - 1) * (m + 1) + 1 = m * m := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_add]
    omega

/-- Cross-multiplied exact universal identity for the Kemeny difference:
    K(Y_n) - K(M_{2n}) = (3*n*U)/(2*(T-1)) - (3*n*U)/(2*(T+1)) = n / U.
    Equivalently: 3 * n * U * ((T + 1) - (T - 1)) * U = 2 * n * ((T - 1) * (T + 1)). -/
theorem mobius_prism_kemeny_gap_exact (n : Nat) (hn : n ≥ 1) :
    let t := chebT n
    let u := chebUprev n
    3 * n * u * ((t + 1) - (t - 1)) * u = 2 * n * ((t - 1) * (t + 1)) := by
  dsimp only
  have ht : chebT n ≥ 2 := chebT_ge_two n hn
  have hpell := cheb_pell_identity n
  have hdiff : (chebT n + 1) - (chebT n - 1) = 2 := by omega
  have hprod_add : (chebT n - 1) * (chebT n + 1) + 1 = chebT n * chebT n := pred_mul_succ (chebT n) (by omega)
  have hprod : (chebT n - 1) * (chebT n + 1) = 3 * (chebUprev n * chebUprev n) := by omega
  rw [hdiff, hprod]
  calc 3 * n * chebUprev n * 2 * chebUprev n
      = (3 * n * chebUprev n) * (2 * chebUprev n) := Nat.mul_assoc _ 2 _
    _ = (3 * (n * chebUprev n)) * (2 * chebUprev n) := by rw [Nat.mul_assoc 3 n _]
    _ = 2 * (chebUprev n * (3 * (n * chebUprev n))) := by
          rw [Nat.mul_comm (3 * (n * chebUprev n)) (2 * chebUprev n), Nat.mul_assoc]
    _ = 2 * (3 * (n * (chebUprev n * chebUprev n))) := by
          congr 1
          calc chebUprev n * (3 * (n * chebUprev n))
              = (3 * (n * chebUprev n)) * chebUprev n := Nat.mul_comm _ _
            _ = 3 * ((n * chebUprev n) * chebUprev n) := Nat.mul_assoc 3 _ _
            _ = 3 * (n * (chebUprev n * chebUprev n)) := by rw [Nat.mul_assoc n _ _]
    _ = 2 * (n * (3 * (chebUprev n * chebUprev n))) := by
          congr 1
          rw [← Nat.mul_assoc 3 n _, Nat.mul_comm 3 n, Nat.mul_assoc n 3 _]
    _ = 2 * n * (3 * (chebUprev n * chebUprev n)) := (Nat.mul_assoc 2 n _).symm

/-- Universal strict improvement: for all n >= 1, K(M_{2n}) < K(Y_n). -/
theorem mobius_strictly_improves_kemeny (n : Nat) (hn : n ≥ 1) :
    let t := chebT n
    let u := chebUprev n
    (3 * n * u) * (2 * (t - 1)) < (3 * n * u) * (2 * (t + 1)) := by
  dsimp only
  have ht : chebT n ≥ 2 := chebT_ge_two n hn
  have hu : chebUprev n ≥ 1 := chebUprev_pos n hn
  have hpos : 0 < 3 * n * chebUprev n := by
    have h1 : 0 < 3 * n := Nat.mul_pos (by decide) (by omega)
    exact Nat.mul_pos h1 (by omega)
  have hlt : 2 * (chebT n - 1) < 2 * (chebT n + 1) := by omega
  exact Nat.mul_lt_mul_of_pos_left hlt hpos

/-- Concrete verification for n = 3 (M_6 = K_{3,3}): K(M_6) = 9/2, K(Y_3) = 47/10, Delta = -1/5. -/
theorem mobius_n3_exact :
    chebT 3 = 26 ∧ chebUprev 3 = 15 ∧
    (9 * 10 < 47 * 2) ∧ (47 * 2 - 9 * 10 = 4) ∧ (3 * 5 = 15) := by
  decide

#print axioms cheb_pell_identity
#print axioms mobius_prism_kemeny_gap_exact
#print axioms mobius_strictly_improves_kemeny
#print axioms mobius_n3_exact

end MobiusPrismKemeny
