/-!
  KONU-10 (2026-12-05): Universal Parity-Factored Reduction Theorem for
  Mobius Ladder Kemeny Constants K(M_{2n}).
  Pure Init Lean 4.36.0 proof (no Mathlib, no sorry, no custom axioms).
  Proves for ALL m : Nat:
    (1) Even n = 2m: T_{2m}(2) + 1 = 2 * T_m(2)^2, U_{2m-1}(2) = 2 * T_m(2) * U_{m-1}(2),
        and cross-multiplied reduction 3*(2m)*U_{2m-1}/(2*(T_{2m}+1)) = 3*m*U_{m-1}/T_m.
    (2) Odd n = 2m+1: T_{2m+1}(2) + 1 = 3 * (U_m(2) - U_{m-1}(2))^2,
        U_{2m}(2) = (U_m(2) - U_{m-1}(2)) * (U_m(2) + U_{m-1}(2)),
        and cross-multiplied reduction 3*(2m+1)*U_{2m}/(2*(T_{2m+1}+1)) = (2m+1)*(U_m+U_{m-1})/(2*(U_m-U_{m-1})).
-/

namespace MobiusKemenyParityReduction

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

private theorem add_step_T (ta ua tk uk : Nat) :
    2 * (ta * tk + 3 * (ua * uk)) + 3 * (ta * uk + ua * tk) =
    ta * (2 * tk + 3 * uk) + 3 * (ua * (tk + 2 * uk)) := by
  have r1 : ta * (2 * tk + 3 * uk) = 2 * (ta * tk) + 3 * (ta * uk) := by
    rw [Nat.mul_add]
    have e1 : ta * (2 * tk) = 2 * (ta * tk) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ta 2, Nat.mul_assoc]
    have e2 : ta * (3 * uk) = 3 * (ta * uk) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ta 3, Nat.mul_assoc]
    rw [e1, e2]
  have r2 : ua * (tk + 2 * uk) = ua * tk + 2 * (ua * uk) := by
    rw [Nat.mul_add]
    have e3 : ua * (2 * uk) = 2 * (ua * uk) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ua 2, Nat.mul_assoc]
    rw [e3]
  rw [r1, r2]
  omega

private theorem add_step_U (ta ua tk uk : Nat) :
    (ta * tk + 3 * (ua * uk)) + 2 * (ta * uk + ua * tk) =
    ta * (tk + 2 * uk) + ua * (2 * tk + 3 * uk) := by
  have r1 : ta * (tk + 2 * uk) = ta * tk + 2 * (ta * uk) := by
    rw [Nat.mul_add]
    have e1 : ta * (2 * uk) = 2 * (ta * uk) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ta 2, Nat.mul_assoc]
    rw [e1]
  have r2 : ua * (2 * tk + 3 * uk) = 2 * (ua * tk) + 3 * (ua * uk) := by
    rw [Nat.mul_add]
    have e2 : ua * (2 * tk) = 2 * (ua * tk) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ua 2, Nat.mul_assoc]
    have e3 : ua * (3 * uk) = 3 * (ua * uk) := by
      rw [← Nat.mul_assoc, Nat.mul_comm ua 3, Nat.mul_assoc]
    rw [e2, e3]
  rw [r1, r2]
  omega

theorem cheb_add_both (a b : Nat) :
    chebT (a + b) = chebT a * chebT b + 3 * (chebUprev a * chebUprev b) ∧
    chebUprev (a + b) = chebT a * chebUprev b + chebUprev a * chebT b := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, chebT, chebUprev, chebPair]
    constructor <;> omega
  | succ k ih =>
    have hT := ih.1
    have hU := ih.2
    rw [Nat.add_succ]
    simp only [chebT, chebUprev, chebPair] at hT hU ⊢
    rw [hT, hU]
    exact ⟨add_step_T _ _ _ _, add_step_U _ _ _ _⟩

theorem chebT_double_add_one (m : Nat) :
    chebT (2 * m) + 1 = 2 * (chebT m * chebT m) := by
  have h2m : 2 * m = m + m := by omega
  rw [h2m]
  have hadd := (cheb_add_both m m).1
  have hpell := cheb_pell_identity m
  omega

theorem chebUprev_double (m : Nat) :
    chebUprev (2 * m) = 2 * (chebT m * chebUprev m) := by
  have h2m : 2 * m = m + m := by omega
  rw [h2m]
  have hadd := (cheb_add_both m m).2
  have hcomm : chebUprev m * chebT m = chebT m * chebUprev m := Nat.mul_comm _ _
  omega

private theorem even_cross_alg (m t u : Nat) :
    3 * (2 * m) * (2 * (t * u)) * t = 3 * m * u * (2 * (2 * (t * t))) := by
  calc 3 * (2 * m) * (2 * (t * u)) * t
      = (6 * m) * (2 * (t * u)) * t := by
          have : 3 * (2 * m) = 6 * m := by omega
          rw [this]
    _ = (6 * m) * ((2 * (t * u)) * t) := Nat.mul_assoc _ _ _
    _ = (6 * m) * (2 * ((t * u) * t)) := by rw [Nat.mul_assoc 2 (t * u) t]
    _ = (6 * m) * (2 * (u * (t * t))) := by
          congr 2
          calc (t * u) * t = (u * t) * t := by rw [Nat.mul_comm t u]
            _ = u * (t * t) := Nat.mul_assoc u t t
    _ = ((6 * m) * 2) * (u * (t * t)) := (Nat.mul_assoc _ 2 _).symm
    _ = (12 * m) * (u * (t * t)) := by
          have : (6 * m) * 2 = 12 * m := by omega
          rw [this]
    _ = ((3 * m) * 4) * (u * (t * t)) := by
          have : 12 * m = (3 * m) * 4 := by omega
          rw [this]
    _ = (3 * m) * (4 * (u * (t * t))) := Nat.mul_assoc _ 4 _
    _ = (3 * m) * (u * (4 * (t * t))) := by
          congr 1
          rw [← Nat.mul_assoc 4 u _, Nat.mul_comm 4 u, Nat.mul_assoc u 4 _]
    _ = (3 * m * u) * (4 * (t * t)) := (Nat.mul_assoc (3 * m) u _).symm
    _ = 3 * m * u * (2 * (2 * (t * t))) := by
          congr 1
          omega

/-- Universal Even Parity-Factored Reduction (cross-multiplied):
    (3 * (2m) * U_{2m-1}(2)) / (2 * (T_{2m}(2) + 1)) = (3 * m * U_{m-1}(2)) / T_m(2). -/
theorem mobius_even_parity_reduction (m : Nat) :
    3 * (2 * m) * chebUprev (2 * m) * chebT m =
    3 * m * chebUprev m * (2 * (chebT (2 * m) + 1)) := by
  rw [chebUprev_double m, chebT_double_add_one m]
  exact even_cross_alg m (chebT m) (chebUprev m)

theorem chebUprev_succ_sub (m : Nat) :
    chebUprev (m + 1) - chebUprev m = chebT m + chebUprev m := by
  simp only [chebT, chebUprev, chebPair]
  omega

theorem chebUprev_succ_add (m : Nat) :
    chebUprev (m + 1) + chebUprev m = chebT m + 3 * chebUprev m := by
  simp only [chebT, chebUprev, chebPair]
  omega

private theorem sq_add_tu (t u : Nat) :
    (t + u) * (t + u) = t * t + 2 * (t * u) + u * u := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm u t]
  omega

theorem chebT_odd_add_one (m : Nat) :
    chebT (2 * m + 1) + 1 =
    3 * ((chebUprev (m + 1) - chebUprev m) * (chebUprev (m + 1) - chebUprev m)) := by
  rw [chebUprev_succ_sub m]
  have hstep : chebT (2 * m + 1) = 2 * chebT (2 * m) + 3 * chebUprev (2 * m) := rfl
  rw [hstep, chebUprev_double m, sq_add_tu]
  have h2m := chebT_double_add_one m
  have hpell := cheb_pell_identity m
  omega

private theorem prod_tu_t3u (t u : Nat) :
    (t + u) * (t + 3 * u) = t * t + 4 * (t * u) + 3 * (u * u) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have e1 : t * (3 * u) = 3 * (t * u) := by
    rw [← Nat.mul_assoc, Nat.mul_comm t 3, Nat.mul_assoc]
  have e2 : u * t = t * u := Nat.mul_comm u t
  have e3 : u * (3 * u) = 3 * (u * u) := by
    rw [← Nat.mul_assoc, Nat.mul_comm u 3, Nat.mul_assoc]
  rw [e1, e2, e3]
  omega

theorem chebUprev_odd_factor (m : Nat) :
    chebUprev (2 * m + 1) =
    (chebUprev (m + 1) - chebUprev m) * (chebUprev (m + 1) + chebUprev m) := by
  rw [chebUprev_succ_sub m, chebUprev_succ_add m]
  have hstep : chebUprev (2 * m + 1) = chebT (2 * m) + 2 * chebUprev (2 * m) := rfl
  rw [hstep, chebUprev_double m, prod_tu_t3u]
  have h2m := chebT_double_add_one m
  have hpell := cheb_pell_identity m
  omega

private theorem odd_cross_alg (k d s : Nat) :
    3 * k * (d * s) * (2 * d) = k * s * (2 * (3 * (d * d))) := by
  calc 3 * k * (d * s) * (2 * d)
      = (3 * k) * ((d * s) * (2 * d)) := Nat.mul_assoc _ _ _
    _ = (3 * k) * (s * (2 * (d * d))) := by
          congr 1
          calc (d * s) * (2 * d) = (s * d) * (2 * d) := by rw [Nat.mul_comm d s]
            _ = s * (d * (2 * d)) := Nat.mul_assoc s d (2 * d)
            _ = s * (2 * (d * d)) := by
                  congr 1
                  rw [← Nat.mul_assoc d 2 d, Nat.mul_comm d 2, Nat.mul_assoc 2 d d]
    _ = (k * 3) * (s * (2 * (d * d))) := by rw [Nat.mul_comm 3 k]
    _ = k * (3 * (s * (2 * (d * d)))) := Nat.mul_assoc k 3 _
    _ = k * (s * (3 * (2 * (d * d)))) := by
          congr 1
          rw [← Nat.mul_assoc 3 s _, Nat.mul_comm 3 s, Nat.mul_assoc s 3 _]
    _ = (k * s) * (3 * (2 * (d * d))) := (Nat.mul_assoc k s _).symm
    _ = (k * s) * (2 * (3 * (d * d))) := by
          congr 1
          rw [← Nat.mul_assoc 3 2 _, Nat.mul_comm 3 2, Nat.mul_assoc 2 3 _]

/-- Universal Odd Parity-Factored Reduction (cross-multiplied):
    (3 * (2m+1) * U_{2m}(2)) / (2 * (T_{2m+1}(2) + 1)) =
    ((2m+1) * (U_m(2) + U_{m-1}(2))) / (2 * (U_m(2) - U_{m-1}(2))). -/
theorem mobius_odd_parity_reduction (m : Nat) :
    3 * (2 * m + 1) * chebUprev (2 * m + 1) * (2 * (chebUprev (m + 1) - chebUprev m)) =
    (2 * m + 1) * (chebUprev (m + 1) + chebUprev m) * (2 * (chebT (2 * m + 1) + 1)) := by
  rw [chebUprev_odd_factor m, chebT_odd_add_one m]
  exact odd_cross_alg (2 * m + 1) (chebUprev (m + 1) - chebUprev m) (chebUprev (m + 1) + chebUprev m)

/-- Concrete witness for the n = 9 (m = 4) denominator collapse:
    U_4(2) - U_3(2) = 209 - 56 = 153 = 9 * 17, so 9 cancels with n = 9 leaving 2 * 17 = 34. -/
theorem mobius_n9_collapse_witness :
    chebUprev 5 = 209 ∧ chebUprev 4 = 56 ∧ (209 - 56 = 9 * 17) ∧ (2 * 17 = 34) := by
  decide

#print axioms cheb_add_both
#print axioms mobius_even_parity_reduction
#print axioms mobius_odd_parity_reduction
#print axioms mobius_n9_collapse_witness

end MobiusKemenyParityReduction
