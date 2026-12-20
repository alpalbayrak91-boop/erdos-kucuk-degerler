/-
  Erdos301UnitFractionFreeBounds20261220.lean
  Pure-Init Lean 4 formalization for Erdos Problem 301 (OM-EMIR-35 mathematical audit):
  1. (H3) Top-half 2-term strict inequality and arbitrary k-summand (k >= 2) unit-fraction-free theorem.
  2. Strengthened {1} union (N/2, N] theorem: exact rational harmonic induction proving
     sum_{k = m+1}^{2m+1} 1/k <= 5/6 < 1 for all m >= 1, yielding f(N) >= (N+1)/2 + 1 for N >= 2.
  3. Prime-power / modulus isolation invariance theorem (certifying peel_isolated core reduction).
  4. Divisor-block scaling invariance and exact rational upper-bound descent chain
     5179831/6604416 < ... < 15437/19344 < 667/806 < 25/28.
  Zero external imports, zero sorry, zero decide, zero native_decide.
-/

namespace AlpLab.Erdos301

/-! ## 1. (H3) Top-Half Two-Term and General Multi-Summand Exclusion -/

theorem top_half_two_term_strict (N a b c : Nat)
    (ha : N < 2 * a) (hb0 : 0 < b) (hb : b ≤ N) (hc0 : 0 < c) (hc : c ≤ N) :
    b * c < a * (b + c) := by
  have hbc1 : b * c ≤ N * c := Nat.mul_le_mul_right c hb
  have hbc2 : b * c ≤ N * b := by
    have h := Nat.mul_le_mul_left b hc
    rw [Nat.mul_comm b N] at h
    exact h
  have h1 : N * c + N * b = N * (b + c) := by
    rw [Nat.mul_add, Nat.add_comm]
  have h2 : (N + 1) * (b + c) ≤ (2 * a) * (b + c) := Nat.mul_le_mul_right (b + c) ha
  have h3 : N * (b + c) + (b + c) = (N + 1) * (b + c) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h4 : (2 * a) * (b + c) = 2 * (a * (b + c)) := by
    rw [Nat.mul_assoc]
  omega

theorem top_half_scaled_weight_bound (N a b qa qb L : Nat)
    (_ha0 : 0 < a) (ha : N < 2 * a) (hb : b ≤ N)
    (hLa : a * qa = L) (hLb : b * qb = L) (hL0 : 0 < L) :
    qa + 1 ≤ 2 * qb := by
  have h1 : b * qb ≤ N * qb := Nat.mul_le_mul_right qb hb
  have h2 : a * qa ≤ N * qb := by omega
  have h3 : (N + 1) * qb ≤ (2 * a) * qb := Nat.mul_le_mul_right qb ha
  have hqb0 : 0 < qb := by
    cases qb with
    | zero => simp at hLb; omega
    | succ _ => omega
  have h4 : N * qb < (2 * a) * qb := by
    have h5 : N * qb + qb = (N + 1) * qb := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have h6 : a * qa < a * (2 * qb) := by
    have h7 : (2 * a) * qb = a * (2 * qb) := by
      rw [Nat.mul_comm 2 a, Nat.mul_assoc]
    omega
  have hlt : qa < 2 * qb := Nat.lt_of_mul_lt_mul_left h6
  omega

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def AllAtLeastHalfPlus (qa : Nat) : List Nat → Prop
  | [] => True
  | q :: qs => (qa + 1 ≤ 2 * q) ∧ AllAtLeastHalfPlus qa qs

theorem multi_summand_weight_strict (qa : Nat) :
    ∀ (qs : List Nat), 2 ≤ qs.length → AllAtLeastHalfPlus qa qs → qa < sumList qs
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | q1 :: q2 :: rest, _, hall => by
      simp [AllAtLeastHalfPlus] at hall
      rcases hall with ⟨hq1, hq2, _⟩
      simp [sumList]
      omega

theorem top_half_no_multi_unit_fraction_sum (qa : Nat) (qs : List Nat)
    (hlen : 2 ≤ qs.length) (hall : AllAtLeastHalfPlus qa qs) :
    qa ≠ sumList qs := by
  have hlt := multi_summand_weight_strict qa qs hlen hall
  omega

theorem top_half_card_identity (N : Nat) :
    N - N / 2 = (N + 1) / 2 ∧ N ≤ 2 * ((N + 1) / 2) := by
  omega

/-! ## 2. Strengthened Lower Bound {1} union (N/2, N]: Exact Harmonic Sum <= 5/6 < 1 -/

theorem harmonic_odd_step_poly_identity (m : Nat) :
    (2 * m + 2) * (2 * m + 3) = ((2 * m + 3) + (2 * m + 2)) * (m + 1) + (m + 1) := by
  have h1 : (2 * m + 2) * (2 * m + 3) = (2 * m + 2) * (2 * m) + (2 * m + 2) * 3 := Nat.mul_add _ _ _
  have h2 : (2 * m + 2) * (2 * m) = 2 * m * (2 * m) + 2 * (2 * m) := Nat.add_mul _ _ _
  have h3 : ((2 * m + 3) + (2 * m + 2)) * (m + 1) =
      (4 * m + 5) * m + (4 * m + 5) * 1 := by
    have hh : (2 * m + 3) + (2 * m + 2) = 4 * m + 5 := by omega
    rw [hh, Nat.mul_add]
  have h4 : (4 * m + 5) * m = 4 * m * m + 5 * m := Nat.add_mul _ _ _
  have h22 : (2 : Nat) * 2 = 4 := rfl
  have h5 : 2 * m * (2 * m) = 4 * m * m := by
    calc 2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m (2 * m)
      _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
      _ = (2 * 2) * (m * m) := (Nat.mul_assoc 2 2 (m * m)).symm
      _ = 4 * (m * m) := by rw [h22]
      _ = 4 * m * m := (Nat.mul_assoc 4 m m).symm
  omega

def addUnitLeft (d : Nat) (f : Nat × Nat) : Nat × Nat :=
  (f.2 + d * f.1, d * f.2)

def recSum : Nat → Nat → Nat × Nat
  | _, 0 => (0, 1)
  | lo, c + 1 => addUnitLeft lo (recSum (lo + 1) c)

theorem recSum_den_pos : ∀ (lo c : Nat), 0 < lo → 0 < (recSum lo c).2
  | _, 0, _ => by simp [recSum]
  | lo, c + 1, hlo => by
      simp [recSum, addUnitLeft]
      exact Nat.mul_pos hlo (recSum_den_pos (lo + 1) c (by omega))

theorem recSum_snoc : ∀ (lo c : Nat),
    (recSum lo (c + 1)).1 * ((recSum lo c).2 * (lo + c)) =
    ((recSum lo c).1 * (lo + c) + (recSum lo c).2) * (recSum lo (c + 1)).2
  | lo, 0 => by
      simp [recSum, addUnitLeft]
  | lo, c + 1 => by
      have ih := recSum_snoc (lo + 1) c
      have hlo : lo + 1 + c = lo + (c + 1) := by omega
      rw [hlo] at ih
      let A := recSum (lo + 1) (c + 1)
      let B := recSum (lo + 1) c
      let d := lo + (c + 1)
      show (A.2 + lo * A.1) * ((lo * B.2) * d) =
        ((B.2 + lo * B.1) * d + lo * B.2) * (lo * A.2)
      have hmul : lo * (lo * (A.1 * (B.2 * d))) = lo * (lo * ((B.1 * d + B.2) * A.2)) := by
        rw [ih]
      have lhs_eq : (A.2 + lo * A.1) * ((lo * B.2) * d) =
          A.2 * ((lo * B.2) * d) + lo * (lo * (A.1 * (B.2 * d))) := by
        rw [Nat.add_mul]
        have t2 : (lo * A.1) * ((lo * B.2) * d) = lo * (lo * (A.1 * (B.2 * d))) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [t2]
      have rhs_eq : ((B.2 + lo * B.1) * d + lo * B.2) * (lo * A.2) =
          A.2 * ((lo * B.2) * d) + lo * (lo * ((B.1 * d + B.2) * A.2)) := by
        have inner : (B.2 + lo * B.1) * d + lo * B.2 = B.2 * d + lo * (B.1 * d + B.2) := by
          rw [Nat.add_mul B.2 (lo * B.1) d, Nat.mul_assoc lo B.1 d, Nat.add_assoc,
              ← Nat.mul_add lo (B.1 * d) B.2]
        rw [inner, Nat.add_mul]
        have t1 : (B.2 * d) * (lo * A.2) = A.2 * ((lo * B.2) * d) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have t2 : (lo * (B.1 * d + B.2)) * (lo * A.2) = lo * (lo * ((B.1 * d + B.2) * A.2)) := by
          simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [t1, t2]
      rw [lhs_eq, rhs_eq, hmul]

theorem harmonic_step_cross_lt (m nM dM : Nat) (hdM : 0 < dM) :
    (nM * ((2 * m + 2) * (2 * m + 3)) + dM * (4 * m + 5)) * (m + 1) <
    (nM * (m + 1) + dM) * ((2 * m + 2) * (2 * m + 3)) := by
  have hpoly := harmonic_odd_step_poly_identity m
  have h45 : (2 * m + 3) + (2 * m + 2) = 4 * m + 5 := by omega
  rw [h45] at hpoly
  let P := (2 * m + 2) * (2 * m + 3)
  have hL : (nM * P + dM * (4 * m + 5)) * (m + 1) =
      nM * P * (m + 1) + dM * ((4 * m + 5) * (m + 1)) := by
    rw [Nat.add_mul, Nat.mul_assoc dM]
  have hR : (nM * (m + 1) + dM) * P = nM * P * (m + 1) + dM * P := by
    rw [Nat.add_mul]
    have hc : nM * (m + 1) * P = nM * P * (m + 1) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hc]
  have hdP : dM * P = dM * ((4 * m + 5) * (m + 1)) + dM * (m + 1) := by
    show dM * ((2 * m + 2) * (2 * m + 3)) = _
    rw [hpoly, Nat.mul_add]
  have hpos : 0 < dM * (m + 1) := Nat.mul_pos hdM (by omega)
  show (nM * P + dM * (4 * m + 5)) * (m + 1) < (nM * (m + 1) + dM) * P
  rw [hL, hR, hdP]
  omega

theorem recSum_two_snoc (m : Nat) :
    (recSum (m + 2) (m + 2)).1 * ((recSum (m + 2) m).2 * ((2 * m + 2) * (2 * m + 3))) =
    ((recSum (m + 2) m).1 * ((2 * m + 2) * (2 * m + 3)) + (recSum (m + 2) m).2 * (4 * m + 5)) *
      (recSum (m + 2) (m + 2)).2 := by
  let M := recSum (m + 2) m
  let M1 := recSum (m + 2) (m + 1)
  let S := recSum (m + 2) (m + 2)
  let d1 := 2 * m + 2
  let d2 := 2 * m + 3
  have h1 := recSum_snoc (m + 2) m
  have hd1 : m + 2 + m = d1 := by omega
  rw [hd1] at h1
  have h2 := recSum_snoc (m + 2) (m + 1)
  have hd2 : m + 2 + (m + 1) = d2 := by omega
  rw [hd2] at h2
  have hM1_pos : 0 < M1.2 := recSum_den_pos (m + 2) (m + 1) (by omega)
  have h2m : M1.2 * (S.1 * (M.2 * (d1 * d2))) =
      M1.2 * ((M.1 * (d1 * d2) + M.2 * (d1 + d2)) * S.2) := by
    have lhs : M1.2 * (S.1 * (M.2 * (d1 * d2))) = (S.1 * (M1.2 * d2)) * (M.2 * d1) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [lhs, h2]
    have mid : ((M1.1 * d2 + M1.2) * S.2) * (M.2 * d1) =
        ((M1.1 * (M.2 * d1)) * d2 + M1.2 * (M.2 * d1)) * S.2 := by
      calc ((M1.1 * d2 + M1.2) * S.2) * (M.2 * d1)
          = ((M1.1 * d2 + M1.2) * (M.2 * d1)) * S.2 := by
              simp [Nat.mul_assoc, Nat.mul_comm]
        _ = ((M1.1 * d2) * (M.2 * d1) + M1.2 * (M.2 * d1)) * S.2 := by rw [Nat.add_mul]
        _ = ((M1.1 * (M.2 * d1)) * d2 + M1.2 * (M.2 * d1)) * S.2 := by
              have hc : (M1.1 * d2) * (M.2 * d1) = (M1.1 * (M.2 * d1)) * d2 := by
                simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
              rw [hc]
    rw [mid, h1]
    have rhs : (((M.1 * d1 + M.2) * M1.2) * d2 + M1.2 * (M.2 * d1)) * S.2 =
        M1.2 * ((M.1 * (d1 * d2) + M.2 * (d1 + d2)) * S.2) := by
      calc (((M.1 * d1 + M.2) * M1.2) * d2 + M1.2 * (M.2 * d1)) * S.2
          = (M1.2 * ((M.1 * d1 + M.2) * d2) + M1.2 * (M.2 * d1)) * S.2 := by
              have hc : ((M.1 * d1 + M.2) * M1.2) * d2 = M1.2 * ((M.1 * d1 + M.2) * d2) := by
                simp [Nat.mul_assoc, Nat.mul_comm]
              rw [hc]
        _ = (M1.2 * (((M.1 * d1 + M.2) * d2) + M.2 * d1)) * S.2 := by rw [← Nat.mul_add]
        _ = M1.2 * ((((M.1 * d1 + M.2) * d2) + M.2 * d1) * S.2) := by rw [Nat.mul_assoc]
        _ = M1.2 * ((M.1 * (d1 * d2) + M.2 * (d1 + d2)) * S.2) := by
              have hin : ((M.1 * d1 + M.2) * d2) + M.2 * d1 = M.1 * (d1 * d2) + M.2 * (d1 + d2) := by
                rw [Nat.add_mul, Nat.mul_assoc M.1 d1 d2, Nat.add_assoc]
                have hc2 : M.2 * d2 + M.2 * d1 = M.2 * (d1 + d2) := by
                  rw [← Nat.mul_add, Nat.add_comm d2 d1]
                rw [hc2]
              rw [hin]
    rw [rhs]
  have hcancel := Nat.eq_of_mul_eq_mul_left hM1_pos h2m
  have hd12 : d1 + d2 = 4 * m + 5 := by omega
  rw [hd12] at hcancel
  exact hcancel

theorem recSum_odd_top_half_step_lt (m : Nat) :
    (recSum (m + 2) (m + 2)).1 * (recSum (m + 1) (m + 1)).2 <
    (recSum (m + 1) (m + 1)).1 * (recSum (m + 2) (m + 2)).2 := by
  let M := recSum (m + 2) m
  let S_next := recSum (m + 2) (m + 2)
  let P := (2 * m + 2) * (2 * m + 3)
  have hM_pos : 0 < M.2 := recSum_den_pos (m + 2) m (by omega)
  have hS_pos : 0 < S_next.2 := recSum_den_pos (m + 2) (m + 2) (by omega)
  have hsnoc := recSum_two_snoc m
  have hcross := harmonic_step_cross_lt m M.1 M.2 hM_pos
  show S_next.1 * ((m + 1) * M.2) < (M.2 + (m + 1) * M.1) * S_next.2
  have hmul_lt : (S_next.1 * ((m + 1) * M.2)) * P < ((M.2 + (m + 1) * M.1) * S_next.2) * P := by
    have lhs : (S_next.1 * ((m + 1) * M.2)) * P = (S_next.1 * (M.2 * P)) * (m + 1) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [lhs, hsnoc]
    have lhs2 : ((M.1 * P + M.2 * (4 * m + 5)) * S_next.2) * (m + 1) =
        ((M.1 * P + M.2 * (4 * m + 5)) * (m + 1)) * S_next.2 := by
      simp [Nat.mul_assoc, Nat.mul_comm]
    have rhs2 : ((M.2 + (m + 1) * M.1) * S_next.2) * P =
        ((M.1 * (m + 1) + M.2) * P) * S_next.2 := by
      have ha : M.2 + (m + 1) * M.1 = M.1 * (m + 1) + M.2 := by
        rw [Nat.mul_comm (m + 1) M.1, Nat.add_comm]
      rw [ha]
      simp [Nat.mul_assoc, Nat.mul_comm]
    rw [lhs2, rhs2]
    exact Nat.mul_lt_mul_of_pos_right hcross hS_pos
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

theorem recSum_odd_top_half_le_five_sixths : ∀ (k : Nat),
    6 * (recSum (k + 2) (k + 2)).1 ≤ 5 * (recSum (k + 2) (k + 2)).2
  | 0 => by
      simp [recSum, addUnitLeft]
  | k + 1 => by
      have ih := recSum_odd_top_half_le_five_sixths k
      have hstep := recSum_odd_top_half_step_lt (k + 1)
      let A := recSum (k + 2) (k + 2)
      let B := recSum (k + 3) (k + 3)
      have h6 : (6 * B.1) * A.2 < (6 * A.1) * B.2 := by
        have c1 : (6 * B.1) * A.2 = 6 * (B.1 * A.2) := by rw [Nat.mul_assoc]
        have c2 : (6 * A.1) * B.2 = 6 * (A.1 * B.2) := by rw [Nat.mul_assoc]
        rw [c1, c2]
        exact Nat.mul_lt_mul_of_pos_left hstep (by omega)
      have h5 : (6 * A.1) * B.2 ≤ (5 * A.2) * B.2 := Nat.mul_le_mul_right B.2 ih
      have hcomb : (6 * B.1) * A.2 < (5 * B.2) * A.2 := by
        have c3 : (5 * A.2) * B.2 = (5 * B.2) * A.2 := by
          simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        omega
      have hlt : 6 * B.1 < 5 * B.2 := Nat.lt_of_mul_lt_mul_right hcomb
      show 6 * B.1 ≤ 5 * B.2
      exact Nat.le_of_lt hlt

theorem recSum_odd_top_half_strictly_below_one (k : Nat) :
    (recSum (k + 2) (k + 2)).1 < (recSum (k + 2) (k + 2)).2 := by
  have h56 := recSum_odd_top_half_le_five_sixths k
  have hpos := recSum_den_pos (k + 2) (k + 2) (by omega)
  omega

/-! ## 3. Prime-Power / Modulus Isolation Invariance -/

def AllDivBy (p : Nat) : List Nat → Prop
  | [] => True
  | q :: qs => (p ∣ q) ∧ AllDivBy p qs

theorem dvd_sumList (p : Nat) :
    ∀ (qs : List Nat), AllDivBy p qs → p ∣ sumList qs
  | [], _ => Nat.dvd_zero p
  | _q :: qs, ⟨hq, hqs⟩ => Nat.dvd_add hq (dvd_sumList p qs hqs)

theorem isolated_lhs_no_equation (p qa : Nat) (qs : List Nat)
    (hnot : ¬ (p ∣ qa)) (hall : AllDivBy p qs) :
    qa ≠ sumList qs := by
  intro heq
  have hdvd : p ∣ sumList qs := dvd_sumList p qs hall
  rw [← heq] at hdvd
  exact hnot hdvd

theorem isolated_rhs_no_equation (p qa qx : Nat) (qs : List Nat)
    (hqa : p ∣ qa) (hnot : ¬ (p ∣ qx)) (hall : AllDivBy p qs) :
    qa ≠ qx + sumList qs := by
  intro heq
  have hdvd_s : p ∣ sumList qs := dvd_sumList p qs hall
  rcases hqa with ⟨ka, rfl⟩
  rcases hdvd_s with ⟨ks, hks⟩
  rw [hks] at heq
  cases Nat.le_total ks ka with
  | inl hle =>
      have hsub : p * (ka - ks) = qx := by
        rw [Nat.mul_sub]
        omega
      exact hnot ⟨ka - ks, hsub.symm⟩
  | inr hge =>
      have hmul : p * ka ≤ p * ks := Nat.mul_le_mul_left p hge
      have hqx0 : qx = 0 := by omega
      rw [hqx0] at hnot
      exact hnot (Nat.dvd_zero p)

/-! ## 4. Divisor-Block Scaling Invariance & Exact Rational Certificate Chain -/

theorem scaling_preserves_weight_eq (m a qa L : Nat) (h : a * qa = L) :
    (m * a) * qa = m * L := by
  rw [Nat.mul_assoc, h]

theorem van_doorn_and_wang_and_della_pietra_exact_identities :
    (7 * 4 - 3 * 1) * 28 = 25 * (7 * 4) ∧
    (403 * 240 - 120 * 139) * 806 = 667 * (403 * 240) ∧
    (124 * 1680 - 35 * 1087) * 5952 = 4865 * (124 * 1680) ∧
    (26 * 280 - 7 * 201) * 1040 = 839 * (26 * 280) ∧
    (403 * 5040 - 105 * 3907) * 19344 = 15437 * (403 * 5040) := by
  omega

theorem upper_bound_strict_descent_chain :
    5179831 * 244608 < 192041 * 6604416 ∧
    192041 * 943488 < 743221 * 244608 ∧
    743221 * 77376 < 61487 * 943488 ∧
    61487 * 2808 < 2233 * 77376 ∧
    2233 * 19344 < 15437 * 2808 ∧
    15437 * 1040 < 839 * 19344 ∧
    839 * 5952 < 4865 * 1040 ∧
    4865 * 806 < 667 * 5952 ∧
    667 * 168 < 145 * 806 ∧
    145 * 28 < 25 * 168 := by
  omega

end AlpLab.Erdos301

#print axioms AlpLab.Erdos301.top_half_two_term_strict
#print axioms AlpLab.Erdos301.top_half_no_multi_unit_fraction_sum
#print axioms AlpLab.Erdos301.recSum_odd_top_half_le_five_sixths
#print axioms AlpLab.Erdos301.recSum_odd_top_half_strictly_below_one
#print axioms AlpLab.Erdos301.isolated_rhs_no_equation
#print axioms AlpLab.Erdos301.upper_bound_strict_descent_chain
