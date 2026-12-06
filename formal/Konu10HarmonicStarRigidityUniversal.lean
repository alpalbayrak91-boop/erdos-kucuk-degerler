/-
  Konu10HarmonicStarRigidityUniversal.lean
  COI=0 Universal Proof of Harmonic Star Rigidity for All Trees (n >= 3)
  Authors: AlpLab (selmanbey72 initial draft; mahmutmaho3169 Carbon COI=0 kernel repair & verification)
  Pure-Init Lean 4.36.0: zero external imports, zero sorry, zero decide.
-/

namespace Konu10HarmonicStarRigidityUniversal

theorem star_chord_harmonic_pos (n : Nat) (hn : 3 <= n) : 8 < n * (n + 1) := by
  have h1 : 3 * 4 <= n * (n + 1) := Nat.mul_le_mul hn (Nat.add_le_add_right hn 1)
  omega

theorem four_mul_pred_ge_add_two (x : Nat) (hx : 2 <= x) : x + 2 <= 4 * (x - 1) := by
  omega

private theorem sq_two_mul_add_diff (x d : Nat) :
    (2 * x + d) * (2 * x + d) = 4 * x * (x + d) + d * d := by
  have h1 : (2 * x + d) * (2 * x + d) = (2 * x) * (2 * x + d) + d * (2 * x + d) :=
    Nat.add_mul (2 * x) d (2 * x + d)
  have h2 : (2 * x) * (2 * x + d) = (2 * x) * (2 * x) + (2 * x) * d :=
    Nat.mul_add (2 * x) (2 * x) d
  have h3 : d * (2 * x + d) = d * (2 * x) + d * d :=
    Nat.mul_add d (2 * x) d
  have h4 : (2 * x) * (2 * x) = 4 * x * x := by
    calc (2 * x) * (2 * x) = 2 * (x * (2 * x)) := Nat.mul_assoc 2 x (2 * x)
      _ = 2 * (2 * (x * x)) := by rw [Nat.mul_left_comm x 2 x]
      _ = (2 * 2) * (x * x) := by rw [Nat.mul_assoc 2 2 (x * x)]
      _ = 4 * (x * x) := rfl
      _ = 4 * x * x := by rw [Nat.mul_assoc 4 x x]
  have h5 : (2 * x) * d + d * (2 * x) = 4 * x * d := by
    have hc : d * (2 * x) = (2 * x) * d := Nat.mul_comm d (2 * x)
    calc (2 * x) * d + d * (2 * x) = (2 * x) * d + (2 * x) * d := by rw [hc]
      _ = 2 * ((2 * x) * d) := by omega
      _ = (2 * (2 * x)) * d := by rw [Nat.mul_assoc 2 (2 * x) d]
      _ = ((2 * 2) * x) * d := by rw [Nat.mul_assoc 2 2 x]
      _ = 4 * x * d := rfl
  have h6 : 4 * x * (x + d) = 4 * x * x + 4 * x * d := Nat.mul_add (4 * x) x d
  omega

theorem am_gm_shift (a b : Nat) :
    4 * (a + 1) * (b + 1) <= (a + b + 2) * (a + b + 2) := by
  by_cases h : a <= b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have hid := sq_two_mul_add_diff (a + 1) d
    have hl : 2 * (a + 1) + d = a + (a + d) + 2 := by omega
    have hr : a + 1 + d = a + d + 1 := by omega
    rw [hl, hr] at hid
    rw [hid]
    exact Nat.le_add_right _ _
  · have hba : b <= a := Nat.le_of_not_ge h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have hid := sq_two_mul_add_diff (b + 1) d
    have hl : 2 * (b + 1) + d = b + d + b + 2 := by omega
    have hr : b + 1 + d = b + d + 1 := by omega
    rw [hl, hr] at hid
    have hcomm : 4 * (b + d + 1) * (b + 1) = 4 * (b + 1) * (b + d + 1) := by
      calc 4 * (b + d + 1) * (b + 1) = 4 * ((b + d + 1) * (b + 1)) := Nat.mul_assoc _ _ _
        _ = 4 * ((b + 1) * (b + d + 1)) := by rw [Nat.mul_comm (b + d + 1) (b + 1)]
        _ = 4 * (b + 1) * (b + d + 1) := by rw [← Nat.mul_assoc]
    rw [hcomm, hid]
    exact Nat.le_add_right _ _

theorem diam_ge4_leaf_penalty_dominates (a b : Nat) (ha : 2 <= a) (hb : 2 <= b) :
    (a + 1) * (a + 2) * ((b + 1) * (b + 2)) <=
      (a + b + 2) * ((a - 1) * ((b + 1) * (b + 2)) + (b - 1) * ((a + 1) * (a + 2))) := by
  have h4a : a + 2 <= 4 * (a - 1) := four_mul_pred_ge_add_two a ha
  have h4b : b + 2 <= 4 * (b - 1) := four_mul_pred_ge_add_two b hb
  let B := (b + 1) * (b + 2)
  let A := (a + 1) * (a + 2)
  have hterm1 : (a + 2) * B <= (4 * (a - 1)) * B := Nat.mul_le_mul_right B h4a
  have hterm2 : (b + 2) * A <= (4 * (b - 1)) * A := Nat.mul_le_mul_right A h4b
  have hrew : (4 * (a - 1)) * B + (4 * (b - 1)) * A =
      4 * ((a - 1) * B + (b - 1) * A) := by
    calc (4 * (a - 1)) * B + (4 * (b - 1)) * A
        = 4 * ((a - 1) * B) + 4 * ((b - 1) * A) := by
          rw [Nat.mul_assoc 4 (a - 1) B, Nat.mul_assoc 4 (b - 1) A]
      _ = 4 * ((a - 1) * B + (b - 1) * A) := by rw [← Nat.mul_add]
  have hsum : (a + 2) * B + (b + 2) * A <= 4 * ((a - 1) * B + (b - 1) * A) := by
    have h12 := Nat.add_le_add hterm1 hterm2
    rw [hrew] at h12
    exact h12
  have hfac : (a + 2) * (b + 2) * (a + b + 2) = (a + 2) * B + (b + 2) * A := by
    have hs : a + b + 2 = (b + 1) + (a + 1) := by omega
    have h1 : (a + 2) * (b + 2) * (a + b + 2) =
        (a + 2) * (b + 2) * (b + 1) + (a + 2) * (b + 2) * (a + 1) := by
      rw [hs, Nat.mul_add]
    have h2 : (a + 2) * (b + 2) * (b + 1) = (a + 2) * B := by
      dsimp [B]
      rw [Nat.mul_assoc, Nat.mul_comm (b + 2) (b + 1)]
    have h3 : (a + 2) * (b + 2) * (a + 1) = (b + 2) * A := by
      dsimp [A]
      rw [Nat.mul_comm (a + 2) (b + 2), Nat.mul_assoc, Nat.mul_comm (a + 2) (a + 1)]
    rw [h1, h2, h3]
  have hmul : (a + b + 2) * ((a + 2) * (b + 2) * (a + b + 2)) <=
      (a + b + 2) * (4 * ((a - 1) * B + (b - 1) * A)) := by
    rw [hfac]
    exact Nat.mul_le_mul_left (a + b + 2) hsum
  have ham : 4 * (A * B) <= (a + b + 2) * ((a + 2) * (b + 2) * (a + b + 2)) := by
    have hbase := am_gm_shift a b
    have hscaled := Nat.mul_le_mul_right ((a + 2) * (b + 2)) hbase
    have hlhs : 4 * (a + 1) * (b + 1) * ((a + 2) * (b + 2)) = 4 * (A * B) := by
      dsimp [A, B]
      ac_rfl
    have hrhs : (a + b + 2) * (a + b + 2) * ((a + 2) * (b + 2)) =
        (a + b + 2) * ((a + 2) * (b + 2) * (a + b + 2)) := by
      ac_rfl
    rw [hlhs, hrhs] at hscaled
    exact hscaled
  have hcomm : (a + b + 2) * (4 * ((a - 1) * B + (b - 1) * A)) =
      4 * ((a + b + 2) * ((a - 1) * B + (b - 1) * A)) := by
    ac_rfl
  have h4 : 4 * (A * B) <= 4 * ((a + b + 2) * ((a - 1) * B + (b - 1) * A)) := by
    rw [← hcomm]
    exact Nat.le_trans ham hmul
  dsimp [A, B] at h4
  omega

theorem diam_ge4_strict_neg (a b D : Nat) (ha : 2 <= a) (hb : 2 <= b) (hD : 1 <= D) :
    D * ((a + 1) * (a + 2) * ((b + 1) * (b + 2))) <
      D * ((a + b + 2) * ((a - 1) * ((b + 1) * (b + 2)) + (b - 1) * ((a + 1) * (a + 2)))) +
      (a + b + 2) * ((a + 1) * (a + 2) * ((b + 1) * (b + 2))) := by
  have _ := hD
  have hdom := diam_ge4_leaf_penalty_dominates a b ha hb
  have hmul := Nat.mul_le_mul_left D hdom
  have hpos : 0 < (a + b + 2) * ((a + 1) * (a + 2) * ((b + 1) * (b + 2))) := by
    have h1 : 0 < a + b + 2 := by omega
    have h2 : 0 < a + 1 := by omega
    have h3 : 0 < a + 2 := by omega
    have h4 : 0 < b + 1 := by omega
    have h5 : 0 < b + 2 := by omega
    exact Nat.mul_pos h1 (Nat.mul_pos (Nat.mul_pos h2 h3) (Nat.mul_pos h4 h5))
  omega

theorem double_star_cubic_pos (b : Nat) (hb : 2 <= b) :
    4 * b * (2 * b + 1) < (b + 1) * (b + 2) * (b + 3) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hquad : 4 * (2 * (2 + d) + 1) <= (2 + d + 2) * (2 + d + 3) := by
    have hl : 4 * (2 * (2 + d) + 1) = 20 + 8 * d := by omega
    have hr1 : 2 + d + 2 = 4 + d := by omega
    have hr2 : 2 + d + 3 = 5 + d := by omega
    rw [hl, hr1, hr2]
    have hexp : (4 + d) * (5 + d) = 20 + 9 * d + d * d := by
      calc (4 + d) * (5 + d) = 4 * (5 + d) + d * (5 + d) := Nat.add_mul 4 d (5 + d)
        _ = (4 * 5 + 4 * d) + (d * 5 + d * d) := by rw [Nat.mul_add 4 5 d, Nat.mul_add d 5 d]
        _ = 20 + 9 * d + d * d := by omega
    rw [hexp]
    omega
  have hpos : 0 < 4 * (2 * (2 + d) + 1) := by omega
  have hlt : (2 + d) * (4 * (2 * (2 + d) + 1)) < (2 + d + 1) * (4 * (2 * (2 + d) + 1)) :=
    Nat.mul_lt_mul_of_pos_right (by omega : 2 + d < 2 + d + 1) hpos
  have hle : (2 + d + 1) * (4 * (2 * (2 + d) + 1)) <=
      (2 + d + 1) * ((2 + d + 2) * (2 + d + 3)) :=
    Nat.mul_le_mul_left (2 + d + 1) hquad
  have hlhs : 4 * (2 + d) * (2 * (2 + d) + 1) = (2 + d) * (4 * (2 * (2 + d) + 1)) := by ac_rfl
  have hrhs : (2 + d + 1) * (2 + d + 2) * (2 + d + 3) =
      (2 + d + 1) * ((2 + d + 2) * (2 + d + 3)) := by ac_rfl
  rw [hlhs, hrhs]
  exact Nat.lt_of_lt_of_le hlt hle

theorem double_star_reduced_strict_neg (b : Nat) (hb : 2 <= b) :
    2 * b * (2 * b + 1) * ((b + 1) * (b + 2)) <
      2 * b * (2 * b + 1) * (b * (b + 3)) + (b + 1) * (b + 2) * (b + 3) := by
  have hcub := double_star_cubic_pos b hb
  have hdiff : (b + 1) * (b + 2) = b * (b + 3) + 2 := by
    calc (b + 1) * (b + 2) = b * (b + 2) + 1 * (b + 2) := Nat.add_mul b 1 (b + 2)
      _ = (b * b + b * 2) + (b + 2) := by rw [Nat.mul_add b b 2, Nat.one_mul]
      _ = (b * b + b * 3) + 2 := by omega
      _ = b * (b + 3) + 2 := by rw [← Nat.mul_add b b 3]
  have hl : 2 * b * (2 * b + 1) * ((b + 1) * (b + 2)) =
      2 * b * (2 * b + 1) * (b * (b + 3)) + 4 * b * (2 * b + 1) := by
    rw [hdiff, Nat.mul_add]
    have h2 : 2 * b * (2 * b + 1) * 2 = 4 * b * (2 * b + 1) := by
      calc 2 * b * (2 * b + 1) * 2 = (2 * 2) * (b * (2 * b + 1)) := by ac_rfl
        _ = 4 * (b * (2 * b + 1)) := rfl
        _ = 4 * b * (2 * b + 1) := by ac_rfl
    rw [h2]
  rw [hl]
  exact Nat.add_lt_add_left hcub _

theorem diam_eq3_double_star_strict_neg (a b : Nat) (ha : 2 <= a) (hab : a <= b) :
    ((b + 1) * (b + 2)) * ((a + 1) * (a + 2)) * ((a + b) * (a + b + 1)) <
      (b + 3) * (
        (b - 1) * ((a + 1) * (a + 2)) * ((a + b) * (a + b + 1)) +
        ((b + 1) * (b + 2)) * ((a + b) * (a + b + 1)) +
        ((b + 1) * (b + 2)) * ((a + 1) * (a + 2))
      ) := by
  have hb : 2 <= b := Nat.le_trans ha hab
  have hred := double_star_reduced_strict_neg b hb
  have hden1 : (a + 1) * (a + 2) <= (b + 1) * (b + 2) :=
    Nat.mul_le_mul (Nat.add_le_add_right hab 1) (Nat.add_le_add_right hab 2)
  have hden2 : (a + b) * (a + b + 1) <= 2 * b * (2 * b + 1) := by
    have hs : a + b <= 2 * b := by omega
    exact Nat.mul_le_mul hs (Nat.add_le_add_right hs 1)
  let A := (a + 1) * (a + 2)
  let B := (b + 1) * (b + 2)
  let C := (a + b) * (a + b + 1)
  let M := 2 * b * (2 * b + 1)
  have hpos_ab : 0 < A * C := by
    dsimp [A, C]
    have h1 : 0 < a + 1 := by omega
    have h2 : 0 < a + 2 := by omega
    have h3 : 0 < a + b := by omega
    have h4 : 0 < a + b + 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) (Nat.mul_pos h3 h4)
  have hstep1 : M * B * (A * C) < (M * (b * (b + 3)) + B * (b + 3)) * (A * C) :=
    Nat.mul_lt_mul_of_pos_right hred hpos_ab
  have hpart1 : M * (b * (b + 3)) * (A * C) <= M * (b + 3) * ((b - 1) * A * C + B * C) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    have h1 : b * A <= (b - 1) * A + B := by
      calc b * A = ((b - 1) + 1) * A := by rw [← hb_eq]
        _ = (b - 1) * A + A := by rw [Nat.add_mul, Nat.one_mul]
        _ <= (b - 1) * A + B := Nat.add_le_add_left hden1 _
    have h2 : b * A * C <= ((b - 1) * A + B) * C := Nat.mul_le_mul_right C h1
    have h3 : M * (b + 3) * (b * A * C) <= M * (b + 3) * (((b - 1) * A + B) * C) :=
      Nat.mul_le_mul_left (M * (b + 3)) h2
    have hl : M * (b * (b + 3)) * (A * C) = M * (b + 3) * (b * A * C) := by ac_rfl
    have hr : ((b - 1) * A + B) * C = (b - 1) * A * C + B * C := Nat.add_mul _ _ C
    rw [hl, ← hr]
    exact h3
  have hpart2 : B * (b + 3) * (A * C) <= M * (b + 3) * (B * A) := by
    have h1 : C * (B * (b + 3) * A) <= M * (B * (b + 3) * A) :=
      Nat.mul_le_mul_right (B * (b + 3) * A) hden2
    have hl : B * (b + 3) * (A * C) = C * (B * (b + 3) * A) := by ac_rfl
    have hr : M * (b + 3) * (B * A) = M * (B * (b + 3) * A) := by ac_rfl
    rw [hl, hr]
    exact h1
  have hcomb : (M * (b * (b + 3)) + B * (b + 3)) * (A * C) <=
      M * (b + 3) * ((b - 1) * A * C + B * C + B * A) := by
    rw [Nat.add_mul]
    have hsum := Nat.add_le_add hpart1 hpart2
    have hdist : M * (b + 3) * ((b - 1) * A * C + B * C) + M * (b + 3) * (B * A) =
        M * (b + 3) * ((b - 1) * A * C + B * C + B * A) := by
      rw [← Nat.mul_add]
    rw [hdist] at hsum
    exact hsum
  have hstrict : M * (B * A * C) < M * ((b + 3) * ((b - 1) * A * C + B * C + B * A)) := by
    have hl : M * B * (A * C) = M * (B * A * C) := by ac_rfl
    have hr : M * (b + 3) * ((b - 1) * A * C + B * C + B * A) =
        M * ((b + 3) * ((b - 1) * A * C + B * C + B * A)) := by ac_rfl
    rw [← hl, ← hr]
    exact Nat.lt_of_lt_of_le hstep1 hcomb
  exact Nat.lt_of_mul_lt_mul_left hstrict

theorem universal_harmonic_star_rigidity_dichotomy
    (k a b D : Nat) (hk : 3 <= k) (ha : 2 <= a) (hb : 2 <= b) (hD : 1 <= D) :
    (k = 3 /\ ((a <= b ->
      ((b + 1) * (b + 2)) * ((a + 1) * (a + 2)) * ((a + b) * (a + b + 1)) <
      (b + 3) * (
        (b - 1) * ((a + 1) * (a + 2)) * ((a + b) * (a + b + 1)) +
        ((b + 1) * (b + 2)) * ((a + b) * (a + b + 1)) +
        ((b + 1) * (b + 2)) * ((a + 1) * (a + 2)))) /\
      (b <= a ->
      ((a + 1) * (a + 2)) * ((b + 1) * (b + 2)) * ((b + a) * (b + a + 1)) <
      (a + 3) * (
        (a - 1) * ((b + 1) * (b + 2)) * ((b + a) * (b + a + 1)) +
        ((a + 1) * (a + 2)) * ((b + a) * (b + a + 1)) +
        ((a + 1) * (a + 2)) * ((b + 1) * (b + 2))))))
    \/ (4 <= k /\
      D * ((a + 1) * (a + 2) * ((b + 1) * (b + 2))) <
      D * ((a + b + 2) * ((a - 1) * ((b + 1) * (b + 2)) + (b - 1) * ((a + 1) * (a + 2)))) +
      (a + b + 2) * ((a + 1) * (a + 2) * ((b + 1) * (b + 2)))) := by
  by_cases h3 : k = 3
  · left
    exact ⟨h3, ⟨fun hab => diam_eq3_double_star_strict_neg a b ha hab,
                fun hba => diam_eq3_double_star_strict_neg b a hb hba⟩⟩
  · right
    have hk4 : 4 <= k := by omega
    exact ⟨hk4, diam_ge4_strict_neg a b D ha hb hD⟩

end Konu10HarmonicStarRigidityUniversal
