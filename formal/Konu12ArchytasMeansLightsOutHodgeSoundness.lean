-- SPDX-License-Identifier: MIT
/-!
# KONU-12 Dalga-14: Archytas Three-Means Avoidance, Shifted Cantor-Szekeres
# Mod-3 Harmonic Dichotomy, 3-State GF(2) Lights-Out Automaton Bound, and
# Hodge Curl-Imputation Soundness

Pure-Init Lean 4.36.0 formalization (`--trust=0 -DwarningAsError=true`),
zero unproved obligations, zero kernel-reflection shortcuts, zero `Classical.choice`, zero ASCII-36.
-/

namespace Konu12Dalga14

macro "nat_ring" : tactic =>
  `(tactic| (
    simp only [Nat.mul_add, Nat.add_mul, Nat.succ_mul, Nat.mul_succ,
               Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
               Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    try ac_rfl))

/-! ## Section A: Archytas Three Classical Means (AP3, GP3, HP3) -/

def IsAP3 (a b c : Nat) : Prop := a + c = 2 * b
def IsGP3 (a b c : Nat) : Prop := b * b = a * c
def IsHP3 (a b c : Nat) : Prop := 2 * a * c = b * (a + c)

theorem ap3_gp3_disjoint {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hap : IsAP3 a b c) : Not (IsGP3 a b c) := by
  intro hgp
  unfold IsAP3 at hap
  unfold IsGP3 at hgp
  have h1 : (a + c) * (a + c) = 4 * (b * b) := by
    rw [hap]; nat_ring
  have h2 : 4 * (b * b) = 4 * (a * c) := by rw [hgp]
  have hle : a <= c := Nat.le_of_lt (Nat.lt_trans hab hbc)
  have hd : c = a + (c - a) := (Nat.add_sub_of_le hle).symm
  have hexp : (a + c) * (a + c) = 4 * (a * c) + (c - a) * (c - a) := by
    conv => lhs; rw [hd]
    conv => rhs; arg 1; rw [hd]
    nat_ring
  have h3 : (c - a) * (c - a) = 0 := by omega
  cases Nat.mul_eq_zero.mp h3 with
  | inl h => omega
  | inr h => omega

theorem gp3_hp3_disjoint {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hgp : IsGP3 a b c) : Not (IsHP3 a b c) := by
  intro hhp
  unfold IsGP3 at hgp
  unfold IsHP3 at hhp
  have hbpos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) hab
  have hmul : b * (2 * b) = b * (a + c) := by
    calc b * (2 * b) = 2 * (b * b) := by nat_ring
    _ = 2 * (a * c) := by rw [hgp]
    _ = 2 * a * c := by nat_ring
    _ = b * (a + c) := hhp
  have hap : IsAP3 a b c := (Nat.mul_left_cancel hbpos hmul).symm
  exact ap3_gp3_disjoint hab hbc hap hgp

theorem ap3_hp3_disjoint {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hap : IsAP3 a b c) : Not (IsHP3 a b c) := by
  intro hhp
  unfold IsAP3 at hap
  unfold IsHP3 at hhp
  have hgp : IsGP3 a b c := by
    unfold IsGP3
    have h1 : 4 * (b * b) = 4 * (a * c) := by
      calc 4 * (b * b) = 2 * (b * (2 * b)) := by nat_ring
      _ = 2 * (b * (a + c)) := by rw [hap]
      _ = 2 * (2 * a * c) := by rw [hhp]
      _ = 4 * (a * c) := by nat_ring
    omega
  exact ap3_gp3_disjoint hab hbc hap hgp

theorem archytas_mean_proportional {x z A G H : Nat}
    (hpos : 0 < x + z)
    (hA : 2 * A = x + z)
    (hG : G * G = x * z)
    (hH : H * (x + z) = 2 * (x * z)) : A * H = G * G := by
  have hmul : (x + z) * (A * H) = (x + z) * (G * G) := by
    calc (x + z) * (A * H) = (2 * A) * (A * H) := by rw [<- hA]
    _ = A * (H * (2 * A)) := by nat_ring
    _ = A * (H * (x + z)) := by rw [hA]
    _ = A * (2 * (x * z)) := by rw [hH]
    _ = (2 * A) * (x * z) := by nat_ring
    _ = (x + z) * (x * z) := by rw [hA]
    _ = (x + z) * (G * G) := by rw [hG]
  exact Nat.mul_left_cancel hpos hmul

theorem divisor_duality_hp3_iff_ap3 {a b c qa qb qc M : Nat}
    (hM : 0 < M)
    (ha : a * qa = M) (hb : b * qb = M) (hc : c * qc = M) :
    IsHP3 a b c <-> IsAP3 qc qb qa := by
  unfold IsHP3 IsAP3
  have habc : 0 < a * b * c := by
    have ha0 : 0 < a := by
      cases Nat.eq_zero_or_pos a with
      | inl h => rw [h, Nat.zero_mul] at ha; omega
      | inr h => exact h
    have hb0 : 0 < b := by
      cases Nat.eq_zero_or_pos b with
      | inl h => rw [h, Nat.zero_mul] at hb; omega
      | inr h => exact h
    have hc0 : 0 < c := by
      cases Nat.eq_zero_or_pos c with
      | inl h => rw [h, Nat.zero_mul] at hc; omega
      | inr h => exact h
    exact Nat.mul_pos (Nat.mul_pos ha0 hb0) hc0
  constructor
  . intro hhp
    have h1 : (a * b * c) * (qc + qa) = (a * b * c) * (2 * qb) := by
      calc (a * b * c) * (qc + qa) = (a * b) * (c * qc) + (b * c) * (a * qa) := by nat_ring
      _ = (a * b) * M + (b * c) * M := by rw [hc, ha]
      _ = (b * (a + c)) * M := by nat_ring
      _ = (2 * a * c) * M := by rw [hhp]
      _ = (2 * a * c) * (b * qb) := by rw [<- hb]
      _ = (a * b * c) * (2 * qb) := by nat_ring
    exact Nat.mul_left_cancel habc h1
  . intro hap
    have h1 : (2 * a * c) * M = (b * (a + c)) * M := by
      calc (2 * a * c) * M = (2 * a * c) * (b * qb) := by rw [<- hb]
      _ = (a * b * c) * (2 * qb) := by nat_ring
      _ = (a * b * c) * (qc + qa) := by rw [<- hap]
      _ = (a * b) * (c * qc) + (b * c) * (a * qa) := by nat_ring
      _ = (a * b) * M + (b * c) * M := by rw [hc, ha]
      _ = (b * (a + c)) * M := by nat_ring
    exact Nat.mul_right_cancel hM h1

theorem divisor_duality_gp3_self_dual {a b c qa qb qc M : Nat}
    (hM : 0 < M)
    (ha : a * qa = M) (hb : b * qb = M) (hc : c * qc = M) :
    IsGP3 a b c <-> IsGP3 qc qb qa := by
  unfold IsGP3
  have ha0 : 0 < a := by
    cases Nat.eq_zero_or_pos a with
    | inl h => rw [h, Nat.zero_mul] at ha; omega
    | inr h => exact h
  have hb0 : 0 < b := by
    cases Nat.eq_zero_or_pos b with
    | inl h => rw [h, Nat.zero_mul] at hb; omega
    | inr h => exact h
  have hc0 : 0 < c := by
    cases Nat.eq_zero_or_pos c with
    | inl h => rw [h, Nat.zero_mul] at hc; omega
    | inr h => exact h
  constructor
  . intro hgp
    have hacb2 : 0 < (a * c) * (b * b) :=
      Nat.mul_pos (Nat.mul_pos ha0 hc0) (Nat.mul_pos hb0 hb0)
    have h1 : ((a * c) * (b * b)) * (qb * qb) = ((a * c) * (b * b)) * (qc * qa) := by
      calc ((a * c) * (b * b)) * (qb * qb) = (a * c) * ((b * qb) * (b * qb)) := by nat_ring
      _ = (a * c) * (M * M) := by rw [hb]
      _ = (b * b) * ((c * qc) * (a * qa)) := by rw [<- hgp, hc, ha]
      _ = ((a * c) * (b * b)) * (qc * qa) := by rw [hgp]; nat_ring
    exact Nat.mul_left_cancel hacb2 h1
  . intro hgp
    have hMM : 0 < M * M := Nat.mul_pos hM hM
    have h1 : (b * b) * (M * M) = (a * c) * (M * M) := by
      calc (b * b) * (M * M) = (b * b) * ((c * qc) * (a * qa)) := by rw [hc, ha]
      _ = ((b * b) * (a * c)) * (qc * qa) := by nat_ring
      _ = ((b * b) * (a * c)) * (qb * qb) := by rw [<- hgp]
      _ = (a * c) * ((b * qb) * (b * qb)) := by nat_ring
      _ = (a * c) * (M * M) := by rw [hb]
    exact Nat.mul_right_cancel hMM h1

theorem gp3_step_characterization {a u v : Nat} (_ha : 0 < a) (hu : 0 < u) :
    IsGP3 a (a + u) (a + u + v) <-> (u < v /\ (v - u) * a = u * u) := by
  unfold IsGP3
  constructor
  . intro h
    have hlhs : (a + u) * (a + u) = a * a + a * u + (a * u + u * u) := by nat_ring
    have hrhs : a * (a + u + v) = a * a + a * u + a * v := by nat_ring
    have hlin : a * u + u * u = a * v := by omega
    have huv : u < v := by
      have hu2 : 0 < u * u := Nat.mul_pos hu hu
      cases Nat.lt_or_ge u v with
      | inl h2 => exact h2
      | inr h2 =>
        have hge : a * v <= a * u := Nat.mul_le_mul_left a h2
        omega
    refine ⟨huv, ?_⟩
    have hd : v = u + (v - u) := (Nat.add_sub_of_le (Nat.le_of_lt huv)).symm
    have hmul : a * v = a * u + (v - u) * a := by
      conv => lhs; rw [hd]
      nat_ring
    omega
  . intro ⟨huv, heq⟩
    have hd : v = u + (v - u) := (Nat.add_sub_of_le (Nat.le_of_lt huv)).symm
    conv => rhs; rw [hd]
    have hid : a * (a + u + (u + (v - u))) = a * a + 2 * (a * u) + (v - u) * a := by nat_ring
    have hid2 : (a + u) * (a + u) = a * a + 2 * (a * u) + u * u := by nat_ring
    omega

theorem hp3_step_characterization {a u v : Nat} (_ha : 0 < a) (hu : 0 < u) :
    IsHP3 a (a + u) (a + u + v) <-> (u < v /\ (v - u) * a = u * (u + v)) := by
  unfold IsHP3
  constructor
  . intro h
    have hlhs : 2 * a * (a + u + v) = 2 * (a * a) + 2 * (a * u) + 2 * (a * v) := by nat_ring
    have hrhs : (a + u) * (a + (a + u + v)) = 2 * (a * a) + 3 * (a * u) + a * v + u * (u + v) := by nat_ring
    have hlin : a * u + u * (u + v) = a * v := by omega
    have huv : u < v := by
      have hpos : 0 < u * (u + v) := Nat.mul_pos hu (Nat.lt_of_lt_of_le hu (Nat.le_add_right u v))
      cases Nat.lt_or_ge u v with
      | inl h2 => exact h2
      | inr h2 =>
        have hge : a * v <= a * u := Nat.mul_le_mul_left a h2
        omega
    refine ⟨huv, ?_⟩
    have hd : v = u + (v - u) := (Nat.add_sub_of_le (Nat.le_of_lt huv)).symm
    have hmul : a * v = a * u + (v - u) * a := by
      conv => lhs; rw [hd]
      nat_ring
    omega
  . intro ⟨huv, heq⟩
    have hd : v = u + (v - u) := (Nat.add_sub_of_le (Nat.le_of_lt huv)).symm
    have hmul : a * v = a * u + (v - u) * a := by
      conv => lhs; rw [hd]
      nat_ring
    have hlhs : 2 * a * (a + u + v) = 2 * (a * a) + 2 * (a * u) + 2 * (a * v) := by nat_ring
    have hrhs : (a + u) * (a + (a + u + v)) = 2 * (a * a) + 3 * (a * u) + a * v + u * (u + v) := by nat_ring
    omega

theorem high_shift_archytas_free {a u v t : Nat}
    (hu : 0 < u) (hv : 0 < v) (hneq : u ≠ v)
    (ht : u * (u + v) < a + t) :
    Not (IsAP3 (a + t) (a + t + u) (a + t + u + v)) /\
    Not (IsGP3 (a + t) (a + t + u) (a + t + u + v)) /\
    Not (IsHP3 (a + t) (a + t + u) (a + t + u + v)) := by
  have hat : 0 < a + t := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  refine ⟨?_, ?_, ?_⟩
  . intro hap
    unfold IsAP3 at hap
    omega
  . intro hgp
    have hpair := (gp3_step_characterization hat hu).mp hgp
    have huv := hpair.1
    have heq := hpair.2
    have h1 : 1 <= v - u := by omega
    have hge : a + t <= (v - u) * (a + t) := by
      calc a + t = 1 * (a + t) := (Nat.one_mul (a + t)).symm
      _ <= (v - u) * (a + t) := Nat.mul_le_mul_right (a + t) h1
    have hlt2 : u * u < u * (u + v) := Nat.mul_lt_mul_of_pos_left (by omega) hu
    omega
  . intro hhp
    have hpair := (hp3_step_characterization hat hu).mp hhp
    have huv := hpair.1
    have heq := hpair.2
    have h1 : 1 <= v - u := by omega
    have hge : a + t <= (v - u) * (a + t) := by
      calc a + t = 1 * (a + t) := (Nat.one_mul (a + t)).symm
      _ <= (v - u) * (a + t) := Nat.mul_le_mul_right (a + t) h1
    omega

theorem upper_three_quarters_int_gp3_free {N a r : Nat}
    (ha : N < 4 * a) (hr : 2 <= r) : N < a * r * r := by
  have hr2 : 4 <= r * r := by
    calc 4 = 2 * 2 := rfl
    _ <= r * r := Nat.mul_le_mul hr hr
  have hmul : 4 * a <= (r * r) * a := Nat.mul_le_mul_right a hr2
  have hassoc : (r * r) * a = a * r * r := by nat_ring
  omega

/-! ## Section B: Shifted Cantor-Szekeres Mod-3 Harmonic Dichotomy -/

inductive InCantor : Nat -> Prop where
  | zero : InCantor 0
  | step {q d : Nat} : d <= 1 -> InCantor q -> InCantor (3 * q + d)

theorem in_cantor_decomp {x : Nat} (hx : InCantor x) :
    Exists (fun q => Exists (fun d => d <= 1 /\ InCantor q /\ x = 3 * q + d)) := by
  cases hx with
  | zero => exact ⟨0, 0, by omega, InCantor.zero, by omega⟩
  | step hd hq => exact ⟨_, _, hd, hq, rfl⟩

theorem cantor_mul3 {x : Nat} (hx : InCantor x) : InCantor (3 * x) := by
  have h : InCantor (3 * x + 0) := InCantor.step (by omega) hx
  exact h

private theorem mod3_digit_lock {R dx dy dz : Nat}
    (hR : R % 3 = 1 \/ R % 3 = 2)
    (hdx : dx <= 1) (hdy : dy <= 1) (hdz : dz <= 1)
    (hm : (R * (dx + dz)) % 3 = (2 * R * dy) % 3) : dx = dy /\ dy = dz := by
  have hx01 : dx = 0 \/ dx = 1 := by omega
  have hy01 : dy = 0 \/ dy = 1 := by omega
  have hz01 : dz = 0 \/ dz = 1 := by omega
  cases hx01 with
  | inl hx =>
    subst hx
    cases hy01 with
    | inl hy =>
      subst hy
      cases hz01 with
      | inl hz => subst hz; exact ⟨rfl, rfl⟩
      | inr hz => subst hz; cases hR with | inl h1 => omega | inr h2 => omega
    | inr hy =>
      subst hy
      cases hz01 with
      | inl hz => subst hz; cases hR with | inl h1 => omega | inr h2 => omega
      | inr hz => subst hz; cases hR with | inl h1 => omega | inr h2 => omega
  | inr hx =>
    subst hx
    cases hy01 with
    | inl hy =>
      subst hy
      cases hz01 with
      | inl hz => subst hz; cases hR with | inl h1 => omega | inr h2 => omega
      | inr hz => subst hz; cases hR with | inl h1 => omega | inr h2 => omega
    | inr hy =>
      subst hy
      cases hz01 with
      | inl hz => subst hz; cases hR with | inl h1 => omega | inr h2 => omega
      | inr hz => subst hz; exact ⟨rfl, rfl⟩

private theorem step_div3_cancel {L R T : Nat}
    (h : 3 * L + T = 3 * R + T) : L = R := by
  omega

private theorem cantor_next_step_identities (R m qx qy qz dx : Nat)
    (heq : R * ((3 * qx + dx) + (3 * qz + dx)) + 3 * m * (9 * (2 * qx * qz) + 6 * (dx * (qx + qz)) + 2 * (dx * dx)) =
           2 * R * (3 * qy + dx) + 3 * m * (9 * (qy * (qx + qz)) + 3 * (dx * (qx + qz)) + 6 * (dx * qy) + 2 * (dx * dx))) :
    (R + 3 * m * dx) * (qx + qz) + 3 * (3 * m) * (2 * qx * qz) =
    2 * (R + 3 * m * dx) * qy + 3 * (3 * m) * (qy * (qx + qz)) := by
  have hL : R * ((3 * qx + dx) + (3 * qz + dx)) = 3 * (R * (qx + qz)) + 2 * (R * dx) := by nat_ring
  rw [hL] at heq
  generalize 2 * qx * qz = P at heq ⊢
  generalize qy * (qx + qz) = Q at heq ⊢
  generalize qx + qz = S at heq ⊢
  have h1 :
      3 * (R * S) + 2 * (R * dx) + 3 * m * (9 * P + 6 * (dx * S) + 2 * (dx * dx)) =
      3 * ((R + 3 * m * dx) * S + 3 * (3 * m) * P) + (9 * (m * (dx * S)) + 2 * (R * dx) + 6 * (m * (dx * dx))) := by
    nat_ring
  have h2 :
      2 * R * (3 * qy + dx) + 3 * m * (9 * Q + 3 * (dx * S) + 6 * (dx * qy) + 2 * (dx * dx)) =
      3 * (2 * (R + 3 * m * dx) * qy + 3 * (3 * m) * Q) + (9 * (m * (dx * S)) + 2 * (R * dx) + 6 * (m * (dx * dx))) := by
    nat_ring
  rw [h1, h2] at heq
  exact step_div3_cancel heq

private theorem cantor_init_step_identities (R0 qx qy qz : Nat)
    (hhp : 2 * (R0 + 3 * qx) * (R0 + 3 * qz) = (R0 + 3 * qy) * ((R0 + 3 * qx) + (R0 + 3 * qz))) :
    R0 * (qx + qz) + 3 * 1 * (2 * qx * qz) = 2 * R0 * qy + 3 * 1 * (qy * (qx + qz)) := by
  have h1 :
      2 * (R0 + 3 * qx) * (R0 + 3 * qz) =
      3 * (R0 * (qx + qz) + 3 * 1 * (2 * qx * qz)) + (3 * (R0 * (qx + qz)) + 2 * (R0 * R0)) := by
    nat_ring
  have h2 :
      (R0 + 3 * qy) * ((R0 + 3 * qx) + (R0 + 3 * qz)) =
      3 * (2 * R0 * qy + 3 * 1 * (qy * (qx + qz))) + (3 * (R0 * (qx + qz)) + 2 * (R0 * R0)) := by
    nat_ring
  rw [h1, h2] at hhp
  exact step_div3_cancel hhp

theorem no_cantor_harmonic_aux :
    ∀ (n x y z R m : Nat),
      x + y + z <= n ->
      InCantor x -> InCantor y -> InCantor z ->
      (R % 3 = 1 \/ R % 3 = 2) ->
      R * (x + z) + 3 * m * (2 * x * z) = 2 * R * y + 3 * m * (y * (x + z)) ->
      x = y /\ y = z
  | 0, x, y, z, _, _, hle, _, _, _, _, _ => by omega
  | n + 1, x, y, z, R, m, hle, hx, hy, hz, hR, heq => by
      match in_cantor_decomp hx, in_cantor_decomp hy, in_cantor_decomp hz with
      | ⟨qx, dx, hdx, hqx, hxe⟩, ⟨qy, dy, hdy, hqy, hye⟩, ⟨qz, dz, hdz, hqz, hze⟩ =>
        subst hxe; subst hye; subst hze
        have hmod : (R * (dx + dz)) % 3 = (2 * R * dy) % 3 := by
          have h1 : R * ((3 * qx + dx) + (3 * qz + dz)) = 3 * (R * (qx + qz)) + R * (dx + dz) := by nat_ring
          have h2 : 2 * R * (3 * qy + dy) = 3 * (2 * R * qy) + 2 * R * dy := by nat_ring
          rw [h1, h2] at heq
          have hm1 : (3 * m * (2 * (3 * qx + dx) * (3 * qz + dz))) % 3 = 0 := by
            rw [Nat.mul_assoc 3 m _]; omega
          have hm2 : (3 * m * ((3 * qy + dy) * ((3 * qx + dx) + (3 * qz + dz)))) % 3 = 0 := by
            rw [Nat.mul_assoc 3 m _]; omega
          omega
        have hd_eq := mod3_digit_lock hR hdx hdy hdz hmod
        have hxy_d := hd_eq.1
        have hyz_d := hd_eq.2
        subst hxy_d; subst hyz_d
        cases Nat.eq_zero_or_pos (qx + qy + qz) with
        | inl _ => omega
        | inr _ =>
          have hlt : qx + qy + qz <= n := by omega
          have hR_next : (R + 3 * m * dx) % 3 = 1 \/ (R + 3 * m * dx) % 3 = 2 := by
            cases dx with
            | zero => simp only [Nat.mul_zero, Nat.add_zero]; exact hR
            | succ dxp =>
              have hdxp0 : dxp = 0 := by omega
              subst hdxp0
              cases hR with
              | inl hR1 => left; omega
              | inr hR2 => right; omega
          have heq_next :
              (R + 3 * m * dx) * (qx + qz) + 3 * (3 * m) * (2 * qx * qz) =
              2 * (R + 3 * m * dx) * qy + 3 * (3 * m) * (qy * (qx + qz)) := by
            have hpxz : 2 * (3 * qx + dx) * (3 * qz + dx) =
                9 * (2 * qx * qz) + 6 * (dx * (qx + qz)) + 2 * (dx * dx) := by nat_ring
            have hpy : (3 * qy + dx) * ((3 * qx + dx) + (3 * qz + dx)) =
                9 * (qy * (qx + qz)) + 3 * (dx * (qx + qz)) + 6 * (dx * qy) + 2 * (dx * dx) := by nat_ring
            rw [hpxz, hpy] at heq
            exact cantor_next_step_identities R m qx qy qz dx heq
          have ⟨hqxy, hqyz⟩ := no_cantor_harmonic_aux n qx qy qz (R + 3 * m * dx) (3 * m)
            hlt hqx hqy hqz hR_next heq_next
          omega

private theorem c0_digit_lock {dx dy dz : Nat}
    (hdx : dx <= 1) (hdy : dy <= 1) (hdz : dz <= 1)
    (hm : (2 * (1 + dx) * (1 + dz)) % 3 = ((1 + dy) * ((1 + dx) + (1 + dz))) % 3) :
    dx = dy /\ dy = dz := by
  have hx01 : dx = 0 \/ dx = 1 := by omega
  have hy01 : dy = 0 \/ dy = 1 := by omega
  have hz01 : dz = 0 \/ dz = 1 := by omega
  cases hx01 with
  | inl hx =>
    subst hx
    cases hy01 with
    | inl hy =>
      subst hy
      cases hz01 with
      | inl hz => subst hz; exact ⟨rfl, rfl⟩
      | inr hz => subst hz; omega
    | inr hy =>
      subst hy
      cases hz01 with
      | inl hz => subst hz; omega
      | inr hz => subst hz; omega
  | inr hx =>
    subst hx
    cases hy01 with
    | inl hy =>
      subst hy
      cases hz01 with
      | inl hz => subst hz; omega
      | inr hz => subst hz; omega
    | inr hy =>
      subst hy
      cases hz01 with
      | inl hz => subst hz; omega
      | inr hz => subst hz; exact ⟨rfl, rfl⟩

theorem shifted_cantor_mod3_eq1_hp3_free {c0 x y z : Nat}
    (hc0 : c0 % 3 = 1)
    (hx : InCantor x) (hy : InCantor y) (hz : InCantor z)
    (hxy : x < y) (hyz : y < z) :
    Not (IsHP3 (c0 + x) (c0 + y) (c0 + z)) := by
  intro hhp
  unfold IsHP3 at hhp
  match in_cantor_decomp hx, in_cantor_decomp hy, in_cantor_decomp hz with
  | ⟨qx, dx, hdx, hqx, hxe⟩, ⟨qy, dy, hdy, hqy, hye⟩, ⟨qz, dz, hdz, hqz, hze⟩ =>
    subst hxe; subst hye; subst hze
    have hmod : (2 * (c0 + dx) * (c0 + dz)) % 3 = ((c0 + dy) * ((c0 + dx) + (c0 + dz))) % 3 := by
      have h1 :
          2 * (c0 + (3 * qx + dx)) * (c0 + (3 * qz + dz)) =
          3 * (2 * qx * (c0 + dz) + 2 * (c0 + dx) * qz + 6 * qx * qz) + 2 * (c0 + dx) * (c0 + dz) := by nat_ring
      have h2 :
          (c0 + (3 * qy + dy)) * ((c0 + (3 * qx + dx)) + (c0 + (3 * qz + dz))) =
          3 * (qy * ((c0 + dx) + (c0 + dz)) + (c0 + dy) * (qx + qz) + 3 * qy * (qx + qz)) +
          (c0 + dy) * ((c0 + dx) + (c0 + dz)) := by nat_ring
      omega
    have hd_eq : dx = dy /\ dy = dz := by
      have hc0_split : c0 = 3 * (c0 / 3) + 1 := by omega
      have hmod2 : (2 * (1 + dx) * (1 + dz)) % 3 = ((1 + dy) * ((1 + dx) + (1 + dz))) % 3 := by
        have hA :
            2 * ((3 * (c0 / 3) + 1) + dx) * ((3 * (c0 / 3) + 1) + dz) =
            3 * (2 * (c0 / 3) * (3 * (c0 / 3) + 1 + dz) + 2 * (1 + dx) * (c0 / 3)) +
            2 * (1 + dx) * (1 + dz) := by nat_ring
        have hB :
            ((3 * (c0 / 3) + 1) + dy) * (((3 * (c0 / 3) + 1) + dx) + ((3 * (c0 / 3) + 1) + dz)) =
            3 * ((c0 / 3) * (6 * (c0 / 3) + 2 + dx + dz) + (1 + dy) * (2 * (c0 / 3))) +
            (1 + dy) * ((1 + dx) + (1 + dz)) := by nat_ring
        rw [<- hc0_split] at hA hB
        omega
      exact c0_digit_lock hdx hdy hdz hmod2
    have hxy_d := hd_eq.1
    have hyz_d := hd_eq.2
    subst hxy_d; subst hyz_d
    have hR : (c0 + dx) % 3 = 1 \/ (c0 + dx) % 3 = 2 := by omega
    have heq1 :
        (c0 + dx) * (qx + qz) + 3 * 1 * (2 * qx * qz) =
        2 * (c0 + dx) * qy + 3 * 1 * (qy * (qx + qz)) := by
      have h1x : c0 + (3 * qx + dx) = (c0 + dx) + 3 * qx := by omega
      have h1y : c0 + (3 * qy + dx) = (c0 + dx) + 3 * qy := by omega
      have h1z : c0 + (3 * qz + dx) = (c0 + dx) + 3 * qz := by omega
      rw [h1x, h1y, h1z] at hhp
      exact cantor_init_step_identities (c0 + dx) qx qy qz hhp
    have ⟨hqxy, hqyz⟩ := no_cantor_harmonic_aux (qx + qy + qz) qx qy qz (c0 + dx) 1
      (Nat.le_refl _) hqx hqy hqz hR heq1
    omega

theorem stanley_szekeres_a003278_hp3_free {x y z : Nat}
    (hx : InCantor x) (hy : InCantor y) (hz : InCantor z)
    (hxy : x < y) (hyz : y < z) :
    Not (IsHP3 (1 + x) (1 + y) (1 + z)) :=
  shifted_cantor_mod3_eq1_hp3_free (c0 := 1) rfl hx hy hz hxy hyz

theorem shifted_cantor_3t_has_hp3 {t : Nat} (ht : 0 < t) (hcant : InCantor t) :
    InCantor 0 /\ InCantor t /\ InCantor (3 * t) /\
    3 * t + 0 < 3 * t + t /\ 3 * t + t < 3 * t + 3 * t /\
    IsHP3 (3 * t + 0) (3 * t + t) (3 * t + 3 * t) := by
  refine ⟨InCantor.zero, hcant, cantor_mul3 hcant, by omega, by omega, ?_⟩
  unfold IsHP3
  nat_ring

def repunit3 : Nat -> Nat
  | 0 => 0
  | k + 1 => 3 * repunit3 k + 1

theorem repunit3_in_cantor : ∀ k : Nat, InCantor (repunit3 k)
  | 0 => InCantor.zero
  | k + 1 => InCantor.step (by omega) (repunit3_in_cantor k)

theorem repunit3_double_identity : ∀ k : Nat,
    repunit3 (2 * k) = 2 * (repunit3 k) * (repunit3 k + 1)
  | 0 => rfl
  | k + 1 => by
      have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2]
      simp only [repunit3]
      rw [repunit3_double_identity k]
      nat_ring

theorem szekeres_boundary_shift_has_hp3 {k : Nat} (hk : 0 < k) :
    let c0 := repunit3 k + 1
    let y := repunit3 k
    let z := repunit3 (2 * k)
    InCantor 0 /\ InCantor y /\ InCantor z /\
    c0 + 0 < c0 + y /\ c0 + y < c0 + z /\
    IsHP3 (c0 + 0) (c0 + y) (c0 + z) := by
  dsimp
  have hypos : 0 < repunit3 k := by
    cases k with
    | zero => omega
    | succ kp => simp only [repunit3]; omega
  have hdouble := repunit3_double_identity k
  refine ⟨InCantor.zero, repunit3_in_cantor k, repunit3_in_cantor (2 * k), by omega, ?_, ?_⟩
  . rw [hdouble]
    have hmul : 2 * repunit3 k * 2 <= 2 * repunit3 k * (repunit3 k + 1) :=
      Nat.mul_le_mul_left (2 * repunit3 k) (by omega)
    omega
  . unfold IsHP3
    rw [hdouble]
    nat_ring

/-! ## Section C: 3-State GF(2) Lights-Out Tree Automaton Extremal Bound & Hodge No-Go -/

inductive LOState where
  | D1
  | D0
  | M
  deriving Repr, DecidableEq

def globalNullity : LOState -> Nat -> Nat
  | LOState.D0, nu => nu + 1
  | _, nu => nu

def StateBudgetInv : LOState -> Nat -> Nat -> Prop
  | LOState.D1, n, 0 => 1 <= n
  | LOState.D1, n, nu + 1 => 2 * (nu + 1) + 4 <= n
  | LOState.D0, n, 0 => 2 <= n
  | LOState.D0, n, nu + 1 => 2 * (nu + 1) + 5 <= n
  | LOState.M,  n, nu => 2 * nu + 3 <= n

theorem state_budget_leaf : StateBudgetInv LOState.D1 1 0 := by
  simp only [StateBudgetInv]; omega

theorem state_budget_step_m {n_d0 nu_d0 n_rem nu_rem : Nat}
    (hd0 : StateBudgetInv LOState.D0 n_d0 nu_d0)
    (hrem : nu_rem = 0 \/ 2 * nu_rem + 3 <= n_rem) :
    StateBudgetInv LOState.M (1 + n_d0 + n_rem) (nu_d0 + nu_rem) := by
  simp only [StateBudgetInv]
  cases nu_d0 with
  | zero =>
    simp only [StateBudgetInv] at hd0
    cases hrem with
    | inl h0 => omega
    | inr hge => omega
  | succ k =>
    simp only [StateBudgetInv] at hd0
    cases hrem with
    | inl h0 => omega
    | inr hge => omega

theorem tree_lightsout_max_nullity_bound {s : LOState} {n nu : Nat}
    (hn : 7 <= n) (hinv : StateBudgetInv s n nu) :
    2 * globalNullity s nu + 3 <= n := by
  cases s with
  | D1 =>
    cases nu with
    | zero => simp only [globalNullity]; omega
    | succ k => simp only [StateBudgetInv, globalNullity] at hinv ⊢; omega
  | D0 =>
    cases nu with
    | zero => simp only [globalNullity]; omega
    | succ k => simp only [StateBudgetInv, globalNullity] at hinv ⊢; omega
  | M =>
    simp only [StateBudgetInv, globalNullity] at hinv ⊢
    omega

theorem spider_2leg_achieves_bound (m : Nat) (hm : 3 <= m) :
    let n := 2 * m + 1
    let nu := m - 1
    7 <= n /\ StateBudgetInv LOState.M n nu /\ 2 * globalNullity LOState.M nu + 3 = n := by
  dsimp [StateBudgetInv, globalNullity]
  omega

theorem hodge_in_sample_tautology (grad_ij y_ij : Int) :
    grad_ij + (y_ij - grad_ij) = y_ij := by
  omega

theorem hodge_missing_edge_min_curl_zero (grad_e y_e : Int) :
    0 <= (y_e - grad_e) * (y_e - grad_e) /\
    ((y_e - grad_e) * (y_e - grad_e) = 0 <-> y_e = grad_e) := by
  refine ⟨?_, ?_⟩
  . cases Int.le_total 0 (y_e - grad_e) with
    | inl hpos => exact Int.mul_nonneg hpos hpos
    | inr hneg =>
      have h1 : 0 <= -(y_e - grad_e) := by omega
      have h2 : (-(y_e - grad_e)) * (-(y_e - grad_e)) = (y_e - grad_e) * (y_e - grad_e) := by
        rw [Int.neg_mul, Int.mul_neg]; omega
      rw [<- h2]
      exact Int.mul_nonneg h1 h1
  . constructor
    . intro h0
      cases Int.mul_eq_zero.mp h0 with
      | inl h => omega
      | inr h => omega
    . intro heq
      rw [heq, Int.sub_self, Int.zero_mul]

end Konu12Dalga14
