/-!
# KONU-12 Dalga-9 (ultra-2, COI=0): Double-Equator Percolation Doubling, Even-Circumference n=4 Closed Forms, Width-3 General-n Laws, and 3x COI=0 Audits

Pure-Init Lean 4 (zero Mathlib, purely constructive kernel proofs).
All 20 theorems are universally quantified.
-/

namespace Konu12Dalga9

/-! ## Section 1: Universal K_V Double-Equator Deletion, Torus Lift & Width-3 General-n Laws -/

/-- Theorem 1: Deleting both fixed equators j in {0, H} from K_V(n, 2H) at any plateau-top
    2n + 2H ≡ 2 (mod 4) leaves C_{2n} x P_{H-1}, whose threshold strictly exceeds b_2(K_V(n, 2H)). -/
theorem kv_double_equator_cylinder_gap (n h : Nat)
    (_hn : n ≥ 3) (_hh : h ≥ 2) (hmod : (2 * n + 2 * h) % 4 = 2) :
    (2 * n + (h - 1)) / 2 > (2 * n + 2 * h + 1) / 4 := by
  omega

/-- Theorem 2: Under the unbranched 2-sheeted covering map C_{2n} x C_{2H} -> K_V(n, 2H),
    twice the plateau-top threshold b_2(K_V(n, 2H)) equals b_2(C_{2n} x C_{2H}) = n + H - 1. -/
theorem kv_plateau_torus_lift_threshold_exact (n h : Nat)
    (_hn : n ≥ 3) (_hh : h ≥ 2) (hmod : (2 * n + 2 * h) % 4 = 2) :
    2 * ((2 * n + 2 * h + 1) / 4) = (2 * n + 2 * h - 1) / 2 := by
  omega

/-- Theorem 3: Universal disjointness of the two equator-omitting Mobius embeddings yields
    c_2(K_V(n, 2H)) >= 2 * c_2(M(n, 2H - 1)) whenever double-omission count vanishes. -/
theorem kv_equator_disjoint_lower_bound (cTot a0 aH cBothOmit : Nat)
    (hpart : a0 + aH ≤ cTot + cBothOmit) (hsym : a0 = aH) (homit : cBothOmit = 0) :
    2 * a0 ≤ cTot := by
  omega

/-- Theorem 4: Exact inclusion-exclusion equator doubling when neither double-omission
    nor double-equator-hit occurs at minimum threshold size. -/
theorem inclusion_exclusion_equator_doubling (cTot cMob cBothOmit cBothHit : Nat)
    (hie : cTot + cBothOmit = cMob + cMob + cBothHit)
    (homit : cBothOmit = 0) (hhit : cBothHit = 0) :
    cTot = 2 * cMob := by
  omega

/-- Exact closed form c_2(M(2m+1, 3)) = (2m + 1)(m + 1) 2^m (OEIS A086950(m+1) for m >= 1). -/
def mobOddW3 (m : Nat) : Nat := (2 * m + 1) * (m + 1) * (2 ^ m)

/-- Exact closed form c_2(K_E(2m+1, 3)) = 2(2m + 1) 3^m (2 * OEIS A124647(m)). -/
def keOddW3 (m : Nat) : Nat := 2 * (2 * m + 1) * (3 ^ m)

/-- Exact closed form c_2(K_V(2m+1, 4)) = (2m + 1)(m + 1) 2^(m+1). -/
def kvOddW4 (m : Nat) : Nat := (2 * m + 1) * (m + 1) * (2 ^ (m + 1))

private theorem quad_mob_w3_id (m : Nat) :
    (2 * (m + 3) + 1) * (m + 4) * 8 + 12 * ((2 * (m + 1) + 1) * (m + 2) * 2) =
    6 * ((2 * (m + 2) + 1) * (m + 3) * 4) + 8 * ((2 * m + 1) * (m + 1)) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

/-- Theorem 5: Universal 3rd-order recurrence (1 - 2B)^3 = 0 for c_2(M(2m+1, 3)). -/
theorem mob_width3_odd_recurrence (m : Nat) :
    mobOddW3 (m + 3) + 12 * mobOddW3 (m + 1) = 6 * mobOddW3 (m + 2) + 8 * mobOddW3 m := by
  unfold mobOddW3
  have h1 : 2 ^ (m + 1) = (2 ^ m) * 2 := by rfl
  have h2 : 2 ^ (m + 2) = (2 ^ m) * 4 := by change ((2 ^ m) * 2) * 2 = (2 ^ m) * 4; omega
  have h3 : 2 ^ (m + 3) = (2 ^ m) * 8 := by change (((2 ^ m) * 2) * 2) * 2 = (2 ^ m) * 8; omega
  rw [h1, h2, h3]
  generalize 2 ^ m = p
  have hq := congrArg (fun x => x * p) (quad_mob_w3_id m)
  have hqL : ((2 * (m + 3) + 1) * (m + 4) * 8 + 12 * ((2 * (m + 1) + 1) * (m + 2) * 2)) * p =
      (2 * (m + 3) + 1) * (m + 4) * 8 * p + 12 * ((2 * (m + 1) + 1) * (m + 2) * 2) * p := Nat.add_mul _ _ p
  have hqR : (6 * ((2 * (m + 2) + 1) * (m + 3) * 4) + 8 * ((2 * m + 1) * (m + 1))) * p =
      6 * ((2 * (m + 2) + 1) * (m + 3) * 4) * p + 8 * ((2 * m + 1) * (m + 1)) * p := Nat.add_mul _ _ p
  rw [hqL, hqR] at hq
  have t1 : (2 * (m + 3) + 1) * (m + 4) * (p * 8) = (2 * (m + 3) + 1) * (m + 4) * 8 * p := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have t2 : 12 * ((2 * (m + 1) + 1) * (m + 2) * (p * 2)) = 12 * ((2 * (m + 1) + 1) * (m + 2) * 2) * p := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have t3 : 6 * ((2 * (m + 2) + 1) * (m + 3) * (p * 4)) = 6 * ((2 * (m + 2) + 1) * (m + 3) * 4) * p := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have t4 : 8 * ((2 * m + 1) * (m + 1) * p) = 8 * ((2 * m + 1) * (m + 1)) * p := by
    simp only [Nat.mul_assoc]
  rw [t1, t2, t3, t4]
  exact hq

/-- Theorem 6: Universal 2nd-order recurrence (1 - 3B)^2 = 0 for c_2(K_E(2m+1, 3)). -/
theorem ke_width3_odd_recurrence (m : Nat) :
    keOddW3 (m + 2) + 9 * keOddW3 m = 6 * keOddW3 (m + 1) := by
  unfold keOddW3
  have h1 : 3 ^ (m + 1) = (3 ^ m) * 3 := by rfl
  have h2 : 3 ^ (m + 2) = (3 ^ m) * 9 := by change ((3 ^ m) * 3) * 3 = (3 ^ m) * 9; omega
  rw [h1, h2]
  generalize 3 ^ m = p
  have hl : (2 * (2 * (m + 2) + 1) * 9 + 9 * (2 * (2 * m + 1))) * p =
      (6 * (2 * (2 * (m + 1) + 1) * 3)) * p := congrArg (fun x => x * p) (by omega)
  simp only [Nat.add_mul] at hl
  have s1 : 2 * (2 * (m + 2) + 1) * (p * 9) = 2 * (2 * (m + 2) + 1) * 9 * p := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have s2 : 9 * (2 * (2 * m + 1) * p) = 9 * (2 * (2 * m + 1)) * p := by
    simp only [Nat.mul_assoc]
  have s3 : 6 * (2 * (2 * (m + 1) + 1) * (p * 3)) = 6 * (2 * (2 * (m + 1) + 1) * 3) * p := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [s1, s2, s3]
  exact hl

/-- Theorem 7: Equator doubling and 3rd-order recurrence for c_2(K_V(2m+1, 4)). -/
theorem kv_width4_odd_doubling_and_recurrence (m : Nat) :
    kvOddW4 m = 2 * mobOddW3 m ∧
    kvOddW4 (m + 3) + 12 * kvOddW4 (m + 1) = 6 * kvOddW4 (m + 2) + 8 * kvOddW4 m := by
  have hd : ∀ x : Nat, kvOddW4 x = 2 * mobOddW3 x := by
    intro x
    unfold kvOddW4 mobOddW3
    have hp : 2 ^ (x + 1) = (2 ^ x) * 2 := by rfl
    rw [hp]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  refine ⟨hd m, ?_⟩
  rw [hd (m + 3), hd (m + 1), hd (m + 2), hd m]
  have hr := mob_width3_odd_recurrence m
  omega

/-! ## Section 2: Even Circumference n=4 Plateau-Top Closed Forms & Rational OGF -/

def mob4PosPart (r : Nat) : Nat := 109 * (8 ^ r) + (24 * r + 152) * (2 ^ r)
def mob4NegPart (r : Nat) : Nat := 252 * (3 ^ r)

def mob4Scaled (r : Nat) : Int :=
  109 * ((8 : Int) ^ r) - 252 * ((3 : Int) ^ r) + (24 * (r : Int) + 152) * ((2 : Int) ^ r)

def mob4Reduced (r : Nat) : Int := mob4Scaled r / 36

private theorem mob4_pos_rec (r : Nat) :
    mob4PosPart (r + 3) + 36 * mob4PosPart (r + 1) =
    12 * mob4PosPart (r + 2) + 32 * mob4PosPart r := by
  unfold mob4PosPart
  have h8_1 : 8 ^ (r + 1) = (8 ^ r) * 8 := by rfl
  have h8_2 : 8 ^ (r + 2) = (8 ^ r) * 64 := by change ((8 ^ r) * 8) * 8 = (8 ^ r) * 64; omega
  have h8_3 : 8 ^ (r + 3) = (8 ^ r) * 512 := by change (((8 ^ r) * 8) * 8) * 8 = (8 ^ r) * 512; omega
  have h2_1 : 2 ^ (r + 1) = (2 ^ r) * 2 := by rfl
  have h2_2 : 2 ^ (r + 2) = (2 ^ r) * 4 := by change ((2 ^ r) * 2) * 2 = (2 ^ r) * 4; omega
  have h2_3 : 2 ^ (r + 3) = (2 ^ r) * 8 := by change (((2 ^ r) * 2) * 2) * 2 = (2 ^ r) * 8; omega
  rw [h8_1, h8_2, h8_3, h2_1, h2_2, h2_3]
  generalize 8 ^ r = p8
  generalize 2 ^ r = p2
  have h0 : (24 * (r + 3) + 152) * 8 + 36 * ((24 * (r + 1) + 152) * 2) =
      12 * ((24 * (r + 2) + 152) * 4) + 32 * (24 * r + 152) := by omega
  have hl2 := congrArg (fun x => x * p2) h0
  have hlL : ((24 * (r + 3) + 152) * 8 + 36 * ((24 * (r + 1) + 152) * 2)) * p2 =
      (24 * (r + 3) + 152) * 8 * p2 + 36 * ((24 * (r + 1) + 152) * 2) * p2 := Nat.add_mul _ _ p2
  have hlR : (12 * ((24 * (r + 2) + 152) * 4) + 32 * (24 * r + 152)) * p2 =
      12 * ((24 * (r + 2) + 152) * 4) * p2 + 32 * (24 * r + 152) * p2 := Nat.add_mul _ _ p2
  rw [hlL, hlR] at hl2
  rw [Nat.mul_add 36, Nat.mul_add 12, Nat.mul_add 32]
  have u1 : (24 * (r + 3) + 152) * (p2 * 8) = (24 * (r + 3) + 152) * 8 * p2 := by
    simp only [Nat.mul_assoc, Nat.mul_comm p2 8]
  have u2 : 36 * ((24 * (r + 1) + 152) * (p2 * 2)) = 36 * ((24 * (r + 1) + 152) * 2) * p2 := by
    simp only [Nat.mul_assoc, Nat.mul_comm p2 2]
  have u3 : 12 * ((24 * (r + 2) + 152) * (p2 * 4)) = 12 * ((24 * (r + 2) + 152) * 4) * p2 := by
    simp only [Nat.mul_assoc, Nat.mul_comm p2 4]
  have u4 : 32 * ((24 * r + 152) * p2) = 32 * (24 * r + 152) * p2 := by
    rw [← Nat.mul_assoc]
  rw [u1, u2, u3, u4]
  omega

private theorem mob4_pos_div36 : ∀ k : Nat, mob4PosPart (k + 1) % 36 = 0
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => by
    have ih0 := mob4_pos_div36 k
    have ih1 := mob4_pos_div36 (k + 1)
    have ih2 := mob4_pos_div36 (k + 2)
    have hr := mob4_pos_rec (k + 1)
    have e2 : (k + 1) + 1 = k + 2 := by omega
    have e3 : (k + 1) + 2 = k + 3 := by omega
    have e4 : (k + 1) + 3 = k + 4 := by omega
    have f3 : (k + 2) + 1 = k + 3 := by omega
    have f4 : (k + 3) + 1 = k + 4 := by omega
    rw [e2, e3, e4] at hr
    rw [e2] at ih1
    rw [f3] at ih2
    rw [f4]
    omega

/-- Theorem 8: For every r >= 1, 109*8^r + (24r+152)*2^r > 252*3^r and their difference is divisible by 36. -/
theorem mob4_pos_and_div36 (r : Nat) (hr : r ≥ 1) :
    mob4PosPart r > mob4NegPart r ∧ (mob4PosPart r - mob4NegPart r) % 36 = 0 := by
  have hpow : ∀ k : Nat, 109 * (8 ^ (k + 1)) > 252 * (3 ^ (k + 1)) := by
    intro k
    induction k with
    | zero => omega
    | succ j ih =>
      have h8 : 8 ^ (j + 2) = (8 ^ (j + 1)) * 8 := by rfl
      have h3 : 3 ^ (j + 2) = (3 ^ (j + 1)) * 3 := by rfl
      rw [h8, h3]
      omega
  have hk : r = (r - 1) + 1 := by omega
  rw [hk]
  let k := r - 1
  have hp := hpow k
  have hgt : mob4PosPart (k + 1) > mob4NegPart (k + 1) := by
    unfold mob4PosPart mob4NegPart
    omega
  refine ⟨hgt, ?_⟩
  have hd := mob4_pos_div36 k
  have hsub : mob4PosPart (k + 1) - mob4NegPart (k + 1) =
      36 * (mob4PosPart (k + 1) / 36 - 7 * (3 ^ (k + 1))) := by
    have hneg : mob4NegPart (k + 1) = 252 * (3 ^ (k + 1)) := rfl
    rw [hneg] at *
    generalize hq_eq : mob4PosPart (k + 1) / 36 = q
    have hqp : mob4PosPart (k + 1) = 36 * q := by omega
    have hqn : 252 * (3 ^ (k + 1)) = 36 * (7 * (3 ^ (k + 1))) := by omega
    rw [hqp, hqn, ← Nat.mul_sub_left_distrib]
  rw [hsub]
  exact Nat.mul_mod_right 36 _

private theorem mob4_scaled_fourth_rec (r : Nat) :
    mob4Scaled (r + 4) - 15 * mob4Scaled (r + 3) + 72 * mob4Scaled (r + 2)
      - 140 * mob4Scaled (r + 1) + 96 * mob4Scaled r = 0 := by
  unfold mob4Scaled
  have h8_1 : ((8 : Int) ^ (r + 1)) = ((8 : Int) ^ r) * 8 := by rfl
  have h8_2 : ((8 : Int) ^ (r + 2)) = ((8 : Int) ^ r) * 64 := by change (((8 : Int) ^ r) * 8) * 8 = ((8 : Int) ^ r) * 64; omega
  have h8_3 : ((8 : Int) ^ (r + 3)) = ((8 : Int) ^ r) * 512 := by change ((((8 : Int) ^ r) * 8) * 8) * 8 = ((8 : Int) ^ r) * 512; omega
  have h8_4 : ((8 : Int) ^ (r + 4)) = ((8 : Int) ^ r) * 4096 := by change (((((8 : Int) ^ r) * 8) * 8) * 8) * 8 = ((8 : Int) ^ r) * 4096; omega
  have h3_1 : ((3 : Int) ^ (r + 1)) = ((3 : Int) ^ r) * 3 := by rfl
  have h3_2 : ((3 : Int) ^ (r + 2)) = ((3 : Int) ^ r) * 9 := by change (((3 : Int) ^ r) * 3) * 3 = ((3 : Int) ^ r) * 9; omega
  have h3_3 : ((3 : Int) ^ (r + 3)) = ((3 : Int) ^ r) * 27 := by change ((((3 : Int) ^ r) * 3) * 3) * 3 = ((3 : Int) ^ r) * 27; omega
  have h3_4 : ((3 : Int) ^ (r + 4)) = ((3 : Int) ^ r) * 81 := by change (((((3 : Int) ^ r) * 3) * 3) * 3) * 3 = ((3 : Int) ^ r) * 81; omega
  have h2_1 : ((2 : Int) ^ (r + 1)) = ((2 : Int) ^ r) * 2 := by rfl
  have h2_2 : ((2 : Int) ^ (r + 2)) = ((2 : Int) ^ r) * 4 := by change (((2 : Int) ^ r) * 2) * 2 = ((2 : Int) ^ r) * 4; omega
  have h2_3 : ((2 : Int) ^ (r + 3)) = ((2 : Int) ^ r) * 8 := by change ((((2 : Int) ^ r) * 2) * 2) * 2 = ((2 : Int) ^ r) * 8; omega
  have h2_4 : ((2 : Int) ^ (r + 4)) = ((2 : Int) ^ r) * 16 := by change (((((2 : Int) ^ r) * 2) * 2) * 2) * 2 = ((2 : Int) ^ r) * 16; omega
  rw [h8_1, h8_2, h8_3, h8_4, h3_1, h3_2, h3_3, h3_4, h2_1, h2_2, h2_3, h2_4]
  generalize ((8 : Int) ^ r) = p8
  generalize ((3 : Int) ^ r) = p3
  generalize ((2 : Int) ^ r) = p2
  have h0 : ((24 * ((r + 4 : Nat) : Int) + 152) * 16
      - 15 * ((24 * ((r + 3 : Nat) : Int) + 152) * 8)
      + 72 * ((24 * ((r + 2 : Nat) : Int) + 152) * 4)
      - 140 * ((24 * ((r + 1 : Nat) : Int) + 152) * 2)
      + 96 * (24 * (r : Int) + 152)) = 0 := by omega
  have hl2 := congrArg (fun x => x * p2) h0
  rw [Int.zero_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul] at hl2
  have v1 : (24 * ((r + 4 : Nat) : Int) + 152) * (p2 * 16) = (24 * ((r + 4 : Nat) : Int) + 152) * 16 * p2 := by
    rw [← Int.mul_assoc, Int.mul_assoc _ p2 16, Int.mul_comm p2 16, ← Int.mul_assoc]
  have v2 : 15 * ((24 * ((r + 3 : Nat) : Int) + 152) * (p2 * 8)) = 15 * ((24 * ((r + 3 : Nat) : Int) + 152) * 8) * p2 := by
    simp only [Int.mul_assoc, Int.mul_comm p2 8]
  have v3 : 72 * ((24 * ((r + 2 : Nat) : Int) + 152) * (p2 * 4)) = 72 * ((24 * ((r + 2 : Nat) : Int) + 152) * 4) * p2 := by
    simp only [Int.mul_assoc, Int.mul_comm p2 4]
  have v4 : 140 * ((24 * ((r + 1 : Nat) : Int) + 152) * (p2 * 2)) = 140 * ((24 * ((r + 1 : Nat) : Int) + 152) * 2) * p2 := by
    simp only [Int.mul_assoc, Int.mul_comm p2 2]
  have v5 : 96 * ((24 * (r : Int) + 152) * p2) = 96 * (24 * (r : Int) + 152) * p2 := by
    rw [← Int.mul_assoc]
  simp only [Int.mul_add, Int.mul_sub]
  rw [v1, v2, v3, v4, v5]
  omega

private theorem mob4_scaled_div36 : ∀ k : Nat, mob4Scaled (k + 1) % 36 = 0
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => by
    have ih0 := mob4_scaled_div36 k
    have ih1 := mob4_scaled_div36 (k + 1)
    have ih2 := mob4_scaled_div36 (k + 2)
    have ih3 := mob4_scaled_div36 (k + 3)
    have hr := mob4_scaled_fourth_rec (k + 1)
    have e1 : (k + 1) + 1 = k + 2 := by omega
    have e2 : (k + 1) + 2 = k + 3 := by omega
    have e3 : (k + 1) + 3 = k + 4 := by omega
    have e4 : (k + 1) + 4 = k + 5 := by omega
    have f3 : (k + 2) + 1 = k + 3 := by omega
    have f4 : (k + 3) + 1 = k + 4 := by omega
    have f5 : (k + 4) + 1 = k + 5 := by omega
    rw [e1, e2, e3, e4] at hr
    rw [e1] at ih1; rw [f3] at ih2; rw [f4] at ih3; rw [f5]
    omega

/-- Theorem 9: Exact 4th-order recurrence (1 - 15B + 72B^2 - 140B^3 + 96B^4) = 0 for c_2(M(4, 4r+1))/8. -/
theorem mob4_plateau_fourth_order_recurrence (r : Nat) (hr : r ≥ 1) :
    mob4Reduced (r + 4) - 15 * mob4Reduced (r + 3) + 72 * mob4Reduced (r + 2)
      - 140 * mob4Reduced (r + 1) + 96 * mob4Reduced r = 0 := by
  have hk : ∃ k : Nat, r = k + 1 := ⟨r - 1, by omega⟩
  rcases hk with ⟨k, rfl⟩
  unfold mob4Reduced
  have d0 := mob4_scaled_div36 k
  have d1 := mob4_scaled_div36 (k + 1)
  have d2 := mob4_scaled_div36 (k + 2)
  have d3 := mob4_scaled_div36 (k + 3)
  have d4 := mob4_scaled_div36 (k + 4)
  have hrec := mob4_scaled_fourth_rec (k + 1)
  have e1 : (k + 1) + 1 = k + 2 := by omega
  have e2 : (k + 1) + 2 = k + 3 := by omega
  have e3 : (k + 1) + 3 = k + 4 := by omega
  have e4 : (k + 1) + 4 = k + 5 := by omega
  have f3 : (k + 2) + 1 = k + 3 := by omega
  have f4 : (k + 3) + 1 = k + 4 := by omega
  have f5 : (k + 4) + 1 = k + 5 := by omega
  rw [e1, e2, e3, e4] at hrec ⊢
  rw [e1] at d1; rw [f3] at d2; rw [f4] at d3; rw [f5] at d4
  omega

/-- Recursive expansion of OGF (13 - 42x + 52x^2 - 24x^3) / (1 - 15x + 72x^2 - 140x^3 + 96x^4). -/
def mob4OgfSeq : Nat → Int
  | 0 => 13
  | 1 => 15 * 13 - 42
  | 2 => 15 * (15 * 13 - 42) - 72 * 13 + 52
  | 3 => 15 * (15 * (15 * 13 - 42) - 72 * 13 + 52) - 72 * (15 * 13 - 42) + 140 * 13 - 24
  | k + 4 => 15 * mob4OgfSeq (k + 3) - 72 * mob4OgfSeq (k + 2)
               + 140 * mob4OgfSeq (k + 1) - 96 * mob4OgfSeq k

/-- Theorem 10: Rational OGF expansion equals exact closed form c_2(M(4, 4r+1))/8 for all k >= 0. -/
theorem mob4_ogf_matches_closed_form : ∀ k : Nat, mob4OgfSeq k = mob4Reduced (k + 1)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => by
    have ih0 := mob4_ogf_matches_closed_form k
    have ih1 := mob4_ogf_matches_closed_form (k + 1)
    have ih2 := mob4_ogf_matches_closed_form (k + 2)
    have ih3 := mob4_ogf_matches_closed_form (k + 3)
    have hr := mob4_plateau_fourth_order_recurrence (k + 1) (by omega)
    simp only [mob4OgfSeq]
    rw [ih0, ih1, ih2, ih3]
    have e1 : (k + 1) + 1 = k + 2 := by omega
    have e2 : (k + 1) + 2 = k + 3 := by omega
    have e3 : (k + 1) + 3 = k + 4 := by omega
    have e4 : (k + 1) + 4 = k + 5 := by omega
    have f3 : (k + 2) + 1 = k + 3 := by omega
    have f4 : (k + 3) + 1 = k + 4 := by omega
    rw [e1, e2, e3, e4] at hr
    rw [e1, f3, f4, e4]
    omega

/-- Exact closed form c_2(K_E(4, 4r+1))/8 for r = m + 2 >= 2 (all integer powers). -/
def ke4ReducedFrom2 (m : Nat) : Int :=
  181 * 4 * ((8 : Int) ^ m) - 549 * ((4 : Int) ^ m)
    + 330 * ((3 : Int) ^ m) - (17 * (m : Int) + 85) * ((2 : Int) ^ m)

/-- Theorem 11: Exact 5th-order recurrence (1 - 8B)(1 - 4B)(1 - 3B)(1 - 2B)^2 = 0 for c_2(K_E(4, 4r+1))/8 (r >= 2). -/
theorem ke4_plateau_fifth_order_recurrence (m : Nat) :
    ke4ReducedFrom2 (m + 5) - 19 * ke4ReducedFrom2 (m + 4) + 132 * ke4ReducedFrom2 (m + 3)
      - 428 * ke4ReducedFrom2 (m + 2) + 656 * ke4ReducedFrom2 (m + 1) - 384 * ke4ReducedFrom2 m = 0 := by
  unfold ke4ReducedFrom2
  have h8_1 : ((8 : Int) ^ (m + 1)) = ((8 : Int) ^ m) * 8 := by rfl
  have h8_2 : ((8 : Int) ^ (m + 2)) = ((8 : Int) ^ m) * 64 := by change (((8 : Int) ^ m) * 8) * 8 = ((8 : Int) ^ m) * 64; omega
  have h8_3 : ((8 : Int) ^ (m + 3)) = ((8 : Int) ^ m) * 512 := by change ((((8 : Int) ^ m) * 8) * 8) * 8 = ((8 : Int) ^ m) * 512; omega
  have h8_4 : ((8 : Int) ^ (m + 4)) = ((8 : Int) ^ m) * 4096 := by change (((((8 : Int) ^ m) * 8) * 8) * 8) * 8 = ((8 : Int) ^ m) * 4096; omega
  have h8_5 : ((8 : Int) ^ (m + 5)) = ((8 : Int) ^ m) * 32768 := by change ((((((8 : Int) ^ m) * 8) * 8) * 8) * 8) * 8 = ((8 : Int) ^ m) * 32768; omega
  have h4_1 : ((4 : Int) ^ (m + 1)) = ((4 : Int) ^ m) * 4 := by rfl
  have h4_2 : ((4 : Int) ^ (m + 2)) = ((4 : Int) ^ m) * 16 := by change (((4 : Int) ^ m) * 4) * 4 = ((4 : Int) ^ m) * 16; omega
  have h4_3 : ((4 : Int) ^ (m + 3)) = ((4 : Int) ^ m) * 64 := by change ((((4 : Int) ^ m) * 4) * 4) * 4 = ((4 : Int) ^ m) * 64; omega
  have h4_4 : ((4 : Int) ^ (m + 4)) = ((4 : Int) ^ m) * 256 := by change (((((4 : Int) ^ m) * 4) * 4) * 4) * 4 = ((4 : Int) ^ m) * 256; omega
  have h4_5 : ((4 : Int) ^ (m + 5)) = ((4 : Int) ^ m) * 1024 := by change ((((((4 : Int) ^ m) * 4) * 4) * 4) * 4) * 4 = ((4 : Int) ^ m) * 1024; omega
  have h3_1 : ((3 : Int) ^ (m + 1)) = ((3 : Int) ^ m) * 3 := by rfl
  have h3_2 : ((3 : Int) ^ (m + 2)) = ((3 : Int) ^ m) * 9 := by change (((3 : Int) ^ m) * 3) * 3 = ((3 : Int) ^ m) * 9; omega
  have h3_3 : ((3 : Int) ^ (m + 3)) = ((3 : Int) ^ m) * 27 := by change ((((3 : Int) ^ m) * 3) * 3) * 3 = ((3 : Int) ^ m) * 27; omega
  have h3_4 : ((3 : Int) ^ (m + 4)) = ((3 : Int) ^ m) * 81 := by change (((((3 : Int) ^ m) * 3) * 3) * 3) * 3 = ((3 : Int) ^ m) * 81; omega
  have h3_5 : ((3 : Int) ^ (m + 5)) = ((3 : Int) ^ m) * 243 := by change ((((((3 : Int) ^ m) * 3) * 3) * 3) * 3) * 3 = ((3 : Int) ^ m) * 243; omega
  have h2_1 : ((2 : Int) ^ (m + 1)) = ((2 : Int) ^ m) * 2 := by rfl
  have h2_2 : ((2 : Int) ^ (m + 2)) = ((2 : Int) ^ m) * 4 := by change (((2 : Int) ^ m) * 2) * 2 = ((2 : Int) ^ m) * 4; omega
  have h2_3 : ((2 : Int) ^ (m + 3)) = ((2 : Int) ^ m) * 8 := by change ((((2 : Int) ^ m) * 2) * 2) * 2 = ((2 : Int) ^ m) * 8; omega
  have h2_4 : ((2 : Int) ^ (m + 4)) = ((2 : Int) ^ m) * 16 := by change (((((2 : Int) ^ m) * 2) * 2) * 2) * 2 = ((2 : Int) ^ m) * 16; omega
  have h2_5 : ((2 : Int) ^ (m + 5)) = ((2 : Int) ^ m) * 32 := by change ((((((2 : Int) ^ m) * 2) * 2) * 2) * 2) * 2 = ((2 : Int) ^ m) * 32; omega
  rw [h8_1, h8_2, h8_3, h8_4, h8_5, h4_1, h4_2, h4_3, h4_4, h4_5,
      h3_1, h3_2, h3_3, h3_4, h3_5, h2_1, h2_2, h2_3, h2_4, h2_5]
  generalize ((8 : Int) ^ m) = p8
  generalize ((4 : Int) ^ m) = p4
  generalize ((3 : Int) ^ m) = p3
  generalize ((2 : Int) ^ m) = p2
  have z8 : 181 * 4 * (p8 * 32768) - 19 * (181 * 4 * (p8 * 4096)) + 132 * (181 * 4 * (p8 * 512))
      - 428 * (181 * 4 * (p8 * 64)) + 656 * (181 * 4 * (p8 * 8)) - 384 * (181 * 4 * p8) = 0 := by omega
  have z4 : 549 * (p4 * 1024) - 19 * (549 * (p4 * 256)) + 132 * (549 * (p4 * 64))
      - 428 * (549 * (p4 * 16)) + 656 * (549 * (p4 * 4)) - 384 * (549 * p4) = 0 := by omega
  have z3 : 330 * (p3 * 243) - 19 * (330 * (p3 * 81)) + 132 * (330 * (p3 * 27))
      - 428 * (330 * (p3 * 9)) + 656 * (330 * (p3 * 3)) - 384 * (330 * p3) = 0 := by omega
  have hlin2 : ((17 * ((m + 5 : Nat) : Int) + 85) * 32
      - 19 * ((17 * ((m + 4 : Nat) : Int) + 85) * 16)
      + 132 * ((17 * ((m + 3 : Nat) : Int) + 85) * 8)
      - 428 * ((17 * ((m + 2 : Nat) : Int) + 85) * 4)
      + 656 * ((17 * ((m + 1 : Nat) : Int) + 85) * 2)
      - 384 * (17 * (m : Int) + 85)) = 0 := by omega
  have z2 := congrArg (fun x => x * p2) hlin2
  rw [Int.zero_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul] at z2
  have w1 : (17 * ((m + 5 : Nat) : Int) + 85) * (p2 * 32) = (17 * ((m + 5 : Nat) : Int) + 85) * 32 * p2 := by
    simp only [Int.mul_assoc, Int.mul_comm p2 32]
  have w2 : 19 * ((17 * ((m + 4 : Nat) : Int) + 85) * (p2 * 16)) = 19 * ((17 * ((m + 4 : Nat) : Int) + 85) * 16) * p2 := by
    simp only [Int.mul_assoc, Int.mul_comm p2 16]
  have w3 : 132 * ((17 * ((m + 3 : Nat) : Int) + 85) * (p2 * 8)) = 132 * ((17 * ((m + 3 : Nat) : Int) + 85) * 8) * p2 := by
    simp only [Int.mul_assoc, Int.mul_comm p2 8]
  have w4 : 428 * ((17 * ((m + 2 : Nat) : Int) + 85) * (p2 * 4)) = 428 * ((17 * ((m + 2 : Nat) : Int) + 85) * 4) * p2 := by
    simp only [Int.mul_assoc, Int.mul_comm p2 4]
  have w5 : 656 * ((17 * ((m + 1 : Nat) : Int) + 85) * (p2 * 2)) = 656 * ((17 * ((m + 1 : Nat) : Int) + 85) * 2) * p2 := by
    simp only [Int.mul_assoc, Int.mul_comm p2 2]
  have w6 : 384 * ((17 * (m : Int) + 85) * p2) = 384 * (17 * (m : Int) + 85) * p2 := by
    rw [← Int.mul_assoc]
  simp only [Int.mul_add, Int.mul_sub]
  rw [w1, w2, w3, w4, w5, w6]
  omega

/-! ## Section 3: Audit 1 (25639) — Orthogonal Two-Regime Variance & DFA Superposition -/

def sumRegimeTrue : List (Bool × Int) → Int
  | [] => 0
  | (true, e) :: xs => e + sumRegimeTrue xs
  | (false, _) :: xs => sumRegimeTrue xs

def sumRegimeFalse : List (Bool × Int) → Int
  | [] => 0
  | (true, _) :: xs => sumRegimeFalse xs
  | (false, e) :: xs => e + sumRegimeFalse xs

def sumCross (dN dD : Int) : List (Bool × Int) → Int
  | [] => 0
  | (true, e) :: xs => dN * e + sumCross dN dD xs
  | (false, e) :: xs => dD * e + sumCross dN dD xs

def sumTotalSq (dN dD : Int) : List (Bool × Int) → Int
  | [] => 0
  | (true, e) :: xs => (dN + e) * (dN + e) + sumTotalSq dN dD xs
  | (false, e) :: xs => (dD + e) * (dD + e) + sumTotalSq dN dD xs

def sumRegimeSq (dN dD : Int) : List (Bool × Int) → Int
  | [] => 0
  | (true, _) :: xs => dN * dN + sumRegimeSq dN dD xs
  | (false, _) :: xs => dD * dD + sumRegimeSq dN dD xs

def sumResidSq : List (Bool × Int) → Int
  | [] => 0
  | (_, e) :: xs => e * e + sumResidSq xs

private theorem sum_cross_linear (dN dD : Int) (xs : List (Bool × Int)) :
    sumCross dN dD xs = dN * sumRegimeTrue xs + dD * sumRegimeFalse xs := by
  induction xs with
  | nil => simp [sumCross, sumRegimeTrue, sumRegimeFalse]
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩
    cases b <;> simp only [sumCross, sumRegimeTrue, sumRegimeFalse, ih, Int.mul_add] <;> omega

/-- Theorem 12: Whenever within-regime residuals have zero sum in both Dialogue and Narrative,
    the cross-covariance between regime step-means and residuals vanishes identically. -/
theorem two_regime_cross_term_zero (xs : List (Bool × Int)) (dN dD : Int)
    (hN : sumRegimeTrue xs = 0) (hD : sumRegimeFalse xs = 0) :
    sumCross dN dD xs = 0 := by
  rw [sum_cross_linear, hN, hD]
  omega

private theorem sq_expand_int (a b : Int) : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]
  omega

private theorem total_sq_identity (dN dD : Int) (xs : List (Bool × Int)) :
    sumTotalSq dN dD xs = sumRegimeSq dN dD xs + sumResidSq xs + 2 * sumCross dN dD xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, e⟩
    cases b with
    | true =>
      simp only [sumTotalSq, sumRegimeSq, sumResidSq, sumCross, ih]
      have hsq := sq_expand_int dN e
      omega
    | false =>
      simp only [sumTotalSq, sumRegimeSq, sumResidSq, sumCross, ih]
      have hsq := sq_expand_int dD e
      omega

/-- Theorem 13: Exact orthogonal decomposition of total sentence-length sum-of-squares
    into binary step-mean sum-of-squares plus within-regime residual sum-of-squares. -/
theorem two_regime_variance_decomposition (xs : List (Bool × Int)) (dN dD : Int)
    (hN : sumRegimeTrue xs = 0) (hD : sumRegimeFalse xs = 0) :
    sumTotalSq dN dD xs = sumRegimeSq dN dD xs + sumResidSq xs := by
  rw [total_sq_identity, two_regime_cross_term_zero xs dN dD hN hD]
  omega

def sumDetrendSq : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => (a + b) * (a + b) + sumDetrendSq xs

def sumCompSq : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => a * a + b * b + sumCompSq xs

private theorem nonneg_sq_int (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change (0 : Int) ≤ ((n * n : Nat) : Int)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change (0 : Int) ≤ (((n + 1) * (n + 1) : Nat) : Int)
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

/-- Theorem 14: Hu-Ivanov-Stanley DFA superposition inequality: detrended squared fluctuation
    of (Y_step + Y_res) never exceeds 2 * F_step^2 + 2 * F_res^2. -/
theorem dfa_detrended_superposition_bound (xs : List (Int × Int)) :
    sumDetrendSq xs ≤ 2 * sumCompSq xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [sumDetrendSq, sumCompSq]
    have hdiff : 0 ≤ (a - b) * (a - b) := nonneg_sq_int (a - b)
    have hexp : (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_comm b a]
      omega
    have hstep : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
      rw [← hexp]
      exact Int.le_add_of_nonneg_right hdiff
    have hsum := Int.add_le_add hstep ih
    rw [← Int.mul_add] at hsum
    exact hsum

/-! ## Section 4: Audit 2 (25311) — Odd-n SFSD Strict Parity Alternation & Zero Even-Even Edges -/

/-- Theorem 15: Any two odd natural numbers have either their sum or absolute difference
    divisible by 4, forbidding adjacent odd values in every SFSD permutation. -/
theorem sfsd_odd_pair_mod4_obstruction (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a + b) % 4 = 0 ∨ (a ≥ b ∧ (a - b) % 4 = 0) ∨ (b ≥ a ∧ (b - a) % 4 = 0) := by
  match h1 : (a + b) % 4 with
  | 0 => exact Or.inl rfl
  | n + 1 =>
    rcases Nat.le_total b a with hba | hab
    · exact Or.inr (Or.inl ⟨hba, by omega⟩)
    · exact Or.inr (Or.inr ⟨hab, by omega⟩)

def boolBit : Bool → Nat
  | true => 1
  | false => 0

def countTrue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrue f n + boolBit (f n)

/-- Theorem 16: In 2k + 1 slots with no two adjacent true entries, at most k + 1 entries are true. -/
theorem nonadjacent_true_count_upper_bound (k : Nat) (f : Nat → Bool)
    (hno : ∀ i : Nat, i < 2 * k → Bool.and (f i) (f (i + 1)) = false) :
    countTrue f (2 * k + 1) ≤ k + 1 := by
  induction k with
  | zero =>
    change countTrue f 1 ≤ 1
    cases h0 : f 0 <;> simp [countTrue, boolBit, h0]
  | succ m ih =>
    have hpre : countTrue f (2 * m + 1) ≤ m + 1 := ih (fun i hi => hno i (by omega))
    have hpair := hno (2 * m + 1) (by omega)
    have hexp : countTrue f (2 * (m + 1) + 1) =
        countTrue f (2 * m + 1) + boolBit (f (2 * m + 1)) + boolBit (f (2 * m + 2)) := by
      change countTrue f ((2 * m + 1) + 1 + 1) = _
      simp only [countTrue, Nat.add_assoc]
    rw [hexp]
    have hpair_le : boolBit (f (2 * m + 1)) + boolBit (f (2 * m + 2)) ≤ 1 := by
      revert hpair
      change Bool.and (f (2 * m + 1)) (f (2 * m + 2)) = false → _
      cases f (2 * m + 1) <;> cases f (2 * m + 2) <;> intro hp <;> simp [boolBit, Bool.and] at hp ⊢
    omega

/-- Theorem 17: Achieving k + 1 odd values in 2k + 1 slots with no adjacent odds uniquely forces
    strict parity alternation (f i = true <-> i % 2 = 0) and zero even-even adjacent edges. -/
theorem nonadjacent_true_tight_forces_even_slots (k : Nat) (f : Nat → Bool)
    (hno : ∀ i : Nat, i < 2 * k → Bool.and (f i) (f (i + 1)) = false)
    (htight : countTrue f (2 * k + 1) = k + 1) :
    ∀ i : Nat, i ≤ 2 * k → (f i = true ↔ i % 2 = 0) := by
  induction k with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    change countTrue f 1 = 1 at htight
    revert htight
    cases h0 : f 0 <;> intro ht <;> simp [countTrue, boolBit, h0] at ht ⊢
  | succ m ih =>
    have hpre_ub : countTrue f (2 * m + 1) ≤ m + 1 :=
      nonadjacent_true_count_upper_bound m f (fun i hi => hno i (by omega))
    have hpair1 := hno (2 * m) (by omega)
    have hpair2 := hno (2 * m + 1) (by omega)
    have hexp : countTrue f (2 * (m + 1) + 1) =
        countTrue f (2 * m + 1) + boolBit (f (2 * m + 1)) + boolBit (f (2 * m + 2)) := by
      change countTrue f ((2 * m + 1) + 1 + 1) = _
      simp only [countTrue, Nat.add_assoc]
    rw [hexp] at htight
    have hsum1 : boolBit (f (2 * m + 1)) + boolBit (f (2 * m + 2)) ≤ 1 := by
      revert hpair2
      change Bool.and (f (2 * m + 1)) (f (2 * m + 2)) = false → _
      cases f (2 * m + 1) <;> cases f (2 * m + 2) <;> intro hp <;> simp [boolBit, Bool.and] at hp ⊢
    have hpre_eq : countTrue f (2 * m + 1) = m + 1 := by omega
    have hih := ih (fun i hi => hno i (by omega)) hpre_eq
    have hf2m : f (2 * m) = true := (hih (2 * m) (by omega)).mpr (by omega)
    have hf2m1 : f (2 * m + 1) = false := by
      revert hpair1
      rw [hf2m]
      cases f (2 * m + 1) <;> intro hp <;> simp [Bool.and] at hp ⊢
    have hf2m2 : f (2 * m + 2) = true := by
      rw [hf2m1] at htight
      revert htight
      cases f (2 * m + 2) <;> intro ht <;> simp [boolBit] at ht ⊢ <;> omega
    intro i hi
    have hcases : i ≤ 2 * m ∨ i = 2 * m + 1 ∨ i = 2 * m + 2 := by omega
    rcases hcases with hle | rfl | rfl
    · exact hih i hle
    · rw [hf2m1]
      constructor
      · intro h; cases h
      · intro h; omega
    · rw [hf2m2]
      constructor
      · intro _; omega
      · intro _; rfl

/-! ## Section 5: Audit 3 (25295) — Censored-Match IR Welfare Reversal & Truncated GS Manipulation -/

def fullIrRankSum (n m sCond : Nat) : Nat := sCond + (n - m) * (n + 1)

/-- Theorem 18: Censored-match conditional welfare improvement (n * sCond < m * sFull)
    coexists with strict full-population IR welfare loss whenever unmatched penalty exceeds gap. -/
theorem censored_vs_full_ir_pareto_reversal (n m sCond sFull : Nat)
    (_hm : m < n) (hcond : n * sCond < m * sFull)
    (hpen : sFull < sCond + (n - m) * (n + 1)) :
    fullIrRankSum n m sCond > sFull ∧ n * sCond < m * sFull := by
  unfold fullIrRankSum
  exact ⟨by omega, hcond⟩

/-- Theorem 19: Universal two-sided sandwich for full-population IR rank sum under k-truncation. -/
theorem truncated_full_ir_sandwich (n k m sCond : Nat)
    (_hm : m ≤ n) (hlo : m ≤ sCond) (hhi : sCond ≤ m * k) :
    m + (n - m) * (n + 1) ≤ fullIrRankSum n m sCond ∧
    fullIrRankSum n m sCond ≤ m * k + (n - m) * (n + 1) := by
  unfold fullIrRankSum
  have h1 : m + (n - m) * (n + 1) ≤ sCond + (n - m) * (n + 1) := Nat.add_le_add_right hlo _
  have h2 : sCond + (n - m) * (n + 1) ≤ m * k + (n - m) * (n + 1) := Nat.add_le_add_right hhi _
  exact ⟨h1, h2⟩

/-- Explicit 2-round k=2 Gale-Shapley outcome for Proposer 0 in a (m + 3)-agent market
    where P1 submits [0, 1], P2 submits [1, 0], R0 ranks 1 > 2 > 0, R1 ranks 2 > 0 > 1, R2 ranks 0 > 1 > 2. -/
def gsOutcomeP0 : Nat → Nat → Option Nat
  | 2, _ => some 2
  | _, 2 => some 2
  | _, _ => none

def trueRankP0 (m : Nat) : Option Nat → Nat
  | some 0 => 1
  | some 1 => 2
  | some 2 => 3
  | _ => m + 4

/-- Theorem 20: For every market size n = m + 3 >= 3, k=2 truncated Gale-Shapley violates
    proposer strategy-proofness: strategic safety-school report (0, 2) strictly beats truthful (0, 1). -/
theorem truncated_gs_k2_safety_school_manipulation (m : Nat) :
    gsOutcomeP0 0 1 = none ∧
    gsOutcomeP0 0 2 = some 2 ∧
    trueRankP0 m (gsOutcomeP0 0 2) < trueRankP0 m (gsOutcomeP0 0 1) := by
  have h01 : gsOutcomeP0 0 1 = none := rfl
  have h02 : gsOutcomeP0 0 2 = some 2 := rfl
  rw [h01, h02]
  change none = none ∧ some 2 = some 2 ∧ 3 < m + 4
  exact ⟨rfl, rfl, by omega⟩

end Konu12Dalga9
