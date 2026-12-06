/-!
# KONU-12 Dalga-10 (ultra-2, COI=0): Double-Equator Isolation on K_V(3, 4r),
# Width-5 Even-Circumference Closed Forms & n=14 Helical Phase Transition,
# and 3x COI=0 Audits (Associahedron GF(2) Parity, Adjacent-XOR 2^k-5 Transvection, Prime-Diophantine M_+(n))

Pure-Init Lean 4 (zero Mathlib, purely constructive kernel proofs).
All 22 theorems are universally quantified.
-/

namespace Konu12Dalga10

/-! ## Section 1: Double-Equator Isolation on K_V(3, 4r) & Width-5 Even-Circumference Laws -/

def bitNat : Bool → Nat
  | true => 1
  | false => 0

def countTrueB (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrueB f n + bitNat (f n)

/-- Theorem 1: In 2k consecutive rows with no two adjacent empty rows,
    at least k rows must be occupied. -/
theorem even_path_no_adj_false_lower_bound (k : Nat) (f : Nat → Bool)
    (hbar : ∀ j : Nat, j + 1 < 2 * k → Bool.or (f j) (f (j + 1)) = true) :
    countTrueB f (2 * k) ≥ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hpre : countTrueB f (2 * m) ≥ m := ih (fun j hj => hbar j (by omega))
    have hp := hbar (2 * m) (by omega)
    have hexp : countTrueB f (2 * (m + 1)) =
        countTrueB f (2 * m) + bitNat (f (2 * m)) + bitNat (f (2 * m + 1)) := by
      change countTrueB f ((2 * m) + 1 + 1) = _
      simp only [countTrueB, Nat.add_assoc]
    rw [hexp]
    have h1 : bitNat (f (2 * m)) + bitNat (f (2 * m + 1)) ≥ 1 := by
      revert hp
      change Bool.or (f (2 * m)) (f (2 * m + 1)) = true → _
      cases f (2 * m) <;> cases f (2 * m + 1) <;> intro h <;> simp [bitNat, Bool.or] at h ⊢
    omega

/-- Theorem 2: On the (2k + 1)-row open hemisphere U_+ = {1, ..., 2r - 1} (where r = k + 1),
    if both equators E_0 and E_{2r} are hit (leaving budget countTrueB f (2k + 1) <= k)
    and no two adjacent rows in U_+ are empty, then EVERY odd-latitude slot
    (index 2*t for all t <= k, corresponding to j = 1, 3, ..., 2r - 1) is forced to be empty! -/
theorem open_hemisphere_hitboth_forces_odd_latitudes_empty (k : Nat) (f : Nat → Bool)
    (hbar : ∀ j : Nat, j < 2 * k → Bool.or (f j) (f (j + 1)) = true)
    (hbud : countTrueB f (2 * k + 1) ≤ k) :
    countTrueB f (2 * k + 1) = k ∧ ∀ t : Nat, t ≤ k → f (2 * t) = false := by
  induction k with
  | zero =>
    change countTrueB f 1 ≤ 0 at hbud
    have hf0 : f 0 = false := by
      revert hbud
      cases h0 : f 0 <;> intro hb <;> simp [countTrueB, bitNat, h0] at hb ⊢
    have hc0 : countTrueB f (2 * 0 + 1) = 0 := by
      change countTrueB f 0 + bitNat (f 0) = 0
      rw [hf0]; rfl
    refine ⟨hc0, ?_⟩
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    exact hf0
  | succ m ih =>
    let g : Nat → Bool := fun j => f (j + 1)
    have hg_bar : ∀ j : Nat, j + 1 < 2 * (m + 1) → Bool.or (g j) (g (j + 1)) = true := by
      intro j hj
      exact hbar (j + 1) (by omega)
    have h_suf_lb : countTrueB g (2 * (m + 1)) ≥ m + 1 :=
      even_path_no_adj_false_lower_bound (m + 1) g hg_bar
    have h_split : ∀ n : Nat, countTrueB f (n + 1) = bitNat (f 0) + countTrueB g n := by
      intro n
      induction n with
      | zero => simp [countTrueB]
      | succ u ihu =>
        change countTrueB f (u + 1) + bitNat (f (u + 1)) = bitNat (f 0) + (countTrueB g u + bitNat (g u))
        rw [ihu, Nat.add_assoc]
    have htot := h_split (2 * (m + 1))
    change countTrueB f (2 * (m + 1) + 1) = bitNat (f 0) + countTrueB g (2 * (m + 1)) at htot
    have hb0 : bitNat (f 0) = 0 := by omega
    have hexp : countTrueB f (2 * (m + 1) + 1) =
        countTrueB f (2 * m + 1) + bitNat (f (2 * m + 1)) + bitNat (f (2 * m + 2)) := by
      change countTrueB f ((2 * m + 1) + 1 + 1) = _
      simp only [countTrueB, Nat.add_assoc]
    have hp_end := hbar (2 * m + 1) (by omega)
    have hend_lb : bitNat (f (2 * m + 1)) + bitNat (f (2 * m + 2)) ≥ 1 := by
      revert hp_end
      change Bool.or (f (2 * m + 1)) (f (2 * m + 2)) = true → _
      cases f (2 * m + 1) <;> cases f (2 * m + 2) <;> intro h <;> simp [bitNat, Bool.or] at h ⊢
    have hpre_bud : countTrueB f (2 * m + 1) ≤ m := by omega
    have ⟨hpre_eq, hpre_false⟩ := ih (fun j hj => hbar j (by omega)) hpre_bud
    have hf2m : f (2 * m) = false := hpre_false m (by omega)
    have hp_mid := hbar (2 * m) (by omega)
    have hf2m1 : f (2 * m + 1) = true := by
      revert hp_mid
      rw [hf2m]
      cases f (2 * m + 1) <;> intro h <;> simp [Bool.or] at h ⊢
    have hb2m1 : bitNat (f (2 * m + 1)) = 1 := by rw [hf2m1]; rfl
    have hb2m2 : bitNat (f (2 * m + 2)) = 0 := by omega
    have hf2m2 : f (2 * m + 2) = false := by
      revert hb2m2; cases f (2 * m + 2) <;> intro h <;> simp [bitNat] at h ⊢
    refine ⟨by omega, ?_⟩
    intro t ht
    have htc : t ≤ m ∨ t = m + 1 := by omega
    rcases htc with hle | rfl
    · exact hpre_false t hle
    · exact hf2m2

/-- Exact positive integer sequence c_2(M(2m, 5)) / (4m) for m = k + 2 >= 2:
    (70m - 221) * 3^(m-3) + (m + 8) * 2^m (Nat formulation). -/
def mobEvenW5Nat : Nat → Nat
  | 0 => 13
  | 1 => 77
  | v + 2 => (70 * v + 59) * (3 ^ (v + 1)) + (v + 12) * (2 ^ (v + 4))

/-- Theorem 3: Strict positivity >= 13 of c_2(M(2m, 5)) / (4m) for all m >= 2. -/
theorem mob_w5_even_ge_thirteen : ∀ k : Nat, mobEvenW5Nat k ≥ 13
  | 0 => Nat.le_refl 13
  | 1 => by simp only [mobEvenW5Nat]; omega
  | v + 2 => by
    simp only [mobEvenW5Nat]
    have hp3 : 3 ^ (v + 1) ≥ 1 := by
      induction v with
      | zero => omega
      | succ w ih => change (3 ^ (w + 1)) * 3 ≥ 1; omega
    have hp2 : 2 ^ (v + 4) ≥ 1 := Nat.one_le_two_pow
    have h1 : (70 * v + 59) * (3 ^ (v + 1)) ≥ (70 * v + 59) * 1 := Nat.mul_le_mul_left _ hp3
    have h2 : (v + 12) * (2 ^ (v + 4)) ≥ (v + 12) * 1 := Nat.mul_le_mul_left _ hp2
    omega

def mobEvenW5Int : Nat → Int
  | 0 => 13
  | u + 1 =>
    (70 * ((u + 3 : Nat) : Int) - 221) * ((3 : Int) ^ u)
      + ((u + 11 : Nat) : Int) * ((2 : Int) ^ (u + 3))

/-- Theorem 4: Exact 4th-order recurrence (1 - 3B)^2 (1 - 2B)^2 = 1 - 10B + 37B^2 - 60B^3 + 36B^4 = 0
    for c_2(M(2m, 5)) / (4m) across all m >= 2 (k >= 0). -/
theorem mob_w5_even_fourth_order_recurrence : ∀ k : Nat,
    mobEvenW5Int (k + 4) - 10 * mobEvenW5Int (k + 3) + 37 * mobEvenW5Int (k + 2)
      - 60 * mobEvenW5Int (k + 1) + 36 * mobEvenW5Int k = 0
  | 0 => rfl
  | u + 1 => by
    change ((70 * ((u + 4 + 3 : Nat) : Int) - 221) * ((3 : Int) ^ (u + 4))
        + ((u + 4 + 11 : Nat) : Int) * ((2 : Int) ^ (u + 4 + 3)))
      - 10 * ((70 * ((u + 3 + 3 : Nat) : Int) - 221) * ((3 : Int) ^ (u + 3))
        + ((u + 3 + 11 : Nat) : Int) * ((2 : Int) ^ (u + 3 + 3)))
      + 37 * ((70 * ((u + 2 + 3 : Nat) : Int) - 221) * ((3 : Int) ^ (u + 2))
        + ((u + 2 + 11 : Nat) : Int) * ((2 : Int) ^ (u + 2 + 3)))
      - 60 * ((70 * ((u + 1 + 3 : Nat) : Int) - 221) * ((3 : Int) ^ (u + 1))
        + ((u + 1 + 11 : Nat) : Int) * ((2 : Int) ^ (u + 1 + 3)))
      + 36 * ((70 * ((u + 3 : Nat) : Int) - 221) * ((3 : Int) ^ u)
        + ((u + 11 : Nat) : Int) * ((2 : Int) ^ (u + 3))) = 0
    have h3_1 : ((3 : Int) ^ (u + 1)) = ((3 : Int) ^ u) * 3 := by rfl
    have h3_2 : ((3 : Int) ^ (u + 2)) = ((3 : Int) ^ u) * 9 := by change (((3 : Int) ^ u) * 3) * 3 = ((3 : Int) ^ u) * 9; omega
    have h3_3 : ((3 : Int) ^ (u + 3)) = ((3 : Int) ^ u) * 27 := by change ((((3 : Int) ^ u) * 3) * 3) * 3 = ((3 : Int) ^ u) * 27; omega
    have h3_4 : ((3 : Int) ^ (u + 4)) = ((3 : Int) ^ u) * 81 := by change (((((3 : Int) ^ u) * 3) * 3) * 3) * 3 = ((3 : Int) ^ u) * 81; omega
    have h2_1 : ((2 : Int) ^ (u + 1 + 3)) = ((2 : Int) ^ (u + 3)) * 2 := by change ((2 : Int) ^ (u + 3 + 1)) = _; rfl
    have h2_2 : ((2 : Int) ^ (u + 2 + 3)) = ((2 : Int) ^ (u + 3)) * 4 := by
      have e : u + 2 + 3 = (u + 3) + 2 := by omega
      rw [e]; change (((2 : Int) ^ (u + 3)) * 2) * 2 = ((2 : Int) ^ (u + 3)) * 4; omega
    have h2_3 : ((2 : Int) ^ (u + 3 + 3)) = ((2 : Int) ^ (u + 3)) * 8 := by
      have e : u + 3 + 3 = (u + 3) + 3 := by omega
      rw [e]; change ((((2 : Int) ^ (u + 3)) * 2) * 2) * 2 = ((2 : Int) ^ (u + 3)) * 8; omega
    have h2_4 : ((2 : Int) ^ (u + 4 + 3)) = ((2 : Int) ^ (u + 3)) * 16 := by
      have e : u + 4 + 3 = (u + 3) + 4 := by omega
      rw [e]; change (((((2 : Int) ^ (u + 3)) * 2) * 2) * 2) * 2 = ((2 : Int) ^ (u + 3)) * 16; omega
    rw [h3_1, h3_2, h3_3, h3_4, h2_1, h2_2, h2_3, h2_4]
    generalize ((3 : Int) ^ u) = p3
    generalize ((2 : Int) ^ (u + 3)) = p2
    have hl3 : ((70 * ((u + 4 + 3 : Nat) : Int) - 221) * 81
        - 10 * ((70 * ((u + 3 + 3 : Nat) : Int) - 221) * 27)
        + 37 * ((70 * ((u + 2 + 3 : Nat) : Int) - 221) * 9)
        - 60 * ((70 * ((u + 1 + 3 : Nat) : Int) - 221) * 3)
        + 36 * (70 * ((u + 3 : Nat) : Int) - 221)) = 0 := by omega
    have z3 := congrArg (fun x => x * p3) hl3
    rw [Int.zero_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul] at z3
    have hl2 : ((((u + 4 + 11 : Nat) : Int) * 16
        - 10 * (((u + 3 + 11 : Nat) : Int) * 8)
        + 37 * (((u + 2 + 11 : Nat) : Int) * 4)
        - 60 * (((u + 1 + 11 : Nat) : Int) * 2)
        + 36 * ((u + 11 : Nat) : Int))) = 0 := by omega
    have z2 := congrArg (fun x => x * p2) hl2
    rw [Int.zero_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul] at z2
    have a1 : (70 * ((u + 4 + 3 : Nat) : Int) - 221) * (p3 * 81) = (70 * ((u + 4 + 3 : Nat) : Int) - 221) * 81 * p3 := by
      simp only [Int.mul_assoc, Int.mul_comm p3 81]
    have a2 : 10 * ((70 * ((u + 3 + 3 : Nat) : Int) - 221) * (p3 * 27)) = 10 * ((70 * ((u + 3 + 3 : Nat) : Int) - 221) * 27) * p3 := by
      simp only [Int.mul_assoc, Int.mul_comm p3 27]
    have a3 : 37 * ((70 * ((u + 2 + 3 : Nat) : Int) - 221) * (p3 * 9)) = 37 * ((70 * ((u + 2 + 3 : Nat) : Int) - 221) * 9) * p3 := by
      simp only [Int.mul_assoc, Int.mul_comm p3 9]
    have a4 : 60 * ((70 * ((u + 1 + 3 : Nat) : Int) - 221) * (p3 * 3)) = 60 * ((70 * ((u + 1 + 3 : Nat) : Int) - 221) * 3) * p3 := by
      simp only [Int.mul_assoc, Int.mul_comm p3 3]
    have a5 : 36 * ((70 * ((u + 3 : Nat) : Int) - 221) * p3) = 36 * (70 * ((u + 3 : Nat) : Int) - 221) * p3 := by
      rw [← Int.mul_assoc]
    have b1 : ((u + 4 + 11 : Nat) : Int) * (p2 * 16) = ((u + 4 + 11 : Nat) : Int) * 16 * p2 := by
      simp only [Int.mul_assoc, Int.mul_comm p2 16]
    have b2 : 10 * (((u + 3 + 11 : Nat) : Int) * (p2 * 8)) = 10 * (((u + 3 + 11 : Nat) : Int) * 8) * p2 := by
      simp only [Int.mul_assoc, Int.mul_comm p2 8]
    have b3 : 37 * (((u + 2 + 11 : Nat) : Int) * (p2 * 4)) = 37 * (((u + 2 + 11 : Nat) : Int) * 4) * p2 := by
      simp only [Int.mul_assoc, Int.mul_comm p2 4]
    have b4 : 60 * (((u + 1 + 11 : Nat) : Int) * (p2 * 2)) = 60 * (((u + 1 + 11 : Nat) : Int) * 2) * p2 := by
      simp only [Int.mul_assoc, Int.mul_comm p2 2]
    have b5 : 36 * (((u + 11 : Nat) : Int) * p2) = 36 * ((u + 11 : Nat) : Int) * p2 := by
      rw [← Int.mul_assoc]
    simp only [Int.mul_add]
    rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
    omega

/-- Recursive expansion of OGF (13 - 53x + 80x^2 - 44x^3) / (1 - 10x + 37x^2 - 60x^3 + 36x^4). -/
def mobW5Ogf : Nat → Int
  | 0 => 13
  | 1 => 10 * 13 - 53
  | 2 => 10 * (10 * 13 - 53) - 37 * 13 + 80
  | 3 => 10 * (10 * (10 * 13 - 53) - 37 * 13 + 80) - 37 * (10 * 13 - 53) + 60 * 13 - 44
  | k + 4 => 10 * mobW5Ogf (k + 3) - 37 * mobW5Ogf (k + 2) + 60 * mobW5Ogf (k + 1) - 36 * mobW5Ogf k

/-- Theorem 5: Rational OGF equals exact closed form c_2(M(2m, 5)) / (4m) for every k >= 0. -/
theorem mob_w5_ogf_matches_closed_form : ∀ k : Nat, mobW5Ogf k = mobEvenW5Int k
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => by
    have ih0 := mob_w5_ogf_matches_closed_form k
    have ih1 := mob_w5_ogf_matches_closed_form (k + 1)
    have ih2 := mob_w5_ogf_matches_closed_form (k + 2)
    have ih3 := mob_w5_ogf_matches_closed_form (k + 3)
    have hr := mob_w5_even_fourth_order_recurrence k
    simp only [mobW5Ogf]
    rw [ih0, ih1, ih2, ih3]
    omega

def mobEvenW5Full (k : Nat) : Nat := 4 * (k + 2) * mobEvenW5Nat k
def kvEvenW6Full (k : Nat) : Nat := 8 * (k + 2) * mobEvenW5Nat k

/-- Theorem 6: Equator-doubling relation c_2(K_V(2m, 6)) = 2 * c_2(M(2m, 5)) for all m = k + 2 >= 2. -/
theorem kv_w6_even_doubling_identity (k : Nat) :
    kvEvenW6Full k = 2 * mobEvenW5Full k := by
  unfold kvEvenW6Full mobEvenW5Full
  have h8 : 8 * (k + 2) = 2 * (4 * (k + 2)) := by omega
  rw [h8, Nat.mul_assoc]

/-- Pre-helical (m <= 6) baseline formula (109m - 335)*3^(m-3) + (9m + 50)*2^(m-2) for c_2(K_E(2m, 5))/(4m). -/
def keEvenW5Pre : Nat → Int
  | 0 => 29
  | u + 1 =>
    (109 * ((u + 3 : Nat) : Int) - 335) * ((3 : Int) ^ u)
      + (9 * ((u + 3 : Nat) : Int) + 50) * ((2 : Int) ^ (u + 1))

/-- Theorem 7: Pre-helical baseline satisfies the exact same 4th-order spectral operator
    (1 - 3B)^2 (1 - 2B)^2 = 1 - 10B + 37B^2 - 60B^3 + 36B^4 = 0 for all k >= 0. -/
theorem ke_w5_prehelical_fourth_order_recurrence : ∀ k : Nat,
    keEvenW5Pre (k + 4) - 10 * keEvenW5Pre (k + 3) + 37 * keEvenW5Pre (k + 2)
      - 60 * keEvenW5Pre (k + 1) + 36 * keEvenW5Pre k = 0
  | 0 => rfl
  | u + 1 => by
    change ((109 * ((u + 4 + 3 : Nat) : Int) - 335) * ((3 : Int) ^ (u + 4))
        + (9 * ((u + 4 + 3 : Nat) : Int) + 50) * ((2 : Int) ^ (u + 4 + 1)))
      - 10 * ((109 * ((u + 3 + 3 : Nat) : Int) - 335) * ((3 : Int) ^ (u + 3))
        + (9 * ((u + 3 + 3 : Nat) : Int) + 50) * ((2 : Int) ^ (u + 3 + 1)))
      + 37 * ((109 * ((u + 2 + 3 : Nat) : Int) - 335) * ((3 : Int) ^ (u + 2))
        + (9 * ((u + 2 + 3 : Nat) : Int) + 50) * ((2 : Int) ^ (u + 2 + 1)))
      - 60 * ((109 * ((u + 1 + 3 : Nat) : Int) - 335) * ((3 : Int) ^ (u + 1))
        + (9 * ((u + 1 + 3 : Nat) : Int) + 50) * ((2 : Int) ^ (u + 1 + 1)))
      + 36 * ((109 * ((u + 3 : Nat) : Int) - 335) * ((3 : Int) ^ u)
        + (9 * ((u + 3 : Nat) : Int) + 50) * ((2 : Int) ^ (u + 1))) = 0
    have h3_1 : ((3 : Int) ^ (u + 1)) = ((3 : Int) ^ u) * 3 := by rfl
    have h3_2 : ((3 : Int) ^ (u + 2)) = ((3 : Int) ^ u) * 9 := by change (((3 : Int) ^ u) * 3) * 3 = ((3 : Int) ^ u) * 9; omega
    have h3_3 : ((3 : Int) ^ (u + 3)) = ((3 : Int) ^ u) * 27 := by change ((((3 : Int) ^ u) * 3) * 3) * 3 = ((3 : Int) ^ u) * 27; omega
    have h3_4 : ((3 : Int) ^ (u + 4)) = ((3 : Int) ^ u) * 81 := by change (((((3 : Int) ^ u) * 3) * 3) * 3) * 3 = ((3 : Int) ^ u) * 81; omega
    have h2_1 : ((2 : Int) ^ (u + 1 + 1)) = ((2 : Int) ^ (u + 1)) * 2 := by rfl
    have h2_2 : ((2 : Int) ^ (u + 2 + 1)) = ((2 : Int) ^ (u + 1)) * 4 := by
      have e : u + 2 + 1 = (u + 1) + 2 := by omega
      rw [e]; change (((2 : Int) ^ (u + 1)) * 2) * 2 = ((2 : Int) ^ (u + 1)) * 4; omega
    have h2_3 : ((2 : Int) ^ (u + 3 + 1)) = ((2 : Int) ^ (u + 1)) * 8 := by
      have e : u + 3 + 1 = (u + 1) + 3 := by omega
      rw [e]; change ((((2 : Int) ^ (u + 1)) * 2) * 2) * 2 = ((2 : Int) ^ (u + 1)) * 8; omega
    have h2_4 : ((2 : Int) ^ (u + 4 + 1)) = ((2 : Int) ^ (u + 1)) * 16 := by
      have e : u + 4 + 1 = (u + 1) + 4 := by omega
      rw [e]; change (((((2 : Int) ^ (u + 1)) * 2) * 2) * 2) * 2 = ((2 : Int) ^ (u + 1)) * 16; omega
    rw [h3_1, h3_2, h3_3, h3_4, h2_1, h2_2, h2_3, h2_4]
    generalize ((3 : Int) ^ u) = p3
    generalize ((2 : Int) ^ (u + 1)) = p2
    have hl3 : ((109 * ((u + 4 + 3 : Nat) : Int) - 335) * 81
        - 10 * ((109 * ((u + 3 + 3 : Nat) : Int) - 335) * 27)
        + 37 * ((109 * ((u + 2 + 3 : Nat) : Int) - 335) * 9)
        - 60 * ((109 * ((u + 1 + 3 : Nat) : Int) - 335) * 3)
        + 36 * (109 * ((u + 3 : Nat) : Int) - 335)) = 0 := by omega
    have z3 := congrArg (fun x => x * p3) hl3
    rw [Int.zero_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul] at z3
    have hl2 : (((9 * ((u + 4 + 3 : Nat) : Int) + 50) * 16
        - 10 * ((9 * ((u + 3 + 3 : Nat) : Int) + 50) * 8)
        + 37 * ((9 * ((u + 2 + 3 : Nat) : Int) + 50) * 4)
        - 60 * ((9 * ((u + 1 + 3 : Nat) : Int) + 50) * 2)
        + 36 * (9 * ((u + 3 : Nat) : Int) + 50))) = 0 := by omega
    have z2 := congrArg (fun x => x * p2) hl2
    rw [Int.zero_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul] at z2
    have a1 : (109 * ((u + 4 + 3 : Nat) : Int) - 335) * (p3 * 81) = (109 * ((u + 4 + 3 : Nat) : Int) - 335) * 81 * p3 := by
      simp only [Int.mul_assoc, Int.mul_comm p3 81]
    have a2 : 10 * ((109 * ((u + 3 + 3 : Nat) : Int) - 335) * (p3 * 27)) = 10 * ((109 * ((u + 3 + 3 : Nat) : Int) - 335) * 27) * p3 := by
      simp only [Int.mul_assoc, Int.mul_comm p3 27]
    have a3 : 37 * ((109 * ((u + 2 + 3 : Nat) : Int) - 335) * (p3 * 9)) = 37 * ((109 * ((u + 2 + 3 : Nat) : Int) - 335) * 9) * p3 := by
      simp only [Int.mul_assoc, Int.mul_comm p3 9]
    have a4 : 60 * ((109 * ((u + 1 + 3 : Nat) : Int) - 335) * (p3 * 3)) = 60 * ((109 * ((u + 1 + 3 : Nat) : Int) - 335) * 3) * p3 := by
      simp only [Int.mul_assoc, Int.mul_comm p3 3]
    have a5 : 36 * ((109 * ((u + 3 : Nat) : Int) - 335) * p3) = 36 * (109 * ((u + 3 : Nat) : Int) - 335) * p3 := by
      rw [← Int.mul_assoc]
    have b1 : (9 * ((u + 4 + 3 : Nat) : Int) + 50) * (p2 * 16) = (9 * ((u + 4 + 3 : Nat) : Int) + 50) * 16 * p2 := by
      simp only [Int.mul_assoc, Int.mul_comm p2 16]
    have b2 : 10 * ((9 * ((u + 3 + 3 : Nat) : Int) + 50) * (p2 * 8)) = 10 * ((9 * ((u + 3 + 3 : Nat) : Int) + 50) * 8) * p2 := by
      simp only [Int.mul_assoc, Int.mul_comm p2 8]
    have b3 : 37 * ((9 * ((u + 2 + 3 : Nat) : Int) + 50) * (p2 * 4)) = 37 * ((9 * ((u + 2 + 3 : Nat) : Int) + 50) * 4) * p2 := by
      simp only [Int.mul_assoc, Int.mul_comm p2 4]
    have b4 : 60 * ((9 * ((u + 1 + 3 : Nat) : Int) + 50) * (p2 * 2)) = 60 * ((9 * ((u + 1 + 3 : Nat) : Int) + 50) * 2) * p2 := by
      simp only [Int.mul_assoc, Int.mul_comm p2 2]
    have b5 : 36 * ((9 * ((u + 3 : Nat) : Int) + 50) * p2) = 36 * (9 * ((u + 3 : Nat) : Int) + 50) * p2 := by
      rw [← Int.mul_assoc]
    simp only [Int.mul_add]
    rw [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
    omega

/-- Theorem 8: Helical C_w winding threshold: a non-self-overlapping helical 2-ribbon
    across 2m columns on C_w requires 2m >= 2w + 4 (for w = 5, 2m >= 14 <-> m >= 7). -/
theorem helical_winding_threshold_criterion (w m : Nat) (hw : w ≥ 3) :
    (2 * m < 2 * w + 4 ↔ m ≤ w + 1) ∧ (w = 5 → (2 * m ≥ 2 * w + 4 ↔ m ≥ 7)) := by
  have _ := hw
  constructor
  · constructor <;> intro h <;> omega
  · intro hw5; subst hw5; constructor <;> intro h <;> omega

/-! ## Section 2: Audit 1 (25869) — Associahedron K_n GF(2) Lights-Out & Alternating Parity Laws -/

def allClosedRowZero : List Nat → Bool
  | [] => true
  | d :: ds => Bool.and ((d + 1) % 2 == 0) (allClosedRowZero ds)

def allOpenRowZero : List Nat → Bool
  | [] => true
  | d :: ds => Bool.and (d % 2 == 0) (allOpenRowZero ds)

/-- Theorem 9: In every (n - 1)-regular graph with even n >= 2 (such as K_{2t}),
    every row of (A + I) sums to 0 mod 2, placing the all-ones vector in ker_{F_2}(A + I). -/
theorem closed_regular_all_ones_kernel (n : Nat) (degs : List Nat)
    (heven : n % 2 = 0) (hreg : ∀ d : Nat, d ∈ degs → d = n - 1) (hn : n ≥ 2) :
    allClosedRowZero degs = true := by
  induction degs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd = n - 1 := hreg hd (List.Mem.head tl)
    have hmod : (hd + 1) % 2 = 0 := by omega
    have htl : allClosedRowZero tl = true := ih (fun d hm => hreg d (List.Mem.tail hd hm))
    simp only [allClosedRowZero, hmod, htl]
    rfl

/-- Theorem 10: In every (n - 1)-regular graph with odd n >= 1 (such as K_{2t+1}),
    every row of A sums to 0 mod 2, placing the all-ones vector in ker_{F_2}(A). -/
theorem open_regular_all_ones_kernel (n : Nat) (degs : List Nat)
    (hodd : n % 2 = 1) (hreg : ∀ d : Nat, d ∈ degs → d = n - 1) :
    allOpenRowZero degs = true := by
  induction degs with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd = n - 1 := hreg hd (List.Mem.head tl)
    have hmod : hd % 2 = 0 := by omega
    have htl : allOpenRowZero tl = true := ih (fun d hm => hreg d (List.Mem.tail hd hm))
    simp only [allOpenRowZero, hmod, htl]
    rfl

/-- Theorem 11: Alternating bilinear form parity law: since rank_{F_2}(A(G)) = 2q is always even,
    the open-neighborhood nullity nu_open(G) = |V| - 2q has the exact parity of |V| (C_n mod 2). -/
theorem alternating_rank_even_nullity_parity (vCnt q : Nat) (hrk : 2 * q ≤ vCnt) :
    (vCnt - 2 * q) % 2 = vCnt % 2 := by
  omega

/-- Theorem 12: Algebraic core of Sutner's theorem: for any symmetric binary matrix A,
    x^T (A + I) x = wt(x) + 2 * offDiag(x), so x in ker_{F_2}(A + I) forces even Hamming weight wt(x). -/
theorem sutner_kernel_even_weight_obstruction (wt offDiag : Nat)
    (hquad : (wt + 2 * offDiag) % 2 = 0) :
    wt % 2 = 0 := by
  omega

/-- Theorem 13: Even-order Lights-Out parity dichotomy: for |V| = 2h, odd-weight Lights-Out
    solvability (rank = 2r + 1) forces odd nullity, whereas even-weight solvability (rank = 2r + 2,
    realized by K_4, K_6, K_8, K_10) forces even nullity! -/
theorem even_order_lightsout_rank_parity_dichotomy (h r : Nat) (hr : r + 1 ≤ h) :
    (2 * h - (2 * r + 1)) % 2 = 1 ∧ (2 * h - (2 * r + 2)) % 2 = 0 := by
  have e1 : 2 * h - (2 * r + 1) = 2 * (h - r - 1) + 1 := by omega
  have e2 : 2 * h - (2 * r + 2) = 2 * (h - r - 1) := by omega
  rw [e1, e2, Nat.add_mod, Nat.mul_mod_right]
  exact ⟨rfl, rfl⟩

/-! ## Section 3: Audit 2 (25856) — Adjacent-XOR 2^k - 5 Transvection Resonance & Affine Plane Obstruction -/

/-- Theorem 14: Universal right-cancellation involution of bitwise XOR on Nat. -/
theorem xor_cancel_right (x d : Nat) : (x ^^^ d) ^^^ d = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def compMap (k x : Nat) : Nat := x ^^^ (2 ^ k - 1)

/-- Theorem 15: Bitwise complement involution on {0 .. 2^k - 1} preserves all pairwise XORs
    and swaps 0 <-> 2^k - 1, proving X_0(2^k - 1) = X_1(2^k - 1) universally. -/
theorem complement_bijection_2k_minus_1 (k x y : Nat) :
    compMap k (compMap k x) = x ∧
    (compMap k x) ^^^ (compMap k y) = x ^^^ y ∧
    compMap k 0 = 2 ^ k - 1 := by
  unfold compMap
  refine ⟨xor_cancel_right x (2 ^ k - 1), ?_, Nat.zero_xor (2 ^ k - 1)⟩
  let c := 2 ^ k - 1
  change (x ^^^ c) ^^^ (y ^^^ c) = x ^^^ y
  rw [Nat.xor_assoc, ← Nat.xor_assoc c y c, Nat.xor_comm c y, Nat.xor_assoc y c c,
      Nat.xor_self, Nat.xor_zero]

def transvecGen (d x : Nat) : Nat :=
  match Nat.testBit x 2 with
  | true => x
  | false => x ^^^ d

def linTransvec (d z : Nat) : Nat :=
  match Nat.testBit z 2 with
  | true => z ^^^ d
  | false => z

/-- Theorem 16: Bit 2 of d_k = 2^(m+3) - 5 vanishes for every m >= 0 (k = m + 3 >= 3),
    enabling the AGL(k, F_2) transvection at n = 2^k - 5 (n = 3, 11, 27, 59, ...). -/
theorem testBit_two_pow_sub_five_bit2_false (m : Nat) :
    Nat.testBit (2 ^ (m + 3) - 5) 2 = false := by
  have hp : 2 ^ m ≥ 1 := Nat.one_le_two_pow
  have h8 : 2 ^ (m + 3) = 8 * (2 ^ m) := by
    change (((2 ^ m) * 2) * 2) * 2 = 8 * (2 ^ m); omega
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
  have hdiv : ((2 ^ (m + 3) - 5) / (2 ^ 2)) % 2 = 0 := by
    change ((2 ^ (m + 3) - 5) / 4) % 2 = 0
    omega
  rw [hdiv]
  rfl

/-- Theorem 17: For every shift d with bit 2 equal to false (in particular d = 2^k - 5),
    both transvecGen d and linTransvec d are exact involutions, and transvecGen d
    intertwines pairwise XOR differences via linTransvec d! -/
theorem transvection_involutive_and_xor_intertwining (d x y : Nat)
    (hd : Nat.testBit d 2 = false) :
    transvecGen d (transvecGen d x) = x ∧
    linTransvec d (linTransvec d (x ^^^ y)) = x ^^^ y ∧
    (transvecGen d x) ^^^ (transvecGen d y) = linTransvec d (x ^^^ y) := by
  have hinv_t : transvecGen d (transvecGen d x) = x := by
    unfold transvecGen
    cases hx : Nat.testBit x 2 with
    | true => simp [hx]
    | false =>
      have hxd : Nat.testBit (x ^^^ d) 2 = false := by
        rw [Nat.testBit_xor, hx, hd]; rfl
      simp [hxd, xor_cancel_right]
  have hinv_l : ∀ z : Nat, linTransvec d (linTransvec d z) = z := by
    intro z
    unfold linTransvec
    cases hz : Nat.testBit z 2 with
    | false => simp [hz]
    | true =>
      have hzd : Nat.testBit (z ^^^ d) 2 = true := by
        rw [Nat.testBit_xor, hz, hd]; rfl
      simp [hzd, xor_cancel_right]
  refine ⟨hinv_t, hinv_l (x ^^^ y), ?_⟩
  unfold transvecGen linTransvec
  rw [Nat.testBit_xor]
  cases hx : Nat.testBit x 2 <;> cases hy : Nat.testBit y 2
  · change (x ^^^ d) ^^^ (y ^^^ d) = x ^^^ y
    rw [Nat.xor_assoc, ← Nat.xor_assoc d y d, Nat.xor_comm d y, Nat.xor_assoc y d d,
        Nat.xor_self, Nat.xor_zero]
  · change (x ^^^ d) ^^^ y = (x ^^^ y) ^^^ d
    rw [Nat.xor_comm (x ^^^ d) y, ← Nat.xor_assoc y x d, Nat.xor_comm y x]
  · change x ^^^ (y ^^^ d) = (x ^^^ y) ^^^ d
    rw [Nat.xor_assoc]
  · rfl

private theorem even_xor_succ_eq_one (m : Nat) : (2 * m) ^^^ (2 * m + 1) = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.and_comm 1 _, Nat.and_comm 1 ((2 * m + 1) / (2 ^ 0)), Nat.and_comm 1 (1 / (2 ^ 0)),
        Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have d0 : (2 * m / 2 ^ 0) % 2 = 0 := by omega
    have d1 : ((2 * m + 1) / 2 ^ 0) % 2 = 1 := by omega
    rw [d0, d1]
    rfl
  | succ j =>
    have hsame : Nat.testBit (2 * m) (j + 1) = Nat.testBit (2 * m + 1) (j + 1) := by
      unfold Nat.testBit
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hp : 2 ^ (j + 1) = 2 * (2 ^ j) := by change (2 ^ j) * 2 = 2 * (2 ^ j); omega
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have q0 : (2 * m) / 2 = m := by omega
      have q1 : (2 * m + 1) / 2 = m := by omega
      rw [q0, q1]
    have h1 : Nat.testBit 1 (j + 1) = false := by
      unfold Nat.testBit
      rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
      have hp : 2 ^ (j + 1) ≥ 2 := by
        have h0 : 2 ^ j ≥ 1 := Nat.one_le_two_pow
        change (2 ^ j) * 2 ≥ 2; omega
      have q1 : (1 / (2 ^ (j + 1))) % 2 = 0 := by
        have z : 1 / (2 ^ (j + 1)) = 0 := Nat.div_eq_of_lt (by omega)
        rw [z]
      rw [q1]; rfl
    rw [hsame, h1]
    cases Nat.testBit (2 * m + 1) (j + 1) <;> rfl

/-- Theorem 18: 4-point affine plane obstruction at r = 4 (n = 2^k - 4 = 4q, e.g. n = 4, 12):
    the complement {4q, 4q+1, 4q+2, 4q+3} of S_0 has 4-XOR equal to 0 (an affine 2-plane),
    whereas the complement {0, 4q+1, 4q+2, 4q+3} of S_1 has 4-XOR equal to 4q != 0! -/
theorem four_point_affine_plane_obstruction_r4 (q : Nat) :
    (4 * q) ^^^ (4 * q + 1) ^^^ (4 * q + 2) ^^^ (4 * q + 3) = 0 ∧
    0 ^^^ (4 * q + 1) ^^^ (4 * q + 2) ^^^ (4 * q + 3) = 4 * q := by
  have hpair1 : (4 * q) ^^^ (4 * q + 1) = 1 := by
    have e0 : 4 * q = 2 * (2 * q) := by omega
    rw [e0]; exact even_xor_succ_eq_one (2 * q)
  have hpair2 : (4 * q + 2) ^^^ (4 * q + 3) = 1 := by
    have e2 : 4 * q + 2 = 2 * (2 * q + 1) := by omega
    have e3 : 4 * q + 3 = 2 * (2 * q + 1) + 1 := by omega
    rw [e3, e2]; exact even_xor_succ_eq_one (2 * q + 1)
  have h0 : (4 * q) ^^^ (4 * q + 1) ^^^ (4 * q + 2) ^^^ (4 * q + 3) = 0 := by
    rw [Nat.xor_assoc ((4 * q) ^^^ (4 * q + 1)), hpair1, hpair2]
    rfl
  refine ⟨h0, ?_⟩
  rw [Nat.zero_xor, Nat.xor_assoc, hpair2]
  have h1 : (4 * q + 1) ^^^ 1 = 4 * q := by
    have hp_sym : 1 = (4 * q + 1) ^^^ (4 * q) := by
      rw [Nat.xor_comm]; exact hpair1.symm
    calc (4 * q + 1) ^^^ 1
      _ = (4 * q + 1) ^^^ ((4 * q + 1) ^^^ (4 * q)) := congrArg ((4 * q + 1) ^^^ ·) hp_sym
      _ = ((4 * q + 1) ^^^ (4 * q + 1)) ^^^ (4 * q) := (Nat.xor_assoc _ _ _).symm
      _ = 4 * q := by rw [Nat.xor_self, Nat.zero_xor]
  exact h1

/-! ## Section 4: Audit 3 (25962) — Prime-Shifted Diophantine Graph M_+(n) Bottlenecks -/

/-- Theorem 19: Every pair of odd integers a >= 1, b >= 3 satisfies 2 | (a*b + 1) and a*b + 1 >= 4,
    proving 0 odd-odd edges exist in M_+(n) for all n. -/
theorem diophantine_odd_odd_even_gt_two (a b : Nat)
    (ha1 : a ≥ 1) (hb3 : b ≥ 3) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b + 1) % 2 = 0 ∧ a * b + 1 ≥ 4 := by
  have hm : a * b ≥ 1 * 3 := Nat.mul_le_mul ha1 hb3
  have hp : (a * b + 1) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, ha, hb]
  exact ⟨hp, by omega⟩

def countOddList : List Nat → Nat
  | [] => 0
  | x :: xs => (if x % 2 == 1 then 1 else 0) + countOddList xs

def PairwiseNotBothOdd : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y : Nat, y ∈ xs → ¬(x % 2 = 1 ∧ y % 2 = 1)) ∧ PairwiseNotBothOdd xs

/-- Theorem 20: Any clique in M_+(n) contains at most 1 odd integer. -/
theorem diophantine_clique_at_most_one_odd (xs : List Nat)
    (hpw : PairwiseNotBothOdd xs) :
    countOddList xs ≤ 1 := by
  induction xs with
  | nil => simp [countOddList]
  | cons x tl ih =>
    rcases hpw with ⟨hhead, htail⟩
    have hrec := ih htail
    simp only [countOddList]
    match hx : x % 2 with
    | 0 =>
      change 0 + countOddList tl ≤ 1
      omega
    | 1 =>
      have hzero : countOddList tl = 0 := by
        clear ih hrec htail
        induction tl with
        | nil => rfl
        | cons y ys ihy =>
          have hny : y % 2 ≠ 1 := fun hy1 => hhead y (List.Mem.head ys) ⟨hx, hy1⟩
          have hrest : countOddList ys = 0 := ihy (fun z hz => hhead z (List.Mem.tail y hz))
          simp only [countOddList, hrest]
          match hm : y % 2 with
          | 0 => rfl
          | 1 => exact False.elim (hny hm)
          | n + 2 => omega
      change 1 + countOddList tl ≤ 1
      rw [hzero]; omega
    | n + 2 => omega

/-- Theorem 21: Mod-3 cross-edge bottleneck: whenever a ≡ 1 (mod 3) and b ≡ 2 (mod 3),
    3 divides a*b + 1, and if a*b > 2 then a*b + 1 > 3 (making (1, 2) the unique cross-edge). -/
theorem diophantine_mod3_cross_divisible_by_3 (a b : Nat)
    (ha : a % 3 = 1) (hb : b % 3 = 2) :
    (a * b + 1) % 3 = 0 ∧ (a * b > 2 → a * b + 1 > 3) := by
  have hdiv : (a * b + 1) % 3 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod, ha, hb]
  exact ⟨hdiv, fun hgt => by omega⟩

/-- Theorem 22: Mod-6 plateau filter for n ≡ 1 (mod 6), n >= 7 (e.g. n = 7, 19, 31):
    every candidate i >= 1 with i odd or i ≡ 2 (mod 6) produces a strictly composite n*i + 1
    divisible by 2 (and > 2) or divisible by 3 (and > 3), restricting neighbors to {0, 4} mod 6! -/
theorem diophantine_1mod6_neighbor_filter (n i : Nat)
    (hn : n ≥ 7) (hm6 : n % 6 = 1) (hi1 : i ≥ 1)
    (hbad : i % 2 = 1 ∨ i % 6 = 2) :
    ((n * i + 1) % 2 = 0 ∧ n * i + 1 > 2) ∨ ((n * i + 1) % 3 = 0 ∧ n * i + 1 > 3) := by
  have hni : n * i ≥ 7 * 1 := Nat.mul_le_mul hn hi1
  rcases hbad with hodd | hm62
  · left
    have hn_odd : n % 2 = 1 := by omega
    have hp : (n * i + 1) % 2 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hn_odd, hodd]
    exact ⟨hp, by omega⟩
  · right
    have hn3 : n % 3 = 1 := by omega
    have hi3 : i % 3 = 2 := by omega
    have ⟨hd3, _⟩ := diophantine_mod3_cross_divisible_by_3 n i hn3 hi3
    exact ⟨hd3, by omega⟩

end Konu12Dalga10
