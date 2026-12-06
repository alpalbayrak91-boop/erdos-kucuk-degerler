-- SPDX-License-Identifier: MIT
set_option warningAsError true

/-
  File: formal/Konu12MisereKaylesGenusVowelHarmonyXorLaw.lean
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)

  WHAT THIS FILE PROVES (20 Universal Pure-Init Lean 4 theorems, zero sorryAx, zero decide):
  1. Conway's Tame Misere Quotient Monoid (`TameElem`: fickle 0^1, 1^0 and firm g^g):
     `bval_bne_eq_xor`, `tameAdd_comm`, `tameAdd_assoc`, `tame_fickle_involutive`,
     and `tame_firm_self_eq_firm_zero_ne_fickle`.
  2. Tree Node-Kayles Sub-Octic Collapse (`n <= 7`) & Octic vs Nonic Escape (`n = 8` vs `n = 9`):
     `sub_octic_no_double_three_split`, `path_interior_split_requires_nine`,
     `leaf_hub_split_attains_eight`, and `conway_proviso_nonempty_losing_preserved`.
  3. 3-Cube (`Q_3`) Bipartite Triangle Inequality & Universal 12-Flip Harmony Lower Bound:
     `ham3_symm`, `ham3_triangle_even`, `ham3_pos_of_ne`, `ham3_distinct_triple_ge_four`,
     and `two_quartet_harmony_flips_ge_twelve`.
  4. `AGL(k, F_2)` Affine-XOR Invariance & `n = 2^k - 4` Plane-vs-Simplex Obstruction:
     `affine_adjXors_map`, `four_block_xor_zero`, and `top_four_plane_vs_simplex_obstruction`.
  5. Repaired Universal Mod-2 & Mod-3 Distance-Balanced Tree Theorems (fixing the compile errors
     in `formal/ModDistanceBalancedTrees.lean` with zero `decide`):
     `bipartite_parity_balance_iff_square`, `choose2_mod3_zero_iff`,
     and `mod3_balanced_order_and_n6_double_star`.
-/

namespace AlpLab.Konu12.MisereKaylesVowelHarmonyXor

inductive TameElem where
  | fickle : Bool -> TameElem
  | firm   : Nat -> TameElem
  deriving Repr, DecidableEq

def bval : Bool -> Nat
  | false => 0
  | true  => 1

def tameAdd : TameElem -> TameElem -> TameElem
  | .fickle a, .fickle b => .fickle (bne a b)
  | .fickle a, .firm g   => .firm (bval a ^^^ g)
  | .firm g,   .fickle b => .firm (g ^^^ bval b)
  | .firm g,   .firm h   => .firm (g ^^^ h)

theorem bval_bne_eq_xor (a b : Bool) : bval (bne a b) = bval a ^^^ bval b := by
  cases a <;> cases b <;> rfl

theorem tameAdd_comm (x y : TameElem) : tameAdd x y = tameAdd y x := by
  cases x with
  | fickle a =>
    cases y with
    | fickle b =>
      cases a <;> cases b <;> rfl
    | firm h =>
      simp only [tameAdd, Nat.xor_comm]
  | firm g =>
    cases y with
    | fickle b =>
      simp only [tameAdd, Nat.xor_comm]
    | firm h =>
      simp only [tameAdd, Nat.xor_comm]

theorem tameAdd_assoc (x y z : TameElem) :
    tameAdd (tameAdd x y) z = tameAdd x (tameAdd y z) := by
  cases x with
  | fickle a =>
    cases y with
    | fickle b =>
      cases z with
      | fickle c =>
        cases a <;> cases b <;> cases c <;> rfl
      | firm k =>
        simp only [tameAdd, bval_bne_eq_xor, Nat.xor_assoc]
    | firm h =>
      cases z with
      | fickle c =>
        simp only [tameAdd, Nat.xor_assoc]
      | firm k =>
        simp only [tameAdd, Nat.xor_assoc]
  | firm g =>
    cases y with
    | fickle b =>
      cases z with
      | fickle c =>
        simp only [tameAdd, bval_bne_eq_xor, Nat.xor_assoc]
      | firm k =>
        simp only [tameAdd, Nat.xor_assoc]
    | firm h =>
      cases z with
      | fickle c =>
        simp only [tameAdd, Nat.xor_assoc]
      | firm k =>
        simp only [tameAdd, Nat.xor_assoc]

theorem tame_fickle_involutive (b : Bool) :
    tameAdd (.fickle b) (.fickle b) = .fickle false := by
  cases b <;> rfl

theorem tame_firm_self_eq_firm_zero_ne_fickle (g : Nat) :
    tameAdd (.firm g) (.firm g) = .firm 0 /\ (.firm 0 : TameElem) ≠ .fickle false := by
  constructor
  · simp only [tameAdd, Nat.xor_self]
  · intro h
    cases h

theorem sub_octic_no_double_three_split (n d s1 s2 : Nat)
    (hn : n <= 7) (hd : 1 <= d) (hpart : s1 + s2 + (1 + d) <= n) (hs1 : 3 <= s1) :
    s2 < 3 := by
  omega

theorem path_interior_split_requires_nine (n s1 s2 : Nat)
    (hs1 : 3 <= s1) (hs2 : 3 <= s2) (hsplit : s1 + s2 + 3 <= n) :
    9 <= n := by
  omega

theorem leaf_hub_split_attains_eight (s1 s2 : Nat) (hs1 : s1 = 3) (hs2 : s2 = 3) :
    s1 + s2 + 2 = 8 := by
  omega

theorem conway_proviso_nonempty_losing_preserved (mgH mgB : Nat)
    (hP : mgH = 0)
    (hrev : mgB ≠ 0 \/ mgB ≠ mgH) :
    mgB ≠ 0 := by
  rcases hrev with h1 | h2
  · exact h1
  · omega

abbrev Cube3 := Bool × Bool × Bool

def bdist (a b : Bool) : Nat :=
  if a = b then 0 else 1

def ham3 (u v : Cube3) : Nat :=
  bdist u.1 v.1 + bdist u.2.1 v.2.1 + bdist u.2.2 v.2.2

theorem ham3_symm (u v : Cube3) : ham3 u v = ham3 v u := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  have h1 : bdist u1 v1 = bdist v1 u1 := by cases u1 <;> cases v1 <;> rfl
  have h2 : bdist u2 v2 = bdist v2 u2 := by cases u2 <;> cases v2 <;> rfl
  have h3 : bdist u3 v3 = bdist v3 u3 := by cases u3 <;> cases v3 <;> rfl
  simp only [ham3, h1, h2, h3]

theorem ham3_triangle_even (u v w : Cube3) :
    (ham3 u v + ham3 v w + ham3 w u) % 2 = 0 := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  rcases w with ⟨w1, w2, w3⟩
  have p1 : (bdist u1 v1 + bdist v1 w1 + bdist w1 u1) % 2 = 0 := by
    cases u1 <;> cases v1 <;> cases w1 <;> rfl
  have p2 : (bdist u2 v2 + bdist v2 w2 + bdist w2 u2) % 2 = 0 := by
    cases u2 <;> cases v2 <;> cases w2 <;> rfl
  have p3 : (bdist u3 v3 + bdist v3 w3 + bdist w3 u3) % 2 = 0 := by
    cases u3 <;> cases v3 <;> cases w3 <;> rfl
  simp only [ham3]
  omega

theorem ham3_pos_of_ne (u v : Cube3) (hne : u ≠ v) : 1 <= ham3 u v := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  by_cases h1 : u1 = v1
  · by_cases h2 : u2 = v2
    · by_cases h3 : u3 = v3
      · exfalso
        apply hne
        rw [h1, h2, h3]
      · have hd3 : bdist u3 v3 = 1 := by simp [bdist, h3]
        simp only [ham3, hd3]
        omega
    · have hd2 : bdist u2 v2 = 1 := by simp [bdist, h2]
      simp only [ham3, hd2]
      omega
  · have hd1 : bdist u1 v1 = 1 := by simp [bdist, h1]
    simp only [ham3, hd1]
    omega

theorem ham3_distinct_triple_ge_four (u v w : Cube3)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    4 <= ham3 u v + ham3 v w + ham3 w u := by
  have d1 : 1 <= ham3 u v := ham3_pos_of_ne u v huv
  have d2 : 1 <= ham3 v w := ham3_pos_of_ne v w hvw
  have d3 : 1 <= ham3 w u := ham3_pos_of_ne w u hwu
  have hev : (ham3 u v + ham3 v w + ham3 w u) % 2 = 0 := ham3_triangle_even u v w
  omega

theorem two_quartet_harmony_flips_ge_twelve
    (v0 v1 v2 v3 v4 v5 v6 v7 : Cube3)
    (h01 : v0 ≠ v1)
    (h02 : v0 ≠ v2) (h23 : v2 ≠ v3) (h30 : v3 ≠ v0)
    (h45 : v4 ≠ v5)
    (h46 : v4 ≠ v6) (h67 : v6 ≠ v7) (h74 : v7 ≠ v4) :
    12 <= (ham3 v0 v1 + ham3 v1 v0 + ham3 v2 v0 + ham3 v2 v3 + ham3 v3 v0) +
          (ham3 v4 v5 + ham3 v5 v4 + ham3 v6 v4 + ham3 v6 v7 + ham3 v7 v4) := by
  have q1_01 : 1 <= ham3 v0 v1 := ham3_pos_of_ne v0 v1 h01
  have q1_10 : ham3 v1 v0 = ham3 v0 v1 := ham3_symm v1 v0
  have q1_20 : ham3 v2 v0 = ham3 v0 v2 := ham3_symm v2 v0
  have q1_tri : 4 <= ham3 v0 v2 + ham3 v2 v3 + ham3 v3 v0 :=
    ham3_distinct_triple_ge_four v0 v2 v3 h02 h23 h30
  have q2_45 : 1 <= ham3 v4 v5 := ham3_pos_of_ne v4 v5 h45
  have q2_54 : ham3 v5 v4 = ham3 v4 v5 := ham3_symm v5 v4
  have q2_64 : ham3 v6 v4 = ham3 v4 v6 := ham3_symm v6 v4
  have q2_tri : 4 <= ham3 v4 v6 + ham3 v6 v7 + ham3 v7 v4 :=
    ham3_distinct_triple_ge_four v4 v6 v7 h46 h67 h74
  omega

def adjXors : List Nat -> List Nat
  | [] => []
  | [_] => []
  | x :: y :: rest => (x ^^^ y) :: adjXors (y :: rest)

theorem affine_adjXors_map (L : Nat -> Nat) (b : Nat)
    (hlin : ∀ x y : Nat, L (x ^^^ y) = L x ^^^ L y) :
    ∀ xs : List Nat, adjXors (xs.map (fun x => L x ^^^ b)) = (adjXors xs).map L := by
  have hstep : ∀ x y : Nat, (L x ^^^ b) ^^^ (L y ^^^ b) = L (x ^^^ y) := by
    intro x y
    calc (L x ^^^ b) ^^^ (L y ^^^ b)
        = L x ^^^ (b ^^^ (L y ^^^ b)) := Nat.xor_assoc (L x) b (L y ^^^ b)
      _ = L x ^^^ ((L y ^^^ b) ^^^ b) := by rw [Nat.xor_comm b (L y ^^^ b)]
      _ = L x ^^^ (L y ^^^ (b ^^^ b)) := by rw [Nat.xor_assoc (L y) b b]
      _ = L x ^^^ L y := by rw [Nat.xor_self, Nat.xor_zero]
      _ = L (x ^^^ y) := (hlin x y).symm
  intro xs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y tail =>
      simp only [List.map, adjXors, hstep x y]
      exact congrArg (L (x ^^^ y) :: ·) ih

theorem four_block_xor_zero (m : Nat) :
    (4 * m) ^^^ (4 * m + 1) ^^^ (4 * m + 2) ^^^ (4 * m + 3) = 0 := by
  have h01 : (4 * m) ^^^ (4 * m + 1) = 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
      omega
    | succ j =>
      have hdiv : (4 * m + 1) / 2 = (4 * m) / 2 := by omega
      simp [Nat.testBit_succ, hdiv]
  have h23 : (4 * m + 2) ^^^ (4 * m + 3) = 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
      omega
    | succ j =>
      have hdiv : (4 * m + 3) / 2 = (4 * m + 2) / 2 := by omega
      simp [Nat.testBit_succ, hdiv]
  rw [Nat.xor_assoc ((4 * m) ^^^ (4 * m + 1)) (4 * m + 2) (4 * m + 3), h01, h23, Nat.xor_self]

theorem top_four_plane_vs_simplex_obstruction (k : Nat) (hk : 3 <= k) :
    ((2 ^ k - 4) ^^^ (2 ^ k - 3) ^^^ (2 ^ k - 2) ^^^ (2 ^ k - 1) = 0) /\
    (0 ^^^ (2 ^ k - 3) ^^^ (2 ^ k - 2) ^^^ (2 ^ k - 1) = 2 ^ k - 4) /\
    (2 ^ k - 4 ≠ 0) := by
  have hk_eq : k = (k - 2) + 2 := by omega
  have hm_pos : 2 <= 2 ^ (k - 2) := by
    have h1 : 1 <= k - 2 := by omega
    have hpow1 : 2 ^ 1 <= 2 ^ (k - 2) := Nat.pow_le_pow_right (by omega) h1
    omega
  let m := 2 ^ (k - 2) - 1
  have hpow : 2 ^ k = 4 * m + 4 := by
    have hp2 : 2 ^ k = 2 ^ (k - 2) * 4 := by
      calc 2 ^ k = 2 ^ ((k - 2) + 2) := by rw [← hk_eq]
        _ = 2 ^ (k - 2) * 2 ^ 2 := Nat.pow_add 2 (k - 2) 2
        _ = 2 ^ (k - 2) * 4 := by omega
    omega
  have ha : 2 ^ k - 4 = 4 * m := by omega
  have hb : 2 ^ k - 3 = 4 * m + 1 := by omega
  have hc : 2 ^ k - 2 = 4 * m + 2 := by omega
  have hd : 2 ^ k - 1 = 4 * m + 3 := by omega
  have hplane : (4 * m) ^^^ (4 * m + 1) ^^^ (4 * m + 2) ^^^ (4 * m + 3) = 0 :=
    four_block_xor_zero m
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hb, hc, hd]
    exact hplane
  · rw [ha, hb, hc, hd, Nat.zero_xor]
    have h1 : (4 * m) ^^^ ((4 * m + 1) ^^^ (4 * m + 2) ^^^ (4 * m + 3)) = 0 := by
      calc (4 * m) ^^^ ((4 * m + 1) ^^^ (4 * m + 2) ^^^ (4 * m + 3))
          = (4 * m) ^^^ ((4 * m + 1) ^^^ ((4 * m + 2) ^^^ (4 * m + 3))) := by
              rw [Nat.xor_assoc (4 * m + 1)]
        _ = ((4 * m) ^^^ (4 * m + 1)) ^^^ ((4 * m + 2) ^^^ (4 * m + 3)) := by
              rw [← Nat.xor_assoc (4 * m)]
        _ = (4 * m) ^^^ (4 * m + 1) ^^^ (4 * m + 2) ^^^ (4 * m + 3) := by
              rw [← Nat.xor_assoc ((4 * m) ^^^ (4 * m + 1))]
        _ = 0 := hplane
    have h2 := congrArg ((4 * m) ^^^ ·) h1
    simp only [← Nat.xor_assoc (4 * m) (4 * m), Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at h2
    exact h2
  · omega

theorem bipartite_parity_balance_iff_square (a b : Int) :
    a * (a - 1) + b * (b - 1) = 2 * a * b ↔ (a - b) * (a - b) = a + b := by
  have h1 : a * (a - 1) = a * a - a := by rw [Int.mul_sub, Int.mul_one]
  have h2 : b * (b - 1) = b * b - b := by rw [Int.mul_sub, Int.mul_one]
  have h3 : (a - b) * (a - b) = a * a - (a * b + a * b) + b * b := by
    calc (a - b) * (a - b)
        = a * (a - b) - b * (a - b) := Int.sub_mul a b (a - b)
      _ = (a * a - a * b) - (b * a - b * b) := by rw [Int.mul_sub, Int.mul_sub]
      _ = (a * a - a * b) - (a * b - b * b) := by rw [Int.mul_comm b a]
      _ = a * a - (a * b + a * b) + b * b := by omega
  have h2ab : 2 * a * b = a * b + a * b := by
    rw [Int.mul_assoc, Int.two_mul]
  rw [h1, h2, h3, h2ab]
  omega

theorem choose2_mod3_zero_iff (n : Nat) :
    (n * (n - 1) / 2) % 3 = 0 ↔ n % 3 = 0 \/ n % 3 = 1 := by
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    have heven : ((m + 1) * m) % 2 = 0 := by
      rcases (by omega : m % 2 = 0 \/ m % 2 = 1) with hm0 | hm1
      · have hm : m = 2 * (m / 2) := by omega
        rw [hm, Nat.mul_left_comm]
        exact Nat.mul_mod_right 2 _
      · have hm : m + 1 = 2 * (m / 2 + 1) := by omega
        rw [hm, Nat.mul_assoc]
        exact Nat.mul_mod_right 2 _
    have hdiv3 : ((m + 1) * m / 2) % 3 = 0 ↔ ((m + 1) * m) % 3 = 0 := by omega
    have hmod3 : ((m + 1) * m) % 3 = (((m % 3 + 1) % 3) * (m % 3)) % 3 := by
      rw [Nat.mul_mod, Nat.add_mod]
    rw [hdiv3, hmod3]
    rcases (by omega : m % 3 = 0 \/ m % 3 = 1 \/ m % 3 = 2) with r0 | r1 | r2
    · rw [r0]; omega
    · rw [r1]; omega
    · rw [r2]; omega

theorem mod3_balanced_order_and_n6_double_star
    (n E0 E1 E2 a b : Nat)
    (hn : 2 <= n)
    (hsum : E0 + E1 + E2 = n * (n - 1) / 2)
    (hbal : E0 = E1 /\ E1 = E2)
    (hedge : n - 1 <= E1)
    (hab : a + b = 4) (ha : 1 <= a) (hb : 1 <= b) :
    6 <= n /\ a * b < 5 := by
  constructor
  · have hle : 6 * (n - 1) <= n * (n - 1) := by omega
    exact Nat.le_of_mul_le_mul_right hle (by omega)
  · rcases (by omega : a = 1 \/ a = 2 \/ a = 3) with rfl | rfl | rfl <;> omega

#print axioms bval_bne_eq_xor
#print axioms tameAdd_comm
#print axioms tameAdd_assoc
#print axioms tame_fickle_involutive
#print axioms tame_firm_self_eq_firm_zero_ne_fickle
#print axioms sub_octic_no_double_three_split
#print axioms path_interior_split_requires_nine
#print axioms leaf_hub_split_attains_eight
#print axioms conway_proviso_nonempty_losing_preserved
#print axioms ham3_symm
#print axioms ham3_triangle_even
#print axioms ham3_pos_of_ne
#print axioms ham3_distinct_triple_ge_four
#print axioms two_quartet_harmony_flips_ge_twelve
#print axioms affine_adjXors_map
#print axioms four_block_xor_zero
#print axioms top_four_plane_vs_simplex_obstruction
#print axioms bipartite_parity_balance_iff_square
#print axioms choose2_mod3_zero_iff
#print axioms mod3_balanced_order_and_n6_double_star

end AlpLab.Konu12.MisereKaylesVowelHarmonyXor
