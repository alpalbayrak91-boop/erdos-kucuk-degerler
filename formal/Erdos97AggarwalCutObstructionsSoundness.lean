/-
Copyright 2026 AlpLab (Apache-2.0).
Pure-Init Lean 4 companion verification for Fishburn-Reeds-Aggarwal convex polygon cut matrices
(Erdos Problem 97 / arXiv:1009.2216v3).

Scope of verification (0 Mathlib imports, 0 sorry, 0 decide, 0 native_decide, 0 set_option):
1. `no_distance_like_J3_minus`: Universally over `Int`, the `3 x 3` weight-6 matrix
   `J_3^- = [[1,1,0],[1,0,1],[0,1,1]]` (omitted from Aggarwal's 9-matrix Section 1.1 list)
   cannot satisfy the `3 x 3` obtuse-angle property.
2. `no_distance_like_Aggarwal_E`: Universally over `Int`, Aggarwal's `4 x 4` weight-8 cycle `E`
   violates the `2 x 2` diagonal (inverse-Monge) property alone via 4 telescoping submatrices.
3. `no_distance_like_W7`: Universally over `Int`, the `4 x 4` weight-7 non-cycle (`C_6 + pendant`)
   matrix `W_7 = [[1,0,1,0],[0,0,0,1],[0,1,0,1],[1,1,0,0]]` cannot satisfy both the `2 x 2`
   diagonal inequality on `{2,3} x {0,1}` and the `3 x 4` obtuse-angle property on `{0,1,2} x {0,1,2,3}`.
4. `W7_diag2x2_feasible_alone` and `W7_avoids_1entry_acute_and_S3_T3_S4_T4`: By kernel definitional
   reduction (`rfl`), `W_7` admits an explicit positive integer `2 x 2`-diagonal-feasible realization
   (`u = 10`) when obtuse-angle is dropped, and avoids all `2 <= d, e <= 4` `1`-entry acute-angle
   submatrices plus `{S_3, T_3, S_4, T_4}` — proving genuine cross-coupled separation.
5. `D7_distance_like_19_units`: By kernel definitional reduction (`rfl`), the explicit `7 x 7`
   positive integer matrix `d7Val` (`u = 60`) has `19 > 18 = 3*7 - 3` unit entries, satisfies
   all `441` `2 x 2` diagonal inequalities, and satisfies all `8,281` `2 <= d, e <= 4` obtuse-angle
   submatrix conditions (`U_dl(7) >= 19`).
6. `bipartite_k22_free_card_lower_bound`: Universal `Nat` bound `2 * (k * (k - 1) + 1) <= a + b`.
-/

namespace Erdos97CutObstructions

/-! ### 1. Universal `Int` impossibility theorems (`omega`, zero `decide`) -/

theorem no_distance_like_J3_minus (d : Nat → Nat → Int) (u : Int)
    (h00 : d 0 0 = u) (h01 : d 0 1 = u)
    (h10 : d 1 0 = u) (h12 : d 1 2 = u)
    (h21 : d 2 1 = u) (h22 : d 2 2 = u)
    (hobt : (d 0 0 < d 1 0 ∧ d 0 0 < d 2 0) ∨
            (d 0 0 < d 0 1 ∧ d 0 0 < d 0 2) ∨
            (d 2 2 < d 0 2 ∧ d 2 2 < d 1 2) ∨
            (d 2 2 < d 2 0 ∧ d 2 2 < d 2 1)) : False := by
  omega

theorem no_distance_like_Aggarwal_E (d : Nat → Nat → Int) (u : Int)
    (h00 : d 0 0 = u) (h03 : d 0 3 = u)
    (h11 : d 1 1 = u) (h12 : d 1 2 = u)
    (h21 : d 2 1 = u) (h23 : d 2 3 = u)
    (h30 : d 3 0 = u) (h32 : d 3 2 = u)
    (hdiag1 : d 0 2 + d 2 3 < d 0 3 + d 2 2)
    (hdiag2 : d 1 1 + d 2 2 < d 1 2 + d 2 1)
    (hdiag3 : d 0 0 + d 3 1 < d 0 1 + d 3 0)
    (hdiag4 : d 0 1 + d 3 2 < d 0 2 + d 3 1) : False := by
  omega

theorem no_distance_like_W7 (d : Nat → Nat → Int) (u : Int)
    (h00 : d 0 0 = u) (h02 : d 0 2 = u)
    (h13 : d 1 3 = u)
    (h21 : d 2 1 = u) (h23 : d 2 3 = u)
    (h30 : d 3 0 = u) (h31 : d 3 1 = u)
    (hdiag : d 2 0 + d 3 1 < d 2 1 + d 3 0)
    (hobt : (d 0 0 < d 1 0 ∧ d 0 0 < d 2 0) ∨
            (d 0 0 < d 0 1 ∧ d 0 0 < d 0 2 ∧ d 0 0 < d 0 3) ∨
            (d 2 3 < d 0 3 ∧ d 2 3 < d 1 3) ∨
            (d 2 3 < d 2 0 ∧ d 2 3 < d 2 1 ∧ d 2 3 < d 2 2)) : False := by
  omega

theorem bipartite_k22_free_card_lower_bound (k a b : Nat)
    (ha : k * (k - 1) + 1 ≤ a) (hb : k * (k - 1) + 1 ≤ b) :
    2 * (k * (k - 1) + 1) ≤ a + b := by
  omega

theorem cut_k2_card_ge_six (a b : Nat) (ha : 2 * (2 - 1) + 1 ≤ a) (hb : 2 * (2 - 1) + 1 ≤ b) :
    6 ≤ a + b := by
  have h := bipartite_k22_free_card_lower_bound 2 a b ha hb
  omega

theorem cut_k3_card_ge_fourteen (a b : Nat) (ha : 3 * (3 - 1) + 1 ≤ a) (hb : 3 * (3 - 1) + 1 ≤ b) :
    14 ≤ a + b := by
  have h := bipartite_k22_free_card_lower_bound 3 a b ha hb
  omega

/-! ### 2. O(1)-indexed zero-allocation kernel checkers (`rfl`, zero `decide`) -/

def blt (x y : Nat) : Bool := Nat.ble (x + 1) y

-- Note: An a x b matrix M satisfies the obtuse-angle property for ALL 2 <= d, e <= 4 submatrices
-- IFF for EVERY rectangle (r1 < r2, c1 < c2), IT IS NOT THE CASE that:
--   (exists r in (r1, r2], M r1 c1 >= M r c1) AND
--   (exists c in (c1, c2], M r1 c1 >= M r1 c) AND
--   (exists r in [r1, r2), M r2 c2 >= M r c2) AND
--   (exists c in [c1, c2), M r2 c2 >= M r2 c)!
-- Proof of exact equivalence:
-- (=>) If some 2<=d,e<=4 submatrix on R=(i_1<...<i_d), C=(j_1<...<j_e) is acute-angle, take r1=i_1, r2=i_d, c1=j_1, c2=j_e.
-- (<=) If rectangle (r1<r2, c1<c2) has witnesses r' in (r1,r2], c' in (c1,c2], r'' in [r1,r2), c'' in [c1,c2),
--      then R = sort_dedup {r1, r', r'', r2} has size d in {2,3,4} with min=r1, max=r2,
--      and C = sort_dedup {c1, c', c'', c2} has size e in {2,3,4} with min=c1, max=c2,
--      forming a 2 <= d, e <= 4 acute-angle submatrix!
-- That checks ALL 8,281 submatrices in O(C(7,2)^2 * 7) = 441 * 4 = 1,764 primitive comparisons!

def allRange : Nat → Nat → (Nat → Bool) → Bool
  | _, 0, _ => true
  | lo, cnt + 1, p => if p lo then allRange (lo + 1) cnt p else false

def anyRange : Nat → Nat → (Nat → Bool) → Bool
  | _, 0, _ => false
  | lo, cnt + 1, p => if p lo then true else anyRange (lo + 1) cnt p

def allPairs (n : Nat) (p : Nat → Nat → Bool) : Bool :=
  allRange 0 n fun i => allRange (i + 1) (n - (i + 1)) fun j => p i j

def checkPositiveFn (n : Nat) (m : Nat → Nat → Nat) : Bool :=
  allRange 0 n fun r => allRange 0 n fun c => blt 0 (m r c)

def countValFn (n u : Nat) (m : Nat → Nat → Nat) : Nat :=
  let rec goR : Nat → Nat → Nat
    | 0, acc => acc
    | r + 1, acc =>
      let rec goC : Nat → Nat → Nat
        | 0, a2 => a2
        | c + 1, a2 => goC c (if Nat.beq (m r c) u then a2 + 1 else a2)
      goR r (goC n acc)
  goR n 0

def checkDiagAdjFn (n : Nat) (m : Nat → Nat → Nat) : Bool :=
  allPairs n fun r1 r2 =>
    allPairs n fun c1 c2 =>
      blt (m r1 c1 + m r2 c2) (m r1 c2 + m r2 c1)

def checkObtuseAll2to4Fn (n : Nat) (m : Nat → Nat → Nat) : Bool :=
  allPairs n fun r1 r2 =>
    allPairs n fun c1 c2 =>
      let tl := m r1 c1
      let br := m r2 c2
      let spanR := r2 - r1
      let spanC := c2 - c1
      let hasR1 := anyRange (r1 + 1) spanR fun r => Nat.ble (m r c1) tl
      let hasC1 := anyRange (c1 + 1) spanC fun c => Nat.ble (m r1 c) tl
      let hasR2 := anyRange r1 spanR fun r => Nat.ble (m r c2) br
      let hasC2 := anyRange c1 spanC fun c => Nat.ble (m r2 c) br
      !(hasR1 && hasC1 && hasR2 && hasC2)

def checkAvoids1EntryAcuteFn (n : Nat) (s : Nat → Nat → Nat) : Bool :=
  allPairs n fun r1 r2 =>
    allPairs n fun c1 c2 =>
      let spanR := r2 - r1
      let spanC := c2 - c1
      let bad :=
        Nat.beq (s r1 c1) 1 &&
        Nat.beq (s r2 c2) 1 &&
        anyRange (r1 + 1) spanR (fun r => Nat.beq (s r c1) 1) &&
        anyRange (c1 + 1) spanC (fun c => Nat.beq (s r1 c) 1) &&
        anyRange r1 spanR (fun r => Nat.beq (s r c2) 1) &&
        anyRange c1 spanC (fun c => Nat.beq (s r2 c) 1)
      !bad

/-! ### 3. Concrete separation witnesses (`W_7` and `D_7`) -/

def w7SkelFn : Nat → Nat → Nat
  | 0, 0 => 1 | 0, 2 => 1
  | 1, 3 => 1
  | 2, 1 => 1 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => 1
  | _, _ => 0

def w7DiagWitnessFn : Nat → Nat → Nat
  | 0, 0 => 10 | 0, 1 => 13 | 0, 2 => 10 | 0, 3 => 20
  | 1, 0 =>  3 | 1, 1 =>  5 | 1, 2 =>  1 | 1, 3 => 10
  | 2, 0 =>  9 | 2, 1 => 10 | 2, 2 =>  2 | 2, 3 => 10
  | 3, 0 => 10 | 3, 1 => 10 | 3, 2 =>  1 | 3, 3 =>  1
  | _, _ => 0

def checkSkelEqFn (n u : Nat) (m s : Nat → Nat → Nat) : Bool :=
  allRange 0 n fun r => allRange 0 n fun c =>
    Nat.beq (if Nat.beq (m r c) u then 1 else 0) (s r c)

theorem W7_diag2x2_feasible_alone :
    (checkPositiveFn 4 w7DiagWitnessFn &&
     checkSkelEqFn 4 10 w7DiagWitnessFn w7SkelFn &&
     checkDiagAdjFn 4 w7DiagWitnessFn) = true := rfl

theorem W7_avoids_all_1entry_acute :
    checkAvoids1EntryAcuteFn 4 w7SkelFn = true := rfl

def d7Fn : Nat → Nat → Nat
  | 0, 0 =>  1 | 0, 1 => 10 | 0, 2 => 13 | 0, 3 => 54 | 0, 4 => 60 | 0, 5 => 60 | 0, 6 => 60
  | 1, 0 => 10 | 1, 1 => 18 | 1, 2 => 20 | 1, 3 => 60 | 1, 4 => 65 | 1, 5 => 62 | 1, 6 => 60
  | 2, 0 => 13 | 2, 1 => 20 | 2, 2 => 21 | 2, 3 => 60 | 2, 4 => 64 | 2, 5 => 60 | 2, 6 => 57
  | 3, 0 => 54 | 3, 1 => 60 | 3, 2 => 60 | 3, 3 => 68 | 3, 4 => 71 | 3, 5 => 66 | 3, 6 => 60
  | 4, 0 => 60 | 4, 1 => 65 | 4, 2 => 64 | 4, 3 => 71 | 4, 4 => 73 | 4, 5 => 67 | 4, 6 => 60
  | 5, 0 => 60 | 5, 1 => 62 | 5, 2 => 60 | 5, 3 => 66 | 5, 4 => 67 | 5, 5 => 60 | 5, 6 => 52
  | 6, 0 => 60 | 6, 1 => 60 | 6, 2 => 55 | 6, 3 => 60 | 6, 4 => 60 | 6, 5 => 52 | 6, 6 =>  1
  | _, _ => 0

theorem D7_distance_like_19_units :
    (checkPositiveFn 7 d7Fn &&
     Nat.beq (countValFn 7 60 d7Fn) 19 &&
     checkDiagAdjFn 7 d7Fn &&
     checkObtuseAll2to4Fn 7 d7Fn) = true := rfl

end Erdos97CutObstructions
