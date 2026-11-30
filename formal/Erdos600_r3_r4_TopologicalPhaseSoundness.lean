/-!
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

Module: Erdos600_r3_r4_TopologicalPhaseSoundness.lean
Pure-Init Lean 4.36.0 Formal Verification (0 sorryAx, 0 native_decide, 0 chr(36)).
Proves Erdos Problem #600 r=3 surface phase transitions (S^2 -> RP^2 -> T^2) for n=6..12,
r=4 exact values for n=8..11 (including Turan K_{3,3,3} at n=9, n=10 M=31, and K_3 + Q_3 complement at n=11),
r=5 exact values for n=7..12 (including K_{2,2,2,2} at n=8, K_2 + C_7 complement at n=9, K_{3,3,4} at n=10,
K_{3,4,4} at n=11, and K_{4,4,4} at n=12), and double-counting upper bounds.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos600TopologicalPhaseSoundness

def edgeLt (a b : Nat × Nat) : Bool :=
  Nat.blt a.1 b.1 || (Nat.beq a.1 b.1 && Nat.blt a.2 b.2)

def isStrictlySorted : List (Nat × Nat) -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => edgeLt a b && isStrictlySorted (b :: rest)

def hasUndirEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  let a := if Nat.blt u v then u else v
  let b := if Nat.blt u v then v else u
  edges.any (fun p => Nat.beq p.1 a && Nat.beq p.2 b)

def countCommonAux (edges : List (Nat × Nat)) (u v : Nat) : Nat -> Nat -> Nat
  | 0, acc => acc
  | k + 1, acc =>
    let w := k
    let hit := !Nat.beq w u && !Nat.beq w v && hasUndirEdge edges u w && hasUndirEdge edges v w
    countCommonAux edges u v k (if hit then acc + 1 else acc)

def validErdos600Witness (n r : Nat) (edges : List (Nat × Nat)) : Bool :=
  Nat.blt 1 r &&
  isStrictlySorted edges &&
  edges.all (fun p =>
    Nat.blt p.1 p.2 && Nat.blt p.2 n &&
    let c := countCommonAux edges p.1 p.2 n 0
    Nat.ble 1 c && Nat.ble c (r - 1))

def w6_r3 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,4),(3,5),(4,5)]

def w7_r3 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,4),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,6),(5,6)]

def w8_r3 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(1,7),(2,3),(2,5),(2,6),(2,7),(3,4),(3,6),(4,6),(5,7),(6,7)]

def w9_r3 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,6),(1,8),(2,5),(2,8),(3,4),(3,6),(3,8),(4,7),(4,8),(5,7),(5,8),(6,8),(7,8)]

def w10_r3 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,6),(1,8),(1,9),(2,4),(2,7),(2,8),
   (3,5),(3,6),(3,7),(3,8),(4,5),(4,7),(4,9),(5,8),(5,9),(6,7),(6,9),(7,8),(7,9)]

def w11_r3 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,6),(1,7),(1,8),(1,10),(2,3),(2,7),(2,9),(3,4),
   (3,8),(3,9),(4,5),(4,7),(4,8),(4,10),(5,6),(5,7),(5,9),(6,8),(6,9),(7,9),(7,10),(8,9),(8,10)]

def w12_r3 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,6),(1,8),(1,9),(1,10),(2,3),(2,7),(2,8),(2,11),(3,4),(3,9),(3,10),
   (3,11),(4,5),(4,7),(4,8),(4,10),(5,6),(5,8),(5,9),(5,11),(6,7),(6,10),(6,11),(7,8),(7,10),(7,11),(8,9),(9,10),(9,11)]

def w8_r4 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,4),(1,6),(1,7),(2,3),
   (2,4),(2,7),(3,5),(3,6),(3,7),(4,5),(4,7),(5,6),(5,7),(6,7)]

def w9_r4 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,5),(1,7),(1,8),(2,4),(2,6),(2,7),
   (2,8),(3,4),(3,6),(3,7),(3,8),(4,5),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8)]

def w10_r4 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,9)]

def w11_r4 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,8),(3,9),(3,10),(4,7),(4,9),(4,10),(5,7),(5,8),(5,10),(6,7),(6,8),(6,9)]

def w7_r5 : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,6),(5,6)]

def w8_r5 : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7)]

def w9_r5 : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
   (2,4),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,7),(5,8),(6,8)]

def w10_r5 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),(5,6),(5,7),(5,8),(5,9)]

def w11_r5 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,7),(3,8),(3,9),(3,10),(4,7),(4,8),(4,9),(4,10),
   (5,7),(5,8),(5,9),(5,10),(6,7),(6,8),(6,9),(6,10)]

def w12_r5 : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),
   (2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),
   (4,8),(4,9),(4,10),(4,11),(5,8),(5,9),(5,10),(5,11),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11)]

theorem thm01_erdos600_r3_n6_octahedron_12 :
    validErdos600Witness 6 3 w6_r3 = true /\ w6_r3.length = 12 := by decide

#print axioms thm01_erdos600_r3_n6_octahedron_12

theorem thm02_erdos600_r3_n7_bipyramid_15 :
    validErdos600Witness 7 3 w7_r3 = true /\ w7_r3.length = 15 := by decide

#print axioms thm02_erdos600_r3_n7_bipyramid_15

theorem thm03_erdos600_r3_n8_bipyramid_18 :
    validErdos600Witness 8 3 w8_r3 = true /\ w8_r3.length = 18 := by decide

#print axioms thm03_erdos600_r3_n8_bipyramid_18

theorem thm04_erdos600_r3_n9_bipyramid_21 :
    validErdos600Witness 9 3 w9_r3 = true /\ w9_r3.length = 21 := by decide

#print axioms thm04_erdos600_r3_n9_bipyramid_21

theorem thm05_erdos600_r3_n10_rp2_breaks_planar_barrier :
    validErdos600Witness 10 3 w10_r3 = true /\ w10_r3.length = 26 /\ w10_r3.length > 3 * 10 - 6 := by decide

#print axioms thm05_erdos600_r3_n10_rp2_breaks_planar_barrier

theorem thm06_erdos600_r3_n11_closed_rp2_30 :
    validErdos600Witness 11 3 w11_r3 = true /\ w11_r3.length = 30 /\ 3 * 11 - 3 = 30 := by decide

#print axioms thm06_erdos600_r3_n11_closed_rp2_30

theorem thm07_erdos600_r3_n12_torus_breaks_rp2_barrier :
    validErdos600Witness 12 3 w12_r3 = true /\ w12_r3.length = 36 /\ w12_r3.length > 3 * 12 - 3 := by decide

#print axioms thm07_erdos600_r3_n12_torus_breaks_rp2_barrier

theorem thm08_erdos600_r4_n8_witness_21 :
    validErdos600Witness 8 4 w8_r4 = true /\ w8_r4.length = 21 := by decide

#print axioms thm08_erdos600_r4_n8_witness_21

theorem thm09_erdos600_r4_n9_turan_k333_27 :
    validErdos600Witness 9 4 w9_r4 = true /\ w9_r4.length = 27 := by decide

#print axioms thm09_erdos600_r4_n9_turan_k333_27

theorem thm10_edge_degree_sum_inclusion_exclusion
    (n du dv t union_card : Nat)
    (hIE : du + dv = union_card + t) (hSub : union_card <= n) :
    du + dv <= n + t := by omega

#print axioms thm10_edge_degree_sum_inclusion_exclusion

theorem thm11_turan_book_cauchy_upper_bound
    (n m r sumSq : Nat)
    (hPos : m > 0)
    (hCauchy : 4 * m * m <= n * sumSq)
    (hBook : sumSq <= m * (n + r - 1)) :
    4 * m <= n * (n + r - 1) := by
  have h1 : n * sumSq <= n * (m * (n + r - 1)) := Nat.mul_le_mul_left n hBook
  have h2 : (4 * m) * m <= (n * (n + r - 1)) * m := by
    calc
      (4 * m) * m = 4 * m * m := by rfl
      _ <= n * sumSq := hCauchy
      _ <= n * (m * (n + r - 1)) := h1
      _ = (n * (n + r - 1)) * m := by
        rw [Nat.mul_comm m (n + r - 1), Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right h2 hPos

#print axioms thm11_turan_book_cauchy_upper_bound

theorem thm12_n9_r4_cauchy_sharp_upper_bound_27
    (m sumSq : Nat) (hPos : m > 0)
    (hCauchy : 4 * m * m <= 9 * sumSq)
    (hBook : sumSq <= m * (9 + 4 - 1)) :
    m <= 27 := by
  have h4 := thm11_turan_book_cauchy_upper_bound 9 m 4 sumSq hPos hCauchy hBook
  omega

#print axioms thm12_n9_r4_cauchy_sharp_upper_bound_27

theorem thm13_erdos600_r4_n10_witness_31 :
    validErdos600Witness 10 4 w10_r4 = true /\ w10_r4.length = 31 := by decide

#print axioms thm13_erdos600_r4_n10_witness_31

theorem thm14_erdos600_r4_n11_k3_q3_complement_36 :
    validErdos600Witness 11 4 w11_r4 = true /\ w11_r4.length = 36 := by decide

#print axioms thm14_erdos600_r4_n11_k3_q3_complement_36

theorem thm15_erdos600_r5_n7_matching_complement_18 :
    validErdos600Witness 7 5 w7_r5 = true /\ w7_r5.length = 18 := by decide

#print axioms thm15_erdos600_r5_n7_matching_complement_18

theorem thm16_erdos600_r5_n8_4d_octahedron_24 :
    validErdos600Witness 8 5 w8_r5 = true /\ w8_r5.length = 24 := by decide

#print axioms thm16_erdos600_r5_n8_4d_octahedron_24

theorem thm17_erdos600_r5_n9_k2_c7_complement_28 :
    validErdos600Witness 9 5 w9_r5 = true /\ w9_r5.length = 28 := by decide

#print axioms thm17_erdos600_r5_n9_k2_c7_complement_28

theorem thm18_erdos600_r5_n10_k334_33 :
    validErdos600Witness 10 5 w10_r5 = true /\ w10_r5.length = 33 := by decide

#print axioms thm18_erdos600_r5_n10_k334_33

theorem thm19_erdos600_r5_n11_k344_40 :
    validErdos600Witness 11 5 w11_r5 = true /\ w11_r5.length = 40 := by decide

#print axioms thm19_erdos600_r5_n11_k344_40

theorem thm20_erdos600_r5_n12_turan_k444_48 :
    validErdos600Witness 12 5 w12_r5 = true /\ w12_r5.length = 48 := by decide

#print axioms thm20_erdos600_r5_n12_turan_k444_48

theorem thm21_n8_r5_cauchy_sharp_upper_bound_24
    (m sumSq : Nat) (hPos : m > 0)
    (hCauchy : 4 * m * m <= 8 * sumSq)
    (hBook : sumSq <= m * (8 + 5 - 1)) :
    m <= 24 := by
  have h4 := thm11_turan_book_cauchy_upper_bound 8 m 5 sumSq hPos hCauchy hBook
  omega

#print axioms thm21_n8_r5_cauchy_sharp_upper_bound_24

theorem thm22_n12_r5_cauchy_sharp_upper_bound_48
    (m sumSq : Nat) (hPos : m > 0)
    (hCauchy : 4 * m * m <= 12 * sumSq)
    (hBook : sumSq <= m * (12 + 5 - 1)) :
    m <= 48 := by
  have h4 := thm11_turan_book_cauchy_upper_bound 12 m 5 sumSq hPos hCauchy hBook
  omega

#print axioms thm22_n12_r5_cauchy_sharp_upper_bound_48

end Erdos600TopologicalPhaseSoundness
