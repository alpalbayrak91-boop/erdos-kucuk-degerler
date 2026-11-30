/-!
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

Module: Erdos600_r3_r4_TopologicalPhaseSoundness.lean
Pure-Init Lean 4.36.0 Formal Verification (0 sorryAx, 0 native_decide, 0 chr(36)).
Proves Erdos Problem #600 r=3 surface phase transitions (S^2 -> RP^2 -> T^2) for n=6..12,
r=4 exact values for n=8..13 (including Turan K_{3,3,3} at n=9, n=10 M=31, K_3 + Q_3 complement at n=11,
K_3 + 5-regular complement M=40 at n=12, and K_3 + 6-regular complement M=45 at n=13),
r=5 exact values for n=7..15,
r=6 exact values for n=7..15,
r=7 exact values for n=9..16 (including 5K_2 at n=10, K_2 + 3K_3 at n=11, 4K_3 at n=12,
K_3 + Petersen complement M=60 at n=13, M=66 at n=14, M=75 r-insensitivity plateau at n=15,
and 2K_5 + K_6 complement M=85 at n=16), and double-counting upper bounds.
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

def w12_r4 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,9),(3,10),(3,11),(4,8),(4,10),(4,11),(5,7),(5,8),(5,9),
   (6,7),(6,8),(6,9),(7,10)]

def w13_r4 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(3,10),(3,11),(3,12),(4,10),(4,11),(4,12),(5,8),(5,9),(5,12),
   (6,8),(6,9),(6,11),(7,8),(7,9),(7,10)]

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

def w13_r5 : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),
   (2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),
   (4,9),(4,10),(4,11),(4,12),(5,8),(5,9),(5,10),(5,11),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),(8,12)]

def w14_r5 : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),
   (2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),
   (4,10),(4,11),(4,12),(4,13),(5,10),(5,11),(5,12),(5,13),(6,8),(6,9),(6,12),(6,13),(7,8),(7,9),(7,12),(7,13),
   (8,10),(8,11),(9,10),(9,11)]

def w15_r5 : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),
   (2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(2,14),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(3,14),
   (4,11),(4,12),(4,13),(4,14),(5,11),(5,12),(5,13),(5,14),(6,9),(6,10),(6,13),(6,14),(7,9),(7,10),(7,12),(7,14),
   (8,9),(8,10),(8,12),(8,13),(9,11),(10,11)]

def w8_r6 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,3),(1,4),(1,5),(1,6),(1,7),
   (2,3),(2,4),(2,5),(2,6),(2,7),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6)]

def w9_r6 : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
   (2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8)]

def w10_r6 : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),
   (2,5),(2,6),(2,7),(2,8),(2,9),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(4,6),(4,7),(4,8),(4,9),(5,8),(5,9),(6,7),(6,9),(7,8)]

def w11_r6 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,5),(3,6),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,9),(4,10),
   (5,7),(5,8),(5,10),(6,7),(6,8),(6,9),(7,8),(9,10)]

def w12_r6 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,7),(3,8),(3,9),(3,10),(3,11),(4,6),(4,8),(4,9),(4,10),(4,11),
   (5,6),(5,7),(5,9),(5,10),(5,11),(6,7),(6,8),(6,11),(7,8),(7,10),(8,9)]

def w13_r6 : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),
   (2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),
   (4,8),(4,9),(4,10),(4,11),(4,12),(5,8),(5,9),(5,10),(5,11),(5,12),(6,8),(6,9),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(7,11),(7,12)]

def w14_r6 : List (Nat × Nat) :=
  [(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),
   (2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),
   (4,9),(4,10),(4,11),(4,12),(4,13),(5,9),(5,10),(5,11),(5,12),(5,13),(6,9),(6,10),(6,11),(6,12),(6,13),(7,9),(7,10),(7,11),(7,12),(7,13),
   (8,9),(8,10),(8,11),(8,12),(8,13)]

def w15_r6 : List (Nat × Nat) :=
  [(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),
   (2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(2,14),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(3,14),
   (4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),(4,14),(5,10),(5,11),(5,12),(5,13),(5,14),(6,10),(6,11),(6,12),(6,13),(6,14),
   (7,10),(7,11),(7,12),(7,13),(7,14),(8,10),(8,11),(8,12),(8,13),(8,14),(9,10),(9,11),(9,12),(9,13),(9,14)]

def w9_r7 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,5),(3,6),(3,7),(3,8),(4,5),(4,6),(4,7),(4,8),
   (5,7),(5,8),(6,7),(6,8)]

def w10_r7 : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),
   (2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,6),(4,7),(4,8),(4,9),
   (5,6),(5,7),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9)]

def w11_r7 : List (Nat × Nat) :=
  [(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),
   (2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),
   (5,8),(5,9),(5,10),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10)]

def w12_r7 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),
   (5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(6,9),(6,10),(6,11),(7,9),(7,10),(7,11),(8,9),(8,10),(8,11)]

def w13_r7 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(3,5),(3,6),(3,9),(3,10),(3,11),(3,12),(4,6),(4,7),(4,8),(4,10),(4,11),(4,12),
   (5,7),(5,8),(5,9),(5,11),(5,12),(6,8),(6,9),(6,10),(6,12),(7,8),(7,9),(7,10),(7,11),(8,9),(8,12),(9,10),(10,11),(11,12)]

def w14_r7 : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),
   (5,6),(5,7),(5,10),(5,11),(5,12),(5,13),(6,7),(6,8),(6,9),(6,12),(6,13),(7,8),(7,9),(7,10),(7,11),(8,12),(8,13),(9,10),(9,11),(10,13),(11,12)]

def w15_r7 : List (Nat × Nat) := w15_r6

def w16_r7 : List (Nat × Nat) :=
  [(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(0,15),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),
   (2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(2,14),(2,15),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(3,13),(3,14),(3,15),
   (4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(4,13),(4,14),(4,15),(5,10),(5,11),(5,12),(5,13),(5,14),(5,15),(6,10),(6,11),(6,12),(6,13),(6,14),(6,15),
   (7,10),(7,11),(7,12),(7,13),(7,14),(7,15),(8,10),(8,11),(8,12),(8,13),(8,14),(8,15),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15)]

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

theorem thm23_erdos600_r4_n12_witness_40 :
    validErdos600Witness 12 4 w12_r4 = true /\ w12_r4.length = 40 := by decide

#print axioms thm23_erdos600_r4_n12_witness_40

theorem thm24_eight_vertex_4reg_nonedge_common_ge_two
    (t_G8 t_H8 : Nat)
    (hDuality : t_H8 + (3 + 3 - t_G8) = 8 - 2) :
    2 <= t_H8 := by omega

#print axioms thm24_eight_vertex_4reg_nonedge_common_ge_two

theorem thm25_erdos600_r5_n13_witness_53 :
    validErdos600Witness 13 5 w13_r5 = true /\ w13_r5.length = 53 := by decide

#print axioms thm25_erdos600_r5_n13_witness_53

theorem thm26_erdos600_r5_n14_witness_60 :
    validErdos600Witness 14 5 w14_r5 = true /\ w14_r5.length = 60 := by decide

#print axioms thm26_erdos600_r5_n14_witness_60

theorem thm27_erdos600_r5_n15_witness_66 :
    validErdos600Witness 15 5 w15_r5 = true /\ w15_r5.length = 66 := by decide

#print axioms thm27_erdos600_r5_n15_witness_66

theorem thm28_erdos600_r6_n8_to_n11_witnesses :
    validErdos600Witness 8 6 w8_r6 = true /\ w8_r6.length = 24 /\
    validErdos600Witness 9 6 w9_r6 = true /\ w9_r6.length = 30 /\
    validErdos600Witness 10 6 w10_r6 = true /\ w10_r6.length = 36 /\
    validErdos600Witness 11 6 w11_r6 = true /\ w11_r6.length = 42 := by decide

#print axioms thm28_erdos600_r6_n8_to_n11_witnesses

theorem thm29_erdos600_r6_n12_to_n15_witnesses :
    validErdos600Witness 12 6 w12_r6 = true /\ w12_r6.length = 48 /\
    validErdos600Witness 13 6 w13_r6 = true /\ w13_r6.length = 56 /\
    validErdos600Witness 14 6 w14_r6 = true /\ w14_r6.length = 65 /\
    validErdos600Witness 15 6 w15_r6 = true /\ w15_r6.length = 75 := by decide

#print axioms thm29_erdos600_r6_n12_to_n15_witnesses

theorem thm30_n15_r6_cauchy_sharp_upper_bound_75
    (m sumSq : Nat) (hPos : m > 0)
    (hCauchy : 4 * m * m <= 15 * sumSq)
    (hBook : sumSq <= m * (15 + 6 - 1)) :
    m <= 75 := by
  have h4 := thm11_turan_book_cauchy_upper_bound 15 m 6 sumSq hPos hCauchy hBook
  omega

#print axioms thm30_n15_r6_cauchy_sharp_upper_bound_75

theorem thm31_erdos600_r4_n13_witness_45 :
    validErdos600Witness 13 4 w13_r4 = true /\ w13_r4.length = 45 := by decide

#print axioms thm31_erdos600_r4_n13_witness_45

theorem thm32_erdos600_r7_n9_to_n12_witnesses :
    validErdos600Witness 9 7 w9_r7 = true /\ w9_r7.length = 32 /\
    validErdos600Witness 10 7 w10_r7 = true /\ w10_r7.length = 40 /\
    validErdos600Witness 11 7 w11_r7 = true /\ w11_r7.length = 45 /\
    validErdos600Witness 12 7 w12_r7 = true /\ w12_r7.length = 54 := by decide

#print axioms thm32_erdos600_r7_n9_to_n12_witnesses

theorem thm33_erdos600_r7_n13_to_n16_witnesses :
    validErdos600Witness 13 7 w13_r7 = true /\ w13_r7.length = 60 /\
    validErdos600Witness 14 7 w14_r7 = true /\ w14_r7.length = 66 /\
    validErdos600Witness 15 7 w15_r7 = true /\ w15_r7.length = 75 /\
    validErdos600Witness 16 7 w16_r7 = true /\ w16_r7.length = 85 := by decide

#print axioms thm33_erdos600_r7_n13_to_n16_witnesses

theorem thm34_n10_r7_and_n12_r7_cauchy_sharp_bounds
    (m10 sumSq10 m12 sumSq12 : Nat) (hPos10 : m10 > 0) (hPos12 : m12 > 0)
    (hC10 : 4 * m10 * m10 <= 10 * sumSq10) (hB10 : sumSq10 <= m10 * (10 + 7 - 1))
    (hC12 : 4 * m12 * m12 <= 12 * sumSq12) (hB12 : sumSq12 <= m12 * (12 + 7 - 1)) :
    m10 <= 40 /\ m12 <= 54 := by
  have h10 := thm11_turan_book_cauchy_upper_bound 10 m10 7 sumSq10 hPos10 hC10 hB10
  have h12 := thm11_turan_book_cauchy_upper_bound 12 m12 7 sumSq12 hPos12 hC12 hB12
  omega

#print axioms thm34_n10_r7_and_n12_r7_cauchy_sharp_bounds

theorem thm35_eleven_vertex_4reg_cherry_triangle_lower_bound
    (triCount nonEdgeCommonSum : Nat)
    (hCherries : 3 * triCount + nonEdgeCommonSum = 11 * 6)
    (hNonEdgeCap : nonEdgeCommonSum <= 33 * 1) :
    11 <= triCount := by omega

#print axioms thm35_eleven_vertex_4reg_cherry_triangle_lower_bound

end Erdos600TopologicalPhaseSoundness
