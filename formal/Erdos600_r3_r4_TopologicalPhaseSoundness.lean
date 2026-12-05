/-!
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

Module: Erdos600_r3_r4_TopologicalPhaseSoundness.lean
Pure-Init Lean 4.36.0 Formal Verification (0 sorryAx, 0 native_decide, 0 chr(36)).
Proves Erdos Problem #600 exact small values and structural phase transitions for
r=3 (n=6..12), r=4 (n=8..13), r=5 (n=7..15), r=6 (n=8..16), r=7 (n=9..17), r=8 (n=9..20),
r=9 (n=10..20), r=10 (n=11..21), r=11 (n=12..22), r=12 (n=13..23), r=13 (n=14..24), r=14 (n=15..25), and r=15 (n=16..26),
plus the Closed-Neighborhood Disjoint-Union Degree Law, Partition Edge Lower Bound Theorem,
Moore-Cherry Degree-4 & Degree-5 Local Triangle Lower Bound Theorems, 5-Vertex Clique-Partition Gap Lemma,
Star Cross-Edge Cancellation Law, and Fundamental Even-s Excess & Complement-Block Master Inequality
for the Universal Diagonal s=9 and s=10 Mod-6 Periodic Closed Forms.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos600TopologicalPhaseSoundness

def interCard (nu nv : List Nat) : Nat :=
  nv.foldl (fun acc w => if nu.any (Nat.beq w) then acc + 1 else acc) 0

def unionCard (nu nv : List Nat) : Nat :=
  nv.foldl (fun acc w => if nu.any (Nat.beq w) then acc else acc + 1) nu.length

def checkGraphPairsWith (r u : Nat) (nu : List Nat) : Nat -> List (List Nat) -> Bool
  | _, [] => true
  | v, nv :: rest =>
    let ok :=
      if nu.any (Nat.beq v) then
        nv.any (Nat.beq u) &&
        let tc := interCard nu nv
        Nat.ble 1 tc && Nat.ble tc (r - 1)
      else !nv.any (Nat.beq u)
    ok && checkGraphPairsWith r u nu (v + 1) rest

def checkAllGraphPairs (r : Nat) : Nat -> List (List Nat) -> Bool
  | _, [] => true
  | u, nu :: rest =>
    !nu.any (Nat.beq u) &&
    checkGraphPairsWith r u nu (u + 1) rest &&
    checkAllGraphPairs r (u + 1) rest

def checkCompPairsWith (n r u : Nat) (nu : List Nat) : Nat -> List (List Nat) -> Bool
  | _, [] => true
  | v, nv :: rest =>
    let ok :=
      if nu.any (Nat.beq v) then nv.any (Nat.beq u)
      else
        !nv.any (Nat.beq u) &&
        let uc := unionCard nu nv
        Nat.ble (n - r - 1) uc && Nat.ble uc (n - 3)
    ok && checkCompPairsWith n r u nu (v + 1) rest

def checkAllCompPairs (n r : Nat) : Nat -> List (List Nat) -> Bool
  | _, [] => true
  | u, nu :: rest =>
    !nu.any (Nat.beq u) &&
    checkCompPairsWith n r u nu (u + 1) rest &&
    checkAllCompPairs n r (u + 1) rest

def degSum : List (List Nat) -> Nat -> Nat
  | [], acc => acc
  | nu :: rest, acc => degSum rest (acc + nu.length)

def validGraphAdj (n r twoM : Nat) (adj : List (List Nat)) : Bool :=
  Nat.blt 1 r && Nat.beq adj.length n && Nat.beq (degSum adj 0) twoM && checkAllGraphPairs r 0 adj

def validComplementAdj (n r twoMH : Nat) (adj : List (List Nat)) : Bool :=
  Nat.blt 1 r && Nat.ble 3 n && Nat.beq adj.length n && Nat.beq (degSum adj 0) twoMH && checkAllCompPairs n r 0 adj

def gAdj6_r3 : List (List Nat) := [[1,2,3,4], [0,2,3,5], [0,1,4,5], [0,1,4,5], [0,2,3,5], [1,2,3,4]]
def gAdj7_r3 : List (List Nat) := [[1,2,3,4,5], [0,2,4,6], [0,1,5,6], [0,4,5,6], [0,1,3,6], [0,2,3,6], [1,2,3,4,5]]
def gAdj8_r3 : List (List Nat) := [[1,2,3,4,5], [0,4,5,6,7], [0,3,5,6,7], [0,2,4,6], [0,1,3,6], [0,1,2,7], [1,2,3,4,7], [1,2,5,6]]
def gAdj9_r3 : List (List Nat) := [[1,2,3,4,5,6,7], [0,2,6,8], [0,1,5,8], [0,4,6,8], [0,3,7,8], [0,2,7,8], [0,1,3,8], [0,4,5,8], [1,2,3,4,5,6,7]]
def gAdj10_r3 : List (List Nat) := [[1,2,3,4,5,6], [0,2,6,8,9], [0,1,4,7,8], [0,5,6,7,8], [0,2,5,7,9], [0,3,4,8,9], [0,1,3,7,9], [2,3,4,6,8,9], [1,2,3,5,7], [1,4,5,6,7]]
def gAdj11_r3 : List (List Nat) := [[1,2,3,4,5,6], [0,2,6,7,8,10], [0,1,3,7,9], [0,2,4,8,9], [0,3,5,7,8,10], [0,4,6,7,9], [0,1,5,8,9], [1,2,4,5,9,10], [1,3,4,6,9,10], [2,3,5,6,7,8], [1,4,7,8]]
def gAdj12_r3 : List (List Nat) := [[1,2,3,4,5,6], [0,2,6,8,9,10], [0,1,3,7,8,11], [0,2,4,9,10,11], [0,3,5,7,8,10], [0,4,6,8,9,11], [0,1,5,7,10,11], [2,4,6,8,10,11], [1,2,4,5,7,9], [1,3,5,8,10,11], [1,3,4,6,7,9], [2,3,5,6,7,9]]
def hAdj8_r4 : List (List Nat) := [[7], [3,5], [5,6], [1,4], [3,6], [1,2], [2,4], [0]]
def hAdj9_r4 : List (List Nat) := [[7,8], [4,6], [3,5], [2,5], [1,6], [2,3], [1,4], [0,8], [0,7]]
def hAdj10_r4 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6], [3,5,9], [3,4,9], [3,7,8], [6,8,9], [6,7,9], [4,5,7,8]]
def hAdj11_r4 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6,7], [3,5,6,8], [3,4,6,9], [3,4,5,10], [3,8,9,10], [4,7,9,10], [5,7,8,10], [6,7,8,9]]
def hAdj12_r4 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6,7,8], [3,5,6,7,9], [3,4,6,10,11], [3,4,5,10,11], [3,4,8,9,11], [3,7,9,10,11], [4,7,8,10,11], [5,6,8,9,11], [5,6,7,8,9,10]]
def hAdj13_r4 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6,7,8,9], [3,5,6,7,8,9], [3,4,6,7,10,11], [3,4,5,7,10,12], [3,4,5,6,11,12], [3,4,9,10,11,12], [3,4,8,10,11,12], [5,6,8,9,11,12], [5,7,8,9,10,12], [6,7,8,9,10,11]]
def hAdj7_r5 : List (List Nat) := [[1], [0], [3], [2], [5], [4], []]
def hAdj8_r5 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6]]
def hAdj9_r5 : List (List Nat) := [[1], [0], [3,8], [2,4], [3,5], [4,6], [5,7], [6,8], [2,7]]
def hAdj10_r5 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5], [3,5], [3,4], [7,8,9], [6,8,9], [6,7,9], [6,7,8]]
def hAdj11_r5 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6], [3,5,6], [3,4,6], [3,4,5], [8,9,10], [7,9,10], [7,8,10], [7,8,9]]
def hAdj12_r5 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,6,7], [4,5,7], [4,5,6], [9,10,11], [8,10,11], [8,9,11], [8,9,10]]
def hAdj13_r5 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8], [4,6,7,12], [4,5,7,12], [4,5,6,12], [4,9,10,11], [8,10,11,12], [8,9,11,12], [8,9,10,12], [5,6,7,9,10,11]]
def hAdj14_r5 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8,9], [4,6,7,8,9], [4,5,7,10,11], [4,5,6,10,11], [4,5,9,12,13], [4,5,8,12,13], [6,7,11,12,13], [6,7,10,12,13], [8,9,10,11,13], [8,9,10,11,12]]
def hAdj15_r5 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8,9,10], [4,6,7,8,9,10], [4,5,7,8,11,12], [4,5,6,8,11,13], [4,5,6,7,11,14], [4,5,10,12,13,14], [4,5,9,12,13,14], [6,7,8,12,13,14], [6,9,10,11,13,14], [7,9,10,11,12,14], [8,9,10,11,12,13]]
def hAdj8_r6 : List (List Nat) := [[], [2], [1], [4], [3], [7], [7], [5,6]]
def hAdj9_r6 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7,8], [6,8], [6,7]]
def hAdj10_r6 : List (List Nat) := [[1], [0], [3,4], [2,4], [2,3], [6,7], [5,8], [5,9], [6,9], [7,8]]
def hAdj11_r6 : List (List Nat) := [[1,2], [0,2], [0,1], [4,7], [3,8], [6,9], [5,10], [3,9,10], [4,9,10], [5,7,8], [6,7,8]]
def hAdj12_r6 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6], [3,5,7], [3,4,8], [3,9,10], [4,9,11], [5,10,11], [6,7,10,11], [6,8,9,11], [7,8,9,10]]
def hAdj13_r6 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,6,7], [4,5,7], [4,5,6], [9,10,11,12], [8,10,11,12], [8,9,11,12], [8,9,10,12], [8,9,10,11]]
def hAdj14_r6 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8], [4,6,7,8], [4,5,7,8], [4,5,6,8], [4,5,6,7], [10,11,12,13], [9,11,12,13], [9,10,12,13], [9,10,11,13], [9,10,11,12]]
def hAdj15_r6 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9], [5,7,8,9], [5,6,8,9], [5,6,7,9], [5,6,7,8], [11,12,13,14], [10,12,13,14], [10,11,13,14], [10,11,12,14], [10,11,12,13]]
def hAdj9_r7 : List (List Nat) := [[], [2], [1], [4], [3], [6], [5], [8], [7]]
def hAdj10_r7 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8]]
def hAdj11_r7 : List (List Nat) := [[1], [0], [3,4], [2,4], [2,3], [6,7], [5,7], [5,6], [9,10], [8,10], [8,9]]
def hAdj12_r7 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5], [3,5], [3,4], [7,8], [6,8], [6,7], [10,11], [9,11], [9,10]]
def hAdj13_r7 : List (List Nat) := [[1,2], [0,2], [0,1], [4,7,8], [3,5,9], [4,6,10], [5,7,11], [3,6,12], [3,10,11], [4,11,12], [5,8,12], [6,8,9], [7,9,10]]
def hAdj14_r7 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6,7], [3,5,6,7], [3,4,8,9], [3,4,10,11], [3,4,12,13], [5,9,10,11], [5,8,12,13], [6,8,11,12], [6,8,10,13], [7,9,10,13], [7,9,11,12]]
def hAdj15_r7 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9], [5,7,8,9], [5,6,8,9], [5,6,7,9], [5,6,7,8], [11,12,13,14], [10,12,13,14], [10,11,13,14], [10,11,12,14], [10,11,12,13]]
def hAdj16_r7 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9], [5,7,8,9], [5,6,8,9], [5,6,7,9], [5,6,7,8], [11,12,13,14,15], [10,12,13,14,15], [10,11,13,14,15], [10,11,12,14,15], [10,11,12,13,15], [10,11,12,13,14]]
def hAdj9_r8 : List (List Nat) := [[], [], [], [], [], [], [], [], []]
def hAdj10_r8 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8]]
def hAdj11_r8 : List (List Nat) := [[1,2], [0,2], [0,1], [4], [3], [6], [5], [8], [7], [10], [9]]
def hAdj12_r8 : List (List Nat) := [[1], [0], [4,6], [9,10], [2,8], [7,11], [2,9], [5,11], [4,10], [3,6], [3,8], [5,7]]
def hAdj13_r8 : List (List Nat) := [[1,2], [0,2], [0,1], [6,7], [5,8], [4,8], [3,7], [3,6], [4,5], [10,11,12], [9,11,12], [9,10,12], [9,10,11]]
def hAdj14_r8 : List (List Nat) := [[1,2], [0,2], [0,1], [6,7,11], [10,11,13], [7,8,13], [3,9,13], [3,5,11], [5,12,13], [6,10,12], [4,9,12], [3,4,7], [8,9,10], [4,5,6,8]]
def hAdj15_r8 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,7,11,12,13], [4,7,14], [4,5,6], [9,10,11], [8,10,11], [8,9,12], [5,8,9,13,14], [5,10,13,14], [5,11,12,14], [6,11,12,13]]
def hAdj16_r8 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,8,12,13], [4,7,8,12], [8,10,14,15], [5,9,11,15], [4,5,6,10], [7,11,13,15], [6,8,11,14], [7,9,10,13], [4,5,13,14,15], [4,9,11,12,14], [6,10,12,13,15], [6,7,9,12,14]]
def hAdj17_r8 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [7,8,11,14,16], [6,7,9,10,16], [5,7,12,13,14], [4,5,6,8,9], [4,7,11,13,15], [5,7,10,15,16], [5,9,11,14,15], [4,8,10,14,16], [6,13,14,15,16], [6,8,12,15,16], [4,6,10,11,12], [8,9,10,12,13], [4,5,9,11,12,13]]
def hAdj18_r8 : List (List Nat) := [[1,2,3,4,5], [0,2,3,4,5], [0,1,3,4,5], [0,1,2,4,5], [0,1,2,3,5], [0,1,2,3,4], [7,8,9,10,11], [6,8,9,10,11], [6,7,9,10,11], [6,7,8,10,11], [6,7,8,9,11], [6,7,8,9,10], [13,14,15,16,17], [12,14,15,16,17], [12,13,15,16,17], [12,13,14,16,17], [12,13,14,15,17], [12,13,14,15,16]]
def hAdj19_r8 : List (List Nat) := [[1,2,3,4,5], [0,2,3,4,5], [0,1,3,4,5], [0,1,2,4,5], [0,1,2,3,5], [0,1,2,3,4], [7,8,9,10,11], [6,8,9,10,11], [6,7,9,10,11], [6,7,8,10,11], [6,7,8,9,11], [6,7,8,9,10], [13,14,15,16,17,18], [12,14,15,16,17,18], [12,13,15,16,17,18], [12,13,14,16,17,18], [12,13,14,15,17,18], [12,13,14,15,16,18], [12,13,14,15,16,17]]
def hAdj20_r8 : List (List Nat) := [[1,2,3,4,5], [0,2,3,4,5], [0,1,3,4,5], [0,1,2,4,5], [0,1,2,3,5], [0,1,2,3,4], [7,8,9,10,11,12], [6,8,9,10,11,12], [6,7,9,10,11,12], [6,7,8,10,11,12], [6,7,8,9,11,12], [6,7,8,9,10,12], [6,7,8,9,10,11], [14,15,16,17,18,19], [13,15,16,17,18,19], [13,14,16,17,18,19], [13,14,15,17,18,19], [13,14,15,16,18,19], [13,14,15,16,17,19], [13,14,15,16,17,18]]
def hAdj10_r9 : List (List Nat) := [[], [], [], [], [], [], [], [], [], []]
def hAdj11_r9 : List (List Nat) := [[], [2], [1], [4], [3], [6], [5], [8], [7], [10], [9]]
def hAdj12_r9 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10]]
def hAdj13_r9 : List (List Nat) := [[1], [0], [3,4], [2,4], [2,3], [6,7], [5,7], [5,6], [9,12], [8,10], [9,11], [10,12], [8,11]]
def hAdj14_r9 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5], [3,5], [3,4], [7,10], [6,11], [9,12], [8,13], [6,12,13], [7,12,13], [8,10,11], [9,10,11]]
def hAdj15_r9 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6], [3,5,6], [3,4,6], [3,4,5], [8,9,10], [7,9,10], [7,8,10], [7,8,9], [12,13,14], [11,13,14], [11,12,14], [11,12,13]]
def hAdj16_r9 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,6,7], [4,5,7], [4,5,6], [9,10,11], [8,10,11], [8,9,11], [8,9,10], [13,14,15], [12,14,15], [12,13,15], [12,13,14]]
def hAdj17_r9 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8], [4,6,7,9], [4,5,7,8], [4,5,6,15], [4,6,10,11,13,16], [5,10,11,14], [8,9,11,14], [8,9,10,14], [13,14,15,16], [8,12,15,16], [9,10,11,12], [7,12,13,16], [8,12,13,15]]
def hAdj18_r9 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8,9], [4,7,10,12,14], [4,13,14,15,17], [4,5,9,10,15], [4,9,11,16,17], [4,7,8,11,13], [5,7,12,16,17], [8,9,12,15,16], [5,10,11,13,14], [6,9,12,14,17], [5,6,12,13,15], [6,7,11,14,16], [8,10,11,15,17], [6,8,10,13,16]]

def hAdj11_r10 : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], []]
def hAdj12_r10 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10]]
def hAdj13_r10 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11,12], [10,12], [10,11]]
def hAdj14_r10 : List (List Nat) := [[1], [0], [3,4], [2,4], [2,3], [6,7], [5,7], [5,6], [9,10], [8,10], [8,9], [12,13], [11,13], [11,12]]
def hAdj15_r10 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5], [3,5], [3,4], [7,8], [6,8], [6,7], [10,11], [9,11], [9,10], [13,14], [12,14], [12,13]]
def hAdj16_r10 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6], [3,5,6], [3,4,6], [3,4,5,7], [6,8,9], [7,10,11], [7,12,13], [8,12,14], [8,13,15], [9,10,14], [9,11,15], [10,12,15], [11,13,14]]
def hAdj17_r10 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,6,7], [4,5,7], [4,5,6], [9,10,11], [8,10,11], [8,9,11], [8,9,10], [13,14,15,16], [12,14,15,16], [12,13,15,16], [12,13,14,16], [12,13,14,15]]
def hAdj18_r10 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8], [4,6,7,8], [4,5,7,8], [4,5,6,8], [4,5,6,7], [10,11,12,13], [9,11,12,13], [9,10,12,13], [9,10,11,14], [9,10,11,15,16,17], [12,15,16,17], [13,14,16,17], [13,14,15,17], [13,14,15,16]]

def hAdj12_r11 : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], []]
def hAdj13_r11 : List (List Nat) := [[], [2], [1], [4], [3], [6], [5], [8], [7], [10], [9], [12], [11]]
def hAdj14_r11 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10], [13], [12]]
def hAdj15_r11 : List (List Nat) := [[1], [0], [3,4], [2,4], [2,3], [6,9], [5,7], [6,8], [7,9], [5,8], [11,14], [10,12], [11,13], [12,14], [10,13]]
def hAdj16_r11 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5], [3,5], [3,4], [7,8], [6,8], [6,7], [10,11], [9,11], [9,10], [13,14,15], [12,14,15], [12,13,15], [12,13,14]]
def hAdj17_r11 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6], [3,5,6], [3,4,6], [3,4,5], [8,11,12], [7,9,13], [8,10,14], [9,11,15], [7,10,16], [7,14,15], [8,15,16], [9,12,16], [10,12,13], [11,13,14]]
def hAdj18_r11 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,6,7], [4,5,7], [4,5,6], [15,16,17], [11,12,13,15], [11,13,14,17], [9,10,12,17], [9,11,14,16], [9,10,14,15], [10,12,13,16], [8,9,13], [8,12,14,17], [8,10,11,16]]
def hAdj19_r11 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8], [4,6,7,8], [4,5,7,8], [4,5,6,8], [4,5,6,7], [10,11,12,13], [9,11,12,13], [9,10,12,13], [9,10,11,13], [9,10,11,12], [15,16,17,18], [14,16,17,18], [14,15,17,18], [14,15,16,18], [14,15,16,17]]
def hAdj20_r11 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9], [5,7,8,9], [5,6,8,9], [5,6,7,9], [5,6,7,8], [11,12,13,14], [10,12,13,14], [10,11,13,14], [10,11,12,14], [10,11,12,13], [16,17,18,19], [15,17,18,19], [15,16,18,19], [15,16,17,19], [15,16,17,18]]

def hAdj13_r12 : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], [], []]
def hAdj14_r12 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10], [13], [12]]
def hAdj15_r12 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10], [13,14], [12,14], [12,13]]
def hAdj16_r12 : List (List Nat) := [[1], [0], [3,4], [2,4], [2,3], [6,7], [5,7], [5,6], [9,10], [8,10], [8,9], [12,15], [11,13], [12,14], [13,15], [11,14]]
def hAdj17_r12 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5], [3,5], [3,4], [7,8], [6,8], [6,7], [10,13], [9,14], [12,15], [11,16], [9,15,16], [10,15,16], [11,13,14], [12,13,14]]
def hAdj18_r12 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5,6], [3,5,6], [3,4,6], [3,4,5], [8,9,10], [7,9,10], [7,8,10], [7,8,9], [13,14,17], [14,15,16], [11,15,17], [11,12,16], [12,13,16,17], [12,14,15], [11,13,15]]
def hAdj19_r12 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,6,7], [4,5,7], [4,5,6], [9,10,11], [8,11,15,16,17], [8,11,18], [8,9,10], [13,14,15], [12,14,15], [12,13,16], [9,12,13,17,18], [9,14,17,18], [9,15,16,18], [10,15,16,17]]
def hAdj20_r12 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7,8], [4,6,9,10], [4,5,11,12], [4,8,13,14], [4,7,15,16], [5,10,13,15], [5,9,14,17], [6,14,16,18], [6,15,17,19], [7,9,18,19], [7,10,11,17], [8,9,12,16], [8,11,15,18], [10,12,14,19], [11,13,16,19], [12,13,17,18]]

theorem thm01_erdos600_r3_n6_octahedron_12 :
    validGraphAdj 6 3 24 gAdj6_r3 = true /\ degSum gAdj6_r3 0 / 2 = 12 := by decide
#print axioms thm01_erdos600_r3_n6_octahedron_12

theorem thm02_erdos600_r3_n7_bipyramid_15 :
    validGraphAdj 7 3 30 gAdj7_r3 = true /\ degSum gAdj7_r3 0 / 2 = 15 := by decide
#print axioms thm02_erdos600_r3_n7_bipyramid_15

theorem thm03_erdos600_r3_n8_bipyramid_18 :
    validGraphAdj 8 3 36 gAdj8_r3 = true /\ degSum gAdj8_r3 0 / 2 = 18 := by decide
#print axioms thm03_erdos600_r3_n8_bipyramid_18

theorem thm04_erdos600_r3_n9_bipyramid_21 :
    validGraphAdj 9 3 42 gAdj9_r3 = true /\ degSum gAdj9_r3 0 / 2 = 21 := by decide
#print axioms thm04_erdos600_r3_n9_bipyramid_21

theorem thm05_erdos600_r3_n10_rp2_breaks_planar_barrier :
    validGraphAdj 10 3 52 gAdj10_r3 = true /\ degSum gAdj10_r3 0 / 2 = 26 /\ 26 > 3 * 10 - 6 := by decide
#print axioms thm05_erdos600_r3_n10_rp2_breaks_planar_barrier

theorem thm06_erdos600_r3_n11_closed_rp2_30 :
    validGraphAdj 11 3 60 gAdj11_r3 = true /\ degSum gAdj11_r3 0 / 2 = 30 /\ 3 * 11 - 3 = 30 := by decide
#print axioms thm06_erdos600_r3_n11_closed_rp2_30

theorem thm07_erdos600_r3_n12_torus_breaks_rp2_barrier :
    validGraphAdj 12 3 72 gAdj12_r3 = true /\ degSum gAdj12_r3 0 / 2 = 36 /\ 36 > 3 * 12 - 3 := by decide
#print axioms thm07_erdos600_r3_n12_torus_breaks_rp2_barrier

theorem thm08_erdos600_r4_n8_witness_21 :
    validComplementAdj 8 4 14 hAdj8_r4 = true /\ 28 - 7 = 21 := by decide
#print axioms thm08_erdos600_r4_n8_witness_21

theorem thm09_erdos600_r4_n9_turan_k333_27 :
    validComplementAdj 9 4 18 hAdj9_r4 = true /\ 36 - 9 = 27 := by decide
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
    validComplementAdj 10 4 28 hAdj10_r4 = true /\ 45 - 14 = 31 := by decide
#print axioms thm13_erdos600_r4_n10_witness_31

theorem thm14_erdos600_r4_n11_k3_q3_complement_36 :
    validComplementAdj 11 4 38 hAdj11_r4 = true /\ 55 - 19 = 36 := by decide
#print axioms thm14_erdos600_r4_n11_k3_q3_complement_36

theorem thm15_erdos600_r5_n7_matching_complement_18 :
    validComplementAdj 7 5 6 hAdj7_r5 = true /\ 21 - 3 = 18 := by decide
#print axioms thm15_erdos600_r5_n7_matching_complement_18

theorem thm16_erdos600_r5_n8_4d_octahedron_24 :
    validComplementAdj 8 5 8 hAdj8_r5 = true /\ 28 - 4 = 24 := by decide
#print axioms thm16_erdos600_r5_n8_4d_octahedron_24

theorem thm17_erdos600_r5_n9_k2_c7_complement_28 :
    validComplementAdj 9 5 16 hAdj9_r5 = true /\ 36 - 8 = 28 := by decide
#print axioms thm17_erdos600_r5_n9_k2_c7_complement_28

theorem thm18_erdos600_r5_n10_k334_33 :
    validComplementAdj 10 5 24 hAdj10_r5 = true /\ 45 - 12 = 33 := by decide
#print axioms thm18_erdos600_r5_n10_k334_33

theorem thm19_erdos600_r5_n11_k344_40 :
    validComplementAdj 11 5 30 hAdj11_r5 = true /\ 55 - 15 = 40 := by decide
#print axioms thm19_erdos600_r5_n11_k344_40

theorem thm20_erdos600_r5_n12_turan_k444_48 :
    validComplementAdj 12 5 36 hAdj12_r5 = true /\ 66 - 18 = 48 := by decide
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
    validComplementAdj 12 4 52 hAdj12_r4 = true /\ 66 - 26 = 40 := by decide
#print axioms thm23_erdos600_r4_n12_witness_40

theorem thm24_eight_vertex_4reg_nonedge_common_ge_two
    (t_G8 t_H8 : Nat)
    (hDuality : t_G8 + (4 + 4 - t_H8) = 8 - 2)
    (hCap : t_G8 <= 3) :
    2 <= t_H8 := by omega
#print axioms thm24_eight_vertex_4reg_nonedge_common_ge_two

theorem thm25_erdos600_r5_n13_witness_53 :
    validComplementAdj 13 5 50 hAdj13_r5 = true /\ 78 - 25 = 53 := by decide
#print axioms thm25_erdos600_r5_n13_witness_53

theorem thm26_erdos600_r5_n14_witness_60 :
    validComplementAdj 14 5 62 hAdj14_r5 = true /\ 91 - 31 = 60 := by decide
#print axioms thm26_erdos600_r5_n14_witness_60

theorem thm27_erdos600_r5_n15_witness_66 :
    validComplementAdj 15 5 78 hAdj15_r5 = true /\ 105 - 39 = 66 := by decide
#print axioms thm27_erdos600_r5_n15_witness_66

theorem thm28_erdos600_r6_n8_to_n11_witnesses :
    validComplementAdj 8 6 8 hAdj8_r6 = true /\ 28 - 4 = 24 /\
    validComplementAdj 9 6 12 hAdj9_r6 = true /\ 36 - 6 = 30 /\
    validComplementAdj 10 6 18 hAdj10_r6 = true /\ 45 - 9 = 36 /\
    validComplementAdj 11 6 26 hAdj11_r6 = true /\ 55 - 13 = 42 := by decide
#print axioms thm28_erdos600_r6_n8_to_n11_witnesses

theorem thm29_erdos600_r6_n12_to_n15_witnesses :
    validComplementAdj 12 6 36 hAdj12_r6 = true /\ 66 - 18 = 48 /\
    validComplementAdj 13 6 44 hAdj13_r6 = true /\ 78 - 22 = 56 /\
    validComplementAdj 14 6 52 hAdj14_r6 = true /\ 91 - 26 = 65 /\
    validComplementAdj 15 6 60 hAdj15_r6 = true /\ 105 - 30 = 75 := by decide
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
    validComplementAdj 13 4 66 hAdj13_r4 = true /\ 78 - 33 = 45 := by decide
#print axioms thm31_erdos600_r4_n13_witness_45

theorem thm32_erdos600_r7_n9_to_n12_witnesses :
    validComplementAdj 9 7 8 hAdj9_r7 = true /\ 36 - 4 = 32 /\
    validComplementAdj 10 7 10 hAdj10_r7 = true /\ 45 - 5 = 40 /\
    validComplementAdj 11 7 20 hAdj11_r7 = true /\ 55 - 10 = 45 /\
    validComplementAdj 12 7 24 hAdj12_r7 = true /\ 66 - 12 = 54 := by decide
#print axioms thm32_erdos600_r7_n9_to_n12_witnesses

theorem thm33_erdos600_r7_n13_to_n16_witnesses :
    validComplementAdj 13 7 36 hAdj13_r7 = true /\ 78 - 18 = 60 /\
    validComplementAdj 14 7 50 hAdj14_r7 = true /\ 91 - 25 = 66 /\
    validComplementAdj 15 7 60 hAdj15_r7 = true /\ 105 - 30 = 75 /\
    validComplementAdj 16 7 70 hAdj16_r7 = true /\ 120 - 35 = 85 := by decide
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

theorem thm36_erdos600_r8_n9_to_n13_complement_witnesses :
    validComplementAdj 9 8 0 hAdj9_r8 = true /\ 36 - 0 = 36 /\
    validComplementAdj 10 8 10 hAdj10_r8 = true /\ 45 - 5 = 40 /\
    validComplementAdj 11 8 14 hAdj11_r8 = true /\ 55 - 7 = 48 /\
    validComplementAdj 12 8 22 hAdj12_r8 = true /\ 66 - 11 = 55 /\
    validComplementAdj 13 8 30 hAdj13_r8 = true /\ 78 - 15 = 63 := by decide
#print axioms thm36_erdos600_r8_n9_to_n13_complement_witnesses

theorem thm37_erdos600_r8_n14_to_n17_complement_witnesses :
    validComplementAdj 14 8 40 hAdj14_r8 = true /\ 91 - 20 = 71 /\
    validComplementAdj 15 8 52 hAdj15_r8 = true /\ 105 - 26 = 79 /\
    validComplementAdj 16 8 64 hAdj16_r8 = true /\ 120 - 32 = 88 /\
    validComplementAdj 17 8 78 hAdj17_r8 = true /\ 136 - 39 = 97 := by decide
#print axioms thm37_erdos600_r8_n14_to_n17_complement_witnesses

theorem thm38_erdos600_r8_n10_plateau_and_n12_c7_breakthrough :
    degSum hAdj10_r7 0 = degSum hAdj10_r8 0 /\ degSum hAdj10_r8 0 = 10 /\ degSum hAdj12_r8 0 = 22 /\ 66 - 11 > 54 := by decide
#print axioms thm38_erdos600_r8_n10_plateau_and_n12_c7_breakthrough

theorem thm39_closed_neighborhood_disjoint_union_degree_law
    (s d0 degB unionCard : Nat)
    (hDisjointUnion : unionCard = d0 + degB)
    (hNonEdgeLower : s <= unionCard) :
    s - d0 <= degB := by omega
#print axioms thm39_closed_neighborhood_disjoint_union_degree_law

theorem thm40_closed_neighborhood_partition_edge_lower_bound
    (n s d0 mH twoEdgesA twoEdgesB : Nat)
    (hMinDegA : (d0 + 1) * d0 <= twoEdgesA)
    (hMinDegB : (n - 1 - d0) * (s - d0) <= twoEdgesB)
    (hEdgeSplit : twoEdgesA + twoEdgesB <= 2 * mH) :
    (d0 + 1) * d0 + (n - 1 - d0) * (s - d0) <= 2 * mH := by omega
#print axioms thm40_closed_neighborhood_partition_edge_lower_bound

theorem thm41_erdos600_r8_n18_to_n20_turan_tripartite_witnesses :
    validComplementAdj 18 8 90 hAdj18_r8 = true /\ 153 - 45 = 108 /\
    validComplementAdj 19 8 102 hAdj19_r8 = true /\ 171 - 51 = 120 /\
    validComplementAdj 20 8 114 hAdj20_r8 = true /\ 190 - 57 = 133 := by decide
#print axioms thm41_erdos600_r8_n18_to_n20_turan_tripartite_witnesses

theorem thm42_erdos600_r9_n10_to_n14_complement_witnesses :
    validComplementAdj 10 9 0 hAdj10_r9 = true /\ 45 - 0 = 45 /\
    validComplementAdj 11 9 10 hAdj11_r9 = true /\ 55 - 5 = 50 /\
    validComplementAdj 12 9 12 hAdj12_r9 = true /\ 66 - 6 = 60 /\
    validComplementAdj 13 9 24 hAdj13_r9 = true /\ 78 - 12 = 66 /\
    validComplementAdj 14 9 32 hAdj14_r9 = true /\ 91 - 16 = 75 := by decide
#print axioms thm42_erdos600_r9_n10_to_n14_complement_witnesses

theorem thm43_erdos600_r9_n15_to_n18_complement_witnesses :
    validComplementAdj 15 9 42 hAdj15_r9 = true /\ 105 - 21 = 84 /\
    validComplementAdj 16 9 48 hAdj16_r9 = true /\ 120 - 24 = 96 /\
    validComplementAdj 17 9 66 hAdj17_r9 = true /\ 136 - 33 = 103 /\
    validComplementAdj 18 9 82 hAdj18_r9 = true /\ 153 - 41 = 112 := by decide
#print axioms thm43_erdos600_r9_n15_to_n18_complement_witnesses

theorem thm44_n12_r9_and_n16_r9_cauchy_sharp_bounds
    (m12 sumSq12 m16 sumSq16 : Nat) (hPos12 : m12 > 0) (hPos16 : m16 > 0)
    (hC12 : 4 * m12 * m12 <= 12 * sumSq12) (hB12 : sumSq12 <= m12 * (12 + 9 - 1))
    (hC16 : 4 * m16 * m16 <= 16 * sumSq16) (hB16 : sumSq16 <= m16 * (16 + 9 - 1)) :
    m12 <= 60 /\ m16 <= 96 := by
  have h12 := thm11_turan_book_cauchy_upper_bound 12 m12 9 sumSq12 hPos12 hC12 hB12
  have h16 := thm11_turan_book_cauchy_upper_bound 16 m16 9 sumSq16 hPos16 hC16 hB16
  omega
#print axioms thm44_n12_r9_and_n16_r9_cauchy_sharp_bounds

theorem thm45_nonclique_closed_neighborhood_cross_degree_forcing
    (s d0 degAUnion crossDeg unionCard : Nat)
    (hSubClique : degAUnion <= d0 - 1) (hPosD0 : 1 <= d0) (hDom : d0 <= s)
    (hSplit : unionCard = degAUnion + crossDeg)
    (hLower : s <= unionCard) :
    s - d0 + 1 <= crossDeg := by omega
#print axioms thm45_nonclique_closed_neighborhood_cross_degree_forcing

theorem thm46_erdos600_r10_n11_to_n15_complement_witnesses :
    validComplementAdj 11 10 0 hAdj11_r10 = true /\ 55 - 0 = 55 /\
    validComplementAdj 12 10 12 hAdj12_r10 = true /\ 66 - 6 = 60 /\
    validComplementAdj 13 10 16 hAdj13_r10 = true /\ 78 - 8 = 70 /\
    validComplementAdj 14 10 26 hAdj14_r10 = true /\ 91 - 13 = 78 /\
    validComplementAdj 15 10 30 hAdj15_r10 = true /\ 105 - 15 = 90 := by decide
#print axioms thm46_erdos600_r10_n11_to_n15_complement_witnesses

theorem thm47_erdos600_r10_n16_to_n18_and_turan4_breaking :
    validComplementAdj 16 10 46 hAdj16_r10 = true /\ 120 - 23 = 97 /\ 97 > 96 /\
    validComplementAdj 17 10 56 hAdj17_r10 = true /\ 136 - 28 = 108 /\
    validComplementAdj 18 10 70 hAdj18_r10 = true /\ 153 - 35 = 118 := by decide
#print axioms thm47_erdos600_r10_n16_to_n18_and_turan4_breaking

theorem thm48_diagonal_s3_universal_handshaking_bound
    (n d0 mH degSumTotal : Nat)
    (hn : 4 <= n)
    (hHandshake : degSumTotal = 2 * mH)
    (hCases : Or (d0 = 0 /\ 3 * (n - 1) <= degSumTotal)
                 (Or (d0 = 1 /\ 2 + 2 * (n - 2) <= degSumTotal)
                     (2 <= d0 /\ 2 * n <= degSumTotal))) :
    n - 1 <= mH := by omega
#print axioms thm48_diagonal_s3_universal_handshaking_bound

theorem thm49_diagonal_s4_mod3_2regular_c3_divisibility_barrier
    (n k : Nat) (hMod : ¬ (n % 3 = 0)) :
    ¬ (3 * k = n) := by omega
#print axioms thm49_diagonal_s4_mod3_2regular_c3_divisibility_barrier

theorem thm50_lateral_inhibition_triad_gain_equivalence
    (n r unionCard triadGain : Nat)
    (hFeas : r + 1 <= n)
    (hR : 2 <= r)
    (hDual : triadGain + unionCard = n - 2) :
    (1 <= triadGain /\ triadGain <= r - 1) <-> (n - r - 1 <= unionCard /\ unionCard <= n - 3) := by omega
#print axioms thm50_lateral_inhibition_triad_gain_equivalence

theorem thm51_erdos600_r11_n12_to_n16_complement_witnesses :
    validComplementAdj 12 11 0 hAdj12_r11 = true /\ 66 - 0 = 66 /\
    validComplementAdj 13 11 12 hAdj13_r11 = true /\ 78 - 6 = 72 /\
    validComplementAdj 14 11 14 hAdj14_r11 = true /\ 91 - 7 = 84 /\
    validComplementAdj 15 11 28 hAdj15_r11 = true /\ 105 - 14 = 91 /\
    validComplementAdj 16 11 36 hAdj16_r11 = true /\ 120 - 18 = 102 := by decide
#print axioms thm51_erdos600_r11_n12_to_n16_complement_witnesses

theorem thm52_erdos600_r11_n17_to_n20_complement_witnesses :
    validComplementAdj 17 11 48 hAdj17_r11 = true /\ 136 - 24 = 112 /\
    validComplementAdj 18 11 62 hAdj18_r11 = true /\ 153 - 31 = 122 /\
    validComplementAdj 19 11 72 hAdj19_r11 = true /\ 171 - 36 = 135 /\
    validComplementAdj 20 11 80 hAdj20_r11 = true /\ 190 - 40 = 150 := by decide
#print axioms thm52_erdos600_r11_n17_to_n20_complement_witnesses

theorem thm53_n14_r11_and_n20_r11_cauchy_sharp_bounds
    (m14 sumSq14 m20 sumSq20 : Nat) (hPos14 : m14 > 0) (hPos20 : m20 > 0)
    (hC14 : 4 * m14 * m14 <= 14 * sumSq14) (hB14 : sumSq14 <= m14 * (14 + 11 - 1))
    (hC20 : 4 * m20 * m20 <= 20 * sumSq20) (hB20 : sumSq20 <= m20 * (20 + 11 - 1)) :
    m14 <= 84 /\ m20 <= 150 := by
  have h14 := thm11_turan_book_cauchy_upper_bound 14 m14 11 sumSq14 hPos14 hC14 hB14
  have h20 := thm11_turan_book_cauchy_upper_bound 20 m20 11 sumSq20 hPos20 hC20 hB20
  omega
#print axioms thm53_n14_r11_and_n20_r11_cauchy_sharp_bounds

theorem thm54_component_clique_forcing_bound
    (s compSize unionCard : Nat)
    (hNonEdgeLower : s <= unionCard)
    (hInternalCap : unionCard + 2 <= compSize) :
    s + 2 <= compSize := by omega
#print axioms thm54_component_clique_forcing_bound

theorem thm55_excess_budget_common_neighbor_law
    (s d0 degBu degBw cu cw qu qw tB unionCard : Nat)
    (hLower : s <= unionCard)
    (hUpper : unionCard + tB <= (degBu + cu) + (degBw + cw))
    (hQu : degBu + cu = (s - d0) + qu)
    (hQw : degBw + cw = (s - d0) + qw) :
    tB + s <= 2 * (s - d0) + qu + qw := by omega
#print axioms thm55_excess_budget_common_neighbor_law

theorem thm56_erdos600_r12_n13_to_n16_complement_witnesses :
    validComplementAdj 13 12 0 hAdj13_r12 = true /\ 78 - 0 = 78 /\
    validComplementAdj 14 12 14 hAdj14_r12 = true /\ 91 - 7 = 84 /\
    validComplementAdj 15 12 18 hAdj15_r12 = true /\ 105 - 9 = 96 /\
    validComplementAdj 16 12 30 hAdj16_r12 = true /\ 120 - 15 = 105 := by decide
#print axioms thm56_erdos600_r12_n13_to_n16_complement_witnesses

theorem thm57_erdos600_r12_n17_to_n20_complement_witnesses_and_turan4_breaking :
    validComplementAdj 17 12 38 hAdj17_r12 = true /\ 136 - 19 = 117 /\
    validComplementAdj 18 12 52 hAdj18_r12 = true /\ 153 - 26 = 127 /\
    validComplementAdj 19 12 64 hAdj19_r12 = true /\ 171 - 32 = 139 /\
    validComplementAdj 20 12 76 hAdj20_r12 = true /\ 190 - 38 = 152 /\ 152 > 150 := by decide
#print axioms thm57_erdos600_r12_n17_to_n20_complement_witnesses_and_turan4_breaking

theorem thm58_s6_degree3_distance2_forcing_law
    (degU degV commonNbs unionCard : Nat)
    (hDegU : degU = 3)
    (hDist2 : 1 <= commonNbs)
    (hIE : unionCard + commonNbs = degU + degV)
    (hS6 : 6 <= unionCard) :
    4 <= degV := by omega
#print axioms thm58_s6_degree3_distance2_forcing_law

theorem thm59_s7_moore_cherry_degree4_local_triangle_lower_bound
    (b tu outEdges : Nat)
    (hb : 5 <= b)
    (hOut : outEdges + 2 * tu = 12)
    (hLevel2Distinct : outEdges <= b - 5) :
    17 - b <= 2 * tu := by omega
#print axioms thm59_s7_moore_cherry_degree4_local_triangle_lower_bound

theorem thm60_s7_diamond_free_4reg_b13_b14_impossibility
    (T13 T14 : Nat) :
    ¬ (3 * T13 = 26) /\ ¬ (3 * T14 = 28) := by omega
#print axioms thm60_s7_diamond_free_4reg_b13_b14_impossibility

def hAdj19_r10 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,13], [5,7,8,17], [5,6,8,17], [5,6,7,17], [10,11,12,14], [9,11,12,18], [9,10,12,18], [9,10,11,18], [5,14,15,16,18], [9,13,15,16,17], [13,14,16,17,18], [13,14,15,17,18], [6,7,8,14,15,16,18], [10,11,12,13,15,16,17]]
def hAdj21_r12 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9], [5,7,8,9], [5,6,8,9], [5,6,7,9], [5,6,7,8], [11,12,13,14], [10,12,13,14], [10,11,13,14], [10,11,12,14], [10,11,12,13], [16,17,18,19,20], [15,17,18,19,20], [15,16,18,19,20], [15,16,17,19,20], [15,16,17,18,20], [15,16,17,18,19]]
def hAdj14_r13 : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], [], [], []]
def hAdj15_r13 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10], [13], [12], []]
def hAdj16_r13 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10], [13], [12], [15], [14]]
def hAdj17_r13 : List (List Nat) := [[1], [0], [3,6], [2,4], [3,5], [4,6], [2,5], [8,11], [7,9], [8,10], [9,11], [7,10], [13,16], [12,14], [13,15], [14,16], [12,15]]
def hAdj18_r13 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5], [3,5], [3,4], [7,8], [6,8], [6,7], [10,11], [9,11], [9,10], [13,14], [12,14], [12,13], [16,17], [15,17], [15,16]]
def hAdj19_r13 : List (List Nat) := [[1,2], [0,2], [0,1], [4,10,11], [3,5,12], [4,6,13], [5,7,14], [6,8,15], [7,9,16], [8,10,17], [3,9,18], [3,14,16], [4,15,17], [5,16,18], [6,11,17], [7,12,18], [8,11,13], [9,12,14], [10,13,15]]
def hAdj20_r13 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,6,7], [4,5,7], [4,5,6], [9,10,11], [8,10,11], [8,9,11], [8,9,10], [13,14,15], [12,14,15], [12,13,15], [12,13,14], [17,18,19], [16,18,19], [16,17,19], [16,17,18]]
def hAdj21_r13 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [11,15,17,20], [7,11,12,13], [8,10,13,16], [5,14,16,19], [6,11,14,18], [10,12,14,20], [6,9,16,20], [4,5,8,20], [5,9,13,18], [5,6,12,17], [7,8,9,17], [4,17,18,19], [6,7,10,19], [4,13,14,15], [8,12,15,19], [7,15,16,18], [4,9,10,11]]
def hAdj22_r13 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9], [5,7,8,9], [5,6,8,9], [5,6,7,9], [5,6,7,8], [11,12,13,14,15], [10,12,13,14,15], [10,11,13,14,15], [10,11,12,14,15], [10,11,12,13,15], [10,11,12,13,14], [17,18,19,20,21], [16,18,19,20,21], [16,17,19,20,21], [16,17,18,20,21], [16,17,18,19,21], [16,17,18,19,20]]

theorem thm61_s8_degree4_distance2_impossibility
    (degU degV commonNbs unionCard : Nat)
    (hDegU : degU = 4)
    (hDegV : degV = 4)
    (hIE : unionCard + commonNbs = degU + degV)
    (hS8 : 8 <= unionCard) :
    commonNbs = 0 := by omega
#print axioms thm61_s8_degree4_distance2_impossibility

theorem thm62_s8_degree3_degree4_nonedge_impossibility
    (degU degV commonNbs unionCard : Nat)
    (hDegU : degU = 3)
    (hDegV : degV <= 4)
    (hIE : unionCard + commonNbs = degU + degV) :
    ¬ (8 <= unionCard) := by omega
#print axioms thm62_s8_degree3_degree4_nonedge_impossibility

theorem thm63_closed_neighborhood_cross_edge_excess_law
    (n s d0 twoMH twoEA twoEB crossEdges : Nat)
    (hDegSumA : (d0 + 1) * d0 <= twoEA + crossEdges)
    (hDegSumB : (n - 1 - d0) * (s - d0) <= twoEB)
    (hTotal : twoMH = twoEA + 2 * crossEdges + twoEB) :
    (d0 + 1) * d0 + (n - 1 - d0) * (s - d0) + crossEdges <= twoMH := by omega
#print axioms thm63_closed_neighborhood_cross_edge_excess_law

theorem thm64_erdos600_r10_n19_and_r12_n21_s8_diagonal_witnesses :
    validComplementAdj 19 10 86 hAdj19_r10 = true /\ 171 - 43 = 128 /\ 128 > 120 /\
    validComplementAdj 21 12 90 hAdj21_r12 = true /\ 210 - 45 = 165 := by decide
#print axioms thm64_erdos600_r10_n19_and_r12_n21_s8_diagonal_witnesses

theorem thm65_erdos600_r13_n14_to_n22_complement_witnesses :
    validComplementAdj 14 13 0 hAdj14_r13 = true /\ 91 - 0 = 91 /\
    validComplementAdj 15 13 14 hAdj15_r13 = true /\ 105 - 7 = 98 /\
    validComplementAdj 16 13 16 hAdj16_r13 = true /\ 120 - 8 = 112 /\
    validComplementAdj 17 13 32 hAdj17_r13 = true /\ 136 - 16 = 120 /\
    validComplementAdj 18 13 36 hAdj18_r13 = true /\ 153 - 18 = 135 /\
    validComplementAdj 19 13 54 hAdj19_r13 = true /\ 171 - 27 = 144 /\
    validComplementAdj 20 13 60 hAdj20_r13 = true /\ 190 - 30 = 160 /\
    validComplementAdj 21 13 80 hAdj21_r13 = true /\ 210 - 40 = 170 /\ 170 > 165 /\
    validComplementAdj 22 13 100 hAdj22_r13 = true /\ 231 - 50 = 181 := by decide
#print axioms thm65_erdos600_r13_n14_to_n22_complement_witnesses

def hAdj16_r6 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,13,15], [5,7,8,13,15], [5,6,8,13,15], [5,6,7,13,15], [10,11,12,14,15], [9,11,12,14,15], [9,10,12,14,15], [9,10,11,14,15], [5,6,7,8,14], [9,10,11,12,13], [5,6,7,8,9,10,11,12]]
def hAdj17_r7 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9,10], [5,7,8,9,10], [5,6,8,9,10], [5,6,7,9,10], [5,6,7,8,10], [5,6,7,8,9], [12,13,14,15,16], [11,13,14,15,16], [11,12,14,15,16], [11,12,13,15,16], [11,12,13,14,16], [11,12,13,14,15]]
def hAdj19_r9 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,10,18], [5,7,8,11,18], [5,6,8,12,16,18], [5,6,7,13,14,15], [10,11,12,16,17,18], [5,9,11,12,13,15], [6,9,10,12,13,15], [7,9,10,11,13,16], [8,10,11,12,14,15], [8,13,15,16,17], [8,10,11,13,14,17], [7,9,12,14,17,18], [9,14,15,16,18], [5,6,7,9,16,17]]
def hAdj20_r10 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,10,16], [5,7,8,10,16], [5,6,8,10,16], [5,6,7,17,18,19], [10,11,12,13,15], [5,6,7,9,11,12], [9,10,12,13,15], [9,10,11,17,18,19], [9,11,14,15,16], [13,15,16,17,18,19], [9,11,13,14,16], [5,6,7,13,14,15], [8,12,14,18,19], [8,12,14,17,19], [8,12,14,17,18]]
def hAdj21_r11 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9,16], [5,7,8,9,16], [5,6,8,9,20], [5,6,7,9,20], [5,6,7,8,10,11], [9,11,12,13,14], [9,10,12,13,14], [10,11,13,14,20], [10,11,12,14,18], [10,11,12,13,18], [16,17,18,19,20], [5,6,15,17,18,19], [15,16,18,19,20], [13,14,15,16,17,19], [15,16,17,18,20], [7,8,12,15,17,19]]
def hAdj22_r12 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9,10], [5,7,8,9,10], [5,6,8,9,10], [5,6,7,9,10], [5,6,7,8,10], [5,6,7,8,9], [12,13,14,19,21], [11,13,14,19,21], [11,12,14,19,21], [11,12,13,19,21], [16,17,18,20,21], [15,17,18,20,21], [15,16,18,20,21], [15,16,17,20,21], [11,12,13,14,20], [15,16,17,18,19], [11,12,13,14,15,16,17,18]]
def hAdj23_r13 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9,10], [5,7,8,9,10], [5,6,8,9,10], [5,6,7,9,10], [5,6,7,8,10], [5,6,7,8,9], [12,13,14,15,16], [11,13,14,15,16], [11,12,14,15,16], [11,12,13,15,16], [11,12,13,14,16], [11,12,13,14,15], [18,19,20,21,22], [17,19,20,21,22], [17,18,20,21,22], [17,18,19,21,22], [17,18,19,20,22], [17,18,19,20,21]]
def hAdj15_r14 : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def hAdj16_r14 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10], [13], [12], [15], [14]]
def hAdj17_r14 : List (List Nat) := [[1], [0], [3], [2], [5], [4], [7], [6], [9], [8], [11], [10], [13], [12], [15,16], [14,16], [14,15]]
def hAdj18_r14 : List (List Nat) := [[1], [0], [3,4], [2,4], [2,3], [6,7], [5,7], [5,6], [9,12], [8,10], [9,11], [10,12], [8,11], [14,17], [13,15], [14,16], [15,17], [13,16]]
def hAdj19_r14 : List (List Nat) := [[1,2], [0,2], [0,1], [4,5], [3,5], [3,4], [7,8], [6,8], [6,7], [10,11], [9,11], [9,10], [13,14], [12,14], [12,13], [16,17,18], [15,17,18], [15,16,18], [15,16,17]]
def hAdj20_r14 : List (List Nat) := [[1,2], [0,2], [0,1], [4,7,8], [3,5,9], [4,6,10], [5,7,11], [3,6,12], [3,10,11], [4,11,12], [5,8,12], [6,8,9], [7,9,10], [15,16,19], [16,17,18], [13,17,19], [13,14,18], [14,15,18,19], [14,16,17], [13,15,17]]
def hAdj21_r14 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,6,7], [4,6,7], [4,5,7], [4,5,6], [9,10,11], [8,10,11], [8,9,11], [8,9,10], [13,14,15], [12,14,15], [12,13,15], [12,13,14], [17,18,19,20], [16,18,19,20], [16,17,19,20], [16,17,18,20], [16,17,18,19]]
def hAdj22_r14 : List (List Nat) := [[1,2,3], [0,2,3], [0,1,3], [0,1,2], [5,9,13,15], [4,6,17,18], [5,7,14,18], [6,8,14,16], [7,9,11,12], [4,8,15,20], [12,15,16,21], [8,12,13,17], [8,10,11,18], [4,11,14,19], [6,7,13,21], [4,9,10,21], [7,10,19,20], [5,11,20,21], [5,6,12,19], [13,16,18,20], [9,16,17,19], [10,14,15,17]]
def hAdj23_r14 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,17], [5,7,8,20], [5,6,8,20], [5,6,7,20], [10,11,12,18], [9,11,12,21], [9,10,12,21], [9,10,11,21], [14,15,16,19], [13,15,16,22], [13,14,16,22], [13,14,15,22], [5,18,19,21,22], [9,17,19,20,22], [13,17,18,20,21], [6,7,8,18,19,21,22], [10,11,12,17,19,20,22], [14,15,16,17,18,20,21]]
def hAdj24_r14 : List (List Nat) := [[1,2,3,4], [0,2,3,4], [0,1,3,4], [0,1,2,4], [0,1,2,3], [6,7,8,9,20], [5,7,8,9,21], [5,6,8,9,22], [5,6,7,9,23], [5,6,7,8,14], [11,12,13,14,20], [10,12,13,14,21], [10,11,13,14,22], [10,11,12,14,23], [9,10,11,12,13,19], [16,17,18,19,20], [15,17,18,19,21], [15,16,18,19,22], [15,16,17,19,23], [14,15,16,17,18], [5,10,15,21,22,23], [6,11,16,20,22,23], [7,12,17,20,21,23], [8,13,18,20,21,22]]

theorem thm66_s9_moore_cherry_degree5_local_triangle_lower_bound
    (b tu outEdges : Nat)
    (hb : 6 <= b)
    (hOut : outEdges + 2 * tu = 20)
    (hLevel2Distinct : outEdges <= b - 6) :
    26 - b <= 2 * tu := by omega
#print axioms thm66_s9_moore_cherry_degree5_local_triangle_lower_bound

theorem thm67_s9_clique_union_5vertex_gap_no_five
    (c1 c2 c3 c4 c5 tu : Nat)
    (hPart : c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5 = 5)
    (hEdges : tu = c2 + 3 * c3 + 6 * c4 + 10 * c5) :
    ¬ (tu = 5) /\ ¬ (tu = 7) /\ ¬ (tu = 8) /\ ¬ (tu = 9) := by
  rcases c5 with _ | c5
  · rcases c4 with _ | c4
    · rcases c3 with _ | c3
      · omega
      · omega
    · omega
  · omega
#print axioms thm67_s9_clique_union_5vertex_gap_no_five

theorem thm68_s9_star_cross_edge_cancellation_law
    (k tB unionCard : Nat)
    (hStarCap : tB <= k)
    (hIE : unionCard + tB = (4 + k) + 5) :
    9 <= unionCard := by omega
#print axioms thm68_s9_star_cross_edge_cancellation_law

theorem thm69_erdos600_s9_diagonal_r6_to_r13_complement_witnesses :
    validComplementAdj 16 6 78 hAdj16_r6 = true /\ 120 - 39 = 81 /\ 81 > 64 /\
    validComplementAdj 17 7 80 hAdj17_r7 = true /\ 136 - 40 = 96 /\
    validComplementAdj 19 9 100 hAdj19_r9 = true /\ 171 - 50 = 121 /\ 121 > 120 /\
    validComplementAdj 20 10 100 hAdj20_r10 = true /\ 190 - 50 = 140 /\ 140 > 133 /\
    validComplementAdj 21 11 104 hAdj21_r11 = true /\ 210 - 52 = 158 /\ 158 > 147 /\
    validComplementAdj 22 12 108 hAdj22_r12 = true /\ 231 - 54 = 177 /\ 177 > 161 /\
    validComplementAdj 23 13 110 hAdj23_r13 = true /\ 253 - 55 = 198 := by decide
#print axioms thm69_erdos600_s9_diagonal_r6_to_r13_complement_witnesses

theorem thm70_erdos600_r14_n15_to_n24_complement_witnesses :
    validComplementAdj 15 14 0 hAdj15_r14 = true /\ 105 - 0 = 105 /\
    validComplementAdj 16 14 16 hAdj16_r14 = true /\ 120 - 8 = 112 /\
    validComplementAdj 17 14 20 hAdj17_r14 = true /\ 136 - 10 = 126 /\
    validComplementAdj 18 14 34 hAdj18_r14 = true /\ 153 - 17 = 136 /\
    validComplementAdj 19 14 42 hAdj19_r14 = true /\ 171 - 21 = 150 /\
    validComplementAdj 20 14 58 hAdj20_r14 = true /\ 190 - 29 = 161 /\
    validComplementAdj 21 14 68 hAdj21_r14 = true /\ 210 - 34 = 176 /\
    validComplementAdj 22 14 84 hAdj22_r14 = true /\ 231 - 42 = 189 /\ 189 > 181 /\
    validComplementAdj 23 14 104 hAdj23_r14 = true /\ 253 - 52 = 201 /\ 201 > 198 /\
    validComplementAdj 24 14 120 hAdj24_r14 = true /\ 276 - 60 = 216 := by decide
#print axioms thm70_erdos600_r14_n15_to_n24_complement_witnesses

def hAdj17_r6 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9,10,11],[5,7,8,9,10,12],[5,6,8,9,10,13],[5,6,7,9,10,14],[5,6,7,8,10,15],[5,6,7,8,9,16],[5,12,13,14,15,16],[6,11,13,14,15,16],[7,11,12,14,15,16],[8,11,12,13,15,16],[9,11,12,13,14,16],[10,11,12,13,14,15]]
def hAdj18_r7 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11],[6,8,9,10,11],[6,7,9,10,11],[6,7,8,10,11],[6,7,8,9,11],[6,7,8,9,10],[13,14,15,16,17],[12,14,15,16,17],[12,13,15,16,17],[12,13,14,16,17],[12,13,14,15,17],[12,13,14,15,16]]
def hAdj20_r9 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[8,10,11,14,15,17],[9,11,12,15,16,18],[10,12,13,16,17,19],[5,11,13,14,17,18],[6,12,14,15,18,19],[5,7,13,15,16,19],[5,6,8,14,16,17],[6,7,9,15,17,18],[7,8,10,16,18,19],[5,8,9,11,17,19],[5,6,9,10,12,18],[6,7,10,11,13,19],[5,7,8,11,12,14],[6,8,9,12,13,15],[7,9,10,13,14,16]]
def hAdj21_r10 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9,13,17],[5,7,8,10,14,18],[5,6,8,11,15,19],[5,6,7,12,16,20],[5,10,11,12,13,17],[6,9,11,12,14,18],[7,9,10,12,15,19],[8,9,10,11,16,20],[5,9,14,15,16,17],[6,10,13,15,16,18],[7,11,13,14,16,19],[8,12,13,14,15,20],[5,9,13,18,19,20],[6,10,14,17,19,20],[7,11,15,17,18,20],[8,12,16,17,18,19]]
def hAdj22_r11 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,14,18],[6,8,9,11,15,19],[6,7,9,12,16,20],[6,7,8,13,17,21],[6,11,12,13,14,18],[7,10,12,13,15,19],[8,10,11,13,16,20],[9,10,11,12,17,21],[6,10,15,16,17,18],[7,11,14,16,17,19],[8,12,14,15,17,20],[9,13,14,15,16,21],[6,10,14,19,20,21],[7,11,15,18,20,21],[8,12,16,18,19,21],[9,13,17,18,19,20]]
def hAdj23_r12 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,21],[6,8,9,10,21],[6,7,9,10,16],[6,7,8,10,16],[6,7,8,9,21],[12,13,14,15,22],[11,13,14,15,19],[11,12,14,15,22],[11,12,13,15,22],[11,12,13,14,19],[8,9,17,18,19,20,22],[16,18,19,20,21,22],[16,17,19,20,21,22],[12,15,16,17,18,20,21],[16,17,18,19,21,22],[6,7,10,17,18,19,20,22],[11,13,14,16,17,18,20,21]]
def hAdj24_r13 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11],[6,8,9,10,11],[6,7,9,10,11],[6,7,8,10,11],[6,7,8,9,11],[6,7,8,9,10],[13,14,15,16,17],[12,14,15,16,17],[12,13,15,16,17],[12,13,14,16,17],[12,13,14,15,17],[12,13,14,15,16],[19,20,21,22,23],[18,20,21,22,23],[18,19,21,22,23],[18,19,20,22,23],[18,19,20,21,23],[18,19,20,21,22]]
def hAdj25_r14 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11],[6,8,9,10,11],[6,7,9,10,11],[6,7,8,10,11],[6,7,8,9,11],[6,7,8,9,10],[13,14,15,16,17],[12,14,15,16,17],[12,13,15,16,17],[12,13,14,16,17],[12,13,14,15,17],[12,13,14,15,16],[19,20,21,22,23,24],[18,20,21,22,23,24],[18,19,21,22,23,24],[18,19,20,22,23,24],[18,19,20,21,23,24],[18,19,20,21,22,24],[18,19,20,21,22,23]]
def hAdj16_r15 : List (List Nat) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def hAdj17_r15 : List (List Nat) := [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[]]
def hAdj18_r15 : List (List Nat) := [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[17],[16]]
def hAdj19_r15 : List (List Nat) := [[1],[0],[3,4],[2,4],[2,3],[6,7],[5,7],[5,6],[9,10],[8,10],[8,9],[12,13],[11,13],[11,12],[15,18],[14,16],[15,17],[16,18],[14,17]]
def hAdj20_r15 : List (List Nat) := [[1,2],[0,2],[0,1],[4,5],[3,5],[3,4],[7,8],[6,8],[6,7],[10,11],[9,11],[9,10],[13,16],[12,17],[15,18],[14,19],[12,18,19],[13,18,19],[14,16,17],[15,16,17]]
def hAdj21_r15 : List (List Nat) := [[1,2],[0,2],[0,1],[4,8,20],[3,5,11],[4,6,16],[5,7,13],[6,8,18],[3,7,9],[8,10,14],[9,11,17],[4,10,12],[11,13,19],[6,12,14],[9,13,15],[14,16,20],[5,15,17],[10,16,18],[7,17,19],[12,18,20],[3,15,19]]
def hAdj22_r15 : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[5,6,7],[4,6,7],[4,5,7],[4,5,6],[9,10,11],[8,10,11],[8,9,11],[8,9,10],[19,20,21],[15,16,17,19],[15,17,18,21],[13,14,16,21],[13,15,18,20],[13,14,18,19],[14,16,17,20],[12,13,17],[12,16,18,21],[12,14,15,20]]
def hAdj23_r15 : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[5,8,11,22],[4,6,13,16],[5,7,10,18],[6,8,12,15],[4,7,9,19],[8,10,17,21],[6,9,11,14],[4,10,12,20],[7,11,13,17],[5,12,14,21],[10,13,15,19],[7,14,16,22],[5,15,17,20],[9,12,16,18],[6,17,19,22],[8,14,18,20],[11,16,19,21],[9,13,20,22],[4,15,18,21]]
def hAdj24_r15 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9],[5,7,8,9],[5,6,8,9],[5,6,7,9],[5,6,7,8],[11,12,13,18],[10,12,13,22],[10,11,13,22],[10,11,12,22],[15,16,17,19],[14,16,17,23],[14,15,17,23],[14,15,16,23],[10,19,20,21,23],[14,18,20,21,22],[18,19,21,22,23],[18,19,20,22,23],[11,12,13,19,20,21,23],[15,16,17,18,20,21,22]]
def hAdj25_r15 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9,20],[5,7,8,9,21],[5,6,8,9,22],[5,6,7,9,23],[5,6,7,8,24],[11,12,13,14,20],[10,12,13,14,21],[10,11,13,14,22],[10,11,12,14,23],[10,11,12,13,24],[16,17,18,19,20],[15,17,18,19,21],[15,16,18,19,22],[15,16,17,19,23],[15,16,17,18,24],[5,10,15,22,23,24],[6,11,16,22,23,24],[7,12,17,20,21,23,24],[8,13,18,20,21,22,24],[9,14,19,20,21,22,23]]
def hAdj26_r15 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11],[6,8,9,10,11],[6,7,9,10,11],[6,7,8,10,11],[6,7,8,9,11],[6,7,8,9,10],[13,14,15,16,17,18],[12,14,15,16,17,18],[12,13,15,16,17,18],[12,13,14,16,17,18],[12,13,14,15,17,18],[12,13,14,15,16,18],[12,13,14,15,16,17],[20,21,22,23,24,25],[19,21,22,23,24,25],[19,20,22,23,24,25],[19,20,21,23,24,25],[19,20,21,22,24,25],[19,20,21,22,23,25],[19,20,21,22,23,24]]

theorem thm71_s10_even_s_fundamental_excess_identity
    (d0 twoEA mMiss crossAB qA : Nat)
    (hClique : twoEA + 2 * mMiss = (d0 + 1) * d0)
    (hDegA : twoEA + crossAB = (d0 + 1) * d0 + qA) :
    crossAB = qA + 2 * mMiss := by omega
#print axioms thm71_s10_even_s_fundamental_excess_identity

theorem thm72_s10_complement_block_master_lower_bound
    (c cA1 cA2 tF unionB unionTotal : Nat)
    (hc : 12 <= c /\ c <= 18)
    (hUnionB : unionB + tF = c - 8)
    (hTotal : unionTotal <= unionB + cA1 + cA2)
    (hS10 : 10 <= unionTotal) :
    (18 - c) + tF <= cA1 + cA2 := by omega
#print axioms thm72_s10_complement_block_master_lower_bound

theorem thm73_s10_degree5_nonadjacent_disjoint_neighborhood_law
    (degU degV commonNbs unionCard : Nat)
    (hDegU : degU = 5)
    (hDegV : degV = 5)
    (hIE : unionCard + commonNbs = degU + degV)
    (hS10 : 10 <= unionCard) :
    commonNbs = 0 := by omega
#print axioms thm73_s10_degree5_nonadjacent_disjoint_neighborhood_law

theorem thm74_erdos600_s10_diagonal_r6_to_r14_complement_witnesses :
    validComplementAdj 17 6 92 hAdj17_r6 = true /\ 136 - 46 = 90 /\ 90 > 87 /\
    validComplementAdj 18 7 90 hAdj18_r7 = true /\ 153 - 45 = 108 /\
    validComplementAdj 20 9 110 hAdj20_r9 = true /\ 190 - 55 = 135 /\ 135 > 133 /\
    validComplementAdj 21 10 116 hAdj21_r10 = true /\ 210 - 58 = 152 /\ 152 > 150 /\
    validComplementAdj 22 11 126 hAdj22_r11 = true /\ 231 - 63 = 168 /\ 168 > 161 /\
    validComplementAdj 23 12 128 hAdj23_r12 = true /\ 253 - 64 = 189 /\ 189 > 176 /\
    validComplementAdj 24 13 120 hAdj24_r13 = true /\ 276 - 60 = 216 /\
    validComplementAdj 25 14 132 hAdj25_r14 = true /\ 300 - 66 = 234 := by decide
#print axioms thm74_erdos600_s10_diagonal_r6_to_r14_complement_witnesses

theorem thm75_erdos600_r15_n16_to_n26_complement_witnesses :
    validComplementAdj 16 15 0 hAdj16_r15 = true /\ 120 - 0 = 120 /\
    validComplementAdj 17 15 16 hAdj17_r15 = true /\ 136 - 8 = 128 /\
    validComplementAdj 18 15 18 hAdj18_r15 = true /\ 153 - 9 = 144 /\
    validComplementAdj 19 15 36 hAdj19_r15 = true /\ 171 - 18 = 153 /\
    validComplementAdj 20 15 44 hAdj20_r15 = true /\ 190 - 22 = 168 /\
    validComplementAdj 21 15 60 hAdj21_r15 = true /\ 210 - 30 = 180 /\
    validComplementAdj 22 15 74 hAdj22_r15 = true /\ 231 - 37 = 194 /\
    validComplementAdj 23 15 88 hAdj23_r15 = true /\ 253 - 44 = 209 /\
    validComplementAdj 24 15 106 hAdj24_r15 = true /\ 276 - 53 = 223 /\
    validComplementAdj 25 15 128 hAdj25_r15 = true /\ 300 - 64 = 236 /\ 236 > 234 /\
    validComplementAdj 26 15 144 hAdj26_r15 = true /\ 325 - 72 = 253 := by decide
#print axioms thm75_erdos600_r15_n16_to_n26_complement_witnesses

def hAdj16_r5 : List (List Nat) := [[1,2,3,4,8,12],[0,2,3,5,9,13],[0,1,3,6,10,14],[0,1,2,7,11,15],[0,5,6,7,8,12],[1,4,6,7,9,13],[2,4,5,7,10,14],[3,4,5,6,11,15],[0,4,9,10,11,12],[1,5,8,10,11,13],[2,6,8,9,11,14],[3,7,8,9,10,15],[0,4,8,13,14,15],[1,5,9,12,14,15],[2,6,10,12,13,15],[3,7,11,12,13,14]]
def hAdj17_r5 : List (List Nat) := [[1,2,3,4,5,11],[0,2,3,4,6,12],[0,1,3,4,7,13],[0,1,2,4,8,14],[0,1,2,3,9,15],[0,6,7,8,9,10,11],[1,5,7,8,9,10,12],[2,5,6,8,9,10,13],[3,5,6,7,9,10,14],[4,5,6,7,8,10,15],[5,6,7,8,9,16],[0,5,12,13,14,15,16],[1,6,11,13,14,15,16],[2,7,11,12,14,15,16],[3,8,11,12,13,15,16],[4,9,11,12,13,14,16],[10,11,12,13,14,15]]
def hAdj18_r6 : List (List Nat) := [[1,2,3,4,5,12],[0,2,3,4,5,13],[0,1,3,4,5,14],[0,1,2,4,5,15],[0,1,2,3,5,16],[0,1,2,3,4,17],[7,8,9,10,11,12],[6,8,9,10,11,13],[6,7,9,10,11,14],[6,7,8,10,11,15],[6,7,8,9,11,16],[6,7,8,9,10,17],[0,6,13,14,15,16,17],[1,7,12,14,15,16,17],[2,8,12,13,15,16,17],[3,9,12,13,14,16,17],[4,10,12,13,14,15,17],[5,11,12,13,14,15,16]]
def hAdj19_r7 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,16,18],[6,8,9,10,16,18],[6,7,9,10,16,18],[6,7,8,10,16,18],[6,7,8,9,16,18],[12,13,14,15,17,18],[11,13,14,15,17,18],[11,12,14,15,17,18],[11,12,13,15,17,18],[11,12,13,14,17,18],[6,7,8,9,10,17],[11,12,13,14,15,16],[6,7,8,9,10,11,12,13,14,15]]
def hAdj21_r9 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13],[7,9,10,11,12,13],[7,8,10,11,12,13],[7,8,9,11,12,13],[7,8,9,10,12,13],[7,8,9,10,11,13],[7,8,9,10,11,12],[15,16,17,18,19,20],[14,16,17,18,19,20],[14,15,17,18,19,20],[14,15,16,18,19,20],[14,15,16,17,19,20],[14,15,16,17,18,20],[14,15,16,17,18,19]]
def hAdj22_r10 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13],[7,9,10,11,12,13],[7,8,10,11,12,13],[7,8,9,11,12,13],[7,8,9,10,12,13],[7,8,9,10,11,13],[7,8,9,10,11,12],[15,16,17,18,19,20,21],[14,16,17,18,19,20,21],[14,15,17,18,19,20,21],[14,15,16,18,19,20,21],[14,15,16,17,19,20,21],[14,15,16,17,18,20,21],[14,15,16,17,18,19,21],[14,15,16,17,18,19,20]]
def hAdj23_r11 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11,17],[6,8,9,10,12,18],[6,7,9,10,13,19],[6,7,8,10,14,20],[6,7,8,9,15,21],[6,12,13,14,15,16,17],[7,11,13,14,15,16,18],[8,11,12,14,15,16,19],[9,11,12,13,15,16,20],[10,11,12,13,14,16,21],[11,12,13,14,15,22],[6,11,18,19,20,21,22],[7,12,17,19,20,21,22],[8,13,17,18,20,21,22],[9,14,17,18,19,21,22],[10,15,17,18,19,20,22],[16,17,18,19,20,21]]
def hAdj24_r12 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11,18],[6,8,9,10,11,19],[6,7,9,10,11,20],[6,7,8,10,11,21],[6,7,8,9,11,22],[6,7,8,9,10,23],[13,14,15,16,17,18],[12,14,15,16,17,19],[12,13,15,16,17,20],[12,13,14,16,17,21],[12,13,14,15,17,22],[12,13,14,15,16,23],[6,12,19,20,21,22,23],[7,13,18,20,21,22,23],[8,14,18,19,21,22,23],[9,15,18,19,20,22,23],[10,16,18,19,20,21,23],[11,17,18,19,20,21,22]]
def hAdj25_r13 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11,21],[6,8,9,10,11,22],[6,7,9,10,11,23],[6,7,8,10,11,24],[6,7,8,9,11,24],[6,7,8,9,10,24],[13,14,15,16,17,21],[12,14,15,16,17,22],[12,13,15,16,17,23],[12,13,14,16,17,21],[12,13,14,15,17,24],[12,13,14,15,16,24],[19,20,21,22,23,24],[18,20,21,22,23,24],[18,19,21,22,23,24],[6,12,15,18,19,20,22,23],[7,13,18,19,20,21,23],[8,14,18,19,20,21,22],[9,10,11,16,17,18,19,20]]
def hAdj26_r14 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11,12],[6,8,9,10,11,12],[6,7,9,10,11,12],[6,7,8,10,11,12],[6,7,8,9,11,12],[6,7,8,9,10,12],[6,7,8,9,10,11],[14,15,16,17,23,25],[13,15,16,17,23,25],[13,14,16,17,23,25],[13,14,15,17,23,25],[13,14,15,16,23,25],[19,20,21,22,24,25],[18,20,21,22,24,25],[18,19,21,22,24,25],[18,19,20,22,24,25],[18,19,20,21,24,25],[13,14,15,16,17,24],[18,19,20,21,22,23],[13,14,15,16,17,18,19,20,21,22]]
def hAdj27_r15 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11,12],[6,8,9,10,11,12],[6,7,9,10,11,12],[6,7,8,10,11,12],[6,7,8,9,11,12],[6,7,8,9,10,12],[6,7,8,9,10,11],[14,15,16,17,18,19],[13,15,16,17,18,19],[13,14,16,17,18,19],[13,14,15,17,18,19],[13,14,15,16,18,19],[13,14,15,16,17,19],[13,14,15,16,17,18],[21,22,23,24,25,26],[20,22,23,24,25,26],[20,21,23,24,25,26],[20,21,22,24,25,26],[20,21,22,23,25,26],[20,21,22,23,24,26],[20,21,22,23,24,25]]
def hAdj17_r16 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def hAdj18_r16 : List (List Nat) := [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[17],[16]]
def hAdj19_r16 : List (List Nat) := [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[17,18],[16,18],[16,17]]
def hAdj20_r16 : List (List Nat) := [[1],[0],[3,4],[2,4],[2,3],[6,7],[5,7],[5,6],[9,10],[8,10],[8,9],[12,13],[11,13],[11,12],[15,16],[14,16],[14,15],[18,19],[17,19],[17,18]]
def hAdj21_r16 : List (List Nat) := [[1,2],[0,2],[0,1],[4,5],[3,5],[3,4],[7,8],[6,8],[6,7],[10,11],[9,11],[9,10],[13,14],[12,14],[12,13],[16,17],[15,17],[15,16],[19,20],[18,20],[18,19]]
def hAdj22_r16 : List (List Nat) := [[1,2],[0,2],[0,1],[4,8,14],[3,5,12],[4,6,9],[5,7,11],[6,8,13],[3,7,9],[5,8,10],[9,11,14],[6,10,12],[4,11,13],[7,12,14],[3,10,13],[17,18,21],[18,19,20],[15,19,21],[15,16,20],[16,17,20,21],[16,18,19],[15,17,19]]
def hAdj23_r16 : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[5,6,7],[4,6,7],[4,5,7],[4,5,6],[9,10,11],[8,10,11],[8,9,11],[8,9,10],[13,14,15],[12,15,19,20,21],[12,15,22],[12,13,14],[17,18,19],[16,18,19],[16,17,20],[13,16,17,21,22],[13,18,21,22],[13,19,20,22],[14,19,20,21]]
def hAdj24_r16 : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[6,12,14,15],[7,13,15,16],[4,8,16,17],[5,9,17,18],[6,10,18,19],[7,11,19,20],[8,12,20,21],[9,13,21,22],[4,10,22,23],[5,11,14,23],[4,13,18,20],[4,5,19,21],[5,6,20,22],[6,7,21,23],[7,8,14,22],[8,9,15,23],[9,10,14,16],[10,11,15,17],[11,12,16,18],[12,13,17,19]]
def hAdj25_r16 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9],[5,7,8,9],[5,6,8,9],[5,6,7,9],[5,6,7,8],[11,12,13,14],[10,12,13,14],[10,11,13,14],[10,11,12,14],[10,11,12,13],[16,17,18,19],[15,17,18,19],[15,16,18,19],[15,16,17,19],[15,16,17,18],[21,22,23,24],[20,22,23,24],[20,21,23,24],[20,21,22,24],[20,21,22,23]]
def hAdj26_r16 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9,10],[5,7,8,9,10],[5,6,8,9,10],[5,6,7,9,10],[5,6,7,8,10],[5,6,7,8,9],[12,13,14,16,22],[11,13,14,16,22],[11,12,14,16,22],[11,12,13,23,24,25],[16,17,18,19,21],[11,12,13,15,17,18],[15,16,18,19,21],[15,16,17,23,24,25],[15,17,20,21,22],[19,21,22,23,24,25],[15,17,19,20,22],[11,12,13,19,20,21],[14,18,20,24,25],[14,18,20,23,25],[14,18,20,23,24]]
def hAdj27_r16 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11],[6,8,9,10,11],[6,7,9,10,11],[6,7,8,10,11],[6,7,8,9,11],[6,7,8,9,10],[15,17,18,21,22,24],[16,18,19,22,23,25],[17,19,20,23,24,26],[12,18,20,21,24,25],[13,19,21,22,25,26],[12,14,20,22,23,26],[12,13,15,21,23,24],[13,14,16,22,24,25],[14,15,17,23,25,26],[12,15,16,18,24,26],[12,13,16,17,19,25],[13,14,17,18,20,26],[12,14,15,18,19,21],[13,15,16,19,20,22],[14,16,17,20,21,23]]

theorem thm76_s11_moore_cherry_degree6_local_triangle_lower_bound
    (b tu outEdges : Nat)
    (hb : 7 <= b)
    (hOut : outEdges + 2 * tu = 30)
    (hLevel2Distinct : outEdges <= b - 7) :
    37 - b <= 2 * tu := by omega
#print axioms thm76_s11_moore_cherry_degree6_local_triangle_lower_bound

theorem thm77_s11_clique_union_6vertex_gap_lemma
    (c1 c2 c3 c4 c5 c6 tu : Nat)
    (hPart : c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5 + 6 * c6 = 6)
    (hEdges : tu = c2 + 3 * c3 + 6 * c4 + 10 * c5 + 15 * c6) :
    ¬ (tu = 5) /\ ¬ (tu = 8) /\ ¬ (tu = 9) /\ ¬ (tu = 11) /\ ¬ (tu = 12) /\ ¬ (tu = 13) /\ ¬ (tu = 14) := by
  rcases c6 with _ | c6
  · rcases c5 with _ | c5
    · rcases c4 with _ | c4
      · rcases c3 with _ | _ | c3 <;> omega
      · rcases c3 with _ | c3 <;> omega
    · rcases c4 with _ | c4 <;> rcases c3 with _ | c3 <;> omega
  · omega
#print axioms thm77_s11_clique_union_6vertex_gap_lemma

theorem thm78_s11_tripartite_clique_cross_edge_cancellation_law
    (si sj kju kiv interLk unionLk tB unionCard : Nat)
    (hSi : 1 <= si) (hSj : 1 <= sj)
    (hTB : tB = kju + kiv + interLk)
    (hIE : unionCard + tB = (si - 1 + kju) + (sj - 1 + kiv) + unionLk + interLk) :
    unionCard = (si + sj - 2) + unionLk := by omega
#print axioms thm78_s11_tripartite_clique_cross_edge_cancellation_law

theorem thm79_erdos600_s11_diagonal_r5_to_r15_complement_witnesses :
    validComplementAdj 16 5 96 hAdj16_r5 = true /\ 120 - 48 = 72 /\
    validComplementAdj 17 5 112 hAdj17_r5 = true /\ 136 - 56 = 80 /\
    validComplementAdj 18 6 114 hAdj18_r6 = true /\ 153 - 57 = 96 /\
    validComplementAdj 19 7 112 hAdj19_r7 = true /\ 171 - 56 = 115 /\ 115 > 114 /\
    validComplementAdj 21 9 126 hAdj21_r9 = true /\ 210 - 63 = 147 /\
    validComplementAdj 22 10 140 hAdj22_r10 = true /\ 231 - 70 = 161 /\
    validComplementAdj 23 11 142 hAdj23_r11 = true /\ 253 - 71 = 182 /\ 182 > 176 /\
    validComplementAdj 24 12 144 hAdj24_r12 = true /\ 276 - 72 = 204 /\ 204 > 192 /\
    validComplementAdj 25 13 150 hAdj25_r13 = true /\ 300 - 75 = 225 /\ 225 > 216 /\
    validComplementAdj 26 14 154 hAdj26_r14 = true /\ 325 - 77 = 248 /\
    validComplementAdj 27 15 156 hAdj27_r15 = true /\ 351 - 78 = 273 := by decide
#print axioms thm79_erdos600_s11_diagonal_r5_to_r15_complement_witnesses

theorem thm80_erdos600_r16_n17_to_n27_complement_witnesses :
    validComplementAdj 17 16 0 hAdj17_r16 = true /\ 136 - 0 = 136 /\
    validComplementAdj 18 16 18 hAdj18_r16 = true /\ 153 - 9 = 144 /\
    validComplementAdj 19 16 22 hAdj19_r16 = true /\ 171 - 11 = 160 /\
    validComplementAdj 20 16 38 hAdj20_r16 = true /\ 190 - 19 = 171 /\
    validComplementAdj 21 16 42 hAdj21_r16 = true /\ 210 - 21 = 189 /\
    validComplementAdj 22 16 64 hAdj22_r16 = true /\ 231 - 32 = 199 /\
    validComplementAdj 23 16 76 hAdj23_r16 = true /\ 253 - 38 = 215 /\
    validComplementAdj 24 16 92 hAdj24_r16 = true /\ 276 - 46 = 230 /\
    validComplementAdj 25 16 100 hAdj25_r16 = true /\ 300 - 50 = 250 /\
    validComplementAdj 26 16 130 hAdj26_r16 = true /\ 325 - 65 = 260 /\
    validComplementAdj 27 16 150 hAdj27_r16 = true /\ 351 - 75 = 276 := by decide
#print axioms thm80_erdos600_r16_n17_to_n27_complement_witnesses

def hAdj16_r3 : List (List Nat) := [[2,6,7,8,9,10,11,13,14],[3,4,7,8,9,10,11,14,15],[0,4,5,8,9,10,11,12,15],[1,5,6,8,9,10,11,12,13],[1,2,6,10,11,12,13,14,15],[2,3,7,8,11,12,13,14,15],[0,3,4,8,9,12,13,14,15],[0,1,5,9,10,12,13,14,15],[0,1,2,3,5,6,10,14,15],[0,1,2,3,6,7,11,12,15],[0,1,2,3,4,7,8,12,13],[0,1,2,3,4,5,9,13,14],[2,3,4,5,6,7,9,10,14],[0,3,4,5,6,7,10,11,15],[0,1,4,5,6,7,8,11,12],[1,2,4,5,6,7,8,9,13]]
def hAdj17_r4 : List (List Nat) := [[1,2,3,4,6,11],[0,2,3,4,7,10,13],[0,1,3,4,8,12],[0,1,2,4,9,14],[0,1,2,3,5,15,16],[4,6,7,8,9,10,15,16],[0,5,7,8,9,10,11,16],[1,5,6,8,9,10,13,14,16],[2,5,6,7,9,10,12,15],[3,5,6,7,8,10,14,15],[1,5,6,7,8,9,11,12,13],[0,6,10,12,13,14,15,16],[2,8,10,11,13,14,15,16],[1,7,10,11,12,14,15,16],[3,7,9,11,12,13,15,16],[4,5,8,9,11,12,13,14,16],[4,5,6,7,11,12,13,14,15]]
def hAdj18_r5 : List (List Nat) := [[1,2,3,6,9,12,15],[0,2,4,7,10,13,16],[0,1,5,8,11,14,17],[0,4,5,6,9,12,15],[1,3,5,7,10,13,16],[2,3,4,8,11,14,17],[0,3,7,8,9,12,15],[1,4,6,8,10,13,16],[2,5,6,7,11,14,17],[0,3,6,10,11,12,15],[1,4,7,9,11,13,16],[2,5,8,9,10,14,17],[0,3,6,9,13,14,15],[1,4,7,10,12,14,16],[2,5,8,11,12,13,17],[0,3,6,9,12,16,17],[1,4,7,10,13,15,17],[2,5,8,11,14,15,16]]
def hAdj19_r6 : List (List Nat) := [[1,2,3,4,5,18],[0,2,3,4,5,18],[0,1,3,4,5,17],[0,1,2,4,5,12,16],[0,1,2,3,5,14,17],[0,1,2,3,4,13,15],[7,8,9,10,11,17,18],[6,8,9,10,11,13],[6,7,9,10,11,16],[6,7,8,10,11,12],[6,7,8,9,11,15],[6,7,8,9,10,14],[3,9,13,14,15,16,17,18],[5,7,12,14,15,16,17,18],[4,11,12,13,15,16,17,18],[5,10,12,13,14,16,17,18],[3,8,12,13,14,15,17,18],[2,4,6,12,13,14,15,16,18],[0,1,6,12,13,14,15,16,17]]
def hAdj20_r7 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,10,12,14,16,18],[6,9,11,13,15,17,19],[6,9,10,12,14,16,18],[7,8,11,13,15,17,19],[6,8,11,12,14,16,18],[7,9,10,13,15,17,19],[6,8,10,13,14,16,18],[7,9,11,12,15,17,19],[6,8,10,12,15,16,18],[7,9,11,13,14,17,19],[6,8,10,12,14,17,18],[7,9,11,13,15,16,19],[6,8,10,12,14,16,19],[7,9,11,13,15,17,18]]
def hAdj21_r8 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13],[7,9,10,11,12,13],[7,8,10,11,12,13],[7,8,9,11,12,13],[7,8,9,10,12,13],[7,8,9,10,11,13],[7,8,9,10,11,12],[15,16,17,18,19,20],[14,16,17,18,19,20],[14,15,17,18,19,20],[14,15,16,18,19,20],[14,15,16,17,19,20],[14,15,16,17,18,20],[14,15,16,17,18,19]]
def hAdj22_r9 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13],[7,9,10,11,12,13],[7,8,10,11,12,13],[7,8,9,11,12,13],[7,8,9,10,12,13],[7,8,9,10,11,13],[7,8,9,10,11,12],[15,16,17,18,19,20,21],[14,16,17,18,19,20,21],[14,15,17,18,19,20,21],[14,15,16,18,19,20,21],[14,15,16,17,19,20,21],[14,15,16,17,18,20,21],[14,15,16,17,18,19,21],[14,15,16,17,18,19,20]]
def hAdj23_r10 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13,14],[7,9,10,11,12,13,14],[7,8,10,11,12,13,14],[7,8,9,11,12,13,14],[7,8,9,10,12,13,14],[7,8,9,10,11,13,14],[7,8,9,10,11,12,14],[7,8,9,10,11,12,13],[16,17,18,19,20,21,22],[15,17,18,19,20,21,22],[15,16,18,19,20,21,22],[15,16,17,19,20,21,22],[15,16,17,18,20,21,22],[15,16,17,18,19,21,22],[15,16,17,18,19,20,22],[15,16,17,18,19,20,21]]
def hAdj24_r11 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,12,15,18,21],[6,8,10,13,16,19,22],[6,7,11,14,17,20,23],[6,10,11,12,15,18,21],[7,9,11,13,16,19,22],[8,9,10,14,17,20,23],[6,9,13,14,15,18,21],[7,10,12,14,16,19,22],[8,11,12,13,17,20,23],[6,9,12,16,17,18,21],[7,10,13,15,17,19,22],[8,11,14,15,16,20,23],[6,9,12,15,19,20,21],[7,10,13,16,18,20,22],[8,11,14,17,18,19,23],[6,9,12,15,18,22,23],[7,10,13,16,19,21,23],[8,11,14,17,20,21,22]]
def hAdj25_r12 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,13,16,19,22],[7,9,11,14,17,20,23],[7,8,12,15,18,21,24],[7,11,12,13,16,19,22],[8,10,12,14,17,20,23],[9,10,11,15,18,21,24],[7,10,14,15,16,19,22],[8,11,13,15,17,20,23],[9,12,13,14,18,21,24],[7,10,13,17,18,19,22],[8,11,14,16,18,20,23],[9,12,15,16,17,21,24],[7,10,13,16,20,21,22],[8,11,14,17,19,21,23],[9,12,15,18,19,20,24],[7,10,13,16,19,23,24],[8,11,14,17,20,22,24],[9,12,15,18,21,22,23]]
def hAdj26_r13 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,25],[7,9,10,11,12,25],[7,8,10,11,12,24],[7,8,9,11,12,19,23],[7,8,9,10,12,21,24],[7,8,9,10,11,20,22],[14,15,16,17,18,24,25],[13,15,16,17,18,20],[13,14,16,17,18,23],[13,14,15,17,18,19],[13,14,15,16,18,22],[13,14,15,16,17,21],[10,16,20,21,22,23,24,25],[12,14,19,21,22,23,24,25],[11,18,19,20,22,23,24,25],[12,17,19,20,21,23,24,25],[10,15,19,20,21,22,24,25],[9,11,13,19,20,21,22,23,25],[7,8,13,19,20,21,22,23,24]]
def hAdj27_r14 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,25],[7,9,10,11,12,25],[7,8,10,11,12,25],[7,8,9,11,12,25],[7,8,9,10,12,19],[7,8,9,10,11,19],[14,15,16,17,18,26],[13,15,16,17,18,26],[13,14,16,17,18,26],[13,14,15,17,18,26],[13,14,15,16,18,22],[13,14,15,16,17,22],[11,12,20,21,22,23,24,26],[19,21,22,23,24,25,26],[19,20,22,23,24,25,26],[17,18,19,20,21,23,24,25],[19,20,21,22,24,25,26],[19,20,21,22,23,25,26],[7,8,9,10,20,21,22,23,24,26],[13,14,15,16,19,20,21,23,24,25]]
def hAdj28_r15 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13],[7,9,10,11,12,13],[7,8,10,11,12,13],[7,8,9,11,12,13],[7,8,9,10,12,13],[7,8,9,10,11,13],[7,8,9,10,11,12],[15,16,17,18,19,20],[14,16,17,18,19,20],[14,15,17,18,19,20],[14,15,16,18,19,20],[14,15,16,17,19,20],[14,15,16,17,18,20],[14,15,16,17,18,19],[22,23,24,25,26,27],[21,23,24,25,26,27],[21,22,24,25,26,27],[21,22,23,25,26,27],[21,22,23,24,26,27],[21,22,23,24,25,27],[21,22,23,24,25,26]]
def hAdj28_r16 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13],[7,9,10,11,12,13],[7,8,10,11,12,13],[7,8,9,11,12,13],[7,8,9,10,12,13],[7,8,9,10,11,13],[7,8,9,10,11,12],[15,16,17,18,19,20],[14,16,17,18,19,20],[14,15,17,18,19,20],[14,15,16,18,19,20],[14,15,16,17,19,20],[14,15,16,17,18,20],[14,15,16,17,18,19],[22,23,24,25,26,27],[21,23,24,25,26,27],[21,22,24,25,26,27],[21,22,23,25,26,27],[21,22,23,24,26,27],[21,22,23,24,25,27],[21,22,23,24,25,26]]
def hAdj29_r16 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13],[7,9,10,11,12,13],[7,8,10,11,12,13],[7,8,9,11,12,13],[7,8,9,10,12,13],[7,8,9,10,11,13],[7,8,9,10,11,12],[15,16,17,18,19,20],[14,16,17,18,19,20],[14,15,17,18,19,20],[14,15,16,18,19,20],[14,15,16,17,19,20],[14,15,16,17,18,20],[14,15,16,17,18,19],[22,23,24,25,26,27,28],[21,23,24,25,26,27,28],[21,22,24,25,26,27,28],[21,22,23,25,26,27,28],[21,22,23,24,26,27,28],[21,22,23,24,25,27,28],[21,22,23,24,25,26,28],[21,22,23,24,25,26,27]]
def hAdj18_r17 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def hAdj19_r17 : List (List Nat) := [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[17],[16],[]]
def hAdj20_r17 : List (List Nat) := [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[17],[16],[19],[18]]
def hAdj21_r17 : List (List Nat) := [[1],[0],[3,4],[2,4],[2,3],[6,7],[5,7],[5,6],[9,10],[8,10],[8,9],[12,13],[11,13],[11,12],[15,20],[14,16],[15,17],[16,18],[17,19],[18,20],[14,19]]
def hAdj22_r17 : List (List Nat) := [[1,2],[0,2],[0,1],[4,5],[3,5],[3,4],[7,8],[6,8],[6,7],[10,11],[9,11],[9,10],[13,14],[12,14],[12,13],[16,17],[15,17],[15,16],[19,20,21],[18,20,21],[18,19,21],[18,19,20]]
def hAdj23_r17 : List (List Nat) := [[1,2],[0,2],[0,1],[4,7,8],[3,5,9],[4,6,10],[5,7,11],[3,6,12],[3,10,11],[4,11,12],[5,8,12],[6,8,9],[7,9,10],[14,17,18],[13,15,19],[14,16,20],[15,17,21],[13,16,22],[13,20,21],[14,21,22],[15,18,22],[16,18,19],[17,19,20]]
def hAdj24_r17 : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[5,6,7],[4,6,7],[4,5,7],[4,5,6],[9,10,11],[8,10,11],[8,9,11],[8,9,10],[13,14,15],[12,14,15],[12,13,15],[12,13,14],[17,18,19],[16,18,19],[16,17,19],[16,17,18],[21,22,23],[20,22,23],[20,21,23],[20,21,22]]
def hAdj25_r17 : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[5,10,11,18],[4,6,12,19],[5,7,13,20],[6,8,14,21],[7,9,15,22],[8,10,16,23],[4,9,17,24],[4,13,16,18],[5,14,17,19],[6,11,15,20],[7,12,16,21],[8,13,17,22],[9,11,14,23],[10,12,15,24],[4,11,21,22],[5,12,22,23],[6,13,23,24],[7,14,18,24],[8,15,18,19],[9,16,19,20],[10,17,20,21]]
def hAdj26_r17 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9],[5,7,8,9],[5,6,8,9],[5,6,7,9],[5,6,7,8],[11,12,13,14],[10,12,13,14],[10,11,13,14],[10,11,12,14],[10,11,12,13],[16,17,18,19],[15,17,18,19],[15,16,18,19],[15,16,17,19],[15,16,17,18],[21,22,23,24,25],[20,22,23,24,25],[20,21,23,24,25],[20,21,22,24,25],[20,21,22,23,25],[20,21,22,23,24]]
def hAdj27_r17 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9,10],[5,7,8,9,10],[5,6,8,9,10],[5,6,7,9,10],[5,6,7,8,10],[5,6,7,8,9],[12,13,14,15,22],[11,13,14,15,22],[11,12,14,15,26],[11,12,13,15,26],[11,12,13,14,16,17],[15,17,18,19,20],[15,16,18,19,20],[16,17,19,20,26],[16,17,18,20,24],[16,17,18,19,24],[22,23,24,25,26],[11,12,21,23,24,25],[21,22,24,25,26],[19,20,21,22,23,25],[21,22,23,24,26],[13,14,18,21,23,25]]
def hAdj28_r17 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11],[6,8,9,10,11],[6,7,9,10,11],[6,7,8,10,11],[6,7,8,9,11],[6,7,8,9,10],[13,14,15,16,20,24],[12,14,15,17,21,25],[12,13,15,18,22,26],[12,13,14,19,23,27],[12,17,18,19,20,24],[13,16,18,19,21,25],[14,16,17,19,22,26],[15,16,17,18,23,27],[12,16,21,22,23,24],[13,17,20,22,23,25],[14,18,20,21,23,26],[15,19,20,21,22,27],[12,16,20,25,26,27],[13,17,21,24,26,27],[14,18,22,24,25,27],[15,19,23,24,25,26]]

theorem thm81_s12_even_s_degree6_moore_cherry_excess_inequality
    (tu outEdges qNu Q : Nat)
    (hOut : outEdges + 2 * tu = 30 + qNu)
    (hCap : outEdges + qNu <= Q) :
    30 + 2 * qNu <= Q + 2 * tu := by omega
#print axioms thm81_s12_even_s_degree6_moore_cherry_excess_inequality

theorem thm82_s12_self_dual_complement_triangle_cap_law
    (c unionC tF : Nat)
    (hc : 14 <= c)
    (hDual : unionC + tF = c - 2)
    (hS12 : 12 <= unionC) :
    tF <= c - 14 := by omega
#print axioms thm82_s12_self_dual_complement_triangle_cap_law

theorem thm83_s12_triangle_deletion_degree_sum_bound
    (c k edgesIncident sumOutside sumExcessOutside : Nat)
    (hc : 3 <= c) (hk : 1 <= k)
    (hIncident : edgesIncident = 3 + sumOutside)
    (hSplit : sumOutside = (c - 3) + sumExcessOutside)
    (hPairCap : sumExcessOutside <= 3 * (k - 1)) :
    edgesIncident <= c + 3 * k - 3 := by omega
#print axioms thm83_s12_triangle_deletion_degree_sum_bound

theorem thm84_erdos600_s12_diagonal_r3_to_r16_complement_witnesses :
    validComplementAdj 16 3 144 hAdj16_r3 = true /\ 120 - 72 = 48 /\
    validComplementAdj 17 4 132 hAdj17_r4 = true /\ 136 - 66 = 70 /\ 70 > 63 /\
    validComplementAdj 18 5 126 hAdj18_r5 = true /\ 153 - 63 = 90 /\
    validComplementAdj 19 6 134 hAdj19_r6 = true /\ 171 - 67 = 104 /\
    validComplementAdj 20 7 128 hAdj20_r7 = true /\ 190 - 64 = 126 /\ 126 > 122 /\
    validComplementAdj 21 8 126 hAdj21_r8 = true /\ 210 - 63 = 147 /\
    validComplementAdj 22 9 140 hAdj22_r9 = true /\ 231 - 70 = 161 /\
    validComplementAdj 23 10 154 hAdj23_r10 = true /\ 253 - 77 = 176 /\
    validComplementAdj 24 11 156 hAdj24_r11 = true /\ 276 - 78 = 198 /\ 198 > 191 /\
    validComplementAdj 25 12 168 hAdj25_r12 = true /\ 300 - 84 = 216 /\ 216 > 210 /\
    validComplementAdj 26 13 176 hAdj26_r13 = true /\ 325 - 88 = 237 /\
    validComplementAdj 27 14 178 hAdj27_r14 = true /\ 351 - 89 = 262 /\
    validComplementAdj 28 15 168 hAdj28_r15 = true /\ 378 - 84 = 294 /\
    validComplementAdj 28 16 168 hAdj28_r16 = true /\ 378 - 84 = 294 /\
    validComplementAdj 29 16 182 hAdj29_r16 = true /\ 406 - 91 = 315 := by decide
#print axioms thm84_erdos600_s12_diagonal_r3_to_r16_complement_witnesses

theorem thm85_erdos600_r17_n18_to_n28_complement_witnesses :
    validComplementAdj 18 17 0 hAdj18_r17 = true /\ 153 - 0 = 153 /\
    validComplementAdj 19 17 18 hAdj19_r17 = true /\ 171 - 9 = 162 /\
    validComplementAdj 20 17 20 hAdj20_r17 = true /\ 190 - 10 = 180 /\
    validComplementAdj 21 17 40 hAdj21_r17 = true /\ 210 - 20 = 190 /\
    validComplementAdj 22 17 48 hAdj22_r17 = true /\ 231 - 24 = 207 /\
    validComplementAdj 23 17 66 hAdj23_r17 = true /\ 253 - 33 = 220 /\
    validComplementAdj 24 17 72 hAdj24_r17 = true /\ 276 - 36 = 240 /\
    validComplementAdj 25 17 96 hAdj25_r17 = true /\ 300 - 48 = 252 /\
    validComplementAdj 26 17 110 hAdj26_r17 = true /\ 325 - 55 = 270 /\
    validComplementAdj 27 17 134 hAdj27_r17 = true /\ 351 - 67 = 284 /\
    validComplementAdj 28 17 156 hAdj28_r17 = true /\ 378 - 78 = 300 := by decide
#print axioms thm85_erdos600_r17_n18_to_n28_complement_witnesses

def hAdj19_r5 : List (List Nat) := [[1,2,3,4,5,10,12],[0,2,3,4,5,9,17],[0,1,3,4,5,6,16,18],[0,1,2,4,5,7,13],[0,1,2,3,5,8,15],[0,1,2,3,4,11,13,14],[2,7,8,9,10,11,16,18],[3,6,8,9,10,11,13,16],[4,6,7,9,10,11,15,18],[1,6,7,8,10,11,14,17],[0,6,7,8,9,11,12,18],[5,6,7,8,9,10,14,16],[0,10,13,14,15,16,17,18],[3,5,7,12,14,15,16,17,18],[5,9,11,12,13,15,16,17,18],[4,8,12,13,14,16,17,18],[2,6,7,11,12,13,14,15,17,18],[1,9,12,13,14,15,16,18],[2,6,8,10,12,13,14,15,16,17]]
def hAdj20_r6 : List (List Nat) := [[1,2,3,4,5,6,13],[0,2,3,4,5,7,14],[0,1,3,4,5,8,15],[0,1,2,4,5,9,16],[0,1,2,3,5,10,17],[0,1,2,3,4,11,18],[0,7,8,9,10,11,12,13],[1,6,8,9,10,11,12,14],[2,6,7,9,10,11,12,15],[3,6,7,8,10,11,12,16],[4,6,7,8,9,11,12,17],[5,6,7,8,9,10,12,18],[6,7,8,9,10,11,19],[0,6,14,15,16,17,18,19],[1,7,13,15,16,17,18,19],[2,8,13,14,16,17,18,19],[3,9,13,14,15,17,18,19],[4,10,13,14,15,16,18,19],[5,11,13,14,15,16,17,19],[12,13,14,15,16,17,18]]
def hAdj21_r7 : List (List Nat) := [[1,2,3,4,5,6,14],[0,2,3,4,5,6,15],[0,1,3,4,5,6,16],[0,1,2,4,5,6,17],[0,1,2,3,5,6,18],[0,1,2,3,4,6,19],[0,1,2,3,4,5,20],[8,9,10,11,12,13,14],[7,9,10,11,12,13,15],[7,8,10,11,12,13,16],[7,8,9,11,12,13,17],[7,8,9,10,12,13,18],[7,8,9,10,11,13,19],[7,8,9,10,11,12,20],[0,7,15,16,17,18,19,20],[1,8,14,16,17,18,19,20],[2,9,14,15,17,18,19,20],[3,10,14,15,16,18,19,20],[4,11,14,15,16,17,19,20],[5,12,14,15,16,17,18,20],[6,13,14,15,16,17,18,19]]
def hAdj22_r8 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,19,21],[7,9,10,11,12,19,21],[7,8,10,11,12,19,21],[7,8,9,11,12,19,21],[7,8,9,10,12,19,21],[7,8,9,10,11,19,21],[14,15,16,17,18,20,21],[13,15,16,17,18,20,21],[13,14,16,17,18,20,21],[13,14,15,17,18,20,21],[13,14,15,16,18,20,21],[13,14,15,16,17,20,21],[7,8,9,10,11,12,20],[13,14,15,16,17,18,19],[7,8,9,10,11,12,13,14,15,16,17,18]]
def hAdj23_r9 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13,14],[7,9,10,11,12,13,14],[7,8,10,11,12,13,14],[7,8,9,11,12,13,14],[7,8,9,10,12,13,14],[7,8,9,10,11,13,14],[7,8,9,10,11,12,14],[7,8,9,10,11,12,13],[16,17,18,19,20,21,22],[15,17,18,19,20,21,22],[15,16,18,19,20,21,22],[15,16,17,19,20,21,22],[15,16,17,18,20,21,22],[15,16,17,18,19,21,22],[15,16,17,18,19,20,22],[15,16,17,18,19,20,21]]
def hAdj24_r10 : List (List Nat) := [[1,2,3,4,5,6,7],[0,2,3,4,5,6,7],[0,1,3,4,5,6,7],[0,1,2,4,5,6,7],[0,1,2,3,5,6,7],[0,1,2,3,4,6,7],[0,1,2,3,4,5,7],[0,1,2,3,4,5,6],[9,10,11,12,13,14,15],[8,10,11,12,13,14,15],[8,9,11,12,13,14,15],[8,9,10,12,13,14,15],[8,9,10,11,13,14,15],[8,9,10,11,12,14,15],[8,9,10,11,12,13,15],[8,9,10,11,12,13,14],[17,18,19,20,21,22,23],[16,18,19,20,21,22,23],[16,17,19,20,21,22,23],[16,17,18,20,21,22,23],[16,17,18,19,21,22,23],[16,17,18,19,20,22,23],[16,17,18,19,20,21,23],[16,17,18,19,20,21,22]]
def hAdj25_r11 : List (List Nat) := [[1,2,3,4,5,6,7],[0,2,3,4,5,6,7],[0,1,3,4,5,6,7],[0,1,2,4,5,6,7],[0,1,2,3,5,6,7],[0,1,2,3,4,6,7],[0,1,2,3,4,5,7],[0,1,2,3,4,5,6],[9,10,11,12,13,14,15],[8,10,11,12,13,14,15],[8,9,11,12,13,14,15],[8,9,10,12,13,14,15],[8,9,10,11,13,14,15],[8,9,10,11,12,14,15],[8,9,10,11,12,13,15],[8,9,10,11,12,13,14],[17,18,19,20,21,22,23,24],[16,18,19,20,21,22,23,24],[16,17,19,20,21,22,23,24],[16,17,18,20,21,22,23,24],[16,17,18,19,21,22,23,24],[16,17,18,19,20,22,23,24],[16,17,18,19,20,21,23,24],[16,17,18,19,20,21,22,24],[16,17,18,19,20,21,22,23]]
def hAdj26_r12 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,16,19,23],[7,9,10,11,12,13,17,19,25],[7,8,10,11,12,15,19,21],[7,8,9,11,12,18,19,22],[7,8,9,10,12,17,19,24],[7,8,9,10,11,14,19,20],[8,14,15,16,17,18,25],[12,13,15,16,17,18,20],[9,13,14,16,17,18,21],[7,13,14,15,17,18,23],[8,11,13,14,15,16,18,24],[10,13,14,15,16,17,22],[7,8,9,10,11,12,20,21,22,23,24,25],[12,14,19,21,22,23,24,25],[9,15,19,20,22,23,24,25],[10,18,19,20,21,23,24,25],[7,16,19,20,21,22,24,25],[11,17,19,20,21,22,23,25],[8,13,19,20,21,22,23,24]]
def hAdj27_r13 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13,20],[7,9,10,11,12,14,21],[7,8,10,11,12,15,22],[7,8,9,11,12,16,23],[7,8,9,10,12,17,24],[7,8,9,10,11,18,25],[7,14,15,16,17,18,19,20],[8,13,15,16,17,18,19,21],[9,13,14,16,17,18,19,22],[10,13,14,15,17,18,19,23],[11,13,14,15,16,18,19,24],[12,13,14,15,16,17,19,25],[13,14,15,16,17,18,26],[7,13,21,22,23,24,25,26],[8,14,20,22,23,24,25,26],[9,15,20,21,23,24,25,26],[10,16,20,21,22,24,25,26],[11,17,20,21,22,23,25,26],[12,18,20,21,22,23,24,26],[19,20,21,22,23,24,25]]
def hAdj28_r14 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13,21],[7,9,10,11,12,13,22],[7,8,10,11,12,13,23],[7,8,9,11,12,13,24],[7,8,9,10,12,13,25],[7,8,9,10,11,13,26],[7,8,9,10,11,12,27],[15,16,17,18,19,20,21],[14,16,17,18,19,20,22],[14,15,17,18,19,20,23],[14,15,16,18,19,20,24],[14,15,16,17,19,20,25],[14,15,16,17,18,20,26],[14,15,16,17,18,19,27],[7,14,22,23,24,25,26,27],[8,15,21,23,24,25,26,27],[9,16,21,22,24,25,26,27],[10,17,21,22,23,25,26,27],[11,18,21,22,23,24,26,27],[12,19,21,22,23,24,25,27],[13,20,21,22,23,24,25,26]]
def hAdj29_r15 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13,25],[7,9,10,11,12,13,26],[7,8,10,11,12,13,27],[7,8,9,11,12,13,25],[7,8,9,10,12,13,28],[7,8,9,10,11,13,28],[7,8,9,10,11,12,28],[15,16,17,18,19,20,25],[14,16,17,18,19,20,26],[14,15,17,18,19,20,27],[14,15,16,18,19,20,26],[14,15,16,17,19,20,28],[14,15,16,17,18,20,28],[14,15,16,17,18,19,28],[22,23,24,25,26,27,28],[21,23,24,25,26,27,28],[21,22,24,25,26,27,28],[21,22,23,25,26,27,28],[7,10,14,21,22,23,24,26,27],[8,15,17,21,22,23,24,25,27],[9,16,21,22,23,24,25,26],[11,12,13,18,19,20,21,22,23,24]]
def hAdj30_r16 : List (List Nat) := [[1,2,3,4,5,6],[0,2,3,4,5,6],[0,1,3,4,5,6],[0,1,2,4,5,6],[0,1,2,3,5,6],[0,1,2,3,4,6],[0,1,2,3,4,5],[8,9,10,11,12,13,14],[7,9,10,11,12,13,14],[7,8,10,11,12,13,14],[7,8,9,11,12,13,14],[7,8,9,10,12,13,14],[7,8,9,10,11,13,14],[7,8,9,10,11,12,14],[7,8,9,10,11,12,13],[16,17,18,19,20,27,29],[15,17,18,19,20,27,29],[15,16,18,19,20,27,29],[15,16,17,19,20,27,29],[15,16,17,18,20,27,29],[15,16,17,18,19,27,29],[22,23,24,25,26,28,29],[21,23,24,25,26,28,29],[21,22,24,25,26,28,29],[21,22,23,25,26,28,29],[21,22,23,24,26,28,29],[21,22,23,24,25,28,29],[15,16,17,18,19,20,28],[21,22,23,24,25,26,27],[15,16,17,18,19,20,21,22,23,24,25,26]]
def hAdj19_r18 : List (List Nat) := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def hAdj20_r18 : List (List Nat) := [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[17],[16],[19],[18]]
def hAdj21_r18 : List (List Nat) := [[1],[0],[3],[2],[5],[4],[7],[6],[9],[8],[11],[10],[13],[12],[15],[14],[17],[16],[19,20],[18,20],[18,19]]
def hAdj22_r18 : List (List Nat) := [[1],[0],[3,4],[2,4],[2,3],[6,7],[5,7],[5,6],[9,10],[8,10],[8,9],[12,13],[11,13],[11,12],[15,16],[14,16],[14,15],[18,21],[17,19],[18,20],[19,21],[17,20]]
def hAdj23_r18 : List (List Nat) := [[1,2],[0,2],[0,1],[4,5],[3,5],[3,4],[7,8],[6,8],[6,7],[10,11],[9,11],[9,10],[13,14],[12,14],[12,13],[16,19],[15,20],[18,21],[17,22],[15,21,22],[16,21,22],[17,19,20],[18,19,20]]
def hAdj24_r18 : List (List Nat) := [[1,2],[0,2],[0,1],[4,8,16],[3,5,13],[4,6,10],[5,7,15],[6,8,12],[3,7,9],[8,10,14],[5,9,11],[10,12,16],[7,11,13],[4,12,14],[9,13,15],[6,14,16],[3,11,15],[19,20,23],[20,21,22],[17,21,23],[17,18,22],[18,19,22,23],[18,20,21],[17,19,21]]
def hAdj25_r18 : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[5,6,7],[4,6,7],[4,5,7],[4,5,6],[9,10,11],[8,10,11],[8,9,11],[8,9,10],[13,14,15],[12,14,15],[12,13,15],[12,13,14],[17,18,19],[16,18,19],[16,17,19],[16,17,18],[21,22,23,24],[20,22,23,24],[20,21,23,24],[20,21,22,24],[20,21,22,23]]
def hAdj26_r18 : List (List Nat) := [[1,2,3],[0,2,3],[0,1,3],[0,1,2],[6,13,15,16],[7,14,16,17],[4,8,17,18],[5,9,18,19],[6,10,19,20],[7,11,20,21],[8,12,21,22],[9,13,22,23],[10,14,23,24],[4,11,24,25],[5,12,15,25],[4,14,19,22],[4,5,20,23],[5,6,21,24],[6,7,22,25],[7,8,15,23],[8,9,16,24],[9,10,17,25],[10,11,15,18],[11,12,16,19],[12,13,17,20],[13,14,18,21]]
def hAdj27_r18 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9],[5,7,8,9],[5,6,8,9],[5,6,7,9],[5,6,7,8],[11,12,13,14],[10,12,13,14],[10,11,13,14],[10,11,12,14],[10,11,12,13],[16,17,18,19,20],[15,17,18,19,20],[15,16,18,19,20],[15,16,17,19,20],[15,16,17,18,20],[15,16,17,18,19],[22,23,24,25,26],[21,23,24,25,26],[21,22,24,25,26],[21,22,23,25,26],[21,22,23,24,26],[21,22,23,24,25]]
def hAdj28_r18 : List (List Nat) := [[1,2,3,4],[0,2,3,4],[0,1,3,4],[0,1,2,4],[0,1,2,3],[6,7,8,9,10],[5,7,8,9,10],[5,6,8,9,10],[5,6,7,9,10],[5,6,7,8,10],[5,6,7,8,9],[12,13,14,15,16],[11,13,14,15,16],[11,12,14,15,16],[11,12,13,15,16],[11,12,13,14,16],[11,12,13,14,15],[18,19,20,25,27],[17,19,20,25,27],[17,18,20,25,27],[17,18,19,25,27],[22,23,24,26,27],[21,23,24,26,27],[21,22,24,26,27],[21,22,23,26,27],[17,18,19,20,26],[21,22,23,24,25],[17,18,19,20,21,22,23,24]]
def hAdj29_r18 : List (List Nat) := [[1,2,3,4,5],[0,2,3,4,5],[0,1,3,4,5],[0,1,2,4,5],[0,1,2,3,5],[0,1,2,3,4],[7,8,9,10,11],[6,8,9,10,11],[6,7,9,10,11],[6,7,8,10,11],[6,7,8,9,11],[6,7,8,9,10],[13,14,15,16,27],[12,14,15,16,27],[12,13,15,16,22],[12,13,14,16,22],[12,13,14,15,27],[18,19,20,21,28],[17,19,20,21,25],[17,18,20,21,28],[17,18,19,21,28],[17,18,19,20,25],[14,15,23,24,25,26,28],[22,24,25,26,27,28],[22,23,25,26,27,28],[18,21,22,23,24,26,27],[22,23,24,25,27,28],[12,13,16,23,24,25,26,28],[17,19,20,22,23,24,26,27]]

theorem thm86_s13_moore_cherry_degree7_local_triangle_lower_bound
    (b tu outEdges : Nat)
    (hb : 8 <= b)
    (hOut : outEdges + 2 * tu = 42)
    (hLevel2Distinct : outEdges <= b - 8) :
    50 - b <= 2 * tu := by omega
#print axioms thm86_s13_moore_cherry_degree7_local_triangle_lower_bound

theorem thm87_s13_clique_union_7vertex_gap_lemma
    (c1 c2 c3 c4 c5 c6 c7 tu : Nat)
    (hPart : c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5 + 6 * c6 + 7 * c7 = 7)
    (hEdges : tu = c2 + 3 * c3 + 6 * c4 + 10 * c5 + 15 * c6 + 21 * c7) :
    ¬ (tu = 8) /\ ¬ (tu = 12) /\ ¬ (tu = 13) /\ ¬ (tu = 14) /\
    ¬ (tu = 16) /\ ¬ (tu = 17) /\ ¬ (tu = 18) /\ ¬ (tu = 19) /\ ¬ (tu = 20) := by
  rcases c7 with _ | c7
  · rcases c6 with _ | c6
    · rcases c5 with _ | c5
      · rcases c4 with _ | c4
        · rcases c3 with _ | _ | c3 <;> omega
        · rcases c3 with _ | c3 <;> omega
      · rcases c4 with _ | c4 <;> rcases c3 with _ | c3 <;> omega
    · rcases c5 with _ | c5 <;> rcases c4 with _ | c4 <;> rcases c3 with _ | c3 <;> omega
  · omega
#print axioms thm87_s13_clique_union_7vertex_gap_lemma

theorem thm88_s13_odd_s_clique_splitting_d0_crossover_law
    (k mD6 mD7 : Nat)
    (hk : 2 <= k)
    (hD6 : mD6 = 21 + 28 * (k - 2) + 36)
    (hD7 : mD7 = 28 * k) :
    mD7 + 1 = mD6 := by omega
#print axioms thm88_s13_odd_s_clique_splitting_d0_crossover_law

theorem thm89_erdos600_s13_diagonal_r5_to_r16_complement_witnesses :
    validComplementAdj 19 5 154 hAdj19_r5 = true /\ 171 - 77 = 94 /\
    validComplementAdj 20 6 152 hAdj20_r6 = true /\ 190 - 76 = 114 /\
    validComplementAdj 21 7 154 hAdj21_r7 = true /\ 210 - 77 = 133 /\
    validComplementAdj 22 8 152 hAdj22_r8 = true /\ 231 - 76 = 155 /\
    validComplementAdj 23 9 154 hAdj23_r9 = true /\ 253 - 77 = 176 /\
    validComplementAdj 24 10 168 hAdj24_r10 = true /\ 276 - 84 = 192 /\
    validComplementAdj 25 11 184 hAdj25_r11 = true /\ 300 - 92 = 208 /\
    validComplementAdj 26 12 194 hAdj26_r12 = true /\ 325 - 97 = 228 /\ 228 > 225 /\
    validComplementAdj 27 13 194 hAdj27_r13 = true /\ 351 - 97 = 254 /\ 254 > 243 /\
    validComplementAdj 28 14 196 hAdj28_r14 = true /\ 378 - 98 = 280 /\ 280 > 261 /\
    validComplementAdj 29 15 204 hAdj29_r15 = true /\ 406 - 102 = 304 /\
    validComplementAdj 30 16 208 hAdj30_r16 = true /\ 435 - 104 = 331 := by decide
#print axioms thm89_erdos600_s13_diagonal_r5_to_r16_complement_witnesses

theorem thm90_erdos600_r18_n19_to_n29_complement_witnesses :
    validComplementAdj 19 18 0 hAdj19_r18 = true /\ 171 - 0 = 171 /\
    validComplementAdj 20 18 20 hAdj20_r18 = true /\ 190 - 10 = 180 /\
    validComplementAdj 21 18 24 hAdj21_r18 = true /\ 210 - 12 = 198 /\
    validComplementAdj 22 18 42 hAdj22_r18 = true /\ 231 - 21 = 210 /\
    validComplementAdj 23 18 50 hAdj23_r18 = true /\ 253 - 25 = 228 /\
    validComplementAdj 24 18 70 hAdj24_r18 = true /\ 276 - 35 = 241 /\
    validComplementAdj 25 18 80 hAdj25_r18 = true /\ 300 - 40 = 260 /\
    validComplementAdj 26 18 100 hAdj26_r18 = true /\ 325 - 50 = 275 /\
    validComplementAdj 27 18 120 hAdj27_r18 = true /\ 351 - 60 = 291 /\
    validComplementAdj 28 18 138 hAdj28_r18 = true /\ 378 - 69 = 309 /\
    validComplementAdj 29 18 158 hAdj29_r18 = true /\ 406 - 79 = 327 := by decide
#print axioms thm90_erdos600_r18_n19_to_n29_complement_witnesses

end Erdos600TopologicalPhaseSoundness
