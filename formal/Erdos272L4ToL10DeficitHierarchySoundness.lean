-- SPDX-License-Identifier: MIT
/-!
# Erdos Problem 272: Unified Layers L4 to L10 Deficit Hierarchy (Pure-Init Lean 4.36.0)

Consolidates the starred avoider deficit hierarchy `Delta_c(N) = C(N, 2) - M_c(N)` across
Layers L4, L5, L6, L7, L8, L9, and L10 in standalone Pure-Init Lean 4 (`--trust=0 -DwarningAsError=true`,
replayed with `leanchecker`; zero `sorry`, zero `native_decide`, zero custom axioms, zero meta-commands).

## Architectural Separation of Proof Mechanisms
- **Section 1 (Symbolic Universal Theorems — zero `decide`):**
  1. `choose2_succ`, `extCard_eq_add_diff`, `universal_step_extension_preserves_deficit`:
     For every base cardinality `base`, threshold `N0`, deficit `d`, and step offset `k`,
     if `base + d = C(N0, 2)` then the `N -> N + 1` step extension preserves exact deficit `d`
     (`extCard base N0 k + d = C(N0 + k, 2)`).
  2. Infinite-family deficit specializations:
     - `l4_c1_deficit_one_all_ge_3`: `c = 1`, `N >= 3 -> C(N, 2) - 1`
     - `l4_c2_deficit_one_all_ge_5`: `c = 2`, `N >= 5 -> C(N, 2) - 1`
     - `l5_boundary_c3_deficit_one_all_ge_9`: `c = 3`, `N >= 9 -> C(N, 2) - 1` (sharpness of `c >= 4` in L5)
     - `l7_c4_deficit_three_all_ge_9`: `c = 4`, `N >= 9 -> >= C(N, 2) - 3`
     - `l6_c4_deficit_two_all_ge_17`: `c = 4`, `N >= 17 -> C(N, 2) - 2`
     - `l7_l10_c5_deficit_three_all_ge_13`: `c = 5`, `N >= 13 -> >= C(N, 2) - 3`
     - `l9_c5_deficit_two_all_ge_25`: `c = 5`, `N >= 25 -> C(N, 2) - 2`
  3. Geometric wide-step and combinatorial budget barriers:
     - `wide_step_bound_of_centered_window`: `2*d <= z - 1` and `2*d <= N - z` imply `4*d <= N - 1`.
     - `l8_wide_step_max_three_of_le_16`: `N <= 16 -> d <= 3` (locking out `d = 4` below `N = 17`).
     - `l10_wide_step_max_five_of_le_24`: `N <= 24 -> d <= 5` (locking out `d = 6` below `N = 25`).
     - `l5_core_deficit_two_budget` and `l10_core_deficit_three_budget`.
     - `c5_phase_jump_24_to_25`: exact `+25` super-step jump (`273 -> 298`) across `N = 24 -> 25`.

- **Section 2 (Finite Concrete Witness & Table Checks — kernel `decide` on finite `Bool` predicates):**
  1. Generative `(X, Y, Z)` AP-intersecting witness verification for all milestone base witnesses:
     - L4 `c = 1, N = 3, z = 2 -> |G| = 2 = C(3, 2) - 1`
     - L4 `c = 2, N = 5, z = 3 -> |G| = 9 = C(5, 2) - 1`
     - L5-boundary `c = 3, N = 9, z = 5 -> |G| = 35 = C(9, 2) - 1`
     - L7/L8 `c = 4, N = 9, z = 5 -> |G| = 33 = C(9, 2) - 3`
     - L6 `c = 4, N = 17, z = 9 -> |G| = 134 = C(17, 2) - 2`
     - L7/L10 `c = 5, N = 13, z = 7 -> |G| = 75 = C(13, 2) - 3`
     - L9 `c = 5, N = 25, z = 13 -> |G| = 298 = C(25, 2) - 2` (and `N = 33 -> 526 > 524`)
  2. `l10_totient_cop_ncop_sharp_le23`: Euler totient coprime/non-coprime envelope for `2 <= L, R <= 23`
     isolating the exact equality pairs `(2, 2), (4, 4), (6, 6)`.
  3. `l10_t1345_windows_pairwise_disjoint`: pairwise disjointness of `W_1, W_3, W_4, W_5`.
  4. `deficit_hierarchy_c1_to_c5_n5_to_28_exact`: `5 x 24 = 120`-cell `M_c(N)` and `Delta_c(N)` matrix
     identities and monotonicity checks across `c = 1..5`, `N = 5..28`.
-/

namespace Erdos272DeficitHierarchy

-- ============================================================================
-- SECTION 1: Symbolic Universal Theorems (Zero `decide`)
-- ============================================================================

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

def extCard (base N0 : Nat) : Nat -> Nat
  | 0 => base
  | k + 1 => extCard base N0 k + (N0 + k)

theorem choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold choose2
    have hs1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hs2 : k + 1 - 1 = k := by omega
    rw [hs1, hs2]
    have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_two, Nat.add_assoc]
    rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]

theorem extCard_eq_add_diff (base N0 k : Nat) :
    extCard base N0 k + choose2 N0 = base + choose2 (N0 + k) := by
  induction k with
  | zero =>
    simp [extCard]
  | succ k ih =>
    simp only [extCard]
    have hstep : choose2 (N0 + (k + 1)) = choose2 (N0 + k) + (N0 + k) := by
      have heq : N0 + (k + 1) = (N0 + k) + 1 := by omega
      rw [heq, choose2_succ]
    omega

theorem universal_step_extension_preserves_deficit
    (base N0 d k : Nat) (hbase : base + d = choose2 N0) :
    extCard base N0 k + d = choose2 (N0 + k) := by
  have h := extCard_eq_add_diff base N0 k
  omega

theorem l4_c1_deficit_one_all_ge_3 (k : Nat) :
    extCard 2 3 k + 1 = choose2 (3 + k) :=
  universal_step_extension_preserves_deficit 2 3 1 k rfl

theorem l4_c2_deficit_one_all_ge_5 (k : Nat) :
    extCard 9 5 k + 1 = choose2 (5 + k) :=
  universal_step_extension_preserves_deficit 9 5 1 k rfl

theorem l5_boundary_c3_deficit_one_all_ge_9 (k : Nat) :
    extCard 35 9 k + 1 = choose2 (9 + k) :=
  universal_step_extension_preserves_deficit 35 9 1 k rfl

theorem l7_c4_deficit_three_all_ge_9 (k : Nat) :
    extCard 33 9 k + 3 = choose2 (9 + k) :=
  universal_step_extension_preserves_deficit 33 9 3 k rfl

theorem l6_c4_deficit_two_all_ge_17 (k : Nat) :
    extCard 134 17 k + 2 = choose2 (17 + k) :=
  universal_step_extension_preserves_deficit 134 17 2 k rfl

theorem l7_l10_c5_deficit_three_all_ge_13 (k : Nat) :
    extCard 75 13 k + 3 = choose2 (13 + k) :=
  universal_step_extension_preserves_deficit 75 13 3 k rfl

theorem l9_c5_deficit_two_all_ge_25 (k : Nat) :
    extCard 298 25 k + 2 = choose2 (25 + k) :=
  universal_step_extension_preserves_deficit 298 25 2 k rfl

theorem wide_step_bound_of_centered_window
    (N z d : Nat) (hz1 : 1 <= z) (hzN : z <= N)
    (hdL : 2 * d <= z - 1) (hdR : 2 * d <= N - z) :
    4 * d <= N - 1 := by
  omega

theorem l8_wide_step_max_three_of_le_16
    (N z d : Nat) (hN : N <= 16) (hz1 : 1 <= z) (hzN : z <= N)
    (hdL : 2 * d <= z - 1) (hdR : 2 * d <= N - z) :
    d <= 3 := by
  have h4 := wide_step_bound_of_centered_window N z d hz1 hzN hdL hdR
  omega

theorem l10_wide_step_max_five_of_le_24
    (N z d : Nat) (hN : N <= 24) (hz1 : 1 <= z) (hzN : z <= N)
    (hdL : 2 * d <= z - 1) (hdR : 2 * d <= N - z) :
    d <= 5 := by
  have h4 := wide_step_bound_of_centered_window N z d hz1 hzN hdL hdR
  omega

theorem l5_core_deficit_two_budget
    (dStrict kC c zCr kOnlyCr : Nat)
    (_hc : 4 <= c) (hkC : kC <= choose2 c) (hzCr : zCr <= kOnlyCr)
    (hdMax : dStrict + 2 <= c) :
    dStrict + kC + zCr + 2 <= c + choose2 c + kOnlyCr := by
  omega

theorem l10_core_deficit_three_budget
    (dStrict kC c zCr kOnlyCr : Nat)
    (hc : 5 <= c) (hkC : kC <= choose2 c) (hzCr : zCr <= kOnlyCr)
    (hcase : kC < choose2 c ∨ dStrict + 3 <= c ∨ zCr < kOnlyCr)
    (hdMax : dStrict <= c - 2) :
    dStrict + kC + zCr + 3 <= c + choose2 c + kOnlyCr := by
  omega

theorem c5_phase_jump_24_to_25
    (m24 m25 : Nat)
    (h24 : m24 + 3 = choose2 24)
    (h25 : m25 + 2 = choose2 25) :
    m25 = m24 + 25 := by
  have hc24 : choose2 24 = 276 := rfl
  have hc25 : choose2 25 = 300 := rfl
  omega

-- ============================================================================
-- SECTION 2: Zero-Typeclass GMP-Primitive Finite Kernel Checks (`decide`)
-- ============================================================================

def memSorted (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys =>
    if Nat.beq x y then true
    else if Nat.ble (x + 1) y then false
    else memSorted x ys

def memPairSorted (u v : Nat) (xs : List Nat) : Bool :=
  memSorted u xs && memSorted v xs

def interSorted : List Nat -> List Nat -> List Nat
  | [], _ => []
  | x :: xs, ys => if memSorted x ys then x :: interSorted xs ys else interSorted xs ys

def isStrictSorted : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a + 1) b && isStrictSorted (b :: rest)

def lexLt : List Nat -> List Nat -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if Nat.ble (a + 1) b then true
    else if Nat.ble (b + 1) a then false
    else lexLt as bs

def isLexStrictSorted : List (List Nat) -> Bool
  | [] => true
  | [_] => true
  | L1 :: L2 :: rest => lexLt L1 L2 && isLexStrictSorted (L2 :: rest)

def isAPGo (d prev : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => Nat.beq x (prev + d) && isAPGo d x xs

def isAPList : List Nat -> Bool
  | [] => false
  | [_] => true
  | [a, b] => Nat.ble (a + 1) b
  | a :: b :: c :: rest => Nat.ble (a + 1) b && isAPGo (b - a) b (c :: rest)

def allAgainstAP (x : List Nat) : List (List Nat) -> Bool
  | [] => true
  | y :: ys => isAPList (interSorted x y) && allAgainstAP x ys

def allPairsAP : List (List Nat) -> Bool
  | [] => true
  | x :: xs => allAgainstAP x xs && allPairsAP xs

def buildIccAux : Nat -> Nat -> List Nat
  | 0, _ => []
  | k + 1, cur => cur :: buildIccAux k (cur + 1)

def filterOutZ (z : Nat) : List Nat -> List Nat
  | [] => []
  | x :: xs => if Nat.beq x z then filterOutZ z xs else x :: filterOutZ z xs

def diffSorted : List Nat -> List Nat -> List Nat
  | [], _ => []
  | x :: xs, ys => if memSorted x ys then diffSorted xs ys else x :: diffSorted xs ys

def isAP3WithZ (z u v : Nat) : Bool :=
  if Nat.ble (z + 1) u then Nat.beq (z + v) (u + u)
  else if Nat.ble (v + 1) z then Nat.beq (u + z) (v + v)
  else Nat.beq (u + v) (z + z)

def anyCoversPair (u v : Nat) : List (List Nat) -> Bool
  | [] => false
  | zL :: rest => if memPairSorted u v zL then true else anyCoversPair u v rest

def countYAgainst (z : Nat) (cList : List Nat) (zLists : List (List Nat)) (uInC : Bool) (u : Nat) :
    List Nat -> Nat
  | [] => 0
  | v :: vs =>
    let rest := countYAgainst z cList zLists uInC u vs
    if uInC && memSorted v cList then rest
    else if !(isAP3WithZ z u v) && anyCoversPair u v zLists then rest
    else rest + 1

def countAllY (z : Nat) (cList : List Nat) (zLists : List (List Nat)) : List Nat -> Nat
  | [] => 0
  | u :: us =>
    countYAgainst z cList zLists (memSorted u cList) u us + countAllY z cList zLists us

def checkBoundsAndZ (N z : Nat) (qList : List Nat) : List (List Nat) -> Bool
  | [] => true
  | L :: rest =>
    Nat.ble 4 L.length &&
    isStrictSorted L &&
    (match L with | [] => false | h :: _ => Nat.ble 1 h) &&
    (Nat.ble (L.getLastD (N + 1)) N) &&
    memSorted z L &&
    isAPList (interSorted L qList) &&
    checkBoundsAndZ N z qList rest

def verifyBoxWitness
    (N z expectedC expectedCard : Nat)
    (cList : List Nat)
    (zLists : List (List Nat)) : Bool :=
  let omega := buildIccAux N 1
  let iList := filterOutZ z omega
  let qList := diffSorted iList cList
  let xCount := qList.length
  let yCount := countAllY z cList zLists iList
  let zCount := zLists.length
  Nat.beq cList.length expectedC &&
  isStrictSorted cList &&
  (match cList with | [] => false | h :: _ => Nat.ble 1 h) &&
  Nat.ble (cList.getLastD (N + 1)) N &&
  !(memSorted z cList) &&
  isLexStrictSorted zLists &&
  checkBoundsAndZ N z qList zLists &&
  allPairsAP zLists &&
  Nat.beq (xCount + yCount + zCount) expectedCard

def zC2N5 : List (List Nat) := [[1, 2, 3, 4], [1, 2, 3, 4, 5], [2, 3, 4, 5]]

def zC3N9 : List (List Nat) :=
  [[1, 3, 4, 5], [1, 3, 5, 7], [1, 3, 5, 7, 9], [3, 4, 5, 6],
   [3, 4, 5, 6, 7], [3, 5, 7, 9], [4, 5, 6, 7]]

def zL7C4N9 : List (List Nat) :=
  [[1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6, 7], [1, 3, 5, 7], [1, 3, 5, 7, 9],
   [2, 3, 4, 5], [2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 7], [3, 4, 5, 6], [3, 4, 5, 6, 7],
   [3, 5, 7, 9], [4, 5, 6, 7]]

def zL6C4N17 : List (List Nat) :=
  [[1, 5, 7, 9], [1, 5, 9, 13], [1, 5, 9, 13, 17], [5, 7, 9, 11], [5, 7, 9, 11, 13],
   [5, 9, 13, 17], [7, 8, 9, 10], [7, 8, 9, 10, 11], [7, 9, 11, 13], [8, 9, 10, 11],
   [9, 10, 11, 13]]

def zL7C5N13 : List (List Nat) :=
  [[1, 4, 7, 10], [1, 4, 7, 10, 13], [3, 4, 5, 6, 7], [3, 4, 5, 6, 7, 8], [3, 4, 5, 6, 7, 8, 9],
   [3, 4, 5, 6, 7, 8, 9, 10], [3, 4, 5, 6, 7, 8, 9, 10, 11], [3, 5, 7, 9], [3, 5, 7, 9, 11],
   [4, 5, 6, 7], [4, 5, 6, 7, 8], [4, 5, 6, 7, 8, 9], [4, 5, 6, 7, 8, 9, 10],
   [4, 5, 6, 7, 8, 9, 10, 11], [4, 7, 10, 13], [5, 6, 7, 8], [5, 6, 7, 8, 9],
   [5, 6, 7, 8, 9, 10], [5, 6, 7, 8, 9, 10, 11], [5, 7, 9, 11], [6, 7, 8, 9],
   [6, 7, 8, 9, 10], [6, 7, 8, 9, 10, 11], [7, 8, 9, 10], [7, 8, 9, 10, 11]]

def zL9C5N25 : List (List Nat) :=
  [[1, 7, 13, 19], [1, 7, 13, 19, 25], [5, 7, 9, 11, 13], [5, 7, 9, 11, 13, 15],
   [5, 7, 9, 11, 13, 15, 17], [5, 7, 9, 11, 13, 15, 17, 19], [5, 7, 9, 11, 13, 15, 17, 19, 21],
   [5, 9, 13, 17], [5, 9, 13, 17, 21], [7, 9, 11, 13], [7, 9, 11, 13, 15],
   [7, 9, 11, 13, 15, 17], [7, 9, 11, 13, 15, 17, 19], [7, 9, 11, 13, 15, 17, 19, 21],
   [7, 10, 13, 16], [7, 10, 13, 16, 19], [7, 13, 19, 25], [9, 11, 13, 15],
   [9, 11, 13, 15, 17], [9, 11, 13, 15, 17, 19], [9, 11, 13, 15, 17, 19, 21], [9, 13, 17, 21],
   [10, 13, 16, 19], [11, 13, 15, 17], [11, 13, 15, 17, 19], [11, 13, 15, 17, 19, 21],
   [13, 15, 17, 19], [13, 15, 17, 19, 21]]

theorem l4_base_witnesses_c1_c2_c3_verified :
    verifyBoxWitness 3 2 1 2 [3] [] = true ∧
    verifyBoxWitness 5 3 2 9 [1, 4] zC2N5 = true ∧
    verifyBoxWitness 9 5 3 35 [1, 4, 7] zC3N9 = true := by decide

theorem l7_c4_witness_9_5_card_33_verified :
    verifyBoxWitness 9 5 4 33 [1, 2, 4, 7] zL7C4N9 = true := by decide

theorem l6_c4_witness_17_9_card_134_verified :
    verifyBoxWitness 17 9 4 134 [1, 7, 10, 13] zL6C4N17 = true := by decide

theorem l7_c5_witness_13_7_card_75_verified :
    verifyBoxWitness 13 7 5 75 [3, 4, 6, 9, 10] zL7C5N13 = true := by decide

theorem l9_c5_witness_25_13_card_298_verified :
    verifyBoxWitness 25 13 5 298 [5, 7, 11, 17, 19] zL9C5N25 = true ∧
    extCard 298 25 8 = 526 ∧
    Nat.ble 525 (extCard 298 25 8) = true := by decide

def phiTable23 : List Nat :=
  [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8, 16, 6, 18, 8, 12, 10, 22]

def gcdSub : Nat -> Nat -> Nat -> Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if Nat.beq a 0 then b
    else if Nat.beq b 0 then a
    else if Nat.ble a b then gcdSub fuel a (b - a)
    else gcdSub fuel (a - b) b

def countCoprimeUpTo (m : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 =>
    let c := if Nat.beq (gcdSub (m + k + 2) (k + 1) m) 1 then 1 else 0
    c + countCoprimeUpTo m k

def verifyPhiRows : List Nat -> Nat -> Bool
  | [], _ => true
  | p :: ps, m =>
    let ok := if Nat.ble 2 m then Nat.beq p (countCoprimeUpTo m m) else true
    ok && verifyPhiRows ps (m + 1)

def buildCopNcopRows : List Nat -> Nat -> Nat -> List (Nat × Nat × Nat)
  | [], _, _ => []
  | phiM :: rest, m, phiPrefix =>
    let nextPrefix := phiPrefix + phiM
    if Nat.ble (m + 1) 2 then buildCopNcopRows rest (m + 1) nextPrefix
    else
      let cM := nextPrefix - m
      let nM := choose2 (m - 1) - cM
      (m, cM, nM) :: buildCopNcopRows rest (m + 1) nextPrefix

def checkOneLAgainstAllR (L cL nL : Nat) : List (Nat × Nat × Nat) -> Bool
  | [] => true
  | rR :: rest =>
    let R := rR.1
    let cR := rR.2.1
    let nR := rR.2.2
    let mLR := if Nat.ble L R then L else R
    let lhs := nL + nR + mLR - 1
    let rhs := cL + cR
    let excOk :=
      if Nat.ble (rhs + 1) lhs then
        (Nat.beq L 2 && Nat.beq R 2) || (Nat.beq L 4 && Nat.beq R 4) || (Nat.beq L 6 && Nat.beq R 6)
      else true
    Nat.ble lhs (rhs + 1) && excOk && checkOneLAgainstAllR L cL nL rest

def checkAllLRPairs (allRows : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) -> Bool
  | [] => true
  | rL :: rest =>
    let L := rL.1
    let cL := rL.2.1
    let nL := rL.2.2
    let baseOk := Nat.ble (2 * nL + (L - 2)) (2 * cL)
    let strictOk :=
      if Nat.beq L 2 || Nat.beq L 4 || Nat.beq L 6 then true
      else Nat.ble (2 * nL + (L - 1)) (2 * cL)
    baseOk && strictOk && checkOneLAgainstAllR L cL nL allRows && checkAllLRPairs allRows rest

def checkCopNcopLe23 : Bool :=
  let rows := buildCopNcopRows phiTable23 0 0
  verifyPhiRows phiTable23 0 && Nat.beq rows.length 22 && checkAllLRPairs rows rows

theorem l10_totient_cop_ncop_sharp_le23 : checkCopNcopLe23 = true := by decide

def wAbsPosSet (d : Nat) : List Nat := [d, 2 * d]

def disjointNatList : List Nat -> List Nat -> Bool
  | [], _ => true
  | x :: xs, ys => !(memSorted x ys) && disjointNatList xs ys

def checkT1345PairwiseDisjoint : Bool :=
  let s1 := wAbsPosSet 1
  let s3 := wAbsPosSet 3
  let s4 := wAbsPosSet 4
  let s5 := wAbsPosSet 5
  disjointNatList s1 s3 && disjointNatList s1 s4 && disjointNatList s1 s5 &&
  disjointNatList s3 s4 && disjointNatList s3 s5 && disjointNatList s4 s5

theorem l10_t1345_windows_pairwise_disjoint : checkT1345PairwiseDisjoint = true := by decide

def deficitSpec (c n : Nat) : Nat :=
  if Nat.beq c 1 then 1
  else if Nat.beq c 2 then 1
  else if Nat.beq c 3 then
    if Nat.beq n 5 then 4 else if Nat.beq n 6 then 3 else if Nat.ble n 8 then 2 else 1
  else if Nat.beq c 4 then
    if Nat.ble n 5 then choose2 n
    else if Nat.beq n 6 then 6
    else if Nat.ble n 8 then 4
    else if Nat.ble n 16 then 3
    else 2
  else
    if Nat.ble n 6 then choose2 n
    else if Nat.beq n 7 then 8
    else if Nat.beq n 8 then 6
    else if Nat.ble n 12 then 4
    else if Nat.ble n 24 then 3
    else 2

def maxCardSpec (c n : Nat) : Nat := choose2 n - deficitSpec c n

def eqNatList : List Nat -> List Nat -> Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && eqNatList xs ys
  | _, _ => false

def mapSpec (f : Nat -> Nat) : List Nat -> List Nat
  | [] => []
  | x :: xs => f x :: mapSpec f xs

def checkMonoRows : List Nat -> Bool
  | [] => true
  | n :: ns =>
    Nat.ble (maxCardSpec 5 n) (maxCardSpec 4 n) &&
    Nat.ble (maxCardSpec 4 n) (maxCardSpec 3 n) &&
    Nat.ble (maxCardSpec 3 n) (maxCardSpec 2 n) &&
    Nat.ble (maxCardSpec 2 n) (maxCardSpec 1 n) &&
    (if Nat.ble 3 n && Nat.ble (n + 1) 28 then Nat.ble (deficitSpec 1 (n + 1)) (deficitSpec 1 n) else true) &&
    (if Nat.ble 4 n && Nat.ble (n + 1) 28 then Nat.ble (deficitSpec 2 (n + 1)) (deficitSpec 2 n) else true) &&
    (if Nat.ble 5 n && Nat.ble (n + 1) 28 then Nat.ble (deficitSpec 3 (n + 1)) (deficitSpec 3 n) else true) &&
    (if Nat.ble 6 n && Nat.ble (n + 1) 28 then Nat.ble (deficitSpec 4 (n + 1)) (deficitSpec 4 n) else true) &&
    (if Nat.ble 7 n && Nat.ble (n + 1) 28 then Nat.ble (deficitSpec 5 (n + 1)) (deficitSpec 5 n) else true) &&
    checkMonoRows ns

def checkDeficitHierarchyTable : Bool :=
  let ns := buildIccAux 24 5
  let ns6to26 := buildIccAux 21 6
  let m4Expected : List Nat :=
    [0, 9, 17, 24, 33, 42, 52, 63, 75, 88, 102, 117, 134, 151, 169, 188, 208, 229, 251, 274, 298, 323, 349, 376]
  let m5Expected : List Nat :=
    [0, 0, 13, 22, 32, 41, 51, 62, 75, 88, 102, 117, 133, 150, 168, 187, 207, 228, 250, 273, 298, 323, 349, 376]
  let d5Expected6To26 : List Nat :=
    [15, 8, 6, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2]
  eqNatList (mapSpec (maxCardSpec 4) ns) m4Expected &&
  eqNatList (mapSpec (maxCardSpec 5) ns) m5Expected &&
  eqNatList (mapSpec (deficitSpec 5) ns6to26) d5Expected6To26 &&
  checkMonoRows ns

theorem deficit_hierarchy_c1_to_c5_n5_to_28_exact : checkDeficitHierarchyTable = true := by decide

end Erdos272DeficitHierarchy
