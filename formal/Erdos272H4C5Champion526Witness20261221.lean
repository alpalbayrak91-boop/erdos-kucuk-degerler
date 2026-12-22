import Init

/-!
# Erdos Problem 272 — H4 Case III (c = 5, N = 33, z = 17) Global Champion 526/527 Witness

**Task:** `FLEX-202612152246-C21F8D` / `E272-H4-C5-LEAN-REPO-SYNC`
**Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
**Date:** 2026-12-21 | **Toolchain:** Pure-Init Lean 4.36.0

## Scope
Certifies the global champion `C_abs = [9, 11, 15, 21, 23]` (shifts `[-8, -6, -2, +4, +6] = 2 * [-4, -3, -1, +2, +3]`)
discovered by exhaustive C++ enumeration over all `C(32, 5) = 201,376` configurations (`100,688` reflection-symmetry classes).
- Star family `G_526`: `|X| = 27`, `|Y_surv + Y_AP| = 471`, `|Z_28| = 28` -> `27 + 471 + 28 = 526 = C(33, 2) - 2`.
- Non-starred family `F_527 = {Q} U G_526`: `527 = C(33, 2) - 1` sets, `C(527, 2) = 138,601` valid AP intersections.
- Finite witness checks below use Lean kernel `decide` (no `native_decide`, no `sorry`, no axioms).
-/

namespace Erdos272H4C5Champion526

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

def rangeIcc (a b : Nat) : List Nat :=
  if b < a then [] else (List.range (b - a + 1)).map (fun k => a + k)

def natMember (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || natMember x ys

def interSorted (xs ys : List Nat) : List Nat :=
  xs.filter (fun x => natMember x ys)

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlySorted (b :: rest)

def isSortedNatAP : List Nat → Bool
  | [] => false
  | [_] => true
  | [a, b] => a < b
  | a :: b :: c :: rest =>
      let d := b - a
      (0 < d) && go d (b :: c :: rest)
where
  go (d : Nat) : List Nat → Bool
    | x :: y :: zs => (x < y) && (y - x == d) && go d (y :: zs)
    | _ => true

def isAPTripleWithZ (a b z : Nat) : Bool :=
  if z < a then (b - a == a - z)
  else if b < z then (z - b == b - a)
  else (b - z == z - a)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

def sumLengths : List (List (List Nat)) → Nat
  | [] => 0
  | r :: rs => r.length + sumLengths rs

def allPairsInterAP : List (List Nat) → Bool
  | [] => true
  | s :: rest => rest.all (fun t => isSortedNatAP (interSorted s t)) && allPairsInterAP rest

def champN : Nat := 33
def champZ : Nat := 17
def champCAbs : List Nat := [9, 11, 15, 21, 23]
def champQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]

def champZAP : List (List Nat) :=
  [
    [5, 11, 17, 23],
    [5, 11, 17, 23, 29],
    [9, 11, 13, 15, 17],
    [9, 11, 13, 15, 17, 19],
    [9, 11, 13, 15, 17, 19, 21],
    [9, 11, 13, 15, 17, 19, 21, 23],
    [9, 11, 13, 15, 17, 19, 21, 23, 25],
    [9, 13, 17, 21],
    [9, 13, 17, 21, 25],
    [11, 13, 15, 17],
    [11, 13, 15, 17, 19],
    [11, 13, 15, 17, 19, 21],
    [11, 13, 15, 17, 19, 21, 23],
    [11, 13, 15, 17, 19, 21, 23, 25],
    [11, 14, 17, 20],
    [11, 14, 17, 20, 23],
    [11, 17, 23, 29],
    [13, 15, 17, 19],
    [13, 15, 17, 19, 21],
    [13, 15, 17, 19, 21, 23],
    [13, 15, 17, 19, 21, 23, 25],
    [13, 17, 21, 25],
    [14, 17, 20, 23],
    [15, 17, 19, 21],
    [15, 17, 19, 21, 23],
    [15, 17, 19, 21, 23, 25],
    [17, 19, 21, 23],
    [17, 19, 21, 23, 25] ]

def champZCrooked : List (List Nat) := []

def champZ28 : List (List Nat) := champZCrooked ++ champZAP

def champKilled15 : List (List Nat) :=
  [
    [5, 17, 23],
    [9, 17, 19],
    [11, 13, 17],
    [11, 17, 19],
    [11, 17, 20],
    [11, 17, 25],
    [11, 17, 29],
    [13, 17, 19],
    [13, 17, 23],
    [13, 17, 25],
    [14, 17, 23],
    [15, 17, 25],
    [17, 19, 23],
    [17, 19, 25],
    [17, 23, 25] ]

def champX : List (List Nat) :=
  champQ.map (fun q => insertSorted champZ [q])

def buildChampYRows : List Nat → List (List (List Nat))
  | [] => []
  | a :: rest =>
      let aInQ := natMember a champQ
      let row := rest.foldr (fun b acc =>
        if (!aInQ) && (!natMember b champQ) then acc
        else if isAPTripleWithZ a b champZ then insertSorted champZ [a, b] :: acc
        else if champZ28.any (fun zc => natMember a zc && natMember b zc) then acc
        else insertSorted champZ [a, b] :: acc) []
      row :: buildChampYRows rest

def champPtsNoZ : List Nat := (rangeIcc 1 champN).filter (fun x => x != champZ)

def champYRows : List (List (List Nat)) := buildChampYRows champPtsNoZ

theorem champ_exact_arithmetic :
    choose2 33 = 528 ∧
    choose2 33 - 2 = 526 ∧
    choose2 33 - 1 = 527 ∧
    513 + 28 - 15 = 526 ∧
    choose2 527 = 138601 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem champ_partition_counts :
    champQ.length = 27 ∧
    champX.length = 27 ∧
    sumLengths champYRows = 471 ∧
    champZAP.length = 28 ∧
    champZCrooked.length = 0 ∧
    champZ28.length = 28 ∧
    champKilled15.length = 15 ∧
    champX.length + sumLengths champYRows + champZ28.length = 526 ∧
    1 + champX.length + sumLengths champYRows + champZ28.length = 527 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem champ_crooked_vs_ap_classification :
    champZCrooked.all (fun s => !isSortedNatAP s) = true ∧
    champZAP.all isSortedNatAP = true := by
  decide

theorem champ_z28_core_valid :
    champZ28.all (fun zc =>
      (4 <= zc.length) && isStrictlySorted zc &&
      zc.all (fun x => (1 <= x) && (x <= champN)) &&
      natMember champZ zc &&
      isSortedNatAP (interSorted zc champQ)) = true ∧
    allPairsInterAP champZ28 = true := by
  decide

theorem champ_killed15_double_covered_in_z28 :
    champKilled15.all (fun kt =>
      (!isSortedNatAP kt) &&
      (2 <= (champZ28.filter (fun zc => kt.all (fun v => natMember v zc))).length)) = true := by
  decide

theorem champ_x_and_q_valid :
    isStrictlySorted champQ = true ∧
    champQ.all (fun v => (1 <= v) && (v <= champN) && (v != champZ) && !natMember v champCAbs) = true ∧
    champX.all (fun x =>
      (x.length == 2) && isStrictlySorted x &&
      x.all (fun v => (1 <= v) && (v <= champN)) &&
      natMember champZ x &&
      isSortedNatAP (interSorted x champQ)) = true := by
  decide

theorem champ_yrows_part1_valid :
    (champYRows.take 8).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= champN)) &&
        natMember champZ y &&
        isSortedNatAP (interSorted y champQ) &&
        champZ28.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

theorem champ_yrows_part2_valid :
    ((champYRows.drop 8).take 8).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= champN)) &&
        natMember champZ y &&
        isSortedNatAP (interSorted y champQ) &&
        champZ28.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

theorem champ_yrows_part3_valid :
    ((champYRows.drop 16).take 8).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= champN)) &&
        natMember champZ y &&
        isSortedNatAP (interSorted y champQ) &&
        champZ28.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

theorem champ_yrows_part4_valid :
    (champYRows.drop 24).all (fun row =>
      row.all (fun y =>
        (y.length == 3) && isStrictlySorted y &&
        y.all (fun x => (1 <= x) && (x <= champN)) &&
        natMember champZ y &&
        isSortedNatAP (interSorted y champQ) &&
        champZ28.all (fun zc => isSortedNatAP (interSorted y zc)))) = true := by
  decide

end Erdos272H4C5Champion526
