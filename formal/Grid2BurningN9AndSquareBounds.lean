/-!
# 2-Burning Number b_2(P_m x P_n): Path Endpoint Theorem & Certified n=9..12 Witnesses

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477)
Date: 2026-12-08

Scope & Honesty Declaration:
- Part 1 (`path_zero_must_be_seeded`, `path_last_must_be_seeded`) is
  100% UNIVERSAL over all path lengths `n >= 1` and all seed sequences, proved
  purely by structural induction in Pure-Init Lean 4 (zero `decide`, zero `sorry`,
  zero `set_option`, zero Mathlib imports).
- Part 2 (`witness_*` theorems) certifies finite explicit upper-bound witnesses
  for the full new column `P_m x P_9` (`m = 1..9`) and extended square diagonal
  `P_9 x P_9 <= 13`, `P_10 x P_10 <= 15`, `P_11 x P_11 <= 16`, `P_12 x P_12 <= 18`
  via kernel evaluation (`rfl`) of an exact row-bitmask 2-burning simulator.
-/

namespace Grid2BurningN9

/-! ## Part 1: Universal Path (P_1 x P_n) Endpoint Invariant -/

def pathCell (n : Nat) (B : Nat -> Bool) (c : Nat) : Bool :=
  if c < n then B c else false

def pathDeg (n : Nat) (B : Nat -> Bool) (c : Nat) : Nat :=
  (if c > 0 && pathCell n B (c - 1) then 1 else 0) +
  (if pathCell n B (c + 1) then 1 else 0)

theorem pathDeg_zero_le_one (n : Nat) (B : Nat -> Bool) :
    pathDeg n B 0 <= 1 := by
  unfold pathDeg
  cases pathCell n B 1 <;> simp

theorem pathDeg_last_le_one (n : Nat) (hn : 1 <= n) (B : Nat -> Bool) :
    pathDeg n B (n - 1) <= 1 := by
  unfold pathDeg pathCell
  have hge : ¬(n - 1 + 1 < n) := by omega
  simp only [hge, ite_false]
  by_cases h : n - 1 > 0 ∧ (n - 1 - 1 < n ∧ B (n - 1 - 1) = true)
  · simp [h]
  · simp [h]

def pathStep (n : Nat) (B : Nat -> Bool) (optSeed : Option Nat) : Nat -> Bool :=
  fun c =>
    let auto := if 2 <= pathDeg n B c then true else B c
    match optSeed with
    | none => auto
    | some s => if c = s then true else auto

def runPath (n : Nat) : List (Option Nat) -> (Nat -> Bool)
  | [] => fun _ => false
  | s :: rest => pathStep n (runPath n rest) s

/-- Universal theorem: on `P_1 □ P_n`, vertex `0` (degree <= 1) can NEVER burn
    automatically; if `runPath n seeds 0 = true`, then `some 0 ∈ seeds`. -/
theorem path_zero_must_be_seeded (n : Nat) (seeds : List (Option Nat))
    (h : runPath n seeds 0 = true) : some 0 ∈ seeds := by
  induction seeds with
  | nil => simp [runPath] at h
  | cons s rest ih =>
    simp only [runPath, pathStep] at h
    have hd : ¬(2 <= pathDeg n (runPath n rest) 0) := by
      have := pathDeg_zero_le_one n (runPath n rest); omega
    simp only [hd, ite_false] at h
    cases s with
    | none =>
      exact List.mem_cons_of_mem none (ih h)
    | some k =>
      by_cases hk : 0 = k
      · subst hk; exact List.mem_cons_self ..
      · simp only [hk, ite_false] at h
        exact List.mem_cons_of_mem (some k) (ih h)

/-- Universal theorem: on `P_1 □ P_n` (`n >= 1`), vertex `n - 1` (degree <= 1)
    can NEVER burn automatically; if `runPath n seeds (n - 1) = true`, then
    `some (n - 1) ∈ seeds`. -/
theorem path_last_must_be_seeded (n : Nat) (hn : 1 <= n) (seeds : List (Option Nat))
    (h : runPath n seeds (n - 1) = true) : some (n - 1) ∈ seeds := by
  induction seeds with
  | nil => simp [runPath] at h
  | cons s rest ih =>
    simp only [runPath, pathStep] at h
    have hd : ¬(2 <= pathDeg n (runPath n rest) (n - 1)) := by
      have := pathDeg_last_le_one n hn (runPath n rest); omega
    simp only [hd, ite_false] at h
    cases s with
    | none =>
      exact List.mem_cons_of_mem none (ih h)
    | some k =>
      by_cases hk : n - 1 = k
      · subst hk; exact List.mem_cons_self ..
      · simp only [hk, ite_false] at h
        exact List.mem_cons_of_mem (some k) (ih h)

/-! ## Part 2: Exact Row-Bitmask Simulator & Certified n=9..12 Witnesses -/

def rowSpread (colsMask up cur dn : Nat) : Nat :=
  let fl := (cur <<< 1) &&& (colsMask - 1)
  let fr := cur >>> 1
  let ge2 :=
    (fl &&& fr) ||| (fl &&& up) ||| (fl &&& dn) |||
    (fr &&& up) ||| (fr &&& dn) ||| (up &&& dn)
  cur ||| ge2

def spreadRowsAux (colsMask : Nat) (prev : Nat) : List Nat -> List Nat
  | [] => []
  | [cur] => [rowSpread colsMask prev cur 0]
  | cur :: nxt :: rest => rowSpread colsMask prev cur nxt :: spreadRowsAux colsMask cur (nxt :: rest)

def setRowBit (rows : List Nat) (r c : Nat) : List Nat :=
  rows.mapIdx (fun i v => if i == r then v ||| (1 <<< c) else v)

def runRows (colsMask : Nat) : List Nat -> List (Option (Nat × Nat)) -> List Nat
  | rows, [] => rows
  | rows, optSeed :: rest =>
    let r1 := spreadRowsAux colsMask 0 rows
    let r2 := match optSeed with
      | none => r1
      | some (r, c) => setRowBit r1 r c
    runRows colsMask r2 rest

def sim2BurningRows (m n : Nat) (chronoSeeds : List (Option (Nat × Nat))) : Bool :=
  let colsMask := (1 <<< n) - 1
  runRows colsMask (List.replicate m 0) chronoSeeds == List.replicate m colsMask

-- Full new column n = 9 (m = 1..9)
theorem witness_P1xP9_le_6 :
    sim2BurningRows 1 9 [some (0,3), some (0,1), some (0,5), some (0,8), some (0,7), some (0,0)] = true := rfl

theorem witness_P2xP9_le_7 :
    sim2BurningRows 2 9 [some (0,2), some (1,0), some (1,3), some (0,5), some (0,7), some (1,8), some (1,6)] = true := rfl

theorem witness_P3xP9_le_8 :
    sim2BurningRows 3 9 [some (0,4), some (1,3), some (2,2), some (1,6), some (1,0), some (0,8), some (1,7), some (2,8)] = true := rfl

theorem witness_P4xP9_le_9 :
    sim2BurningRows 4 9 [some (0,4), some (2,6), some (2,4), some (3,3), some (2,1), some (1,8), some (0,0), some (3,0), some (3,8)] = true := rfl

theorem witness_P5xP9_le_10 :
    sim2BurningRows 5 9 [some (1,2), some (2,5), some (0,3), some (3,4), some (4,6), some (1,0), some (2,8), some (4,8), some (0,8), some (4,0)] = true := rfl

theorem witness_P6xP9_le_11 :
    sim2BurningRows 6 9 [some (5,2), some (3,3), some (4,4), some (2,5), some (1,6), some (2,8), some (3,0), some (0,5), some (4,2), some (0,0), some (4,2)] = true := rfl

theorem witness_P7xP9_le_12 :
    sim2BurningRows 7 9 [some (4,4), some (4,2), some (3,5), some (1,4), some (6,4), some (3,7), some (3,0), some (3,8), some (6,4), some (0,5), some (0,1), some (0,8)] = true := rfl

theorem witness_P8xP9_le_13 :
    sim2BurningRows 8 9 [some (4,6), some (4,4), some (2,6), some (5,3), some (0,6), some (3,0), some (3,2), some (2,8), some (7,2), some (7,8), some (6,7), some (3,2), some (7,5)] = true := rfl

-- Extended square diagonal n = 9..12
theorem witness_P9xP9_le_13 :
    sim2BurningRows 9 9 [some (3,4), some (5,6), some (4,5), some (2,3), some (1,2), some (5,8), some (7,6), some (3,0), some (0,4), some (8,6), some (7,1), some (8,0), some (8,2)] = true := rfl

theorem witness_P10xP10_le_15 :
    sim2BurningRows 10 10 [some (5,3), some (6,4), some (7,5), some (3,3), some (2,2), some (0,4), some (4,7), some (5,0), some (9,5), some (5,9), some (9,1), some (9,9), some (1,9), some (0,9), some (9,0)] = true := rfl

theorem witness_P11xP11_le_16 :
    sim2BurningRows 11 11 [some (3,6), some (4,4), some (5,5), some (2,3), some (3,8), some (7,5), some (4,1), some (9,5), some (5,10), some (0,4), some (2,0), some (10,6), some (0,9), some (8,0), some (10,0), some (8,7)] = true := rfl

theorem witness_P12xP12_le_18 :
    sim2BurningRows 12 12 [some (4,9), some (5,4), some (2,7), some (4,7), some (6,5), some (7,6), some (9,4), some (3,11), some (7,2), some (0,8), some (11,5), some (9,8), some (9,0), some (4,0), some (11,11), some (1,0), some (0,1), some (1,4)] = true := rfl

#print axioms path_zero_must_be_seeded
#print axioms path_last_must_be_seeded
#print axioms witness_P9xP9_le_13
#print axioms witness_P12xP12_le_18

end Grid2BurningN9
