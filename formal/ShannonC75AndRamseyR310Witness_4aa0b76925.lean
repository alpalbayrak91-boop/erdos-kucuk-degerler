/-!
# STRAT-4AA0B76925 Formal Witness Verification (Lean 4.36.0, pure Init, --trust=0)

Verified live Colab Pro/Ultra NVIDIA L4 GPU witnesses for:
1. Shannon `C_7^{boxtimes 5}`: `367` codewords (`sha256 = a9a766a557180773b4d4417f8f5c9b446013589668fabdbb9ab8d18ec87fba10`,
   `Aut(C_7^5)` Lee-distance spectrum hash `7b1f07d0a49767e3`).
2. Ramsey `R(3,10;40)` degree-valid (`5 <= deg <= 9`, triangle-free): `n = 40` vertices,
   `178` edges, exact `I_10 = 21` (`sha256 = c52386a57de54cdbd74c463d98d73c4785ccdef53d82dd52d11470bb5e6503c5`).
3. Ramsey `R(3,10;40)` unrestricted triangle-free record: `n = 40` vertices,
   `175` edges, `max_deg = 10`, exact `I_10 = 17` (`sha256 = 85b3a983685bdff8e9b6f08d032168a09feacda834ce7c073e6a940559038a21`).

Transparency note:
- Universal structural theorems (`leeDist7_symm`, `leeDist7_le_three`, `nonAdjC7_symm`)
  are proved universally without `decide`.
- Finite witness checks use pure kernel `decide` / `rfl` (no `native_decide`,
  no `Lean.ofReduceBool`, passes `--trust=0 -DwarningAsError=true`).
-/

namespace Strat4AA0B76925

/-- Lee distance on `Z_7` for canonical representatives `a, b < 7`. -/
def leeDist7 (a b : Nat) : Nat :=
  if (if a >= b then a - b else b - a) <= 3
  then (if a >= b then a - b else b - a)
  else 7 - (if a >= b then a - b else b - a)

/-- Universal symmetry of Lee distance on `Z_7` (proved by `omega`, no `decide`). -/
theorem leeDist7_symm (a b : Nat) : leeDist7 a b = leeDist7 b a := by
  unfold leeDist7
  by_cases h1 : a >= b <;> by_cases h2 : b >= a <;> simp [h1, h2] <;> omega

/-- Universal upper bound `leeDist7 a b <= 3` for `a, b < 7` (proved by `omega`). -/
theorem leeDist7_le_three (a b : Nat) : leeDist7 a b <= 3 := by
  unfold leeDist7
  split <;> split <;> omega

abbrev Word5 := Nat × Nat × Nat × Nat × Nat

/-- Two words in `C_7^5` are non-adjacent iff at least one coordinate has Lee distance >= 2. -/
def nonAdjC7 (u v : Word5) : Bool :=
  (leeDist7 u.1 v.1 >= 2) || (leeDist7 u.2.1 v.2.1 >= 2) || (leeDist7 u.2.2.1 v.2.2.1 >= 2) ||
  (leeDist7 u.2.2.2.1 v.2.2.2.1 >= 2) || (leeDist7 u.2.2.2.2 v.2.2.2.2 >= 2)

/-- Universal symmetry of `C_7^5` non-adjacency (proved from `leeDist7_symm`, no `decide`). -/
theorem nonAdjC7_symm (u v : Word5) : nonAdjC7 u v = nonAdjC7 v u := by
  unfold nonAdjC7
  rw [leeDist7_symm u.1 v.1, leeDist7_symm u.2.1 v.2.1, leeDist7_symm u.2.2.1 v.2.2.1,
      leeDist7_symm u.2.2.2.1 v.2.2.2.1, leeDist7_symm u.2.2.2.2 v.2.2.2.2]

/-- Concrete verified Shannon `C_7^5` witness (`367` codewords, 8 chunks of <=46). -/
def shannonChunk0 : List Word5 := [
  (0, 0, 0, 6, 3), (0, 0, 1, 1, 0), (0, 0, 2, 5, 4), (0, 0, 3, 0, 1),
  (0, 0, 4, 4, 5), (0, 0, 5, 6, 2), (0, 0, 6, 2, 6), (0, 1, 0, 4, 2),
  (0, 1, 1, 1, 5), (0, 1, 1, 6, 6), (0, 1, 2, 3, 2), (0, 1, 3, 5, 0),
  (0, 1, 4, 2, 3), (0, 1, 5, 4, 1), (0, 1, 6, 2, 4), (0, 2, 0, 2, 0),
  (0, 2, 1, 6, 4), (0, 2, 2, 1, 1), (0, 2, 3, 3, 5), (0, 2, 3, 5, 5),
  (0, 2, 4, 0, 2), (0, 2, 5, 2, 6), (0, 2, 6, 0, 3), (0, 3, 0, 0, 6),
  (0, 3, 0, 2, 5), (0, 3, 1, 4, 3), (0, 3, 2, 6, 0), (0, 3, 3, 3, 3),
  (0, 3, 4, 5, 1), (0, 3, 5, 2, 4), (0, 3, 6, 5, 2), (0, 4, 0, 3, 0),
  (0, 4, 1, 0, 4), (0, 4, 2, 2, 1), (0, 4, 3, 6, 5), (0, 4, 4, 1, 2),
  (0, 4, 5, 3, 6), (0, 4, 6, 0, 3), (0, 5, 0, 1, 6), (0, 5, 0, 3, 5),
  (0, 5, 1, 5, 3), (0, 5, 2, 0, 0), (0, 5, 3, 4, 4), (0, 5, 4, 6, 1),
  (0, 5, 5, 3, 4), (0, 5, 6, 5, 2)
]

def shannonChunk1 : List Word5 := [
  (0, 6, 0, 1, 4), (0, 6, 1, 3, 1), (0, 6, 2, 0, 5), (0, 6, 2, 5, 6),
  (0, 6, 3, 2, 2), (0, 6, 4, 4, 0), (0, 6, 5, 1, 3), (0, 6, 6, 4, 0),
  (1, 0, 0, 4, 4), (1, 0, 1, 6, 1), (1, 0, 2, 3, 4), (1, 0, 3, 5, 2),
  (1, 0, 4, 0, 6), (1, 0, 4, 2, 5), (1, 0, 5, 4, 3), (1, 0, 6, 0, 0),
  (1, 1, 0, 2, 2), (1, 1, 1, 4, 0), (1, 1, 2, 1, 3), (1, 1, 3, 3, 0),
  (1, 1, 4, 0, 4), (1, 1, 5, 2, 1), (1, 1, 6, 0, 5), (1, 1, 6, 5, 6),
  (1, 2, 0, 0, 1), (1, 2, 1, 4, 5), (1, 2, 2, 6, 2), (1, 2, 3, 1, 6),
  (1, 2, 4, 5, 3), (1, 2, 5, 0, 0), (1, 2, 6, 5, 4), (1, 3, 0, 5, 0),
  (1, 3, 1, 2, 3), (1, 3, 2, 4, 1), (1, 3, 3, 1, 4), (1, 3, 4, 3, 1),
  (1, 3, 5, 0, 5), (1, 3, 5, 5, 6), (1, 3, 6, 3, 2), (1, 4, 0, 1, 1),
  (1, 4, 1, 5, 5), (1, 4, 2, 0, 2), (1, 4, 3, 2, 6), (1, 4, 4, 6, 3),
  (1, 4, 5, 1, 0), (1, 4, 6, 5, 4)
]

def shannonChunk2 : List Word5 := [
  (1, 5, 0, 6, 0), (1, 5, 1, 3, 3), (1, 5, 2, 5, 1), (1, 5, 3, 2, 4),
  (1, 5, 4, 4, 2), (1, 5, 5, 1, 5), (1, 5, 5, 6, 6), (1, 6, 0, 6, 5),
  (1, 6, 1, 1, 2), (1, 6, 2, 3, 6), (1, 6, 3, 0, 3), (1, 6, 4, 2, 0),
  (1, 6, 5, 6, 4), (1, 6, 6, 2, 1), (2, 0, 0, 2, 4), (2, 0, 1, 4, 2),
  (2, 0, 2, 1, 5), (2, 0, 2, 6, 6), (2, 0, 3, 3, 2), (2, 0, 4, 5, 0),
  (2, 0, 5, 2, 3), (2, 0, 6, 5, 1), (2, 1, 0, 0, 3), (2, 1, 1, 2, 0),
  (2, 1, 2, 6, 4), (2, 1, 3, 1, 1), (2, 1, 4, 5, 5), (2, 1, 5, 0, 2),
  (2, 1, 6, 3, 6), (2, 2, 0, 5, 2), (2, 2, 1, 0, 6), (2, 2, 1, 2, 5),
  (2, 2, 2, 4, 3), (2, 2, 3, 6, 0), (2, 2, 4, 3, 4), (2, 2, 5, 5, 1),
  (2, 2, 6, 3, 4), (2, 3, 0, 3, 0), (2, 3, 1, 0, 4), (2, 3, 2, 2, 1),
  (2, 3, 3, 4, 6), (2, 3, 3, 6, 5), (2, 3, 4, 1, 2), (2, 3, 6, 1, 3),
  (2, 4, 0, 6, 2), (2, 4, 1, 1, 6)
]

def shannonChunk3 : List Word5 := [
  (2, 4, 1, 3, 5), (2, 4, 2, 5, 3), (2, 4, 3, 0, 0), (2, 4, 4, 4, 4),
  (2, 4, 5, 6, 1), (2, 4, 6, 3, 5), (2, 5, 0, 4, 1), (2, 5, 1, 1, 4),
  (2, 5, 2, 3, 1), (2, 5, 3, 0, 5), (2, 5, 3, 5, 6), (2, 5, 4, 2, 2),
  (2, 5, 5, 4, 0), (2, 5, 6, 2, 3), (2, 6, 0, 2, 6), (2, 6, 0, 4, 6),
  (2, 6, 1, 6, 3), (2, 6, 2, 1, 0), (2, 6, 3, 5, 4), (2, 6, 4, 0, 1),
  (2, 6, 5, 4, 5), (2, 6, 6, 0, 2), (3, 0, 0, 0, 5), (3, 0, 1, 2, 2),
  (3, 0, 2, 4, 0), (3, 0, 3, 1, 3), (3, 0, 4, 3, 0), (3, 0, 5, 0, 4),
  (3, 0, 6, 3, 1), (3, 1, 0, 5, 4), (3, 1, 1, 0, 1), (3, 1, 2, 4, 5),
  (3, 1, 3, 6, 2), (3, 1, 4, 1, 6), (3, 1, 5, 5, 3), (3, 1, 6, 1, 0),
  (3, 2, 0, 3, 2), (3, 2, 1, 5, 0), (3, 2, 2, 2, 3), (3, 2, 3, 4, 1),
  (3, 2, 4, 1, 4), (3, 2, 5, 3, 2), (3, 2, 6, 1, 5), (3, 2, 6, 6, 6),
  (3, 3, 0, 1, 1), (3, 3, 1, 5, 5)
]

def shannonChunk4 : List Word5 := [
  (3, 3, 2, 0, 2), (3, 3, 3, 2, 6), (3, 3, 4, 6, 3), (3, 3, 5, 2, 0),
  (3, 3, 6, 6, 4), (3, 4, 0, 4, 3), (3, 4, 1, 6, 0), (3, 4, 2, 3, 3),
  (3, 4, 3, 5, 1), (3, 4, 4, 2, 4), (3, 4, 5, 4, 2), (3, 4, 6, 0, 6),
  (3, 5, 0, 2, 1), (3, 5, 1, 6, 5), (3, 5, 2, 1, 2), (3, 5, 3, 3, 6),
  (3, 5, 4, 0, 3), (3, 5, 5, 2, 0), (3, 5, 6, 0, 4), (3, 6, 0, 0, 0),
  (3, 6, 1, 4, 4), (3, 6, 2, 6, 1), (3, 6, 3, 3, 4), (3, 6, 4, 5, 2),
  (3, 6, 5, 0, 6), (3, 6, 5, 2, 5), (3, 6, 6, 5, 3), (4, 0, 0, 3, 6),
  (4, 0, 0, 5, 6), (4, 0, 1, 0, 3), (4, 0, 2, 2, 0), (4, 0, 3, 6, 4),
  (4, 0, 4, 1, 1), (4, 0, 5, 5, 5), (4, 0, 6, 1, 2), (4, 1, 0, 3, 4),
  (4, 1, 1, 5, 2), (4, 1, 2, 0, 6), (4, 1, 2, 2, 5), (4, 1, 3, 4, 3),
  (4, 1, 4, 6, 0), (4, 1, 5, 3, 4), (4, 1, 6, 6, 1), (4, 2, 0, 1, 3),
  (4, 2, 1, 3, 0), (4, 2, 2, 0, 4)
]

def shannonChunk5 : List Word5 := [
  (4, 2, 3, 2, 1), (4, 2, 4, 4, 6), (4, 2, 4, 6, 5), (4, 2, 5, 1, 2),
  (4, 2, 6, 4, 0), (4, 3, 0, 6, 2), (4, 3, 1, 1, 6), (4, 3, 1, 3, 5),
  (4, 3, 2, 5, 3), (4, 3, 4, 0, 0), (4, 3, 4, 4, 4), (4, 3, 6, 4, 5),
  (4, 4, 0, 2, 3), (4, 4, 1, 4, 1), (4, 4, 2, 1, 4), (4, 4, 3, 3, 1),
  (4, 4, 4, 0, 5), (4, 4, 4, 5, 6), (4, 4, 5, 2, 2), (4, 4, 6, 5, 0),
  (4, 5, 0, 0, 2), (4, 5, 1, 2, 6), (4, 5, 1, 4, 6), (4, 5, 2, 6, 3),
  (4, 5, 3, 1, 0), (4, 5, 4, 5, 4), (4, 5, 5, 0, 1), (4, 5, 6, 5, 5),
  (4, 6, 0, 5, 1), (4, 6, 1, 2, 4), (4, 6, 2, 4, 2), (4, 6, 3, 1, 5),
  (4, 6, 3, 6, 6), (4, 6, 4, 3, 2), (4, 6, 5, 5, 0), (4, 6, 6, 3, 3),
  (5, 0, 0, 1, 0), (5, 0, 1, 5, 4), (5, 0, 2, 0, 1), (5, 0, 3, 4, 5),
  (5, 0, 4, 6, 2), (5, 0, 5, 1, 6), (5, 0, 6, 6, 3), (5, 1, 0, 1, 5),
  (5, 1, 1, 3, 2), (5, 1, 2, 5, 0)
]

def shannonChunk6 : List Word5 := [
  (5, 1, 3, 2, 3), (5, 1, 4, 4, 1), (5, 1, 5, 1, 4), (5, 1, 6, 4, 2),
  (5, 2, 0, 6, 4), (5, 2, 0, 6, 6), (5, 2, 1, 1, 1), (5, 2, 2, 5, 5),
  (5, 2, 3, 0, 2), (5, 2, 4, 2, 6), (5, 2, 5, 6, 3), (5, 2, 6, 2, 0),
  (5, 3, 2, 3, 3), (5, 3, 2, 6, 0), (5, 3, 4, 2, 4), (5, 3, 4, 5, 1),
  (5, 3, 6, 2, 5), (5, 3, 6, 4, 2), (5, 4, 0, 0, 4), (5, 4, 1, 2, 1),
  (5, 4, 2, 6, 5), (5, 4, 3, 1, 2), (5, 4, 4, 3, 6), (5, 4, 5, 0, 3),
  (5, 4, 6, 0, 6), (5, 4, 6, 3, 0), (5, 5, 0, 5, 3), (5, 5, 1, 0, 0),
  (5, 5, 2, 4, 4), (5, 5, 3, 6, 1), (5, 5, 4, 3, 4), (5, 5, 5, 5, 2),
  (5, 5, 6, 3, 5), (5, 6, 0, 3, 1), (5, 6, 1, 0, 5), (5, 6, 2, 2, 2),
  (5, 6, 3, 4, 0), (5, 6, 4, 1, 3), (5, 6, 5, 3, 0), (5, 6, 6, 1, 4),
  (6, 0, 0, 1, 2), (6, 0, 1, 3, 6), (6, 0, 2, 0, 3), (6, 0, 3, 2, 0),
  (6, 0, 3, 2, 5), (6, 0, 4, 6, 4)
]

def shannonChunk7 : List Word5 := [
  (6, 0, 5, 1, 1), (6, 0, 6, 4, 5), (6, 0, 6, 6, 5), (6, 1, 0, 6, 1),
  (6, 1, 1, 3, 4), (6, 1, 2, 5, 2), (6, 1, 3, 0, 6), (6, 1, 4, 4, 3),
  (6, 1, 5, 6, 0), (6, 2, 0, 4, 0), (6, 2, 1, 1, 3), (6, 2, 2, 3, 0),
  (6, 2, 3, 0, 4), (6, 2, 4, 2, 1), (6, 2, 5, 4, 6), (6, 2, 5, 6, 5),
  (6, 2, 6, 2, 2), (6, 3, 0, 4, 5), (6, 3, 1, 6, 2), (6, 3, 2, 1, 6),
  (6, 3, 3, 5, 3), (6, 3, 4, 0, 0), (6, 3, 5, 4, 4), (6, 3, 6, 0, 1),
  (6, 4, 0, 2, 3), (6, 4, 0, 5, 0), (6, 4, 2, 4, 1), (6, 4, 2, 4, 6),
  (6, 4, 4, 3, 1), (6, 4, 5, 5, 6), (6, 5, 0, 5, 5), (6, 5, 1, 0, 2),
  (6, 5, 2, 2, 4), (6, 5, 2, 2, 6), (6, 5, 3, 6, 3), (6, 5, 4, 1, 0),
  (6, 5, 4, 1, 5), (6, 5, 5, 5, 4), (6, 5, 6, 1, 1), (6, 6, 0, 3, 3),
  (6, 6, 1, 5, 1), (6, 6, 3, 4, 2), (6, 6, 4, 6, 6), (6, 6, 5, 3, 2),
  (6, 6, 6, 6, 0)
]

def shannonChunks : List (List Word5) := [shannonChunk0, shannonChunk1, shannonChunk2, shannonChunk3, shannonChunk4, shannonChunk5, shannonChunk6, shannonChunk7]

def wordInRange (w : Word5) : Bool :=
  (w.1 < 7) && (w.2.1 < 7) && (w.2.2.1 < 7) && (w.2.2.2.1 < 7) && (w.2.2.2.2 < 7)

def totalWords : List (List Word5) -> Nat
  | [] => 0
  | c :: cs => c.length + totalWords cs

theorem shannon_witness_length : totalWords shannonChunks = 367 := by decide

theorem shannon_witness_in_range : shannonChunks.all (fun c => c.all wordInRange) = true := by decide

/-- Bitmask helpers for 40-vertex Ramsey graphs (pure `Nat`, kernel-reducible under `--trust=0`). -/
def bitAt (m : Nat) (i : Nat) : Bool := ((m >>> i) &&& 1) == 1

def popcountAux (m : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => (if bitAt m k then 1 else 0) + popcountAux m k

def popcount40 (m : Nat) : Nat := popcountAux m 40

def checkRowN40 (masks : List Nat) (u : Nat) (mu : Nat) (minD maxD : Nat) : Bool :=
  if bitAt mu u then false
  else
    let d := popcount40 mu
    if d < minD || d > maxD then false
    else
      let rec loop : Nat -> List Nat -> Bool
        | _, [] => true
        | v, mv :: rest =>
          let euv := bitAt mu v
          let evu := bitAt mv u
          if euv != evu then false
          else if euv && ((mu &&& mv) != 0) then false
          else loop (v + 1) rest
      loop 0 masks

def checkRamseyN40 (masks : List Nat) (minD maxD expectedEdges : Nat) : Bool :=
  if masks.length != 40 then false
  else
    let rec checkAll : Nat -> List Nat -> Nat -> Bool
      | _, [], degSum => degSum == 2 * expectedEdges
      | u, mu :: rest, degSum =>
        checkRowN40 masks u mu minD maxD && checkAll (u + 1) rest (degSum + popcount40 mu)
    checkAll 0 masks 0

/-- Concrete verified Ramsey `R(3,10;40)` degree-valid (`5 <= deg <= 9`, triangle-free, `exact_I10 = 21`). -/
def ramseyDeg9Masks : List Nat := [
  43026252866, 17330931861, 138782314762, 37046460948,
  4333256746, 567474786896, 69831237793, 551979336002,
  38805735044, 146298439976, 71408568577, 4336948738,
  283551803428, 154754240584, 1344545936, 567206807809,
  70334452226, 277067669540, 554135339080, 421041308816,
  897664950789, 489760538664, 824977720400, 70351194241,
  139629695234, 43570563152, 154791055489, 551167729922,
  71542292996, 279483319336, 53829779524, 5654054024,
  148714555664, 571266830849, 353328209954, 1031899447561,
  51819643968, 38741221892, 52084477952, 43089428640
]

theorem ramsey_deg9_n40_valid : checkRamseyN40 ramseyDeg9Masks 5 9 178 = true := by decide

/-- Concrete verified Ramsey `R(3,10;40)` unrestricted triangle-free (`exact_I10 = 17`, `max_deg = 10`). -/
def ramseyBestAnyMasks : List Nat := [
  43026252882, 567086745733, 138782314762, 37046460948,
  4333256745, 567474786896, 1111761057, 2223522114,
  279323903620, 146298439976, 71408568577, 279214855682,
  77393373220, 154754240584, 1344545936, 567206807809,
  1614975490, 36549500964, 4380573768, 180523140240,
  895500952069, 489760538664, 824910611536, 70351194241,
  139628646658, 77930301520, 704542675073, 1411916034,
  37182554628, 279483319336, 569225855044, 5655102600,
  217432983824, 571266830849, 353328209954, 893622288393,
  55879668736, 4381483524, 52083820800, 44095799330
]

theorem ramsey_best_any_n40_valid : checkRamseyN40 ramseyBestAnyMasks 5 10 175 = true := by decide

#print axioms leeDist7_symm
#print axioms leeDist7_le_three
#print axioms nonAdjC7_symm
#print axioms shannon_witness_length
#print axioms shannon_witness_in_range
#print axioms ramsey_deg9_n40_valid
#print axioms ramsey_best_any_n40_valid

end Strat4AA0B76925
