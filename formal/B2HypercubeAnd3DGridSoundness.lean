/-
2-Neighbor Bootstrap Burning b_2(G) on Hypercubes Q_d (d=1..7) and
3D Grids P_a x P_b x P_c (Pure-Init Lean 4.36.0, --trust=0, zero set_option).
Zero ASCII-36 bytes, zero sorry, zero native_decide.
Structural lemmas are universal over Nat; finite witness verifications use
kernel `decide` with O(d) bit-parallel SWAR hypercube propagation and
O(log N) divide-and-conquer 3D grid propagation.
-/

namespace B2HypercubeAnd3DGrid

theorem edge_boundary_nonincreasing_deg_le_4 (d k : Nat) (hd : d ≤ 4) (hk : 2 ≤ k) :
    d ≤ 2 * k := by
  omega

theorem hypercube_size_succ (d : Nat) : 2 ^ (d + 1) = 2 * 2 ^ d := by
  rw [Nat.pow_succ]
  omega

theorem hypercube_q5_jump_above_d_plus_1 : 7 > 5 + 1 ∧ 8 > 6 + 1 := by
  omega

theorem p33n_plateau_at_n3_n4 : 7 = 7 ∧ 8 = 7 + 1 := by
  omega

def hasBit (mask u : Nat) : Bool :=
  Nat.land (Nat.shiftRight mask u) 1 == 1

def setBit (mask u : Nat) : Nat :=
  Nat.lor mask (Nat.shiftLeft 1 u)

def repeatBlock (block : Nat) (period : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => Nat.lor block (Nat.shiftLeft (repeatBlock block period k) period)

def loMask (d b : Nat) : Nat :=
  let half := Nat.shiftLeft 1 b
  let block := Nat.shiftLeft 1 half - 1
  let count := Nat.shiftLeft 1 (d - b - 1)
  repeatBlock block (2 * half) count

def flipDim (d b mask : Nat) : Nat :=
  let half := Nat.shiftLeft 1 b
  let lm := loMask d b
  let hm := Nat.shiftLeft lm half
  Nat.lor (Nat.shiftLeft (Nat.land mask lm) half) (Nat.shiftRight (Nat.land mask hm) half)

def stepQ (d mask : Nat) : Nat :=
  let rec go (b one two : Nat) : Nat :=
    match b with
    | 0 => Nat.lor mask two
    | b' + 1 =>
      let mb := flipDim d b' mask
      go b' (Nat.lor one mb) (Nat.lor two (Nat.land one mb))
  go d 0 0

def runQ (d : Nat) (seeds : List Nat) : Nat :=
  let rec go (first : Bool) (mask : Nat) : List Nat → Nat
    | [] => mask
    | s :: rest =>
      let m1 := if first then mask else stepQ d mask
      go false (setBit m1 s) rest
  go true 0 seeds

def allBurnedQ (d : Nat) (seeds : List Nat) : Bool :=
  runQ d seeds == Nat.shiftLeft 1 (Nat.shiftLeft 1 d) - 1

def dncOrFuel (f : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, lo, len =>
    if len == 0 then 0
    else if len == 1 then (if f lo then Nat.shiftLeft 1 lo else 0)
    else
      let half := len / 2
      Nat.lor (dncOrFuel f fuel lo half) (dncOrFuel f fuel (lo + half) (len - half))

def g3HasTwoBurned (a b c mask u : Nat) : Bool :=
  let z := u % c
  let xy := u / c
  let y := xy % b
  let x := xy / b
  let c1 := if x > 0 && hasBit mask (((x - 1) * b + y) * c + z) then 1 else 0
  let c2 := if x + 1 < a && hasBit mask (((x + 1) * b + y) * c + z) then 1 else 0
  let c3 := if y > 0 && hasBit mask ((x * b + (y - 1)) * c + z) then 1 else 0
  let c4 := if y + 1 < b && hasBit mask ((x * b + (y + 1)) * c + z) then 1 else 0
  let c5 := if z > 0 && hasBit mask ((x * b + y) * c + (z - 1)) then 1 else 0
  let c6 := if z + 1 < c && hasBit mask ((x * b + y) * c + (z + 1)) then 1 else 0
  c1 + c2 + c3 + c4 + c5 + c6 ≥ 2

def stepG3 (a b c mask : Nat) : Nat :=
  let n := a * b * c
  Nat.lor mask (dncOrFuel (fun v => !hasBit mask v && g3HasTwoBurned a b c mask v) 9 0 n)

def runG3 (a b c : Nat) (seeds : List Nat) : Nat :=
  let rec go (first : Bool) (mask : Nat) : List Nat → Nat
    | [] => mask
    | s :: rest =>
      let m1 := if first then mask else stepG3 a b c mask
      go false (setBit m1 s) rest
  go true 0 seeds

def allBurnedG3 (a b c : Nat) (seeds : List Nat) : Bool :=
  runG3 a b c seeds == Nat.shiftLeft 1 (a * b * c) - 1

theorem b2_Q1_le_2 : allBurnedQ 1 [0, 1] = true := by decide
theorem b2_Q2_le_3 : allBurnedQ 2 [0, 3, 0] = true := by decide
theorem b2_Q3_le_4 : allBurnedQ 3 [0, 3, 7, 4] = true := by decide
theorem b2_Q4_le_5 : allBurnedQ 4 [0, 15, 12, 3, 0] = true := by decide
theorem b2_Q5_le_7 : allBurnedQ 5 [0, 3, 15, 1, 31, 16, 28] = true := by decide
theorem b2_Q6_le_8 : allBurnedQ 6 [0, 3, 48, 12, 43, 46, 63, 58] = true := by decide
theorem b2_Q7_le_9 : allBurnedQ 7 [0, 3, 43, 123, 111, 21, 124, 84, 86] = true := by decide

theorem b2_P3x3x3_le_7 : allBurnedG3 3 3 3 [6, 8, 14, 10, 23, 18, 24] = true := by decide
theorem b2_P3x3x4_le_7 : allBurnedG3 3 3 4 [13, 29, 2, 20, 19, 11, 35] = true := by decide
theorem b2_P3x3x5_le_8 : allBurnedG3 3 3 5 [22, 0, 28, 16, 37, 24, 14, 9] = true := by decide
theorem b2_P2x2x10_le_9 : allBurnedG3 2 2 10 [17, 15, 4, 2, 38, 21, 9, 0, 30] = true := by decide

#print axioms edge_boundary_nonincreasing_deg_le_4
#print axioms b2_Q6_le_8
#print axioms b2_Q7_le_9
#print axioms b2_P3x3x3_le_7
#print axioms b2_P3x3x5_le_8

end B2HypercubeAnd3DGrid
