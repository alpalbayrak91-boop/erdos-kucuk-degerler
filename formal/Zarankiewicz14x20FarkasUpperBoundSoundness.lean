-- SPDX-License-Identifier: MIT
namespace Zarankiewicz14x20Farkas

def c2 (n : Nat) : Nat := (n * (n - 1)) / 2
def c3 (n : Nat) : Nat := (n * (n - 1) * (n - 2)) / 6

def chooseSmall (n k : Nat) : Nat :=
  match k with
  | 0 => 1
  | 1 => n
  | 2 => c2 n
  | 3 => c3 n
  | _ => 0

def rowWeight : List Bool -> Nat
  | [] => 0
  | true :: xs => 1 + rowWeight xs
  | false :: xs => rowWeight xs

def matrixWeight : List (List Bool) -> Nat
  | [] => 0
  | r :: rs => rowWeight r + matrixWeight rs

def hasAtLeast3Common : List Bool -> List Bool -> List Bool -> Nat -> Bool
  | _, _, _, 3 => true
  | [], _, _, _ => false
  | true :: xs, true :: ys, true :: zs, k => hasAtLeast3Common xs ys zs (k + 1)
  | _ :: xs, _ :: ys, _ :: zs, k => hasAtLeast3Common xs ys zs k
  | _, _, _, _ => false

def k33FreePair (r1 r2 : List Bool) : List (List Bool) -> Bool
  | [] => true
  | r3 :: rs => !(hasAtLeast3Common r1 r2 r3 0) && k33FreePair r1 r2 rs

def k33FreeFirst (r1 : List Bool) : List (List Bool) -> Bool
  | [] => true
  | r2 :: rs => k33FreePair r1 r2 rs && k33FreeFirst r1 rs

def isK33Free : List (List Bool) -> Bool
  | [] => true
  | r1 :: rs => k33FreeFirst r1 rs && isK33Free rs

def rows14x20_w131 : List (List Bool) := [
  [false, false, false, false, true, false, true, true, false, true, true, false, false, true, true, true, true, false, false, false],
  [false, false, true, true, false, true, true, false, false, false, false, false, true, true, true, true, false, false, true, false],
  [false, true, false, true, false, false, false, true, false, false, false, true, true, false, true, true, true, true, false, false],
  [true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, true, true, true, true],
  [false, true, false, true, true, true, false, false, false, true, true, false, true, true, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, true, false, true, false, true],
  [false, true, true, false, true, false, true, false, false, false, false, true, false, true, false, false, true, true, true, false],
  [false, true, true, true, true, false, true, true, true, true, false, false, false, false, false, true, false, false, false, true],
  [true, false, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, false, true, true],
  [false, true, false, false, false, true, false, true, true, true, false, true, false, true, true, false, false, false, true, true],
  [true, false, true, false, true, true, false, false, true, true, false, false, true, false, true, false, true, true, false, false],
  [false, false, true, true, false, true, false, true, false, true, true, true, false, false, false, false, true, false, true, false],
  [false, true, true, false, false, false, false, false, false, true, true, false, false, false, true, true, false, true, true, false],
  [true, true, false, false, false, true, true, false, true, false, true, false, true, false, false, true, true, false, true, false]
]
def brokenSeed14x20_w132 : List (List Bool) := [
  [false, false, false, false, true, false, true, true, false, true, true, false, false, true, true, true, true, false, false, false],
  [false, false, true, true, false, true, true, false, false, false, false, false, true, true, true, true, false, false, true, false],
  [false, true, false, true, false, false, false, true, false, false, false, true, true, false, true, true, true, true, false, false],
  [true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, true, true, true, true, true],
  [false, true, false, true, true, true, false, false, false, true, true, false, true, true, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, true, false, false, true, true, true, true, false, true, false, true, false, true],
  [false, true, true, false, true, false, true, false, false, false, false, true, false, true, false, false, true, true, true, false],
  [false, true, true, true, true, false, true, true, true, true, false, false, false, false, false, true, false, false, false, true],
  [true, false, false, true, true, false, true, false, true, false, true, true, false, false, true, false, false, true, true, true],
  [false, true, false, false, false, true, false, true, true, true, false, true, false, true, true, false, false, false, true, true],
  [true, false, true, false, true, true, false, false, true, true, false, false, true, false, true, false, true, true, false, false],
  [false, false, true, true, false, true, false, true, false, true, true, true, false, false, false, false, true, false, true, false],
  [false, true, true, false, false, false, false, false, false, true, true, false, false, false, true, true, false, true, true, false],
  [true, true, false, false, false, true, true, false, true, false, true, false, true, false, false, true, true, false, true, false]
]

theorem thm01_witness_131 :
    matrixWeight rows14x20_w131 = 131 /\ isK33Free rows14x20_w131 = true := ⟨rfl, rfl⟩

theorem thm02_broken_132 :
    matrixWeight brokenSeed14x20_w132 = 132 /\ isK33Free brokenSeed14x20_w132 = false := ⟨rfl, rfl⟩

def deg7Pair (d : Nat) : Nat := if Nat.ble 7 d then c2 d else 0

def checkRomanAll : Bool :=
  (List.range 15).all fun d => Nat.ble (21 * d) (112 + c3 d)

def checkDghAll : Bool :=
  (List.range 15).all fun d => Nat.ble (168 * d) (868 + 7 * c3 d + 3 * deg7Pair d)

theorem thm03_roman_dgh :
    checkRomanAll = true /\ checkDghAll = true /\
    (forall w s3 sp : Nat, 168 * w <= 20 * 868 + 7 * s3 + 3 * sp ->
      s3 <= 728 -> sp <= 364 -> 6 * w <= 841 /\ w <= 140) := by
  refine ⟨by decide, by decide, ?_⟩
  intro w s3 sp h1 h2 h3
  omega

def mirTerm (u alpha a : Nat) : Nat :=
  (a / u) * (u - alpha) + (a % u - alpha)

inductive Cut1Col where
  | triple (t1 t0 : Nat)
  | pairMir (s1 s0 u : Nat)
  | rowMir (idx u : Nat)

structure Cert1Col where
  d1 : Nat
  scale : Nat
  yEq : Nat
  cuts : List (Cut1Col × Nat)

def cut1ColCoeff (d1 : Nat) (cut : Cut1Col) (a1 a0 : Nat) : Nat :=
  let deg := a1 + a0
  match cut with
  | .triple t1 t0 => chooseSmall a1 t1 * chooseSmall a0 t0
  | .pairMir s1 s0 u =>
      let sc := 24 - (if s0 == 0 then d1 - 2 else 0)
      chooseSmall a1 s1 * chooseSmall a0 s0 * mirTerm u (sc % u) (deg - 2)
  | .rowMir idx u =>
      let sc := 156 - (if idx == 0 then c2 (d1 - 1) else 0)
      (if idx == 0 then a1 else a0) * mirTerm u (sc % u) (c2 (deg - 1))

def cut1ColRhs (d1 : Nat) (cut : Cut1Col) : Nat :=
  let p1 := d1
  let p0 := 14 - d1
  match cut with
  | .triple t1 t0 =>
      let nt := chooseSmall p1 t1 * chooseSmall p0 t0
      2 * nt - (if t0 == 0 then nt else 0)
  | .pairMir s1 s0 u =>
      let np := chooseSmall p1 s1 * chooseSmall p0 s0
      let sc := 24 - (if s0 == 0 then d1 - 2 else 0)
      np * (sc / u) * (u - sc % u)
  | .rowMir idx u =>
      let rs := if idx == 0 then p1 else p0
      let sc := 156 - (if idx == 0 then c2 (d1 - 1) else 0)
      rs * (sc / u) * (u - sc % u)

def evalCuts1 (d1 a1 a0 : Nat) : List (Cut1Col × Nat) -> Nat
  | [] => 0
  | (c, w) :: cs => w * cut1ColCoeff d1 c a1 a0 + evalCuts1 d1 a1 a0 cs

def evalRhs1 (d1 : Nat) : List (Cut1Col × Nat) -> Nat
  | [] => 0
  | (c, w) :: cs => w * cut1ColRhs d1 c + evalRhs1 d1 cs

def check1Col (bound : Nat) (cert : Cert1Col) : Bool :=
  Nat.ble 1 cert.scale &&
  ((List.range (cert.d1 + 1)).all fun a1 =>
    (List.range (14 - cert.d1 + 1)).all fun a0 =>
      if Nat.ble (a1 + a0) cert.d1 then
        Nat.ble (cert.scale * (a1 + a0)) (cert.yEq + evalCuts1 cert.d1 a1 a0 cert.cuts)
      else true) &&
  Nat.ble (cert.d1 * cert.scale + 19 * cert.yEq + evalRhs1 cert.d1 cert.cuts)
          (bound * cert.scale + (cert.scale - 1))

def certs1Col : List Cert1Col := [
  { d1 := 7, scale := 21, yEq := 126, cuts := [(Cut1Col.pairMir 0 2 5, 1), (Cut1Col.pairMir 1 1 5, 1), (Cut1Col.pairMir 2 0 5, 1)] },
  { d1 := 8, scale := 129, yEq := 654, cuts := [(Cut1Col.triple 0 3, 6), (Cut1Col.triple 1 2, 9), (Cut1Col.triple 3 0, 9), (Cut1Col.pairMir 0 2 5, 1), (Cut1Col.pairMir 2 0 5, 8)] },
  { d1 := 9, scale := 60, yEq := 300, cuts := [(Cut1Col.triple 1 2, 6), (Cut1Col.triple 3 0, 3), (Cut1Col.pairMir 2 0 5, 2)] },
  { d1 := 10, scale := 48, yEq := 236, cuts := [(Cut1Col.triple 1 2, 6), (Cut1Col.triple 3 0, 7)] },
  { d1 := 11, scale := 90, yEq := 410, cuts := [(Cut1Col.triple 1 2, 18), (Cut1Col.triple 3 0, 10), (Cut1Col.pairMir 2 0 4, 3)] },
  { d1 := 12, scale := 40, yEq := 180, cuts := [(Cut1Col.triple 1 2, 7), (Cut1Col.triple 3 0, 2), (Cut1Col.pairMir 0 2 5, 5), (Cut1Col.pairMir 2 0 4, 2)] },
  { d1 := 13, scale := 60, yEq := 280, cuts := [(Cut1Col.triple 3 0, 4), (Cut1Col.rowMir 1 5, 5)] },
  { d1 := 14, scale := 94, yEq := 420, cuts := [(Cut1Col.rowMir 0 5, 5), (Cut1Col.rowMir 0 10, 2)] }
]

theorem thm04_farkas_1col_137 :
    certs1Col.map (·.d1) = [7, 8, 9, 10, 11, 12, 13, 14] /\
    certs1Col.all (check1Col 137) = true := by
  decide

theorem thm05_w132_zero_block_law (ri cj mij : Nat)
    (hm : mij <= 1) (hd : 132 - (ri + cj - mij) <= 122) :
    10 <= ri + cj - mij /\ (ri + cj = 10 -> mij = 0) := by
  omega

theorem thm06_deletion_chain_136 (z13x17 z13x18 z13x19 z13x20 z14x18 z14x19 z14x20 : Nat)
    (hb : z13x17 <= 110)
    (h1 : z13x18 * 17 <= z13x17 * 18)
    (h2 : z13x19 * 18 <= z13x18 * 19)
    (h3 : z13x20 * 19 <= z13x19 * 20)
    (h4 : z14x18 <= 124)
    (h45 : 18 * z14x19 <= 19 * z14x18)
    (h6 : 19 * z14x20 <= 20 * z14x19) :
    z13x20 <= 128 /\ z14x19 <= 130 /\ z14x20 <= 136 := by
  have hb18 : z13x18 <= 116 := by omega
  have hb19 : z13x19 <= 122 := by omega
  have hb20 : z13x20 <= 128 := by omega
  have hc19 : z14x19 <= 130 := by omega
  have hc20 : z14x20 <= 136 := by omega
  exact ⟨hb20, hc19, hc20⟩

#print axioms thm01_witness_131
#print axioms thm02_broken_132
#print axioms thm03_roman_dgh
#print axioms thm04_farkas_1col_137
#print axioms thm05_w132_zero_block_law
#print axioms thm06_deletion_chain_136
end Zarankiewicz14x20Farkas
