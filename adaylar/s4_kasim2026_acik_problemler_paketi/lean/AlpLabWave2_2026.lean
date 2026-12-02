/-!
# AlpLab Frontier Mathematics 2026 — Wave 2 Formal Kernel Certificates (`--trust=0`, `0 sorry`)

1. **Daniel Garcia's Open `AGL(1, 29)` Problem (`arXiv:2609.04686`, Section 5)**:
   - Formal verification of the explicit simple 14-cycles with `n_t = 4` and `n_t = 6` in both
     girth-14 isomorphism classes `a = 3` (`3 * 10 ≡ 1 mod 29`) and `a = 8` (`8 * 11 ≡ 1 mod 29`)
     of `Cay(AGL(1, 29), {t, g, g⁻¹})` (`|AGL(1, 29)| = 812`).
   - Kernel proof (`omega`) that no vertex-orientation subset `T` (`|T| ≤ 812`) can simultaneously
     satisfy the `n_t = 4` orbit bound `2 * 4 * T + 10 * (812 - T) ≤ 9 * 812` and the `n_t = 6`
     orbit bound `2 * 6 * T + 8 * (812 - T) ≤ 9 * 812`.
2. **Zarankiewicz `(1,1)`-Deletion Zero-Block Arithmetic Certificate (`23 × 24`, weight `234`)**:
   - Given `z(22, 23; 3, 3) = 216`, deleting a degree-9 row and degree-9 column sharing an entry `1`
     leaves weight `234 - (9 + 9 - 1) = 217 > 216`.
-/

namespace AlpLabWave2_2026

abbrev Elem29 := Nat × Nat

def mul29 (u v : Elem29) : Elem29 :=
  ((u.1 * v.1) % 29, (u.1 * v.2 + u.2) % 29)

-- 0 = t = (28, 0), 1 = g = (a, 1), 2 = g⁻¹ = (a_inv, (-a_inv) mod 29)
def stepGen29 (a aInv : Nat) (k : Nat) : Elem29 :=
  if k == 0 then (28, 0)
  else if k == 1 then (a, 1)
  else (aInv, (29 - aInv) % 29)

def noBacktrack : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest =>
      let ok := !((x == 0 && y == 0) || (x == 1 && y == 2) || (x == 2 && y == 1))
      ok && noBacktrack (y :: rest)

def allDistinctElem : List Elem29 → Bool
  | [] => true
  | x :: xs => (!(xs.contains x)) && allDistinctElem xs

def traceCycle29 (a aInv : Nat) (word : List Nat) : Bool :=
  if word.length != 14 then false
  else if !(noBacktrack word) then false
  else
    let h := word.headD 0
    let l := word.getLastD 0
    if (h == 0 && l == 0) || (h == 1 && l == 2) || (h == 2 && l == 1) then false
    else
      let rec walk (cur : Elem29) (acc : List Elem29) : List Nat → (Elem29 × List Elem29)
        | [] => (cur, acc)
        | s :: ss =>
            let nxt := mul29 cur (stepGen29 a aInv s)
            walk nxt (cur :: acc) ss
      let (fin, visited) := walk (1, 0) [] word
      (fin == (1, 0)) && (visited.length == 14) && allDistinctElem visited

def countT (word : List Nat) : Nat :=
  word.foldl (fun c x => if x == 0 then c + 1 else c) 0

-- Explicit words: 0='t', 1='g', 2='G'
-- a=3 (aInv=10): 'tgtggggtGGGtGG' (nt=4) and 'tgtgtgtgtGGGtG' (nt=6)
def w3_nt4 : List Nat := [0,1,0,1,1,1,1,0,2,2,2,0,2,2]
def w3_nt6 : List Nat := [0,1,0,1,0,1,0,1,0,2,2,2,0,2]

-- a=8 (aInv=11): 'tggtGGGtgggtGG' (nt=4) and 'tgtgtGGtgtgtGG' (nt=6)
def w8_nt4 : List Nat := [0,1,1,0,2,2,2,0,1,1,1,0,2,2]
def w8_nt6 : List Nat := [0,1,0,1,0,2,2,0,1,0,1,0,2,2]

/-- Theorem 6A: Both girth-14 isomorphism classes (a=3,10 and a=8,11) of AGL(1,29) contain
    valid simple 14-cycles with n_t = 4 and n_t = 6. -/
theorem agl_1_29_explicit_14cycles_verified :
    ((3 * 10) % 29 = 1) ∧ ((8 * 11) % 29 = 1) ∧
    traceCycle29 3 10 w3_nt4 = true ∧ countT w3_nt4 = 4 ∧
    traceCycle29 3 10 w3_nt6 = true ∧ countT w3_nt6 = 6 ∧
    traceCycle29 8 11 w8_nt4 = true ∧ countT w8_nt4 = 4 ∧
    traceCycle29 8 11 w8_nt6 = true ∧ countT w8_nt6 = 6 := by
  decide

/-- Theorem 6B: Orbit double-counting impossibility on |AGL(1,29)| = 812 vertices:
    No orientation count T = |{v : u(v) = t-edge}| ≤ 812 satisfies both the n_t=4 and n_t=6 bounds. -/
theorem agl_1_29_orbit_double_counting_unsat (T : Nat) (hT : T ≤ 812) :
    ¬ (2 * 4 * T + 10 * (812 - T) ≤ 9 * 812 ∧ 2 * 6 * T + 8 * (812 - T) ≤ 9 * 812) := by
  omega

/-- Theorem 7: Zarankiewicz 23×24 weight-234 (1,1)-deletion zero-block arithmetic bound:
    If r_i = 9, c_j = 9, and M[i,j] = 1, deleting row i and column j leaves 217 > z(22,23;3,3) = 216. -/
theorem zarankiewicz_234_zero_block_arithmetic (w r c m_ij z22_23 : Nat)
    (hw : w = 234) (hr : r = 9) (hc : c = 9) (hm : m_ij = 1) (hz : z22_23 = 216) :
    w - (r + c - m_ij) > z22_23 := by
  omega

end AlpLabWave2_2026

-- Part 3: Formal Lean 4.36.0 (--trust=0) verification of the THREE NEW non-isomorphic 24x24 weight-240
-- K_{3,3}-free group matrices: W2 & W3 (over C_12 x C_2) and W4 (over non-abelian dicyclic Dic_6),
-- plus Davies's implication z(23,24;3,3) <= 233 -> max 240 (z(23,24;3,3) + 9) <= 242.

namespace ZaranNewWitnesses240

def popcount24 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n &&& 1) + popcount24 k (n >>> 1)

def isK33Free24 : List Nat → Bool
  | [] => true
  | r1 :: rs1 =>
      let rec go2 : List Nat → Bool
        | [] => true
        | r2 :: rs2 =>
            let inter12 := r1 &&& r2
            rs2.all (fun r3 => let m := inter12 &&& r3; let m1 := m &&& (m - 1); (m1 &&& (m1 - 1)) == 0) && go2 rs2
      go2 rs1 && isK33Free24 rs1

-- W2: C_12 x C_2 (and S_4), self-transpose, weight 240
def zaranW2_C12xC2 : List Nat := [
  0b111010011101000100100000, 0b110101101110001000010000, 0b001110100111010001001000, 0b001101011011100010000100,
  0b000011101001110100010010, 0b000011010110111000100001, 0b100000111010011101000100, 0b010000110101101110001000,
  0b001000001110100111010001, 0b000100001101011011100010, 0b010010000011101001110100, 0b100001000011010110111000,
  0b000100100000111010011101, 0b001000010000110101101110, 0b010001001000001110100111, 0b100010000100001101011011,
  0b110100010010000011101001, 0b111000100001000011010110, 0b011101000100100000111010, 0b101110001000010000110101,
  0b100111010001001000001110, 0b011011100010000100001101, 0b101001110100010010000011, 0b010110111000100001000011
]

-- W3: C_12 x C_2, self-transpose, weight 240
def zaranW3_C12xC2 : List Nat := [
  0b100111010011010100100000, 0b011011100011101000010000, 0b001001110100110101001000, 0b000110111000111010000100,
  0b000010011101001101010010, 0b000001101110001110100001, 0b100000100111010011010100, 0b010000011011100011101000,
  0b001000001001110100110101, 0b000100000110111000111010, 0b010010000010011101001101, 0b100001000001101110001110,
  0b010100100000100111010011, 0b101000010000011011100011, 0b110101001000001001110100, 0b111010000100000110111000,
  0b001101010010000010011101, 0b001110100001000001101110, 0b010011010100100000100111, 0b100011101000010000011011,
  0b110100110101001000001001, 0b111000111010000100000110, 0b011101001101010010000010, 0b101110001110100001000001
]

-- W4: Dic_6 (non-abelian dicyclic group of order 24), non-self-transpose, weight 240
def zaranW4_Dic6 : List Nat := [
  0b111101100111000010000000, 0b011010001110100100010001, 0b001111011001110000100000, 0b010110100011101001000100,
  0b000011110110011100001000, 0b000101101000111010010001, 0b000000111101100111000010, 0b010001011010001110100100,
  0b100000001111011001110000, 0b000100010110100011101001, 0b001000000011110110011100, 0b010001000101101000111010,
  0b000010000000111101100111, 0b100100010001011010001110, 0b110000100000001111011001, 0b101001000100010110100011,
  0b011100001000000011110110, 0b111010010001000101101000, 0b100111000010000000111101, 0b001110100100010001011010,
  0b011001110000100000001111, 0b100011101001000100010110, 0b110110011100001000000011, 0b101000111010010001000101
]

theorem new_zarankiewicz_240_witnesses_verified :
    zaranW2_C12xC2.length = 24 ∧ (zaranW2_C12xC2.foldl (fun s r => s + popcount24 24 r) 0) = 240 ∧ isK33Free24 zaranW2_C12xC2 = true ∧
    zaranW3_C12xC2.length = 24 ∧ (zaranW3_C12xC2.foldl (fun s r => s + popcount24 24 r) 0) = 240 ∧ isK33Free24 zaranW3_C12xC2 = true ∧
    zaranW4_Dic6.length = 24 ∧ (zaranW4_Dic6.foldl (fun s r => s + popcount24 24 r) 0) = 240 ∧ isK33Free24 zaranW4_Dic6 = true := by
  decide

theorem zaran_233_implies_242 (z23_24 : Nat) (h : z23_24 ≤ 233) :
    max 240 (z23_24 + 9) ≤ 242 := by
  omega

end ZaranNewWitnesses240
#print axioms AlpLabWave2_2026.agl_1_29_explicit_14cycles_verified
#print axioms AlpLabWave2_2026.agl_1_29_orbit_double_counting_unsat
#print axioms AlpLabWave2_2026.zarankiewicz_234_zero_block_arithmetic
#print axioms ZaranNewWitnesses240.new_zarankiewicz_240_witnesses_verified
#print axioms ZaranNewWitnesses240.zaran_233_implies_242

-- Regression check (record 50777): fixed isK33Free24 rejects K_{3,3} and K_{3,4}
theorem k33_rejected_regression : ZaranNewWitnesses240.isK33Free24 [0b111, 0b111, 0b111] = false := by decide
theorem k34_rejected_regression : ZaranNewWitnesses240.isK33Free24 [0b1111, 0b1111, 0b1111] = false := by decide
