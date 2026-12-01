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
