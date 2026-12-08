/-!
# GP(14, 2) 2-Neighbor Bootstrap Burning Witness (Upper Bound b_2(GP(14, 2)) <= 10)

## What this file proves (Pure-Init Lean 4.36.0, zero Mathlib, zero sorry, zero axioms):
1. `GP(14, 2)` on `Fin 28` (outer 14-cycle `0..13`, inner star-2 `14..27`) is irreflexive,
   symmetric, 3-regular (42 edges), and C4-free (every distinct pair shares at most 1 common neighbor).
2. The two dihedral generators `rot1` (shift by +1 mod 14) and `refl0` (reflection `i -> -i mod 14`)
   preserve `GP(14, 2)` adjacency (hence the entire dihedral group `D_14` is in `Aut(GP(14, 2))`),
   and for every pair `(s1, s2) : Fin 28 x Fin 28`, the explicit canonicalizer `canonApply s1 s2`
   maps `s1` into `{0, 14}` and `s2 mod 14` into `{0..7}` (soundness of the T=9 SAT symmetry breaking).
3. The explicit 10-round source sequence `[14, 18, 3, 7, 25, 15, 24, 9, 6, 19]` burns all 28/28
   vertices of `GP(14, 2)` under 2-neighbor bootstrap burning, proving `b_2(GP(14, 2)) <= 10`.

## What this file does NOT prove:
- It does NOT replay the 745,480-step Pure-RUP LRAT certificate inside the Lean kernel.
- The matching lower bound `b_2(GP(14, 2)) >= 10` (T=9 UNSAT) is certified externally by
  `drat-trim` (`s VERIFIED`, 0 RAT) and `fast_lrat_check2` (`VERIFIED_CPP rup_steps=745480 del_steps=426855 rat_steps=0`).
- Finite-domain theorems on `Fin 28` use Lean kernel `decide` (not `native_decide`).
-/

namespace B2GP14x2Exact10

def adjNat (a b : Nat) : Bool :=
  if a < 14 && b < 14 then
    (a + 1) % 14 == b || (b + 1) % 14 == a
  else if a < 14 && b >= 14 then
    b == a + 14
  else if a >= 14 && b < 14 then
    a == b + 14
  else
    let ia := a - 14
    let ib := b - 14
    (ia + 2) % 14 == ib || (ib + 2) % 14 == ia

def adj (u v : Fin 28) : Bool := adjNat u.val v.val

def allVerts : List Nat := List.range 28

def deg (u : Fin 28) : Nat :=
  (allVerts.filter (fun v => adjNat u.val v)).length

def isBurned (st : List Bool) (v : Nat) : Bool :=
  st.getD v false

def burnedNeighbors (st : List Bool) (u : Nat) : Nat :=
  (allVerts.filter (fun v => adjNat u v && isBurned st v)).length

def stepState (st : List Bool) (src : Nat) : List Bool :=
  allVerts.map (fun v =>
    isBurned st v || (v == src) || (burnedNeighbors st v >= 2))

def initState : List Bool := allVerts.map (fun _ => false)

def runSeq (seq : List Nat) : List Bool :=
  seq.foldl stepState initState

def witnessT10 : List Nat :=
  [14, 18, 3, 7, 25, 15, 24, 9, 6, 19]

def rotNat (k a : Nat) : Nat :=
  if a < 14 then (a + k) % 14 else 14 + ((a - 14) + k) % 14

def refl0Nat (a : Nat) : Nat :=
  if a < 14 then (14 - (a % 14)) % 14 else 14 + (14 - ((a - 14) % 14)) % 14

def canonNat (s1 s2 a : Nat) : Nat :=
  let k := (14 - (s1 % 14)) % 14
  let s2r := rotNat k s2
  let ar := rotNat k a
  if s2r % 14 <= 7 then ar else refl0Nat ar

theorem gp14_irrefl : ∀ u : Fin 28, adj u u = false := by decide

theorem gp14_symm : ∀ u v : Fin 28, adj u v = adj v u := by decide

theorem gp14_three_regular : ∀ u : Fin 28, deg u = 3 := by decide

theorem gp14_c4_free :
    ∀ u v : Fin 28, u ≠ v →
      (allVerts.filter (fun w => adjNat u.val w && adjNat v.val w)).length ≤ 1 := by decide

theorem rot1_preserves_adj :
    ∀ u v : Fin 28, adjNat (rotNat 1 u.val) (rotNat 1 v.val) = adj u v := by decide

theorem refl0_preserves_adj :
    ∀ u v : Fin 28, adjNat (refl0Nat u.val) (refl0Nat v.val) = adj u v := by decide

theorem canon_symbreak_sound :
    ∀ s1 s2 : Fin 28,
      ((canonNat s1.val s2.val s1.val == 0 || canonNat s1.val s2.val s1.val == 14) &&
       (canonNat s1.val s2.val s2.val % 14 <= 7)) = true := by decide

theorem witnessT10_length : witnessT10.length = 10 := by decide

theorem witnessT10_distinct : witnessT10.Nodup := by decide

theorem witnessT10_burns_all_28 :
    (runSeq witnessT10).all (fun b => b) = true ∧ (runSeq witnessT10).length = 28 := by decide

#print axioms gp14_irrefl
#print axioms gp14_symm
#print axioms gp14_three_regular
#print axioms gp14_c4_free
#print axioms rot1_preserves_adj
#print axioms refl0_preserves_adj
#print axioms canon_symbreak_sound
#print axioms witnessT10_length
#print axioms witnessT10_distinct
#print axioms witnessT10_burns_all_28

end B2GP14x2Exact10
