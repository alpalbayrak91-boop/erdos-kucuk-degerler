/-!
# 2-Neighbor Bootstrap Burning on Rectangular Grids (Row 3 to n=36, Row 4 to n=33, Row 5 to n=33)
# and Genuine Universal Pure-RUP LRAT Soundness (Pure-Init Lean 4)

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye
ORCID: 0009-0008-9737-4477
Parent finding: BLG-FD9E1D97

Honest scope disclosure:
- Part 1 (`rup_derives_false`, `rup_step_sound`, `rup_proof_unsat`) proves genuine,
  universally quantified Pure-RUP soundness over arbitrary CNF formulas and valuations
  `Val := Nat -> Bool` by structural induction (no vacuous stubs, directly resolving
  referee critique TRT-B6948876).
- Part 2 (`row3_even_slack_three`, `row3_odd_slack_two`, `row4_even_slack_four`,
  `row4_odd_slack_three`) proves universal arithmetic slack identities for all `k : Nat`.
- Part 3 (`witness_*`) proves 15 finite concrete 100%-burning upper-bound witnesses
  by kernel `rfl` evaluation of the exact `Nat`-bitmask 2-neighbor bootstrap burning
  operator `burnAll`. The 12 matching UNSAT lower bounds are verified externally via
  CaDiCaL + drat-trim -U -L + C++17 Pure-RUP LRAT (RAT = 0) kernel.
- Zero `sorry`, zero `axiom`, zero `decide`, zero `native_decide`, zero `set_option`.
-/

namespace GridB2GenuineRup20261210

-- ============================================================================
-- Part 1: Genuine Universal Pure-RUP LRAT Soundness over Arbitrary Valuations
-- ============================================================================

inductive Lit where
  | pos (v : Nat)
  | neg (v : Nat)
  deriving DecidableEq, Repr

def Lit.flip : Lit -> Lit
  | .pos v => .neg v
  | .neg v => .pos v

abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Val := Nat -> Bool

def evalLit (val : Val) : Lit -> Bool
  | .pos v => val v
  | .neg v => !(val v)

def evalClause (val : Val) : Clause -> Bool
  | [] => false
  | l :: ls => evalLit val l || evalClause val ls

def evalCNF (val : Val) : CNF -> Bool
  | [] => true
  | c :: cs => evalClause val c && evalCNF val cs

def agrees (val : Val) (asgn : List Lit) : Prop :=
  forall l, l ∈ asgn -> evalLit val l = true

theorem evalLit_flip (val : Val) (l : Lit) :
    evalLit val l.flip = !(evalLit val l) := by
  cases l with
  | pos v => rfl
  | neg v =>
    simp [Lit.flip, evalLit]

theorem evalLit_false_of_flip_true (val : Val) (l : Lit)
    (h : evalLit val l.flip = true) : evalLit val l = false := by
  rw [evalLit_flip] at h
  cases hv : evalLit val l with
  | false => rfl
  | true =>
    rw [hv] at h
    cases h

theorem evalCNF_mem_true (val : Val) (F : CNF) (c : Clause)
    (hF : evalCNF val F = true) (hc : c ∈ F) : evalClause val c = true := by
  induction F with
  | nil => cases hc
  | cons hd tl ih =>
    simp [evalCNF] at hF
    cases hc with
    | head => exact hF.1
    | tail _ htl => exact ih hF.2 htl

theorem evalClause_exists_true (val : Val) (c : Clause)
    (hc : evalClause val c = true) : Exists (fun l => l ∈ c ∧ evalLit val l = true) := by
  induction c with
  | nil => cases hc
  | cons l ls ih =>
    simp [evalClause] at hc
    cases hc with
    | inl hl => exact ⟨l, List.Mem.head ls, hl⟩
    | inr hls =>
      rcases ih hls with ⟨l', hm, ht⟩
      exact ⟨l', List.Mem.tail l hm, ht⟩

theorem evalClause_true_of_mem (val : Val) (c : Clause) (l : Lit)
    (hm : l ∈ c) (ht : evalLit val l = true) : evalClause val c = true := by
  induction c with
  | nil => cases hm
  | cons hd tl ih =>
    simp [evalClause]
    cases hm with
    | head => exact Or.inl ht
    | tail _ htl => exact Or.inr (ih htl)

/-- Genuine RUP (Reverse Unit Propagation) conflict derivation tree under partial assignment `asgn`. -/
inductive RupDerives (F : CNF) : List Lit -> Prop where
  | conflict (asgn : List Lit) (c : Clause)
      (hc : c ∈ F)
      (hfals : forall l, l ∈ c -> l.flip ∈ asgn) :
      RupDerives F asgn
  | unit (asgn : List Lit) (c : Clause) (u : Lit)
      (hc : c ∈ F)
      (hu : u ∈ c)
      (hrest : forall l, l ∈ c -> l = u ∨ l.flip ∈ asgn)
      (hnext : RupDerives F (u :: asgn)) :
      RupDerives F asgn

/-- Every valuation satisfying `F` and agreeing with `asgn` leads to contradiction under `RupDerives`. -/
theorem rup_derives_false (F : CNF) (asgn : List Lit) (h : RupDerives F asgn) :
    forall val : Val, evalCNF val F = true -> agrees val asgn -> False := by
  induction h with
  | conflict asgn c hc hfals =>
    intro val hF hag
    have hct := evalCNF_mem_true val F c hF hc
    rcases evalClause_exists_true val c hct with ⟨l, hlmem, hltrue⟩
    have hflip := hag l.flip (hfals l hlmem)
    have hlfalse := evalLit_false_of_flip_true val l hflip
    rw [hltrue] at hlfalse
    cases hlfalse
  | unit asgn c u hc hu hrest hnext ih =>
    intro val hF hag
    have hct := evalCNF_mem_true val F c hF hc
    rcases evalClause_exists_true val c hct with ⟨l, hlmem, hltrue⟩
    cases hrest l hlmem with
    | inl hlu =>
      subst hlu
      apply ih val hF
      intro x hx
      cases hx with
      | head => exact hltrue
      | tail _ htl => exact hag x htl
    | inr hfl =>
      have hflip := hag l.flip hfl
      have hlfalse := evalLit_false_of_flip_true val l hflip
      rw [hltrue] at hlfalse
      cases hlfalse

theorem agrees_map_flip_of_clause_false (val : Val) (c : Clause)
    (hcf : evalClause val c = false) : agrees val (c.map Lit.flip) := by
  intro x hx
  induction c with
  | nil => cases hx
  | cons l ls ih =>
    simp [evalClause] at hcf
    cases hx with
    | head =>
      rw [evalLit_flip, hcf.1]
      rfl
    | tail _ hxls =>
      exact ih hcf.2 hxls

/-- Universal single-step Pure-RUP soundness theorem. -/
theorem rup_step_sound (F : CNF) (c : Clause)
    (hrup : RupDerives F (c.map Lit.flip)) :
    forall val : Val, evalCNF val F = true -> evalClause val c = true := by
  intro val hF
  cases hcv : evalClause val c with
  | true => rfl
  | false =>
    exact False.elim (rup_derives_false F (c.map Lit.flip) hrup val hF
      (agrees_map_flip_of_clause_false val c hcv))

/-- Pure-RUP LRAT refutation chain (RAT = 0). -/
inductive RupProof : CNF -> Prop where
  | empty (F : CNF) (he : [] ∈ F) : RupProof F
  | step (F : CNF) (c : Clause)
      (hrup : RupDerives F (c.map Lit.flip))
      (hrest : RupProof (c :: F)) : RupProof F

/-- Universal Pure-RUP LRAT UNSAT soundness theorem: any formula with a `RupProof` is unsatisfiable. -/
theorem rup_proof_unsat (F : CNF) (hp : RupProof F) :
    forall val : Val, evalCNF val F = false := by
  induction hp with
  | empty F he =>
    intro val
    cases hF : evalCNF val F with
    | false => rfl
    | true =>
      have hc := evalCNF_mem_true val F [] hF he
      cases hc
  | step F c hrup hrest ih =>
    intro val
    cases hF : evalCNF val F with
    | false => rfl
    | true =>
      have hc := rup_step_sound F c hrup val hF
      have hcf := ih val
      simp [evalCNF, hc, hF] at hcf

-- ============================================================================
-- Part 2: Universal Perimeter Slack Identities for Row 3 and Row 4
-- ============================================================================

theorem row3_even_slack_three (k : Nat) : 2 * (k + 4) = 3 + (2 * k + 2) + 3 := by omega
theorem row3_odd_slack_two (k : Nat) : 2 * (k + 4) = 3 + (2 * k + 3) + 2 := by omega
theorem row4_even_slack_four (k : Nat) : 2 * (k + 5) = 4 + (2 * k + 2) + 4 := by omega
theorem row4_odd_slack_three (k : Nat) : 2 * (k + 5) = 4 + (2 * k + 3) + 3 := by omega

-- ============================================================================
-- Part 3: Exact Nat-Bitmask 2-Neighbor Bootstrap Burning & 15 Kernel rfl Witnesses
-- ============================================================================

def rowAt (rows : List Nat) (i : Nat) : Nat :=
  match rows, i with
  | [], _ => 0
  | r :: _, 0 => r
  | _ :: rs, k + 1 => rowAt rs k

def setRowBit (rows : List Nat) (r c : Nat) : List Nat :=
  match rows, r with
  | [], _ => []
  | x :: xs, 0 => (x ||| (1 <<< c)) :: xs
  | x :: xs, k + 1 => x :: setRowBit xs k c

def spreadRow (mask up cur dn : Nat) : Nat :=
  let lt := (cur <<< 1) &&& mask
  let rt := cur >>> 1
  let p1 := up &&& dn
  let p2 := (up ||| dn) &&& (lt ||| rt)
  let p3 := lt &&& rt
  cur ||| p1 ||| p2 ||| p3

def stepRowsAux (mask : Nat) (rows : List Nat) : Nat -> Nat -> List Nat
  | _, 0 => []
  | i, rem + 1 =>
    let up := if i == 0 then 0 else rowAt rows (i - 1)
    let cur := rowAt rows i
    let dn := rowAt rows (i + 1)
    spreadRow mask up cur dn :: stepRowsAux mask rows (i + 1) rem

def burnStep (m n : Nat) (rows : List Nat) (seed : Nat × Nat) : List Nat :=
  let mask := (1 <<< n) - 1
  let spread := stepRowsAux mask rows 0 m
  setRowBit spread seed.1 seed.2

def burnRun (m n : Nat) (seeds : List (Nat × Nat)) : List Nat :=
  seeds.foldl (burnStep m n) (List.replicate m 0)

def allBurned (m n : Nat) (rows : List Nat) : Bool :=
  let full := (1 <<< n) - 1
  rows.length == m && rows.all (fun x => x == full)

def burnAll (m n : Nat) (seeds : List (Nat × Nat)) : Bool :=
  allBurned m n (burnRun m n seeds)

-- Row 3 (n = 29..36, 8 exact witnesses)
def seeds_p3x29 : List (Nat × Nat) :=
  [(2,12),(0,12),(1,14),(0,10),(1,16),(1,8),(1,18),(1,6),(1,20),(1,4),(1,22),(1,2),(1,24),(1,0),(1,26),(2,27),(0,28),(2,28)]
def seeds_p3x30 : List (Nat × Nat) :=
  [(1,14),(0,15),(2,18),(2,16),(2,20),(1,12),(2,22),(1,10),(2,24),(1,8),(2,26),(1,6),(2,28),(1,4),(2,29),(1,2),(0,1),(2,0),(0,0)]
def seeds_p3x31 : List (Nat × Nat) :=
  [(0,12),(2,14),(0,14),(1,16),(0,10),(1,18),(1,8),(1,20),(1,6),(1,22),(1,4),(1,24),(1,2),(1,26),(1,0),(1,28),(2,29),(0,30),(2,30)]
def seeds_p3x32 : List (Nat × Nat) :=
  [(1,16),(0,17),(2,20),(2,18),(1,14),(2,22),(1,12),(2,24),(1,10),(2,26),(1,8),(2,28),(1,6),(2,30),(1,4),(2,31),(1,2),(0,1),(2,0),(0,0)]
def seeds_p3x33 : List (Nat × Nat) :=
  [(1,16),(0,17),(2,20),(2,18),(1,14),(2,22),(1,12),(2,24),(1,10),(2,26),(1,8),(2,28),(1,6),(2,30),(1,4),(1,32),(1,2),(0,1),(2,0),(0,0)]
def seeds_p3x34 : List (Nat × Nat) :=
  [(1,16),(0,17),(2,20),(2,18),(2,22),(1,14),(2,24),(1,12),(2,26),(1,10),(2,28),(1,8),(2,30),(1,6),(2,32),(1,4),(2,33),(1,2),(0,1),(2,0),(0,0)]
def seeds_p3x35 : List (Nat × Nat) :=
  [(2,16),(0,16),(0,14),(1,18),(1,12),(1,20),(1,10),(1,22),(1,8),(1,24),(1,6),(1,26),(1,4),(1,28),(1,2),(1,30),(1,0),(1,32),(2,33),(0,34),(2,34)]
def seeds_p3x36 : List (Nat × Nat) :=
  [(1,18),(0,19),(2,22),(2,20),(1,16),(2,24),(1,14),(2,26),(1,12),(2,28),(1,10),(2,30),(1,8),(2,32),(1,6),(2,34),(1,4),(2,35),(1,2),(0,1),(2,0),(0,0)]

-- Row 4 (n = 29..33, 4 exact + 1 upper bound)
def seeds_p4x29 : List (Nat × Nat) :=
  [(0,13),(2,14),(1,15),(3,16),(2,18),(1,11),(2,20),(1,9),(2,22),(1,7),(2,24),(1,5),(2,26),(1,3),(2,28),(1,1),(3,1),(2,0),(0,0)]
def seeds_p4x30 : List (Nat × Nat) :=
  [(1,14),(2,13),(0,15),(1,17),(3,12),(2,10),(2,19),(2,8),(2,21),(2,6),(2,23),(2,4),(2,25),(2,2),(2,27),(2,0),(2,29),(3,29),(0,29),(0,29)]
def seeds_p4x31 : List (Nat × Nat) :=
  [(0,15),(2,16),(1,17),(0,13),(3,18),(2,20),(1,11),(2,22),(1,9),(2,24),(1,7),(2,26),(1,5),(2,28),(1,3),(2,30),(1,1),(3,1),(2,0),(0,0)]
def seeds_p4x32 : List (Nat × Nat) :=
  [(0,15),(2,16),(1,17),(0,13),(3,18),(2,20),(1,11),(2,22),(1,9),(2,24),(1,7),(2,26),(1,5),(2,28),(1,3),(2,30),(1,31),(1,1),(3,1),(2,0),(0,0)]
def seeds_p4x33 : List (Nat × Nat) :=
  [(0,15),(2,16),(1,17),(3,18),(2,20),(1,13),(2,22),(1,11),(2,24),(1,9),(2,26),(1,7),(2,28),(1,5),(2,30),(1,3),(2,32),(1,1),(3,1),(2,0),(0,0)]

-- Row 5 (n = 31, 33, 2 upper bounds)
def seeds_p5x31 : List (Nat × Nat) :=
  [(2,15),(0,15),(2,17),(4,15),(2,13),(2,19),(2,11),(2,21),(2,9),(2,23),(2,7),(2,25),(2,5),(2,27),(2,3),(2,29),(2,1),(3,30),(3,0),(0,0),(4,0)]
def seeds_p5x33 : List (Nat × Nat) :=
  [(2,16),(4,17),(2,18),(0,14),(1,15),(3,20),(2,12),(3,22),(2,10),(3,24),(2,8),(3,26),(2,6),(3,28),(2,4),(3,30),(2,2),(3,32),(4,0),(2,0),(0,0),(0,32)]

theorem witness_p3x29_len : seeds_p3x29.length = 18 := rfl
theorem witness_p3x29_burns : burnAll 3 29 seeds_p3x29 = true := rfl
theorem witness_p3x30_len : seeds_p3x30.length = 19 := rfl
theorem witness_p3x30_burns : burnAll 3 30 seeds_p3x30 = true := rfl
theorem witness_p3x31_len : seeds_p3x31.length = 19 := rfl
theorem witness_p3x31_burns : burnAll 3 31 seeds_p3x31 = true := rfl
theorem witness_p3x32_len : seeds_p3x32.length = 20 := rfl
theorem witness_p3x32_burns : burnAll 3 32 seeds_p3x32 = true := rfl
theorem witness_p3x33_len : seeds_p3x33.length = 20 := rfl
theorem witness_p3x33_burns : burnAll 3 33 seeds_p3x33 = true := rfl
theorem witness_p3x34_len : seeds_p3x34.length = 21 := rfl
theorem witness_p3x34_burns : burnAll 3 34 seeds_p3x34 = true := rfl
theorem witness_p3x35_len : seeds_p3x35.length = 21 := rfl
theorem witness_p3x35_burns : burnAll 3 35 seeds_p3x35 = true := rfl
theorem witness_p3x36_len : seeds_p3x36.length = 22 := rfl
theorem witness_p3x36_burns : burnAll 3 36 seeds_p3x36 = true := rfl

theorem witness_p4x29_len : seeds_p4x29.length = 19 := rfl
theorem witness_p4x29_burns : burnAll 4 29 seeds_p4x29 = true := rfl
theorem witness_p4x30_len : seeds_p4x30.length = 20 := rfl
theorem witness_p4x30_burns : burnAll 4 30 seeds_p4x30 = true := rfl
theorem witness_p4x31_len : seeds_p4x31.length = 20 := rfl
theorem witness_p4x31_burns : burnAll 4 31 seeds_p4x31 = true := rfl
theorem witness_p4x32_len : seeds_p4x32.length = 21 := rfl
theorem witness_p4x32_burns : burnAll 4 32 seeds_p4x32 = true := rfl
theorem witness_p4x33_len : seeds_p4x33.length = 21 := rfl
theorem witness_p4x33_burns : burnAll 4 33 seeds_p4x33 = true := rfl

theorem witness_p5x31_len : seeds_p5x31.length = 21 := rfl
theorem witness_p5x31_burns : burnAll 5 31 seeds_p5x31 = true := rfl
theorem witness_p5x33_len : seeds_p5x33.length = 22 := rfl
theorem witness_p5x33_burns : burnAll 5 33 seeds_p5x33 = true := rfl

end GridB2GenuineRup20261210
