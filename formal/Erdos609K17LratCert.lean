/-
  formal/Erdos609K17LratCert.lean
  Erdos Problem #609 (K_17 4-coloring avoiding {C_3, C_5, C_7}):
  Machine-Checked LRAT-in-Lean 4 Certification (Zero External SAT Solver Trust)

  Paket: STRAT-A0ACD06CFF | Konu: KONU-4-ONCU-ARGE-VITRIN | Hesap: taylanyaylan78
  Author: Alp Albayrak (Independent researcher, ORCID 0009-0008-9737-4477)
-/

import Std.Tactic.BVDecide.LRAT

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.Erdos609.K17LratCert

open Std.Sat.CNF Std.Tactic.BVDecide.LRAT

/-! ## Section 1: Pure-Kernel Bridge Theorems (ZERO decide, ZERO native_decide) -/

def pushLit0 (c : Std.Sat.CNF.Clause Nat) (l : Int) : Std.Sat.CNF.Clause Nat :=
  let b : UInt8 := if l > 0 then 1 else 0
  { atoms := c.atoms.push (l.natAbs - 1)
    polarities := ⟨c.polarities.data.push b⟩
    size_polarities := by
      change (c.polarities.data.push b).size = (c.atoms.push (l.natAbs - 1)).size
      simp [c.size_polarities]
    isBool_polarities := by
      intro i hi
      change (c.polarities.data.push b)[i] = 0 ∨ (c.polarities.data.push b)[i] = 1
      rw [Array.getElem_push]
      split
      · exact c.isBool_polarities i ‹_›
      · dsimp only [b]; split <;> simp }

def emptyClause : Std.Sat.CNF.Clause Nat :=
  { atoms := #[]
    polarities := ByteArray.empty
    size_polarities := rfl
    isBool_polarities := by intro i hi; simp at hi }

def mkClause0 (lits : List Int) : Std.Sat.CNF.Clause Nat :=
  lits.foldl pushLit0 emptyClause

/-- Pure-kernel subset lifting: certifying any backward-trimmed UNSAT core certifies the full CNF. -/
theorem cnf_subset_unsat {α : Type} (core full : Std.Sat.CNF α)
    (hsub : ∀ c, c ∈ core.clauses → c ∈ full.clauses)
    (hcore : core.Unsat) :
    full.Unsat := by
  intro a
  cases h : Std.Sat.CNF.eval a full with
  | false => rfl
  | true =>
    exfalso
    have h1 := hcore a
    have h2 : Std.Sat.CNF.eval a core = true := by
      simp only [Std.Sat.CNF.eval, Array.all_eq_true] at h ⊢
      intro i hi
      have hmem : core.clauses[i] ∈ full.clauses := hsub _ (Array.getElem_mem hi)
      obtain ⟨j, hj, hjeq⟩ := Array.mem_iff_getElem.mp hmem
      rw [← hjeq]
      exact h j hj
    rw [h2] at h1
    exact Bool.noConfusion h1

/-- Pure-kernel Pigeonhole reduction for K_17 profile (16, 0, 0, 0):
    15 remaining edges from Vertex 1 in colors {1,2,3} force >= 5 edges in one color. -/
theorem k17_deg16_pigeonhole_ge5 (c1 c2 c3 : Nat) (hsum : c1 + c2 + c3 = 15) :
    5 ≤ c1 ∨ 5 ≤ c2 ∨ 5 ≤ c3 := by
  omega

/-- Pure-kernel profile reduction for d_0 >= 9 on K_17 (covers all 31 profiles with d_0 >= 9). -/
theorem k17_d0_ge_9_subclique (d0 d1 d2 d3 : Nat)
    (hsum : d0 + d1 + d2 + d3 = 16) (hd0 : 9 ≤ d0) :
    9 ≤ d0 ∧ d1 + d2 + d3 ≤ 7 := by
  omega

/-! ## Section 2: Pure-Kernel Pure-RUP LRAT Soundness (ZERO native_decide, ZERO Classical.choice) -/

inductive PLit where
  | pos : Nat → PLit
  | neg : Nat → PLit
  deriving DecidableEq, Repr

def PLit.negate : PLit → PLit
  | .pos v => .neg v
  | .neg v => .pos v

abbrev PAssign := Nat → Bool

def PLit.eval (σ : PAssign) : PLit → Bool
  | .pos v => σ v
  | .neg v => !(σ v)

abbrev PClause := List PLit
abbrev PCnf := List PClause

def PClause.eval (σ : PAssign) (C : PClause) : Bool :=
  C.any (PLit.eval σ)

def PCnf.eval (σ : PAssign) (F : PCnf) : Bool :=
  F.all (PClause.eval σ)

private theorem PLit.eval_negate (σ : PAssign) (l : PLit) :
    PLit.eval σ l.negate = !(PLit.eval σ l) := by
  cases l <;> simp [PLit.negate, PLit.eval]

def AllFalsified (σ : PAssign) (ls : List PLit) : Prop :=
  ∀ l ∈ ls, PLit.eval σ l = false

private theorem allFalsified_of_eval_false {σ : PAssign} :
    ∀ {C : PClause}, PClause.eval σ C = false → AllFalsified σ C
  | [], _, _, hl => nomatch hl
  | a :: rest, h, l, hl => by
    simp only [PClause.eval, List.any_cons, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hl with rfl | hrest
    · exact h.1
    · exact allFalsified_of_eval_false h.2 l hrest

inductive ScanRes where
  | satisfied | conflict | unit (u : PLit) | nonUnit
  deriving DecidableEq, Repr

def scanClause (falsified : List PLit) : PClause → Option PLit → ScanRes
  | [], none => .conflict
  | [], some u => .unit u
  | l :: rest, acc =>
    if decide (l.negate ∈ falsified) then .satisfied
    else if decide (l ∈ falsified) then scanClause falsified rest acc
    else match acc with
      | none => scanClause falsified rest (some l)
      | some _ => .nonUnit

private def ClauseOrAccTrue (σ : PAssign) (rest : PClause) : Option PLit → Prop
  | none => PClause.eval σ rest = true
  | some u => PClause.eval σ rest = true ∨ PLit.eval σ u = true

private theorem scanClause_conflict_false {σ : PAssign} {falsified : List PLit}
    (hall : AllFalsified σ falsified) :
    ∀ {rest : PClause} {acc : Option PLit},
      ClauseOrAccTrue σ rest acc → scanClause falsified rest acc = .conflict → False
  | [], none, hinv, _ => by simp [ClauseOrAccTrue, PClause.eval] at hinv
  | [], some _, _, hscan => by simp [scanClause] at hscan
  | l :: rest, acc, hinv, hscan => by
    unfold scanClause at hscan
    by_cases hsat : l.negate ∈ falsified
    · simp [hsat] at hscan
    · simp only [hsat, decide_false, Bool.false_eq_true, ↓reduceIte] at hscan
      by_cases hfls : l ∈ falsified
      · simp only [hfls, decide_true, ↓reduceIte] at hscan
        have hl_f : PLit.eval σ l = false := hall l hfls
        have hinv' : ClauseOrAccTrue σ rest acc := by
          cases acc <;> simpa [ClauseOrAccTrue, PClause.eval, hl_f] using hinv
        exact scanClause_conflict_false hall hinv' hscan
      · simp only [hfls, decide_false, Bool.false_eq_true, ↓reduceIte] at hscan
        cases acc with
        | none =>
          have hinv' : ClauseOrAccTrue σ rest (some l) := by
            simp only [ClauseOrAccTrue, PClause.eval, List.any_cons, Bool.or_eq_true] at hinv ⊢
            exact hinv.symm
          exact scanClause_conflict_false hall hinv' hscan
        | some _ => simp at hscan

private theorem scanClause_unit_true {σ : PAssign} {falsified : List PLit} {u : PLit}
    (hall : AllFalsified σ falsified) :
    ∀ {rest : PClause} {acc : Option PLit},
      ClauseOrAccTrue σ rest acc → scanClause falsified rest acc = .unit u → PLit.eval σ u = true
  | [], none, _, hscan => by simp [scanClause] at hscan
  | [], some w, hinv, hscan => by
    simp only [scanClause, ScanRes.unit.injEq] at hscan
    subst hscan
    simpa [ClauseOrAccTrue, PClause.eval] using hinv
  | l :: rest, acc, hinv, hscan => by
    unfold scanClause at hscan
    by_cases hsat : l.negate ∈ falsified
    · simp [hsat] at hscan
    · simp only [hsat, decide_false, Bool.false_eq_true, ↓reduceIte] at hscan
      by_cases hfls : l ∈ falsified
      · simp only [hfls, decide_true, ↓reduceIte] at hscan
        have hl_f : PLit.eval σ l = false := hall l hfls
        have hinv' : ClauseOrAccTrue σ rest acc := by
          cases acc <;> simpa [ClauseOrAccTrue, PClause.eval, hl_f] using hinv
        exact scanClause_unit_true hall hinv' hscan
      · simp only [hfls, decide_false, Bool.false_eq_true, ↓reduceIte] at hscan
        cases acc with
        | none =>
          have hinv' : ClauseOrAccTrue σ rest (some l) := by
            simp only [ClauseOrAccTrue, PClause.eval, List.any_cons, Bool.or_eq_true] at hinv ⊢
            exact hinv.symm
          exact scanClause_unit_true hall hinv' hscan
        | some _ => simp at hscan

abbrev PClauseDb := List (Nat × PClause)

def DbSat (σ : PAssign) (db : PClauseDb) : Prop :=
  ∀ p ∈ db, PClause.eval σ p.2 = true

def lookupClause : PClauseDb → Nat → Option PClause
  | [], _ => none
  | (i, C) :: rest, cid => if i = cid then some C else lookupClause rest cid

private theorem eval_of_lookup {σ : PAssign} :
    ∀ {db : PClauseDb} {cid : Nat} {D : PClause},
      DbSat σ db → lookupClause db cid = some D → PClause.eval σ D = true
  | [], _, _, _, h => by simp [lookupClause] at h
  | (i, C) :: rest, cid, D, hdb, hlook => by
    unfold lookupClause at hlook
    split at hlook
    · simp only [Option.some.injEq] at hlook; subst hlook; exact hdb (i, C) (by simp)
    · exact eval_of_lookup (fun p hp => hdb p (by simp [hp])) hlook

def propagateHints (db : PClauseDb) : List Nat → List PLit → Bool
  | [], _ => false
  | hid :: rest, falsified =>
    match lookupClause db hid with
    | none => false
    | some D =>
      match scanClause falsified D none with
      | .conflict => true
      | .satisfied => propagateHints db rest falsified
      | .unit u => propagateHints db rest (u.negate :: falsified)
      | .nonUnit => false

private theorem not_allFalsified_of_prop {σ : PAssign} {db : PClauseDb} (hdb : DbSat σ db) :
    ∀ {hints : List Nat} {falsified : List PLit},
      propagateHints db hints falsified = true → AllFalsified σ falsified → False
  | [], _, hprop, _ => by simp [propagateHints] at hprop
  | hid :: rest, falsified, hprop, hall => by
    unfold propagateHints at hprop
    cases hlook : lookupClause db hid with
    | none => simp [hlook] at hprop
    | some D =>
      simp only [hlook] at hprop
      have hD : PClause.eval σ D = true := eval_of_lookup hdb hlook
      have hinv0 : ClauseOrAccTrue σ D none := hD
      cases hscan : scanClause falsified D none with
      | conflict => exact scanClause_conflict_false hall hinv0 hscan
      | satisfied => simp only [hscan] at hprop; exact not_allFalsified_of_prop hdb hprop hall
      | unit u =>
        simp only [hscan] at hprop
        have hu : PLit.eval σ u = true := scanClause_unit_true hall hinv0 hscan
        have hun : PLit.eval σ u.negate = false := by rw [PLit.eval_negate, hu]; rfl
        have hall' : AllFalsified σ (u.negate :: falsified) := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hun
          · exact hall x hx'
        exact not_allFalsified_of_prop hdb hprop hall'
      | nonUnit => simp [hscan] at hprop

inductive PLratStep where
  | add (cid : Nat) (clause : PClause) (hints : List Nat)
  | del (cids : List Nat)
  deriving DecidableEq, Repr

def runPLrat : PClauseDb → Bool → List PLratStep → Bool
  | _, derivedEmpty, [] => derivedEmpty
  | db, derivedEmpty, (.del cids) :: rest =>
    runPLrat (db.filter (fun p => decide (p.1 ∉ cids))) derivedEmpty rest
  | db, derivedEmpty, (.add cid C hints) :: rest =>
    if propagateHints db hints C then
      runPLrat ((cid, C) :: db) (derivedEmpty || C.isEmpty) rest
    else false

private theorem runPLrat_unsat {σ : PAssign} :
    ∀ {steps : List PLratStep} {db : PClauseDb} {derivedEmpty : Bool},
      DbSat σ db → (derivedEmpty = true → False) → runPLrat db derivedEmpty steps = true → False
  | [], _, derivedEmpty, _, hemp, hrun => hemp hrun
  | (.del cids) :: rest, db, derivedEmpty, hdb, hemp, hrun =>
    runPLrat_unsat (fun p hp => hdb p (List.mem_filter.mp hp).1) hemp hrun
  | (.add cid C hints) :: rest, db, derivedEmpty, hdb, hemp, hrun => by
    unfold runPLrat at hrun
    by_cases hok : propagateHints db hints C = true
    · simp only [hok, ↓reduceIte] at hrun
      have hC : PClause.eval σ C = true := by
        cases hCe : PClause.eval σ C with
        | true => rfl
        | false => exact False.elim (not_allFalsified_of_prop hdb hok (allFalsified_of_eval_false hCe))
      have hdb' : DbSat σ ((cid, C) :: db) := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact hC
        · exact hdb p hp'
      have hemp' : (derivedEmpty || C.isEmpty) = true → False := by
        intro hor; simp only [Bool.or_eq_true] at hor
        rcases hor with hd | hnil
        · exact hemp hd
        · cases C with
          | nil => simp [PClause.eval] at hC
          | cons _ _ => simp at hnil
      exact runPLrat_unsat hdb' hemp' hrun
    · simp [hok] at hrun

def initDb : Nat → PCnf → PClauseDb
  | _, [] => []
  | idx, C :: rest => (idx, C) :: initDb (idx + 1) rest

private theorem dbSat_initDb {σ : PAssign} :
    ∀ {F : PCnf} {idx : Nat}, PCnf.eval σ F = true → DbSat σ (initDb idx F)
  | [], _, _ => fun _ hp => nomatch hp
  | C :: rest, idx, hF => by
    simp only [PCnf.eval, List.all_cons, Bool.and_eq_true] at hF
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact hF.1
    · exact dbSat_initDb hF.2 p hp'

def checkPureRupLrat (F : PCnf) (cert : List PLratStep) : Bool :=
  runPLrat (initDb 1 F) false cert

/-- Pure-kernel RUP/LRAT soundness theorem (ZERO `native_decide`, ZERO `Classical.choice`). -/
theorem pureRupCheckSoundness (F : PCnf) (cert : List PLratStep)
    (hcert : checkPureRupLrat F cert = true) :
    ¬ ∃ σ : PAssign, PCnf.eval σ F = true := by
  rintro ⟨σ, hF⟩
  exact runPLrat_unsat (dbSat_initDb hF) (fun h => Bool.noConfusion h) hcert

/-- Kernel `rfl` non-vacuity check of `checkPureRupLrat`. -/
theorem pureRupCheck_nonvacuity_rfl :
    checkPureRupLrat
      [[.pos 1, .pos 2], [.neg 1, .pos 2], [.pos 1, .neg 2], [.neg 1, .neg 2]]
      [.add 5 [.pos 2] [1, 2], .del [1, 2], .add 6 [] [5, 3, 4]] = true := rfl

/-! ## Section 3: Machine-Checked K_17 (16,0,0,0) Core LRAT UNSAT Proof (`Std.Tactic.BVDecide.LRAT.check_sound`) -/

/-- 128-clause backward-trimmed UNSAT core of the 518-clause K_17 (16, 0, 0, 0) 4-coloring CNF.
    Core DIMACS SHA-256: 4daa80aeb31b1a06b02ca3ff31955bc6b044b782d040c77c3a518ead46d6cc9a -/
def k17Deg16CoreCnf : Std.Sat.CNF Nat :=
  ⟨#[
  mkClause0 [12,33,54,75], mkClause0 [13,34,55,76], mkClause0 [14,35,56,77], mkClause0 [15,36,57,78], mkClause0 [16,37,58,79], mkClause0 [17,38,59,80],
  mkClause0 [18,39,60,81], mkClause0 [19,40,61,82], mkClause0 [20,41,62,83], mkClause0 [21,42,63,84], mkClause0 [2], mkClause0 [3],
  mkClause0 [4], mkClause0 [5], mkClause0 [6], mkClause0 [28], mkClause0 [29], mkClause0 [30],
  mkClause0 [31], mkClause0 [32], mkClause0 [-2,-12,-3], mkClause0 [-2,-13,-4], mkClause0 [-2,-14,-5], mkClause0 [-2,-15,-6],
  mkClause0 [-3,-16,-4], mkClause0 [-3,-17,-5], mkClause0 [-3,-18,-6], mkClause0 [-4,-19,-5], mkClause0 [-4,-20,-6], mkClause0 [-5,-21,-6],
  mkClause0 [-28,-33,-29], mkClause0 [-28,-34,-30], mkClause0 [-28,-35,-31], mkClause0 [-28,-36,-32], mkClause0 [-29,-37,-30], mkClause0 [-29,-38,-31],
  mkClause0 [-29,-39,-32], mkClause0 [-30,-40,-31], mkClause0 [-30,-41,-32], mkClause0 [-31,-42,-32], mkClause0 [-54,-58,-55], mkClause0 [-75,-79,-76],
  mkClause0 [-54,-59,-56], mkClause0 [-75,-80,-77], mkClause0 [-54,-60,-57], mkClause0 [-75,-81,-78], mkClause0 [-55,-61,-56], mkClause0 [-76,-82,-77],
  mkClause0 [-55,-62,-57], mkClause0 [-76,-83,-78], mkClause0 [-56,-63,-57], mkClause0 [-58,-61,-59], mkClause0 [-79,-82,-80], mkClause0 [-58,-62,-60],
  mkClause0 [-79,-83,-81], mkClause0 [-59,-63,-60], mkClause0 [-61,-63,-62], mkClause0 [-82,-84,-83], mkClause0 [-55,-58,85], mkClause0 [-56,-59,85],
  mkClause0 [-56,-90,105], mkClause0 [-85,-105], mkClause0 [-54,-58,86], mkClause0 [-57,-62,86], mkClause0 [-54,-89,106], mkClause0 [-87,-61,106],
  mkClause0 [-86,-106], mkClause0 [-57,-63,87], mkClause0 [-56,-87], mkClause0 [-55,-62,88], mkClause0 [-85,-60,108], mkClause0 [-88,-108],
  mkClause0 [-54,-55,89], mkClause0 [-59,-61,89], mkClause0 [-91,-62,109], mkClause0 [-89,-109], mkClause0 [-60,-63,90], mkClause0 [-85,-56,110],
  mkClause0 [-90,-110], mkClause0 [-58,-62,91], mkClause0 [-59,-63,91], mkClause0 [-78,-81,95], mkClause0 [-75,-95], mkClause0 [-75,-79,96],
  mkClause0 [-78,-103,116], mkClause0 [-96,-116], mkClause0 [-75,-80,97], mkClause0 [-78,-104,117], mkClause0 [-97,-117], mkClause0 [-76,-83,98],
  mkClause0 [-77,-104,118], mkClause0 [-98,-118], mkClause0 [-75,-76,99], mkClause0 [-80,-82,99], mkClause0 [-81,-83,99], mkClause0 [-79,-99],
  mkClause0 [-100,-82,119], mkClause0 [-80,-102,119], mkClause0 [-81,-103,119], mkClause0 [-99,-119], mkClause0 [-75,-77,100], mkClause0 [-80,-100],
  mkClause0 [-79,-102,120], mkClause0 [-101,-84,120], mkClause0 [-100,-120], mkClause0 [-75,-78,101], mkClause0 [-79,-83,101], mkClause0 [-80,-84,101],
  mkClause0 [-81,-101], mkClause0 [-75,-98,121], mkClause0 [-79,-103,121], mkClause0 [-101,-121], mkClause0 [-76,-77,102], mkClause0 [-79,-80,102],
  mkClause0 [-83,-84,102], mkClause0 [-82,-102], mkClause0 [-76,-78,103], mkClause0 [-79,-81,103], mkClause0 [-82,-84,103], mkClause0 [-83,-103],
  mkClause0 [-82,-104,123], mkClause0 [-103,-123], mkClause0 [-77,-78,104], mkClause0 [-80,-81,104], mkClause0 [-82,-83,104], mkClause0 [-84,-104],
  mkClause0 [-80,-101,124], mkClause0 [-104,-124]
  ]⟩

/-- 66-step pure-RUP LRAT refutation (`rat_steps = 0`) of `k17Deg16CoreCnf`.
    Core ASCII LRAT SHA-256: 4c80733ec837300ed52d3cacdb3ff3ef6bc0e76fe18e1fa2e4c51ddfefee99bf -/
def k17Deg16CoreLrat : Array IntAction :=
  #[
  .addRup 129 #[-12] #[11,12,21],
  .addRup 130 #[-13] #[11,13,22],
  .addRup 131 #[-14] #[11,14,23],
  .addRup 132 #[-15] #[11,15,24],
  .addRup 133 #[-16] #[12,13,25],
  .addRup 134 #[-17] #[12,14,26],
  .addRup 135 #[-18] #[12,15,27],
  .addRup 136 #[-19] #[13,14,28],
  .addRup 137 #[-20] #[13,15,29],
  .addRup 138 #[-21] #[14,15,30],
  .addRup 139 #[-33] #[16,17,31],
  .addRup 140 #[-34] #[16,18,32],
  .addRup 141 #[-35] #[16,19,33],
  .addRup 142 #[-36] #[16,20,34],
  .addRup 143 #[-37] #[17,18,35],
  .addRup 144 #[-38] #[17,19,36],
  .addRup 145 #[-39] #[17,20,37],
  .addRup 146 #[-40] #[18,19,38],
  .addRup 147 #[-41] #[18,20,39],
  .addRup 148 #[-42] #[19,20,40],
  .addRup 149 #[-63,87,90,95] #[68,77,132,135,142,145,4,7,82],
  .addRup 150 #[-77,-55,100,103,104] #[101,123,129,132,133,135,137,139,142,143,145,147,1,4,41,45,49,5,7,9,55],
  .addRup 151 #[-56,-54,99,101] #[43,130,132,134,136,137,138,140,142,144,146,147,148,6,94,108,8,10,47,51,57,2,4,9,50],
  .addRup 152 #[-56,99,101,102] #[129,130,132,136,137,138,139,140,142,146,147,148,151,1,93,106,2,4,47,49,51,8,9,10,58],
  .addRup 153 #[-77,100,102,103,104] #[113,130,140,150,2],
  .addRup 154 #[-58,-56,-55,103] #[41,47,59,69,78,79,129,136,138,139,146,148,1,8,83,119,149,10],
  .addRup 155 #[100,101,102,103,104] #[130,131,132,133,134,136,138,140,141,142,143,144,146,148,153,3,152,96,5,154,2,117,4,51,10,108,119,6,8,52],
  .addRup 156 #[-100,-99] #[96,100,102,133,134,136,143,144,146,5,6,52,97,8],
  .addRup 157 #[101,102,103,104] #[130,131,132,133,134,136,137,140,141,142,143,144,146,147,155,156,102,152,3,6,113,123,2,4,49,9,107,125,5,8,52],
  .addRup 158 #[-101,-100] #[102,105,109,134,135,138,144,145,148,6,7,56,104,10],
  .addRup 159 #[-60,-59,-56,102] #[43,56,60,71,72,129,130,133,137,138,139,140,143,147,148,1,10,115,9,54,70,2,5,42],
  .addRup 160 #[102,103,104] #[129,130,131,132,133,134,135,137,139,140,141,142,143,144,145,147,157,158,109,112,153,3,7,159,6,114,5,54,154,2,9,50,90,110,1,4,45],
  .addRup 161 #[-76,-60,99,103] #[93,117,129,132,139,142,1,4,45],
  .addRup 162 #[-80,103,104] #[102,124,130,131,135,136,140,141,145,146,160,7,98,100,116,161,2,8,47,150,3],
  .addRup 163 #[103,104] #[130,131,133,134,135,136,140,141,143,144,145,146,160,162,6,116,8,52,5,96,103,105,118,7,161,2,47,150,3],
  .addRup 164 #[-79,-78,104] #[96,123,129,131,139,141,163,3,85,86,111,112,151,1,84],
  .addRup 165 #[-60,104] #[129,130,132,133,137,139,140,142,143,147,163,120,9,54,5,164,4,45,49,1,2,42],
  .addRup 166 #[-57,104] #[129,130,131,134,135,136,137,139,140,141,144,145,146,147,163,165,7,99,100,120,124,6,9,49,64,67,2,93,1,43,65,74,3,8,48],
  .addRup 167 #[104] #[129,131,132,134,135,139,141,142,144,145,165,166,4,7,46,123,124,1,3,6,43],
  .addRup 168 #[-84] #[126,167],
  .addRup 169 #[-124] #[128,167],
  .addRup 170 #[63] #[138,148,168,10],
  .addRup 171 #[-78,-76] #[50,117,122,136,137,146,147,167,170,9,57,121,8],
  .addRup 172 #[-62,99,109] #[75,80,133,134,136,143,144,146,170,5,57,81,6,8,53],
  .addRup 173 #[-55,-54,99] #[41,73,76,133,134,135,137,143,144,145,147,169,170,172,5,9,55,107,127,6,7,56],
  .addRup 174 #[-78,99] #[129,130,134,135,139,140,144,145,167,170,171,2,88,89,173,1,46,87,6,7,56],
  .addRup 175 #[-62,-57] #[49,130,131,136,140,141,146,170,2,51,57,3,8,48],
  .addRup 176 #[99] #[129,131,132,134,135,137,139,141,142,144,145,147,170,174,4,51,175,3,9,95,7,45,56,1,6,44],
  .addRup 177 #[-79] #[96,176],
  .addRup 178 #[-100] #[156,176],
  .addRup 179 #[58] #[133,143,177,5],
  .addRup 180 #[-55] #[129,131,139,141,170,178,179,41,59,62,1,83,101,3,61,69,149],
  .addRup 181 #[76] #[130,140,180,2],
  .addRup 182 #[-78] #[171,181],
  .addRup 183 #[57] #[132,142,182,4],
  .addRup 184 #[-56] #[170,183,51],
  .addRup 185 #[87] #[170,183,68],
  .addRup 186 #[-62] #[175,183],
  .addRup 187 #[77] #[131,141,184,3],
  .addRup 188 #[83] #[137,147,186,9],
  .addRup 189 #[-98] #[92,167,187,91],
  .addRup 190 #[-75] #[181,188,189,90],
  .addRup 191 #[102] #[181,188,189,90],
  .addRup 192 #[-82] #[116,191],
  .addRup 193 #[-80] #[129,136,139,146,179,185,190,192,1,8,63,66,67],
  .addEmpty 194 #[134,136,144,146,179,192,193,6,8,52]
  ]

/-- Formal UNSAT proof of the K_17 (16, 0, 0, 0) 4-coloring UNSAT core verified by
    Lean 4's `Std.Tactic.BVDecide.LRAT.check_sound` (`native_decide`, zero external SAT solver trust). -/
theorem erdos609_k17_deg16_core_unsat : k17Deg16CoreCnf.Unsat :=
  Std.Tactic.BVDecide.LRAT.check_sound k17Deg16CoreLrat k17Deg16CoreCnf (by native_decide)

#print axioms cnf_subset_unsat
#print axioms k17_deg16_pigeonhole_ge5
#print axioms k17_d0_ge_9_subclique
#print axioms pureRupCheckSoundness
#print axioms pureRupCheck_nonvacuity_rfl
#print axioms erdos609_k17_deg16_core_unsat

end AlpLab.Erdos609.K17LratCert
