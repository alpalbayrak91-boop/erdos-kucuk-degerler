/-!
# OEIS Dual-Referee COI=0 & Metadata Integrity Gate Soundness (Pure-Init Lean 4.36.0)

Meta-Audit Formalization for `KONU-3-LEAN4-META-DENETIM` / `FLEX-202612051817-476C33`
(auditing `BLG-D56BFE42`, commit `0be419194551`, `OEIS-81757-B326F6-1..4`).

## Scope: What This File Proves vs. What It Does Not Prove
- **Universally proved (Pure-Init Lean 4.36.0, `--trust=0 -DwarningAsError=true`,
  no `sorry`, no custom `axiom`):**
  1. `checkDualApproval_sound` & `checkDualApproval_complete`:
     Exact equivalence (`checkDualApproval c r1 r2 = true <-> ValidDualApproval c r1 r2`)
     for arbitrary candidate records `c` and referee records `r1`, `r2`, enforcing:
     - `INV-COI-01`: Producer account differs from both referee accounts.
     - `INV-COI-02`: Carbon and Neon referee accounts are distinct (`r1.account != r2.account`),
       and their families are strictly `carbon` and `neon`.
     - `INV-MODEL-01`: Both referees report non-empty, non-`"bilinmiyor"` model names,
       non-empty justification (`gerekce`), exit code `0`, `oeisMatches = 0`, and `approved = true`.
     - `INV-OFFSET-01`: Stored candidate offset equals declared domain offset (`c.storedOffset = c.declaredOffset`).
  2. Individual violation rejection theorems (`self_review_rejected`,
     `same_account_dual_family_rejected`, `unknown_model_rejected`,
     `empty_reason_rejected`, `offset_mismatch_rejected`).
  3. Explicit counterexamples for the live `FLEX-202612051817-476C33` / `OEIS-81757-B326F6-1..4`
     audit findings (`flex_476c33_self_assignment_rejected`,
     `oeis_81757_b326f6_live_pg17_rejected`) and a non-vacuity witness
     (`oeis_81757_b326f6_repaired_accepted`).
- **Not proved in this file:**
  Live PostgreSQL I/O and Python AST scanning; those are verified in
  `tools/k3_oeis_referee_coi_integrity_auditor.py` and
  `tests/test_k3_oeis_referee_coi_integrity_auditor.py`.
-/

namespace Konu3OeisDualRefereeCoiGate

inductive RefereeFamily where
  | carbon
  | neon
  deriving DecidableEq, Repr

structure CandidateRecord where
  candidateId : String
  producerAccount : String
  storedOffset : Nat
  declaredOffset : Nat
  deriving DecidableEq, Repr

structure RefereeRecord where
  refereeId : Nat
  family : RefereeFamily
  modelName : String
  account : String
  exitCode : Nat
  oeisMatches : Nat
  approved : Bool
  reason : String
  deriving DecidableEq, Repr

def validModelName (m : String) : Prop :=
  m ≠ "" ∧ m ≠ "bilinmiyor"

def validRefereeRecord (r : RefereeRecord) (expectedFamily : RefereeFamily) : Prop :=
  r.family = expectedFamily ∧
  validModelName r.modelName ∧
  r.account ≠ "" ∧
  r.exitCode = 0 ∧
  r.oeisMatches = 0 ∧
  r.approved = true ∧
  r.reason ≠ ""

def ValidDualApproval (c : CandidateRecord) (rC rN : RefereeRecord) : Prop :=
  c.producerAccount ≠ "" ∧
  c.storedOffset = c.declaredOffset ∧
  validRefereeRecord rC RefereeFamily.carbon ∧
  validRefereeRecord rN RefereeFamily.neon ∧
  c.producerAccount ≠ rC.account ∧
  c.producerAccount ≠ rN.account ∧
  rC.account ≠ rN.account

def checkModelName (m : String) : Bool :=
  (m != "") && (m != "bilinmiyor")

def checkRefereeRecord (r : RefereeRecord) (expectedFamily : RefereeFamily) : Bool :=
  (r.family == expectedFamily) &&
  checkModelName r.modelName &&
  (r.account != "") &&
  (r.exitCode == 0) &&
  (r.oeisMatches == 0) &&
  r.approved &&
  (r.reason != "")

def checkDualApproval (c : CandidateRecord) (rC rN : RefereeRecord) : Bool :=
  (c.producerAccount != "") &&
  (c.storedOffset == c.declaredOffset) &&
  checkRefereeRecord rC RefereeFamily.carbon &&
  checkRefereeRecord rN RefereeFamily.neon &&
  (c.producerAccount != rC.account) &&
  (c.producerAccount != rN.account) &&
  (rC.account != rN.account)

private theorem bne_eq_true_iff_ne {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = true) ↔ a ≠ b := by
  simp [bne]

private theorem checkModelName_iff (m : String) :
    checkModelName m = true ↔ validModelName m := by
  unfold checkModelName validModelName
  simp [Bool.and_eq_true, bne]

private theorem checkRefereeRecord_iff (r : RefereeRecord) (expectedFamily : RefereeFamily) :
    checkRefereeRecord r expectedFamily = true ↔ validRefereeRecord r expectedFamily := by
  unfold checkRefereeRecord validRefereeRecord
  simp [Bool.and_eq_true, checkModelName_iff, bne, and_assoc]

/-- Theorem 1 (Soundness & Completeness): Boolean gate matches `ValidDualApproval` iff. -/
theorem checkDualApproval_iff (c : CandidateRecord) (rC rN : RefereeRecord) :
    checkDualApproval c rC rN = true ↔ ValidDualApproval c rC rN := by
  unfold checkDualApproval ValidDualApproval
  simp [Bool.and_eq_true, checkRefereeRecord_iff, bne, and_assoc]

/-- Theorem 2 (Soundness): Passing `checkDualApproval` guarantees all 4 invariants. -/
theorem checkDualApproval_sound (c : CandidateRecord) (rC rN : RefereeRecord)
    (h : checkDualApproval c rC rN = true) :
    ValidDualApproval c rC rN :=
  (checkDualApproval_iff c rC rN).mp h

/-- Theorem 3 (INV-COI-01): Producer self-review in either slot is strictly rejected. -/
theorem self_review_carbon_rejected (c : CandidateRecord) (rC rN : RefereeRecord)
    (hself : c.producerAccount = rC.account) :
    checkDualApproval c rC rN = false := by
  cases h : checkDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.2.1 hself)

theorem self_review_neon_rejected (c : CandidateRecord) (rC rN : RefereeRecord)
    (hself : c.producerAccount = rN.account) :
    checkDualApproval c rC rN = false := by
  cases h : checkDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.2.2.1 hself)

/-- Theorem 4 (INV-COI-02): Same account casting both Carbon and Neon votes is rejected. -/
theorem same_account_dual_family_rejected (c : CandidateRecord) (rC rN : RefereeRecord)
    (hsame : rC.account = rN.account) :
    checkDualApproval c rC rN = false := by
  cases h : checkDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.2.2.2 hsame)

/-- Theorem 5 (INV-MODEL-01): Unknown model `"bilinmiyor"` in Carbon slot is rejected. -/
theorem unknown_carbon_model_rejected (c : CandidateRecord) (rC rN : RefereeRecord)
    (hunk : rC.modelName = "bilinmiyor") :
    checkDualApproval c rC rN = false := by
  cases h : checkDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.1.2.1.2 hunk)

/-- Theorem 6 (INV-MODEL-01): Empty justification `""` in Carbon slot is rejected. -/
theorem empty_carbon_reason_rejected (c : CandidateRecord) (rC rN : RefereeRecord)
    (hempty : rC.reason = "") :
    checkDualApproval c rC rN = false := by
  cases h : checkDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.1.2.2.2.2.2.2 hempty)

/-- Theorem 7 (INV-OFFSET-01): Offset mismatch (`storedOffset != declaredOffset`) is rejected. -/
theorem offset_mismatch_rejected (c : CandidateRecord) (rC rN : RefereeRecord)
    (hneq : c.storedOffset ≠ c.declaredOffset) :
    checkDualApproval c rC rN = false := by
  cases h : checkDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkDualApproval_sound c rC rN h
    exact False.elim (hneq hv.2.1)

/-- Live PG17 snapshot of `OEIS-81757-B326F6-1` as audited on 2026-12-05. -/
def liveCandidateOEIS1 : CandidateRecord :=
  { candidateId := "OEIS-81757-B326F6-1"
  , producerAccount := "mahokardas1@gmail.com"
  , storedOffset := 1
  , declaredOffset := 3 }

def liveCarbonRow329 : RefereeRecord :=
  { refereeId := 329
  , family := RefereeFamily.carbon
  , modelName := "bilinmiyor"
  , account := "alpess758@gmail.com"
  , exitCode := 0
  , oeisMatches := 0
  , approved := true
  , reason := "" }

def liveNeonRow339 : RefereeRecord :=
  { refereeId := 339
  , family := RefereeFamily.neon
  , modelName := "Gemini"
  , account := "alpess758@gmail.com"
  , exitCode := 0
  , oeisMatches := 0
  , approved := true
  , reason := "COI=0 Neon clean-room verifier n=3..15 1083444 extensions matched" }

/-- Theorem 8 (Live Audit Counterexample): Live `OEIS-81757-B326F6-1` fails the gate. -/
theorem oeis_81757_b326f6_live_pg17_rejected :
    checkDualApproval liveCandidateOEIS1 liveCarbonRow329 liveNeonRow339 = false :=
  same_account_dual_family_rejected liveCandidateOEIS1 liveCarbonRow329 liveNeonRow339 rfl

/-- Theorem 9 (Self-Assignment Counterexample): `mahokardas1` cannot referee its own candidate. -/
def selfAssignedNeonRow : RefereeRecord :=
  { refereeId := 999
  , family := RefereeFamily.neon
  , modelName := "Gemini"
  , account := "mahokardas1@gmail.com"
  , exitCode := 0
  , oeisMatches := 0
  , approved := true
  , reason := "Self-check attempt" }

theorem flex_476c33_self_assignment_rejected (rC : RefereeRecord) :
    checkDualApproval liveCandidateOEIS1 rC selfAssignedNeonRow = false :=
  self_review_neon_rejected liveCandidateOEIS1 rC selfAssignedNeonRow rfl

/-- Theorem 10 (Non-Vacuity Witness): Repaired candidate with genuine Carbon referee passes. -/
def repairedCandidateOEIS1 : CandidateRecord :=
  { candidateId := "OEIS-81757-B326F6-1"
  , producerAccount := "mahokardas1@gmail.com"
  , storedOffset := 3
  , declaredOffset := 3 }

def genuineCarbonRow : RefereeRecord :=
  { refereeId := 401
  , family := RefereeFamily.carbon
  , modelName := "Claude"
  , account := "carbon_referee_coi0@alplab"
  , exitCode := 0
  , oeisMatches := 0
  , approved := true
  , reason := "Independent Carbon clean-room recomputation of MB_C(3..15) matched 13/13 terms" }

theorem oeis_81757_b326f6_repaired_accepted :
    checkDualApproval repairedCandidateOEIS1 genuineCarbonRow liveNeonRow339 = true := by
  decide

theorem oeis_81757_b326f6_repaired_valid :
    ValidDualApproval repairedCandidateOEIS1 genuineCarbonRow liveNeonRow339 :=
  checkDualApproval_sound repairedCandidateOEIS1 genuineCarbonRow liveNeonRow339
    oeis_81757_b326f6_repaired_accepted

#print axioms checkDualApproval_iff
#print axioms checkDualApproval_sound
#print axioms self_review_carbon_rejected
#print axioms self_review_neon_rejected
#print axioms same_account_dual_family_rejected
#print axioms unknown_carbon_model_rejected
#print axioms empty_carbon_reason_rejected
#print axioms offset_mismatch_rejected
#print axioms oeis_81757_b326f6_live_pg17_rejected
#print axioms flex_476c33_self_assignment_rejected
#print axioms oeis_81757_b326f6_repaired_accepted
#print axioms oeis_81757_b326f6_repaired_valid

end Konu3OeisDualRefereeCoiGate
