/-
  Konu3OeisRevocationAndOffsetMigrationSoundness.lean
  Formal verification (Lean 4.36.0, zero sorry, zero custom axioms) of the PG17 OEIS
  fake-Carbon referee revocation, COI=0 cross-family separation, and offset normalization
  migration state machine for OEIS-81757-B326F6-1..4 (hakem_id=329..332, ofset=1->3).
-/

namespace Konu3OeisMigration

inductive CandidateStatus where
  | bekliyor
  | neonOnay
  | carbonOnay
  | ikiliOnayli
  deriving DecidableEq, Repr

structure RefereeRow where
  hakemId : Nat
  isCarbon : Bool
  accountId : Nat
  modelIsKnown : Bool
  modelIsTrueClaude : Bool
  reasonNonEmpty : Bool
  approved : Bool
  deriving DecidableEq, Repr

structure CandidateRow where
  producerAccount : Nat
  status : CandidateStatus
  dbOffset : Nat
  parsedTanimOffset : Option Nat
  carbonRef : Option RefereeRow
  neonRef : Option RefereeRow
  deriving DecidableEq, Repr

def validCarbonRef (producer : Nat) (r : RefereeRow) : Bool :=
  r.isCarbon &&
  r.approved &&
  r.modelIsKnown &&
  r.modelIsTrueClaude &&
  r.reasonNonEmpty &&
  (r.accountId != producer)

def validNeonRef (producer : Nat) (r : RefereeRow) : Bool :=
  (!r.isCarbon) &&
  r.approved &&
  r.modelIsKnown &&
  r.reasonNonEmpty &&
  (r.accountId != producer)

def validDualApproval (c : CandidateRow) : Bool :=
  match c.carbonRef, c.neonRef with
  | some rC, some rN =>
      validCarbonRef c.producerAccount rC &&
      validNeonRef c.producerAccount rN &&
      (rC.accountId != rN.accountId)
  | _, _ => false

def normalizeOffset (dbOff : Nat) (parsedOff : Option Nat) : Nat :=
  match parsedOff with
  | some off => off
  | none => dbOff

def keepValidCarbon (producer : Nat) (optC : Option RefereeRow) : Option RefereeRow :=
  match optC with
  | some rC => if validCarbonRef producer rC then some rC else none
  | none => none

def keepValidNeon (producer : Nat) (optN : Option RefereeRow) : Option RefereeRow :=
  match optN with
  | some rN => if validNeonRef producer rN then some rN else none
  | none => none

def recomputeStatus (optC optN : Option RefereeRow) : CandidateStatus :=
  match optC, optN with
  | some rC, some rN =>
      if rC.accountId != rN.accountId then .ikiliOnayli else .neonOnay
  | none, some _ => .neonOnay
  | some _, none => .carbonOnay
  | none, none => .bekliyor

def revokeAndMigrate (c : CandidateRow) : CandidateRow :=
  let c' := keepValidCarbon c.producerAccount c.carbonRef
  let n' := keepValidNeon c.producerAccount c.neonRef
  let cFinal :=
    match c', n' with
    | some rC, some rN => if rC.accountId != rN.accountId then some rC else none
    | _, _ => c'
  {
    producerAccount := c.producerAccount
    status := recomputeStatus cFinal n'
    dbOffset := normalizeOffset c.dbOffset c.parsedTanimOffset
    parsedTanimOffset := c.parsedTanimOffset
    carbonRef := cFinal
    neonRef := n'
  }

theorem normalizeOffset_idempotent (dbOff : Nat) (parsedOff : Option Nat) :
    normalizeOffset (normalizeOffset dbOff parsedOff) parsedOff = normalizeOffset dbOff parsedOff := by
  cases parsedOff <;> rfl

-- INV-REV-01: Full migration idempotence
theorem migrate_idempotent (c : CandidateRow) :
    revokeAndMigrate (revokeAndMigrate c) = revokeAndMigrate c := by
  rcases c with ⟨p, st, dbOff, pOff, optC, optN⟩
  cases optC with
  | none =>
    cases optN with
    | none =>
      simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, normalizeOffset_idempotent]
    | some rN =>
      cases hN : validNeonRef p rN <;>
        simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hN, normalizeOffset_idempotent]
  | some rC =>
    cases optN with
    | none =>
      cases hC : validCarbonRef p rC <;>
        simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, normalizeOffset_idempotent]
    | some rN =>
      cases hC : validCarbonRef p rC <;> cases hN : validNeonRef p rN
      · simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, hN, normalizeOffset_idempotent]
      · simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, hN, normalizeOffset_idempotent]
      · simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, hN, normalizeOffset_idempotent]
      · by_cases hEq : rC.accountId = rN.accountId <;>
          simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, hN, hEq, normalizeOffset_idempotent]

-- INV-REV-02: Zero false-positive revocation on valid dual-approved rows with matching offset
theorem migrate_preserves_valid_ikili (c : CandidateRow)
    (hDual : validDualApproval c = true)
    (hSt : c.status = .ikiliOnayli)
    (hOff : c.parsedTanimOffset = some c.dbOffset) :
    revokeAndMigrate c = c := by
  rcases c with ⟨p, st, dbOff, pOff, optC, optN⟩
  simp only at hSt hOff
  subst hSt; subst hOff
  cases optC with
  | none => simp [validDualApproval] at hDual
  | some rC =>
    cases optN with
    | none => simp [validDualApproval] at hDual
    | some rN =>
      simp only [validDualApproval, Bool.and_eq_true, bne_iff_ne] at hDual
      rcases hDual with ⟨⟨hC, hN⟩, hNe⟩
      simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, normalizeOffset, hC, hN, hNe]

-- INV-REV-03: Post-migration IKILI_ONAYLI strictly implies full validDualApproval
theorem migrate_ikili_implies_validDualApproval (c : CandidateRow)
    (hSt : (revokeAndMigrate c).status = .ikiliOnayli) :
    validDualApproval (revokeAndMigrate c) = true := by
  rcases c with ⟨p, st, dbOff, pOff, optC, optN⟩
  cases optC with
  | none =>
    cases optN with
    | none => simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus] at hSt
    | some rN =>
      cases hN : validNeonRef p rN <;>
        simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hN] at hSt
  | some rC =>
    cases optN with
    | none =>
      cases hC : validCarbonRef p rC <;>
        simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC] at hSt
    | some rN =>
      cases hC : validCarbonRef p rC <;> cases hN : validNeonRef p rN
      · simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, hN] at hSt
      · simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, hN] at hSt
      · simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, hN] at hSt
      · by_cases hEq : rC.accountId = rN.accountId
        · simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hC, hN, hEq] at hSt
        · simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, validDualApproval, hC, hN, hEq]

-- INV-REV-04: Fake Carbon + Valid Neon deterministically downgrades to NEON_ONAY
theorem migrate_downgrades_fake_carbon_with_valid_neon (c : CandidateRow) (rC rN : RefereeRow)
    (hC : c.carbonRef = some rC)
    (hN : c.neonRef = some rN)
    (hBadC : validCarbonRef c.producerAccount rC = false)
    (hGoodN : validNeonRef c.producerAccount rN = true) :
    (revokeAndMigrate c).status = .neonOnay ∧
    (revokeAndMigrate c).carbonRef = none ∧
    (revokeAndMigrate c).neonRef = some rN := by
  rcases c with ⟨p, st, dbOff, pOff, optC, optN⟩
  simp only at hC hN hBadC hGoodN
  subst hC; subst hN
  simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hBadC, hGoodN]

-- INV-REV-05: Same-account dual-family (rC.accountId = rN.accountId) can never stay IKILI_ONAYLI
theorem migrate_blocks_same_account_dual_family (c : CandidateRow) (rC rN : RefereeRow)
    (hC : c.carbonRef = some rC)
    (hN : c.neonRef = some rN)
    (hSame : rC.accountId = rN.accountId) :
    (revokeAndMigrate c).status ≠ .ikiliOnayli := by
  rcases c with ⟨p, st, dbOff, pOff, optC, optN⟩
  simp only at hC hN
  subst hC; subst hN
  cases hVC : validCarbonRef p rC <;> cases hVN : validNeonRef p rN <;>
    simp [revokeAndMigrate, keepValidCarbon, keepValidNeon, recomputeStatus, hVC, hVN, hSame]

-- INV-REV-06: Offset parity postconditions
theorem migrate_offset_parity (c : CandidateRow) (off : Nat)
    (hOff : c.parsedTanimOffset = some off) :
    (revokeAndMigrate c).dbOffset = off := by
  simp [revokeAndMigrate, normalizeOffset, hOff]

theorem migrate_offset_preserves_when_none (c : CandidateRow)
    (hOff : c.parsedTanimOffset = none) :
    (revokeAndMigrate c).dbOffset = c.dbOffset := by
  simp [revokeAndMigrate, normalizeOffset, hOff]

-- INV-REV-07: Post-migration IKILI_ONAYLI forbids unknown model, non-Claude Carbon, empty reason, or COI=1
theorem migrate_ikili_forbids_fake_carbon_and_coi (c : CandidateRow) (rC rN : RefereeRow)
    (hSt : (revokeAndMigrate c).status = .ikiliOnayli)
    (hC : (revokeAndMigrate c).carbonRef = some rC)
    (hN : (revokeAndMigrate c).neonRef = some rN) :
    rC.modelIsKnown = true ∧
    rC.modelIsTrueClaude = true ∧
    rC.reasonNonEmpty = true ∧
    rC.accountId ≠ c.producerAccount ∧
    rN.accountId ≠ c.producerAccount ∧
    rC.accountId ≠ rN.accountId := by
  have hValid := migrate_ikili_implies_validDualApproval c hSt
  simp only [validDualApproval, hC, hN, validCarbonRef, validNeonRef, Bool.and_eq_true, bne_iff_ne] at hValid
  rcases hValid with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hMK⟩, hTC⟩, hRE⟩, hCP⟩, ⟨⟨⟨_, _⟩, _⟩, hNP⟩⟩, hCN⟩
  exact ⟨hMK, hTC, hRE, hCP, hNP, hCN⟩

-- Concrete live witness (explicit finite decide check on OEIS-81757-B326F6-1)
def liveOeis81757Row1 : CandidateRow :=
  {
    producerAccount := 101 -- mahokardas1@gmail.com
    status := .ikiliOnayli
    dbOffset := 1
    parsedTanimOffset := some 3
    carbonRef := some {
      hakemId := 329
      isCarbon := true
      accountId := 202 -- alpess758@gmail.com
      modelIsKnown := false -- 'bilinmiyor'
      modelIsTrueClaude := false -- google-mcp Web Gemini transport
      reasonNonEmpty := false -- ''
      approved := true
    }
    neonRef := some {
      hakemId := 339
      isCarbon := false
      accountId := 202 -- alpess758@gmail.com
      modelIsKnown := true -- 'Gemini'
      modelIsTrueClaude := false
      reasonNonEmpty := true
      approved := true
    }
  }

theorem live_oeis_81757_b326f6_migration_witness :
    let m := revokeAndMigrate liveOeis81757Row1
    m.status = .neonOnay ∧ m.carbonRef = none ∧ m.dbOffset = 3 ∧ m.neonRef = liveOeis81757Row1.neonRef := by
  decide

#print axioms normalizeOffset_idempotent
#print axioms migrate_idempotent
#print axioms migrate_preserves_valid_ikili
#print axioms migrate_ikili_implies_validDualApproval
#print axioms migrate_downgrades_fake_carbon_with_valid_neon
#print axioms migrate_blocks_same_account_dual_family
#print axioms migrate_offset_parity
#print axioms migrate_offset_preserves_when_none
#print axioms migrate_ikili_forbids_fake_carbon_and_coi
#print axioms live_oeis_81757_b326f6_migration_witness

end Konu3OeisMigration
