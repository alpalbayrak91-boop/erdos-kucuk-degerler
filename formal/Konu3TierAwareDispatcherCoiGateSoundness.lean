/-!
# Tier-Aware Dispatcher COI=0 & Dual-Referee Gate v2 Soundness (Pure-Init Lean 4)

Formal verification for `KONU-3-LEAN4-META-DENETIM` (`KOTA-K3-alpess758-202612052050`),
auditing `BLG-64D5FA0D` and closing `FLEX-202612052056-B02F79`, `TRT-EB3344D7`, and `TRT-3AB88499`.

## Scope: What This File Proves vs. What It Does Not Prove
- **Universally proved without `decide` (14 structural theorems, 0 `sorry`, 0 custom `axiom`):**
  1. `checkDispatchCoi0_iff`: Exact soundness and completeness of the Dispatcher COI=0 & Tier
     capability gate (`ValidDispatchCoi0`).
  2. `dispatch_self_assign_rejected`, `dispatch_pro_tier_carbon_rejected`,
     `dispatch_inactive_rejected`: Universal rejection of self-assigned tasks, `aiPro` accounts
     routed to Carbon referee slots, and inactive accounts.
  3. `checkDualApprovalV2_iff`: Exact soundness and completeness of the 7-invariant Dual-Referee
     Gate v2 (`INV-COI-01`, `INV-COI-02`, `INV-AUTH-03`, `INV-TIER-04`, `INV-FAM-05`,
     `INV-ATTEST-06`, `INV-OFFSET-07`).
  4. `v2_strictly_refines_v1`: Every record tuple accepted by Gate v2 is accepted by the legacy
     `BLG-64D5FA0D` Gate v1 (`checkDualApprovalV1`), establishing monotone strengthening.
  5. Universal rejection theorems for all failure classes (`v2_rejects_self_review_carbon`,
     `v2_rejects_self_review_neon`, `v2_rejects_same_slot_dual_vote`,
     `v2_rejects_caller_spoof_carbon`, `v2_rejects_pro_tier_carbon_spoof`,
     `v2_rejects_neon_model_in_carbon_slot`, `v2_rejects_missing_sha256_or_live_oeis`,
     `v2_rejects_offset_mismatch`).
- **Finite concrete counterexample / witness checks (`by decide`, explicitly labeled):**
  `ce1_v1_false_accepts_pro_tier_spoof`, `ce1_v2_rejects_pro_tier_spoof`,
  `ce3_v1_false_accepts_caller_spoof`, `ce3_v2_rejects_caller_spoof`, and
  `genuine_dual_approval_v2_accepted`.
- **What this file does NOT prove:**
  String-normalization parsing of raw SQL text columns and HTTP transport headers; those are
  implemented and differential-fuzz-tested in `tools/k3_tier_aware_coi_dispatcher_gate.py`
  and `tests/test_k3_tier_aware_coi_dispatcher_gate.py`.
-/

set_option warningAsError true

namespace Konu3TierAwareDispatcherCoiGate

inductive AccountTier where
  | aiUltra
  | aiPro
  | claudeCarbon
  | disabled
  deriving DecidableEq, Repr

inductive RefereeFamily where
  | carbon
  | neon
  deriving DecidableEq, Repr

inductive ModelClass where
  | carbonModel
  | neonModel
  | unknownModel
  deriving DecidableEq, Repr

def tierSupportsFamily (t : AccountTier) (f : RefereeFamily) : Bool :=
  match t, f with
  | AccountTier.aiUltra, RefereeFamily.carbon => true
  | AccountTier.aiUltra, RefereeFamily.neon => true
  | AccountTier.claudeCarbon, RefereeFamily.carbon => true
  | AccountTier.claudeCarbon, RefereeFamily.neon => false
  | AccountTier.aiPro, RefereeFamily.carbon => false
  | AccountTier.aiPro, RefereeFamily.neon => true
  | AccountTier.disabled, _ => false

def modelMatchesFamily (m : ModelClass) (f : RefereeFamily) : Bool :=
  match m, f with
  | ModelClass.carbonModel, RefereeFamily.carbon => true
  | ModelClass.neonModel, RefereeFamily.neon => true
  | _, _ => false

structure DispatchRequest where
  producerSlot : String
  assignedSlot : String
  assignedTier : AccountTier
  requiredFamily : RefereeFamily
  accountActive : Bool
  deriving DecidableEq, Repr

def ValidDispatchCoi0 (d : DispatchRequest) : Prop :=
  d.producerSlot ≠ "" ∧
  d.assignedSlot ≠ "" ∧
  d.producerSlot ≠ d.assignedSlot ∧
  d.accountActive = true ∧
  tierSupportsFamily d.assignedTier d.requiredFamily = true

def checkDispatchCoi0 (d : DispatchRequest) : Bool :=
  (d.producerSlot != "") &&
  (d.assignedSlot != "") &&
  (d.producerSlot != d.assignedSlot) &&
  d.accountActive &&
  tierSupportsFamily d.assignedTier d.requiredFamily

/-- Universal Theorem 1: Dispatcher COI=0 boolean gate is sound and complete. -/
theorem checkDispatchCoi0_iff (d : DispatchRequest) :
    checkDispatchCoi0 d = true ↔ ValidDispatchCoi0 d := by
  unfold checkDispatchCoi0 ValidDispatchCoi0
  simp [Bool.and_eq_true, bne, and_assoc]

/-- Universal Theorem 2: Self-assigned referee task (`producerSlot = assignedSlot`) is rejected. -/
theorem dispatch_self_assign_rejected (d : DispatchRequest)
    (hself : d.producerSlot = d.assignedSlot) :
    checkDispatchCoi0 d = false := by
  cases h : checkDispatchCoi0 d with
  | false => rfl
  | true =>
    have hv := (checkDispatchCoi0_iff d).mp h
    exact False.elim (hv.2.2.1 hself)

/-- Universal Theorem 3: `aiPro` accounts cannot be dispatched to `carbon` referee tasks. -/
theorem dispatch_pro_tier_carbon_rejected (d : DispatchRequest)
    (htier : d.assignedTier = AccountTier.aiPro)
    (hfam : d.requiredFamily = RefereeFamily.carbon) :
    checkDispatchCoi0 d = false := by
  cases h : checkDispatchCoi0 d with
  | false => rfl
  | true =>
    have hv := (checkDispatchCoi0_iff d).mp h
    have hsup := hv.2.2.2.2
    rw [htier, hfam] at hsup
    contradiction

/-- Universal Theorem 4: Inactive accounts are rejected by the dispatcher gate. -/
theorem dispatch_inactive_rejected (d : DispatchRequest)
    (hinact : d.accountActive = false) :
    checkDispatchCoi0 d = false := by
  cases h : checkDispatchCoi0 d with
  | false => rfl
  | true =>
    have hv := (checkDispatchCoi0_iff d).mp h
    have hact := hv.2.2.2.1
    rw [hinact] at hact
    contradiction

structure CandidateSpec where
  candidateId : String
  producerSlot : String
  storedOffset : Nat
  declaredOffset : Nat
  deriving DecidableEq, Repr

structure RefereeAttestation where
  refereeId : Nat
  family : RefereeFamily
  modelClass : ModelClass
  nonEmptyModelString : Bool
  notLiteralBilinmiyor : Bool
  declaredSlot : String
  authenticatedCallerSlot : String
  callerTier : AccountTier
  exitCode : Nat
  localOeisMatches : Nat
  liveOeisVerified : Bool
  liveOeisMatches : Nat
  validHexSha256 : Bool
  nonEmptyReason : Bool
  approved : Bool
  deriving DecidableEq, Repr

/-- Legacy V1 gate mirroring `BLG-64D5FA0D` (`Konu3OeisDualRefereeCoiGateSoundness.lean`). -/
def checkRefereeV1 (r : RefereeAttestation) (expectedFamily : RefereeFamily) : Bool :=
  (r.family == expectedFamily) &&
  r.nonEmptyModelString &&
  r.notLiteralBilinmiyor &&
  (r.declaredSlot != "") &&
  (r.exitCode == 0) &&
  (r.localOeisMatches == 0) &&
  r.approved &&
  r.nonEmptyReason

def checkDualApprovalV1 (c : CandidateSpec) (rC rN : RefereeAttestation) : Bool :=
  (c.producerSlot != "") &&
  (c.storedOffset == c.declaredOffset) &&
  checkRefereeV1 rC RefereeFamily.carbon &&
  checkRefereeV1 rN RefereeFamily.neon &&
  (c.producerSlot != rC.declaredSlot) &&
  (c.producerSlot != rN.declaredSlot) &&
  (rC.declaredSlot != rN.declaredSlot)

/-- Hardened V2 single-referee predicate with Tier, Model-Family, Auth-Caller, SHA256 & Live-OEIS. -/
def ValidRefereeV2 (r : RefereeAttestation) (expectedFamily : RefereeFamily) : Prop :=
  r.family = expectedFamily ∧
  r.nonEmptyModelString = true ∧
  r.notLiteralBilinmiyor = true ∧
  modelMatchesFamily r.modelClass expectedFamily = true ∧
  r.declaredSlot ≠ "" ∧
  r.authenticatedCallerSlot = r.declaredSlot ∧
  tierSupportsFamily r.callerTier expectedFamily = true ∧
  r.exitCode = 0 ∧
  r.localOeisMatches = 0 ∧
  r.liveOeisVerified = true ∧
  r.liveOeisMatches = 0 ∧
  r.validHexSha256 = true ∧
  r.approved = true ∧
  r.nonEmptyReason = true

def checkRefereeV2 (r : RefereeAttestation) (expectedFamily : RefereeFamily) : Bool :=
  (r.family == expectedFamily) &&
  r.nonEmptyModelString &&
  r.notLiteralBilinmiyor &&
  modelMatchesFamily r.modelClass expectedFamily &&
  (r.declaredSlot != "") &&
  (r.authenticatedCallerSlot == r.declaredSlot) &&
  tierSupportsFamily r.callerTier expectedFamily &&
  (r.exitCode == 0) &&
  (r.localOeisMatches == 0) &&
  r.liveOeisVerified &&
  (r.liveOeisMatches == 0) &&
  r.validHexSha256 &&
  r.approved &&
  r.nonEmptyReason

def ValidDualApprovalV2 (c : CandidateSpec) (rC rN : RefereeAttestation) : Prop :=
  c.producerSlot ≠ "" ∧
  c.storedOffset = c.declaredOffset ∧
  ValidRefereeV2 rC RefereeFamily.carbon ∧
  ValidRefereeV2 rN RefereeFamily.neon ∧
  c.producerSlot ≠ rC.declaredSlot ∧
  c.producerSlot ≠ rN.declaredSlot ∧
  rC.declaredSlot ≠ rN.declaredSlot

def checkDualApprovalV2 (c : CandidateSpec) (rC rN : RefereeAttestation) : Bool :=
  (c.producerSlot != "") &&
  (c.storedOffset == c.declaredOffset) &&
  checkRefereeV2 rC RefereeFamily.carbon &&
  checkRefereeV2 rN RefereeFamily.neon &&
  (c.producerSlot != rC.declaredSlot) &&
  (c.producerSlot != rN.declaredSlot) &&
  (rC.declaredSlot != rN.declaredSlot)

private theorem checkRefereeV2_iff (r : RefereeAttestation) (f : RefereeFamily) :
    checkRefereeV2 r f = true ↔ ValidRefereeV2 r f := by
  unfold checkRefereeV2 ValidRefereeV2
  simp [Bool.and_eq_true, bne, beq_iff_eq, and_assoc]

/-- Universal Theorem 5: Hardened Dual-Referee Gate v2 is sound and complete. -/
theorem checkDualApprovalV2_iff (c : CandidateSpec) (rC rN : RefereeAttestation) :
    checkDualApprovalV2 c rC rN = true ↔ ValidDualApprovalV2 c rC rN := by
  unfold checkDualApprovalV2 ValidDualApprovalV2
  simp [Bool.and_eq_true, checkRefereeV2_iff, bne, beq_iff_eq, and_assoc]

private theorem checkRefereeV2_implies_V1 (r : RefereeAttestation) (f : RefereeFamily)
    (h : checkRefereeV2 r f = true) : checkRefereeV1 r f = true := by
  have hv := (checkRefereeV2_iff r f).mp h
  unfold checkRefereeV1
  simp [Bool.and_eq_true, bne, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hv.1, hv.2.1⟩, hv.2.2.1⟩, hv.2.2.2.2.1⟩, hv.2.2.2.2.2.2.2.1⟩,
    hv.2.2.2.2.2.2.2.2.1⟩, hv.2.2.2.2.2.2.2.2.2.2.2.2.1⟩, hv.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Universal Theorem 6: Gate v2 strictly refines Gate v1 (every v2-accepted tuple passes v1). -/
theorem v2_strictly_refines_v1 (c : CandidateSpec) (rC rN : RefereeAttestation)
    (h : checkDualApprovalV2 c rC rN = true) :
    checkDualApprovalV1 c rC rN = true := by
  unfold checkDualApprovalV2 at h
  simp [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hp, hoff⟩, hc⟩, hn⟩, hpc⟩, hpn⟩, hcn⟩
  unfold checkDualApprovalV1
  simp [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨hp, hoff⟩, checkRefereeV2_implies_V1 rC RefereeFamily.carbon hc⟩,
    checkRefereeV2_implies_V1 rN RefereeFamily.neon hn⟩, hpc⟩, hpn⟩, hcn⟩

/-- Universal Theorem 7 (`INV-COI-01`): Producer self-review in Carbon slot is rejected. -/
theorem v2_rejects_self_review_carbon (c : CandidateSpec) (rC rN : RefereeAttestation)
    (hself : c.producerSlot = rC.declaredSlot) :
    checkDualApprovalV2 c rC rN = false := by
  cases h : checkDualApprovalV2 c rC rN with
  | false => rfl
  | true =>
    have hv := (checkDualApprovalV2_iff c rC rN).mp h
    exact False.elim (hv.2.2.2.2.1 hself)

/-- Universal Theorem 8 (`INV-COI-01`): Producer self-review in Neon slot is rejected. -/
theorem v2_rejects_self_review_neon (c : CandidateSpec) (rC rN : RefereeAttestation)
    (hself : c.producerSlot = rN.declaredSlot) :
    checkDualApprovalV2 c rC rN = false := by
  cases h : checkDualApprovalV2 c rC rN with
  | false => rfl
  | true =>
    have hv := (checkDualApprovalV2_iff c rC rN).mp h
    exact False.elim (hv.2.2.2.2.2.1 hself)

/-- Universal Theorem 9 (`INV-COI-02`): Same slot casting both Carbon and Neon votes is rejected. -/
theorem v2_rejects_same_slot_dual_vote (c : CandidateSpec) (rC rN : RefereeAttestation)
    (hsame : rC.declaredSlot = rN.declaredSlot) :
    checkDualApprovalV2 c rC rN = false := by
  cases h : checkDualApprovalV2 c rC rN with
  | false => rfl
  | true =>
    have hv := (checkDualApprovalV2_iff c rC rN).mp h
    exact False.elim (hv.2.2.2.2.2.2 hsame)

/-- Universal Theorem 10 (`INV-AUTH-03`): Authenticated caller spoofing another slot is rejected. -/
theorem v2_rejects_caller_spoof_carbon (c : CandidateSpec) (rC rN : RefereeAttestation)
    (hspoof : rC.authenticatedCallerSlot ≠ rC.declaredSlot) :
    checkDualApprovalV2 c rC rN = false := by
  cases h : checkDualApprovalV2 c rC rN with
  | false => rfl
  | true =>
    have hv := (checkDualApprovalV2_iff c rC rN).mp h
    exact False.elim (hspoof hv.2.2.1.2.2.2.2.2.1)

/-- Universal Theorem 11 (`INV-TIER-04` / `TRT-EB3344D7`): `aiPro` Carbon spoofing is rejected. -/
theorem v2_rejects_pro_tier_carbon_spoof (c : CandidateSpec) (rC rN : RefereeAttestation)
    (hpro : rC.callerTier = AccountTier.aiPro) :
    checkDualApprovalV2 c rC rN = false := by
  cases h : checkDualApprovalV2 c rC rN with
  | false => rfl
  | true =>
    have hv := (checkDualApprovalV2_iff c rC rN).mp h
    have htier := hv.2.2.1.2.2.2.2.2.2.1
    rw [hpro] at htier
    contradiction

/-- Universal Theorem 12 (`INV-FAM-05`): Neon model class in Carbon slot is rejected. -/
theorem v2_rejects_neon_model_in_carbon_slot (c : CandidateSpec) (rC rN : RefereeAttestation)
    (hmod : rC.modelClass = ModelClass.neonModel) :
    checkDualApprovalV2 c rC rN = false := by
  cases h : checkDualApprovalV2 c rC rN with
  | false => rfl
  | true =>
    have hv := (checkDualApprovalV2_iff c rC rN).mp h
    have hfam := hv.2.2.1.2.2.2.1
    rw [hmod] at hfam
    contradiction

/-- Universal Theorem 13 (`INV-ATTEST-06`): Missing SHA-256 or unverified live OEIS is rejected. -/
theorem v2_rejects_missing_sha256_or_live_oeis (c : CandidateSpec) (rC rN : RefereeAttestation)
    (hbad : rC.validHexSha256 = false ∨ rC.liveOeisVerified = false ∨ rC.liveOeisMatches ≠ 0) :
    checkDualApprovalV2 c rC rN = false := by
  cases h : checkDualApprovalV2 c rC rN with
  | false => rfl
  | true =>
    have hv := (checkDualApprovalV2_iff c rC rN).mp h
    have hc := hv.2.2.1
    rcases hbad with hsha | hlive | hcnt
    · have hs := hc.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hsha] at hs
      contradiction
    · have hl := hc.2.2.2.2.2.2.2.2.2.1
      rw [hlive] at hl
      contradiction
    · exact False.elim (hcnt hc.2.2.2.2.2.2.2.2.2.2.1)

/-- Universal Theorem 14 (`INV-OFFSET-07`): Stored vs. declared offset mismatch is rejected. -/
theorem v2_rejects_offset_mismatch (c : CandidateSpec) (rC rN : RefereeAttestation)
    (hoff : c.storedOffset ≠ c.declaredOffset) :
    checkDualApprovalV2 c rC rN = false := by
  cases h : checkDualApprovalV2 c rC rN with
  | false => rfl
  | true =>
    have hv := (checkDualApprovalV2_iff c rC rN).mp h
    exact False.elim (hoff hv.2.1)

/-! ## Concrete Separation & Non-Vacuity Witnesses (Finite `decide` Checks) -/

def sampleCandidate : CandidateSpec :=
  { candidateId := "OEIS-44035-AFF656-1"
  , producerSlot := "slot_pro_9319"
  , storedOffset := 1
  , declaredOffset := 1 }

def ce1SpoofedProCarbon : RefereeAttestation :=
  { refereeId := 297
  , family := RefereeFamily.carbon
  , modelClass := ModelClass.neonModel
  , nonEmptyModelString := true
  , notLiteralBilinmiyor := true
  , declaredSlot := "slot_pro_9314"
  , authenticatedCallerSlot := "slot_pro_9314"
  , callerTier := AccountTier.aiPro
  , exitCode := 0
  , localOeisMatches := 0
  , liveOeisVerified := true
  , liveOeisMatches := 0
  , validHexSha256 := true
  , nonEmptyReason := true
  , approved := true }

def cleanProNeon : RefereeAttestation :=
  { refereeId := 303
  , family := RefereeFamily.neon
  , modelClass := ModelClass.neonModel
  , nonEmptyModelString := true
  , notLiteralBilinmiyor := true
  , declaredSlot := "slot_pro_9315"
  , authenticatedCallerSlot := "slot_pro_9315"
  , callerTier := AccountTier.aiPro
  , exitCode := 0
  , localOeisMatches := 0
  , liveOeisVerified := true
  , liveOeisMatches := 0
  , validHexSha256 := true
  , nonEmptyReason := true
  , approved := true }

def ce3CallerSpoofedCarbon : RefereeAttestation :=
  { refereeId := 392694
  , family := RefereeFamily.carbon
  , modelClass := ModelClass.carbonModel
  , nonEmptyModelString := true
  , notLiteralBilinmiyor := true
  , declaredSlot := "slot_ultra_9304"
  , authenticatedCallerSlot := "slot_pro_9313"
  , callerTier := AccountTier.aiUltra
  , exitCode := 0
  , localOeisMatches := 0
  , liveOeisVerified := false
  , liveOeisMatches := 0
  , validHexSha256 := false
  , nonEmptyReason := true
  , approved := true }

def genuineUltraCarbon : RefereeAttestation :=
  { refereeId := 501
  , family := RefereeFamily.carbon
  , modelClass := ModelClass.carbonModel
  , nonEmptyModelString := true
  , notLiteralBilinmiyor := true
  , declaredSlot := "slot_ultra_9305"
  , authenticatedCallerSlot := "slot_ultra_9305"
  , callerTier := AccountTier.aiUltra
  , exitCode := 0
  , localOeisMatches := 0
  , liveOeisVerified := true
  , liveOeisMatches := 0
  , validHexSha256 := true
  , nonEmptyReason := true
  , approved := true }

/-- Finite Check 1 (`CE-1` / `TRT-EB3344D7`): Legacy V1 gate FALSELY ACCEPTS `aiPro` Carbon spoof. -/
theorem ce1_v1_false_accepts_pro_tier_spoof :
    checkDualApprovalV1 sampleCandidate ce1SpoofedProCarbon cleanProNeon = true := by
  decide

/-- Finite Check 2 (`CE-1` closed): Hardened V2 gate REJECTS `aiPro` Carbon spoof. -/
theorem ce1_v2_rejects_pro_tier_spoof :
    checkDualApprovalV2 sampleCandidate ce1SpoofedProCarbon cleanProNeon = false := by
  decide

/-- Finite Check 3 (`CE-3`): Legacy V1 gate FALSELY ACCEPTS HTTP caller-slot spoofing + empty SHA. -/
theorem ce3_v1_false_accepts_caller_spoof :
    checkDualApprovalV1 sampleCandidate ce3CallerSpoofedCarbon cleanProNeon = true := by
  decide

/-- Finite Check 4 (`CE-3` closed): Hardened V2 gate REJECTS HTTP caller-slot spoofing. -/
theorem ce3_v2_rejects_caller_spoof :
    checkDualApprovalV2 sampleCandidate ce3CallerSpoofedCarbon cleanProNeon = false := by
  decide

/-- Finite Check 5 (Non-Vacuity): Genuine `aiUltra` Carbon + distinct `aiPro` Neon passes V2. -/
theorem genuine_dual_approval_v2_accepted :
    checkDualApprovalV2 sampleCandidate genuineUltraCarbon cleanProNeon = true := by
  decide

#print axioms checkDispatchCoi0_iff
#print axioms dispatch_self_assign_rejected
#print axioms dispatch_pro_tier_carbon_rejected
#print axioms dispatch_inactive_rejected
#print axioms checkDualApprovalV2_iff
#print axioms v2_strictly_refines_v1
#print axioms v2_rejects_self_review_carbon
#print axioms v2_rejects_self_review_neon
#print axioms v2_rejects_same_slot_dual_vote
#print axioms v2_rejects_caller_spoof_carbon
#print axioms v2_rejects_pro_tier_carbon_spoof
#print axioms v2_rejects_neon_model_in_carbon_slot
#print axioms v2_rejects_missing_sha256_or_live_oeis
#print axioms v2_rejects_offset_mismatch
#print axioms ce1_v1_false_accepts_pro_tier_spoof
#print axioms ce1_v2_rejects_pro_tier_spoof
#print axioms ce3_v1_false_accepts_caller_spoof
#print axioms ce3_v2_rejects_caller_spoof
#print axioms genuine_dual_approval_v2_accepted

end Konu3TierAwareDispatcherCoiGate
