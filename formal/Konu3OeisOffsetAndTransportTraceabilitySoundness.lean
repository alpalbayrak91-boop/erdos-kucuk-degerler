/-
Konu3OeisOffsetAndTransportTraceabilitySoundness.lean
KONU-3-LEAN4-META-DENETIM | Paket: FLEX-202612052009-49A195

Formalizes the root-cause invariants uncovered in the forensic audit of
OEIS-81757-B326F6-1..4 (ofset=1->3) and hakem_id=329..332 (model_adi='bilinmiyor'):
  1. Offset preservation: parsed candidate offset k must be persisted as k,
     not overwritten by a hardcoded literal 1 (v15_fleet_control.py:4243).
  2. Transport-family authenticity: a WebGemini (google-mcp) transport cannot
     certify a Carbon (Claude) referee slot (alplab_mcp_denetim_izi 392694..392698).
  3. Fail-closed parameter coercion: missing/blank/'bilinmiyor' model_adi,
     non-64-hex kod_sha256, or blank gerekce must be rejected (cloud_remote_mcp.py:3175..3217),
     closing the empty-SHA bypass in teslim_tekrar_oeis_kapisi.py:706.
  4. Dual-approval revocation monotonicity: revoking an invalid Carbon review while
     retaining a valid Neon review transitions IKILI_ONAYLI -> NEON_ONAY.

Scope notice: Theorems 1-8 are universal structural proofs (no decide).
Theorem 9 is an explicit finite witness check via decide on the live 329/339 record.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Konu3OeisTraceability

inductive RefereeFamily where
  | carbon
  | neon
  deriving DecidableEq, Repr

inductive TransportKind where
  | claudeDirect
  | webGeminiGoogleMcp
  deriving DecidableEq, Repr

inductive CandidateState where
  | aday
  | carbonOnay
  | neonOnay
  | ikiliOnayli
  | duzelt
  | red
  deriving DecidableEq, Repr

/-- Legacy buggy persistence from v15_fleet_control.py:4243 (ignores parsed offset). -/
def legacyPersistOffset (_parsedOffset : Int) : Int := 1

/-- Repaired persistence using _ofset_coz(_oa["ofset"], 1). -/
def repairedPersistOffset (parsedOffset : Option Int) : Int :=
  match parsedOffset with
  | some k => k
  | none => 1

/-- Theorem 1 (Universal): Legacy hardcoded offset=1 violates preservation for every k != 1. -/
theorem legacy_offset_violates_non_unit (k : Int) (hk : k ≠ 1) :
    legacyPersistOffset k ≠ k := by
  intro h
  exact hk h.symm

/-- Theorem 2 (Universal): Repaired persistence preserves every explicit parsed offset k. -/
theorem repaired_offset_preserves_explicit (k : Int) :
    repairedPersistOffset (some k) = k := by
  rfl

/-- Transport-to-family authenticity policy. -/
def transportAllowsFamily (t : TransportKind) (f : RefereeFamily) : Bool :=
  match t, f with
  | .claudeDirect, .carbon => true
  | .webGeminiGoogleMcp, .neon => true
  | _, _ => false

/-- Theorem 3 (Universal): A WebGemini (google-mcp) transport can never certify Carbon. -/
theorem web_gemini_cannot_certify_carbon :
    transportAllowsFamily .webGeminiGoogleMcp .carbon = false := by
  rfl

/-- Theorem 4 (Universal): Transport authenticity uniquely binds each transport to one family. -/
theorem transport_family_injective (t : TransportKind) (f1 f2 : RefereeFamily)
    (h1 : transportAllowsFamily t f1 = true)
    (h2 : transportAllowsFamily t f2 = true) : f1 = f2 := by
  cases t <;> cases f1 <;> cases f2 <;> simp [transportAllowsFamily] at h1 h2 ⊢

structure RefereeSubmission where
  producerAccount : String
  callerAccount : String
  claimedAccount : String
  transport : TransportKind
  family : RefereeFamily
  modelName : String
  codeShaLen : Nat
  rationaleLen : Nat
  deriving DecidableEq, Repr

/-- Fail-closed gate for a single OEIS referee submission. -/
def isValidSubmission (s : RefereeSubmission) : Bool :=
  transportAllowsFamily s.transport s.family
    && decide (s.callerAccount = s.claimedAccount)
    && decide (s.callerAccount ≠ s.producerAccount)
    && decide (s.modelName ≠ "")
    && decide (s.modelName ≠ "bilinmiyor")
    && decide (s.codeShaLen = 64)
    && decide (s.rationaleLen > 0)

/-- Theorem 5 (Universal): Any submission with model_adi='bilinmiyor' is rejected. -/
theorem reject_unknown_model (s : RefereeSubmission) (hm : s.modelName = "bilinmiyor") :
    isValidSubmission s = false := by
  unfold isValidSubmission
  simp [hm]

/-- Theorem 6 (Universal): Any submission with empty/non-64-hex kod_sha256 is rejected,
    closing the empty-string bypass in teslim_tekrar_oeis_kapisi.py:706. -/
theorem reject_non64_sha (s : RefereeSubmission) (hsha : s.codeShaLen ≠ 64) :
    isValidSubmission s = false := by
  unfold isValidSubmission
  simp [hsha]

/-- Theorem 7 (Universal): Account spoofing (caller != claimed) or COI=1 (caller == producer) is rejected. -/
theorem reject_account_spoof (s : RefereeSubmission) (hsp : s.callerAccount ≠ s.claimedAccount) :
    isValidSubmission s = false := by
  unfold isValidSubmission
  simp [hsp]

/-- State recomputation from optional validated Carbon and Neon approvals (same-account blocked). -/
def recomputeState (cValid nValid : Bool) (sameAccount : Bool) : CandidateState :=
  match cValid, nValid with
  | true, true => if sameAccount then .duzelt else .ikiliOnayli
  | true, false => .carbonOnay
  | false, true => .neonOnay
  | false, false => .aday

/-- Theorem 8 (Universal): Revoking an invalid Carbon review while keeping a valid Neon review
    uniquely transitions the candidate to NEON_ONAY regardless of prior account collision. -/
theorem revoke_invalid_carbon_yields_neon_onay (sameAcc : Bool) :
    recomputeState false true sameAcc = .neonOnay := by
  rfl

/-- Concrete live witness matching hakem_id=329 (OEIS-81757-B326F6-1, 2026-12-05 19:23:25 UTC). -/
def liveHakem329 : RefereeSubmission :=
  { producerAccount := "mahokardas1@gmail.com"
    callerAccount := "selmanbey72@gmail.com"
    claimedAccount := "alpess758@gmail.com"
    transport := .webGeminiGoogleMcp
    family := .carbon
    modelName := "bilinmiyor"
    codeShaLen := 0
    rationaleLen := 0 }

/-- Concrete live witness matching hakem_id=339 (OEIS-81757-B326F6-1, 2026-12-05 20:08:33 UTC). -/
def liveHakem339 : RefereeSubmission :=
  { producerAccount := "mahokardas1@gmail.com"
    callerAccount := "alpess758@gmail.com"
    claimedAccount := "alpess758@gmail.com"
    transport := .webGeminiGoogleMcp
    family := .neon
    modelName := "Gemini"
    codeShaLen := 64
    rationaleLen := 293 }

/-- Theorem 9 (Finite witness check via decide): hakem_id=329 fails the gate, hakem_id=339 passes,
    and recomputed state for OEIS-81757-B326F6-1 is NEON_ONAY with offset 3. -/
theorem live_oeis_81757_witness_audit :
    isValidSubmission liveHakem329 = false
    ∧ isValidSubmission liveHakem339 = true
    ∧ recomputeState (isValidSubmission liveHakem329) (isValidSubmission liveHakem339) true = .neonOnay
    ∧ repairedPersistOffset (some 3) = 3 := by
  decide

#print axioms legacy_offset_violates_non_unit
#print axioms repaired_offset_preserves_explicit
#print axioms web_gemini_cannot_certify_carbon
#print axioms transport_family_injective
#print axioms reject_unknown_model
#print axioms reject_non64_sha
#print axioms reject_account_spoof
#print axioms revoke_invalid_carbon_yields_neon_onay
#print axioms live_oeis_81757_witness_audit

end Konu3OeisTraceability
