/-!
# Hardened OEIS Dual-Referee Canonical-Identity & SHA-256 Gate Soundness
  (Pure-Init Lean 4.36.0, --trust=0 -DwarningAsError=true, 0 sorry, 0 decide)

Independent COI=0 Meta-Audit & Adversarial Hardening of `BLG-64D5FA0D`
(`FLEX-202612051817-476C33`, `formal/Konu3OeisDualRefereeCoiGateSoundness.lean`).

## Scope: What This File Proves vs. What It Does Not Prove
- **Universally proved (Pure-Init Lean 4.36.0, standard axioms only, ZERO `sorry`, ZERO `decide`):**
  1. `checkHardenedDualApproval_iff`, `_sound`, `_complete`:
     Exact soundness and completeness (`checkHardenedDualApproval c rC rN = true <-> ValidHardenedDualApproval c rC rN`)
     over arbitrary `HardenedCandidate` and `HardenedReferee` records, enforcing 6 invariants:
     - `INV-COI-01-CANON`: Producer canonical actor handle differs from both referee canonical handles.
     - `INV-COI-02-CANON`: Carbon and Neon referee canonical handles are distinct, with strict family tags.
     - `INV-MODEL-01-STRICT`: Both model tags are non-placeholder (rejects empty, `bilinmiyor`,
       `unknown`, `n/a`, `none`, `null`, `tbd`).
     - `INV-REASON-01-STRICT`: Both justifications have non-whitespace content (`reasonHasNonSpace = true`).
     - `INV-OFFSET-01`: `storedOffset = declaredOffset`.
     - `INV-SHA256-01`: Candidate `termsSha256` has length 64 and matches both
       `rC.verifiedTermsSha256` and `rN.verifiedTermsSha256`.
  2. Universal rejection theorems for every adversarial escape (Theorems 4..14).
  3. Constructive, zero-`decide` non-vacuity witness (`exists_valid_hardened_triple`, Theorem 15).
- **Not proved in this file:**
  Python runtime type-guards (`bool`-as-`int`, `None`/non-`str`), Gmail dot/plus-tag and
  package-code handle extraction regexes, hex-character checks, and live PostgreSQL queries;
  those are verified by `tools/k3_oeis_coi_hardened_gate.py` and
  `tests/test_k3_oeis_coi_hardened_gate.py`.
-/

namespace Konu3OeisHardenedCoiGate

inductive RefereeFamily where
  | carbon
  | neon
  deriving DecidableEq, Repr

structure CanonicalActor where
  handle : String
  deriving DecidableEq, Repr

structure HardenedCandidate where
  candidateId : String
  producer : CanonicalActor
  storedOffset : Nat
  declaredOffset : Nat
  termsSha256 : String
  deriving DecidableEq, Repr

structure HardenedReferee where
  refereeId : Nat
  family : RefereeFamily
  modelTag : String
  actor : CanonicalActor
  exitCode : Nat
  oeisMatches : Nat
  approved : Bool
  reasonHasNonSpace : Bool
  verifiedTermsSha256 : String
  deriving DecidableEq, Repr

def isPlaceholderModel (m : String) : Bool :=
  (m == "") || (m == "bilinmiyor") || (m == "unknown") ||
  (m == "n/a") || (m == "none") || (m == "null") || (m == "tbd")

def validModelTag (m : String) : Prop :=
  isPlaceholderModel m = false

def validSha256 (s : String) : Prop :=
  s.length = 64

def checkSha256 (s : String) : Bool :=
  s.length == 64

def validHardenedReferee (r : HardenedReferee) (expectedFamily : RefereeFamily)
    (expectedSha : String) : Prop :=
  r.family = expectedFamily ∧
  validModelTag r.modelTag ∧
  r.actor.handle ≠ "" ∧
  r.exitCode = 0 ∧
  r.oeisMatches = 0 ∧
  r.approved = true ∧
  r.reasonHasNonSpace = true ∧
  r.verifiedTermsSha256 = expectedSha

def ValidHardenedDualApproval (c : HardenedCandidate) (rC rN : HardenedReferee) : Prop :=
  c.producer.handle ≠ "" ∧
  c.storedOffset = c.declaredOffset ∧
  validSha256 c.termsSha256 ∧
  validHardenedReferee rC RefereeFamily.carbon c.termsSha256 ∧
  validHardenedReferee rN RefereeFamily.neon c.termsSha256 ∧
  c.producer ≠ rC.actor ∧
  c.producer ≠ rN.actor ∧
  rC.actor ≠ rN.actor

def checkHardenedReferee (r : HardenedReferee) (expectedFamily : RefereeFamily)
    (expectedSha : String) : Bool :=
  (r.family == expectedFamily) &&
  (!isPlaceholderModel r.modelTag) &&
  (r.actor.handle != "") &&
  (r.exitCode == 0) &&
  (r.oeisMatches == 0) &&
  r.approved &&
  r.reasonHasNonSpace &&
  (r.verifiedTermsSha256 == expectedSha)

def checkHardenedDualApproval (c : HardenedCandidate) (rC rN : HardenedReferee) : Bool :=
  (c.producer.handle != "") &&
  (c.storedOffset == c.declaredOffset) &&
  checkSha256 c.termsSha256 &&
  checkHardenedReferee rC RefereeFamily.carbon c.termsSha256 &&
  checkHardenedReferee rN RefereeFamily.neon c.termsSha256 &&
  (c.producer != rC.actor) &&
  (c.producer != rN.actor) &&
  (rC.actor != rN.actor)

private theorem checkSha256_iff (s : String) :
    checkSha256 s = true ↔ validSha256 s := by
  unfold checkSha256 validSha256
  simp

private theorem checkHardenedReferee_iff (r : HardenedReferee) (f : RefereeFamily) (sha : String) :
    checkHardenedReferee r f sha = true ↔ validHardenedReferee r f sha := by
  unfold checkHardenedReferee validHardenedReferee validModelTag
  simp [Bool.and_eq_true, bne, and_assoc]

/-- Theorem 1 (Exact Equivalence): Boolean gate equals `ValidHardenedDualApproval` iff. -/
theorem checkHardenedDualApproval_iff (c : HardenedCandidate) (rC rN : HardenedReferee) :
    checkHardenedDualApproval c rC rN = true ↔ ValidHardenedDualApproval c rC rN := by
  unfold checkHardenedDualApproval ValidHardenedDualApproval
  simp [Bool.and_eq_true, checkSha256_iff, checkHardenedReferee_iff, bne, and_assoc]

/-- Theorem 2 (Soundness): Passing the gate guarantees all 6 invariants. -/
theorem checkHardenedDualApproval_sound (c : HardenedCandidate) (rC rN : HardenedReferee)
    (h : checkHardenedDualApproval c rC rN = true) :
    ValidHardenedDualApproval c rC rN :=
  (checkHardenedDualApproval_iff c rC rN).mp h

/-- Theorem 3 (Completeness): Any record satisfying all 6 invariants passes the gate. -/
theorem checkHardenedDualApproval_complete (c : HardenedCandidate) (rC rN : HardenedReferee)
    (h : ValidHardenedDualApproval c rC rN) :
    checkHardenedDualApproval c rC rN = true :=
  (checkHardenedDualApproval_iff c rC rN).mpr h

/-- Theorem 4 (INV-COI-01-CANON): Canonical producer self-review in Carbon slot rejected. -/
theorem canon_self_review_carbon_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hself : c.producer = rC.actor) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.2.2.1 hself)

/-- Theorem 5 (INV-COI-01-CANON): Canonical producer self-review in Neon slot rejected. -/
theorem canon_self_review_neon_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hself : c.producer = rN.actor) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.2.2.2.1 hself)

/-- Theorem 6 (INV-COI-02-CANON): Same canonical actor in both Carbon & Neon slots rejected. -/
theorem canon_same_actor_dual_family_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hsame : rC.actor = rN.actor) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.2.2.2.2 hsame)

/-- Theorem 7 (INV-MODEL-01-STRICT): Placeholder model in Carbon slot rejected. -/
theorem placeholder_model_carbon_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hp : isPlaceholderModel rC.modelTag = true) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    have hf : isPlaceholderModel rC.modelTag = false := hv.2.2.2.1.2.1
    rw [hp] at hf
    exact Bool.noConfusion hf

/-- Theorem 8 (INV-MODEL-01-STRICT): Placeholder model in Neon slot rejected. -/
theorem placeholder_model_neon_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hp : isPlaceholderModel rN.modelTag = true) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    have hf : isPlaceholderModel rN.modelTag = false := hv.2.2.2.2.1.2.1
    rw [hp] at hf
    exact Bool.noConfusion hf

/-- Theorem 9 (INV-REASON-01-STRICT): Whitespace-only justification in Carbon slot rejected. -/
theorem whitespace_reason_carbon_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hw : rC.reasonHasNonSpace = false) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    have ht : rC.reasonHasNonSpace = true := hv.2.2.2.1.2.2.2.2.2.2.1
    rw [hw] at ht
    exact Bool.noConfusion ht

/-- Theorem 10 (INV-SHA256-01): Candidate/Carbon terms SHA-256 mismatch rejected. -/
theorem sha256_mismatch_carbon_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hneq : rC.verifiedTermsSha256 ≠ c.termsSha256) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    exact False.elim (hneq hv.2.2.2.1.2.2.2.2.2.2.2)

/-- Theorem 11 (INV-SHA256-01): Candidate/Neon terms SHA-256 mismatch rejected. -/
theorem sha256_mismatch_neon_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hneq : rN.verifiedTermsSha256 ≠ c.termsSha256) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    exact False.elim (hneq hv.2.2.2.2.1.2.2.2.2.2.2.2)

/-- Theorem 12 (INV-SHA256-01): Malformed (non-64-char) candidate SHA-256 rejected. -/
theorem invalid_sha256_len_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hlen : c.termsSha256.length ≠ 64) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    exact False.elim (hlen hv.2.2.1)

/-- Theorem 13 (INV-OFFSET-01): Offset mismatch rejected. -/
theorem offset_mismatch_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hneq : c.storedOffset ≠ c.declaredOffset) :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    exact False.elim (hneq hv.2.1)

/-- Theorem 14 (Unresolvable Actor Fail-Closed): Empty canonical handle in Carbon slot rejected. -/
theorem unresolvable_carbon_actor_rejected (c : HardenedCandidate) (rC rN : HardenedReferee)
    (hempty : rC.actor.handle = "") :
    checkHardenedDualApproval c rC rN = false := by
  cases h : checkHardenedDualApproval c rC rN with
  | false => rfl
  | true =>
    have hv := checkHardenedDualApproval_sound c rC rN h
    exact False.elim (hv.2.2.2.1.2.2.1 hempty)

/-- Theorem 15 (Non-Vacuity Constructive Witness, zero `decide`): Constructive proof that
    a valid triple `(c, rC, rN)` passes `checkHardenedDualApproval`. -/
theorem exists_valid_hardened_triple :
    ∃ (c : HardenedCandidate) (rC rN : HardenedReferee),
      checkHardenedDualApproval c rC rN = true := by
  let sha := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
  let c : HardenedCandidate :=
    { candidateId := "OEIS-WITNESS-1", producer := ⟨"a"⟩,
      storedOffset := 3, declaredOffset := 3, termsSha256 := sha }
  let rC : HardenedReferee :=
    { refereeId := 401, family := RefereeFamily.carbon, modelTag := "claude",
      actor := ⟨"ab"⟩, exitCode := 0, oeisMatches := 0,
      approved := true, reasonHasNonSpace := true, verifiedTermsSha256 := sha }
  let rN : HardenedReferee :=
    { refereeId := 402, family := RefereeFamily.neon, modelTag := "gemini",
      actor := ⟨"abc"⟩, exitCode := 0, oeisMatches := 0,
      approved := true, reasonHasNonSpace := true, verifiedTermsSha256 := sha }
  refine ⟨c, rC, rN, checkHardenedDualApproval_complete c rC rN ?_⟩
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hl : (1 : Nat) = 0 := congrArg String.length h; cases hl
  · exact ⟨rfl, rfl, (fun h => by have hl : (2 : Nat) = 0 := congrArg String.length h; cases hl), rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, (fun h => by have hl : (3 : Nat) = 0 := congrArg String.length h; cases hl), rfl, rfl, rfl, rfl, rfl⟩
  · intro h; injection h with hh; have hl : (1 : Nat) = 2 := congrArg String.length hh; cases hl
  · intro h; injection h with hh; have hl : (1 : Nat) = 3 := congrArg String.length hh; cases hl
  · intro h; injection h with hh; have hl : (2 : Nat) = 3 := congrArg String.length hh; cases hl

#print axioms checkHardenedDualApproval_iff
#print axioms checkHardenedDualApproval_sound
#print axioms checkHardenedDualApproval_complete
#print axioms canon_self_review_carbon_rejected
#print axioms canon_self_review_neon_rejected
#print axioms canon_same_actor_dual_family_rejected
#print axioms placeholder_model_carbon_rejected
#print axioms placeholder_model_neon_rejected
#print axioms whitespace_reason_carbon_rejected
#print axioms sha256_mismatch_carbon_rejected
#print axioms sha256_mismatch_neon_rejected
#print axioms invalid_sha256_len_rejected
#print axioms offset_mismatch_rejected
#print axioms unresolvable_carbon_actor_rejected
#print axioms exists_valid_hardened_triple

end Konu3OeisHardenedCoiGate
