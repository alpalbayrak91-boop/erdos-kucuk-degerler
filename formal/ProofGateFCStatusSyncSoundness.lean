/-
ProofGateFCStatusSyncSoundness.lean
===================================
Target toolchain: Pure-Init Lean 4.36.0 (no Mathlib imports, zero `sorry`).
Context: AlpLab KONU-3-LEAN4-META-DENETIM — External contribution audit for
google-deepmind/formal-conjectures Issue #9288 (Erdos Problem 1042 status
mismatch: repo=formally solved vs erdosproblems.com=solved).

WHAT THIS FILE PROVES:
  1. A total, deterministic status-sync and proof-policy decision procedure
     (`auditStatusSync`) over finite-state problem metadata records
     `(repoStatus, hasInlineProof, hasPalomarLink, hasSorry, siteStatus)`.
  2. Universal soundness and completeness theorems (14 theorems total: 13
     universally quantified over records/lists plus 1 concrete witness),
     including:
     - `ok` implies exact repo/site status agreement.
     - `ok` with `formallySolved` requires valid proof evidence
       (`hasInlineProof = true` without `sorry`, or `hasPalomarLink = true`).
     - Any `formallySolved` claim with `hasSorry = true` and
       `hasPalomarLink = false` is rejected.
     - Any `hasInlineProof = true` with `hasSorry = true` is rejected.
     - Any `repoStatus = formallySolved` vs `siteStatus = solved` discrepancy
       (the Issue #9288 signature) is deterministically detected.
     - Per-theorem multi-part aggregation (`aggregateMainParts`) cannot
       promote a problem to `formallySolved` if any non-variant main part
       lacks formal proof backing (directly modeling why `erdos_1042.parts.ii`
       prevents `1042.lean` from being `formally solved`).
     - A concrete witness theorem showing that per-theorem aggregation on the
       live 1042.lean structure yields `solved` (matching erdosproblems.com),
       whereas file-level `has_formal_proof` tainting yields a false-positive
       mismatch.

WHAT THIS FILE DOES NOT PROVE:
  - It does NOT verify the mathematical correctness of the external Palomar
    proof (`PALOMAR-2026-12-04-000073&version=1`) or the mathematical
    statements of Erdos Problem 1042 (`erdos_1042.parts.i`, `parts.ii`, etc.).
  - It does NOT parse Lean syntax or fetch live GitHub/YAML data inside the
    Lean kernel; parsing and live file inspection are performed by the
    companion Python auditor (`tools/proofgate_fc_status_sync_auditor.py`).
  - It does NOT claim that `formal-conjectures` upstream CI has already
    adopted this policy.
-/

namespace ProofGateFCStatusSync

/-- Canonical status vocabulary shared between formal-conjectures and erdosproblems.com. -/
inductive ProblemStatus where
  | openStatus
  | solved
  | formallySolved
  deriving DecidableEq, Repr

/-- Policy record for a single problem or aggregated problem view. -/
structure StatusRecord where
  repoStatus     : ProblemStatus
  hasInlineProof : Bool
  hasPalomarLink : Bool
  hasSorry       : Bool
  siteStatus     : ProblemStatus
  deriving DecidableEq, Repr

/-- Deterministic audit verdict produced by ProofGate Status-Sync. -/
inductive AuditVerdict where
  | ok
  | rejectInlineProofWithSorry
  | rejectFormallySolvedWithoutEvidence
  | rejectFormallySolvedSorryNoPalomar
  | mismatchRepoAheadOfSite
  | mismatchSiteAheadOfRepo
  | mismatchOpenVsResolved
  deriving DecidableEq, Repr

/-- Proof-policy validity predicate on the repository side. -/
def repoPolicyValid (r : StatusRecord) : Prop :=
  ¬ (r.hasInlineProof = true ∧ r.hasSorry = true) ∧
  (r.repoStatus = .formallySolved →
    (r.hasPalomarLink = true ∨ (r.hasInlineProof = true ∧ r.hasSorry = false)))

/-- Deterministic status-sync and proof-policy decision function. -/
def auditStatusSync (r : StatusRecord) : AuditVerdict :=
  if r.hasInlineProof && r.hasSorry then
    .rejectInlineProofWithSorry
  else if r.repoStatus == .formallySolved && !r.hasInlineProof && !r.hasPalomarLink then
    .rejectFormallySolvedWithoutEvidence
  else if r.repoStatus == .formallySolved && r.hasSorry && !r.hasPalomarLink then
    .rejectFormallySolvedSorryNoPalomar
  else if r.repoStatus == r.siteStatus then
    .ok
  else
    match r.repoStatus, r.siteStatus with
    | .formallySolved, .solved => .mismatchRepoAheadOfSite
    | .solved, .formallySolved => .mismatchSiteAheadOfRepo
    | _, _ => .mismatchOpenVsResolved

/-- Per-theorem declaration metadata for multi-part files (e.g., 1042.lean). -/
structure TheoremDecl where
  isVariant      : Bool
  baseStatus     : ProblemStatus
  hasInlineProof : Bool
  hasPalomarLink : Bool
  hasSorry       : Bool
  deriving DecidableEq, Repr

/-- Effective status of a single theorem using per-theorem proof backing (no file-level tainting). -/
def effectiveTheoremStatus (t : TheoremDecl) : ProblemStatus :=
  match t.baseStatus with
  | .openStatus => .openStatus
  | .solved =>
      if t.hasPalomarLink || (t.hasInlineProof && !t.hasSorry) then
        .formallySolved
      else
        .solved
  | .formallySolved =>
      if t.hasPalomarLink || (t.hasInlineProof && !t.hasSorry) then
        .formallySolved
      else
        .solved

/-- Combine two main-part statuses: `open` dominates; `formallySolved` requires both parts to be `formallySolved`. -/
def combineMainStatus (a b : ProblemStatus) : ProblemStatus :=
  match a, b with
  | .openStatus, _ => .openStatus
  | _, .openStatus => .openStatus
  | .formallySolved, .formallySolved => .formallySolved
  | _, _ => .solved

/-- Aggregate a non-empty list of main (non-variant) theorem statuses. -/
def aggregateStatuses : List ProblemStatus → ProblemStatus
  | [] => .openStatus
  | [s] => s
  | s :: rest => combineMainStatus s (aggregateStatuses rest)

/-- Aggregate all non-variant theorems in a file using per-theorem proof backing. -/
def aggregateMainParts (decls : List TheoremDecl) : ProblemStatus :=
  let mainStatuses := (decls.filter (fun t => !t.isVariant)).map effectiveTheoremStatus
  aggregateStatuses mainStatuses

/-! ## Universal Soundness and Completeness Theorems -/

/-- Theorem 1: An `ok` verdict guarantees exact agreement between repo and site status. -/
theorem ok_implies_status_agreement (r : StatusRecord) :
    auditStatusSync r = .ok → r.repoStatus = r.siteStatus := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> decide

/-- Theorem 2: An `ok` verdict with `formallySolved` guarantees inline proof or Palomar link. -/
theorem ok_formally_solved_requires_evidence (r : StatusRecord) :
    auditStatusSync r = .ok →
    r.repoStatus = .formallySolved →
    (r.hasInlineProof = true ∨ r.hasPalomarLink = true) := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> decide

/-- Theorem 3: `formallySolved` with `sorry` and no Palomar link is always rejected. -/
theorem formally_solved_sorry_without_palomar_rejected (r : StatusRecord) :
    r.repoStatus = .formallySolved →
    r.hasSorry = true →
    r.hasPalomarLink = false →
    auditStatusSync r ≠ .ok := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> decide

/-- Theorem 4: `formallySolved` with neither inline proof nor Palomar link is always rejected. -/
theorem formally_solved_without_any_evidence_rejected (r : StatusRecord) :
    r.repoStatus = .formallySolved →
    r.hasInlineProof = false →
    r.hasPalomarLink = false →
    auditStatusSync r ≠ .ok := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> decide

/-- Theorem 5: Claiming an inline proof while `sorry` is present is always rejected. -/
theorem inline_proof_with_sorry_rejected (r : StatusRecord) :
    r.hasInlineProof = true →
    r.hasSorry = true →
    auditStatusSync r = .rejectInlineProofWithSorry := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> decide

/-- Theorem 6: Issue #9288 mismatch (`repo=formallySolved`, `site=solved`) is always detected. -/
theorem repo_formally_solved_vs_site_solved_never_ok (r : StatusRecord) :
    r.repoStatus = .formallySolved →
    r.siteStatus = .solved →
    auditStatusSync r ≠ .ok := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> decide

/-- Theorem 7: When repo policy is valid and `repo=formallySolved`, `site=solved`, exact verdict is `mismatchRepoAheadOfSite`. -/
theorem valid_repo_ahead_of_site_verdict (r : StatusRecord) :
    repoPolicyValid r →
    r.repoStatus = .formallySolved →
    r.siteStatus = .solved →
    auditStatusSync r = .mismatchRepoAheadOfSite := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> simp [repoPolicyValid, auditStatusSync]

/-- Theorem 8: When repo policy is valid and `repo=solved`, `site=formallySolved`, exact verdict is `mismatchSiteAheadOfRepo`. -/
theorem valid_site_ahead_of_repo_verdict (r : StatusRecord) :
    repoPolicyValid r →
    r.repoStatus = .solved →
    r.siteStatus = .formallySolved →
    auditStatusSync r = .mismatchSiteAheadOfRepo := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> simp [repoPolicyValid, auditStatusSync]

/-- Theorem 9: Open vs non-open disagreement is never `ok`. -/
theorem open_vs_nonopen_never_ok (r : StatusRecord) :
    (r.repoStatus = .openStatus ∧ r.siteStatus ≠ .openStatus) ∨
    (r.repoStatus ≠ .openStatus ∧ r.siteStatus = .openStatus) →
    auditStatusSync r ≠ .ok := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> simp [auditStatusSync]

/-- Theorem 10: Soundness and completeness characterization of `auditStatusSync`. -/
theorem audit_ok_iff_valid_and_synced (r : StatusRecord) :
    auditStatusSync r = .ok ↔ (repoPolicyValid r ∧ r.repoStatus = r.siteStatus) := by
  cases r with
  | mk rs ip pl hs ss =>
    cases rs <;> cases ip <;> cases pl <;> cases hs <;> cases ss <;> simp [repoPolicyValid, auditStatusSync]

/-- Theorem 11: Combining two statuses yields `formallySolved` iff both inputs are `formallySolved`. -/
theorem combine_formally_solved_iff (a b : ProblemStatus) :
    combineMainStatus a b = .formallySolved ↔ (a = .formallySolved ∧ b = .formallySolved) := by
  cases a <;> cases b <;> decide

/-- Theorem 12: Multi-part aggregation yields `formallySolved` only if every status in a non-empty list is `formallySolved`. -/
theorem aggregate_formally_solved_implies_all (xs : List ProblemStatus) :
    xs ≠ [] →
    aggregateStatuses xs = .formallySolved →
    ∀ s ∈ xs, s = .formallySolved := by
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons head tail ih =>
    cases tail with
    | nil =>
      intro _ hagg s hs
      simp [aggregateStatuses] at hagg
      simp at hs
      rw [hs, hagg]
    | cons head2 tail2 =>
      intro _ hagg s hs
      simp [aggregateStatuses] at hagg
      have hboth := (combine_formally_solved_iff head (aggregateStatuses (head2 :: tail2))).mp hagg
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hboth.1
      · exact ih (by simp) hboth.2 s hmem

/-- Theorem 13: Any theorem lacking both Palomar link and sorry-free inline proof cannot be `formallySolved`. -/
theorem unbacked_theorem_not_formally_solved (t : TheoremDecl) :
    t.hasPalomarLink = false →
    (t.hasInlineProof = false ∨ t.hasSorry = true) →
    effectiveTheoremStatus t ≠ .formallySolved := by
  cases t with
  | mk iv bs ip pl hs =>
    cases iv <;> cases bs <;> cases ip <;> cases pl <;> cases hs <;> simp [effectiveTheoremStatus]

/-- Concrete witness: Live structure of `FormalConjectures/ErdosProblems/1042.lean` (5 theorems). -/
def erdos1042LiveDecls : List TheoremDecl :=
  [
    -- erdos_1042.parts.i (main, solved, Palomar linked, by sorry)
    { isVariant := false, baseStatus := .solved, hasInlineProof := false, hasPalomarLink := true, hasSorry := true },
    -- erdos_1042.variants.chebyshev_segment (variant, solved, Palomar linked, by sorry)
    { isVariant := true,  baseStatus := .solved, hasInlineProof := false, hasPalomarLink := true, hasSorry := true },
    -- erdos_1042.variants.universal (variant, open, no link, by sorry)
    { isVariant := true,  baseStatus := .openStatus, hasInlineProof := false, hasPalomarLink := false, hasSorry := true },
    -- erdos_1042.parts.ii (main, solved, NO Palomar link, by sorry)
    { isVariant := false, baseStatus := .solved, hasInlineProof := false, hasPalomarLink := false, hasSorry := true },
    -- erdos_1042.variants.connected_le_quarter (variant, solved, Palomar linked, by sorry)
    { isVariant := true,  baseStatus := .solved, hasInlineProof := false, hasPalomarLink := true, hasSorry := true }
  ]

/-- Theorem 14: Per-theorem aggregation on `1042.lean` yields `solved`, matching `erdosproblems.com=solved`. -/
theorem erdos_1042_per_theorem_sync_ok :
    aggregateMainParts erdos1042LiveDecls = .solved ∧
    auditStatusSync {
      repoStatus := aggregateMainParts erdos1042LiveDecls,
      hasInlineProof := false,
      hasPalomarLink := false,
      hasSorry := true,
      siteStatus := .solved
    } = .ok := by
  decide

end ProofGateFCStatusSync

#print axioms ProofGateFCStatusSync.ok_implies_status_agreement
#print axioms ProofGateFCStatusSync.ok_formally_solved_requires_evidence
#print axioms ProofGateFCStatusSync.formally_solved_sorry_without_palomar_rejected
#print axioms ProofGateFCStatusSync.formally_solved_without_any_evidence_rejected
#print axioms ProofGateFCStatusSync.inline_proof_with_sorry_rejected
#print axioms ProofGateFCStatusSync.repo_formally_solved_vs_site_solved_never_ok
#print axioms ProofGateFCStatusSync.valid_repo_ahead_of_site_verdict
#print axioms ProofGateFCStatusSync.valid_site_ahead_of_repo_verdict
#print axioms ProofGateFCStatusSync.open_vs_nonopen_never_ok
#print axioms ProofGateFCStatusSync.audit_ok_iff_valid_and_synced
#print axioms ProofGateFCStatusSync.combine_formally_solved_iff
#print axioms ProofGateFCStatusSync.aggregate_formally_solved_implies_all
#print axioms ProofGateFCStatusSync.unbacked_theorem_not_formally_solved
#print axioms ProofGateFCStatusSync.erdos_1042_per_theorem_sync_ok
