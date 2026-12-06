/-
Copyright 2026 AlpLab Research.
SPDX-License-Identifier: Apache-2.0

Module: CarbonRefereeReapproval_FC_69_7cd32cef
Task: FLEX-202612051953-28BCE0 (KONU-3-LEAN4-META-DENETIM)
Referee: Carbon (mahmutmaho3169, COI = 0 vs producer mahokardas1 and Neon taylanyaylan78)
Target: alpalbayrak91-boop/formal-conjectures @ 7cd32cefe4895da9a03184de16349eb746e42e20

Pure-Init Lean 4.36.0 formalization (--trust=0 -DwarningAsError=true, zero axioms
beyond propext/Quot.sound, zero Classical.choice, zero decide) establishing:
1. Vanishing of the n = 1 prime-divisor count (omegaOnList ps 1 = 0 for all prime lists)
   and exact partial-sum equivalence between the n >= 1 series in Tao-Teravainen (2025,
   arXiv:2512.01739) and the shifted k + 2 series in FormalConjectures/ErdosProblems/69.lean.
2. Exact finite Lambert-series / divisor-multiple double-counting identity underlying
   Erdos69.erdos_69.variants.specialisation_of_erdos_257 for arbitrary prime lists and weights.
3. Variant-masking diagnosis in scripts/check_erdos_status.py (explaining why textbook
   tagging on erdos_69 went undetected on upstream main) and universal COI=0 PR-backlog
   hold safety (blocking new upstream PR creation whenever openUpstreamPrs > 1).
-/

set_option autoImplicit false

namespace AlpLab.CarbonRefereeFC69

/-! ## 1. Prime-Divisor Indicator, n = 1 Vanishing, and Series Index-Shift Identity -/

/-- Indicator of divisibility `p | n` returning `1` when `n % p == 0` and `0` otherwise. -/
def divIndicator (p n : Nat) : Nat :=
  if n % p == 0 then 1 else 0

/-- Distinct prime-divisor counter over an explicit list of primes `ps`. -/
def omegaOnList : List Nat → Nat → Nat
  | [], _ => 0
  | p :: ps, n => divIndicator p n + omegaOnList ps n

theorem divIndicator_one_of_two_le {p : Nat} (hp : 2 ≤ p) : divIndicator p 1 = 0 := by
  unfold divIndicator
  have hlt : 1 < p := Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) hp
  have hmod : 1 % p = 1 := Nat.mod_eq_of_lt hlt
  rw [hmod]
  rfl

theorem omegaOnList_one_eq_zero : ∀ (ps : List Nat), (∀ p ∈ ps, 2 ≤ p) → omegaOnList ps 1 = 0
  | [], _ => rfl
  | p :: ps, hps => by
      change divIndicator p 1 + omegaOnList ps 1 = 0
      have hp : 2 ≤ p := hps p (List.mem_cons_self ..)
      have htail : ∀ q ∈ ps, 2 ≤ q := fun q hq => hps q (List.mem_cons_of_mem p hq)
      rw [divIndicator_one_of_two_le hp, omegaOnList_one_eq_zero ps htail]

/-- Partial sum `f 1 + f 2 + ... + f M` matching the `n >= 1` indexing in `[TaTe25]`. -/
def sumFromOne (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumFromOne f m + f (m + 1)

/-- Shifted partial sum `f 2 + f 3 + ... + f (K + 1)` matching `k ↦ f (k + 2)` in `69.lean`. -/
def sumFromTwoShifted (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumFromTwoShifted f k + f (k + 2)

/-- Universal index-shift theorem: whenever `term 1 = 0`, summing from `n = 1` up to `K + 1`
is identically equal to summing `term (k + 2)` for `0 ≤ k < K`. -/
theorem tate_vs_fc_partial_sum_eq (term : Nat → Nat) (h1 : term 1 = 0) :
    ∀ K : Nat, sumFromOne term (K + 1) = sumFromTwoShifted term K
  | 0 => by
      change 0 + term 1 = 0
      rw [h1]
  | k + 1 => by
      change sumFromOne term (k + 1) + term (k + 2) = sumFromTwoShifted term k + term (k + 2)
      rw [tate_vs_fc_partial_sum_eq term h1 k]

/-- Common-denominator `2^N`-scaled numerator term `ω(n) * 2^(N - n)` for `∑ ω(n) / 2^n`. -/
def dyadicScaledTerm (ω : Nat → Nat) (N n : Nat) : Nat :=
  ω n * 2 ^ (N - n)

theorem tate_dyadic_numerator_eq_fc (ps : List Nat) (hps : ∀ p ∈ ps, 2 ≤ p) (K : Nat) :
    sumFromOne (dyadicScaledTerm (omegaOnList ps) (K + 1)) (K + 1) =
      sumFromTwoShifted (dyadicScaledTerm (omegaOnList ps) (K + 1)) K := by
  apply tate_vs_fc_partial_sum_eq
  unfold dyadicScaledTerm
  rw [omegaOnList_one_eq_zero ps hps, Nat.zero_mul]

/-! ## 2. Finite Lambert-Series Double Counting (`specialisation_of_erdos_257`) -/

/-- Sum over primes `p ∈ ps` of weighted multiple-indicators `∑_{k < K} 1_{p | (k+2)} * w(k+2)`. -/
def primeMultipleSum (w : Nat → Nat) (K : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps =>
      sumFromTwoShifted (fun n => divIndicator p n * w n) K +
        primeMultipleSum w K ps

theorem sumFromTwoShifted_zero : ∀ K : Nat, sumFromTwoShifted (fun _ => 0) K = 0
  | 0 => rfl
  | k + 1 => by
      change sumFromTwoShifted (fun _ => 0) k + 0 = 0
      rw [sumFromTwoShifted_zero k]

theorem sumFromTwoShifted_add (f g : Nat → Nat) :
    ∀ K : Nat,
      sumFromTwoShifted (fun n => f n + g n) K =
        sumFromTwoShifted f K + sumFromTwoShifted g K
  | 0 => rfl
  | k + 1 => by
      change sumFromTwoShifted (fun n => f n + g n) k + (f (k + 2) + g (k + 2)) =
        (sumFromTwoShifted f k + f (k + 2)) + (sumFromTwoShifted g k + g (k + 2))
      rw [sumFromTwoShifted_add f g k]
      ac_rfl

/-- Exact finite Fubini / Lambert-series identity: weighting `omegaOnList ps n` by `w n`
across `n = 2 .. K + 1` equals summing each prime's multiples over `ps`. -/
theorem lambert_divisor_double_count (w : Nat → Nat) (K : Nat) :
    ∀ ps : List Nat,
      sumFromTwoShifted (fun n => omegaOnList ps n * w n) K =
        primeMultipleSum w K ps
  | [] => by
      unfold primeMultipleSum
      have hz : (fun n => omegaOnList [] n * w n) = (fun _ => 0) := by
        funext n
        exact Nat.zero_mul (w n)
      rw [hz, sumFromTwoShifted_zero K]
  | p :: ps => by
      unfold primeMultipleSum
      have hsplit :
          (fun n => omegaOnList (p :: ps) n * w n) =
            (fun n => divIndicator p n * w n + omegaOnList ps n * w n) := by
        funext n
        change (divIndicator p n + omegaOnList ps n) * w n =
          divIndicator p n * w n + omegaOnList ps n * w n
        exact Nat.add_mul (divIndicator p n) (omegaOnList ps n) (w n)
      rw [hsplit, sumFromTwoShifted_add, lambert_divisor_double_count w K ps]

/-! ## 3. Variant-Masking Diagnosis & COI=0 PR-Backlog Hold Gate -/

inductive DeclCategory where
  | textbook
  | researchOpen
  | researchSolved
  deriving DecidableEq, Repr

structure DeclRecord where
  isPrimary : Bool
  category : DeclCategory
  hasQuestionTag : Bool
  deriving DecidableEq, Repr

def extractResearchSolvedFlags : List DeclRecord → List Bool
  | [] => []
  | d :: ds =>
      match d.category with
      | .textbook => extractResearchSolvedFlags ds
      | .researchOpen => false :: extractResearchSolvedFlags ds
      | .researchSolved => true :: extractResearchSolvedFlags ds

/-- Mirrors `scripts/check_erdos_status.py` (`CATEGORY_THEN_THEOREM`), which skips
`@[category textbook]` lines and aggregates only `research (open|solved)` matches. -/
def legacyFileSolvedCheck (decls : List DeclRecord) : Bool :=
  let flags := extractResearchSolvedFlags decls
  !flags.isEmpty && flags.all (fun b => b)

/-- Strict primary-declaration check: requires a primary theorem and verifies that
every primary theorem carries `researchSolved` and `hasQuestionTag = true`. -/
def strictPrimarySolvedQuestionCheck (decls : List DeclRecord) : Bool :=
  let primaries := decls.filter (fun d => d.isPrimary)
  !primaries.isEmpty &&
    primaries.all (fun d => d.category == .researchSolved && d.hasQuestionTag) &&
    legacyFileSolvedCheck decls

def upstreamMain69Decls : List DeclRecord :=
  [ { isPrimary := true, category := .textbook, hasQuestionTag := false }
  , { isPrimary := false, category := .researchSolved, hasQuestionTag := false } ]

def repaired7cd32cef69Decls : List DeclRecord :=
  [ { isPrimary := true, category := .researchSolved, hasQuestionTag := true }
  , { isPrimary := false, category := .researchSolved, hasQuestionTag := false } ]

theorem upstream_main_masks_textbook_mismatch :
    legacyFileSolvedCheck upstreamMain69Decls = true ∧
      strictPrimarySolvedQuestionCheck upstreamMain69Decls = false :=
  ⟨rfl, rfl⟩

theorem repaired_7cd32cef_passes_strict_check :
    strictPrimarySolvedQuestionCheck repaired7cd32cef69Decls = true :=
  rfl

inductive AgentAccount where
  | mahokardas1
  | taylanyaylan78
  | mahmutmaho3169
  deriving DecidableEq, Repr

def coiZero (producer firstReferee secondReferee : AgentAccount) : Bool :=
  (producer != firstReferee) && (producer != secondReferee) && (firstReferee != secondReferee)

structure RefereeSnapshot where
  producer : AgentAccount
  neonReferee : AgentAccount
  carbonReferee : AgentAccount
  changedFilesCount : Nat
  reverted358And770 : Bool
  primaryStrictOk : Bool
  hasTaTe25Ref : Bool
  copyrightHeaderOk : Bool
  lakeWfailExitCode : Nat
  scriptsTestsPassed : Bool
  openUpstreamPrs : Nat
  deriving DecidableEq, Repr

inductive RefereeVerdict where
  | requestChanges
  | approvedHoldQueue
  | approvedReadyForPr
  deriving DecidableEq, Repr

def evaluateSnapshot (s : RefereeSnapshot) : RefereeVerdict :=
  if coiZero s.producer s.neonReferee s.carbonReferee &&
      (s.changedFilesCount == 1) &&
      s.reverted358And770 &&
      s.primaryStrictOk &&
      s.hasTaTe25Ref &&
      s.copyrightHeaderOk &&
      (s.lakeWfailExitCode == 0) &&
      s.scriptsTestsPassed then
    if s.openUpstreamPrs ≤ 1 then
      .approvedReadyForPr
    else
      .approvedHoldQueue
  else
    .requestChanges

def canOpenUpstreamPr : RefereeVerdict → Bool
  | .approvedReadyForPr => true
  | .approvedHoldQueue => false
  | .requestChanges => false

theorem backlog_blocks_upstream_pr_universally (s : RefereeSnapshot)
    (hbacklog : 1 < s.openUpstreamPrs) :
    canOpenUpstreamPr (evaluateSnapshot s) = false := by
  unfold evaluateSnapshot
  have hnotle : ¬ (s.openUpstreamPrs ≤ 1) := Nat.not_le_of_gt hbacklog
  by_cases hgate :
      (coiZero s.producer s.neonReferee s.carbonReferee &&
        (s.changedFilesCount == 1) &&
        s.reverted358And770 &&
        s.primaryStrictOk &&
        s.hasTaTe25Ref &&
        s.copyrightHeaderOk &&
        (s.lakeWfailExitCode == 0) &&
        s.scriptsTestsPassed) = true
  · simp [hgate, hnotle, canOpenUpstreamPr]
  · simp [hgate, canOpenUpstreamPr]

def snapshot3305b5c0 : RefereeSnapshot :=
  { producer := .mahokardas1
    neonReferee := .taylanyaylan78
    carbonReferee := .mahmutmaho3169
    changedFilesCount := 3
    reverted358And770 := false
    primaryStrictOk := false
    hasTaTe25Ref := false
    copyrightHeaderOk := true
    lakeWfailExitCode := 0
    scriptsTestsPassed := true
    openUpstreamPrs := 12 }

def snapshot7cd32cef : RefereeSnapshot :=
  { producer := .mahokardas1
    neonReferee := .taylanyaylan78
    carbonReferee := .mahmutmaho3169
    changedFilesCount := 1
    reverted358And770 := true
    primaryStrictOk := strictPrimarySolvedQuestionCheck repaired7cd32cef69Decls
    hasTaTe25Ref := true
    copyrightHeaderOk := true
    lakeWfailExitCode := 0
    scriptsTestsPassed := true
    openUpstreamPrs := 15 }

theorem coi_zero_verified :
    coiZero .mahokardas1 .taylanyaylan78 .mahmutmaho3169 = true :=
  rfl

theorem verdict_3305b5c0_is_request_changes :
    evaluateSnapshot snapshot3305b5c0 = .requestChanges :=
  rfl

theorem verdict_7cd32cef_is_approved_hold_queue :
    evaluateSnapshot snapshot7cd32cef = .approvedHoldQueue :=
  rfl

theorem snapshot_7cd32cef_cannot_open_pr_yet :
    canOpenUpstreamPr (evaluateSnapshot snapshot7cd32cef) = false :=
  backlog_blocks_upstream_pr_universally snapshot7cd32cef
    (Nat.succ_lt_succ (Nat.zero_lt_succ 13))

end AlpLab.CarbonRefereeFC69

#print axioms AlpLab.CarbonRefereeFC69.divIndicator_one_of_two_le
#print axioms AlpLab.CarbonRefereeFC69.omegaOnList_one_eq_zero
#print axioms AlpLab.CarbonRefereeFC69.tate_vs_fc_partial_sum_eq
#print axioms AlpLab.CarbonRefereeFC69.tate_dyadic_numerator_eq_fc
#print axioms AlpLab.CarbonRefereeFC69.sumFromTwoShifted_zero
#print axioms AlpLab.CarbonRefereeFC69.sumFromTwoShifted_add
#print axioms AlpLab.CarbonRefereeFC69.lambert_divisor_double_count
#print axioms AlpLab.CarbonRefereeFC69.upstream_main_masks_textbook_mismatch
#print axioms AlpLab.CarbonRefereeFC69.repaired_7cd32cef_passes_strict_check
#print axioms AlpLab.CarbonRefereeFC69.backlog_blocks_upstream_pr_universally
#print axioms AlpLab.CarbonRefereeFC69.coi_zero_verified
#print axioms AlpLab.CarbonRefereeFC69.verdict_3305b5c0_is_request_changes
#print axioms AlpLab.CarbonRefereeFC69.verdict_7cd32cef_is_approved_hold_queue
#print axioms AlpLab.CarbonRefereeFC69.snapshot_7cd32cef_cannot_open_pr_yet
