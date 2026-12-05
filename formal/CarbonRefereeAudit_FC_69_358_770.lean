/-
Copyright (c) 2026 AlpLab Research (KONU-3-LEAN4-META-DENETIM).
Package: HAKEM-CARBON-FC-69-358-770-20261207
Author: Carbon Independent Referee (mahmutmaho3169, COI=0 != mahokardas1, != taylanyaylan78)
Toolchain: Pure-Init Lean 4.36.0 (zero Mathlib imports, zero sorryAx, zero warnings;
10/18 theorems axiom-free and 8/18 depending only on standard [propext, Classical.choice, Quot.sound];
zero decide tactic in proofs; concrete profile checks T17..T18 use rfl).
-/

namespace CarbonRefereeAuditFC69_358_770

/-! ## Section 1: 6-Gate Upstream `formal-conjectures` Patch & Quorum Meta-Auditor -/

inductive ModelFamily where
  | carbon
  | neon
  deriving DecidableEq, Repr

inductive RefereeVerdict where
  | approve
  | requestChanges
  deriving DecidableEq, Repr

inductive FcCategory where
  | researchOpen
  | researchSolved
  | textbook
  | api
  deriving DecidableEq, Repr

structure FcFilePatchProfile where
  problemNumber : Nat
  category : FcCategory
  hasMergedFormalProof : Bool
  competingOpenPrCount : Nat
  mutatesSharedDef : Bool
  isYesNoEnglishQuestion : Bool
  hasQuestionTag : Bool
  hasPrimarySolvedCitation : Bool
  hasCopyPasteCitationMismatch : Bool
  hasSilencedDeadBinder : Bool
  deriving DecidableEq, Repr

/-- Gate INV-FC-01..05 for an individual file patch in `google-deepmind/formal-conjectures`. -/
def evalPatchGate (p : FcFilePatchProfile) : Bool :=
  (!(p.hasMergedFormalProof && p.mutatesSharedDef)) &&
  (!(decide (0 < p.competingOpenPrCount) && p.mutatesSharedDef)) &&
  ((!p.isYesNoEnglishQuestion) || p.hasQuestionTag) &&
  ((!(decide (p.category = .researchSolved))) || p.hasPrimarySolvedCitation) &&
  (!p.hasCopyPasteCitationMismatch) &&
  (!p.hasSilencedDeadBinder)

/-- Gate INV-FC-06: Per-repo 1-open-PR discipline (`accountOpenPrs == 0` required before new PR). -/
def canSubmitUpstreamPr (patches : List FcFilePatchProfile) (accountOpenPrs : Nat) : Bool :=
  decide (accountOpenPrs = 0) && patches.all evalPatchGate

/-- Cross-family COI=0 dual-referee quorum (`Carbon` + `Neon` distinct accounts & families). -/
def dualFamilyApproved
    (authorId ref1Id ref2Id : Nat)
    (ref1Fam ref2Fam : ModelFamily)
    (v1 v2 : RefereeVerdict) : Bool :=
  decide (authorId ≠ ref1Id) &&
  decide (authorId ≠ ref2Id) &&
  decide (ref1Id ≠ ref2Id) &&
  decide (ref1Fam ≠ ref2Fam) &&
  decide (v1 = .approve) &&
  decide (v2 = .approve)

theorem T01_merged_formal_proof_def_mutation_rejected
    (p : FcFilePatchProfile)
    (h_merged : p.hasMergedFormalProof = true)
    (h_mut : p.mutatesSharedDef = true) :
    evalPatchGate p = false := by
  unfold evalPatchGate
  rw [h_merged, h_mut]
  rfl

theorem T02_competing_open_pr_def_mutation_rejected
    (p : FcFilePatchProfile)
    (h_pr : 0 < p.competingOpenPrCount)
    (h_mut : p.mutatesSharedDef = true) :
    evalPatchGate p = false := by
  unfold evalPatchGate
  have hdec : decide (0 < p.competingOpenPrCount) = true := decide_eq_true h_pr
  rw [hdec, h_mut]
  cases p.hasMergedFormalProof <;> rfl

theorem T03_yes_no_missing_question_tag_rejected
    (p : FcFilePatchProfile)
    (h_yn : p.isYesNoEnglishQuestion = true)
    (h_no_q : p.hasQuestionTag = false) :
    evalPatchGate p = false := by
  unfold evalPatchGate
  rw [h_yn, h_no_q]
  cases (!(p.hasMergedFormalProof && p.mutatesSharedDef)) <;>
    cases (!(decide (0 < p.competingOpenPrCount) && p.mutatesSharedDef)) <;> rfl

theorem T04_dead_binder_rejected
    (p : FcFilePatchProfile)
    (h_dead : p.hasSilencedDeadBinder = true) :
    evalPatchGate p = false := by
  unfold evalPatchGate
  rw [h_dead]
  exact Bool.and_false _

theorem T05_open_pr_backlog_blocks_upstream_pr
    (patches : List FcFilePatchProfile)
    (accountOpenPrs : Nat)
    (h_backlog : 0 < accountOpenPrs) :
    canSubmitUpstreamPr patches accountOpenPrs = false := by
  match accountOpenPrs, h_backlog with
  | _ + 1, _ => rfl

theorem T06_carbon_request_changes_blocks_quorum
    (authorId ref1Id ref2Id : Nat)
    (ref1Fam ref2Fam : ModelFamily)
    (v1 : RefereeVerdict) :
    dualFamilyApproved authorId ref1Id ref2Id ref1Fam ref2Fam v1 .requestChanges = false := by
  unfold dualFamilyApproved
  exact Bool.and_false _

/-! ## Section 2: Erdos Problem #358 Universal Equivalence, Countermodel & Dead-Binder Proofs -/

def StrictMonoNat (A : Nat → Nat) : Prop :=
  ∀ ⦃i j : Nat⦄, i < j → A i < A j

theorem T07_strictMono_ge_id {A : Nat → Nat} (hA : StrictMonoNat A) :
    ∀ i : Nat, i ≤ A i
  | 0 => Nat.zero_le _
  | i + 1 =>
    have ih : i ≤ A i := T07_strictMono_ge_id hA i
    have hstep : A i < A (i + 1) := hA (Nat.lt_succ_self i)
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hstep)

theorem T08_strictMono_pos_of_pos {A : Nat → Nat} (hA : StrictMonoNat A)
    {i : Nat} (hi : 0 < i) : 0 < A i :=
  Nat.lt_of_lt_of_le hi (T07_strictMono_ge_id hA i)

theorem strictMono_injective {A : Nat → Nat} (hA : StrictMonoNat A)
    {i j : Nat} (heq : A i = A j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · have := hA hlt; omega
  · rfl
  · have := hA hgt; omega

/-- Sum of `A i` over `k` consecutive indices starting at `u`. -/
def sumRun (A : Nat → Nat) (u : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => A u + sumRun A (u + 1) k

/-- Exact Pure-Init model of `∑ i ∈ Finset.Icc u v, A i`. -/
def sumIcc (A : Nat → Nat) (u v : Nat) : Nat :=
  if u ≤ v then sumRun A u (v - u + 1) else 0

theorem sumIcc_of_gt (A : Nat → Nat) {u v : Nat} (hgt : v < u) :
    sumIcc A u v = 0 := by
  unfold sumIcc
  split
  · next hle => exact absurd hle (by omega)
  · rfl

theorem sumIcc_diag (A : Nat → Nat) (u : Nat) :
    sumIcc A u u = A u := by
  unfold sumIcc
  split
  · have hsub : u - u + 1 = 1 := by omega
    rw [hsub]
    unfold sumRun
    exact Nat.add_zero (A u)
  · next hnot => exact absurd (Nat.le_refl u) hnot

theorem le_sumIcc_of_le (A : Nat → Nat) {u v : Nat} (hle : u ≤ v) :
    A u ≤ sumIcc A u v := by
  unfold sumIcc
  split
  · have hk : v - u + 1 = (v - u) + 1 := rfl
    rw [hk, sumRun]
    omega
  · next hnot => exact absurd hle hnot

/-- Upstream `main` & `plby/lean-proofs` definition: `0 < u ∧ 0 < v ∧ n = sumIcc A u v`. -/
def inRepoRep (A : Nat → Nat) (n u v : Nat) : Prop :=
  0 < u ∧ 0 < v ∧ n = sumIcc A u v

/-- Patched `3305b5c0` definition: `0 < u ∧ u ≤ v ∧ n = sumIcc A u v`. -/
def inFixedRep (A : Nat → Nat) (n u v : Nat) : Prop :=
  0 < u ∧ u ≤ v ∧ n = sumIcc A u v

theorem T09_erdos358_repo_iff_fixed_of_pos_n
    (A : Nat → Nat) {n u v : Nat} (hn : 0 < n) :
    inRepoRep A n u v ↔ inFixedRep A n u v := by
  unfold inRepoRep inFixedRep
  constructor
  · rintro ⟨hu, _, hsum⟩
    have huv : u ≤ v := by
      if hle : u ≤ v then
        exact hle
      else
        rw [sumIcc_of_gt A (by omega)] at hsum
        omega
    exact ⟨hu, huv, hsum⟩
  · rintro ⟨hu, huv, hsum⟩
    exact ⟨hu, Nat.lt_of_lt_of_le hu huv, hsum⟩

theorem T10_erdos358_fixed_zero_empty_of_pos_seq
    {A : Nat → Nat} (hpos : ∀ i, 0 < i → 0 < A i) (u v : Nat) :
    ¬ inFixedRep A 0 u v := by
  rintro ⟨hu, huv, hsum⟩
  have hle : A u ≤ sumIcc A u v := le_sumIcc_of_le A huv
  have hau : 0 < A u := hpos u hu
  omega

theorem T11_erdos358_repo_zero_infinite_family
    (A : Nat → Nat) (k : Nat) :
    inRepoRep A 0 (k + 2) 1 := by
  refine ⟨by omega, by omega, ?_⟩
  rw [sumIcc_of_gt A (by omega)]

/-- Degenerate non-monotone sequence with `A 1 = 0`: exact witness where `f_repo A 0 ≠ f_fixed A 0`. -/
def A_deg (i : Nat) : Nat :=
  if i == 1 then 0 else i

theorem T12_erdos358_countermodel_degenerate_zero :
    inFixedRep A_deg 0 1 1 ∧
    ∀ u v : Nat, inFixedRep A_deg 0 u v → u = 1 ∧ v = 1 := by
  constructor
  · refine ⟨by omega, Nat.le_refl 1, ?_⟩
    rw [sumIcc_diag]
    rfl
  · rintro u v ⟨hu, huv, hsum⟩
    have hu1 : u = 1 := by
      rcases Nat.eq_or_lt_of_le hu with heq1 | hgt1
      · exact heq1.symm
      · have hle : A_deg u ≤ sumIcc A_deg u v := le_sumIcc_of_le A_deg huv
        have hne : (u == 1) = false := beq_false_of_ne (by omega)
        have hau : A_deg u = u := by unfold A_deg; rw [hne]; rfl
        rw [hau] at hle
        omega
    subst hu1
    rcases Nat.eq_or_lt_of_le huv with hveq | hvgt
    · exact ⟨rfl, hveq.symm⟩
    · unfold sumIcc at hsum
      split at hsum
      · have hm : v - 1 + 1 = ((v - 2) + 1) + 1 := by omega
        rw [hm] at hsum
        simp only [sumRun] at hsum
        have ha1 : A_deg 1 = 0 := rfl
        have ha2 : A_deg 2 = 2 := rfl
        rw [ha1, ha2] at hsum
        omega
      · next hnot => exact absurd huv hnot

/-- Theorem T13: Under `inFixedRep` and `StrictMonoNat A`, two distinct representations of ANY
    `n : Nat` (including `n = 0`, WITHOUT `0 < n`) force a nontrivial representation `u < v`.
    This proves `(_hn : 0 < n)` in commit `3305b5c0` is dead hypothesis debt. -/
theorem T13_erdos358_nontrivial_of_two_fixed_unconditional
    {A : Nat → Nat} (hA : StrictMonoNat A) {n u1 v1 u2 v2 : Nat}
    (h1 : inFixedRep A n u1 v1)
    (h2 : inFixedRep A n u2 v2)
    (hne : (u1, v1) ≠ (u2, v2)) :
    u1 < v1 ∨ u2 < v2 := by
  rcases h1 with ⟨_, huv1, hsum1⟩
  rcases h2 with ⟨_, huv2, hsum2⟩
  rcases Nat.eq_or_lt_of_le huv1 with heq1 | hlt1
  · rcases Nat.eq_or_lt_of_le huv2 with heq2 | hlt2
    · exfalso
      subst heq1
      subst heq2
      rw [sumIcc_diag] at hsum1 hsum2
      have heq : A u1 = A u2 := hsum1.symm.trans hsum2
      have hueq : u1 = u2 := strictMono_injective hA heq
      subst hueq
      exact hne rfl
    · exact Or.inr hlt2
  · exact Or.inl hlt1

/-! ## Section 3: Erdos Problem #770 Universal `n = 0` & `n ≥ 2` Equivalence Proofs -/

theorem two_pow_ge_four : ∀ {n : Nat}, 2 ≤ n → 4 ≤ 2 ^ n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => Nat.le_refl 4
  | k + 3, _ => by
    have ih : 4 ≤ 2 ^ (k + 2) := two_pow_ge_four (by omega)
    rw [Nat.pow_succ]
    omega

/-- Prefix-gcd witness predicate for `770.lean`, abstracted cleanly with its two exact boundary
    laws (`G 0 m = 0` for `2 ≤ m`, and `G n 2 = 2 ^ n - 1`). -/
structure Erdos770GcdSpec (G : Nat → Nat → Nat) : Prop where
  at_zero : ∀ m : Nat, 2 ≤ m → G 0 m = 0
  at_two : ∀ n : Nat, G n 2 = 2 ^ n - 1

def repoWitness770 (G : Nat → Nat → Nat) (n m : Nat) : Prop :=
  2 < m ∧ G n m = 1

def fixedWitness770 (G : Nat → Nat → Nat) (n m : Nat) : Prop :=
  2 ≤ m ∧ G n m = 1

theorem T14_erdos770_zero_no_witness
    {G : Nat → Nat → Nat} (hG : Erdos770GcdSpec G) (m : Nat) :
    ¬ repoWitness770 G 0 m ∧ ¬ fixedWitness770 G 0 m := by
  constructor
  · rintro ⟨hm, h1⟩
    have h0 : G 0 m = 0 := hG.at_zero m (by omega)
    omega
  · rintro ⟨hm, h1⟩
    have h0 : G 0 m = 0 := hG.at_zero m hm
    omega

theorem T15_erdos770_witness_iff_of_two_le
    {G : Nat → Nat → Nat} (hG : Erdos770GcdSpec G)
    {n : Nat} (hn : 2 ≤ n) (m : Nat) :
    repoWitness770 G n m ↔ fixedWitness770 G n m := by
  unfold repoWitness770 fixedWitness770
  constructor
  · rintro ⟨hm, hg⟩
    exact ⟨Nat.le_of_lt hm, hg⟩
  · rintro ⟨hm, hg⟩
    rcases Nat.eq_or_lt_of_le hm with heq2 | hlt
    · exfalso
      subst heq2
      rw [hG.at_two n] at hg
      have hpow : 4 ≤ 2 ^ n := two_pow_ge_four hn
      omega
    · exact ⟨hlt, hg⟩

theorem T16_erdos770_divergence_at_most_one
    {G : Nat → Nat → Nat} (hG : Erdos770GcdSpec G)
    {n m : Nat} (hdiff : ¬ (repoWitness770 G n m ↔ fixedWitness770 G n m)) :
    n = 1 := by
  match n with
  | 0 =>
    exfalso
    obtain ⟨hnr, hnf⟩ := T14_erdos770_zero_no_witness hG m
    exact hdiff ⟨fun h => False.elim (hnr h), fun h => False.elim (hnf h)⟩
  | 1 => rfl
  | k + 2 =>
    exfalso
    exact hdiff (T15_erdos770_witness_iff_of_two_le hG (by omega) m)

/-! ## Section 4: Concrete Audit Profiles for Commit `3305b5c01d74` (rfl checks) -/

def patch69Commit3305b5c0 : FcFilePatchProfile :=
  { problemNumber := 69
  , category := .researchSolved
  , hasMergedFormalProof := false
  , competingOpenPrCount := 0
  , mutatesSharedDef := false
  , isYesNoEnglishQuestion := true
  , hasQuestionTag := false
  , hasPrimarySolvedCitation := false
  , hasCopyPasteCitationMismatch := false
  , hasSilencedDeadBinder := false }

def patch69Repaired : FcFilePatchProfile :=
  { patch69Commit3305b5c0 with
    hasQuestionTag := true
  , hasPrimarySolvedCitation := true }

def patch358Commit3305b5c0 : FcFilePatchProfile :=
  { problemNumber := 358
  , category := .researchSolved
  , hasMergedFormalProof := true
  , competingOpenPrCount := 1
  , mutatesSharedDef := true
  , isYesNoEnglishQuestion := false
  , hasQuestionTag := false
  , hasPrimarySolvedCitation := true
  , hasCopyPasteCitationMismatch := false
  , hasSilencedDeadBinder := true }

def patch770Commit3305b5c0 : FcFilePatchProfile :=
  { problemNumber := 770
  , category := .researchOpen
  , hasMergedFormalProof := false
  , competingOpenPrCount := 3
  , mutatesSharedDef := true
  , isYesNoEnglishQuestion := false
  , hasQuestionTag := false
  , hasPrimarySolvedCitation := false
  , hasCopyPasteCitationMismatch := true
  , hasSilencedDeadBinder := false }

theorem T17_commit3305b5c0_patch_verdicts :
    evalPatchGate patch69Commit3305b5c0 = false ∧
    evalPatchGate patch358Commit3305b5c0 = false ∧
    evalPatchGate patch770Commit3305b5c0 = false ∧
    evalPatchGate patch69Repaired = true := ⟨rfl, rfl, rfl, rfl⟩

theorem T18_backlog12_blocks_even_repaired_patch69 :
    canSubmitUpstreamPr [patch69Repaired] 12 = false ∧
    canSubmitUpstreamPr [patch69Repaired] 0 = true := ⟨rfl, rfl⟩

end CarbonRefereeAuditFC69_358_770

#print axioms CarbonRefereeAuditFC69_358_770.T01_merged_formal_proof_def_mutation_rejected
#print axioms CarbonRefereeAuditFC69_358_770.T02_competing_open_pr_def_mutation_rejected
#print axioms CarbonRefereeAuditFC69_358_770.T03_yes_no_missing_question_tag_rejected
#print axioms CarbonRefereeAuditFC69_358_770.T04_dead_binder_rejected
#print axioms CarbonRefereeAuditFC69_358_770.T05_open_pr_backlog_blocks_upstream_pr
#print axioms CarbonRefereeAuditFC69_358_770.T06_carbon_request_changes_blocks_quorum
#print axioms CarbonRefereeAuditFC69_358_770.T07_strictMono_ge_id
#print axioms CarbonRefereeAuditFC69_358_770.T08_strictMono_pos_of_pos
#print axioms CarbonRefereeAuditFC69_358_770.T09_erdos358_repo_iff_fixed_of_pos_n
#print axioms CarbonRefereeAuditFC69_358_770.T10_erdos358_fixed_zero_empty_of_pos_seq
#print axioms CarbonRefereeAuditFC69_358_770.T11_erdos358_repo_zero_infinite_family
#print axioms CarbonRefereeAuditFC69_358_770.T12_erdos358_countermodel_degenerate_zero
#print axioms CarbonRefereeAuditFC69_358_770.T13_erdos358_nontrivial_of_two_fixed_unconditional
#print axioms CarbonRefereeAuditFC69_358_770.T14_erdos770_zero_no_witness
#print axioms CarbonRefereeAuditFC69_358_770.T15_erdos770_witness_iff_of_two_le
#print axioms CarbonRefereeAuditFC69_358_770.T16_erdos770_divergence_at_most_one
#print axioms CarbonRefereeAuditFC69_358_770.T17_commit3305b5c0_patch_verdicts
#print axioms CarbonRefereeAuditFC69_358_770.T18_backlog12_blocks_even_repaired_patch69
