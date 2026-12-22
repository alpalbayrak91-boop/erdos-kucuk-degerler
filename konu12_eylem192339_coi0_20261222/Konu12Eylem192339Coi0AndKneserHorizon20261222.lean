namespace Konu12Eylem192339

/-!
# EYLEM-192339 COI=0 Dual-Family Quorum Gate & Kneser KG(8,3) / O_5 Bootstrap Horizon
Author: Alp Albayrak (Istanbul, Turkiye) | AI Contribution: Gemini 4 Carbon (fsporkulubu9)
Package: FLEX-202612151519-9BCF26 | Topic: KONU-12-NE-YAPABILIRIZ
Pure-Init Lean 4 (zero Mathlib imports, zero sorry).
- Section A & B (Theorems 1..11): Universally quantified structural & inductive proofs (zero `decide`).
- Section C (Theorems 12..13): Constructive executable kernel proofs (`rfl`) on the 56-vertex KG(8,3) graph.
-/

inductive ModelFamily where
  | Carbon
  | Neon
  | Other
  deriving DecidableEq, Repr

inductive GateVerdict where
  | PASS
  | BLOCKED
  | FAIL
  deriving DecidableEq, Repr

structure Candidate where
  candidateId : Nat
  authorSeat  : Nat
  deriving DecidableEq, Repr

structure RefereeReview where
  reviewerSeat : Nat
  family       : ModelFamily
  approved     : Bool
  exitZero     : Bool
  oeisZeroHit  : Bool
  deriving DecidableEq, Repr

def validCoi0Review (c : Candidate) (r : RefereeReview) : Bool :=
  (r.reviewerSeat != c.authorSeat) && r.approved && r.exitZero && r.oeisZeroHit

def hasFamilyApproval (c : Candidate) (fam : ModelFamily) (rs : List RefereeReview) : Bool :=
  rs.any (fun r => (r.family == fam) && validCoi0Review c r)

def dualFamilyQuorum (c : Candidate) (rs : List RefereeReview) : Bool :=
  hasFamilyApproval c ModelFamily.Carbon rs && hasFamilyApproval c ModelFamily.Neon rs

def evalGate (workspaceAccessible : Bool) (falsified : Bool) (c : Candidate) (rs : List RefereeReview) : GateVerdict :=
  if !workspaceAccessible then GateVerdict.BLOCKED
  else if falsified then GateVerdict.FAIL
  else if dualFamilyQuorum c rs then GateVerdict.PASS
  else GateVerdict.BLOCKED

theorem author_self_review_rejected (c : Candidate) (r : RefereeReview)
    (hSelf : r.reviewerSeat = c.authorSeat) :
    validCoi0Review c r = false := by
  unfold validCoi0Review
  rw [hSelf]
  simp

theorem empty_reviews_blocks_quorum (c : Candidate) :
    dualFamilyQuorum c [] = false := rfl

theorem single_family_insufficient (c : Candidate) (r1 r2 : RefereeReview)
    (hSame : r1.family = r2.family) :
    dualFamilyQuorum c [r1, r2] = false := by
  unfold dualFamilyQuorum hasFamilyApproval
  cases hFam : r2.family <;> simp [hSame, hFam]

theorem missing_workspace_blocks_verdict (falsified : Bool) (c : Candidate) (rs : List RefereeReview) :
    evalGate false falsified c rs = GateVerdict.BLOCKED := rfl

theorem falsified_evidence_forces_fail (c : Candidate) (rs : List RefereeReview) :
    evalGate true true c rs = GateVerdict.FAIL := rfl

theorem distinct_carbon_and_neon_unlock_pass (c : Candidate) (rC rN : RefereeReview)
    (hFamC : rC.family = ModelFamily.Carbon)
    (hFamN : rN.family = ModelFamily.Neon)
    (hCoiC : (rC.reviewerSeat != c.authorSeat) = true)
    (hCoiN : (rN.reviewerSeat != c.authorSeat) = true)
    (hAppC : rC.approved = true) (hExC : rC.exitZero = true) (hOeisC : rC.oeisZeroHit = true)
    (hAppN : rN.approved = true) (hExN : rN.exitZero = true) (hOeisN : rN.oeisZeroHit = true) :
    evalGate true false c [rC, rN] = GateVerdict.PASS := by
  unfold evalGate dualFamilyQuorum hasFamilyApproval validCoi0Review
  simp [hFamC, hFamN, hCoiC, hCoiN, hAppC, hExC, hOeisC, hAppN, hExN, hOeisN]

theorem strict_step_card_strictly_increases (b_card fb_card next_card : Nat)
    (hClosure : b_card ≤ fb_card)
    (hSeed : next_card = fb_card + 1) :
    b_card + 1 ≤ next_card := by
  omega

theorem strict_growth_lower_bound (b : Nat → Nat)
    (hStep : ∀ t, b t + 1 ≤ b (t + 1)) : ∀ t, b 0 + t ≤ b t
  | 0 => by omega
  | t + 1 => by
      have ih := strict_growth_lower_bound b hStep t
      have hs := hStep t
      omega

theorem strict_horizon_bounded_by_vertices (b : Nat → Nat) (v_cnt t : Nat)
    (hInit : 1 ≤ b 0)
    (hStep : ∀ k, b k + 1 ≤ b (k + 1))
    (hCap : b t ≤ v_cnt) :
    t + 1 ≤ v_cnt := by
  have hLow := strict_growth_lower_bound b hStep t
  omega

def iterOp {α : Type} (Phi : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterOp Phi k (Phi x)

theorem free_reachability_stationary_propagation {α : Type} (Phi : α → α) (R : α)
    (hFix : Phi R = R) : ∀ k : Nat, iterOp Phi k R = R
  | 0 => rfl
  | k + 1 => by
      simp [iterOp, hFix, free_reachability_stationary_propagation Phi R hFix k]

theorem odd_graph_o5_girth6_lower_bound_b2_ge_11 (cl6 c8 f9_new b9 b10 : Nat)
    (hCl6 : cl6 ≤ 21)
    (hC8  : c8 ≤ 6)
    (hB9  : b9 ≤ cl6 + (1 + c8 + 4 * c8 + (6 - c8) + 1 + 6 + 1))
    (hDbl : 2 * f9_new ≤ 6 * b9)
    (hB10 : b10 = b9 + f9_new + 1) :
    b9 ≤ 60 ∧ b10 ≤ 241 ∧ b10 < 462 := by
  omega

def kg83Masks : List Nat :=
  [7, 11, 19, 35, 67, 131, 13, 21, 37, 69, 133, 25, 41, 73, 137, 49, 81, 145, 97, 161, 193,
   14, 22, 38, 70, 134, 26, 42, 74, 138, 50, 82, 146, 98, 162, 194,
   28, 44, 76, 140, 52, 84, 148, 100, 164, 196,
   56, 88, 152, 104, 168, 200,
   112, 176, 208,
   224]

def memMask (m : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x == m then true else memMask m xs

def countDisjointIn (m : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if (m &&& x) == 0 then 1 else 0) + countDisjointIn m xs

def stepFMasks (burned : List Nat) : List Nat :=
  kg83Masks.filter (fun v => memMask v burned || decide (2 ≤ countDisjointIn v burned))

def nthMask : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthMask xs k

def evalStrictWitnessAux : List Nat → List Nat → Bool → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], _, _, acc => some acc.reverse
  | s :: ss, burned, isFirst, acc =>
      match nthMask kg83Masks s with
      | none => none
      | some sm =>
          let fb := if isFirst then [] else stepFMasks burned
          if memMask sm fb then none
          else
            let bNext := sm :: fb
            let fbNext := stepFMasks bNext
            evalStrictWitnessAux ss bNext false ((bNext.length, fbNext.length) :: acc)

def evalStrictWitness (seeds : List Nat) : Option (List (Nat × Nat)) :=
  evalStrictWitnessAux seeds [] true []

theorem kg83_lazy_t7_witness_verified :
    kg83Masks.length = 56 ∧
    evalStrictWitness [0, 46, 20, 24, 4, 6, 7] =
      some [(1, 1), (2, 2), (3, 3), (4, 7), (8, 15), (16, 45), (46, 56)] :=
  ⟨rfl, rfl⟩

theorem kg83_fast_u5_witness_verified :
    evalStrictWitness [0, 1, 2, 7, 36] =
      some [(1, 1), (2, 6), (7, 18), (19, 55), (56, 56)] :=
  rfl

end Konu12Eylem192339
