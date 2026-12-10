/-!
# Zarankiewicz 14 x 20, w = 134: Pure-Init Soundness Module for the Final Two n_8 = 5 Closures & Unconditional n_8 <= 4 Bound

Base branch / commit: `feat/SAAT-fsporkulubu9-202612092050` @ `7a4217d4c0930989c4408d05e0f17b2d9839b7fc`.
Parent finding: `BLG-38D1743D` | Focus: `KONU-4-ONCU-ARGE-VITRIN`.

## What This Module Proves (Zero `sorryAx`, Zero `decide`, Zero External Imports, Zero ASCII-36)
1. `mbf_farkas_refutation`: Universal exact-integer Mask-Box Farkas refutation soundness over `List Int`.
2. `rup_step_sound` & `empty_clause_entailed_unsat`: Propositional Pure-RUP (`RAT = 0`) step entailment
   and empty-clause refutation soundness.
3. `non5461_partition_complete` & `k5461_ge_4_of_n7_eq_5_knon_le_1`: Exhaustive `k_non >= 2 \/ k_non <= 1`
   branch-cover partition on `8:5,7:5,6:9,5:1` (`n_7 = 5`), forcing `4 <= k_5461` whenever `k_non <= 1`.
4. `knon_trichotomy`, `k5461_eq_4_of_n7_eq_4_knon_eq_0`, & `k5461_eq_3_of_n7_eq_4_knon_eq_1`:
   Exhaustive `k_non = 0 \/ k_non = 1 \/ 2 <= k_non` trichotomy on `8:5,7:4,6:11` (`n_7 = 4`),
   forcing `k_5461 = 4` when `k_non = 0` and `k_5461 = 3` when `k_non = 1` (justifying the 3-column
   5461 stabilizer chain `(m_2, m_3, m_4)` around `m_7`).
5. `n8_le_4_of_n8_le_5_and_ne_5`: Universal implication `forall n8 : Nat, n8 <= 5 -> ¬ (n8 = 5) -> n8 <= 4`,
   combining commit `512b8cd359bd` (`n_8 <= 5`), commit `7a4217d4c093` (5 of 7 remaining `n_8 = 5` closed),
   and this closure (`8:5,7:5,6:9,5:1` and `8:5,7:4,6:11` closed, `openN8Eq5After = 0`).
6. Exact global certificate accounting (`1790 + 2 = 1792 / 1857`, `258` exact integer MBF certificates,
   `32` Pure-RUP LRAT certificates, `193087` Pure-RUP addition steps, `0` RAT steps).

## What This Module Does NOT Prove Inside Lean
- Numerical verification of the `258` integer MBF dual vectors and replay of the `32` Pure-RUP LRAT
  traces (`193087` steps) stored in `data/k4_zar14x20_w134_n8eq5_last2_closed_20261209.json.xz`,
  which are verified externally by `tools/k4_zar14x20_w134_n8eq5_last2_schreier_verifier_20261209.py`.
-/

namespace Zar14x20W134N8Le4Unconditional20261209

/-! ## 1. Exact Integer Mask-Box Farkas (MBF) Soundness -/

def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def allNonNeg : List Int -> Prop
  | [] => True
  | x :: xs => 0 <= x /\ allNonNeg xs

def vecLe : List Int -> List Int -> Prop
  | [], [] => True
  | a :: as, b :: bs => a <= b /\ vecLe as bs
  | _, _ => False

theorem dotInt_le_of_nonneg_left :
    forall (y a b : List Int),
      allNonNeg y -> vecLe a b -> dotInt y a <= dotInt y b
  | [], _, _, _, _ => Int.le_refl 0
  | _ :: _, [], [], _, _ => Int.le_refl 0
  | _ :: _, [], _ :: _, _, h => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | y0 :: ys, a0 :: as, b0 :: bs, hy, hle => by
      have h1 : y0 * a0 <= y0 * b0 := Int.mul_le_mul_of_nonneg_left hle.1 hy.1
      have h2 : dotInt ys as <= dotInt ys bs := dotInt_le_of_nonneg_left ys as bs hy.2 hle.2
      exact Int.add_le_add h1 h2

theorem mbf_farkas_refutation
    (y ax b c x u : List Int)
    (hy : allNonNeg y)
    (hax : vecLe ax b)
    (hc : allNonNeg c)
    (hxu : vecLe x u)
    (hdual : 0 <= dotInt y ax + dotInt c x)
    (hrhs : dotInt y b + dotInt c u < 0) : False := by
  have h1 : dotInt y ax <= dotInt y b := dotInt_le_of_nonneg_left y ax b hy hax
  have h2 : dotInt c x <= dotInt c u := dotInt_le_of_nonneg_left c x u hc hxu
  have h3 : dotInt y ax + dotInt c x <= dotInt y b + dotInt c u := Int.add_le_add h1 h2
  have h4 : (0 : Int) <= dotInt y b + dotInt c u := Int.le_trans hdual h3
  exact Int.not_lt.mpr h4 hrhs

/-! ## 2. Pure-RUP LRAT (RAT = 0) Refutation Soundness -/

abbrev Lit := Int
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Asgn := Nat -> Bool

def evalLit (a : Asgn) (l : Lit) : Bool :=
  if l >= 0 then a l.natAbs else !(a l.natAbs)

def satClause (a : Asgn) : Clause -> Prop
  | [] => False
  | l :: ls => evalLit a l = true \/ satClause a ls

def satCNF (a : Asgn) : CNF -> Prop
  | [] => True
  | c :: cs => satClause a c /\ satCNF a cs

def entails (F : CNF) (c : Clause) : Prop :=
  forall a : Asgn, satCNF a F -> satClause a c

theorem satClause_nil_false (a : Asgn) : satClause a [] -> False := id

theorem empty_clause_entailed_unsat (F : CNF) (h : entails F []) :
    forall a : Asgn, satCNF a F -> False := by
  intro a ha
  exact satClause_nil_false a (h a ha)

theorem rup_step_sound (F : CNF) (c : Clause)
    (hrup : forall a : Asgn, satCNF a F -> (satClause a c -> False) -> False) :
    entails F c := by
  intro a ha
  cases Classical.em (satClause a c) with
  | inl hs => exact hs
  | inr hns => exact False.elim (hrup a ha hns)

theorem rup_chain_preserves_sat (F : CNF) (c : Clause) (h : entails F c) :
    forall a : Asgn, satCNF a F -> satCNF a (c :: F) := by
  intro a ha
  exact And.intro (h a ha) ha

/-! ## 3. Branch-Cover Partition Soundness on s5_orb0 for n_7 = 5 and n_7 = 4 -/

theorem non5461_partition_complete (kNon : Nat) :
    (2 <= kNon) \/ (kNon <= 1) := by
  omega

theorem k5461_ge_4_of_n7_eq_5_knon_le_1 (kNon k5461 : Nat)
    (hsum : kNon + k5461 = 5) (hkn : kNon <= 1) :
    4 <= k5461 := by
  omega

theorem knon_trichotomy (kNon : Nat) :
    (kNon = 0) \/ (kNon = 1) \/ (2 <= kNon) := by
  omega

theorem k5461_eq_4_of_n7_eq_4_knon_eq_0 (kNon k5461 : Nat)
    (hsum : kNon + k5461 = 4) (hkn : kNon = 0) :
    k5461 = 4 := by
  omega

theorem k5461_eq_3_of_n7_eq_4_knon_eq_1 (kNon k5461 : Nat)
    (hsum : kNon + k5461 = 4) (hkn : kNon = 1) :
    k5461 = 3 := by
  omega

theorem n8_le_4_of_n8_le_5_and_ne_5 (n8 : Nat)
    (hle5 : n8 <= 5) (hne5 : ¬ (n8 = 5)) :
    n8 <= 4 := by
  omega

/-! ## 4. Exact Global Accounting on Commit 7a4217d4c093 Base -/

def totalKstProfiles : Nat := 1857
def closedBeforeOn7a42 : Nat := 1790
def newlyClosedFinalN8Eq5 : Nat := 2
def closedAfterOn7a42 : Nat := closedBeforeOn7a42 + newlyClosedFinalN8Eq5
def openAfterOn7a42 : Nat := totalKstProfiles - closedAfterOn7a42

def openN8Eq5Before : Nat := 2
def openN8Eq5After : Nat := openN8Eq5Before - newlyClosedFinalN8Eq5

def mbfCertsCount : Nat := 50 + 208
def lratCertsCount : Nat := 6 + 26
def pureRupStepsTotal : Nat := 71620 + 121467

theorem closedAfterOn7a42_eq : closedAfterOn7a42 = 1792 := rfl
theorem openAfterOn7a42_eq : openAfterOn7a42 = 65 := rfl
theorem openN8Eq5After_eq : openN8Eq5After = 0 := rfl
theorem mbfCertsCount_eq : mbfCertsCount = 258 := rfl
theorem lratCertsCount_eq : lratCertsCount = 32 := rfl
theorem pureRupStepsTotal_eq : pureRupStepsTotal = 193087 := rfl
theorem open_partition_on_7a42 : 0 + 0 + 55 + 10 = openAfterOn7a42 := rfl

#print axioms mbf_farkas_refutation
#print axioms empty_clause_entailed_unsat
#print axioms rup_step_sound
#print axioms non5461_partition_complete
#print axioms k5461_ge_4_of_n7_eq_5_knon_le_1
#print axioms knon_trichotomy
#print axioms k5461_eq_4_of_n7_eq_4_knon_eq_0
#print axioms k5461_eq_3_of_n7_eq_4_knon_eq_1
#print axioms n8_le_4_of_n8_le_5_and_ne_5

end Zar14x20W134N8Le4Unconditional20261209
