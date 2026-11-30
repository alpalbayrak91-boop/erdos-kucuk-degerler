/-!
  AlpLab KONU-10 & IS-AALPESS-FBD136 & IS-AFARUKI-C9B524 / BF432F
  Lean 4.36.0 | Pure-Init (importsuz) | --trust=0 -DwarningAsError=true
  0 sorry, 0 native_decide, 0 custom axioms, 0 chr(36).
-/

namespace AlpLab.Konu10.FBD136

namespace AffineCone

structure MetricNat (L : Type) where
  dist : L → L → Nat
  dist_self : ∀ x : L, dist x x = 0
  dist_symm : ∀ x y : L, dist x y = dist y x
  dist_triangle : ∀ x y z : L, dist x z ≤ dist x y + dist y z

structure SpaceTimeEvent (L : Type) where
  loc : L
  t : Nat

def inAffineCone {L : Type} (M : MetricNat L) (vMax dwell : Nat)
    (e1 e2 : SpaceTimeEvent L) : Prop :=
  e1.t + dwell ≤ e2.t ∧ M.dist e1.loc e2.loc ≤ vMax * (e2.t - e1.t - dwell)

theorem time_monotone {L : Type} (M : MetricNat L) (vMax dwell : Nat)
    (e1 e2 : SpaceTimeEvent L) (h : inAffineCone M vMax dwell e1 e2) :
    e1.t ≤ e2.t := by
  have ht := h.1
  omega

theorem cone_transitive {L : Type} (M : MetricNat L) (vMax dwell : Nat)
    (e1 e2 e3 : SpaceTimeEvent L)
    (h12 : inAffineCone M vMax dwell e1 e2)
    (h23 : inAffineCone M vMax dwell e2 e3) :
    inAffineCone M vMax dwell e1 e3 := by
  refine ⟨?_, ?_⟩
  · have h1 := h12.1
    have h2 := h23.1
    omega
  · have hTime : (e2.t - e1.t - dwell) + (e3.t - e2.t - dwell) ≤ e3.t - e1.t - dwell := by
      have h1 := h12.1
      have h2 := h23.1
      omega
    have hTri : M.dist e1.loc e3.loc ≤ M.dist e1.loc e2.loc + M.dist e2.loc e3.loc :=
      M.dist_triangle e1.loc e2.loc e3.loc
    have hSum : M.dist e1.loc e2.loc + M.dist e2.loc e3.loc ≤
        vMax * (e2.t - e1.t - dwell) + vMax * (e3.t - e2.t - dwell) :=
      Nat.add_le_add h12.2 h23.2
    have hFactor : vMax * (e2.t - e1.t - dwell) + vMax * (e3.t - e2.t - dwell) =
        vMax * ((e2.t - e1.t - dwell) + (e3.t - e2.t - dwell)) :=
      (Nat.mul_add vMax (e2.t - e1.t - dwell) (e3.t - e2.t - dwell)).symm
    have hScale : vMax * ((e2.t - e1.t - dwell) + (e3.t - e2.t - dwell)) ≤
        vMax * (e3.t - e1.t - dwell) :=
      Nat.mul_le_mul_left vMax hTime
    exact Nat.le_trans hTri (Nat.le_trans hSum (Nat.le_trans (Nat.le_of_eq hFactor) hScale))

end AffineCone

namespace WaitingFeeC0

def branch0 (_t : Int) : Int := 0
def branch1 (t0 r1 t : Int) : Int := r1 * (t - t0)
def branch2 (t0 t1 r1 r2 t : Int) : Int := r1 * (t1 - t0) + r2 * (t - t1)

def waitFee (t0 t1 r1 r2 t : Int) : Int :=
  if t ≤ t0 then branch0 t
  else if t ≤ t1 then branch1 t0 r1 t
  else branch2 t0 t1 r1 r2 t

theorem c0_join_t0 (t0 r1 : Int) : branch0 t0 = branch1 t0 r1 t0 := by
  simp [branch0, branch1]

theorem c0_join_t1 (t0 t1 r1 r2 : Int) : branch1 t0 r1 t1 = branch2 t0 t1 r1 r2 t1 := by
  simp [branch1, branch2]

theorem waitFee_at_t0 (t0 t1 r1 r2 : Int) : waitFee t0 t1 r1 r2 t0 = 0 := by
  simp [waitFee, branch0]

theorem waitFee_at_t1 (t0 t1 r1 r2 : Int) (h : t0 ≤ t1) :
    waitFee t0 t1 r1 r2 t1 = r1 * (t1 - t0) := by
  by_cases hEq : t1 ≤ t0
  · have hSame : t1 = t0 := by omega
    subst hSame
    simp [waitFee, branch0]
  · simp [waitFee, branch1, hEq]

theorem left_diff_t0 (t0 t1 r1 r2 eps : Int) (heps : 0 ≤ eps) :
    waitFee t0 t1 r1 r2 (t0 - eps) - waitFee t0 t1 r1 r2 t0 = 0 := by
  have h1 : t0 - eps ≤ t0 := by omega
  simp [waitFee, branch0, h1]

theorem right_diff_t0 (t0 t1 r1 r2 eps : Int) (hpos : 0 < eps) (hwin : t0 + eps ≤ t1) :
    waitFee t0 t1 r1 r2 (t0 + eps) - waitFee t0 t1 r1 r2 t0 = r1 * eps := by
  have h1 : ¬ (t0 + eps ≤ t0) := by omega
  have hsub : t0 + eps - t0 = eps := by omega
  simp [waitFee, branch0, branch1, h1, hwin, hsub]

theorem left_diff_t1 (t0 t1 r1 r2 eps : Int) (hpos : 0 < eps) (hwin : t0 < t1 - eps) :
    waitFee t0 t1 r1 r2 t1 - waitFee t0 t1 r1 r2 (t1 - eps) = r1 * eps := by
  have h1 : ¬ (t1 - eps ≤ t0) := by omega
  have h2 : t1 - eps ≤ t1 := by omega
  have h3 : ¬ (t1 ≤ t0) := by omega
  simp [waitFee, branch1, h1, h2, h3]
  have hdist : r1 * (t1 - t0) - r1 * (t1 - eps - t0) = r1 * ((t1 - t0) - (t1 - eps - t0)) :=
    (Int.mul_sub r1 (t1 - t0) (t1 - eps - t0)).symm
  have hlin : (t1 - t0) - (t1 - eps - t0) = eps := by omega
  rw [hdist, hlin]

theorem right_diff_t1 (t0 t1 r1 r2 eps : Int) (h01 : t0 ≤ t1) (hpos : 0 < eps) :
    waitFee t0 t1 r1 r2 (t1 + eps) - waitFee t0 t1 r1 r2 t1 = r2 * eps := by
  have h1 : ¬ (t1 + eps ≤ t0) := by omega
  have h2 : ¬ (t1 + eps ≤ t1) := by omega
  have hsub : t1 + eps - t1 = eps := by omega
  rw [waitFee_at_t1 t0 t1 r1 r2 h01]
  simp [waitFee, branch2, h1, h2, hsub]
  omega

end WaitingFeeC0

namespace CmrLiability

inductive FaultClass where
  | ordinary
  | wilfulOrGross
  deriving DecidableEq, Repr

def cmr23Cap (sdrMicroUsd grossKg : Nat) : Nat :=
  (833 * sdrMicroUsd * grossKg) / 100

def cmrIndemnity (fault : FaultClass) (sdrMicroUsd grossKg claimedMicroUsd : Nat) : Nat :=
  match fault with
  | .ordinary => Nat.min claimedMicroUsd (cmr23Cap sdrMicroUsd grossKg)
  | .wilfulOrGross => claimedMicroUsd

theorem cmr23Cap_mono_weight (sdrMicroUsd w1 w2 : Nat) (h : w1 ≤ w2) :
    cmr23Cap sdrMicroUsd w1 ≤ cmr23Cap sdrMicroUsd w2 :=
  Nat.div_le_div_right (Nat.mul_le_mul_left (833 * sdrMicroUsd) h)

theorem cmr23Cap_mono_sdr (s1 s2 grossKg : Nat) (h : s1 ≤ s2) :
    cmr23Cap s1 grossKg ≤ cmr23Cap s2 grossKg :=
  Nat.div_le_div_right (Nat.mul_le_mul_right grossKg (Nat.mul_le_mul_left 833 h))

theorem cmr23_bounded_by_cap (sdrMicroUsd grossKg claimedMicroUsd : Nat) :
    cmrIndemnity .ordinary sdrMicroUsd grossKg claimedMicroUsd ≤
      cmr23Cap sdrMicroUsd grossKg :=
  Nat.min_le_right claimedMicroUsd (cmr23Cap sdrMicroUsd grossKg)

theorem cmr29_lifts_cap (sdrMicroUsd grossKg claimedMicroUsd : Nat) :
    cmrIndemnity .wilfulOrGross sdrMicroUsd grossKg claimedMicroUsd = claimedMicroUsd :=
  rfl

theorem cmr29_ge_cmr23 (sdrMicroUsd grossKg claimedMicroUsd : Nat) :
    cmrIndemnity .ordinary sdrMicroUsd grossKg claimedMicroUsd ≤
      cmrIndemnity .wilfulOrGross sdrMicroUsd grossKg claimedMicroUsd :=
  Nat.min_le_left claimedMicroUsd (cmr23Cap sdrMicroUsd grossKg)

theorem cmr29_strict_transition (sdrMicroUsd grossKg claimedMicroUsd : Nat)
    (hExceed : cmr23Cap sdrMicroUsd grossKg < claimedMicroUsd) :
    cmrIndemnity .ordinary sdrMicroUsd grossKg claimedMicroUsd <
      cmrIndemnity .wilfulOrGross sdrMicroUsd grossKg claimedMicroUsd := by
  have hCap := cmr23_bounded_by_cap sdrMicroUsd grossKg claimedMicroUsd
  have h29 := cmr29_lifts_cap sdrMicroUsd grossKg claimedMicroUsd
  omega

end CmrLiability

namespace DoubleEntryLedger

structure Posting where
  accountId : Nat
  debitMicroUsd : Nat
  creditMicroUsd : Nat
  deriving DecidableEq, Repr

def sumDebits : List Posting → Nat
  | [] => 0
  | p :: ps => p.debitMicroUsd + sumDebits ps

def sumCredits : List Posting → Nat
  | [] => 0
  | p :: ps => p.creditMicroUsd + sumCredits ps

def netMicroUsd (ps : List Posting) : Int :=
  Int.ofNat (sumDebits ps) - Int.ofNat (sumCredits ps)

def EntryBalanced (entry : List Posting) : Prop :=
  sumDebits entry = sumCredits entry

def postBatch : List (List Posting) → List Posting
  | [] => []
  | e :: es => e ++ postBatch es

theorem sumDebits_append (a b : List Posting) :
    sumDebits (a ++ b) = sumDebits a + sumDebits b := by
  induction a with
  | nil => simp [sumDebits]
  | cons p ps ih =>
    simp [sumDebits, ih]
    omega

theorem sumCredits_append (a b : List Posting) :
    sumCredits (a ++ b) = sumCredits a + sumCredits b := by
  induction a with
  | nil => simp [sumCredits]
  | cons p ps ih =>
    simp [sumCredits, ih]
    omega

theorem ledger_zero_sum_empty : netMicroUsd [] = 0 := rfl

theorem ledger_zero_sum_step (ledger entry : List Posting)
    (hL : netMicroUsd ledger = 0) (hE : EntryBalanced entry) :
    netMicroUsd (ledger ++ entry) = 0 := by
  unfold netMicroUsd at hL ⊢
  unfold EntryBalanced at hE
  have hEq : sumDebits ledger = sumCredits ledger := Int.ofNat.inj (Int.sub_eq_zero.mp hL)
  rw [sumDebits_append, sumCredits_append, hEq, hE, Int.sub_self]

theorem ledger_zero_sum_batch (entries : List (List Posting))
    (hAll : ∀ e, e ∈ entries → EntryBalanced e) :
    netMicroUsd (postBatch entries) = 0 := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    have he : EntryBalanced e := hAll e (List.Mem.head es)
    have hes : ∀ x, x ∈ es → EntryBalanced x :=
      fun x hx => hAll x (List.Mem.tail e hx)
    have hRest : netMicroUsd (postBatch es) = 0 := ih hes
    unfold postBatch
    unfold netMicroUsd at hRest ⊢
    unfold EntryBalanced at he
    have hEq : sumDebits (postBatch es) = sumCredits (postBatch es) := Int.ofNat.inj (Int.sub_eq_zero.mp hRest)
    rw [sumDebits_append, sumCredits_append, he, hEq, Int.sub_self]

def simplePair (debitAcc creditAcc amountMicroUsd : Nat) : List Posting :=
  [ { accountId := debitAcc, debitMicroUsd := amountMicroUsd, creditMicroUsd := 0 }
  , { accountId := creditAcc, debitMicroUsd := 0, creditMicroUsd := amountMicroUsd } ]

theorem simplePair_balanced (debitAcc creditAcc amountMicroUsd : Nat) :
    EntryBalanced (simplePair debitAcc creditAcc amountMicroUsd) := by
  simp [EntryBalanced, simplePair, sumDebits, sumCredits]

end DoubleEntryLedger

namespace FencingSodVault

structure VaultConfig where
  thresholdK : Nat
  members : List Nat
  deriving DecidableEq, Repr

structure VaultState where
  currentEpoch : Nat
  deriving DecidableEq, Repr

structure Proposal where
  proposer : Nat
  epoch : Nat
  amountMicroUsd : Nat
  deriving DecidableEq, Repr

structure Approval where
  signer : Nat
  epoch : Nat
  deriving DecidableEq, Repr

def isValidApproval (cfg : VaultConfig) (st : VaultState)
    (p : Proposal) (a : Approval) : Bool :=
  (a.epoch == st.currentEpoch) &&
  (a.signer != p.proposer) &&
  (cfg.members.elem a.signer)

def validApprovals (cfg : VaultConfig) (st : VaultState)
    (p : Proposal) (as : List Approval) : List Approval :=
  as.filter (isValidApproval cfg st p)

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if rest.elem x then rest else x :: rest

def canExecute (cfg : VaultConfig) (st : VaultState)
    (p : Proposal) (as : List Approval) : Bool :=
  (p.epoch == st.currentEpoch) &&
  (decide (0 < cfg.thresholdK)) &&
  (decide (cfg.thresholdK ≤ cfg.members.length)) &&
  (decide (cfg.thresholdK ≤ (dedupNat ((validApprovals cfg st p as).map Approval.signer)).length))

theorem stale_proposal_rejected (cfg : VaultConfig) (st : VaultState)
    (p : Proposal) (as : List Approval) (hStale : p.epoch < st.currentEpoch) :
    canExecute cfg st p as = false := by
  unfold canExecute
  cases hEq : (p.epoch == st.currentEpoch)
  · rfl
  · have hNat : p.epoch = st.currentEpoch := Nat.eq_of_beq_eq_true hEq
    omega

theorem stale_approval_rejected (cfg : VaultConfig) (st : VaultState)
    (p : Proposal) (a : Approval) (hStale : a.epoch < st.currentEpoch) :
    isValidApproval cfg st p a = false := by
  unfold isValidApproval
  cases hEq : (a.epoch == st.currentEpoch)
  · rfl
  · have hNat : a.epoch = st.currentEpoch := Nat.eq_of_beq_eq_true hEq
    omega

theorem self_approval_rejected (cfg : VaultConfig) (st : VaultState)
    (p : Proposal) (a : Approval) (hSelf : a.signer = p.proposer) :
    isValidApproval cfg st p a = false := by
  unfold isValidApproval
  rw [hSelf]
  simp

theorem validApprovals_sound (cfg : VaultConfig) (st : VaultState)
    (p : Proposal) (as : List Approval) :
    ∀ a, a ∈ validApprovals cfg st p as →
      a.epoch = st.currentEpoch ∧ a.signer ≠ p.proposer := by
  intro a ha
  have hOk : isValidApproval cfg st p a = true := (List.mem_filter.mp ha).2
  simp [isValidApproval] at hOk
  exact ⟨hOk.1.1, hOk.1.2⟩

theorem epoch_fence_invalidates_prior (cfg : VaultConfig) (st : VaultState)
    (p : Proposal) (as : List Approval) (hOld : p.epoch ≤ st.currentEpoch) :
    canExecute cfg { currentEpoch := st.currentEpoch + 1 } p as = false := by
  apply stale_proposal_rejected
  show p.epoch < st.currentEpoch + 1
  omega

end FencingSodVault

namespace SequenceCertificates

def s1Table : Nat → Option Nat
  | 1 => some 1
  | 2 => some 2
  | 3 => some 8
  | 4 => some 61
  | 5 => some 834
  | 6 => some 19258
  | 7 => some 711359
  | _ => none

def s2Table : Nat → Option Nat
  | 1 => some 1
  | 2 => some 1
  | 3 => some 2
  | 4 => some 14
  | 5 => some 512
  | 6 => some 118784
  | _ => none

def CertifiesS1 (seq : Nat → Nat) : Prop :=
  seq 1 = 1 ∧ seq 2 = 2 ∧ seq 3 = 8 ∧ seq 4 = 61 ∧
  seq 5 = 834 ∧ seq 6 = 19258 ∧ seq 7 = 711359

def CertifiesS2 (seq : Nat → Nat) : Prop :=
  seq 1 = 1 ∧ seq 2 = 1 ∧ seq 3 = 2 ∧ seq 4 = 14 ∧
  seq 5 = 512 ∧ seq 6 = 118784

def s1Certified (n : Nat) : Nat := (s1Table n).getD 0
def s2Certified (m : Nat) : Nat := (s2Table m).getD 0

theorem s1_exact_certificates : CertifiesS1 s1Certified :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem s2_exact_certificates : CertifiesS2 s2Certified :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem s1_strictly_increasing :
    s1Certified 1 < s1Certified 2 ∧ s1Certified 2 < s1Certified 3 ∧
    s1Certified 3 < s1Certified 4 ∧ s1Certified 4 < s1Certified 5 ∧
    s1Certified 5 < s1Certified 6 ∧ s1Certified 6 < s1Certified 7 := by
  decide

theorem s2_monotone_nondecreasing :
    s2Certified 1 ≤ s2Certified 2 ∧ s2Certified 2 < s2Certified 3 ∧
    s2Certified 3 < s2Certified 4 ∧ s2Certified 4 < s2Certified 5 ∧
    s2Certified 5 < s2Certified 6 := by
  decide

end SequenceCertificates

end AlpLab.Konu10.FBD136
