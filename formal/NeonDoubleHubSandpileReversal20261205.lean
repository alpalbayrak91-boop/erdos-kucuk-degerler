/-
  COI=0 Clean-Room Neon Referee Formal Proof (Pure-Init Lean 4, zero imports, zero sorry)
  Double-hub Abelian sandpile reversal:
    2 * tau(BF_n) - tau(BW_n) = n * (S_{n-1} + 1) > 0   for all n >= 1
  where S_n = A001353(n) (S_0 = 0, S_1 = 1, S_{n+2} = 4*S_{n+1} - S_n),
        T_n = A001075(n) (T_0 = 1, T_1 = 2, T_{n+2} = 4*T_{n+1} - T_n),
        tau(BF_n) = n * S_n,
        tau(BW_n) = n * (T_n - 1).
-/

namespace NeonDoubleHubSandpile

def S : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => 4 * S (n + 1) - S n

def T : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => 4 * T (n + 1) - T n

def tauBF (n : Nat) : Nat := n * S n
def tauBW (n : Nat) : Nat := n * (T n - 1)
def revSeq (n : Nat) : Nat := n * (S (n - 1) + 1)

theorem S_mono : ∀ n : Nat, S n ≤ S (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ k ih =>
    have hdef : S (k + 1 + 1) = 4 * S (k + 1) - S k := rfl
    omega

theorem T_mono : ∀ n : Nat, T n ≤ T (n + 1) := by
  intro n
  induction n with
  | zero => decide
  | succ k ih =>
    have hdef : T (k + 1 + 1) = 4 * T (k + 1) - T k := rfl
    omega

theorem T_ge_one : ∀ n : Nat, 1 ≤ T n := by
  intro n
  induction n with
  | zero => decide
  | succ k ih =>
    have h := T_mono k
    omega

theorem two_S_eq_T_add_S_prev_pair :
    ∀ n : Nat,
      (2 * S (n + 1) = T (n + 1) + S n) ∧
      (2 * S (n + 2) = T (n + 2) + S (n + 1)) := by
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨ih1, ?_⟩
    have hS3 : S (k + 1 + 2) = 4 * S (k + 2) - S (k + 1) := rfl
    have hT3 : T (k + 1 + 2) = 4 * T (k + 2) - T (k + 1) := rfl
    have hS2 : S (k + 1 + 1) = 4 * S (k + 1) - S k := rfl
    have hS0 : S k ≤ S (k + 1) := S_mono k
    have hS1 : S (k + 1) ≤ S (k + 2) := S_mono (k + 1)
    have hT1 : T (k + 1) ≤ T (k + 2) := T_mono (k + 1)
    omega

theorem two_S_eq_T_add_S_prev : ∀ n : Nat, 2 * S (n + 1) = T (n + 1) + S n :=
  fun n => (two_S_eq_T_add_S_prev_pair n).1

/-- Universal double-hub reversal identity for all n >= 1 (written as n + 1):
    2 * tau(BF_{n+1}) = tau(BW_{n+1}) + (n + 1) * (S_n + 1). -/
theorem double_hub_reversal_identity :
    ∀ n : Nat, 2 * tauBF (n + 1) = tauBW (n + 1) + revSeq (n + 1) := by
  intro n
  unfold tauBF tauBW revSeq
  have hST : 2 * S (n + 1) = T (n + 1) + S n := two_S_eq_T_add_S_prev n
  have hT1 : 1 ≤ T (n + 1) := T_ge_one (n + 1)
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub]
  have hmul : 2 * ((n + 1) * S (n + 1)) = (n + 1) * (2 * S (n + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (n + 1), Nat.mul_assoc]
  rw [hmul, hST, ← Nat.mul_add]
  congr 1
  omega

/-- Universal strict reversal inequality for all n >= 1: tau(BW_n) < 2 * tau(BF_n). -/
theorem double_hub_strict_reversal :
    ∀ n : Nat, tauBW (n + 1) < 2 * tauBF (n + 1) := by
  intro n
  have hid := double_hub_reversal_identity n
  have hpos : 0 < revSeq (n + 1) := by
    unfold revSeq
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    exact Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos (S n))
  omega

/-- Numerical spot-check via decide for n = 3..11 (claimed OEIS candidate terms). -/
theorem claimed_n3_11_witness :
    [revSeq 3, revSeq 4, revSeq 5, revSeq 6, revSeq 7, revSeq 8, revSeq 9, revSeq 10, revSeq 11] =
    [15, 64, 285, 1260, 5467, 23296, 97785, 405460, 1664487] := by
  decide

#print axioms two_S_eq_T_add_S_prev
#print axioms double_hub_reversal_identity
#print axioms double_hub_strict_reversal
#print axioms claimed_n3_11_witness

end NeonDoubleHubSandpile
