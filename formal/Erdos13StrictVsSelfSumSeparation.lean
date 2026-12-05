/-!
# Erdos Problem #13: Classical Strict (a < b < c) vs Self-Sum (b = c allowed) Separation
Pure-Init Lean 4.36.0 (--trust=0, 0 sorry).
Proves universal infinite-family lower bounds and exact structural separation:
1. Universal implication: IsForbiddenTripleFree -> IsStrictForbiddenTripleFree
2. Universal top-interval construction I(N) = [(2N-1)/3 + 1, N] of size N/3 + 1 for all N >= 1
3. Universal self-sum obstruction on I(3m) = [2m, 3m] for all m >= 1 (2m | 3m + 3m)
4. Universal 3-family at N = 3m + 1 for all m >= 2 (C_13^strict(3m+1) >= 3)
5. Universal 6-family at N = 3m + 2 for all m >= 3 (C_13^strict(3m+2) >= 6)
6. Sporadic +2 witness A_17 (size 7) and non-interval witnesses S_29 (size 10), S_32 (size 11),
   plus the exact 14 | (21 + 35) obstruction terminating the sporadic branch at N = 35.
-/

namespace Erdos13StrictSeparation

/-- FormalConjectures / b=c allowed predicate: no a < min(b, c) in S with a | (b + c). -/
def IsForbiddenTripleFree (S : Nat -> Prop) : Prop :=
  forall a b c, S a -> S b -> S c -> a < b -> a < c -> ¬ (a ∣ b + c)

/-- Classical Erdos-Sarkozy (1970) / Bedert (2023) strict predicate: no a < b < c in S with a | (b + c). -/
def IsStrictForbiddenTripleFree (S : Nat -> Prop) : Prop :=
  forall a b c, S a -> S b -> S c -> a < b -> b < c -> ¬ (a ∣ b + c)

/-- 1. Universal implication: b=c allowed implies strictly distinct a < b < c. -/
theorem forbidden_implies_strict (S : Nat -> Prop) (h : IsForbiddenTripleFree S) :
    IsStrictForbiddenTripleFree S := by
  intro a b c ha hb hc hab hbc
  exact h a b c ha hb hc hab (Nat.lt_trans hab hbc)

/-- Helper: if a < b < c <= N and 3 * a >= 2 * N, then ¬ (a | b + c). -/
theorem not_dvd_of_three_mul_ge_two_N {N a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c <= N) (h3 : 3 * a >= 2 * N) : ¬ (a ∣ b + c) := by
  intro ⟨k, hk⟩
  have hsum_gt : 2 * a < b + c := by omega
  have hsum_lt : b + c < 2 * N := by omega
  have hk_ge3 : k >= 3 := by
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | k' + 3 => omega
  have hmul : 3 * a <= a * k := by
    calc 3 * a = a * 3 := Nat.mul_comm 3 a
    _ <= a * k := Nat.mul_le_mul_left a hk_ge3
  omega

/-- Top interval I(N) = {x : (2*N - 1)/3 + 1 <= x <= N}. -/
def TopInterval (N x : Nat) : Prop :=
  (2 * N - 1) / 3 + 1 <= x ∧ x <= N

/-- 2. Universal top-interval theorem: for ALL N >= 1, TopInterval N is strictly forbidden-triple-free. -/
theorem topInterval_strict_free (N : Nat) (hN : N >= 1) :
    IsStrictForbiddenTripleFree (TopInterval N) := by
  intro a b c ha hb hc hab hbc
  have h3 : 3 * a >= 2 * N := by
    have hlo := ha.1
    omega
  exact not_dvd_of_three_mul_ge_two_N hab hbc hc.2 h3

/-- Exact cardinality formula for TopInterval N for ALL N >= 1: N - (2N-1)/3 = N/3 + 1. -/
theorem topInterval_card_formula (N : Nat) (hN : N >= 1) :
    N + 1 - ((2 * N - 1) / 3 + 1) = N / 3 + 1 := by
  omega

/-- 3. Universal self-sum obstruction: for ALL m >= 1, TopInterval (3*m) FAILS b=c allowed. -/
theorem topInterval_3m_not_selfSum_free (m : Nat) (hm : m >= 1) :
    ¬ IsForbiddenTripleFree (TopInterval (3 * m)) := by
  intro h
  have h2m : TopInterval (3 * m) (2 * m) := by
    unfold TopInterval; omega
  have h3m : TopInterval (3 * m) (3 * m) := by
    unfold TopInterval; omega
  have hlt : 2 * m < 3 * m := by omega
  have hdvd : 2 * m ∣ 3 * m + 3 * m := ⟨3, by omega⟩
  exact h (2 * m) (3 * m) (3 * m) h2m h3m h3m hlt hlt hdvd

/-- Window [lo, hi] with skipped predicate. -/
def WindowSkip (lo hi : Nat) (skip : Nat -> Prop) (x : Nat) : Prop :=
  lo <= x ∧ x <= hi ∧ ¬ skip x

/-- Helper for window [2m, 3m+1]: only possible forbidden triple is (2m, 3m-1, 3m+1). -/
theorem window_3m1_unique_triple {m a b c : Nat} (hm : m >= 2)
    (ha : 2 * m <= a) (hb : b <= 3 * m + 1) (hc : c <= 3 * m + 1)
    (hab : a < b) (hbc : b < c) (hdvd : a ∣ b + c) :
    a = 2 * m ∧ b = 3 * m - 1 ∧ c = 3 * m + 1 := by
  rcases hdvd with ⟨k, hk⟩
  have hk_ge3 : k >= 3 := by
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | k' + 3 => omega
  have hk_le3 : k <= 3 := by
    by_cases h4 : k >= 4
    · have : 4 * a <= a * k := by
        calc 4 * a = a * 4 := Nat.mul_comm 4 a
        _ <= a * k := Nat.mul_le_mul_left a h4
      omega
    · omega
  have hk3 : k = 3 := by omega
  subst hk3
  omega

/-- 4. Universal 3-family at N = 3m + 1 (all m >= 2): omitting 2m, 3m+1, or 3m-1. -/
theorem family3m1_W1_strict_free (m : Nat) (hm : m >= 2) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 1) (fun x => x = 2 * m)) := by
  intro a b c ha hb hc hab hbc hdvd
  have h := window_3m1_unique_triple hm ha.1 hb.2.1 hc.2.1 hab hbc hdvd
  exact ha.2.2 h.1

theorem family3m1_W2_strict_free (m : Nat) (hm : m >= 2) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 1) (fun x => x = 3 * m + 1)) := by
  intro a b c ha hb hc hab hbc hdvd
  have h := window_3m1_unique_triple hm ha.1 hb.2.1 hc.2.1 hab hbc hdvd
  exact hc.2.2 h.2.2

theorem family3m1_W3_strict_free (m : Nat) (hm : m >= 2) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 1) (fun x => x = 3 * m - 1)) := by
  intro a b c ha hb hc hab hbc hdvd
  have h := window_3m1_unique_triple hm ha.1 hb.2.1 hc.2.1 hab hbc hdvd
  exact hb.2.2 h.2.1

/-- Helper for window [2m, 3m+2] (m >= 3): ONLY 3 forbidden triples exist:
    (2m, 3m-1, 3m+1), (2m, 3m-2, 3m+2), and (2m+1, 3m+1, 3m+2). -/
theorem window_3m2_three_triples {m a b c : Nat} (hm : m >= 3)
    (ha : 2 * m <= a) (hc : c <= 3 * m + 2)
    (hab : a < b) (hbc : b < c) (hdvd : a ∣ b + c) :
    (a = 2 * m ∧ b = 3 * m - 1 ∧ c = 3 * m + 1) ∨
    (a = 2 * m ∧ b = 3 * m - 2 ∧ c = 3 * m + 2) ∨
    (a = 2 * m + 1 ∧ b = 3 * m + 1 ∧ c = 3 * m + 2) := by
  rcases hdvd with ⟨k, hk⟩
  have hk_ge3 : k >= 3 := by
    match k with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | k' + 3 => omega
  have hk_le3 : k <= 3 := by
    by_cases h4 : k >= 4
    · have : 4 * a <= a * k := by
        calc 4 * a = a * 4 := Nat.mul_comm 4 a
        _ <= a * k := Nat.mul_le_mul_left a h4
      omega
    · omega
  have hk3 : k = 3 := by omega
  subst hk3
  omega

/-- 5. Universal 6-family at N = 3m + 2 (all m >= 3): 6 distinct pairs hitting all 3 triples. -/
theorem family3m2_U1_strict_free (m : Nat) (hm : m >= 3) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 2) (fun x => x = 2 * m ∨ x = 2 * m + 1)) := by
  intro a b c ha hb hc hab hbc hdvd
  rcases window_3m2_three_triples hm ha.1 hc.2.1 hab hbc hdvd with h | h | h
  · exact ha.2.2 (Or.inl h.1)
  · exact ha.2.2 (Or.inl h.1)
  · exact ha.2.2 (Or.inr h.1)

theorem family3m2_U2_strict_free (m : Nat) (hm : m >= 3) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 2) (fun x => x = 2 * m ∨ x = 3 * m + 1)) := by
  intro a b c ha hb hc hab hbc hdvd
  rcases window_3m2_three_triples hm ha.1 hc.2.1 hab hbc hdvd with h | h | h
  · exact ha.2.2 (Or.inl h.1)
  · exact ha.2.2 (Or.inl h.1)
  · exact hb.2.2 (Or.inr h.2.1)

theorem family3m2_U3_strict_free (m : Nat) (hm : m >= 3) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 2) (fun x => x = 2 * m ∨ x = 3 * m + 2)) := by
  intro a b c ha hb hc hab hbc hdvd
  rcases window_3m2_three_triples hm ha.1 hc.2.1 hab hbc hdvd with h | h | h
  · exact ha.2.2 (Or.inl h.1)
  · exact ha.2.2 (Or.inl h.1)
  · exact hc.2.2 (Or.inr h.2.2)

theorem family3m2_U4_strict_free (m : Nat) (hm : m >= 3) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 2) (fun x => x = 3 * m + 1 ∨ x = 3 * m + 2)) := by
  intro a b c ha hb hc hab hbc hdvd
  rcases window_3m2_three_triples hm ha.1 hc.2.1 hab hbc hdvd with h | h | h
  · exact hc.2.2 (Or.inl h.2.2)
  · exact hc.2.2 (Or.inr h.2.2)
  · exact hb.2.2 (Or.inl h.2.1)

theorem family3m2_U5_strict_free (m : Nat) (hm : m >= 3) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 2) (fun x => x = 3 * m - 1 ∨ x = 3 * m + 2)) := by
  intro a b c ha hb hc hab hbc hdvd
  rcases window_3m2_three_triples hm ha.1 hc.2.1 hab hbc hdvd with h | h | h
  · exact hb.2.2 (Or.inl h.2.1)
  · exact hc.2.2 (Or.inr h.2.2)
  · exact hc.2.2 (Or.inr h.2.2)

theorem family3m2_U6_strict_free (m : Nat) (hm : m >= 3) :
    IsStrictForbiddenTripleFree (WindowSkip (2 * m) (3 * m + 2) (fun x => x = 3 * m - 2 ∨ x = 3 * m + 1)) := by
  intro a b c ha hb hc hab hbc hdvd
  rcases window_3m2_three_triples hm ha.1 hc.2.1 hab hbc hdvd with h | h | h
  · exact hc.2.2 (Or.inr h.2.2)
  · exact hb.2.2 (Or.inl h.2.1)
  · exact hb.2.2 (Or.inr h.2.1)

/-- Executable checker for finite witness verification (List Nat). -/
def strictFreeList (xs : List Nat) : Bool :=
  xs.all (fun a =>
    xs.all (fun b =>
      xs.all (fun c =>
        if a < b && b < c then (b + c) % a != 0 else true)))

/-- 6. Sporadic +2 witness A_17 (size 7 > 17/3 + 1 = 6) and N=29, N=32 sporadic witnesses. -/
def A17 : List Nat := [6, 8, 9, 11, 12, 14, 17]
def S29 : List Nat := [9, 12, 14, 17, 18, 20, 21, 23, 26, 29]
def S32 : List Nat := [9, 12, 14, 17, 18, 20, 21, 23, 26, 29, 32]

theorem sporadic_A17_valid : strictFreeList A17 = true ∧ A17.length = 7 := by decide
theorem sporadic_S29_valid : strictFreeList S29 = true ∧ S29.length = 10 := by decide
theorem sporadic_S32_valid : strictFreeList S32 = true ∧ S32.length = 11 := by decide

/-- 7. Exact termination of S32 at N = 35: 14 < 21 < 35 and 14 | (21 + 35) = 56. -/
theorem sporadic_S32_blocked_at_35 : 14 < 21 ∧ 21 < 35 ∧ 14 ∣ (21 + 35) := by
  exact ⟨by omega, by omega, ⟨4, by omega⟩⟩

#print axioms forbidden_implies_strict
#print axioms topInterval_strict_free
#print axioms topInterval_card_formula
#print axioms topInterval_3m_not_selfSum_free
#print axioms family3m1_W1_strict_free
#print axioms family3m1_W2_strict_free
#print axioms family3m1_W3_strict_free
#print axioms family3m2_U1_strict_free
#print axioms family3m2_U2_strict_free
#print axioms family3m2_U3_strict_free
#print axioms family3m2_U4_strict_free
#print axioms family3m2_U5_strict_free
#print axioms family3m2_U6_strict_free
#print axioms sporadic_A17_valid
#print axioms sporadic_S29_valid
#print axioms sporadic_S32_valid
#print axioms sporadic_S32_blocked_at_35

end Erdos13StrictSeparation
