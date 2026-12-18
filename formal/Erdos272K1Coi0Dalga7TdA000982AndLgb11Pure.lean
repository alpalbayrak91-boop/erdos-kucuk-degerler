/-
  AlpLab Formalization : Erdos272K1Coi0Dalga7TdA000982AndLgb11Pure.lean
  Package              : FLEX-202612130947-140C7C
  Topic                : KONU-E272-K1-E-G3 (Erdos Problem 272 — Step E / K1 Dalga 6-7 COI=0 Audit)
  Account / Model      : mahmutmaho3169 (ultra-6, Gemini Carbon, COI=0 Referee against ultra-3)
  Date                 : 2026-12-18
  Cost                 : 0.0000 USD (zero ASCII-36 bytes)
  Toolchain            : Pure-Init Lean 4.36.0 / 4.37.0-rc1 (--trust=0 -DwarningAsError=true)

  HONEST FORMALIZATION SCOPE (WHAT IS PROVED vs. WHAT IS NOT CLAIMED HERE):
  1. PROVED IN THIS ZERO-IMPORT PURE-INIT KERNEL MODULE (0 sorry, 0 decide, 0 Classical.choice):
     (A) Exact OEIS A000982(n - 2) Closed Form for Teorem TD Jump Sequence h_td(n):
         - Constructive parity proof for ALL n : Nat that Dalga 7's two-sided jump sequence
           hTd n = n * (n - 1) / 2 - n / 2 - (n - 2)
           equals oeisA000982 (n - 2) = ((n - 2) * (n - 2) + 1) / 2 = ceiling((n - 2)^2 / 2),
           together with its exact two-step difference law hTd (k + 4) = hTd (k + 2) + 2 * (k + 2) - 2
           and initial values [0, 0, 0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50] on n = 0..12 by rfl.
     (B) Diophantine Classification & Exact Sharpness of the m = 11 (L-GB) r = 2 Phase Transition:
         - Characterization of c = 0 3-term arithmetic progressions on positive integers
           (v = 2 * u for u <= v), inclusion-exclusion universal lower bound
           ((m - 1) - g1) + ((m - 1) - g2) - overlap >= 2 * m - 7 for ALL m = k + 4 >= 4 whenever
           g1 <= 2, g2 <= 2, overlap <= 1, and exact equality condition g1 = 2, g2 = 2, overlap = 1.
         - Universal Diophantine uniqueness theorem: for positive integers 1 <= q1 < q2 with
           q2 != 2 * q1 (encoding two distinct even core hits x1 = 2*d*q1, x2 = 2*d*q2 with
           non-AP triple {0, x1, x2} and all four c-good neighbors d*q1, 4*d*q1, d*q2, 4*d*q2
           inside a positive step-d progression of length m), the index span satisfies
           10 <= 4 * q2 - q1, with equality 4 * q2 - q1 = 10 IF AND ONLY IF q1 = 2 and q2 = 3.
           This explains why m <= 10 enforces 2 * m - 6 while m = 11 drops sharply to 2 * m - 7.
         - Exact rfl kernel evaluation confirming countCoreHitBadZeroPairs [2..12] 4 6 = 15
           and [11..16] -> [15, 17, 19, 21, 23, 25] = 2 * m - 7.
     (C) Universal Quadratic Deficit m^2 Refutation & On-Line Repair Law for Dalga 7 Theorem #27:
         - Constructive proof for ALL m >= 1 that the step-4 grid family BCube(m) arithmetic
           invariants (|B| = (m + 1)^2, |Y| = 2 * m, |ntp| = m * (2 * m - 1), Psi = m * (m - 1),
           hTd 2 = 0) satisfy |ntp| = (Psi + hTd 2) + m^2, refuting the global off-line hypothesis
           |ntp| <= Psi + hTd(M) with unbounded quadratic excess m^2, while the repaired on-line
           budget badInterNtp <= Psi + hTd(M) transfers lower bound hTd(M) + 1 <= out + free + badInterNtp
           directly into 1 <= Psi + out + free (i.e. Psi_plus >= 0).
  2. HONEST BOUNDARY (WHAT IS NOT CLAIMED IN THIS PURE-INIT FILE):
     - Full Mathlib Finset (Finset Int) set-theoretic canonical bridge theorems between
       Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean and Erdos272_E_TeoremN.lean live in
       e272/lean/Erdos272_K1_COI0_Dalga7_TeoremN_Kopru_Ve_SinirKeskinligi_Ultra6_20261218.lean.
     - Candidate Lemma I-2 (existence of a canonical single-line probe on arbitrary |B| >= 4
       outside verified regimes) and the unstarred Erdos 272 conjecture remain open.
-/
-- SCOPE_END

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace Erdos272K1Coi0Dalga7Pure

def hTd (n : Nat) : Nat :=
  n * (n - 1) / 2 - n / 2 - (n - 2)

def oeisA000982 (k : Nat) : Nat :=
  (k * k + 1) / 2

private theorem le_of_add_right_cancel {a b c : Nat} (h : a + c <= b + c) : a <= b := by
  induction c with
  | zero => exact h
  | succ c ih =>
    apply ih
    exact Nat.le_of_succ_le_succ h

private theorem not_add_succ_le_self (a b : Nat) : ¬ (a + (b + 1) <= a) := by
  induction a with
  | zero =>
    intro h
    cases h
  | succ a ih =>
    intro h
    rw [Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem ne_add_succ_self (a c : Nat) : a + (c + 1) ≠ a := by
  intro h
  have h0 : c + 1 = 0 := Nat.add_left_cancel (h.trans (Nat.add_zero a).symm)
  cases h0

private theorem nat_parity_mul2 (k : Nat) : ∃ q : Nat, k = q * 2 ∨ k = q * 2 + 1 := by
  induction k with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
    rcases ih with ⟨q, hm | hm⟩
    · exact ⟨q, Or.inr (congrArg (· + 1) hm)⟩
    · refine ⟨q + 1, Or.inl ?_⟩
      rw [hm, Nat.add_mul, Nat.one_mul]

private theorem mul2_sq (q : Nat) : (q * 2) * (q * 2) = ((q * q) * 2) * 2 := by
  rw [Nat.mul_assoc q 2 (q * 2), ← Nat.mul_assoc 2 q 2, Nat.mul_comm 2 q,
      Nat.mul_assoc q 2 2, ← Nat.mul_assoc q q (2 * 2), Nat.mul_assoc (q * q) 2 2]

private theorem two_mul_eq (x : Nat) : 2 * x = x + x := by
  change (1 + 1) * x = x + x
  rw [Nat.add_mul, Nat.one_mul]

private theorem mul_two_eq (x : Nat) : x * 2 = x + x := by
  rw [Nat.mul_comm, two_mul_eq]

private theorem poly_even_hTd (q : Nat) :
    (q + 1) * (q * 2 + 1) = (q * q) * 2 + q * 2 + (q + 1) := by
  calc (q + 1) * (q * 2 + 1)
      = (q + 1) * (q * 2) + (q + 1) * 1 := Nat.mul_add _ _ _
    _ = (q * (q * 2) + 1 * (q * 2)) + (q + 1) := by rw [Nat.add_mul, Nat.mul_one]
    _ = ((q * q) * 2 + q * 2) + (q + 1) := by rw [← Nat.mul_assoc q q 2, Nat.one_mul]

private theorem poly_odd_hTd (q : Nat) :
    ((q + 1) * 2 + 1) * (q + 1) = ((q * q) * 2 + q * 2 + 1) + (q * 2 + 1) + (q + 1) := by
  have hq1 : (q + 1) * 2 + 1 = (q * 2 + 1) + 2 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc (q * 2) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc]
  have hqq : (q * 2) * q = (q * q) * 2 := by
    rw [Nat.mul_assoc q 2 q, Nat.mul_comm 2 q, ← Nat.mul_assoc q q 2]
  calc ((q + 1) * 2 + 1) * (q + 1)
      = ((q * 2 + 1) + 2) * (q + 1) := by rw [hq1]
    _ = (q * 2 + 1) * (q + 1) + 2 * (q + 1) := Nat.add_mul _ _ _
    _ = ((q * 2 + 1) * q + (q * 2 + 1) * 1) + ((q + 1) + (q + 1)) := by
        rw [Nat.mul_add (q * 2 + 1) q 1, two_mul_eq (q + 1)]
    _ = (((q * q) * 2 + q) + (q * 2 + 1)) + ((q + 1) + (q + 1)) := by
        rw [Nat.add_mul (q * 2) 1 q, hqq, Nat.one_mul, Nat.mul_one]
    _ = ((q * q) * 2 + q * 2 + 1) + (q + q + 1) + (q + 1) := by
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = ((q * q) * 2 + q * 2 + 1) + (q * 2 + 1) + (q + 1) := by
        rw [← mul_two_eq q]

theorem hTd_even_shift (q : Nat) : hTd (q * 2 + 2) = (q * q) * 2 := by
  unfold hTd
  have hn2 : (q * 2 + 2) - 2 = q * 2 := Nat.add_sub_cancel (q * 2) 2
  have hn1 : (q * 2 + 2) - 1 = q * 2 + 1 := Nat.add_sub_cancel (q * 2 + 1) 1
  have hfac : q * 2 + 2 = (q + 1) * 2 := by rw [Nat.add_mul, Nat.one_mul]
  have hmul : (q * 2 + 2) * ((q * 2 + 2) - 1) = ((q + 1) * (q * 2 + 1)) * 2 := by
    rw [hn1, hfac, Nat.mul_assoc (q + 1) 2 (q * 2 + 1),
        Nat.mul_comm 2 (q * 2 + 1), ← Nat.mul_assoc]
  rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos 1), hn2, hfac,
      Nat.mul_div_cancel _ (Nat.succ_pos 1), poly_even_hTd,
      Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem hTd_odd_shift (q : Nat) : hTd (q * 2 + 3) = (q * q) * 2 + q * 2 + 1 := by
  unfold hTd
  have hn2 : (q * 2 + 3) - 2 = q * 2 + 1 := Nat.add_sub_cancel (q * 2 + 1) 2
  have hfac_r : q * 2 + 3 = (q + 1) * 2 + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc (q * 2) 2 1]
  have hfac : q * 2 + 3 = 1 + (q + 1) * 2 := by
    rw [hfac_r, Nat.add_comm]
  have hn1 : (q * 2 + 3) - 1 = (q + 1) * 2 := by
    rw [hfac_r, Nat.add_sub_cancel]
  have hmul : (q * 2 + 3) * ((q * 2 + 3) - 1) = (((q + 1) * 2 + 1) * (q + 1)) * 2 := by
    rw [hn1, hfac_r, ← Nat.mul_assoc]
  have hdiv2 : (q * 2 + 3) / 2 = q + 1 := by
    rw [hfac, Nat.add_mul_div_right 1 (q + 1) (Nat.succ_pos 1)]
    have h12 : 1 / 2 = 0 := rfl
    change 1 / 2 + (q + 1) = q + 1
    rw [h12, Nat.zero_add]
  rw [hmul, Nat.mul_div_cancel _ (Nat.succ_pos 1), hdiv2, hn2, poly_odd_hTd,
      Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem oeisA000982_even (q : Nat) : oeisA000982 (q * 2) = (q * q) * 2 := by
  unfold oeisA000982
  have hsq : (q * 2) * (q * 2) + 1 = 1 + ((q * q) * 2) * 2 := by
    rw [mul2_sq, Nat.add_comm]
  rw [hsq, Nat.add_mul_div_right 1 ((q * q) * 2) (Nat.succ_pos 1)]
  have h12 : 1 / 2 = 0 := rfl
  change 1 / 2 + (q * q) * 2 = (q * q) * 2
  rw [h12, Nat.zero_add]

theorem oeisA000982_odd (q : Nat) : oeisA000982 (q * 2 + 1) = (q * q) * 2 + q * 2 + 1 := by
  unfold oeisA000982
  have hsq : (q * 2 + 1) * (q * 2 + 1) + 1 = ((q * q) * 2 + q * 2 + 1) * 2 := by
    calc (q * 2 + 1) * (q * 2 + 1) + 1
        = ((q * 2 + 1) * (q * 2) + (q * 2 + 1) * 1) + 1 := by rw [Nat.mul_add]
      _ = (((q * 2) * (q * 2) + 1 * (q * 2)) + (q * 2 + 1)) + 1 := by
          rw [Nat.add_mul, Nat.mul_one]
      _ = (((q * q) * 2) * 2 + (q * 2 + q * 2) + 2) := by
          rw [mul2_sq, Nat.one_mul]
          change (((q * q) * 2) * 2 + q * 2 + (q * 2 + 1)) + 1 =
            ((q * q) * 2) * 2 + (q * 2 + q * 2) + 2
          rw [← Nat.add_assoc (((q * q) * 2) * 2 + q * 2) (q * 2) 1,
              Nat.add_assoc (((q * q) * 2) * 2 + q * 2 + q * 2) 1 1,
              Nat.add_assoc (((q * q) * 2) * 2) (q * 2) (q * 2)]
      _ = ((q * q) * 2 + q * 2 + 1) * 2 := by
          have h12 : (2 : Nat) = 1 * 2 := rfl
          rw [← mul_two_eq (q * 2), h12,
              ← Nat.add_mul ((q * q) * 2) (q * 2) 2,
              ← Nat.add_mul ((q * q) * 2 + q * 2) 1 2]
  rw [hsq, Nat.mul_div_cancel _ (Nat.succ_pos 1)]

theorem thm01_hTd_eq_oeisA000982_shift_two (n : Nat) :
    hTd n = oeisA000982 (n - 2) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    rw [Nat.add_sub_cancel k 2]
    rcases nat_parity_mul2 k with ⟨q, hk | hk⟩
    · subst hk
      rw [hTd_even_shift, oeisA000982_even]
    · subst hk
      change hTd (q * 2 + 3) = oeisA000982 (q * 2 + 1)
      rw [hTd_odd_shift, oeisA000982_odd]

theorem thm02_hTd_two_step_recurrence (k : Nat) :
    hTd (k + 4) = hTd (k + 2) + 2 * (k + 2) - 2 := by
  rcases nat_parity_mul2 k with ⟨q, hk | hk⟩
  · subst hk
    have hlhs : q * 2 + 4 = (q + 1) * 2 + 2 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hlhs, hTd_even_shift (q + 1), hTd_even_shift q]
    have hq1 : ((q + 1) * (q + 1)) * 2 = (q * q) * 2 + (q * 2 + q * 2 + 2) := by
      calc ((q + 1) * (q + 1)) * 2
          = ((q + 1) * q + (q + 1) * 1) * 2 := by rw [Nat.mul_add (q + 1) q 1]
        _ = ((q * q + 1 * q) + (q + 1)) * 2 := by rw [Nat.add_mul q 1 q, Nat.mul_one (q + 1)]
        _ = ((q * q + q) + (q + 1)) * 2 := by rw [Nat.one_mul]
        _ = (q * q + q) * 2 + (q + 1) * 2 := Nat.add_mul _ _ _
        _ = ((q * q) * 2 + q * 2) + (q * 2 + 1 * 2) := by rw [Nat.add_mul, Nat.add_mul]
        _ = (q * q) * 2 + (q * 2 + q * 2 + 2) := by
            rw [Nat.one_mul]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    have hrhs : (q * q) * 2 + 2 * (q * 2 + 2) =
        ((q * q) * 2 + (q * 2 + q * 2 + 2)) + 2 := by
      rw [two_mul_eq (q * 2 + 2)]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hq1, hrhs, Nat.add_sub_cancel]
  · subst hk
    have hlhs : q * 2 + 1 + 4 = (q + 1) * 2 + 3 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc (q * 2) 2 3]
    change hTd (q * 2 + 1 + 4) = hTd (q * 2 + 3) + 2 * (q * 2 + 3) - 2
    rw [hlhs, hTd_odd_shift (q + 1), hTd_odd_shift q]
    have hq1 : ((q + 1) * (q + 1)) * 2 + (q + 1) * 2 + 1 =
        ((q * q) * 2 + q * 2 + 1) + (q * 2 + q * 2 + 4) := by
      calc ((q + 1) * (q + 1)) * 2 + (q + 1) * 2 + 1
          = ((q + 1) * q + (q + 1) * 1) * 2 + (q * 2 + 1 * 2) + 1 := by
              rw [Nat.mul_add (q + 1) q 1, Nat.add_mul q 1 2]
        _ = ((q * q + q) + (q + 1)) * 2 + (q * 2 + 2) + 1 := by
              rw [Nat.add_mul q 1 q, Nat.one_mul q, Nat.mul_one (q + 1), Nat.one_mul 2]
        _ = ((q * q) * 2 + q * 2 + (q * 2 + 2)) + (q * 2 + 2) + 1 := by
              rw [Nat.add_mul (q * q + q) (q + 1) 2, Nat.add_mul (q * q) q 2,
                  Nat.add_mul q 1 2, Nat.one_mul 2]
        _ = ((q * q) * 2 + q * 2 + 1) + (q * 2 + q * 2 + (2 + 2)) := by
              simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ = ((q * q) * 2 + q * 2 + 1) + (q * 2 + q * 2 + 4) := rfl
    have hrhs : ((q * q) * 2 + q * 2 + 1) + 2 * (q * 2 + 3) =
        (((q * q) * 2 + q * 2 + 1) + (q * 2 + q * 2 + 4)) + 2 := by
      rw [two_mul_eq (q * 2 + 3)]
      have h33 : (q * 2 + 3) + (q * 2 + 3) = (q * 2 + q * 2 + 4) + 2 := by
        have hc : 3 + 3 = 4 + 2 := rfl
        calc (q * 2 + 3) + (q * 2 + 3)
            = q * 2 + (q * 2 + (3 + 3)) := by simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          _ = (q * 2 + q * 2 + 4) + 2 := by rw [hc]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [h33]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hq1, hrhs, Nat.add_sub_cancel]

theorem thm03_hTd_first_thirteen_values :
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map hTd =
      [0, 0, 0, 1, 2, 5, 8, 13, 18, 25, 32, 41, 50] :=
  rfl

theorem thm04_good_zero_ordered_iff_ap {u v : Nat} (huv : u <= v) :
    (u - 0 = v - u) ↔ v = 2 * u := by
  rw [Nat.sub_zero, two_mul_eq]
  constructor
  · intro h
    have hv : v - u + u = v := Nat.sub_add_cancel huv
    rw [← h] at hv
    exact hv.symm
  · intro hv
    rw [hv, Nat.add_sub_cancel]

private theorem add_pair_offset (k a b : Nat) :
    (k + a) + (k + b) = (k + k) + (a + b) := by
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem thm05_lgb_r2_inclusion_exclusion_lower_bound
    {k g1 g2 overlap : Nat}
    (hg1 : g1 <= 2) (hg2 : g2 <= 2) (hov : overlap <= 1) :
    let m := k + 4
    2 * m - 7 <= ((m - 1) - g1) + ((m - 1) - g2) - overlap ∧
    (((m - 1) - g1) + ((m - 1) - g2) - overlap = 2 * m - 7 ↔
      (g1 = 2 ∧ g2 = 2 ∧ overlap = 1)) := by
  dsimp only
  have h2m7 : 2 * (k + 4) - 7 = (k + k + 1) := by
    rw [two_mul_eq (k + 4), add_pair_offset k 4 4]
    change (k + k) + (1 + 7) - 7 = k + k + 1
    rw [← Nat.add_assoc (k + k) 1 7, Nat.add_sub_cancel]
  have hm1 : (k + 4) - 1 = k + 3 := Nat.add_sub_cancel (k + 3) 1
  rw [h2m7, hm1]
  have hsub0 : k + 3 - 0 = k + 3 := rfl
  have hsub1 : k + 3 - 1 = k + 2 := Nat.add_sub_cancel (k + 2) 1
  have hsub2 : k + 3 - 2 = k + 1 := Nat.add_sub_cancel (k + 1) 2
  match g1 with
  | 0 =>
    rw [hsub0]
    match g2 with
    | 0 =>
      rw [hsub0, add_pair_offset k 3 3]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 5 ∧ ((k + k + 1) + 5 = k + k + 1 ↔ 0 = 2 ∧ 0 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 4 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (3 + 3) - 1 = (k + k + 1) + 4 := by
          change ((k + k + 1) + 4) + 1 - 1 = (k + k + 1) + 4
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 3 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | 1 =>
      rw [hsub1, add_pair_offset k 3 2]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 4 ∧ ((k + k + 1) + 4 = k + k + 1 ↔ 0 = 2 ∧ 1 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 3 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (3 + 2) - 1 = (k + k + 1) + 3 := by
          change ((k + k + 1) + 3) + 1 - 1 = (k + k + 1) + 3
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 2 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | 2 =>
      rw [hsub2, add_pair_offset k 3 1]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 3 ∧ ((k + k + 1) + 3 = k + k + 1 ↔ 0 = 2 ∧ 2 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 2 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (3 + 1) - 1 = (k + k + 1) + 2 := by
          change ((k + k + 1) + 2) + 1 - 1 = (k + k + 1) + 2
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 1 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | _ + 3 => cases Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hg2)
  | 1 =>
    rw [hsub1]
    match g2 with
    | 0 =>
      rw [hsub0, add_pair_offset k 2 3]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 4 ∧ ((k + k + 1) + 4 = k + k + 1 ↔ 1 = 2 ∧ 0 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 3 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (2 + 3) - 1 = (k + k + 1) + 3 := by
          change ((k + k + 1) + 3) + 1 - 1 = (k + k + 1) + 3
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 2 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | 1 =>
      rw [hsub1, add_pair_offset k 2 2]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 3 ∧ ((k + k + 1) + 3 = k + k + 1 ↔ 1 = 2 ∧ 1 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 2 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (2 + 2) - 1 = (k + k + 1) + 2 := by
          change ((k + k + 1) + 2) + 1 - 1 = (k + k + 1) + 2
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 1 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | 2 =>
      rw [hsub2, add_pair_offset k 2 1]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 2 ∧ ((k + k + 1) + 2 = k + k + 1 ↔ 1 = 2 ∧ 2 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 1 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (2 + 1) - 1 = (k + k + 1) + 1 := by
          change ((k + k + 1) + 1) + 1 - 1 = (k + k + 1) + 1
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 0 h), fun ⟨h, _, _⟩ => by cases h⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | _ + 3 => cases Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hg2)
  | 2 =>
    rw [hsub2]
    match g2 with
    | 0 =>
      rw [hsub0, add_pair_offset k 1 3]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 3 ∧ ((k + k + 1) + 3 = k + k + 1 ↔ 2 = 2 ∧ 0 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 2 h), fun ⟨_, h, _⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (1 + 3) - 1 = (k + k + 1) + 2 := by
          change ((k + k + 1) + 2) + 1 - 1 = (k + k + 1) + 2
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 1 h), fun ⟨_, h, _⟩ => by cases h⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | 1 =>
      rw [hsub1, add_pair_offset k 1 2]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 2 ∧ ((k + k + 1) + 2 = k + k + 1 ↔ 2 = 2 ∧ 1 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 1 h), fun ⟨_, h, _⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (1 + 2) - 1 = (k + k + 1) + 1 := by
          change ((k + k + 1) + 1) + 1 - 1 = (k + k + 1) + 1
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 0 h), fun ⟨_, h, _⟩ => by cases h⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | 2 =>
      rw [hsub2, add_pair_offset k 1 1]
      match overlap with
      | 0 =>
        change k + k + 1 <= (k + k + 1) + 1 ∧ ((k + k + 1) + 1 = k + k + 1 ↔ 2 = 2 ∧ 2 = 2 ∧ 0 = 1)
        exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self _ 0 h), fun ⟨_, _, h⟩ => by cases h⟩⟩
      | 1 =>
        have hs : (k + k) + (1 + 1) - 1 = k + k + 1 := by
          change (k + k + 1) + 1 - 1 = k + k + 1
          exact Nat.add_sub_cancel _ 1
        rw [hs]
        exact ⟨Nat.le_refl _, ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩⟩
      | _ + 2 => cases Nat.le_of_succ_le_succ hov
    | _ + 3 => cases Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hg2)
  | _ + 3 => cases Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hg1)

theorem thm06_lgb_m11_diophantine_uniqueness {q1 q2 : Nat}
    (hq1 : 1 <= q1) (h12 : q1 < q2) (hnot2 : q2 ≠ 2 * q1) :
    10 <= 4 * q2 - q1 ∧ (4 * q2 - q1 = 10 ↔ (q1 = 2 ∧ q2 = 3)) := by
  match q1 with
  | 0 => cases hq1
  | 1 =>
    match q2 with
    | 0 => cases h12
    | 1 => cases Nat.le_of_succ_le_succ h12
    | 2 => exact False.elim (hnot2 rfl)
    | r + 3 =>
      have hval : 4 * (r + 3) - 1 = 10 + (4 * r + 1) := by
        rw [Nat.mul_add]
        change (4 * r + 11) + 1 - 1 = 10 + (4 * r + 1)
        rw [Nat.add_sub_cancel]
        have hc : 11 = 10 + 1 := rfl
        rw [hc]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [hval]
      exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self 10 (4 * r) h), fun ⟨h, _⟩ => by cases h⟩⟩
  | 2 =>
    match q2 with
    | 0 => cases h12
    | 1 => cases Nat.le_of_succ_le_succ h12
    | 2 => cases Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h12)
    | 3 =>
      exact ⟨Nat.le_refl 10, ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩
    | r + 4 =>
      have hval : 4 * (r + 4) - 2 = 10 + ((4 * r + 3) + 1) := by
        rw [Nat.mul_add]
        change (4 * r + 14) + 2 - 2 = 10 + ((4 * r + 3) + 1)
        rw [Nat.add_sub_cancel]
        have hc : 14 = 10 + (3 + 1) := rfl
        rw [hc]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [hval]
      exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self 10 (4 * r + 3) h), fun ⟨_, h⟩ => by cases h⟩⟩
  | s + 3 =>
    have hs4 : s + 4 <= q2 := h12
    have hq2_eq : q2 = (q2 - (s + 4)) + (s + 4) := (Nat.sub_add_cancel hs4).symm
    let d := q2 - (s + 4)
    have hval : 4 * (d + (s + 4)) - (s + 3) = 10 + ((4 * d + 3 * s + 2) + 1) := by
      have h4s : 4 * s = 3 * s + s := by
        change (3 + 1) * s = 3 * s + s
        rw [Nat.add_mul, Nat.one_mul]
      have hexp : 4 * (d + (s + 4)) = (10 + ((4 * d + 3 * s + 2) + 1)) + (s + 3) := by
        rw [Nat.mul_add, Nat.mul_add, h4s]
        have h16 : 4 * 4 = 10 + (2 + 1) + 3 := rfl
        rw [h16]
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [hexp, Nat.add_sub_cancel]
    change 10 <= 4 * q2 - (s + 3) ∧ (4 * q2 - (s + 3) = 10 ↔ (s + 3 = 2 ∧ q2 = 3))
    rw [hq2_eq, hval]
    exact ⟨Nat.le_add_right _ _, ⟨fun h => False.elim (ne_add_succ_self 10 (4 * d + 3 * s + 2) h), fun ⟨h, _⟩ => by cases h⟩⟩

def rangeIcc (a b : Nat) : List Nat :=
  if Nat.ble a b then (List.range (b - a + 1)).map (fun k => a + k) else []

def isGoodZeroSym (x y : Nat) : Bool :=
  Nat.beq y (2 * x) || Nat.beq x (2 * y)

def countBadIncident1 (P : List Nat) (x1 : Nat) : Nat :=
  (P.filter (fun y => !(Nat.beq y x1) && !(isGoodZeroSym x1 y))).length

def countCoreHitBadZeroPairs (P : List Nat) (x1 x2 : Nat) : Nat :=
  let s1 := countBadIncident1 P x1
  let s2 := countBadIncident1 P x2
  let ov := if !(Nat.beq x1 x2) && !(isGoodZeroSym x1 x2) then 1 else 0
  s1 + s2 - ov

theorem thm07_lgb_m11_to_m16_exact_witness_rfl :
    [11, 12, 13, 14, 15, 16].map (fun m => countCoreHitBadZeroPairs (rangeIcc 2 (m + 1)) 4 6) =
      [15, 17, 19, 21, 23, 25] :=
  rfl

def bcubeBCard (m : Nat) : Nat := (m + 1) * (m + 1)
def bcubeYCard (m : Nat) : Nat := 2 * m
def bcubeNtpCard (m : Nat) : Nat := m * (2 * m - 1)
def bcubePsi (m : Nat) : Nat := m * (m - 1)

theorem thm08_bcube_psi_and_quadratic_m2_ntp_excess (m : Nat) (hm : 1 <= m) :
    1 + bcubeYCard m + bcubeNtpCard m = bcubeBCard m + bcubePsi m ∧
    bcubeNtpCard m = (bcubePsi m + hTd 2) + m * m := by
  match m with
  | 0 => cases hm
  | k + 1 =>
    unfold bcubeYCard bcubeNtpCard bcubeBCard bcubePsi
    have htd2 : hTd 2 = 0 := rfl
    rw [htd2, Nat.add_zero]
    have h2k1 : 2 * (k + 1) - 1 = 2 * k + 1 := by
      rw [Nat.mul_add]
      exact Nat.add_sub_cancel (2 * k + 1) 1
    have hk1 : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
    rw [h2k1, hk1, two_mul_eq k, two_mul_eq (k + 1)]
    have hexp_ntp : (k + 1) * (k + k + 1) = (k + 1) * k + (k + 1) * (k + 1) := by
      have hsplit : k + k + 1 = k + (k + 1) := Nat.add_assoc k k 1
      rw [hsplit, Nat.mul_add]
    have hexp_b : (k + 1 + 1) * (k + 1 + 1) = 1 + ((k + 1) + (k + 1)) + (k + 1) * (k + 1) := by
      calc (k + 1 + 1) * (k + 1 + 1)
          = (k + 1 + 1) * (k + 1) + (k + 1 + 1) * 1 := Nat.mul_add _ _ _
        _ = ((k + 1) * (k + 1) + 1 * (k + 1)) + ((k + 1) + 1) := by rw [Nat.add_mul, Nat.mul_one]
        _ = 1 + ((k + 1) + (k + 1)) + (k + 1) * (k + 1) := by
            rw [Nat.one_mul]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    refine ⟨?_, hexp_ntp⟩
    rw [hexp_ntp, hexp_b]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem thm09_bcube_global_hbound_false_for_all_m_ge_1 (m : Nat) (hm : 1 <= m) :
    ¬ (bcubeNtpCard m <= bcubePsi m + hTd 2) := by
  have hex := (thm08_bcube_psi_and_quadratic_m2_ntp_excess m hm).2
  match m with
  | 0 => cases hm
  | k + 1 =>
    intro hle
    rw [hex] at hle
    have hsq : (k + 1) * (k + 1) = (k * k + k + k) + 1 := by
      calc (k + 1) * (k + 1)
          = (k + 1) * k + (k + 1) * 1 := Nat.mul_add _ _ _
        _ = (k * k + 1 * k) + (k + 1) := by rw [Nat.add_mul, Nat.mul_one]
        _ = (k * k + k + k) + 1 := by
            rw [Nat.one_mul]
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [hsq] at hle
    exact not_add_succ_le_self (bcubePsi (k + 1) + hTd 2) (k * k + k + k) hle

theorem thm10_repaired_online_linda_budget_transfer
    {psiVal htdM outCard freeCard badInterNtpCard : Nat}
    (hCanon : htdM + 1 <= outCard + freeCard + badInterNtpCard)
    (hOnline : badInterNtpCard <= psiVal + htdM) :
    1 <= psiVal + outCard + freeCard := by
  have hstep := Nat.le_trans hCanon (Nat.add_le_add_left hOnline (outCard + freeCard))
  have hlhs : htdM + 1 = 1 + htdM := Nat.add_comm htdM 1
  have hrhs : outCard + freeCard + (psiVal + htdM) = (psiVal + outCard + freeCard) + htdM := by
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  rw [hlhs, hrhs] at hstep
  exact le_of_add_right_cancel hstep

end Erdos272K1Coi0Dalga7Pure

#print axioms Erdos272K1Coi0Dalga7Pure.thm01_hTd_eq_oeisA000982_shift_two
#print axioms Erdos272K1Coi0Dalga7Pure.thm02_hTd_two_step_recurrence
#print axioms Erdos272K1Coi0Dalga7Pure.thm03_hTd_first_thirteen_values
#print axioms Erdos272K1Coi0Dalga7Pure.thm04_good_zero_ordered_iff_ap
#print axioms Erdos272K1Coi0Dalga7Pure.thm05_lgb_r2_inclusion_exclusion_lower_bound
#print axioms Erdos272K1Coi0Dalga7Pure.thm06_lgb_m11_diophantine_uniqueness
#print axioms Erdos272K1Coi0Dalga7Pure.thm07_lgb_m11_to_m16_exact_witness_rfl
#print axioms Erdos272K1Coi0Dalga7Pure.thm08_bcube_psi_and_quadratic_m2_ntp_excess
#print axioms Erdos272K1Coi0Dalga7Pure.thm09_bcube_global_hbound_false_for_all_m_ge_1
#print axioms Erdos272K1Coi0Dalga7Pure.thm10_repaired_online_linda_budget_transfer
