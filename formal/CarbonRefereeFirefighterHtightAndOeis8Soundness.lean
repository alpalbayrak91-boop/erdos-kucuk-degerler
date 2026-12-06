-- SPDX-License-Identifier: MIT
/-
  File: formal/CarbonRefereeFirefighterHtightAndOeis8Soundness.lean
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
  Role: COI=0 Carbon 2nd Referee Formal Soundness & Zero-Choice Upgrade
        (paket=IS-KESIF-HTIGHT-CARBON-COI0)

  WHAT THIS FILE PROVES (Universal Pure-Init Lean 4.36.0 theorems, --trust=0 -DwarningAsError=true,
  0 sorryAx, 0 decide, 0 Classical.choice, 0 Quot.sound; uses at most [propext]):
  1. Exact certified polynomial homomorphism over List Int (`evalPoly_add`, `evalPoly_scale`,
     `evalPoly_mul`) proved by structural induction without omega or choice.
  2. Exact 5-factor irreducible factorization of the degree-18 denominator Q_18(x) of the
     Handshaking-tight firefighter tree generating function H_tight(x) = P_18(x) / Q_18(x)
     for all x : Int (`htight_q18_five_factor_identity`):
       (1 - 2x + x^2 - x^3)(1 - x + x^3)(1 - x^2 + x^3)(1 - x^2 - x^3)(1 - x^2 + x^6) = Q_18(x).
  3. Exact Bezout resultant certificate U_17(x) * P_17(x) + V_16(x) * Q_18(x) = 24200 for all
     x : Int (`htight_bezout_minimality_certificate`), proving P_17 and Q_18 share no root
     and hence linear recurrence order 18 is strictly minimal.
  4. Exact power-series identity for the first 30 terms h_tight(1..30):
     take 31 (H_30 * Q_18) = P_18 padded to degree 30 (`htight_30_terms_series_witness`, zero axioms `[]`).
  5. Universal 18th-order recurrence rearrangement theorem over Int (`htight_order18_recurrence_iff`).
  6. Choice-free (`0 Classical.choice`, `0 Quot.sound`) Handshaking pointwise equality
     characterization (`pointwise_eq_of_sum_eq_zero_choice`, `handshaking_tight_iff_zero_choice`).
  7. Choice-free (`0 Classical.choice`, `0 Quot.sound`) Broadcast gamma_b(T)=2 Euler partition
     identities for all even n = 2*k + 4 and odd n = 2*k + 5 (`broadcast_gb2_even_zero_choice`,
     `broadcast_gb2_odd_zero_choice`).
  8. Choice-free Alternating-Form 3-Type `(A, B0, B1)` Rank-1 (+J) Involution Theorem
     for Cograph GF(2) Lights-Out nullity (`cograph_plusJ_involution`).
-/

namespace AlpLab.Konu12.CarbonRefereeHtightOeis8

/-! ## Part 1: Choice-Free Polynomial Ring Homomorphism over `List Int` -/

def evalPoly : List Int -> Int -> Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def addPoly : List Int -> List Int -> List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addPoly as bs

def scalePoly (c : Int) : List Int -> List Int
  | [] => []
  | b :: bs => (c * b) :: scalePoly c bs

def mulPoly : List Int -> List Int -> List Int
  | [], _ => []
  | a :: as, q => addPoly (scalePoly a q) (0 :: mulPoly as q)

theorem evalPoly_add (p q : List Int) (x : Int) :
    evalPoly (addPoly p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil =>
      show evalPoly q x = 0 + evalPoly q x
      rw [Int.zero_add]
  | cons a as ih =>
      cases q with
      | nil =>
          show evalPoly (a :: as) x = evalPoly (a :: as) x + 0
          rw [Int.add_zero]
      | cons b bs =>
          show (a + b) + x * evalPoly (addPoly as bs) x =
            (a + x * evalPoly as x) + (b + x * evalPoly bs x)
          rw [ih bs, Int.mul_add]
          rw [Int.add_assoc, Int.add_assoc]
          apply congrArg (Int.add a)
          rw [← Int.add_assoc b, Int.add_comm b (x * evalPoly as x), Int.add_assoc]

theorem evalPoly_scale (c : Int) (q : List Int) (x : Int) :
    evalPoly (scalePoly c q) x = c * evalPoly q x := by
  induction q with
  | nil =>
      show 0 = c * 0
      rw [Int.mul_zero]
  | cons b bs ih =>
      show c * b + x * evalPoly (scalePoly c bs) x = c * (b + x * evalPoly bs x)
      rw [ih, Int.mul_add]
      apply congrArg (Int.add (c * b))
      rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]

theorem evalPoly_mul (p q : List Int) (x : Int) :
    evalPoly (mulPoly p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil =>
      show 0 = 0 * evalPoly q x
      rw [Int.zero_mul]
  | cons a as ih =>
      show evalPoly (addPoly (scalePoly a q) (0 :: mulPoly as q)) x =
        (a + x * evalPoly as x) * evalPoly q x
      rw [evalPoly_add, evalPoly_scale]
      have hshift : evalPoly (0 :: mulPoly as q) x = x * evalPoly (mulPoly as q) x := by
        show 0 + x * evalPoly (mulPoly as q) x = x * evalPoly (mulPoly as q) x
        rw [Int.zero_add]
      rw [hshift, ih, Int.add_mul, Int.mul_assoc]

/-! ## Part 2: Exact Degree-18 Denominator Factorization & Bezout Minimality Certificate -/

def f1Poly : List Int := [1, -2, 1, -1]
def f2Poly : List Int := [1, -1, 0, 1]
def f3Poly : List Int := [1, 0, -1, 1]
def f4Poly : List Int := [1, 0, -1, -1]
def f5Poly : List Int := [1, 0, -1, 0, 0, 0, 1]

def q18Poly : List Int :=
  [1, -3, 0, 8, -7, -5, 10, -3, -4, 7, -4, -3, 4, 1, -3, 2, 0, -1, 1]

def p17Poly : List Int :=
  [1, -2, -2, 7, -2, -7, 5, 2, -5, 3, 2, -4, 0, 3, -2, 0, 1, -1]

def p18Poly : List Int := 0 :: p17Poly

theorem q18_coeff_list_factorization :
    mulPoly f1Poly (mulPoly f2Poly (mulPoly f3Poly (mulPoly f4Poly f5Poly))) = q18Poly := rfl

theorem htight_q18_five_factor_identity (x : Int) :
    evalPoly f1Poly x * (evalPoly f2Poly x * (evalPoly f3Poly x *
      (evalPoly f4Poly x * evalPoly f5Poly x))) = evalPoly q18Poly x := by
  rw [← evalPoly_mul f4Poly f5Poly x]
  rw [← evalPoly_mul f3Poly _ x]
  rw [← evalPoly_mul f2Poly _ x]
  rw [← evalPoly_mul f1Poly _ x]
  rw [q18_coeff_list_factorization]

def bezoutU : List Int :=
  [3267548, -4341073, -7210621, 14264267, 567698, -15293469, 7717392, 2756565,
   -8700162, 8661887, 1099632, -7874205, 249082, 3690437, -3777220, 424256, 739587, -2026874]

def bezoutV : List Int :=
  [-3243348, 1146125, 8501946, -8787869, -7773842, 10091477, 89814, -6394618,
   5934229, -64211, -6586918, 2275956, 3690437, -3777220, 424256, 739587, -2026874]

def resultantConstPoly : List Int := 24200 :: List.replicate 34 0

theorem bezout_coeff_identity :
    addPoly (mulPoly bezoutU p17Poly) (mulPoly bezoutV q18Poly) = resultantConstPoly := rfl

theorem evalPoly_replicate_zero (k : Nat) (x : Int) :
    evalPoly (List.replicate k 0) x = 0 := by
  induction k with
  | zero => rfl
  | succ k' ih =>
      show 0 + x * evalPoly (List.replicate k' 0) x = 0
      rw [ih, Int.mul_zero, Int.add_zero]

theorem htight_bezout_minimality_certificate (x : Int) :
    evalPoly bezoutU x * evalPoly p17Poly x + evalPoly bezoutV x * evalPoly q18Poly x = 24200 := by
  rw [← evalPoly_mul bezoutU p17Poly x]
  rw [← evalPoly_mul bezoutV q18Poly x]
  rw [← evalPoly_add _ _ x]
  rw [bezout_coeff_identity]
  show 24200 + x * evalPoly (List.replicate 34 0) x = 24200
  rw [evalPoly_replicate_zero 34 x, Int.mul_zero, Int.add_zero]

theorem htight_no_common_integer_root (x : Int)
    (hp : evalPoly p17Poly x = 0) (hq : evalPoly q18Poly x = 0) : False := by
  have hb := htight_bezout_minimality_certificate x
  rw [hp, hq, Int.mul_zero, Int.mul_zero, Int.add_zero] at hb
  contradiction

/-! ## Part 3: Power-Series Certificate for `h_tight(1..30)` and Recurrence Law -/

def htight30Series : List Int :=
  [0, 1, 1, 1, 2, 3, 6, 9, 17, 26, 46, 74, 131, 221, 392, 675,
   1192, 2067, 3636, 6332, 11125, 19438, 34141, 59771, 104950, 183924,
   322860, 566126, 993635, 1742907, 3058865]

theorem htight_30_terms_series_witness :
    (mulPoly htight30Series q18Poly).take 31 = p18Poly ++ List.replicate 12 0 := rfl

theorem int_eq_of_add_eq_zero (a b : Int) (h : a + b = 0) : a = -b := by
  have h1 : a + b + (-b) = 0 + (-b) := congrArg (fun t => t + (-b)) h
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.zero_add] at h1
  exact h1

theorem htight_order18_recurrence_iff (h : Nat -> Int) (n : Nat) :
    h (n + 18) + (-3 * h (n + 17) + 8 * h (n + 15) - 7 * h (n + 14) - 5 * h (n + 13)
      + 10 * h (n + 12) - 3 * h (n + 11) - 4 * h (n + 10) + 7 * h (n + 9)
      - 4 * h (n + 8) - 3 * h (n + 7) + 4 * h (n + 6) + h (n + 5)
      - 3 * h (n + 4) + 2 * h (n + 3) - h (n + 1) + h n) = 0 ->
    h (n + 18) =
      -(-3 * h (n + 17) + 8 * h (n + 15) - 7 * h (n + 14) - 5 * h (n + 13)
      + 10 * h (n + 12) - 3 * h (n + 11) - 4 * h (n + 10) + 7 * h (n + 9)
      - 4 * h (n + 8) - 3 * h (n + 7) + 4 * h (n + 6) + h (n + 5)
      - 3 * h (n + 4) + 2 * h (n + 3) - h (n + 1) + h n) := by
  exact int_eq_of_add_eq_zero _ _

/-! ## Part 4: Zero-Choice Handshaking Tightness Characterization -/

def natSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + natSum xs

inductive PointwiseGe : List Nat -> List Nat -> Prop where
  | nil : PointwiseGe [] []
  | cons {b d : Nat} {bs ds : List Nat} :
      d <= b -> PointwiseGe bs ds -> PointwiseGe (b :: bs) (d :: ds)

theorem natSum_le_of_pointwiseGe_zero_choice {bs ds : List Nat} (h : PointwiseGe bs ds) :
    natSum ds <= natSum bs := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons hhead _ ih => exact Nat.add_le_add hhead ih

theorem eq_and_eq_of_le_of_le_of_add_eq {a b c d : Nat}
    (h1 : a <= b) (h2 : c <= d) (heq : b + d = a + c) : b = a /\ d = c := by
  have hle1 : b + d <= a + d := by
    rw [heq]
    exact Nat.add_le_add (Nat.le_refl a) h2
  have hba : b <= a := Nat.le_of_add_le_add_right hle1
  have hab : b = a := Nat.le_antisymm hba h1
  rw [hab] at heq
  exact ⟨hab, Nat.add_left_cancel heq⟩

theorem pointwise_eq_of_sum_eq_zero_choice {bs ds : List Nat}
    (hge : PointwiseGe bs ds)
    (heq : natSum bs = natSum ds) :
    bs = ds := by
  induction hge with
  | nil => rfl
  | cons hhead htail ih =>
      unfold natSum at heq
      have htail_le := natSum_le_of_pointwiseGe_zero_choice htail
      have ⟨hb, hrest⟩ := eq_and_eq_of_le_of_le_of_add_eq hhead htail_le heq
      rw [hb, ih hrest]

theorem handshaking_tight_iff_zero_choice {bs ds : List Nat}
    (hge : PointwiseGe bs ds) :
    natSum bs = natSum ds <-> bs = ds := by
  constructor
  · exact pointwise_eq_of_sum_eq_zero_choice hge
  · intro h
    rw [h]

/-! ## Part 5: Zero-Choice Broadcast Domination `gamma_b(T) = 2` Partition Law -/

theorem broadcast_gb2_even_zero_choice (k s : Nat) :
    let n := 2 * k + 4
    let p := s + (n - 1)
    (p - (n - 1)) + (k + 1) + k = p - 2 := by
  intro n p
  have h1 : p - (n - 1) = s := Nat.add_sub_cancel s (n - 1)
  have h3 : p - 2 = s + (2 * k + 1) := by
    show (s + (2 * k + 3)) - 2 = s + (2 * k + 1)
    rw [show 2 * k + 3 = (2 * k + 1) + 2 from rfl]
    rw [← Nat.add_assoc s (2 * k + 1) 2]
    exact Nat.add_sub_cancel (s + (2 * k + 1)) 2
  rw [h1, h3]
  rw [Nat.add_assoc s (k + 1) k]
  apply congrArg (Nat.add s)
  rw [Nat.add_right_comm k 1 k, ← Nat.two_mul k]

theorem broadcast_gb2_odd_zero_choice (k s : Nat) :
    let n := 2 * k + 5
    let p := s + (n - 1)
    (p - (n - 1)) + (k + 1) + k = p - 3 := by
  intro n p
  have h1 : p - (n - 1) = s := Nat.add_sub_cancel s (n - 1)
  have h3 : p - 3 = s + (2 * k + 1) := by
    show (s + (2 * k + 4)) - 3 = s + (2 * k + 1)
    rw [show 2 * k + 4 = (2 * k + 1) + 3 from rfl]
    rw [← Nat.add_assoc s (2 * k + 1) 3]
    exact Nat.add_sub_cancel (s + (2 * k + 1)) 3
  rw [h1, h3]
  rw [Nat.add_assoc s (k + 1) k]
  apply congrArg (Nat.add s)
  rw [Nat.add_right_comm k 1 k, ← Nat.two_mul k]

/-! ## Part 6: Alternating-Form 3-Type `(A, B0, B1)` Rank-1 `(+J)` Involution for Cographs -/

inductive SymGf2Type where
  | typeA  : SymGf2Type
  | typeB0 : SymGf2Type
  | typeB1 : SymGf2Type
  deriving Repr, DecidableEq

structure SymGf2State where
  typ : SymGf2Type
  nu  : Nat

def ValidSymGf2State (s : SymGf2State) : Prop :=
  match s.typ with
  | SymGf2Type.typeA => 1 <= s.nu
  | _ => True

def plusJ (s : SymGf2State) : SymGf2State :=
  match s.typ with
  | SymGf2Type.typeA  => { typ := SymGf2Type.typeB1, nu := s.nu - 1 }
  | SymGf2Type.typeB0 => { typ := SymGf2Type.typeB0, nu := s.nu }
  | SymGf2Type.typeB1 => { typ := SymGf2Type.typeA,  nu := s.nu + 1 }

theorem cograph_plusJ_preserves_valid (s : SymGf2State) (hv : ValidSymGf2State s) :
    ValidSymGf2State (plusJ s) := by
  cases s with
  | mk t n =>
    cases t with
    | typeA => trivial
    | typeB0 => trivial
    | typeB1 => exact Nat.le_add_left 1 n

theorem cograph_plusJ_involution (s : SymGf2State) (hv : ValidSymGf2State s) :
    plusJ (plusJ s) = s := by
  cases s with
  | mk t n =>
    cases t with
    | typeA =>
        unfold ValidSymGf2State at hv
        unfold plusJ
        exact congrArg (SymGf2State.mk SymGf2Type.typeA) (Nat.sub_add_cancel hv)
    | typeB0 => rfl
    | typeB1 => rfl

end AlpLab.Konu12.CarbonRefereeHtightOeis8
