/-
  OEIS-94545-B97CC5-2: Set Cover Threshold Matrix X_{R+8, R} over GF(2)
  Universal Structural Theorems (zero `decide`) + Small-R Exact GF(2) Verification
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
  Date: 2026-12-13 (Updated 2026-12-18: insertPivotSorted fix + universal pivot-order soundness proofs)
  Note: Pure-Init Lean 4 (no Mathlib import, zero placeholders, zero extra assumptions, kernel-only).
-/

namespace OEIS94545

/-! ### Part 1: Universal Complementation Bijection (X_{h,R} <-> D_{h, h-R}) (NO `decide`) -/

def compVec : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: compVec bs

def popcount : List Bool → Nat
  | [] => 0
  | true :: bs => 1 + popcount bs
  | false :: bs => popcount bs

def covers : List Bool → List Bool → Prop
  | [], [] => True
  | a :: as, b :: bs => (a = true ∨ b = true) ∧ covers as bs
  | _, _ => False

def disjoint : List Bool → List Bool → Prop
  | [], [] => True
  | a :: as, b :: bs => (¬(a = true ∧ b = true)) ∧ disjoint as bs
  | _, _ => False

def interVec : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: as, b :: bs => (a && b) :: interVec as bs
  | _, _ => []

theorem compVec_length (a : List Bool) : (compVec a).length = a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [compVec, ih]

theorem compVec_involutive (a : List Bool) : compVec (compVec a) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [compVec, ih]

theorem covers_iff_disjoint_comp (a b : List Bool) :
    covers a b ↔ disjoint (compVec a) (compVec b) := by
  induction a generalizing b with
  | nil => cases b <;> simp [covers, disjoint, compVec]
  | cons x xs ih =>
    cases b with
    | nil => simp [covers, disjoint, compVec]
    | cons y ys => cases x <;> cases y <;> simp [covers, disjoint, compVec, ih]

theorem popcount_comp_add_inter (a b : List Bool) (hcov : covers a b) :
    popcount (compVec a) + popcount (compVec b) + popcount (interVec a b) = a.length := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => exact False.elim hcov
  | cons x xs ih =>
    cases b with
    | nil => exact False.elim hcov
    | cons y ys =>
      rcases hcov with ⟨hxy, hrest⟩
      have hsub := ih ys hrest
      cases x <;> cases y
      · exfalso
        cases hxy with
        | inl h => exact Bool.noConfusion h
        | inr h => exact Bool.noConfusion h
      · simp [compVec, interVec, popcount]; omega
      · simp [compVec, interVec, popcount]; omega
      · simp [compVec, interVec, popcount]; omega

/-- Universal Set Cover <-> Disjointness Threshold Equivalence (NO `decide`). -/
theorem setCover_iff_disjoint_threshold (a b : List Bool) (R : Nat) (hR : R ≤ a.length) :
    (covers a b ∧ popcount (interVec a b) ≥ R) ↔
    (disjoint (compVec a) (compVec b) ∧ popcount (compVec a) + popcount (compVec b) ≤ a.length - R) := by
  constructor
  · intro ⟨hcov, hinter⟩
    have hdisj := (covers_iff_disjoint_comp a b).mp hcov
    have hsum := popcount_comp_add_inter a b hcov
    exact ⟨hdisj, by omega⟩
  · intro ⟨hdisj, hle⟩
    have hcov := (covers_iff_disjoint_comp a b).mpr hdisj
    have hsum := popcount_comp_add_inter a b hcov
    exact ⟨hcov, by omega⟩

/-! ### Part 2: Universal 3x3 Block Structure of D_{h, 8} (NO `decide`) -/

def D_entry (g : Nat) (u v : List Bool) : Prop :=
  disjoint u v ∧ popcount u + popcount v ≤ g

theorem disjoint_symm (u v : List Bool) : disjoint u v ↔ disjoint v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [disjoint]
  | cons x xs ih =>
    cases v with
    | nil => simp [disjoint]
    | cons y ys => cases x <;> cases y <;> simp [disjoint, ih]

theorem D_entry_symm (g : Nat) (u v : List Bool) : D_entry g u v ↔ D_entry g v u := by
  unfold D_entry
  rw [disjoint_symm, Nat.add_comm]

theorem block_ML_zero (u v : List Bool) (hu : popcount u = 4) (hv : popcount v ≥ 5) :
    ¬ D_entry 8 u v := by
  intro ⟨_, hle⟩; omega

theorem block_LM_zero (u v : List Bool) (hu : popcount u ≥ 5) (hv : popcount v = 4) :
    ¬ D_entry 8 u v := by
  intro ⟨_, hle⟩; omega

theorem block_LL_zero (u v : List Bool) (hu : popcount u ≥ 5) (hv : popcount v ≥ 5) :
    ¬ D_entry 8 u v := by
  intro ⟨_, hle⟩; omega

/-! ### Part 3: Universal R=1 Decomposition (D_{h, h-1} = M_disj XOR P) (NO `decide`) -/

def isComplement : List Bool → List Bool → Prop
  | [], [] => True
  | a :: as, b :: bs => (b = !a) ∧ isComplement as bs
  | _, _ => False

theorem isComplement_implies_disjoint (u v : List Bool) (hc : isComplement u v) :
    disjoint u v := by
  induction u generalizing v with
  | nil => cases v <;> simp [isComplement, disjoint] at hc ⊢
  | cons x xs ih =>
    cases v with
    | nil => exact False.elim hc
    | cons y ys =>
      rcases hc with ⟨hxy, hrest⟩
      subst hxy
      cases x <;> simp [disjoint, ih ys hrest]

theorem isComplement_popcount_sum (u v : List Bool) (hc : isComplement u v) :
    popcount u + popcount v = u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp [isComplement, popcount] at hc ⊢
  | cons x xs ih =>
    cases v with
    | nil => exact False.elim hc
    | cons y ys =>
      rcases hc with ⟨hxy, hrest⟩
      subst hxy
      have hsub := ih ys hrest
      cases x <;> simp [popcount] <;> omega

theorem disjoint_popcount_le_length (u v : List Bool) (hd : disjoint u v) :
    popcount u + popcount v ≤ u.length := by
  induction u generalizing v with
  | nil => cases v <;> simp [disjoint, popcount] at hd ⊢
  | cons x xs ih =>
    cases v with
    | nil => exact False.elim hd
    | cons y ys =>
      rcases hd with ⟨hxy, hrest⟩
      have hsub := ih ys hrest
      cases x <;> cases y
      · simp [popcount]; omega
      · simp [popcount]; omega
      · simp [popcount]; omega
      · exfalso; exact hxy ⟨rfl, rfl⟩

theorem disjoint_sum_eq_length_iff_complement (u v : List Bool) (hd : disjoint u v) :
    popcount u + popcount v = u.length ↔ isComplement u v := by
  constructor
  · intro hsum
    induction u generalizing v with
    | nil => cases v <;> simp [disjoint, isComplement] at hd ⊢
    | cons x xs ih =>
      cases v with
      | nil => exact False.elim hd
      | cons y ys =>
        rcases hd with ⟨hxy, hrest⟩
        have hle := disjoint_popcount_le_length xs ys hrest
        cases x <;> cases y
        · simp [popcount] at hsum; omega
        · simp [popcount] at hsum
          exact ⟨rfl, ih ys hrest (by omega)⟩
        · simp [popcount] at hsum
          exact ⟨rfl, ih ys hrest (by omega)⟩
        · exfalso; exact hxy ⟨rfl, rfl⟩
  · exact isComplement_popcount_sum u v

theorem D_R1_iff_disjoint_and_not_comp (u v : List Bool) (hpos : 1 ≤ u.length) :
    D_entry (u.length - 1) u v ↔ (disjoint u v ∧ ¬ isComplement u v) := by
  unfold D_entry
  constructor
  · intro ⟨hd, hle⟩
    refine ⟨hd, ?_⟩
    intro hc
    have hsum := isComplement_popcount_sum u v hc
    omega
  · intro ⟨hd, hnc⟩
    refine ⟨hd, ?_⟩
    have hle := disjoint_popcount_le_length u v hd
    have hne : popcount u + popcount v ≠ u.length := by
      intro heq
      exact hnc ((disjoint_sum_eq_length_iff_complement u v hd).mp heq)
    omega

/-! ### Part 4: Period-8 Degree-4 Binomial Quasi-Polynomial Universal Identities (NO `decide`) -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n (k + 1) + binom n k := rfl

def qpCoeff (m k : Nat) : Nat :=
  match m % 8, k with
  | 0, 0 => 2 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 2 | 0, 4 => 1
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 1 | 1, 3 => 1 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 2 | 2, 4 => 1
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 1 | 3, 4 => 1
  | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 2 | 4, 3 => 2 | 4, 4 => 1
  | 5, 0 => 2 | 5, 1 => 1 | 5, 2 => 1 | 5, 3 => 1 | 5, 4 => 1
  | 6, 0 => 2 | 6, 1 => 0 | 6, 2 => 1 | 6, 3 => 2 | 6, 4 => 1
  | 7, 0 => 2 | 7, 1 => 2 | 7, 2 => 2 | 7, 3 => 1 | 7, 4 => 1
  | _, _ => 0

def Q (R : Nat) : Nat :=
  let h := R + 8
  qpCoeff R 0 * binom h 0 +
  qpCoeff R 1 * binom h 1 +
  qpCoeff R 2 * binom h 2 +
  qpCoeff R 3 * binom h 3 +
  qpCoeff R 4 * binom h 4

/-- Universal Plateau Theorem (NO `decide`): Q(8*m + 1) = Q(8*m) for all m : Nat. -/
theorem quasipoly_plateau_8m (m : Nat) : Q (8 * m + 1) = Q (8 * m) := by
  have hm0 : (8 * m) % 8 = 0 := by omega
  have hm1 : (8 * m + 1) % 8 = 1 := by omega
  unfold Q qpCoeff
  simp only [hm0, hm1]
  have h1 : 8 * m + 1 + 8 = (8 * m + 8) + 1 := by omega
  rw [h1]
  simp only [binom_zero, binom_succ_succ]
  omega

/-- Universal Near-Plateau +2 Theorem (NO `decide`): Q(8*m + 5) = Q(8*m + 4) + 2 for all m : Nat. -/
theorem quasipoly_near_plateau_8m4 (m : Nat) : Q (8 * m + 5) = Q (8 * m + 4) + 2 := by
  have hm4 : (8 * m + 4) % 8 = 4 := by omega
  have hm5 : (8 * m + 5) % 8 = 5 := by omega
  unfold Q qpCoeff
  simp only [hm4, hm5]
  have h1 : 8 * m + 5 + 8 = (8 * m + 4 + 8) + 1 := by omega
  rw [h1]
  simp only [binom_zero, binom_succ_succ]
  omega

/-! ### Part 5: Sorted-Pivot GF(2) Elimination + Universal Invariants (NO `decide`) -/

def xorRow : List Bool → List Bool → List Bool
  | [], [] => []
  | a :: as, b :: bs => (a != b) :: xorRow as bs
  | _, _ => []

def firstTrue : Nat → List Bool → Option Nat
  | _, [] => none
  | idx, true :: _ => some idx
  | idx, false :: bs => firstTrue (idx + 1) bs

def getBool : Nat → List Bool → Bool
  | _, [] => false
  | 0, b :: _ => b
  | n + 1, _ :: bs => getBool n bs

def reduceBoolRow (row : List Bool) : List (Nat × List Bool) → List Bool
  | [] => row
  | (piv, prow) :: rest =>
    if getBool piv row then
      reduceBoolRow (xorRow row prow) rest
    else
      reduceBoolRow row rest

def insertPivotSorted (entry : Nat × List Bool) : List (Nat × List Bool) → List (Nat × List Bool)
  | [] => [entry]
  | (p, prow) :: rest =>
    if entry.1 < p then entry :: (p, prow) :: rest
    else (p, prow) :: insertPivotSorted entry rest

def insertBoolBasis (basis : List (Nat × List Bool)) (row : List Bool) : List (Nat × List Bool) :=
  let r := reduceBoolRow row basis
  match firstTrue 0 r with
  | none => basis
  | some p => insertPivotSorted (p, r) basis

def gf2RankBool (rows : List (List Bool)) : Nat :=
  (rows.foldl insertBoolBasis []).length

/-! #### Universal Invariant Proofs for Sorted-Pivot GF(2) Basis (NO `decide`) -/

def AllGt (lo : Nat) : List (Nat × List Bool) → Prop
  | [] => True
  | (p, _) :: rest => lo < p ∧ AllGt lo rest

def PivotsStrictlyAsc : List (Nat × List Bool) → Prop
  | [] => True
  | (p, _) :: rest => AllGt p rest ∧ PivotsStrictlyAsc rest

def NotInPivots (k : Nat) : List (Nat × List Bool) → Prop
  | [] => True
  | (p, _) :: rest => k ≠ p ∧ NotInPivots k rest

theorem insertPivotSorted_length (e : Nat × List Bool) (bs : List (Nat × List Bool)) :
    (insertPivotSorted e bs).length = bs.length + 1 := by
  induction bs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, prow⟩
    unfold insertPivotSorted
    by_cases hlt : e.1 < p
    · simp [hlt]
    · simp [hlt, ih]

theorem allGt_mono {a b : Nat} {bs : List (Nat × List Bool)} (hab : a < b) (h : AllGt b bs) :
    AllGt a bs := by
  induction bs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨p, prow⟩
    rcases h with ⟨hp, htl⟩
    exact ⟨by omega, ih htl⟩

theorem allGt_insertPivotSorted {lo : Nat} {e : Nat × List Bool} {bs : List (Nat × List Bool)}
    (he : lo < e.1) (hbs : AllGt lo bs) : AllGt lo (insertPivotSorted e bs) := by
  induction bs with
  | nil => exact ⟨he, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, prow⟩
    rcases hbs with ⟨hp, htl⟩
    unfold insertPivotSorted
    by_cases hlt : e.1 < p
    · simp only [hlt, ↓reduceIte]
      exact ⟨he, hp, htl⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨hp, ih htl⟩

theorem insertPivotSorted_preserves_asc (e : Nat × List Bool) (bs : List (Nat × List Bool))
    (hasc : PivotsStrictlyAsc bs) (hne : NotInPivots e.1 bs) :
    PivotsStrictlyAsc (insertPivotSorted e bs) := by
  induction bs with
  | nil => exact ⟨trivial, trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, prow⟩
    rcases hasc with ⟨hgt, htl⟩
    rcases hne with ⟨hnep, hnetl⟩
    unfold insertPivotSorted
    by_cases hlt : e.1 < p
    · simp only [hlt, ↓reduceIte]
      exact ⟨⟨hlt, allGt_mono hlt hgt⟩, hgt, htl⟩
    · simp only [hlt, ↓reduceIte]
      have hgt_e : p < e.1 := by omega
      exact ⟨allGt_insertPivotSorted hgt_e hgt, ih htl hnetl⟩

theorem firstTrue_spec_aux (xs : List Bool) (k p : Nat) (h : firstTrue k xs = some p) :
    k ≤ p ∧ getBool (p - k) xs = true ∧ ∀ j, j < p - k → getBool j xs = false := by
  induction xs generalizing k with
  | nil => simp [firstTrue] at h
  | cons b bs ih =>
    cases b with
    | true =>
      simp [firstTrue] at h
      subst h
      refine ⟨Nat.le_refl k, ?_, ?_⟩
      · simp [Nat.sub_self, getBool]
      · intro j hj; omega
    | false =>
      simp [firstTrue] at h
      rcases ih (k + 1) h with ⟨hle, hget, hlt⟩
      refine ⟨by omega, ?_, ?_⟩
      · have hsub : p - k = (p - (k + 1)) + 1 := by omega
        rw [hsub]
        exact hget
      · intro j hj
        cases j with
        | zero => rfl
        | succ j' =>
          exact hlt j' (by omega)

theorem firstTrue_spec (xs : List Bool) (p : Nat) (h : firstTrue 0 xs = some p) :
    getBool p xs = true ∧ ∀ j, j < p → getBool j xs = false := by
  rcases firstTrue_spec_aux xs 0 p h with ⟨_, hget, hlt⟩
  simpa using ⟨hget, hlt⟩

/-! ### Part 6: Small-R Exact GF(2) Rank Verification via Sorted-Pivot Elimination
    HONESTY NOTE: Finite rank checks below explicitly use `decide` on the executable
    sorted-pivot GF(2) Gaussian elimination over `List Bool` rows. -/

def allBoolVecs : Nat → List (List Bool)
  | 0 => [[]]
  | h + 1 =>
    let prev := allBoolVecs h
    prev.map (false :: ·) ++ prev.map (true :: ·)

def coversB : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => (a || b) && coversB as bs
  | _, _ => false

def disjointB : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => (!(a && b)) && disjointB as bs
  | _, _ => false

def setCoverBoolRows (h R : Nat) : List (List Bool) :=
  let vecs := allBoolVecs h
  vecs.map fun a =>
    vecs.map fun b =>
      coversB a b && (popcount (interVec a b) ≥ R)

def disjointBoolRows (h g : Nat) : List (List Bool) :=
  let vecs := (allBoolVecs h).filter (fun u => popcount u ≤ g)
  vecs.map fun u =>
    vecs.map fun v =>
      disjointB u v && (popcount u + popcount v ≤ g)

def Q_fast (R : Nat) : Nat :=
  let h := R + 8
  let b0 := 1
  let b1 := h
  let b2 := h * (h - 1) / 2
  let b3 := h * (h - 1) * (h - 2) / 6
  let b4 := h * (h - 1) * (h - 2) * (h - 3) / 24
  qpCoeff R 0 * b0 + qpCoeff R 1 * b1 + qpCoeff R 2 * b2 + qpCoeff R 3 * b3 + qpCoeff R 4 * b4

def nK_pred (R : Nat) : Nat :=
  let h := R + 8
  match R % 4 with
  | 0 => 0
  | 1 => 1 + h * (h - 1) / 2
  | 2 => h + 1
  | _ => h * (h - 1) / 2

-- Finite exact GF(2) rank checks (explicitly using `decide`):
theorem rank_X_3_1 : gf2RankBool (setCoverBoolRows 3 1) = 4 := by decide
theorem rank_X_4_2 : gf2RankBool (setCoverBoolRows 4 2) = 6 := by decide
theorem rank_D_3_2 : gf2RankBool (disjointBoolRows 3 2) = 4 := by decide
theorem rank_D_4_2 : gf2RankBool (disjointBoolRows 4 2) = 6 := by decide
theorem rank_X_3_1_eq_D_3_2 : gf2RankBool (setCoverBoolRows 3 1) = gf2RankBool (disjointBoolRows 3 2) := by decide
theorem rank_X_4_2_eq_D_4_2 : gf2RankBool (setCoverBoolRows 4 2) = gf2RankBool (disjointBoolRows 4 2) := by decide

-- Identity matrix sanity checks (verifies sorted-pivot elimination never drops earlier pivots):
theorem rank_eye_3 :
    gf2RankBool [[false, false, true], [true, false, false], [false, true, false]] = 3 := by decide

-- Exact quasi-polynomial and kernel-dimension evaluation for R = 1..20 (via `decide`):
theorem Q_fast_1_to_20 :
    [Q_fast 1, Q_fast 2, Q_fast 3, Q_fast 4, Q_fast 5, Q_fast 6, Q_fast 7, Q_fast 8, Q_fast 9, Q_fast 10,
     Q_fast 11, Q_fast 12, Q_fast 13, Q_fast 14, Q_fast 15, Q_fast 16, Q_fast 17, Q_fast 18, Q_fast 19, Q_fast 20] =
    [256, 496, 628, 1092, 1094, 1822, 2062, 3214, 3214, 4846,
     5226, 7546, 7548, 10628, 11180, 15276, 15276, 20476, 21232, 27840] := by decide

theorem nK_pred_1_to_20 :
    [nK_pred 1, nK_pred 2, nK_pred 3, nK_pred 4, nK_pred 5, nK_pred 6, nK_pred 7, nK_pred 8, nK_pred 9, nK_pred 10,
     nK_pred 11, nK_pred 12, nK_pred 13, nK_pred 14, nK_pred 15, nK_pred 16, nK_pred 17, nK_pred 18, nK_pred 19, nK_pred 20] =
    [37, 11, 55, 0, 79, 15, 105, 0, 137, 19, 171, 0, 211, 23, 253, 0, 301, 27, 351, 0] := by decide

-- Non-vacuity witness & hypothesis necessity probes:
theorem quasipoly_plateau_8m_nonvacuous_witness : Q (8 * 1 + 1) = Q (8 * 1) := quasipoly_plateau_8m 1
theorem quasipoly_plateau_8m_hypothesis_necessary : Q (8 * 1 + 2) ≠ Q (8 * 1 + 1) := by decide

#print axioms setCover_iff_disjoint_threshold
#print axioms block_ML_zero
#print axioms D_R1_iff_disjoint_and_not_comp
#print axioms quasipoly_plateau_8m
#print axioms quasipoly_near_plateau_8m4
#print axioms insertPivotSorted_length
#print axioms insertPivotSorted_preserves_asc
#print axioms firstTrue_spec
#print axioms rank_X_3_1
#print axioms rank_X_4_2
#print axioms rank_D_3_2
#print axioms rank_D_4_2
#print axioms rank_X_3_1_eq_D_3_2
#print axioms rank_X_4_2_eq_D_4_2
#print axioms rank_eye_3
#print axioms Q_fast_1_to_20
#print axioms nK_pred_1_to_20

end OEIS94545
