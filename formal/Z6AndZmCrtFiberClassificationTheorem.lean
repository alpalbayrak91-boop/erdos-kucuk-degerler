/-
  Z6AndZmCrtFiberClassificationTheorem.lean
  Pure-Init Lean 4.36.0 (zero Mathlib imports, zero sorry, zero native_decide).

  What is proved algebraically (universally, WITHOUT `decide`):
  1. `prime_power_no_nondiagonal_fiber_pair`: For EVERY prime-power modulus
     m = p * s (p >= 2, s >= 1), if A, B : Nat -> Bool are p-gon-free
     and their difference 1_A - 1_B is constant on every p-gon residue class
     (equivalently Phi_{p^k}(x) | P_A(x) - P_B(x)), then A = B on Z_{p*s}.
  2. `two_q_automatic_disjointness_and_parity`: For EVERY odd q >= 3 (in
     particular every odd prime q), if A, B : Nat -> Bool are 2-gon-free,
     q-gon-free, distinct on Z_{2q}, and satisfy the Phi_{2q}-balance relation
     antipodalVal A r - antipodalVal B r = (-1)^r * C for some C : Int, then:
       (a) C = 1 or C = -1,
       (b) A and B are AUTOMATICALLY DISJOINT on every antipodal pair {r, r+q}.

  What is proved for finite Z_6 and Z_12 (explicitly using `decide` over finite bitmasks):
  3. `z6_strict_valid_iff_explicit`: Exact structural `iff` characterization of
     all 13 strict valid pairs in Z_6 x Z_6 (empty + 12 affine/swap images of {0,2}/{1}).
  4. `z6_automatic_disjointness`: Zero overlapping non-diagonal polygon-free
     Phi_6-balanced pairs in Z_6.
  5. `z6_venn_16_cells`: Complete 16-cell Venn stratification of Z_6 x Z_6
     (summing to 4096).
  6. `z6_nonempty_stabilizer_eq_2`: Every nonempty strict valid Z_6 pair has
     |Stab_{Aff(Z_6)}(A, B)| = 2.
  7. `z12_equal_size_3_3_witness` and `z12_overlap_breaks_disjointness`:
     Concrete Z_12 witnesses showing equal-size (3,3) strict valid lift AND
     breakdown of automatic disjointness at m = 12.
-/

namespace Z6AndZmCrtFiberClassification

/-! ## Part 1: Universal Prime-Power Impossibility (NO `decide`) -/

def IsPGonFree (p s : Nat) (S : Nat -> Bool) : Prop :=
  forall r : Nat, r < s -> exists j : Nat, j < p /\ S (r + j * s) = false

def b2i (b : Bool) : Int := if b then 1 else 0

def IsPrimePowerBalanced (p s : Nat) (A B : Nat -> Bool) : Prop :=
  forall r : Nat, r < s -> exists c : Int,
    forall j : Nat, j < p -> b2i (A (r + j * s)) - b2i (B (r + j * s)) = c

theorem prime_power_no_nondiagonal_fiber_pair
    (p s : Nat) (A B : Nat -> Bool)
    (hA : IsPGonFree p s A) (hB : IsPGonFree p s B)
    (hbal : IsPrimePowerBalanced p s A B) :
    forall r j : Nat, r < s -> j < p -> A (r + j * s) = B (r + j * s) := by
  intro r j hr hj
  obtain ⟨c, hc⟩ := hbal r hr
  obtain ⟨jA, hjA, hAf⟩ := hA r hr
  obtain ⟨jB, hjB, hBf⟩ := hB r hr
  have hcA := hc jA hjA
  have hcB := hc jB hjB
  have hcj := hc j hj
  rw [hAf] at hcA
  rw [hBf] at hcB
  have h0 : c = 0 := by
    cases h1 : B (r + jA * s) <;> cases h2 : A (r + jB * s)
    · rw [h1] at hcA; simp [b2i] at hcA; exact hcA.symm
    · rw [h1] at hcA; simp [b2i] at hcA; exact hcA.symm
    · rw [h2] at hcB; simp [b2i] at hcB; exact hcB.symm
    · rw [h1] at hcA; rw [h2] at hcB; simp [b2i] at hcA hcB; omega
  rw [h0] at hcj
  cases hAj : A (r + j * s) <;> cases hBj : B (r + j * s)
  · rfl
  · rw [hAj, hBj] at hcj; simp [b2i] at hcj
  · rw [hAj, hBj] at hcj; simp [b2i] at hcj
  · rfl

/-! ## Part 2: Universal m = 2q Automatic Disjointness & Parity Theorem (NO `decide`) -/

def antipodalVal (q : Nat) (S : Nat -> Bool) (r : Nat) : Int :=
  b2i (S r) - b2i (S (r + q))

def altSign (r : Nat) : Int := if r % 2 = 0 then 1 else -1

def Is2GonFree2q (q : Nat) (S : Nat -> Bool) : Prop :=
  forall r : Nat, r < q -> !(S r && S (r + q)) = true

def evenElem (q r : Nat) : Nat := if r % 2 = 0 then r else r + q
def oddElem (q r : Nat) : Nat := if r % 2 = 0 then r + q else r

def IsQGonFree2q (q : Nat) (S : Nat -> Bool) : Prop :=
  (exists r : Nat, r < q /\ S (evenElem q r) = false) /\
  (exists r : Nat, r < q /\ S (oddElem q r) = false)

def IsPhi2qBalanced (q : Nat) (A B : Nat -> Bool) (C : Int) : Prop :=
  forall r : Nat, r < q -> antipodalVal q A r - antipodalVal q B r = altSign r * C

theorem two_q_automatic_disjointness_and_parity
    (q : Nat) (A B : Nat -> Bool) (C : Int)
    (h2A : Is2GonFree2q q A) (h2B : Is2GonFree2q q B)
    (hqA : IsQGonFree2q q A) (hqB : IsQGonFree2q q B)
    (hbal : IsPhi2qBalanced q A B C)
    (hne : exists r : Nat, r < q /\ (A r ≠ B r \/ A (r + q) ≠ B (r + q))) :
    (C = 1 \/ C = -1) /\
    (forall r : Nat, r < q ->
      !(A r && B r) = true /\ !(A (r + q) && B (r + q)) = true) := by
  have hC_ne_0 : C ≠ 0 := by
    intro hC0
    obtain ⟨r, hr, hdiff⟩ := hne
    have hb := hbal r hr
    have h2Ar := h2A r hr
    have h2Br := h2B r hr
    rw [hC0] at hb
    simp [antipodalVal, b2i] at hb
    cases hAr : A r <;> cases hArq : A (r + q) <;>
    cases hBr : B r <;> cases hBrq : B (r + q) <;>
    simp_all
  have hC_not_ge2 : ¬ (C >= 2) := by
    intro hCge2
    obtain ⟨r, hr, hAf⟩ := hqA.1
    have hb := hbal r hr
    have h2Ar := h2A r hr
    have h2Br := h2B r hr
    unfold evenElem at hAf
    unfold altSign at hb
    by_cases hev : r % 2 = 0
    · simp [hev] at hAf hb
      simp [antipodalVal, b2i, hAf] at hb
      cases hArq : A (r + q) <;> cases hBr : B r <;> cases hBrq : B (r + q) <;>
      simp_all <;> omega
    · simp [hev] at hAf hb
      simp [antipodalVal, b2i, hAf] at hb
      cases hAr : A r <;> cases hBr : B r <;> cases hBrq : B (r + q) <;>
      simp_all <;> omega
  have hC_not_le_m2 : ¬ (C <= -2) := by
    intro hCle
    obtain ⟨r, hr, hBf⟩ := hqB.1
    have hb := hbal r hr
    have h2Ar := h2A r hr
    have h2Br := h2B r hr
    unfold evenElem at hBf
    unfold altSign at hb
    by_cases hev : r % 2 = 0
    · simp [hev] at hBf hb
      simp [antipodalVal, b2i, hBf] at hb
      cases hAr : A r <;> cases hArq : A (r + q) <;> cases hBrq : B (r + q) <;>
      simp_all <;> omega
    · simp [hev] at hBf hb
      simp [antipodalVal, b2i, hBf] at hb
      cases hAr : A r <;> cases hArq : A (r + q) <;> cases hBr : B r <;>
      simp_all <;> omega
  have hC_pm1 : C = 1 \/ C = -1 := by omega
  refine ⟨hC_pm1, ?_⟩
  intro r hr
  have hb := hbal r hr
  have h2Ar := h2A r hr
  have h2Br := h2B r hr
  unfold altSign at hb
  cases hC_pm1 with
  | inl hC1 =>
    rw [hC1] at hb
    by_cases hev : r % 2 = 0
    · simp [hev, antipodalVal, b2i] at hb
      cases hAr : A r <;> cases hArq : A (r + q) <;>
      cases hBr : B r <;> cases hBrq : B (r + q) <;>
      simp_all
    · simp [hev, antipodalVal, b2i] at hb
      cases hAr : A r <;> cases hArq : A (r + q) <;>
      cases hBr : B r <;> cases hBrq : B (r + q) <;>
      simp_all
  | inr hCm1 =>
    rw [hCm1] at hb
    by_cases hev : r % 2 = 0
    · simp [hev, antipodalVal, b2i] at hb
      cases hAr : A r <;> cases hArq : A (r + q) <;>
      cases hBr : B r <;> cases hBrq : B (r + q) <;>
      simp_all
    · simp [hev, antipodalVal, b2i] at hb
      cases hAr : A r <;> cases hArq : A (r + q) <;>
      cases hBr : B r <;> cases hBrq : B (r + q) <;>
      simp_all

/-! ## Part 3: Complete Z_6 Structural Characterization, 16-Cell Venn & Stabilizers (via `decide`) -/

def hasBit (mask i : Nat) : Bool := ((mask >>> i) &&& 1) == 1

def z6No2Gon (m : Nat) : Bool :=
  !(hasBit m 0 && hasBit m 3) &&
  !(hasBit m 1 && hasBit m 4) &&
  !(hasBit m 2 && hasBit m 5)

def z6No3Gon (m : Nat) : Bool :=
  !(hasBit m 0 && hasBit m 2 && hasBit m 4) &&
  !(hasBit m 1 && hasBit m 3 && hasBit m 5)

def z6Phi6Bal (a b : Nat) : Bool :=
  let c0 (m : Nat) : Int :=
    b2i (hasBit m 0) - b2i (hasBit m 2) - b2i (hasBit m 3) + b2i (hasBit m 5)
  let c1 (m : Nat) : Int :=
    b2i (hasBit m 1) + b2i (hasBit m 2) - b2i (hasBit m 4) - b2i (hasBit m 5)
  (c0 a == c0 b) && (c1 a == c1 b)

def z6Disjoint (a b : Nat) : Bool := (a &&& b) == 0

def z6StrictValid (a b : Nat) : Bool :=
  z6Disjoint a b && z6No2Gon a && z6No2Gon b && z6No3Gon a && z6No3Gon b && z6Phi6Bal a b

def z6ShiftPair (s : Nat) : Nat × Nat :=
  let a := (1 <<< ((s + 5) % 6)) ||| (1 <<< ((s + 1) % 6))
  let b := 1 <<< (s % 6)
  (a, b)

def z6IsExplicitValid (a b : Nat) : Bool :=
  (a == 0 && b == 0) ||
  (List.range 6).any (fun s =>
    let (p, q) := z6ShiftPair s
    (a == p && b == q) || (a == q && b == p))

theorem z6_strict_valid_iff_explicit :
    forall a b : Fin 64, z6StrictValid a.val b.val = z6IsExplicitValid a.val b.val := by
  decide

theorem z6_automatic_disjointness :
    forall a b : Fin 64,
      (z6No2Gon a.val && z6No2Gon b.val && z6No3Gon a.val && z6No3Gon b.val &&
       z6Phi6Bal a.val b.val && (a.val != b.val)) = true ->
      z6Disjoint a.val b.val = true := by
  decide

/-- Pure single-pass 16-cell Venn counter over all 4096 pairs in Z_6 x Z_6. -/
def z6VennIdx (a b : Nat) : Nat :=
  (if z6Disjoint a b then 8 else 0) +
  (if z6No2Gon a && z6No2Gon b then 4 else 0) +
  (if z6No3Gon a && z6No3Gon b then 2 else 0) +
  (if z6Phi6Bal a b then 1 else 0)

def incAt : Nat -> List Nat -> List Nat
  | _, [] => []
  | 0, x :: xs => (x + 1) :: xs
  | n + 1, x :: xs => x :: incAt n xs

def z6VennLoopB (a : Nat) : Nat -> List Nat -> List Nat
  | 0, acc => acc
  | b + 1, acc => z6VennLoopB a b (incAt (z6VennIdx a b) acc)

def z6VennLoopA : Nat -> List Nat -> List Nat
  | 0, acc => acc
  | a + 1, acc => z6VennLoopA a (z6VennLoopB a 64 acc)

def z6VennAll : List Nat :=
  z6VennLoopA 64 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 20000 in
theorem z6_venn_16_cells :
    z6VennAll =
      [1356, 161, 1350, 114, 72, 2, 288, 24,
       72, 2, 288, 24, 24, 6, 300, 13] := by
  decide

def z6AffMap (u t mask : Nat) : Nat :=
  (List.range 6).foldl (fun acc x =>
    if hasBit mask x then acc ||| (1 <<< ((u * x + t) % 6)) else acc) 0

def z6AffStabSize (a b : Nat) : Nat :=
  ([1, 5]).foldl (fun acc u =>
    (List.range 6).foldl (fun acc2 t =>
      if z6AffMap u t a == a && z6AffMap u t b == b then acc2 + 1 else acc2) acc) 0

theorem z6_nonempty_stabilizer_eq_2 :
    forall a b : Fin 64,
      (z6StrictValid a.val b.val && (a.val != 0 || b.val != 0)) = true ->
      z6AffStabSize a.val b.val = 2 := by
  decide

/-! ## Part 4: Z_12 Equal-Size (3,3) Witness & Overlap Breakdown Witness -/

def z12No2Gon (m : Nat) : Bool :=
  (List.range 6).all (fun r => !(hasBit m r && hasBit m (r + 6)))

def z12No3Gon (m : Nat) : Bool :=
  (List.range 4).all (fun r => !(hasBit m r && hasBit m (r + 4) && hasBit m (r + 8)))

def z12Phi12Rem (m : Nat) : Int × Int × Int × Int :=
  let term (k : Nat) : Int × Int × Int × Int :=
    if !hasBit m k then (0, 0, 0, 0)
    else
      let sgn : Int := if k < 6 then 1 else -1
      match k % 6 with
      | 0 => (sgn, 0, 0, 0)
      | 1 => (0, sgn, 0, 0)
      | 2 => (0, 0, sgn, 0)
      | 3 => (0, 0, 0, sgn)
      | 4 => (-sgn, 0, sgn, 0)
      | _ => (0, -sgn, 0, sgn)
  (List.range 12).foldl (fun (c0, c1, c2, c3) k =>
    let (d0, d1, d2, d3) := term k
    (c0 + d0, c1 + d1, c2 + d2, c3 + d3)) (0, 0, 0, 0)

def z12Card (m : Nat) : Nat :=
  (List.range 12).foldl (fun acc k => if hasBit m k then acc + 1 else acc) 0

theorem z12_equal_size_3_3_witness :
    let A := (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 4)
    let B := (1 <<< 2) ||| (1 <<< 3) ||| (1 <<< 11)
    (A &&& B) = 0 /\
    z12No2Gon A = true /\ z12No2Gon B = true /\
    z12No3Gon A = true /\ z12No3Gon B = true /\
    z12Phi12Rem A = z12Phi12Rem B /\
    z12Card A = 3 /\ z12Card B = 3 := by
  decide

theorem z12_overlap_breaks_disjointness :
    let A := (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 4)
    let B := (1 <<< 0) ||| (1 <<< 3) ||| (1 <<< 4) ||| (1 <<< 11)
    A ≠ B /\
    (A &&& B) ≠ 0 /\
    z12No2Gon A = true /\ z12No2Gon B = true /\
    z12No3Gon A = true /\ z12No3Gon B = true /\
    z12Phi12Rem A = z12Phi12Rem B := by
  decide

#print axioms prime_power_no_nondiagonal_fiber_pair
#print axioms two_q_automatic_disjointness_and_parity
#print axioms z6_strict_valid_iff_explicit
#print axioms z6_automatic_disjointness
#print axioms z6_venn_16_cells
#print axioms z6_nonempty_stabilizer_eq_2
#print axioms z12_equal_size_3_3_witness
#print axioms z12_overlap_breaks_disjointness

end Z6AndZmCrtFiberClassification
