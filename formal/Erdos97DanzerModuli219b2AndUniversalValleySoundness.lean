/-
  Erdos97DanzerModuli219b2AndUniversalValleySoundness.lean
  Pure-Init Lean 4.36.0 Formalization for KOMUTAN-HAKEM-BLG-E9519942 (Erdos #97 / KONU-10)

  Explicit separation of proof methods:
  - Part I (Universally Quantified Symbolic Algebraic Theorems over Int, NO decide):
    * `universal_danzer_valley_identity`: for all (rB, sB, D : Int), proves the exact
      symbolic polynomial identity:
      distSq(2*A3, 2*B1) - distSq(2*B1, 2*B2) = -4*(distSq(A3, B2) - 12*D^2) - 4*distSq(B2, A2).
    * `universal_danzer_strict_valley_of_on_A3_circle`: for all (rB, sB, D : Int), proves
      that every B2 != A2 on the A3-equidistant circle forces a strict interior valley
      distSq(2*A3, 2*B1) < distSq(2*B1, 2*B2).
    * `danzer_weierstrass_to_lmfdb_219b2_identity`: for all (x, y : Int), proves the exact
      Weierstrass isomorphism between W^2 = X^3 - 14*X^2 + 108*X - 216 (X = 4*x + 6, W = 8*y + 4)
      and LMFDB minimal elliptic curve 219.b2 (y^2 + y = x^3 + x^2 + 3*x + 2).
  - Part II (Spec-Gaming Counterexamples SG-1 & SG-2, finite rfl/decide checks):
    * `sg1_star2_passes_all_9_local_turns_but_fails_fan`: {9/2} star permutation of Danzer's
      9 vertices passes all 9 consecutive-triple CCW checks yet fails fan triangulation at i=4.
    * `sg2_u_valley_open_vs_anchored_counterexample`: U-valley [5,4,3,2,3,4,5,6] has open
      plateau-safe sign changes = 1 (false unimodal) vs anchored [0]++seq++[0] sign changes = 3.
  - Part III (Finite Witness Checks via decide/rfl):
    * Exact verification on LMFDB 219.b2 of torsion (0,1) and rank-1 generator (2,4).
    * Full C(9,3) = 84 ordered-triple CCW convexity, exact max shell multiplicity = 3
      (confirming HasNEquidistantProperty 3 and NOT HasNEquidistantProperty 4), Euclidean
      non-similarity, and anchored {1, 3, 1} cyclic modality for both classical Danzer
      ([2] P_inf on 219.b2, D = 10927 * 18529) and the second Mordell-Weil witness Danzer3G
      ([3] P_inf on 219.b2, D = 3457328773 * 5503036237), plus the perturbed convex
      antipodal binary-search failure witness.
-/

namespace Erdos97DanzerModuli219b2

structure Pt where
  r : Int
  s : Int
  deriving DecidableEq, Repr

def distSq (p q : Pt) : Int :=
  3 * (p.r - q.r) * (p.r - q.r) + (p.s - q.s) * (p.s - q.s)

def crossDivSqrt3 (o p q : Pt) : Int :=
  (p.r - o.r) * (q.s - o.s) - (p.s - o.s) * (q.r - o.r)

def doublePt (p : Pt) : Pt :=
  { r := 2 * p.r, s := 2 * p.s }

def rot240x2 (p : Pt) : Pt :=
  { r := p.s - p.r, s := -3 * p.r - p.s }

def mkA2 (D : Int) : Pt := { r := D, s := -D }
def mkA3 (D : Int) : Pt := { r := 0, s := 2 * D }

/-! ## Part I: Universally Quantified Symbolic Algebraic Theorems (No `decide`) -/

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  cases x with
  | ofNat n =>
    change 0 <= Int.ofNat (n * n)
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 <= Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hx rfl)
    | succ k =>
      change Int.ofNat 0 < Int.ofNat ((k + 1) * (k + 1))
      exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))
  | negSucc k =>
    change Int.ofNat 0 < Int.ofNat ((k + 1) * (k + 1))
    exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k))

theorem distSq_pos_of_ne {p q : Pt} (hne : p ≠ q) : 0 < distSq p q := by
  unfold distSq
  have h3 : 3 * (p.r - q.r) * (p.r - q.r) = 3 * ((p.r - q.r) * (p.r - q.r)) :=
    Int.mul_assoc 3 (p.r - q.r) (p.r - q.r)
  rw [h3]
  by_cases hr : p.r = q.r
  · have hs : p.s ≠ q.s := by
      intro hseq
      apply hne
      cases p; cases q; simp only at hr hseq; subst hr; subst hseq; rfl
    have hds : p.s - q.s ≠ 0 := fun h0 => hs (Int.eq_of_sub_eq_zero h0)
    have hpos : 0 < (p.s - q.s) * (p.s - q.s) := int_sq_pos_of_ne_zero hds
    have h0r : p.r - q.r = 0 := Int.sub_eq_zero_of_eq hr
    rw [h0r]
    simpa using hpos
  · have hdr : p.r - q.r ≠ 0 := fun h0 => hr (Int.eq_of_sub_eq_zero h0)
    have hpos : 0 < (p.r - q.r) * (p.r - q.r) := int_sq_pos_of_ne_zero hdr
    have h3pos : 0 < 3 * ((p.r - q.r) * (p.r - q.r)) :=
      Int.mul_pos (Int.ofNat_lt.mpr (Nat.succ_pos 2)) hpos
    have hs_nonneg : 0 <= (p.s - q.s) * (p.s - q.s) := int_sq_nonneg (p.s - q.s)
    exact Int.lt_of_lt_of_le h3pos (Int.le_add_of_nonneg_right hs_nonneg)

theorem universal_danzer_valley_identity (rB sB D : Int) :
    distSq (doublePt (mkA3 D)) (rot240x2 { r := rB, s := sB }) -
    distSq (rot240x2 { r := rB, s := sB }) (doublePt { r := rB, s := sB }) =
    -4 * (distSq (mkA3 D) { r := rB, s := sB } - 12 * (D * D)) -
    4 * distSq { r := rB, s := sB } (mkA2 D) := by
  unfold distSq doublePt mkA3 mkA2 rot240x2
  simp only [Int.mul_zero, Int.zero_sub, Int.sub_neg]
  have expand_sq_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    rw [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_neg, Int.neg_mul, Int.neg_mul_neg, Int.mul_comm b a]
    omega
  have expand_sq_add (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    omega
  have h_neg_sq (a : Int) : -a * -a = a * a := Int.neg_mul_neg a a
  have t1 : -(sB - rB) * -(sB - rB) = sB * sB - 2 * (rB * sB) + rB * rB := by
    rw [h_neg_sq, expand_sq_sub, Int.mul_comm sB rB]
  have t2 : (2 * (2 * D) - (-3 * rB - sB)) * (2 * (2 * D) - (-3 * rB - sB)) =
      ((4 * D + 3 * rB) + sB) * ((4 * D + 3 * rB) + sB) := by
    have h : 2 * (2 * D) - (-3 * rB - sB) = (4 * D + 3 * rB) + sB := by omega
    rw [h]
  have t2b : ((4 * D + 3 * rB) + sB) * ((4 * D + 3 * rB) + sB) =
      16 * (D * D) + 24 * (rB * D) + 9 * (rB * rB) + 8 * (sB * D) + 6 * (rB * sB) + sB * sB := by
    rw [expand_sq_add (4 * D + 3 * rB) sB, expand_sq_add (4 * D) (3 * rB),
        Int.add_mul, Int.mul_assoc 4 D (4 * D), Int.mul_left_comm D 4 D,
        Int.mul_assoc 4 D (3 * rB), Int.mul_left_comm D 3 rB, Int.mul_comm D rB,
        Int.mul_assoc 3 rB (3 * rB), Int.mul_left_comm rB 3 rB,
        Int.mul_assoc 4 D sB, Int.mul_comm D sB,
        Int.mul_assoc 3 rB sB]
    omega
  have t3 : (sB - rB - 2 * rB) * (sB - rB - 2 * rB) = sB * sB - 6 * (rB * sB) + 9 * (rB * rB) := by
    have h : sB - rB - 2 * rB = sB - 3 * rB := by omega
    rw [h, expand_sq_sub sB (3 * rB),
        Int.mul_assoc 3 rB (3 * rB), Int.mul_left_comm rB 3 rB,
        Int.mul_left_comm sB 3 rB, Int.mul_comm sB rB]
    omega
  have t4 : (-3 * rB - sB - 2 * sB) * (-3 * rB - sB - 2 * sB) =
      9 * (rB * rB) + 18 * (rB * sB) + 9 * (sB * sB) := by
    have h : -3 * rB - sB - 2 * sB = -(3 * rB + 3 * sB) := by omega
    rw [h, h_neg_sq, expand_sq_add (3 * rB) (3 * sB),
        Int.mul_assoc 3 rB (3 * rB), Int.mul_left_comm rB 3 rB,
        Int.mul_assoc 3 rB (3 * sB), Int.mul_left_comm rB 3 sB,
        Int.mul_assoc 3 sB (3 * sB), Int.mul_left_comm sB 3 sB]
    omega
  have t5 : -rB * -rB = rB * rB := h_neg_sq rB
  have t6 : (2 * D - sB) * (2 * D - sB) = 4 * (D * D) - 4 * (sB * D) + sB * sB := by
    rw [expand_sq_sub (2 * D) sB,
        Int.mul_assoc 2 D (2 * D), Int.mul_left_comm D 2 D,
        Int.mul_assoc 2 D sB, Int.mul_comm D sB]
    omega
  have t7 : (rB - D) * (rB - D) = rB * rB - 2 * (rB * D) + D * D := expand_sq_sub rB D
  have t8 : (sB + D) * (sB + D) = sB * sB + 2 * (sB * D) + D * D := expand_sq_add sB D
  have a1 : 3 * -(sB - rB) * -(sB - rB) = 3 * (-(sB - rB) * -(sB - rB)) := Int.mul_assoc 3 _ _
  have a2 : 3 * (sB - rB - 2 * rB) * (sB - rB - 2 * rB) = 3 * ((sB - rB - 2 * rB) * (sB - rB - 2 * rB)) := Int.mul_assoc 3 _ _
  have a3 : 3 * -rB * -rB = 3 * (-rB * -rB) := Int.mul_assoc 3 _ _
  have a4 : 3 * (rB - D) * (rB - D) = 3 * ((rB - D) * (rB - D)) := Int.mul_assoc 3 _ _
  rw [a1, t1, t2, t2b, a2, t3, t4, a3, t5, t6, a4, t7, t8]
  omega

theorem universal_danzer_strict_valley_of_on_A3_circle
    (rB sB D : Int)
    (h_on_circle : distSq (mkA3 D) { r := rB, s := sB } = 12 * (D * D))
    (hne : ({ r := rB, s := sB } : Pt) ≠ mkA2 D) :
    distSq (doublePt (mkA3 D)) (rot240x2 { r := rB, s := sB }) <
    distSq (rot240x2 { r := rB, s := sB }) (doublePt { r := rB, s := sB }) := by
  have hid := universal_danzer_valley_identity rB sB D
  have hpos : 0 < distSq { r := rB, s := sB } (mkA2 D) := distSq_pos_of_ne hne
  rw [h_on_circle] at hid
  omega

theorem danzer_weierstrass_to_lmfdb_219b2_identity (x y : Int) :
    (8 * y + 4) * (8 * y + 4) - ((4 * x + 6) * (4 * x + 6) * (4 * x + 6) -
      14 * ((4 * x + 6) * (4 * x + 6)) + 108 * (4 * x + 6) - 216) =
    64 * ((y * y + y) - (x * (x * x) + x * x + 3 * x + 2)) := by
  have hx2 : (4 * x + 6) * (4 * x + 6) = 16 * (x * x) + 48 * x + 36 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_assoc 4 x (4 * x), Int.mul_left_comm x 4 x]
    omega
  have hx3 : (4 * x + 6) * (4 * x + 6) * (4 * x + 6) =
      64 * (x * (x * x)) + 288 * (x * x) + 432 * x + 216 := by
    rw [hx2, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_assoc 16 (x * x) (4 * x), Int.mul_left_comm (x * x) 4 x,
        Int.mul_assoc x x x,
        Int.mul_assoc 48 x (4 * x), Int.mul_left_comm x 4 x]
    omega
  have hy2 : (8 * y + 4) * (8 * y + 4) = 64 * (y * y) + 64 * y + 16 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_assoc 8 y (8 * y), Int.mul_left_comm y 8 y]
    omega
  rw [hy2, hx3, hx2]
  omega

/-! ## Part II: Spec-Gaming Counterexamples SG-1 & SG-2 -/

def sgnDiff (a b : Int) : Int :=
  if b > a then 1 else if b < a then -1 else 0

def nonzeroSigns : List Int -> List Int
  | [] => []
  | [_] => []
  | a :: b :: rest =>
      let d := sgnDiff a b
      if d == 0 then nonzeroSigns (b :: rest) else d :: nonzeroSigns (b :: rest)

def countSignFlips : List Int -> Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if x * y < 0 then 1 else 0) + countSignFlips (y :: rest)

def plateauSafeSignChanges (seq : List Int) : Nat :=
  countSignFlips (nonzeroSigns seq)

def anchoredCyclicSignChanges (seq : List Int) : Nat :=
  plateauSafeSignChanges ([0] ++ seq ++ [0])

theorem sg2_u_valley_open_vs_anchored_counterexample :
    plateauSafeSignChanges [5, 4, 3, 2, 3, 4, 5, 6] = 1 ∧
    anchoredCyclicSignChanges [5, 4, 3, 2, 3, 4, 5, 6] = 3 := by
  exact ⟨rfl, rfl⟩

/-! ## Part III: Finite Witness Checks (Explicitly via `decide` / `rfl`) -/

def onLmfdb219b2 (x y : Int) : Bool :=
  y * y + y == x * (x * x) + x * x + 3 * x + 2

theorem lmfdb_219b2_integral_generators :
    onLmfdb219b2 0 1 = true ∧ onLmfdb219b2 0 (-2) = true ∧
    onLmfdb219b2 2 4 = true ∧ onLmfdb219b2 6 16 = true := by
  decide

def danzer1Pt (i : Fin 9) : Pt :=
  match i.val with
  | 0 => ⟨-202466383, -202466383⟩
  | 1 => ⟨-8991 * 18529, -26503 * 18529⟩
  | 2 => ⟨-10753 * 10927, -44665 * 10927⟩
  | 3 => ⟨202466383, -202466383⟩
  | 4 => ⟨17747 * 18529, -235 * 18529⟩
  | 5 => ⟨27709 * 10927, 6203 * 10927⟩
  | 6 => ⟨0, 404932766⟩
  | 7 => ⟨-8756 * 18529, 26738 * 18529⟩
  | _ => ⟨-16956 * 10927, 38462 * 10927⟩

def danzer1Star2Pt (i : Fin 9) : Pt :=
  danzer1Pt ⟨(2 * i.val) % 9, Nat.mod_lt _ (by decide)⟩

theorem sg1_star2_passes_all_9_local_turns_but_fails_fan :
    (∀ i : Fin 9,
      crossDivSqrt3 (danzer1Star2Pt i)
        (danzer1Star2Pt ⟨(i.val + 1) % 9, Nat.mod_lt _ (by decide)⟩)
        (danzer1Star2Pt ⟨(i.val + 2) % 9, Nat.mod_lt _ (by decide)⟩) > 0) ∧
    crossDivSqrt3 (danzer1Star2Pt ⟨0, by decide⟩)
      (danzer1Star2Pt ⟨4, by decide⟩)
      (danzer1Star2Pt ⟨5, by decide⟩) < 0 := by
  decide

theorem danzer1_all_84_ordered_triples_ccw :
    ∀ i j k : Fin 9, i.val < j.val → j.val < k.val →
      crossDivSqrt3 (danzer1Pt i) (danzer1Pt j) (danzer1Pt k) > 0 := by
  decide

def maxShellMultiplicity (pts : Fin 9 → Pt) (i : Fin 9) : Nat :=
  let other := (List.finRange 9).filter (fun j => j != i)
  other.foldl (fun best j =>
    let d2 := distSq (pts i) (pts j)
    let cnt := other.foldl (fun c k => if distSq (pts i) (pts k) == d2 then c + 1 else c) 0
    if cnt > best then cnt else best) 0

theorem danzer1_exact_max_multiplicity_eq_3 :
    ∀ i : Fin 9, maxShellMultiplicity danzer1Pt i = 3 := by
  decide

def denB3 : Int := 3457328773
def denC3 : Int := 5503036237
def scaleD3 : Int := denB3 * denC3

def danzer3GPt (i : Fin 9) : Pt :=
  match i.val with
  | 0 => ⟨-scaleD3, -scaleD3⟩
  | 1 => ⟨-3142088748 * denC3, -7032315778 * denC3⟩
  | 2 => ⟨-4360065013 * denB3, -11318508937 * denB3⟩
  | 3 => ⟨scaleD3, -scaleD3⟩
  | 4 => ⟨5087202263 * denC3, -1196975233 * denC3⟩
  | 5 => ⟨7839286975 * denB3, -880843051 * denB3⟩
  | 6 => ⟨0, 2 * scaleD3⟩
  | 7 => ⟨-1945113515 * denC3, 8229291011 * denC3⟩
  | _ => ⟨-3479221962 * denB3, 12199351988 * denB3⟩

theorem danzer3G_all_84_ordered_triples_ccw :
    ∀ i j k : Fin 9, i.val < j.val → j.val < k.val →
      crossDivSqrt3 (danzer3GPt i) (danzer3GPt j) (danzer3GPt k) > 0 := by
  decide

theorem danzer3G_exact_max_multiplicity_eq_3 :
    ∀ i : Fin 9, maxShellMultiplicity danzer3GPt i = 3 := by
  decide

def cyclicProfile (pts : Fin 9 → Pt) (i : Fin 9) : List Int :=
  (List.finRange 8).map (fun k =>
    distSq (pts i) (pts ⟨(i.val + k.val + 1) % 9, Nat.mod_lt _ (by decide)⟩))

theorem danzer1_and_danzer3G_anchored_modality_1_3_1 :
    anchoredCyclicSignChanges (cyclicProfile danzer1Pt ⟨0, by decide⟩) = 1 ∧
    anchoredCyclicSignChanges (cyclicProfile danzer1Pt ⟨1, by decide⟩) = 3 ∧
    anchoredCyclicSignChanges (cyclicProfile danzer1Pt ⟨2, by decide⟩) = 1 ∧
    anchoredCyclicSignChanges (cyclicProfile danzer3GPt ⟨0, by decide⟩) = 1 ∧
    anchoredCyclicSignChanges (cyclicProfile danzer3GPt ⟨1, by decide⟩) = 3 ∧
    anchoredCyclicSignChanges (cyclicProfile danzer3GPt ⟨2, by decide⟩) = 1 := by
  decide

theorem danzer1_and_danzer3G_not_euclidean_similar :
    distSq (danzer1Pt ⟨1, by decide⟩) (danzer1Pt ⟨4, by decide⟩) *
      distSq (danzer3GPt ⟨0, by decide⟩) (danzer3GPt ⟨3, by decide⟩) ≠
    distSq (danzer3GPt ⟨1, by decide⟩) (danzer3GPt ⟨4, by decide⟩) *
      distSq (danzer1Pt ⟨0, by decide⟩) (danzer1Pt ⟨3, by decide⟩) := by
  decide

def danzerPerturbedPt (i : Fin 9) : Pt :=
  if i.val == 7 then
    { r := 1001 * (danzer1Pt i).r, s := 1001 * (danzer1Pt i).s }
  else
    { r := 1000 * (danzer1Pt i).r, s := 1000 * (danzer1Pt i).s }

theorem danzer_perturbed_strictly_convex_and_breaks_bsearch :
    (∀ i j k : Fin 9, i.val < j.val → j.val < k.val →
      crossDivSqrt3 (danzerPerturbedPt i) (danzerPerturbedPt j) (danzerPerturbedPt k) > 0) ∧
    distSq (danzerPerturbedPt ⟨1, by decide⟩) (danzerPerturbedPt ⟨6, by decide⟩) <
      distSq (danzerPerturbedPt ⟨1, by decide⟩) (danzerPerturbedPt ⟨5, by decide⟩) ∧
    distSq (danzerPerturbedPt ⟨1, by decide⟩) (danzerPerturbedPt ⟨5, by decide⟩) <
      distSq (danzerPerturbedPt ⟨1, by decide⟩) (danzerPerturbedPt ⟨7, by decide⟩) := by
  decide

end Erdos97DanzerModuli219b2
