/-!
# COI=0 Independent Verification & Extended Face-Locus Witnesses for C_12 (k = 6) 6-DPP over Z[sqrt(3)]
Package: FLEX-202612101451-96F060 | Account: gugilokan7 | Date: 2026-12-13
-/

namespace C12K6COI0

structure ZSqrt3 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def ZSqrt3.zero : ZSqrt3 := ⟨0, 0⟩
def ZSqrt3.one : ZSqrt3 := ⟨1, 0⟩
def ZSqrt3.sqrt3 : ZSqrt3 := ⟨0, 1⟩
def ZSqrt3.twoMinusSqrt3 : ZSqrt3 := ⟨2, -1⟩

def ZSqrt3.add (x y : ZSqrt3) : ZSqrt3 := ⟨x.a + y.a, x.b + y.b⟩
def ZSqrt3.sub (x y : ZSqrt3) : ZSqrt3 := ⟨x.a - y.a, x.b - y.b⟩
def ZSqrt3.scale (c : Int) (x : ZSqrt3) : ZSqrt3 := ⟨c * x.a, c * x.b⟩
def ZSqrt3.mul (x y : ZSqrt3) : ZSqrt3 :=
  ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Add ZSqrt3 := ⟨ZSqrt3.add⟩
instance : Sub ZSqrt3 := ⟨ZSqrt3.sub⟩
instance : Mul ZSqrt3 := ⟨ZSqrt3.mul⟩

@[simp] theorem zadd_def (x y : ZSqrt3) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
@[simp] theorem zsub_def (x y : ZSqrt3) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
@[simp] theorem zmul_def (x y : ZSqrt3) :
    x * y = ⟨x.a * y.a + 3 * x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl

def InCone3 (z : ZSqrt3) : Prop :=
  (0 ≤ z.a ∧ 0 ≤ z.b) ∨ (0 < z.a ∧ z.b < 0 ∧ 2 * (-z.b) ≤ z.a)

theorem inCone3_decomp (z : ZSqrt3) (h : InCone3 z) :
    ∃ c1 c2 c3 : Int, 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧
      z = ZSqrt3.scale c1 ZSqrt3.one + ZSqrt3.scale c2 ZSqrt3.sqrt3 +
          ZSqrt3.scale c3 ZSqrt3.twoMinusSqrt3 := by
  cases h with
  | inl h1 =>
    refine ⟨z.a, z.b, 0, h1.1, h1.2, Int.le_refl 0, ?_⟩
    cases z with | mk za zb =>
    simp only [zadd_def, ZSqrt3.scale, ZSqrt3.one, ZSqrt3.sqrt3, ZSqrt3.twoMinusSqrt3]
    congr 1 <;> omega
  | inr h2 =>
    refine ⟨z.a + 2 * z.b, 0, -z.b, ?_, Int.le_refl 0, ?_, ?_⟩
    · omega
    · omega
    · cases z with | mk za zb =>
      simp only [zadd_def, ZSqrt3.scale, ZSqrt3.one, ZSqrt3.sqrt3, ZSqrt3.twoMinusSqrt3]
      congr 1 <;> omega

theorem inCone3_strict_pos_norm (z : ZSqrt3) (h : InCone3 z) (hb : z.b < 0) :
    0 < z.a ∧ 3 * (z.b * z.b) < z.a * z.a := by
  cases h with
  | inl h1 => omega
  | inr h2 =>
    refine ⟨h2.1, ?_⟩
    have hm : 0 < -z.b := by omega
    have hge : 2 * (-z.b) ≤ z.a := h2.2.2
    have hsq1 : (2 * (-z.b)) * (2 * (-z.b)) ≤ z.a * z.a := by
      have h0 : 0 ≤ 2 * (-z.b) := by omega
      exact Int.le_trans
        (Int.mul_le_mul_of_nonneg_left hge h0)
        (Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt h2.1))
    have hneg : (-z.b) * (-z.b) = z.b * z.b := Int.neg_mul_neg z.b z.b
    have hsq2 : (2 * (-z.b)) * (2 * (-z.b)) = 4 * (z.b * z.b) := by
      have h4 : (2 * (-z.b)) * (2 * (-z.b)) = (2 * 2) * ((-z.b) * (-z.b)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (-z.b) 2 (-z.b), Int.mul_comm (-z.b) 2,
            Int.mul_assoc 2 (-z.b) (-z.b), ← Int.mul_assoc]
      rw [h4, hneg]; rfl
    have hpos_b2 : 0 < z.b * z.b := by
      rw [← hneg]; exact Int.mul_pos hm hm
    omega

theorem inCone3_add (x y : ZSqrt3) (hx : InCone3 x) (hy : InCone3 y) : InCone3 (x + y) := by
  rw [zadd_def]; simp only [InCone3]
  cases hx with
  | inl hx1 =>
    cases hy with
    | inl hy1 => left; omega
    | inr hy2 =>
      by_cases hsum : 0 ≤ x.b + y.b
      · left; omega
      · right; omega
  | inr hx2 =>
    cases hy with
    | inl hy1 =>
      by_cases hsum : 0 ≤ x.b + y.b
      · left; omega
      · right; omega
    | inr hy2 => right; omega

theorem inCone3_scale (c : Int) (hc : 0 ≤ c) (x : ZSqrt3) (hx : InCone3 x) :
    InCone3 (ZSqrt3.scale c x) := by
  simp only [InCone3, ZSqrt3.scale]
  by_cases hc0 : c = 0
  · subst hc0; left; simp
  · have hcpos : 0 < c := by omega
    cases hx with
    | inl hx1 => left; exact ⟨Int.mul_nonneg hc hx1.1, Int.mul_nonneg hc hx1.2⟩
    | inr hx2 =>
      right
      refine ⟨Int.mul_pos hcpos hx2.1, ?_, ?_⟩
      · have hp : 0 < c * (-x.b) := Int.mul_pos hcpos (by omega)
        rw [Int.mul_neg] at hp; omega
      · have h1 : c * (2 * (-x.b)) ≤ c * x.a := Int.mul_le_mul_of_nonneg_left hx2.2.2 hc
        have h2 : 2 * (-(c * x.b)) = c * (2 * (-x.b)) := by
          rw [← Int.mul_neg, ← Int.mul_assoc, Int.mul_comm 2 c, Int.mul_assoc]
        rw [h2]; exact h1

def twoCos12 (t : Nat) : ZSqrt3 :=
  match t % 12 with
  | 0 => ⟨2, 0⟩ | 1 => ⟨0, 1⟩ | 2 => ⟨1, 0⟩ | 3 => ⟨0, 0⟩
  | 4 => ⟨-1, 0⟩ | 5 => ⟨0, -1⟩ | 6 => ⟨-2, 0⟩ | 7 => ⟨0, -1⟩
  | 8 => ⟨-1, 0⟩ | 9 => ⟨0, 0⟩ | 10 => ⟨1, 0⟩ | _ => ⟨0, 1⟩

def rayCol (r d : Nat) : ZSqrt3 :=
  let m0 : ZSqrt3 := ⟨1, 0⟩
  let m1 := if r ≥ 1 then m0 + twoCos12 d else m0
  let m2 := if r ≥ 2 then m1 + twoCos12 (2 * d) else m1
  let m3 := if r ≥ 3 then m2 + twoCos12 (3 * d) else m2
  let m4 := if r ≥ 4 then m3 + twoCos12 (4 * d) else m3
  let m5 := if r ≥ 5 then m4 + twoCos12 (5 * d) else m4
  if r ≥ 6 then m5 + (if d % 2 == 0 then ⟨1, 0⟩ else ⟨-1, 0⟩) else m5

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ZSqrt3) : ZSqrt3 :=
  (a00 * (a11 * a22 - a12 * a21)) -
  (a01 * (a10 * a22 - a12 * a20)) +
  (a02 * (a10 * a21 - a11 * a20))

def laplaceSplits : List ((Nat × Nat × Nat) × (Nat × Nat × Nat) × Int) :=
  [((0,1,2),(3,4,5), 1), ((0,1,3),(2,4,5),-1), ((0,1,4),(2,3,5), 1), ((0,1,5),(2,3,4),-1),
   ((0,2,3),(1,4,5), 1), ((0,2,4),(1,3,5),-1), ((0,2,5),(1,3,4), 1), ((0,3,4),(1,2,5), 1),
   ((0,3,5),(1,2,4),-1), ((0,4,5),(1,2,3), 1), ((1,2,3),(0,4,5),-1), ((1,2,4),(0,3,5), 1),
   ((1,2,5),(0,3,4),-1), ((1,3,4),(0,2,5),-1), ((1,3,5),(0,2,4), 1), ((1,4,5),(0,2,3),-1),
   ((2,3,4),(0,1,5), 1), ((2,3,5),(0,1,4),-1), ((2,4,5),(0,1,3), 1), ((3,4,5),(0,1,2),-1)]

def det6Orb (col : Nat → ZSqrt3) (s0 s1 s2 s3 s4 s5 : Nat) : ZSqrt3 :=
  let getS : Nat → Nat
    | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => s5
  let e (i j : Nat) : ZSqrt3 := col ((getS i + 12 - getS j) % 12)
  laplaceSplits.foldl (fun acc ((c0,c1,c2),(d0,d1,d2),sgn) =>
    let top := det3 (e 0 c0) (e 0 c1) (e 0 c2) (e 1 c0) (e 1 c1) (e 1 c2) (e 2 c0) (e 2 c1) (e 2 c2)
    let bot := det3 (e 3 d0) (e 3 d1) (e 3 d2) (e 4 d0) (e 4 d1) (e 4 d2) (e 5 d0) (e 5 d1) (e 5 d2)
    acc + ZSqrt3.scale sgn (top * bot)) ZSqrt3.zero

theorem witness_ray3_dominance :
    det6Orb (rayCol 3) 0 2 4 6 8 10 = ⟨93312, 0⟩ ∧
    det6Orb (rayCol 3) 0 1 4 5 8 9 = ⟨23328, 0⟩ := by
  decide

theorem witness_maximal_face_016_tie :
    let col := fun d => rayCol 0 d + rayCol 1 d + rayCol 6 d
    det6Orb col 0 2 4 6 8 10 = ⟨13436928, 0⟩ ∧
    det6Orb col 0 1 4 5 8 9 = ⟨13436928, 0⟩ ∧
    det6Orb col 0 1 2 3 4 5 = ⟨12441600, -497664⟩ := by
  decide

theorem witness_maximal_face_456_tie :
    let col := fun d => rayCol 4 d + rayCol 5 d + rayCol 6 d
    det6Orb col 0 2 4 6 8 10 = ⟨1007769600, 0⟩ ∧
    det6Orb col 0 1 4 5 8 9 = ⟨1007769600, 0⟩ ∧
    det6Orb col 0 1 2 3 4 5 = ⟨962979840, -22394880⟩ := by
  decide

theorem witness_nonmonotone_boundary_counterexample :
    let col := fun d => (⟨1, 0⟩ : ZSqrt3) + twoCos12 d + twoCos12 (2 * d) + twoCos12 (4 * d)
    det6Orb col 0 2 4 6 8 10 = ⟨0, 0⟩ ∧
    det6Orb col 0 1 3 5 8 10 = ⟨41472, 20736⟩ := by
  decide

#print axioms inCone3_decomp
#print axioms inCone3_strict_pos_norm
#print axioms inCone3_add
#print axioms inCone3_scale
#print axioms witness_ray3_dominance
#print axioms witness_maximal_face_016_tie
#print axioms witness_maximal_face_456_tie
#print axioms witness_nonmonotone_boundary_counterexample

end C12K6COI0
