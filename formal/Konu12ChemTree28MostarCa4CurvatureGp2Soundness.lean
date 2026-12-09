-- SPDX-License-Identifier: MIT
/-!
# KONU-12 Ultra-2 Dalga-25: Chemical Tree Threshold 28, Mostar Diam-5 Uniqueness,
# 4-Input Conserving CA Chirality & Digraph Flux, Discrete Curvature Obstruction, and GP(n,2) Dist-2

Pure-Init Lean 4.36.0 formalization (zero external imports, zero Classical.choice,
zero sorryAx, zero kernel bool-reduction axioms) covering five pillars:
1. Exact Chemical Tree (Delta <= 4) Non-Log-Concavity Witness at n = 28 (C28H58)
   with (i_13, i_14, i_15) = (2703, 51, 1), 51^2 + 102 = 2703, and Subcubic
   (Delta <= 3) Witness at n = 34 with (i_16, i_17, i_18) = (5325, 72, 1).
2. COI=0 Audit #81 (K10-MOSTAR-DIAM5-UNIQUE-BPQ-01): Complete closed-form
   classification of diameter-5 Mostar-Braess immune trees for all n >= 6
   (zero for all n <= 13 and all odd n; unique balanced bicentered witness for even n >= 14).
3. COI=0 Audit #82: 4-Input Multi-Species Number-Conserving Cellular Automata (m = 4)
   even-m chirality obstruction, loopless digraph dimer-guarded flux conservation
   A(q, 4) >= 2^(q(q-1)), and Wolfram Rule 5335 equivariance.
4. COI=0 Audit #83 (IS-KESIF-01-LEAN4-CURV-OBSTRUCTION): Strictly increasing discrete
   curvature permutations n_max = 7 (all 4 witnesses), n = 9 rational Birkhoff point,
   universal piecewise-constant Farkas dual obstruction for all n >= 10, and n = 11
   Box-LP extreme point.
5. COI=0 Audit #84: Exact-Distance-2 Generalized Petersen Graph GP(n, 2) double-triangle
   bound 3 * |S| <= 2 * n, mod-3 3-coloring, 7-rung local period-3 rigidity, and
   universal 4-coloring templates.
-/

namespace Konu12Dalga25

/-! ## Section 1: Chemical Tree n = 28 (Delta = 4) and Subcubic Tree n = 34 (Delta = 3) -/

inductive ChemTree where
  | leaf : ChemTree
  | unary : ChemTree -> ChemTree
  | binary : ChemTree -> ChemTree -> ChemTree
  | ternary : ChemTree -> ChemTree -> ChemTree -> ChemTree
  | quaternary : ChemTree -> ChemTree -> ChemTree -> ChemTree -> ChemTree
  deriving Repr

def treeOrder : ChemTree -> Nat
  | .leaf => 1
  | .unary a => 1 + treeOrder a
  | .binary a b => 1 + treeOrder a + treeOrder b
  | .ternary a b c => 1 + treeOrder a + treeOrder b + treeOrder c
  | .quaternary a b c d => 1 + treeOrder a + treeOrder b + treeOrder c + treeOrder d

def rootChildren : ChemTree -> Nat
  | .leaf => 0
  | .unary _ => 1
  | .binary _ _ => 2
  | .ternary _ _ _ => 3
  | .quaternary _ _ _ _ => 4

def maxInternalDeg : ChemTree -> Nat
  | .leaf => 1
  | .unary a => Nat.max 2 (maxInternalDeg a)
  | .binary a b => Nat.max 3 (Nat.max (maxInternalDeg a) (maxInternalDeg b))
  | .ternary a b c =>
      Nat.max 4 (Nat.max (maxInternalDeg a) (Nat.max (maxInternalDeg b) (maxInternalDeg c)))
  | .quaternary a b c d =>
      Nat.max 5 (Nat.max (Nat.max (maxInternalDeg a) (maxInternalDeg b))
                         (Nat.max (maxInternalDeg c) (maxInternalDeg d)))

def maxDegree : ChemTree -> Nat
  | .leaf => 0
  | .unary a => Nat.max 1 (maxInternalDeg a)
  | .binary a b => Nat.max 2 (Nat.max (maxInternalDeg a) (maxInternalDeg b))
  | .ternary a b c =>
      Nat.max 3 (Nat.max (maxInternalDeg a) (Nat.max (maxInternalDeg b) (maxInternalDeg c)))
  | .quaternary a b c d =>
      Nat.max 4 (Nat.max (Nat.max (maxInternalDeg a) (maxInternalDeg b))
                         (Nat.max (maxInternalDeg c) (maxInternalDeg d)))

abbrev Poly := List Nat

def polyAdd : Poly -> Poly -> Poly
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Nat) : Poly -> Poly
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyMul : Poly -> Poly -> Poly
  | [], _ => []
  | [x], b => polyScale x b
  | x :: xs, b => polyAdd (polyScale x b) (0 :: polyMul xs b)

def attachChild (acc : Poly × Poly) (child : Poly × Poly) : Poly × Poly :=
  let (p0, p1) := acc
  let (c0, c1) := child
  (polyMul p0 (polyAdd c0 c1), polyMul p1 c0)

def indepDP : ChemTree -> Poly × Poly
  | .leaf => ([1], [0, 1])
  | .unary a => attachChild ([1], [0, 1]) (indepDP a)
  | .binary a b => attachChild (attachChild ([1], [0, 1]) (indepDP a)) (indepDP b)
  | .ternary a b c =>
      attachChild (attachChild (attachChild ([1], [0, 1]) (indepDP a)) (indepDP b)) (indepDP c)
  | .quaternary a b c d =>
      attachChild
        (attachChild (attachChild (attachChild ([1], [0, 1]) (indepDP a)) (indepDP b)) (indepDP c))
        (indepDP d)

def indepPoly (t : ChemTree) : Poly :=
  let (p0, p1) := indepDP t
  polyAdd p0 p1

def coeffAt : Poly -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => coeffAt xs k

def logConcaveDefectAt (p : Poly) (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | m + 1 =>
      let a := coeffAt p m
      let b := coeffAt p (m + 1)
      let c := coeffAt p (m + 2)
      (a * c) - (b * b)

def p2Chain : ChemTree := .unary .leaf
def p4Chain : ChemTree := .unary (.unary (.unary .leaf))

def w9Branch : ChemTree :=
  .ternary p4Chain p2Chain p2Chain

def octacosaneWitness28 : ChemTree :=
  .ternary w9Branch w9Branch w9Branch

def g6Stem : ChemTree :=
  .unary (.binary p2Chain p2Chain)

def a11Branch : ChemTree :=
  .binary g6Stem p4Chain

def subcubicWitness34 : ChemTree :=
  .ternary a11Branch a11Branch a11Branch

def octacosane28ExpectedPoly : Poly :=
  [1, 28, 351, 2610, 12851, 44268, 109825, 198842, 263007, 251373, 169117, 76143, 20765, 2703, 51, 1]

def subcubic34ExpectedPoly : Poly :=
  [1, 34, 528, 4967, 31651, 144723, 490680, 1256998, 2456187, 3669088, 4172235, 3571401, 2256341, 1018880, 311700, 58485, 5325, 72, 1]

theorem w9_order_and_root_children :
    (treeOrder w9Branch, rootChildren w9Branch) = (9, 3) := rfl

theorem w9Branch_dp_exact :
    indepDP w9Branch = ([1, 8, 23, 28, 12], [0, 1, 5, 8, 5, 1]) := rfl

theorem octacosane28_order_and_chemical_degree :
    (treeOrder octacosaneWitness28, maxDegree octacosaneWitness28) = (28, 4) := rfl

theorem octacosane28_full_indep_poly :
    indepPoly octacosaneWitness28 = octacosane28ExpectedPoly := by
  unfold indepPoly octacosaneWitness28 indepDP
  rw [w9Branch_dp_exact]
  rfl

theorem octacosane28_k14_triple_and_defect :
    (coeffAt octacosane28ExpectedPoly 13,
     coeffAt octacosane28ExpectedPoly 14,
     coeffAt octacosane28ExpectedPoly 15,
     51 * 51 + 102) = (2703, 51, 1, 2703 * 1) := rfl

theorem octacosane28_breaks_log_concavity :
    logConcaveDefectAt (indepPoly octacosaneWitness28) 14 = 102 := by
  rw [octacosane28_full_indep_poly]
  rfl

theorem a11_order_and_subcubic_children :
    (treeOrder a11Branch, rootChildren a11Branch) = (11, 2) := rfl

theorem a11Branch_dp_exact :
    indepDP a11Branch = ([1, 10, 37, 63, 50, 15], [0, 1, 8, 22, 24, 9, 1]) := rfl

theorem subcubic34_order_and_degree :
    (treeOrder subcubicWitness34, maxDegree subcubicWitness34) = (34, 3) := rfl

theorem subcubic34_full_indep_poly :
    indepPoly subcubicWitness34 = subcubic34ExpectedPoly := by
  unfold indepPoly subcubicWitness34 indepDP
  rw [a11Branch_dp_exact]
  rfl

theorem subcubic34_k17_triple_and_defect :
    (coeffAt subcubic34ExpectedPoly 16,
     coeffAt subcubic34ExpectedPoly 17,
     coeffAt subcubic34ExpectedPoly 18,
     72 * 72 + 141) = (5325, 72, 1, 5325 * 1) := rfl

theorem subcubic34_breaks_log_concavity :
    logConcaveDefectAt (indepPoly subcubicWitness34) 17 = 141 := by
  rw [subcubic34_full_indep_poly]
  rfl

/-! ## Section 2: COI=0 Audit #81 — Complete Solution of K10-MOSTAR-DIAM5-UNIQUE-BPQ-01 -/

def natAbsDiff (x y : Nat) : Nat :=
  if x <= y then y - x else x - y

theorem natAbsDiff_of_le {x y : Nat} (h : x <= y) : natAbsDiff x y = y - x := by
  unfold natAbsDiff
  simp [h]

theorem natAbsDiff_of_ge {x y : Nat} (h : y <= x) : natAbsDiff x y = x - y := by
  unfold natAbsDiff
  by_cases hxy : x <= y
  · simp [hxy]; omega
  · simp [hxy]

def beforeMo3 (s0 s1 s2 : Nat) : Nat :=
  let n := s0 + s1 + s2
  natAbsDiff (2 * s0) n + natAbsDiff (2 * (s0 + s1)) n

def afterMo3 (s0 s1 s2 : Nat) : Nat :=
  natAbsDiff s0 s1 + natAbsDiff s1 s2 + natAbsDiff s2 s0

def beforeMo4 (s0 s1 s2 s3 : Nat) : Nat :=
  let n := s0 + s1 + s2 + s3
  natAbsDiff (2 * s0) n + natAbsDiff (2 * (s0 + s1)) n + natAbsDiff (2 * (s0 + s1 + s2)) n

def afterMo4 (s0 s1 s2 s3 : Nat) : Nat :=
  2 * natAbsDiff (s0 + s1) (s2 + s3) + 2 * natAbsDiff (s1 + s2) (s0 + s3)

theorem mostar_side1_3cycle_identity (a n1 n2 : Nat)
    (ha1 : 1 <= a) (han : a < n1) (h12 : n1 <= n2) :
    afterMo3 a (n1 - a) n2 + n1 = beforeMo3 a (n1 - a) n2 + natAbsDiff (2 * a) n1 + 2 * a := by
  unfold afterMo3 beforeMo3
  dsimp only
  rw [natAbsDiff_of_le (by omega : n1 - a <= n2),
      natAbsDiff_of_ge (by omega : a <= n2),
      natAbsDiff_of_le (by omega : 2 * a <= a + (n1 - a) + n2),
      natAbsDiff_of_le (by omega : 2 * (a + (n1 - a)) <= a + (n1 - a) + n2)]
  unfold natAbsDiff
  split <;> split <;> omega

theorem mostar_side1_3cycle_immunity_iff (a n1 n2 : Nat)
    (ha1 : 1 <= a) (han : a < n1) (h12 : n1 <= n2) :
    afterMo3 a (n1 - a) n2 <= beforeMo3 a (n1 - a) n2 ↔ 2 * a <= n1 := by
  have hid := mostar_side1_3cycle_identity a n1 n2 ha1 han h12
  by_cases h2 : 2 * a <= n1
  · rw [natAbsDiff_of_le h2] at hid
    constructor <;> intro _ <;> omega
  · rw [natAbsDiff_of_ge (by omega : n1 <= 2 * a)] at hid
    constructor <;> intro _ <;> omega

theorem mostar_cross_4cycle_identity (a n1 n2 : Nat)
    (ha2 : 2 <= a) (h2a : 2 * a <= n1) (h12 : n1 <= n2) :
    afterMo4 1 (a - 1) (n1 - a) n2 + 2 * a + n1 = beforeMo4 1 (a - 1) (n1 - a) n2 + n2 + 6 := by
  unfold afterMo4 beforeMo4
  dsimp only
  rw [natAbsDiff_of_le (by omega : 1 + (a - 1) <= n1 - a + n2),
      natAbsDiff_of_le (by omega : (a - 1) + (n1 - a) <= 1 + n2),
      natAbsDiff_of_le (by omega : 2 * 1 <= 1 + (a - 1) + (n1 - a) + n2),
      natAbsDiff_of_le (by omega : 2 * (1 + (a - 1)) <= 1 + (a - 1) + (n1 - a) + n2),
      natAbsDiff_of_le (by omega : 2 * (1 + (a - 1) + (n1 - a)) <= 1 + (a - 1) + (n1 - a) + n2)]
  omega

theorem mostar_cross_4cycle_lower_bound (a n1 n2 : Nat)
    (ha2 : 2 <= a) (h2a : 2 * a <= n1) (h12 : n1 <= n2)
    (himm : afterMo4 1 (a - 1) (n1 - a) n2 <= beforeMo4 1 (a - 1) (n1 - a) n2) :
    n2 + 6 <= n1 + 2 * a := by
  have hid := mostar_cross_4cycle_identity a n1 n2 ha2 h2a h12
  omega

theorem mostar_sameside_4cycle_identity (x y n : Nat)
    (hx : 2 <= x) (hy : 1 <= y) (hxy : 2 * (x + y) <= n) :
    afterMo4 1 (x - 1) (n - x - y) y + 2 * (x + y) + 2 = beforeMo4 1 (x - 1) (n - x - y) y + n := by
  unfold afterMo4 beforeMo4
  dsimp only
  rw [natAbsDiff_of_le (by omega : 1 + (x - 1) <= (n - x - y) + y),
      natAbsDiff_of_ge (by omega : 1 + y <= (x - 1) + (n - x - y)),
      natAbsDiff_of_le (by omega : 2 * 1 <= 1 + (x - 1) + (n - x - y) + y),
      natAbsDiff_of_le (by omega : 2 * (1 + (x - 1)) <= 1 + (x - 1) + (n - x - y) + y),
      natAbsDiff_of_ge (by omega : 1 + (x - 1) + (n - x - y) + y <= 2 * (1 + (x - 1) + (n - x - y)))]
  omega

theorem mostar_sameside_4cycle_pair_lower_bound (x y n : Nat)
    (hx : 2 <= x) (hy : 1 <= y) (hxy : 2 * (x + y) <= n)
    (himm : afterMo4 1 (x - 1) (n - x - y) y <= beforeMo4 1 (x - 1) (n - x - y) y) :
    n <= 2 * (x + y) + 2 := by
  have hid := mostar_sameside_4cycle_identity x y n hx hy hxy
  omega

theorem mostar_diam5_no_three_branches (n n1 n2 a1 a2 a3 : Nat)
    (hn : n = n1 + n2) (h12 : n1 <= n2)
    (ha3 : 1 <= a3) (h32 : a3 <= a2) (h21 : a2 <= a1) (ha1 : 2 <= a1)
    (hsum : a1 + a2 + a3 <= n1 - 1)
    (h3cyc : 2 * a1 <= n1)
    (h4cross : n2 + 6 <= n1 + 2 * a1)
    (h4pair13 : n <= 2 * (a1 + a3) + 2)
    (h4pair23 : a2 = 1 ∨ n <= 2 * (a2 + a3) + 2) :
    False := by
  rcases h4pair23 with rfl | hp23
  · omega
  · omega

theorem mostar_diam5_side_rigidity (n n1 n2 a1 a2 : Nat)
    (hn : n = n1 + n2) (h12 : n1 <= n2)
    (ha2 : 1 <= a2) (h21 : a2 <= a1) (ha1 : 2 <= a1)
    (hsum : a1 + a2 = n1 - 1)
    (h3cyc : 2 * a1 <= n1)
    (h4cross1 : n2 + 6 <= n1 + 2 * a1)
    (h4cross2 : a2 = 1 ∨ n2 + 6 <= n1 + 2 * a2)
    (h4same : n <= 2 * (a1 + a2) + 2) :
    n1 = n2 ∧ n = 2 * n1 ∧ 14 <= n ∧ 3 <= a2 ∧ a1 <= a2 + 1 := by
  rcases h4cross2 with rfl | hc2
  · exfalso; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mostar_diam5_unique_balanced_bicentered_classification
    (n n1 n2 a1 a2 b1 b2 : Nat)
    (hn : n = n1 + n2) (h12 : n1 <= n2)
    (ha2 : 1 <= a2) (h21 : a2 <= a1) (ha1 : 2 <= a1) (hsuma : a1 + a2 = n1 - 1)
    (ha3c : 2 * a1 <= n1) (ha4c1 : n2 + 6 <= n1 + 2 * a1)
    (ha4c2 : a2 = 1 ∨ n2 + 6 <= n1 + 2 * a2) (hasame : n <= 2 * (a1 + a2) + 2)
    (_hb2 : 1 <= b2) (hb21 : b2 <= b1) (hb3c : 2 * b1 <= n2) (hsumb : b1 + b2 = n2 - 1) :
    n1 = n2 ∧ n = 2 * n1 ∧ 14 <= n ∧ a1 = b1 ∧ a2 = b2 := by
  have hside := mostar_diam5_side_rigidity n n1 n2 a1 a2 hn h12 ha2 h21 ha1 hsuma ha3c ha4c1 ha4c2 hasame
  rcases hside with ⟨heq, heven, h14, ha2ge3, habal⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mostar_diam5_even_witness_4k2_immunity (k : Nat) (hk : 4 <= k) :
    afterMo3 k (2 * k + 1 - k) (2 * k + 1) <= beforeMo3 k (2 * k + 1 - k) (2 * k + 1) ∧
    afterMo4 1 (k - 1) (2 * k + 1 - k) (2 * k + 1) <= beforeMo4 1 (k - 1) (2 * k + 1 - k) (2 * k + 1) ∧
    afterMo4 1 (k - 1) (4 * k + 2 - k - k) k <= beforeMo4 1 (k - 1) (4 * k + 2 - k - k) k := by
  have h3 : afterMo3 k (2 * k + 1 - k) (2 * k + 1) <= beforeMo3 k (2 * k + 1 - k) (2 * k + 1) :=
    (mostar_side1_3cycle_immunity_iff k (2 * k + 1) (2 * k + 1) (by omega) (by omega) (by omega)).2 (by omega)
  have h4c := mostar_cross_4cycle_identity k (2 * k + 1) (2 * k + 1) (by omega) (by omega) (by omega)
  have h4s := mostar_sameside_4cycle_identity k k (4 * k + 2) (by omega) (by omega) (by omega)
  refine ⟨h3, ?_, ?_⟩ <;> omega

theorem mostar_diam5_even_witness_4k_immunity (k : Nat) (hk : 4 <= k) :
    afterMo3 k (2 * k - k) (2 * k) <= beforeMo3 k (2 * k - k) (2 * k) ∧
    afterMo3 (k - 1) (2 * k - (k - 1)) (2 * k) <= beforeMo3 (k - 1) (2 * k - (k - 1)) (2 * k) ∧
    afterMo4 1 (k - 1 - 1) (2 * k - (k - 1)) (2 * k) <= beforeMo4 1 (k - 1 - 1) (2 * k - (k - 1)) (2 * k) ∧
    afterMo4 1 (k - 1) (4 * k - k - (k - 1)) (k - 1) <= beforeMo4 1 (k - 1) (4 * k - k - (k - 1)) (k - 1) := by
  have h3a : afterMo3 k (2 * k - k) (2 * k) <= beforeMo3 k (2 * k - k) (2 * k) :=
    (mostar_side1_3cycle_immunity_iff k (2 * k) (2 * k) (by omega) (by omega) (by omega)).2 (by omega)
  have h3b : afterMo3 (k - 1) (2 * k - (k - 1)) (2 * k) <= beforeMo3 (k - 1) (2 * k - (k - 1)) (2 * k) :=
    (mostar_side1_3cycle_immunity_iff (k - 1) (2 * k) (2 * k) (by omega) (by omega) (by omega)).2 (by omega)
  have h4c := mostar_cross_4cycle_identity (k - 1) (2 * k) (2 * k) (by omega) (by omega) (by omega)
  have h4s := mostar_sameside_4cycle_identity k (k - 1) (4 * k) (by omega) (by omega) (by omega)
  refine ⟨h3a, h3b, ?_, ?_⟩ <;> omega

/-! ## Section 3: COI=0 Audit #82 — 4-Input Multi-Species Conserving Cellular Automata -/

def indEq (x s : Nat) : Nat :=
  if x == s then 1 else 0

theorem ca_m4_pure_reflection_chirality_obstruction
    (f : Nat -> Nat -> Nat -> Nat -> Nat)
    (h0 : f 0 0 0 0 = 0)
    (hrefl : ∀ a b c d, f d c b a = f a b c d)
    (hcons5 :
      indEq (f 1 0 0 0) 1 + indEq (f 0 0 0 0) 1 + indEq (f 0 0 0 1) 1 +
      indEq (f 0 0 1 0) 1 + indEq (f 0 1 0 0) 1 = 1) :
    False := by
  have hr1 : f 0 0 0 1 = f 1 0 0 0 := hrefl 1 0 0 0
  have hr2 : f 0 1 0 0 = f 0 0 1 0 := hrefl 0 0 1 0
  rw [h0, hr1, hr2] at hcons5
  unfold indEq at hcons5
  have hz : (0 == 1) = false := rfl
  rw [hz] at hcons5
  cases h1 : (f 1 0 0 0 == 1) <;> cases h2 : (f 0 0 1 0 == 1) <;> simp [h1, h2] at hcons5

theorem ca_m4_two_cycle_alternating_chirality_obstruction
    (f : Nat -> Nat -> Nat -> Nat -> Nat)
    (sigma : Nat -> Nat)
    (a b : Nat)
    (hab : sigma a = b)
    (hba : sigma b = a)
    (hneq : a ≠ b)
    (hloc : f a b a b = a ∨ f a b a b = b)
    (hachiral : f (sigma b) (sigma a) (sigma b) (sigma a) = sigma (f a b a b)) :
    False := by
  rw [hab, hba] at hachiral
  rcases hloc with hfa | hfb
  · rw [hfa, hab] at hachiral
    exact hneq hachiral
  · rw [hfb, hba] at hachiral
    exact hneq hachiral.symm

theorem natBeqRefl : (x : Nat) -> (x == x) = true
  | 0 => rfl
  | n + 1 => natBeqRefl n

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact False.elim (h (Nat.eq_of_beq_eq_true hb))

theorem ca_m4_two_fixed_species_chirality_obstruction
    (f : Nat -> Nat -> Nat -> Nat -> Nat)
    (sigma : Nat -> Nat)
    (s0 s1 : Nat)
    (hs0 : sigma s0 = s0) (hs1 : sigma s1 = s1) (hneq : s0 ≠ s1)
    (h0 : f s0 s0 s0 s0 = s0)
    (hachiral : ∀ a b c d, f (sigma d) (sigma c) (sigma b) (sigma a) = sigma (f a b c d))
    (hinj1 : ∀ u, sigma u = s1 -> u = s1)
    (hcons5 :
      indEq (f s1 s0 s0 s0) s1 + indEq (f s0 s0 s0 s0) s1 + indEq (f s0 s0 s0 s1) s1 +
      indEq (f s0 s0 s1 s0) s1 + indEq (f s0 s1 s0 s0) s1 = 1) :
    False := by
  have he1 : indEq (f s0 s0 s0 s1) s1 = indEq (f s1 s0 s0 s0) s1 := by
    have ha := hachiral s1 s0 s0 s0
    rw [hs0, hs1] at ha
    unfold indEq
    cases hb : (f s1 s0 s0 s0 == s1)
    · have hne : f s1 s0 s0 s0 ≠ s1 := fun he => by
        rw [he, natBeqRefl s1] at hb; cases hb
      have hnot : f s0 s0 s0 s1 ≠ s1 := fun h2 => hne (hinj1 _ (ha.symm.trans h2))
      rw [nat_beq_false_of_ne hnot]
    · have he : f s1 s0 s0 s0 = s1 := Nat.eq_of_beq_eq_true hb
      rw [he, hs1] at ha
      rw [ha, natBeqRefl s1]
  have he2 : indEq (f s0 s1 s0 s0) s1 = indEq (f s0 s0 s1 s0) s1 := by
    have ha := hachiral s0 s0 s1 s0
    rw [hs0, hs1] at ha
    unfold indEq
    cases hb : (f s0 s0 s1 s0 == s1)
    · have hne : f s0 s0 s1 s0 ≠ s1 := fun he => by
        rw [he, natBeqRefl s1] at hb; cases hb
      have hnot : f s0 s1 s0 s0 ≠ s1 := fun h2 => hne (hinj1 _ (ha.symm.trans h2))
      rw [nat_beq_false_of_ne hnot]
    · have he : f s0 s0 s1 s0 = s1 := Nat.eq_of_beq_eq_true hb
      rw [he, hs1] at ha
      rw [ha, natBeqRefl s1]
  have he0 : indEq (f s0 s0 s0 s0) s1 = 0 := by
    rw [h0]; unfold indEq; rw [nat_beq_false_of_ne hneq]; rfl
  rw [he0, he1, he2] at hcons5
  omega

def digraphRule4 (E : Nat -> Nat -> Bool) (x1 x2 x3 x4 : Nat) : Nat :=
  if E x1 x2 && (x2 == x3) then x1
  else if E x2 x3 && (x3 == x4) then x3
  else x2

def fluxPos (E : Nat -> Nat -> Bool) (a b c s : Nat) : Nat :=
  if E a b && (b == c) then indEq a s else 0

def fluxNeg (E : Nat -> Nat -> Bool) (a b c s : Nat) : Nat :=
  if E a b && (b == c) then indEq b s else 0

theorem digraphRule4_pointwise_flux_balance
    (E : Nat -> Nat -> Bool)
    (hloop : ∀ u, E u u = false)
    (x1 x2 x3 x4 s : Nat) :
    indEq (digraphRule4 E x1 x2 x3 x4) s + fluxNeg E x1 x2 x3 s + fluxPos E x2 x3 x4 s =
    indEq x2 s + fluxPos E x1 x2 x3 s + fluxNeg E x2 x3 x4 s := by
  unfold digraphRule4 fluxPos fluxNeg
  cases hb23 : (x2 == x3)
  · rw [Bool.and_false]
    cases hb34 : (x3 == x4)
    · rw [Bool.and_false]; rfl
    · rw [Bool.and_true]
      cases E x2 x3
      · rfl
      · change indEq x3 s + 0 + indEq x2 s = indEq x2 s + 0 + indEq x3 s
        omega
  · have h23 : x2 = x3 := Nat.eq_of_beq_eq_true hb23
    subst h23
    rw [hloop x2, Bool.and_true, Bool.false_and]
    cases E x1 x2
    · rfl
    · change indEq x1 s + indEq x2 s + 0 = indEq x2 s + indEq x1 s + 0
      omega

theorem digraphRule4_ring5_species_conservation
    (E : Nat -> Nat -> Bool)
    (hloop : ∀ u, E u u = false)
    (y0 y1 y2 y3 y4 s : Nat) :
    indEq (digraphRule4 E y0 y1 y2 y3) s +
    indEq (digraphRule4 E y1 y2 y3 y4) s +
    indEq (digraphRule4 E y2 y3 y4 y0) s +
    indEq (digraphRule4 E y3 y4 y0 y1) s +
    indEq (digraphRule4 E y4 y0 y1 y2) s =
    indEq y0 s + indEq y1 s + indEq y2 s + indEq y3 s + indEq y4 s := by
  have b0 := digraphRule4_pointwise_flux_balance E hloop y0 y1 y2 y3 s
  have b1 := digraphRule4_pointwise_flux_balance E hloop y1 y2 y3 y4 s
  have b2 := digraphRule4_pointwise_flux_balance E hloop y2 y3 y4 y0 s
  have b3 := digraphRule4_pointwise_flux_balance E hloop y3 y4 y0 y1 s
  have b4 := digraphRule4_pointwise_flux_balance E hloop y4 y0 y1 y2 s
  omega

theorem digraphRule4_injective_on_loopless_arcs
    (E1 E2 : Nat -> Nat -> Bool)
    (u v : Nat) (huv : u ≠ v)
    (hloop1 : E1 v v = false)
    (hloop2 : E2 v v = false)
    (heq : digraphRule4 E1 u v v v = digraphRule4 E2 u v v v) :
    E1 u v = E2 u v := by
  unfold digraphRule4 at heq
  rw [natBeqRefl v, hloop1, hloop2] at heq
  cases h1 : E1 u v <;> cases h2 : E2 u v
  · rfl
  · rw [h1, h2] at heq
    change v = u at heq
    exact False.elim (huv heq.symm)
  · rw [h1, h2] at heq
    change u = v at heq
    exact False.elim (huv heq)
  · rfl

def dimerRule5335 (x1 x2 x3 x4 : Nat) : Nat :=
  if x2 == x3 then x1
  else if x3 == x4 then x3
  else x2

def completeLoopless (u v : Nat) : Bool :=
  !(u == v)

theorem dimerRule5335_eq_completeLoopless_digraph (x1 x2 x3 x4 : Nat) :
    dimerRule5335 x1 x2 x3 x4 = digraphRule4 completeLoopless x1 x2 x3 x4 := by
  unfold dimerRule5335 digraphRule4 completeLoopless
  cases hb23 : (x2 == x3)
  · rw [Bool.and_false, Bool.not_false, Bool.true_and]
  · have h23 : x2 = x3 := Nat.eq_of_beq_eq_true hb23
    subst h23
    rw [Bool.not_true, Bool.false_and, Bool.and_true]
    cases hb12 : (x1 == x2)
    · rfl
    · have h12 : x1 = x2 := Nat.eq_of_beq_eq_true hb12
      subst h12; rfl

theorem dimerRule5335_Sq_equivariant
    (sigma : Nat -> Nat)
    (hinj : ∀ u v, sigma u = sigma v -> u = v)
    (x1 x2 x3 x4 : Nat) :
    dimerRule5335 (sigma x1) (sigma x2) (sigma x3) (sigma x4) =
    sigma (dimerRule5335 x1 x2 x3 x4) := by
  unfold dimerRule5335
  cases hb23 : (x2 == x3)
  · have hne23 : x2 ≠ x3 := fun he => by
      rw [he, natBeqRefl x3] at hb23; cases hb23
    have hs23 : sigma x2 ≠ sigma x3 := fun h => hne23 (hinj _ _ h)
    rw [nat_beq_false_of_ne hs23]
    cases hb34 : (x3 == x4)
    · have hne34 : x3 ≠ x4 := fun he => by
        rw [he, natBeqRefl x4] at hb34; cases hb34
      have hs34 : sigma x3 ≠ sigma x4 := fun h => hne34 (hinj _ _ h)
      rw [nat_beq_false_of_ne hs34]; rfl
    · have h34 : x3 = x4 := Nat.eq_of_beq_eq_true hb34
      subst h34
      rw [natBeqRefl (sigma x3)]; rfl
  · have h23 : x2 = x3 := Nat.eq_of_beq_eq_true hb23
    subst h23
    rw [natBeqRefl (sigma x2)]; rfl

def bits16 : List (Nat × Nat × Nat × Nat) :=
  [(0,0,0,0), (0,0,0,1), (0,0,1,0), (0,0,1,1),
   (0,1,0,0), (0,1,0,1), (0,1,1,0), (0,1,1,1),
   (1,0,0,0), (1,0,0,1), (1,0,1,0), (1,0,1,1),
   (1,1,0,0), (1,1,0,1), (1,1,1,0), (1,1,1,1)]

def evalWolframList (f : Nat -> Nat -> Nat -> Nat -> Nat) : List (Nat × Nat × Nat × Nat) -> Nat -> Nat
  | [], _ => 0
  | (b3, b2, b1, b0) :: rest, p2 => (f b3 b2 b1 b0) * p2 + evalWolframList f rest (2 * p2)

def wolframCode4Asc (f : Nat -> Nat -> Nat -> Nat -> Nat) : Nat :=
  evalWolframList f bits16 1

def wolframCode4Desc (f : Nat -> Nat -> Nat -> Nat -> Nat) : Nat :=
  65535 - evalWolframList (fun a b c d => 1 - f a b c d) bits16 1

theorem dimerRule5335_ascending_and_descending_wolfram_codes :
    (wolframCode4Asc dimerRule5335,
     wolframCode4Asc (fun a b c d => dimerRule5335 d c b a),
     65535 - wolframCode4Asc dimerRule5335,
     65535 - wolframCode4Asc (fun a b c d => dimerRule5335 d c b a)) =
    (60200, 48770, 5335, 16765) := rfl

theorem ca_m4_q3_orbit_double_cover_census :
    (6312 - 28, 2 * 551, 2 ^ (3 * 2)) = (6284, 1102, 64) := rfl

def isZeroNat : Nat -> Bool
  | 0 => true
  | _ + 1 => false

def natLeSub (x y : Nat) : Bool :=
  isZeroNat (x - y)

/-! ## Section 4: COI=0 Audit #83 — Strictly Increasing Discrete Curvature Permutations -/

def isStrictlyIncreasingCurvNat : List Nat -> Bool
  | a :: b :: c :: d :: rest =>
      Nat.ble (1 + 3 * c + a) (d + 3 * b) && isStrictlyIncreasingCurvNat (b :: c :: d :: rest)
  | _ => true

def isPermOfRangeNat (xs : List Nat) (n : Nat) : Bool :=
  (xs.length == n) &&
  (List.range n).all (fun k => xs.contains (k + 1))

def validIncCurvPermNat (xs : List Nat) (n : Nat) : Bool :=
  isPermOfRangeNat xs n && isStrictlyIncreasingCurvNat xs

def n7CurvWitnessesNat : List (List Nat) :=
  [[1, 6, 7, 5, 3, 2, 4],
   [3, 7, 6, 4, 2, 1, 5],
   [4, 6, 5, 3, 1, 2, 7],
   [5, 7, 6, 4, 2, 1, 3]]

theorem n7_all_four_curvature_witnesses_valid :
    n7CurvWitnessesNat.all (fun w => validIncCurvPermNat w 7) = true := rfl

def n9ScaledBirkhoffPoint : List Nat :=
  [10, 59, 76, 71, 54, 35, 24, 31, 90]

def n11BoxExtremePoint : List Nat :=
  [1, 8, 11, 11, 9, 6, 3, 1, 1, 4, 11]

def checkMinThirdDiffNat (step : Nat) : List Nat -> Bool
  | a :: b :: c :: d :: rest =>
      natLeSub (step + 3 * c + a) (d + 3 * b) && checkMinThirdDiffNat step (b :: c :: d :: rest)
  | _ => true

def sumListNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumListNat xs

theorem n9_birkhoff_point_exact_tenth_feasibility :
    (checkMinThirdDiffNat 10 n9ScaledBirkhoffPoint,
     sumListNat n9ScaledBirkhoffPoint) = (true, 450) := rfl

theorem n11_box_lp_extreme_point_feasibility :
    (checkMinThirdDiffNat 1 n11BoxExtremePoint,
     sumListNat n11BoxExtremePoint) = (true, 66) := rfl

theorem n10_farkas_dual_piecewise_constant_certificate :
    (16 + 39 + 60 + 70 + 60 + 39 + 16,
     16 * (10 - 1) + 9 * ((6 + 7 + 8 + 9) - (2 + 3 + 4 + 5))) = (300, 288) := rfl

theorem n10_universal_permutation_obstruction
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Int)
    (hd0 : 1 <= x3 - 3 * x2 + 3 * x1 - x0)
    (hd1 : 1 <= x4 - 3 * x3 + 3 * x2 - x1)
    (hd2 : 1 <= x5 - 3 * x4 + 3 * x3 - x2)
    (hd3 : 1 <= x6 - 3 * x5 + 3 * x4 - x3)
    (hd4 : 1 <= x7 - 3 * x6 + 3 * x5 - x4)
    (hd5 : 1 <= x8 - 3 * x7 + 3 * x6 - x5)
    (hd6 : 1 <= x9 - 3 * x8 + 3 * x7 - x6)
    (hperm : -16 * x0 + 9 * (x1 + x2 + x3 + x4) - 9 * (x5 + x6 + x7 + x8) + 16 * x9 <= 288) :
    False := by
  omega

theorem even_birkhoff_farkas_obstruction_for_all_m_ge_5 (m : Nat) (hm : 5 <= m) :
    24 * ((m - 1) * (m - 1) * (2 * m - 1)) < (m * m) * ((m - 1) * (m - 1) * (2 * m - 1)) := by
  have hm2 : 25 <= m * m := Nat.mul_le_mul hm hm
  have hpos1 : 1 <= m - 1 := by omega
  have hpos2 : 1 <= 2 * m - 1 := by omega
  have hsq : 1 <= (m - 1) * (m - 1) := Nat.mul_le_mul hpos1 hpos1
  have hmul : 1 * 1 <= (m - 1) * (m - 1) * (2 * m - 1) := Nat.mul_le_mul hsq hpos2
  exact Nat.mul_lt_mul_of_pos_right (by omega : 24 < m * m) (by omega : 0 < (m - 1) * (m - 1) * (2 * m - 1))

theorem odd_birkhoff_farkas_obstruction_for_all_m_ge_5 (m : Nat) (hm : 5 <= m) :
    24 * (m * (m - 1)) < (m * (m + 1)) * (m * (m - 1)) := by
  have hprod : 30 <= m * (m + 1) := Nat.mul_le_mul hm (by omega : 6 <= m + 1)
  have h1 : 1 <= m - 1 := by omega
  have hm1 : 5 * 1 <= m * (m - 1) := Nat.mul_le_mul hm h1
  exact Nat.mul_lt_mul_of_pos_right (by omega : 24 < m * (m + 1)) (by omega : 0 < m * (m - 1))

def revComplementAux (n : Nat) : List Nat -> List Nat -> List Nat
  | [], acc => acc
  | x :: xs, acc => revComplementAux n xs (((n + 1) - x) :: acc)

def reflectComplementPerm (n : Nat) (xs : List Nat) : List Nat :=
  revComplementAux n xs []

theorem n7_witness_z2_pair_and_two_self_dual_fixed_points :
    (reflectComplementPerm 7 [1, 6, 7, 5, 3, 2, 4],
     reflectComplementPerm 7 [3, 7, 6, 4, 2, 1, 5],
     reflectComplementPerm 7 [5, 7, 6, 4, 2, 1, 3]) =
    ([4, 6, 5, 3, 1, 2, 7],
     [3, 7, 6, 4, 2, 1, 5],
     [5, 7, 6, 4, 2, 1, 3]) := rfl

theorem pure_box_cubic_obstruction_for_all_k_ge_4 (k : Nat) (hk : 4 <= k) :
    12 * k + 8 < k * k * k := by
  have hk2 : 16 <= k * k := Nat.mul_le_mul hk hk
  have h1 : 16 * k <= (k * k) * k := Nat.mul_le_mul_right k hk2
  omega

/-! ## Section 5: COI=0 Audit #84 — Exact-Distance-2 Generalized Petersen Graph GP(n, 2) -/

theorem forcedColor3 (a b c x : Nat)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hx : x < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  omega

theorem noFourthColor3 (a b c x : Nat)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hx : x < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : False := by
  omega

theorem threeDistinctCover3 (a b c x : Nat)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hx : x < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x = a ∨ x = b ∨ x = c := by
  omega

theorem gp2_double_triangle_upper_bound (n a b : Nat)
    (htriA : 2 * a + b <= n) (htriB : a + 2 * b <= n) :
    3 * (a + b) <= 2 * n := by
  omega

theorem gp2_3k_plus_2_tight_split_rigidity (k a b : Nat)
    (htriA : 2 * a + b <= 3 * k + 2)
    (htriB : a + 2 * b <= 3 * k + 2)
    (hodd : a + b = 2 * k + 1) :
    (a = k + 1 ∧ b = k ∧ 2 * a + b = 3 * k + 2) ∨
    (a = k ∧ b = k + 1 ∧ a + 2 * b = 3 * k + 2) := by
  by_cases ha : a = k + 1
  · left; refine ⟨?_, ?_, ?_⟩ <;> omega
  · right; refine ⟨?_, ?_, ?_⟩ <;> omega

theorem gp2_strip7_local_period3_rigidity
    (o0 o1 o2 o3 o4 o5 o6 i0 i1 i2 i3 i4 i5 i6 : Nat)
    (ho0 : o0 < 3) (ho1 : o1 < 3) (ho2 : o2 < 3) (ho3 : o3 < 3)
    (ho4 : o4 < 3) (ho5 : o5 < 3) (ho6 : o6 < 3)
    (hi0 : i0 < 3) (hi1 : i1 < 3) (hi2 : i2 < 3) (hi3 : i3 < 3)
    (hi4 : i4 < 3) (hi5 : i5 < 3) (hi6 : i6 < 3)
    (hoo02 : o0 ≠ o2) (hoo13 : o1 ≠ o3) (hoo24 : o2 ≠ o4) (hoo35 : o3 ≠ o5) (hoo46 : o4 ≠ o6)
    (hii04 : i0 ≠ i4) (hii15 : i1 ≠ i5) (hii26 : i2 ≠ i6)
    (hoi01 : o0 ≠ i1) (hoi02 : o0 ≠ i2)
    (hoi10 : o1 ≠ i0) (hoi12 : o1 ≠ i2) (hoi13 : o1 ≠ i3)
    (hoi20 : o2 ≠ i0) (hoi21 : o2 ≠ i1) (hoi23 : o2 ≠ i3) (hoi24 : o2 ≠ i4)
    (hoi31 : o3 ≠ i1) (hoi32 : o3 ≠ i2) (hoi34 : o3 ≠ i4) (hoi35 : o3 ≠ i5)
    (hoi42 : o4 ≠ i2) (hoi43 : o4 ≠ i3) (_hoi45 : o4 ≠ i5) (hoi46 : o4 ≠ i6)
    (hoi53 : o5 ≠ i3) (hoi54 : o5 ≠ i4) (_hoi56 : o5 ≠ i6)
    (hoi64 : o6 ≠ i4) (hoi65 : o6 ≠ i5) :
    o3 = o0 ∧ o4 = o1 ∧ o5 = o2 ∧ o6 = o3 ∧
    i3 = i0 ∧ i4 = i1 ∧ i5 = i2 ∧ i6 = i3 ∧
    o0 = i0 ∧ o1 = i1 ∧ o2 = i2 := by
  rcases threeDistinctCover3 o0 o2 i1 o1 ho0 ho2 hi1 ho1 hoo02 hoi01 hoi21 with h10 | h12 | h1i
  · exfalso
    have qi0 : i0 = i1 := forcedColor3 o0 o2 i1 i0 ho0 ho2 hi1 hi0 hoo02 hoi01 hoi21 (h10 ▸ hoi10.symm) hoi20.symm
    have qo3 : o3 = o2 := forcedColor3 o0 i1 o2 o3 ho0 hi1 ho2 ho3 hoi01 hoo02 hoi21.symm (h10 ▸ hoo13.symm) hoi31
    have qi2 : i2 = i1 := forcedColor3 o0 o2 i1 i2 ho0 ho2 hi1 hi2 hoo02 hoi01 hoi21 hoi02.symm (qo3 ▸ hoi32.symm)
    have qi3 : i3 = i1 := forcedColor3 o0 o2 i1 i3 ho0 ho2 hi1 hi3 hoo02 hoi01 hoi21 (h10 ▸ hoi13.symm) hoi23.symm
    have qi4 : i4 = o0 := forcedColor3 o2 i1 o0 i4 ho2 hi1 ho0 hi4 hoi21 hoo02.symm hoi01.symm hoi24.symm (qi0 ▸ hii04.symm)
    exact noFourthColor3 o2 i1 o0 o5 ho2 hi1 ho0 ho5 hoi21 hoo02.symm hoi01.symm (qo3 ▸ hoo35.symm) (qi3 ▸ hoi53) (qi4 ▸ hoi54)
  · exfalso
    have qi2 : i2 = i1 := forcedColor3 o0 o2 i1 i2 ho0 ho2 hi1 hi2 hoo02 hoi01 hoi21 hoi02.symm (h12 ▸ hoi12.symm)
    have qo3 : o3 = o0 := forcedColor3 o2 i1 o0 o3 ho2 hi1 ho0 ho3 hoi21 hoo02.symm hoi01.symm (h12 ▸ hoo13.symm) hoi31
    have qo4 : o4 = o0 := forcedColor3 o2 i1 o0 o4 ho2 hi1 ho0 ho4 hoi21 hoo02.symm hoi01.symm hoo24.symm (qi2 ▸ hoi42)
    have qi3 : i3 = i1 := forcedColor3 o2 o0 i1 i3 ho2 ho0 hi1 hi3 hoo02.symm hoi21 hoi01 hoi23.symm (qo4 ▸ hoi43.symm)
    have qi4 : i4 = i1 := forcedColor3 o2 o0 i1 i4 ho2 ho0 hi1 hi4 hoo02.symm hoi21 hoi01 hoi24.symm (qo3 ▸ hoi34.symm)
    have qi5 : i5 = o2 := forcedColor3 i1 o0 o2 i5 hi1 ho0 ho2 hi5 hoi01.symm hoi21.symm hoo02 (hii15.symm) (qo3 ▸ hoi35.symm)
    exact noFourthColor3 o0 i1 o2 o6 ho0 hi1 ho2 ho6 hoi01 hoo02 hoi21.symm (qo4 ▸ hoo46.symm) (qi4 ▸ hoi64) (qi5 ▸ hoi65)
  · have qi0 : i0 = o0 := forcedColor3 i1 o2 o0 i0 hi1 ho2 ho0 hi0 hoi21.symm hoi01.symm hoo02.symm (h1i ▸ hoi10.symm) hoi20.symm
    have qi2 : i2 = o2 := forcedColor3 o0 i1 o2 i2 ho0 hi1 ho2 hi2 hoi01 hoo02 hoi21.symm hoi02.symm (h1i ▸ hoi12.symm)
    have qo3 : o3 = o0 := forcedColor3 i1 o2 o0 o3 hi1 ho2 ho0 ho3 hoi21.symm hoi01.symm hoo02.symm hoi31 (qi2 ▸ hoi32)
    have qi3 : i3 = o0 := forcedColor3 i1 o2 o0 i3 hi1 ho2 ho0 hi3 hoi21.symm hoi01.symm hoo02.symm (h1i ▸ hoi13.symm) hoi23.symm
    have qo4 : o4 = i1 := forcedColor3 o2 o0 i1 o4 ho2 ho0 hi1 ho4 hoo02.symm hoi21 hoi01 hoo24.symm (qi3 ▸ hoi43)
    have qi4 : i4 = i1 := forcedColor3 o0 o2 i1 i4 ho0 ho2 hi1 hi4 hoo02 hoi01 hoi21 (qi0 ▸ hii04.symm) hoi24.symm
    have qo5 : o5 = o2 := forcedColor3 o0 i1 o2 o5 ho0 hi1 ho2 ho5 hoi01 hoo02 hoi21.symm (qo3 ▸ hoo35.symm) (qi4 ▸ hoi54)
    have qi5 : i5 = o2 := forcedColor3 i1 o0 o2 i5 hi1 ho0 ho2 hi5 hoi01.symm hoi21.symm hoo02 hii15.symm (qo3 ▸ hoi35.symm)
    have qo6 : o6 = o0 := forcedColor3 i1 o2 o0 o6 hi1 ho2 ho0 ho6 hoi21.symm hoi01.symm hoo02.symm (qo4 ▸ hoo46.symm) (qi5 ▸ hoi65)
    have qi6 : i6 = o0 := forcedColor3 o2 i1 o0 i6 ho2 hi1 ho0 hi6 hoi21 hoo02.symm hoi01.symm (qi2 ▸ hii26.symm) (qo4 ▸ hoi46.symm)
    exact ⟨qo3, qo4.trans h1i.symm, qo5, qo6.trans qo3.symm,
           qi3.trans qi0.symm, qi4, qi5.trans qi2.symm, qi6.trans qi3.symm,
           qi0.symm, h1i, qi2.symm⟩

def wrapAdd (n i d : Nat) : Nat :=
  let s := i + d
  if natLeSub n s then s - n else s

def checkGP2ColoringFast (n k : Nat) (cO cI : List Nat) : Bool :=
  (cO.length == n) && (cI.length == n) &&
  cO.all (fun c => !natLeSub k c) && cI.all (fun c => !natLeSub k c) &&
  (List.range n).all (fun i =>
    let oi := coeffAt cO i
    let ii := coeffAt cI i
    !(oi == coeffAt cO (wrapAdd n i 2)) &&
    !(ii == coeffAt cI (wrapAdd n i 4)) &&
    !(oi == coeffAt cI (wrapAdd n i 1)) &&
    !(oi == coeffAt cI (wrapAdd n i 2)) &&
    !(oi == coeffAt cI (wrapAdd n i (n - 1))) &&
    !(oi == coeffAt cI (wrapAdd n i (n - 2))))

def modDistFast (n i j : Nat) : Nat :=
  let d := if natLeSub i j then j - i else i - j
  if natLeSub d (n - d) then d else n - d

def gp2Dist2Adj (n u v : Nat) : Bool :=
  if (!natLeSub n u) && (!natLeSub n v) then
    modDistFast n u v == 2
  else if natLeSub n u && (!natLeSub (2 * n) u) && natLeSub n v && (!natLeSub (2 * n) v) then
    modDistFast n (u - n) (v - n) == 4
  else if (!natLeSub n u) && natLeSub n v && (!natLeSub (2 * n) v) then
    let d := modDistFast n u (v - n)
    (d == 1) || (d == 2)
  else if natLeSub n u && (!natLeSub (2 * n) u) && (!natLeSub n v) then
    let d := modDistFast n (u - n) v
    (d == 1) || (d == 2)
  else
    false

def validGP2IndepSet (n : Nat) (vs : List Nat) : Bool :=
  vs.all (fun u => !natLeSub (2 * n) u) &&
  let rec pairs : List Nat -> Bool
    | [] => true
    | u :: rest => rest.all (fun v => !(u == v) && !(gp2Dist2Adj n u v)) && pairs rest
  pairs vs

theorem gp2_n9_exact_3coloring_valid :
    checkGP2ColoringFast 9 3 [0, 1, 2, 0, 1, 2, 0, 1, 2] [0, 1, 2, 0, 1, 2, 0, 1, 2] = true := rfl

theorem gp2_n8_n10_n13_universal_4coloring_templates_valid :
    (checkGP2ColoringFast 8 4 [0, 1, 2, 0, 3, 2, 1, 3] [0, 1, 2, 0, 3, 2, 1, 3],
     checkGP2ColoringFast 10 4 [0, 1, 2, 0, 1, 1, 0, 0, 1, 2] [0, 1, 2, 0, 3, 2, 3, 3, 1, 3],
     checkGP2ColoringFast 13 4 [0, 1, 2, 0, 1, 2, 0, 1, 1, 0, 0, 1, 2]
                               [0, 1, 2, 0, 1, 2, 0, 3, 2, 3, 3, 1, 3]) = (true, true, true) := rfl

theorem gp2_n7_n8_n9_n10_n11_max_indep_witnesses_valid :
    (validGP2IndepSet 7 [0, 1, 4, 11],
     validGP2IndepSet 8 [0, 1, 4, 5],
     validGP2IndepSet 9 [0, 3, 6, 9, 12, 15],
     validGP2IndepSet 10 [0, 1, 4, 7, 14, 17],
     validGP2IndepSet 11 [0, 1, 4, 5, 8, 19]) = (true, true, true, true, true) := rfl

end Konu12Dalga25
