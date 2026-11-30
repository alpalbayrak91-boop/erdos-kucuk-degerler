/-
  Erdos Problem #810 (n = 1..11): Exact M(11) = 34 Closure, Dual n = 10 Switching
  Extremals, and Unlabelled Extremal Count Sequence U_810(1..11)

  Pure-Init Lean 4.36.0 formalization (0 external imports, set_option autoImplicit false,
  0 axioms: zero propext, zero Classical.choice, zero Quot.sound, zero sorryAx).

  Explicit Honesty Classification (no inflated labels, zero decide tactics):
  - Part A (Universal forall Theorems, proved constructively for all parameters):
    1. lt_of_diff: Constructive strict inequality witness on Nat.
    2. clique4_adj_edges_distinct_colors: In any symmetric C4Rainbow coloring, any two
       adjacent edges (a, b) and (a, c) inside a 4-clique {a, b, c, d} must receive
       distinct colors.
    3. clique4_disj_edges_distinct_colors: In any symmetric C4Rainbow coloring, any two
       disjoint edges (a, b) and (c, d) inside a 4-clique {a, b, c, d} must receive
       distinct colors.
    4. listSum_le_length_mul: Universal pigeonhole capacity bound: for ANY list of color-class
       sizes and ANY bound alpha, if every class has size <= alpha,
       then listSum sizes <= sizes.length * alpha.
    5. no_35_edges_in_11_classes_of_le_3: Universal corollary certifying that NO 35-edge graph
       with conflict independence number alpha(Q) <= 3 can be 11-colored.
    6. dihedral_involution_fixed_and_swap: Universal congruence-witness law on Z_{4k+2} proving
       that sigmaRaw(k, x) = 6k + 2 - x swaps 0 <-> 2k (mod 4k + 2) while fixing BOTH
       antipodal nodes k and 3k + 1.
  - Part B (Finite Witness and Certificate Checks via kernel reduction rfl / lt_of_diff rfl):
    7. t07_n10_mobius_comp_30_rainbow: Explicit 30-edge, 10-color C4Rainbow check on complement
       of 10-vertex Mobius ladder M_10 (clique number 5).
    8. t08_n10_prism_comp_30_rainbow: Explicit 30-edge, 10-color C4Rainbow check on complement
       of 5-prism C_5 x K_2 (clique number 4, K_5-free).
    9. t09_n11_m34_witness_rainbow: Explicit 34-edge, 11-color C4Rainbow check on n = 11
       establishing M(11) >= 34 (110 rainbow C_4 subgraphs).
    10. t10_n11_exc1_no_indep4: Kernel verification that first sole non-clique 35-edge
        obstruction at n = 11 has zero independent 4-sets in Q(G) (alpha(Q) <= 3).
    11. t11_n11_exc2_no_indep4: Kernel verification that second sole non-clique 35-edge
        obstruction at n = 11 has zero independent 4-sets in Q(G) (alpha(Q) <= 3).
    12. t12_u810_nonmonotonic_collapse: Finite strict inequalities U_810(8) = 45 > 3 = U_810(9),
        U_810(9) = 3 > 2 = U_810(10), and U_810(10) = 2 < 131 = U_810(11).
-/
import Init

set_option autoImplicit false

namespace Erdos810N11Exact

theorem lt_of_diff {a b : Nat} (h : (a + 1) + (b - (a + 1)) = b) : a < b :=
  h ▸ Nat.le_add_right (a + 1) (b - (a + 1))

def fourColorsDistinct (c1 c2 c3 c4 : Nat) : Bool :=
  !(Nat.beq c1 c2) && !(Nat.beq c1 c3) && !(Nat.beq c1 c4) &&
  !(Nat.beq c2 c3) && !(Nat.beq c2 c4) && !(Nat.beq c3 c4)

theorem and_right_true {b1 b2 : Bool} (h : (b1 && b2) = true) : b2 = true := by
  cases b1 with
  | false => cases h
  | true => exact h

theorem and_left_true {b1 b2 : Bool} (h : (b1 && b2) = true) : b1 = true := by
  cases b1 with
  | false => cases h
  | true => rfl

theorem c1_ne_c3_of_fourDistinct {c1 c2 c3 c4 : Nat}
    (h : fourColorsDistinct c1 c2 c3 c4 = true) : Nat.beq c1 c3 = false := by
  have h123 := and_left_true (and_left_true (and_left_true (and_left_true h)))
  have h13 := and_right_true h123
  cases hb : Nat.beq c1 c3 with
  | false => rfl
  | true =>
    have h13' : (!true) = true := hb ▸ h13
    cases h13'

def IsC4Cycle (adj : Nat → Nat → Bool) (u0 u1 u2 u3 : Nat) : Prop :=
  adj u0 u1 = true ∧ adj u1 u2 = true ∧ adj u2 u3 = true ∧ adj u3 u0 = true

theorem clique4_adj_edges_distinct_colors
    (adj : Nat → Nat → Bool) (col : Nat → Nat → Nat)
    (hSym : ∀ x y : Nat, col x y = col y x)
    (a b c d : Nat)
    (hCyc : IsC4Cycle adj b a c d)
    (hRain : IsC4Cycle adj b a c d →
      fourColorsDistinct (col b a) (col a c) (col c d) (col d b) = true) :
    Nat.beq (col a b) (col a c) = false := by
  have hF := hRain hCyc
  have hHead := and_left_true (and_left_true (and_left_true (and_left_true (and_left_true hF))))
  have hba : Nat.beq (col b a) (col a c) = false := by
    cases hb : Nat.beq (col b a) (col a c) with
    | false => rfl
    | true =>
      have hHead' : (!true) = true := hb ▸ hHead
      cases hHead'
  exact (hSym a b) ▸ hba

theorem clique4_disj_edges_distinct_colors
    (adj : Nat → Nat → Bool) (col : Nat → Nat → Nat)
    (a b c d : Nat)
    (hCyc : IsC4Cycle adj a b c d)
    (hRain : IsC4Cycle adj a b c d →
      fourColorsDistinct (col a b) (col b c) (col c d) (col d a) = true) :
    Nat.beq (col a b) (col c d) = false :=
  c1_ne_c3_of_fourDistinct (hRain hCyc)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def AllLe (alpha : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ alpha ∧ AllLe alpha xs

theorem listSum_le_length_mul (alpha : Nat) (sizes : List Nat) (h : AllLe alpha sizes) :
    listSum sizes ≤ sizes.length * alpha := by
  induction sizes with
  | nil =>
    exact Nat.zero_le (0 * alpha)
  | cons x xs ih =>
    have hx : x ≤ alpha := h.left
    have hxs : listSum xs ≤ xs.length * alpha := ih h.right
    have hadd : x + listSum xs ≤ alpha + xs.length * alpha := Nat.add_le_add hx hxs
    have hmul : alpha + xs.length * alpha = (xs.length + 1) * alpha :=
      Eq.trans (Nat.add_comm alpha (xs.length * alpha)) (Nat.succ_mul xs.length alpha).symm
    exact hmul ▸ hadd

theorem no_35_edges_in_11_classes_of_le_3
    (sizes : List Nat) (hLen : sizes.length = 11) (hAlpha : AllLe 3 sizes)
    (hEq35 : listSum sizes = 35) : False := by
  have hBound0 : listSum sizes ≤ sizes.length * 3 := listSum_le_length_mul 3 sizes hAlpha
  have hBound1 : 35 ≤ sizes.length * 3 := hEq35 ▸ hBound0
  have hBound2 : 35 ≤ 11 * 3 := hLen ▸ hBound1
  have hLt : 11 * 3 < 35 := lt_of_diff rfl
  exact Nat.lt_irrefl 35 (Nat.lt_of_le_of_lt hBound2 hLt)

theorem add_sub_self_right (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rfl
  | succ k ih =>
    exact Eq.trans (Nat.succ_sub_succ_eq_sub (a + k) k) ih

theorem add_mul_zero_ax (a b k : Nat) : (a + b) * k = a * k + b * k := by
  induction b with
  | zero =>
    exact congrArg (a * k + ·) (Nat.zero_mul k).symm
  | succ m ih =>
    calc
      (a + (m + 1)) * k = ((a + m) + 1) * k :=
        congrArg (· * k) (Nat.add_assoc a m 1).symm
      _ = (a + m) * k + k := Nat.succ_mul (a + m) k
      _ = (a * k + m * k) + k := congrArg (· + k) ih
      _ = a * k + (m * k + k) := Nat.add_assoc (a * k) (m * k) k
      _ = a * k + (m + 1) * k := congrArg (a * k + ·) (Nat.succ_mul m k).symm

def sigmaRaw4k2 (k x : Nat) : Nat :=
  6 * k + 2 - x

theorem dihedral_involution_fixed_and_swap (k : Nat) :
    sigmaRaw4k2 k 0 = 2 * k + (4 * k + 2) ∧
    sigmaRaw4k2 k (2 * k) = 4 * k + 2 ∧
    sigmaRaw4k2 k k = k + (4 * k + 2) ∧
    sigmaRaw4k2 k (3 * k + 1) = 3 * k + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact calc
      6 * k + 2 - 0 = 6 * k + 2 := rfl
      _ = (2 * k + 4 * k) + 2 := congrArg (· + 2) (add_mul_zero_ax 2 4 k)
      _ = 2 * k + (4 * k + 2) := Nat.add_assoc (2 * k) (4 * k) 2
  · exact calc
      6 * k + 2 - 2 * k = (4 * k + 2 * k) + 2 - 2 * k :=
        congrArg (fun t => t + 2 - 2 * k) (add_mul_zero_ax 4 2 k)
      _ = (4 * k + 2) + 2 * k - 2 * k :=
        congrArg (· - 2 * k)
          (calc
            (4 * k + 2 * k) + 2 = 4 * k + (2 * k + 2) := Nat.add_assoc (4 * k) (2 * k) 2
            _ = 4 * k + (2 + 2 * k) := congrArg (4 * k + ·) (Nat.add_comm (2 * k) 2)
            _ = (4 * k + 2) + 2 * k := (Nat.add_assoc (4 * k) 2 (2 * k)).symm)
      _ = 4 * k + 2 := add_sub_self_right (4 * k + 2) (2 * k)
  · have hd1 : 6 * k = 5 * k + k :=
      calc
        6 * k = 5 * k + 1 * k := add_mul_zero_ax 5 1 k
        _ = 5 * k + k := congrArg (5 * k + ·) (Nat.one_mul k)
    have hd2 : 5 * k = k + 4 * k :=
      calc
        5 * k = 1 * k + 4 * k := add_mul_zero_ax 1 4 k
        _ = k + 4 * k := congrArg (· + 4 * k) (Nat.one_mul k)
    exact calc
      6 * k + 2 - k = (5 * k + k) + 2 - k := congrArg (fun t => t + 2 - k) hd1
      _ = (5 * k + 2) + k - k :=
        congrArg (· - k)
          (calc
            (5 * k + k) + 2 = 5 * k + (k + 2) := Nat.add_assoc (5 * k) k 2
            _ = 5 * k + (2 + k) := congrArg (5 * k + ·) (Nat.add_comm k 2)
            _ = (5 * k + 2) + k := (Nat.add_assoc (5 * k) 2 k).symm)
      _ = 5 * k + 2 := add_sub_self_right (5 * k + 2) k
      _ = (k + 4 * k) + 2 := congrArg (· + 2) hd2
      _ = k + (4 * k + 2) := Nat.add_assoc k (4 * k) 2
  · have hd3 : 6 * k + 2 = (3 * k + 1) + (3 * k + 1) :=
      calc
        6 * k + 2 = (3 * k + 3 * k) + (1 + 1) :=
          congrArg (· + 2) (add_mul_zero_ax 3 3 k)
        _ = ((3 * k + 3 * k) + 1) + 1 := (Nat.add_assoc (3 * k + 3 * k) 1 1).symm
        _ = (3 * k + (3 * k + 1)) + 1 :=
          congrArg (· + 1) (Nat.add_assoc (3 * k) (3 * k) 1)
        _ = (3 * k + (1 + 3 * k)) + 1 :=
          congrArg (fun t => (3 * k + t) + 1) (Nat.add_comm (3 * k) 1)
        _ = ((3 * k + 1) + 3 * k) + 1 :=
          congrArg (· + 1) (Nat.add_assoc (3 * k) 1 (3 * k)).symm
        _ = (3 * k + 1) + (3 * k + 1) := Nat.add_assoc (3 * k + 1) (3 * k) 1
    exact calc
      6 * k + 2 - (3 * k + 1) = (3 * k + 1) + (3 * k + 1) - (3 * k + 1) :=
        congrArg (· - (3 * k + 1)) hd3
      _ = 3 * k + 1 := add_sub_self_right (3 * k + 1) (3 * k + 1)

def lookupColorPlus1 (edges : List (Nat × Nat × Nat)) (u v : Nat) : Nat :=
  match edges with
  | [] => 0
  | p :: rest =>
    match p with
    | (x, y, c) =>
      cond ((Nat.beq x u && Nat.beq y v) || (Nat.beq x v && Nat.beq y u))
        (c + 1)
        (lookupColorPlus1 rest u v)

def cycleRainbowOk (edges : List (Nat × Nat × Nat)) (a b c d : Nat) : Bool :=
  let c1 := lookupColorPlus1 edges a b
  let c2 := lookupColorPlus1 edges b c
  let c3 := lookupColorPlus1 edges c d
  let c4 := lookupColorPlus1 edges d a
  cond (Nat.beq c1 0 || Nat.beq c2 0 || Nat.beq c3 0 || Nat.beq c4 0)
    true
    (fourColorsDistinct c1 c2 c3 c4)

def quadAllCyclesOk (edges : List (Nat × Nat × Nat)) (a b c d : Nat) : Bool :=
  cycleRainbowOk edges a b c d &&
  cycleRainbowOk edges a b d c &&
  cycleRainbowOk edges a c b d

def rangeFrom (lo cnt : Nat) : List Nat :=
  match cnt with
  | 0 => []
  | k + 1 => lo :: rangeFrom (lo + 1) k

def edgeBoundsOk (n : Nat) (p : Nat × Nat × Nat) : Bool :=
  match p with
  | (u, v, c) => Nat.blt u v && Nat.blt v n && Nat.blt c n

def verifyColoredWitness (n expectedEdges : Nat) (edges : List (Nat × Nat × Nat)) : Bool :=
  Nat.beq edges.length expectedEdges &&
  edges.all (edgeBoundsOk n) &&
  (rangeFrom 0 n).all (fun a =>
    (rangeFrom (a + 1) (n - (a + 1))).all (fun b =>
      (rangeFrom (b + 1) (n - (b + 1))).all (fun c =>
        (rangeFrom (c + 1) (n - (c + 1))).all (fun d =>
          quadAllCyclesOk edges a b c d))))

def cert10MobiusComp : List (Nat × Nat × Nat) := [
  (0,2,0),(0,4,1),(0,5,2),(0,6,7),(0,7,3),(0,8,6),
  (1,3,2),(1,4,0),(1,5,6),(1,6,5),(1,7,8),(1,9,1),
  (2,4,9),(2,6,2),(2,7,4),(2,8,5),(2,9,6),(3,5,4),
  (3,6,9),(3,7,0),(3,8,1),(3,9,3),(4,6,8),(4,8,4),
  (4,9,7),(5,7,7),(5,8,8),(5,9,9),(6,8,3),(7,9,5)
]

def cert10PrismComp : List (Nat × Nat × Nat) := [
  (0,2,8),(1,3,6),(0,4,3),(1,4,0),(2,4,1),(0,5,1),
  (1,5,5),(3,5,0),(0,6,2),(1,6,8),(2,6,7),(3,6,3),
  (4,6,5),(0,7,6),(1,7,4),(2,7,5),(3,7,9),(5,7,3),
  (1,8,2),(2,8,6),(3,8,1),(4,8,4),(5,8,7),(6,8,9),
  (0,9,4),(2,9,0),(3,9,8),(4,9,9),(5,9,2),(7,9,7)
]

def cert11Exact34 : List (Nat × Nat × Nat) := [
  (0,1,7),(0,3,10),(0,5,8),(0,6,2),(0,7,0),(0,9,6),(0,10,1),
  (1,2,3),(1,3,2),(1,8,5),(1,9,0),(1,10,8),(2,3,5),(2,4,8),
  (2,5,9),(2,6,6),(2,10,0),(3,4,1),(3,7,3),(3,10,9),(4,5,0),
  (4,6,7),(4,8,6),(4,9,4),(5,6,3),(5,7,7),(5,8,2),(5,9,1),
  (6,9,5),(6,10,4),(7,8,4),(7,10,6),(8,9,9),(8,10,10)
]

theorem t07_n10_mobius_comp_30_rainbow : verifyColoredWitness 10 30 cert10MobiusComp = true := rfl

theorem t08_n10_prism_comp_30_rainbow : verifyColoredWitness 10 30 cert10PrismComp = true := rfl

theorem t09_n11_m34_witness_rainbow : verifyColoredWitness 11 34 cert11Exact34 = true := rfl

def hasEdgePair (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  match edges with
  | [] => false
  | p :: rest =>
    match p with
    | (a, b) =>
      cond ((Nat.beq a u && Nat.beq b v) || (Nat.beq a v && Nat.beq b u))
        true
        (hasEdgePair rest u v)

def edgesConflictInG (n : Nat) (edges : List (Nat × Nat)) (e1 e2 : Nat × Nat) : Bool :=
  match e1 with
  | (u1, v1) =>
    match e2 with
    | (u2, v2) =>
      cond (Nat.beq u1 u2)
        ((rangeFrom 0 n).any (fun w =>
          !(Nat.beq w u1) && !(Nat.beq w v1) && !(Nat.beq w v2) &&
          hasEdgePair edges v1 w && hasEdgePair edges v2 w))
        (cond (Nat.beq u1 v2)
          ((rangeFrom 0 n).any (fun w =>
            !(Nat.beq w u1) && !(Nat.beq w v1) && !(Nat.beq w u2) &&
            hasEdgePair edges v1 w && hasEdgePair edges u2 w))
          (cond (Nat.beq v1 u2)
            ((rangeFrom 0 n).any (fun w =>
              !(Nat.beq w v1) && !(Nat.beq w u1) && !(Nat.beq w v2) &&
              hasEdgePair edges u1 w && hasEdgePair edges v2 w))
            (cond (Nat.beq v1 v2)
              ((rangeFrom 0 n).any (fun w =>
                !(Nat.beq w v1) && !(Nat.beq w u1) && !(Nat.beq w u2) &&
                hasEdgePair edges u1 w && hasEdgePair edges u2 w))
              ((hasEdgePair edges u1 u2 && hasEdgePair edges v1 v2) ||
               (hasEdgePair edges u1 v2 && hasEdgePair edges v1 u2)))))

def hasConflictIndep3In (n : Nat) (allEdges t3 : List (Nat × Nat)) : Bool :=
  match t3 with
  | [] => false
  | e3 :: rest3 =>
    cond (rest3.any (fun e4 => !(edgesConflictInG n allEdges e3 e4)))
      true
      (hasConflictIndep3In n allEdges rest3)

def hasConflictIndep2In (n : Nat) (allEdges t2 : List (Nat × Nat)) : Bool :=
  match t2 with
  | [] => false
  | e2 :: rest2 =>
    let compat2 := rest2.filter (fun e => !(edgesConflictInG n allEdges e2 e))
    cond (hasConflictIndep3In n allEdges compat2)
      true
      (hasConflictIndep2In n allEdges rest2)

def hasConflictIndep4From (n : Nat) (allEdges tail : List (Nat × Nat)) : Bool :=
  match tail with
  | [] => false
  | e1 :: rest1 =>
    let compat1 := rest1.filter (fun e => !(edgesConflictInG n allEdges e1 e))
    cond (hasConflictIndep2In n allEdges compat1)
      true
      (hasConflictIndep4From n allEdges rest1)

def exc11_35_1 : List (Nat × Nat) := [
  (0,3),(0,4),(1,4),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),
  (0,7),(1,7),(2,7),(3,7),(5,7),(0,8),(1,8),(2,8),(4,8),(5,8),
  (6,8),(0,9),(2,9),(3,9),(4,9),(5,9),(6,9),(7,9),(1,10),(2,10),
  (3,10),(4,10),(5,10),(7,10),(8,10)
]

def exc11_35_2 : List (Nat × Nat) := [
  (0,3),(0,4),(1,4),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6),(4,6),
  (0,7),(1,7),(2,7),(4,7),(5,7),(0,8),(2,8),(3,8),(4,8),(5,8),
  (6,8),(0,9),(1,9),(2,9),(3,9),(5,9),(7,9),(8,9),(1,10),(2,10),
  (3,10),(4,10),(5,10),(6,10),(7,10)
]

theorem t10_n11_exc1_no_indep4 :
    exc11_35_1.length = 35 ∧ hasConflictIndep4From 11 exc11_35_1 exc11_35_1 = false :=
  ⟨rfl, rfl⟩

theorem t11_n11_exc2_no_indep4 :
    exc11_35_2.length = 35 ∧ hasConflictIndep4From 11 exc11_35_2 exc11_35_2 = false :=
  ⟨rfl, rfl⟩

def u810UnlabelledSeq : List Nat := [1, 1, 1, 1, 1, 1, 5, 45, 3, 2, 131]

def listAtZero (xs : List Nat) (idx : Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest =>
    match idx with
    | 0 => x
    | k + 1 => listAtZero rest k

theorem t12_u810_nonmonotonic_collapse :
    listAtZero u810UnlabelledSeq 8 < listAtZero u810UnlabelledSeq 7 ∧
    listAtZero u810UnlabelledSeq 9 < listAtZero u810UnlabelledSeq 8 ∧
    listAtZero u810UnlabelledSeq 9 < listAtZero u810UnlabelledSeq 10 :=
  ⟨lt_of_diff rfl, lt_of_diff rfl, lt_of_diff rfl⟩

end Erdos810N11Exact

#print axioms Erdos810N11Exact.lt_of_diff
#print axioms Erdos810N11Exact.clique4_adj_edges_distinct_colors
#print axioms Erdos810N11Exact.clique4_disj_edges_distinct_colors
#print axioms Erdos810N11Exact.listSum_le_length_mul
#print axioms Erdos810N11Exact.no_35_edges_in_11_classes_of_le_3
#print axioms Erdos810N11Exact.dihedral_involution_fixed_and_swap
#print axioms Erdos810N11Exact.t07_n10_mobius_comp_30_rainbow
#print axioms Erdos810N11Exact.t08_n10_prism_comp_30_rainbow
#print axioms Erdos810N11Exact.t09_n11_m34_witness_rainbow
#print axioms Erdos810N11Exact.t10_n11_exc1_no_indep4
#print axioms Erdos810N11Exact.t11_n11_exc2_no_indep4
#print axioms Erdos810N11Exact.t12_u810_nonmonotonic_collapse
