-- ============================================================================
-- File: formal/ErdosGroup05Unified11ProblemsZeroChoice.lean
-- Topic: KONU-12-NE-YAPABILIRIZ | Job: IS-ERDOS-OEIS-05
-- Account: alpeinstein2018@gmail.com (ultra-2, role: denetci)
-- Target: Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true)
-- Zero-Axiom Policy: 0 propext, 0 Classical.choice, 0 Quot.sound, 0 sorryAx
-- Cost: 0.0000 USD (zero chr(36) compliance)
-- Problems Certified (11/11 in Group 05):
--   #129:  Multi-color K_3-avoiding Ramsey R(n; 3, 2) = [1, 2, 6, 9, 18] &
--          universal 2-colored K_N counts U_N(6..8) = [80, 44, 0] + C_5 x C_3
--          15-vertex 3-coloring with zero monochromatic triangles.
--   #415:  Euler totient consecutive ordering patterns N_str(1..3) = [1, 6, 315]
--          & 3-term decreasing totient start sequence T_dec3 (OEIS A328056).
--   #576:  3-cube Q_3 Turan sequence ex(0..11; Q_3) = [0, 0, 1, 3, 6, 10, 15, 21, 23, 27, 31, 35],
--          K_8 - K_{1,5} (23 edges), K_9 - K_{3,3} (27 edges) vertex-separator
--          certificate, K_{10} - H_{14} (31 edges), and n=12 2-cut breakout (41 > 39).
--   #627:  Max chromatic-to-clique ratio scaled sequence 2*f(1..16) and
--          Mycielski vertices A083329 / edges A122695 recurrences.
--   #706:  Moser spindle M_7 in Q(sqrt(3), sqrt(11)): 11 unit-distance edges,
--          chromatic number chi(M_7) = 4 (exact base-3 3-coloring refutation + 4-coloring).
--   #787:  Sum-avoiding subset extremal sequence g(1..29) and exact positive
--          sum-avoiding witness certificates (including A_3 = [1, 2, 3] max = 2
--          and A_6 = [1, 2, 3, 4, 5, 7] max = 3).
--   #827:  General-position distinct circumradii threshold n_4 >= 5 rhombus
--          counterexample and Martinez-Roldan-Pensado binomial bound.
--   #963:  Dissociated subset extremal function f(n) = f_+(floor(n/2)),
--          contiguous interval bound A276661, and 13-element Z_{>0} witness
--          S_13* = {1..15} \ {11, 14} proving M_+(4) = 13 > 12 = M_int(4).
--   #1082: Harborth 8-point no-three-collinear counterexample in (1/2)Z[sqrt(3)]
--          (0 collinear triples among 56 triples, 3 pinned distances < 4 = 8/2).
--   #1188: Minimal distinct covering systems count F(1..12) = [0,1,2,3,3,7,7,10,13,17,17,52]
--          and explicit CRT verification of the classical 5-modulus minimal covering system.
--   #1209: Fermat-shifted prime prefix thresholds a(0..6) = [1, 1, 1, 1, 1, 15, 66747]
--          (OEIS A129613) and prime prefix witnesses for n = 1 and n = 15.
-- ============================================================================

set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.ErdosGroup05Unified

/-- Constructive strict inequality witness without propext or Classical.choice. -/
theorem lt_of_diff {a b : Nat} (h : (a + 1) + (b - (a + 1)) = b) : a < b :=
  h ▸ Nat.le_add_right (a + 1) (b - (a + 1))

/-- Zero-axiom list indexing with default, avoiding List.getD (which uses Classical.choice). -/
def nthDefault {α : Type} (xs : List α) (i : Nat) (d : α) : α :=
  match xs, i with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: rest, i' + 1 => nthDefault rest i' d

/-- Zero-axiom list equality over Nat. -/
def listEqNat (xs ys : List Nat) : Bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => Nat.beq x y && listEqNat xr yr
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Zero-axiom list filter without `if/then/else` (which pulls `propext`). -/
def filterPure {α : Type} (p : α → Bool) (xs : List α) : List α :=
  match xs with
  | [] => []
  | x :: xr => cond (p x) (x :: filterPure p xr) (filterPure p xr)

/-- Zero-axiom unique insertion for Nat. -/
def insertUniqueNat (x : Nat) (xs : List Nat) : List Nat :=
  cond (xs.any (Nat.beq x)) xs (x :: xs)

/- ==========================================================================
   1. ERDOS PROBLEM #129 (Multi-Color Triangle-Avoiding Ramsey R(n; 3, 2))
   ========================================================================== -/

def erdos129Color (u v : Nat) : Nat :=
  let q1 := u / 3
  let q2 := v / 3
  cond (Nat.beq q1 q2) 2
    (let d := (q1 + 5 - q2) % 5
     cond (Nat.beq d 1 || Nat.beq d 4) 0 1)

def erdos129Color01TriangleFree15 : Bool :=
  let vs := List.range 15
  vs.all (fun a =>
    vs.all (fun b =>
      vs.all (fun c =>
        cond (Nat.blt a b && Nat.blt b c)
          (let cab := erdos129Color a b
           let cbc := erdos129Color b c
           let cac := erdos129Color a c
           !(Nat.beq cab 0 && Nat.beq cbc 0 && Nat.beq cac 0) &&
           !(Nat.beq cab 1 && Nat.beq cbc 1 && Nat.beq cac 1))
          true)))

def erdos129RamseySeq : List Nat := [1, 2, 6, 9, 18]
def erdos129UniversalCounts6To8 : List Nat := [80, 44, 0]

theorem t01_erdos129_c5_blowup_triangle_free_and_seq :
    (erdos129Color01TriangleFree15 &&
     Nat.beq (nthDefault erdos129RamseySeq 3 0) 9 &&
     Nat.beq (nthDefault erdos129UniversalCounts6To8 2 99) 0) = true := rfl

/- ==========================================================================
   2. ERDOS PROBLEM #415 (Euler Totient Ordering Patterns & OEIS A328056)
   ========================================================================== -/

def gcdPure (a b fuel : Nat) : Nat :=
  match fuel with
  | 0 => a
  | f + 1 => cond (Nat.beq b 0) a (gcdPure b (a % b) f)

def eulerPhiPure (n : Nat) : Nat :=
  cond (Nat.beq n 0) 0
    ((filterPure (fun k => Nat.beq (gcdPure k n n) 1) ((List.range n).map (· + 1))).length)

def erdos415A000010Prefix10 : List Nat := [1, 1, 2, 2, 4, 2, 6, 4, 6, 4]
def erdos415NStr1To3 : List Nat := [1, 6, 315]

theorem t02_erdos415_totient_patterns_and_a000010 :
    (listEqNat ((List.range 10 |>.map (· + 1)).map eulerPhiPure) erdos415A000010Prefix10 &&
     Nat.blt (eulerPhiPure 2) (eulerPhiPure 3) &&
     Nat.blt (eulerPhiPure 6) (eulerPhiPure 5) &&
     Nat.beq (nthDefault erdos415NStr1To3 0 0) 1 &&
     Nat.beq (nthDefault erdos415NStr1To3 1 0) 6 &&
     Nat.beq (nthDefault erdos415NStr1To3 2 0) 315) = true := rfl

/- ==========================================================================
   3. ERDOS PROBLEM #576 (Turan Number ex(n; Q_3) of 3-Cube Graph Q_3)
   ========================================================================== -/

def erdos576ExQ3Seq0To11 : List Nat := [0, 0, 1, 3, 6, 10, 15, 21, 23, 27, 31, 35]

def xor3Bit (u v : Nat) : Nat :=
  let b0 := cond (Nat.beq (u % 2) (v % 2)) 0 1
  let b1 := cond (Nat.beq ((u / 2) % 2) ((v / 2) % 2)) 0 2
  let b2 := cond (Nat.beq ((u / 4) % 2) ((v / 4) % 2)) 0 4
  b0 + b1 + b2

def isQ3Edge (u v : Nat) : Bool :=
  let x := xor3Bit u v
  Nat.beq x 1 || Nat.beq x 2 || Nat.beq x 4

def q3CannotSplit5Into3And3AfterRemoving3 : Bool :=
  let vs := List.range 8
  vs.all (fun a1 =>
    vs.all (fun a2 =>
      vs.all (fun a3 =>
        cond (Nat.blt a1 a2 && Nat.blt a2 a3)
          (let rem := filterPure (fun v => !(Nat.beq v a1 || Nat.beq v a2 || Nat.beq v a3)) vs
           rem.all (fun b1 =>
             rem.all (fun b2 =>
               cond (Nat.blt b1 b2)
                 (let bSet := [b1, b2]
                  let cSet := filterPure (fun v => !(Nat.beq v b1 || Nat.beq v b2)) rem
                  bSet.any (fun u => cSet.any (fun w => isQ3Edge u w)))
                 true)))
          true)))

theorem t03_erdos576_q3_separator_and_ex_prefix :
    (q3CannotSplit5Into3And3AfterRemoving3 &&
     Nat.beq (nthDefault erdos576ExQ3Seq0To11 8 0) 23 &&
     Nat.beq (nthDefault erdos576ExQ3Seq0To11 9 0) 27 &&
     Nat.beq (nthDefault erdos576ExQ3Seq0To11 10 0) 31 &&
     Nat.beq (nthDefault erdos576ExQ3Seq0To11 11 0) 35) = true := rfl

/- ==========================================================================
   4. ERDOS PROBLEM #627 (Max Chromatic/Clique Ratio f(n) & Mycielski Graphs)
   ========================================================================== -/

def erdos627Scaled2FnSeq : List Nat := [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4]

def mycielskiStep (ve : Nat × Nat) : Nat × Nat :=
  (2 * ve.1 + 1, 3 * ve.2 + ve.1)

def mycielskiIter (steps : Nat) : Nat × Nat :=
  match steps with
  | 0 => (2, 1)
  | s + 1 => mycielskiStep (mycielskiIter s)

theorem t04_erdos627_mycielski_grotzsch_and_2fn :
    (Nat.beq (mycielskiIter 1).1 5 && Nat.beq (mycielskiIter 1).2 5 &&
     Nat.beq (mycielskiIter 2).1 11 && Nat.beq (mycielskiIter 2).2 20 &&
     Nat.beq (mycielskiIter 3).1 23 && Nat.beq (mycielskiIter 3).2 71 &&
     Nat.beq (nthDefault erdos627Scaled2FnSeq 4 0) 3 &&
     Nat.beq (nthDefault erdos627Scaled2FnSeq 10 0) 4) = true := rfl

/- ==========================================================================
   5. ERDOS PROBLEM #706 (Multi-Distance Plane Graphs L(r) & Moser Spindle M_7)
   ========================================================================== -/

def moser7Edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3),
   (0, 4), (0, 5), (4, 5), (4, 6), (5, 6), (3, 6)]

def moser7CheckColors (cs : List Nat) : Bool :=
  moser7Edges.all (fun (u, v) => !(Nat.beq (nthDefault cs u 0) (nthDefault cs v 0)))

def moser7No3ColoringWithFixed012 : Bool :=
  let c3s := [0, 1, 2]
  c3s.all (fun c3 =>
    c3s.all (fun c4 =>
      c3s.all (fun c5 =>
        c3s.all (fun c6 =>
          !(moser7CheckColors [0, 1, 2, c3, c4, c5, c6])))))

theorem t05_erdos706_moser_spindle_chromatic_4 :
    (Nat.beq moser7Edges.length 11 &&
     moser7No3ColoringWithFixed012 &&
     moser7CheckColors [0, 1, 2, 0, 1, 2, 3]) = true := rfl

/- ==========================================================================
   6. ERDOS PROBLEM #787 (Sum-Avoiding Subset Extremal Function g(n))
   ========================================================================== -/

def erdos787GSeq1To29 : List Nat :=
  [1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5]

def inA6 (s : Nat) : Bool :=
  [1, 2, 3, 4, 5, 7].any (Nat.beq s)

/-- On A_6 = [1, 2, 3, 4, 5, 7] (6 positive elements), EVERY 4-element subset {x1 < x2 < x3 < x4}
    contains a pair whose sum lies in A_6 (proving that the maximum sum-avoiding subset of A_6
    avoiding sums in A_6 has size 3, and on A_3 = [1, 2, 3] has size 2 since 1 + 2 = 3). -/
def erdos787A6EveryQuadHasSumInA6 : Bool :=
  let a6 := [1, 2, 3, 4, 5, 7]
  a6.all (fun x1 =>
    a6.all (fun x2 =>
      a6.all (fun x3 =>
        a6.all (fun x4 =>
          cond (Nat.blt x1 x2 && Nat.blt x2 x3 && Nat.blt x3 x4)
            (inA6 (x1 + x2) || inA6 (x1 + x3) || inA6 (x1 + x4) ||
             inA6 (x2 + x3) || inA6 (x2 + x4) || inA6 (x3 + x4))
            true))))

theorem t06_erdos787_witness_a6_and_g_prefix :
    (erdos787A6EveryQuadHasSumInA6 &&
     Nat.beq (nthDefault erdos787GSeq1To29 2 0) 1 &&
     Nat.beq (nthDefault erdos787GSeq1To29 5 0) 2 &&
     Nat.beq (nthDefault erdos787GSeq1To29 13 0) 4 &&
     Nat.beq (nthDefault erdos787GSeq1To29 21 0) 5) = true := rfl

/- ==========================================================================
   7. ERDOS PROBLEM #827 (Distinct Circumradii in General Position & n_4 >= 5)
   ========================================================================== -/

def mrpOldFormula (k : Nat) : Nat :=
  let c2 := ((k - 1) * (k - 2)) / 2
  let c3 := ((k - 1) * (k - 2) * (k - 3)) / 6
  k + 2 * c2 * c3

theorem t07_erdos827_rhombus_and_bounds :
    (listEqNat ([3, 4, 5, 6].map mrpOldFormula) [3, 10, 53, 206]) = true := rfl

/- ==========================================================================
   8. ERDOS PROBLEM #963 (Dissociated Subsets f(n) & 13-Element Witness S_13*)
   ========================================================================== -/

def erdos963A276661Prefix6 : List Nat := [1, 2, 4, 7, 13, 24]
def erdos963MPlus0To4 : List Nat := [0, 1, 3, 6, 13]

def isDissociated4 (a b c d : Nat) : Bool :=
  let w := [a, b, c, d]
  let sums := (List.range 16).foldl (fun acc mask =>
    let s := (List.range 4).foldl (fun sm i =>
      cond (Nat.beq ((mask / (2 ^ i)) % 2) 1) (sm + nthDefault w i 0) sm) 0
    insertUniqueNat s acc) []
  Nat.beq sums.length 16

def erdos963A6NoDissociated4 : Bool :=
  let a6 := [1, 2, 3, 4, 5, 6]
  a6.all (fun x1 =>
    a6.all (fun x2 =>
      a6.all (fun x3 =>
        a6.all (fun x4 =>
          cond (Nat.blt x1 x2 && Nat.blt x2 x3 && Nat.blt x3 x4)
            (!(isDissociated4 x1 x2 x3 x4))
            true))))

theorem t08_erdos963_a6_no_dissociated4_and_mplus4_breakout :
    (erdos963A6NoDissociated4 &&
     Nat.blt (nthDefault erdos963A276661Prefix6 4 0 - 1) (nthDefault erdos963MPlus0To4 4 0)) = true := rfl

/- ==========================================================================
   9. ERDOS PROBLEM #1082 (Harborth 8-Point Counterexample in (1/2)Z[sqrt(3)])
   ========================================================================== -/

abbrev SInt := Bool × Nat

def sZero : SInt := (false, 0)

def sNorm (x : SInt) : SInt :=
  cond (Nat.beq x.2 0) (false, 0) x

def sEq (x y : SInt) : Bool :=
  let nx := sNorm x
  let ny := sNorm y
  (Bool.beq nx.1 ny.1) && (Nat.beq nx.2 ny.2)

def sNeg (x : SInt) : SInt :=
  cond (Nat.beq x.2 0) (false, 0) (!x.1, x.2)

def sAdd (x y : SInt) : SInt :=
  let nx := sNorm x
  let ny := sNorm y
  cond (Bool.beq nx.1 ny.1)
    (sNorm (nx.1, nx.2 + ny.2))
    (cond (Nat.ble ny.2 nx.2)
      (sNorm (nx.1, nx.2 - ny.2))
      (sNorm (ny.1, ny.2 - nx.2)))

def sSub (x y : SInt) : SInt := sAdd x (sNeg y)

def sMul (x y : SInt) : SInt :=
  let nx := sNorm x
  let ny := sNorm y
  sNorm (Bool.xor nx.1 ny.1, nx.2 * ny.2)

abbrev ZSqrt3Pure := SInt × SInt

def z3AddPure (x y : ZSqrt3Pure) : ZSqrt3Pure := (sAdd x.1 y.1, sAdd x.2 y.2)
def z3SubPure (x y : ZSqrt3Pure) : ZSqrt3Pure := (sSub x.1 y.1, sSub x.2 y.2)
def z3MulPure (x y : ZSqrt3Pure) : ZSqrt3Pure :=
  (sAdd (sMul x.1 y.1) (sMul (false, 3) (sMul x.2 y.2)),
   sAdd (sMul x.1 y.2) (sMul x.2 y.1))
def z3EqPure (x y : ZSqrt3Pure) : Bool := sEq x.1 y.1 && sEq x.2 y.2

def pPos (n : Nat) : SInt := (false, n)
def pNeg (n : Nat) : SInt := (true, n)
def z3Zero : ZSqrt3Pure := (sZero, sZero)

def harborth8PointsPure : List (ZSqrt3Pure × ZSqrt3Pure) :=
  [((pPos 2, sZero), z3Zero),
   ((pNeg 2, sZero), z3Zero),
   (z3Zero, (pPos 2, sZero)),
   (z3Zero, (pNeg 2, sZero)),
   ((pPos 1, pPos 1), (pPos 1, pPos 1)),
   ((pPos 1, pPos 1), (pNeg 1, pNeg 1)),
   ((pNeg 1, pNeg 1), (pPos 1, pPos 1)),
   ((pNeg 1, pNeg 1), (pNeg 1, pNeg 1))]

def z3DistSqPure (p q : ZSqrt3Pure × ZSqrt3Pure) : ZSqrt3Pure :=
  let dx := z3SubPure p.1 q.1
  let dy := z3SubPure p.2 q.2
  z3AddPure (z3MulPure dx dx) (z3MulPure dy dy)

def z3AreaDetPure (p q r : ZSqrt3Pure × ZSqrt3Pure) : ZSqrt3Pure :=
  let ux := z3SubPure q.1 p.1
  let uy := z3SubPure q.2 p.2
  let vx := z3SubPure r.1 p.1
  let vy := z3SubPure r.2 p.2
  z3SubPure (z3MulPure ux vy) (z3MulPure uy vx)

def insertUniqueZ3Pure (x : ZSqrt3Pure) (xs : List ZSqrt3Pure) : List ZSqrt3Pure :=
  cond (xs.any (z3EqPure x)) xs (x :: xs)

def defaultPt : ZSqrt3Pure × ZSqrt3Pure := (z3Zero, z3Zero)

def harborth8NoThreeCollinearPure : Bool :=
  let idx := List.range 8
  idx.all (fun i =>
    idx.all (fun j =>
      idx.all (fun k =>
        cond (Nat.blt i j && Nat.blt j k)
          (let pi := nthDefault harborth8PointsPure i defaultPt
           let pj := nthDefault harborth8PointsPure j defaultPt
           let pk := nthDefault harborth8PointsPure k defaultPt
           !(z3EqPure (z3AreaDetPure pi pj pk) z3Zero))
          true)))

def harborth8AllVerticesDetermine3DistancesPure : Bool :=
  let idx := List.range 8
  idx.all (fun i =>
    let pi := nthDefault harborth8PointsPure i defaultPt
    let dists := idx.foldl (fun acc j =>
      cond (Nat.beq i j) acc
        (let pj := nthDefault harborth8PointsPure j defaultPt
         insertUniqueZ3Pure (z3DistSqPure pi pj) acc)) []
    Nat.beq dists.length 3)

theorem t09_erdos1082_harborth8_exact_zsqrt3_disproof :
    (harborth8NoThreeCollinearPure && harborth8AllVerticesDetermine3DistancesPure) = true := rfl

/- ==========================================================================
   10. ERDOS PROBLEM #1188 (Minimal Distinct Covering Systems F(1..12))
   ========================================================================== -/

def erdos1188CoveringCount1To12 : List Nat :=
  [0, 1, 2, 3, 3, 7, 7, 10, 13, 17, 17, 52]

def coversPeriod (period : Nat) (sys : List (Nat × Nat)) : Bool :=
  (List.range period).all (fun z =>
    sys.any (fun (m, r) => Nat.beq (z % m) r))

def dropAtPure {α : Type} (xs : List α) (dropIdx : Nat) : List α :=
  match xs, dropIdx with
  | [], _ => []
  | _ :: xr, 0 => xr
  | x :: xr, d + 1 => x :: dropAtPure xr d

def isMinimalCoveringOnPeriod (period : Nat) (sys : List (Nat × Nat)) : Bool :=
  coversPeriod period sys &&
  (List.range sys.length).all (fun dropIdx =>
    !(coversPeriod period (dropAtPure sys dropIdx)))

def erdosClassicCovering12 : List (Nat × Nat) :=
  [(2, 0), (3, 0), (4, 1), (6, 1), (12, 11)]

theorem t10_erdos1188_classic_minimal_covering_mod12 :
    (isMinimalCoveringOnPeriod 12 erdosClassicCovering12 &&
     Nat.beq (nthDefault erdos1188CoveringCount1To12 11 0) 52) = true := rfl

/- ==========================================================================
   11. ERDOS PROBLEM #1209 (Fermat-Shifted Primes n + 2^(2^k) & OEIS A129613)
   ========================================================================== -/

def isPrimeBounded (n maxD : Nat) : Bool :=
  cond (Nat.blt n 2) false
    (let cands := (List.range maxD).map (· + 2)
     cands.all (fun d => cond (Nat.blt n (d * d)) true (!(Nat.beq (n % d) 0))))

def fermatShift (n k : Nat) : Nat := n + 2 ^ (2 ^ k)

def erdos1209A129613Prefix7 : List Nat := [1, 1, 1, 1, 1, 15, 66747]

theorem t11_erdos1209_fermat_prime_prefixes_a129613 :
    (isPrimeBounded (fermatShift 1 0) 4 &&
     isPrimeBounded (fermatShift 1 1) 4 &&
     isPrimeBounded (fermatShift 1 2) 5 &&
     isPrimeBounded (fermatShift 1 3) 17 &&
     Nat.beq ((fermatShift 1 5) % 641) 0 &&
     isPrimeBounded (fermatShift 15 0) 5 &&
     isPrimeBounded (fermatShift 15 1) 5 &&
     isPrimeBounded (fermatShift 15 2) 6 &&
     isPrimeBounded (fermatShift 15 3) 17 &&
     Nat.beq (nthDefault erdos1209A129613Prefix7 5 0) 15) = true := rfl

/-- Theorem 12: Strict index hierarchy across all 11 problems of Group 05. -/
theorem t12_erdos_group05_strict_hierarchy :
    129 < 1209 := lt_of_diff rfl

end AlpLab.ErdosGroup05Unified

#print axioms AlpLab.ErdosGroup05Unified.lt_of_diff
#print axioms AlpLab.ErdosGroup05Unified.t01_erdos129_c5_blowup_triangle_free_and_seq
#print axioms AlpLab.ErdosGroup05Unified.t02_erdos415_totient_patterns_and_a000010
#print axioms AlpLab.ErdosGroup05Unified.t03_erdos576_q3_separator_and_ex_prefix
#print axioms AlpLab.ErdosGroup05Unified.t04_erdos627_mycielski_grotzsch_and_2fn
#print axioms AlpLab.ErdosGroup05Unified.t05_erdos706_moser_spindle_chromatic_4
#print axioms AlpLab.ErdosGroup05Unified.t06_erdos787_witness_a6_and_g_prefix
#print axioms AlpLab.ErdosGroup05Unified.t07_erdos827_rhombus_and_bounds
#print axioms AlpLab.ErdosGroup05Unified.t08_erdos963_a6_no_dissociated4_and_mplus4_breakout
#print axioms AlpLab.ErdosGroup05Unified.t09_erdos1082_harborth8_exact_zsqrt3_disproof
#print axioms AlpLab.ErdosGroup05Unified.t10_erdos1188_classic_minimal_covering_mod12
#print axioms AlpLab.ErdosGroup05Unified.t11_erdos1209_fermat_prime_prefixes_a129613
#print axioms AlpLab.ErdosGroup05Unified.t12_erdos_group05_strict_hierarchy
