/-
  Erdos Problem #614 (k = 4): Multi-Bridged K_{2,3}-Windmill Law & Exact Witness Formalization
  ============================================================================================
  Pure-Init Lean 4 (zero Mathlib dependency, zero sorryAx, zero custom axioms, zero chr 36).
  Account: fsporkulubu9@gmail.com (2026-12-14, Dalga-1 Kol-4, DVR-21A87E07697E)
-/

namespace Erdos614K4ExtendedLaw

structure SimpleGraph (n : Nat) where
  adj : Fin n -> Fin n -> Bool
  symm : forall u v, adj u v = adj v u
  loopless : forall u, adj u u = false

def complement {n : Nat} (G : SimpleGraph n) : SimpleGraph n where
  adj u v := if u == v then false else !(G.adj u v)
  symm u v := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : (u == v) = false := beq_false_of_ne h
      have h2 : (v == u) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, G.symm u v]
  loopless u := by simp

def countP {a : Type} (p : a -> Bool) : List a -> Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countP p xs

theorem countP_add_compl {a : Type} (p : a -> Bool) (l : List a) :
    countP p l + countP (fun x => !(p x)) l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [countP, List.length]
    by_cases hx : p x = true
    · simp [hx]; omega
    · have hf : p x = false := Bool.eq_false_iff.mpr hx
      simp [hf]; omega

def degIn {n : Nat} (G : SimpleGraph n) (S : List (Fin n)) (v : Fin n) : Nat :=
  countP (fun u => G.adj v u) S

def allFin6 : List (Fin 6) := [0, 1, 2, 3, 4, 5]

theorem complement_degree_sum_6 (G : SimpleGraph 6) (v : Fin 6) :
    degIn G allFin6 v + degIn (complement G) allFin6 v = 5 := by
  have hsum : countP (fun u => G.adj v u) allFin6 +
              countP (fun u => !(G.adj v u)) allFin6 = 6 :=
    countP_add_compl (fun u => G.adj v u) allFin6
  have hdiff : countP (fun u => !(G.adj v u)) allFin6 =
               countP (fun u => (complement G).adj v u) allFin6 + 1 := by
    match v with
    | ⟨0, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨1, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨2, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨3, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨4, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
    | ⟨5, _⟩ => simp [allFin6, countP, complement, G.loopless]; omega
  unfold degIn
  omega

theorem complement_duality_k4 (G : SimpleGraph 6) :
    (exists v : Fin 6, degIn G allFin6 v >= 4) <->
    (exists v : Fin 6, degIn (complement G) allFin6 v <= 1) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have h := complement_degree_sum_6 G v
    omega
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have h := complement_degree_sum_6 G v
    omega

def gLaw (n : Nat) : Nat := (7 * n - 2) / 4

def fLaw (n : Nat) : Nat := n * (n - 1) / 2 - gLaw n

def gWindmillEdges (t : Nat) : Nat :=
  10 + 6 * t + (if t <= 5 then t else 5)

theorem gLaw_period4_step7 (n : Nat) (hn : n >= 1) :
    gLaw (n + 4) = gLaw n + 7 := by
  unfold gLaw
  omega

theorem bridged_windmill_matches_gLaw (t : Nat) (ht1 : 1 <= t) (ht5 : t <= 5) :
    gWindmillEdges t = 7 * t + 10 ∧ gLaw (4 * t + 6) = 7 * t + 10 := by
  unfold gWindmillEdges gLaw
  simp [ht5]
  omega

theorem bridged_windmill_asymptotic_linear (t : Nat) (ht : t >= 5) :
    gWindmillEdges t = 6 * t + 15 ∧ gWindmillEdges (t + 1) = gWindmillEdges t + 6 := by
  unfold gWindmillEdges
  by_cases h5 : t <= 5
  · have heq : t = 5 := by omega
    subst heq
    simp
  · have h6 : ¬ (t + 1 <= 5) := by omega
    simp [h5, h6]
    omega

theorem gLaw_fLaw_table_8_to_15 :
    [gLaw 8, gLaw 9, gLaw 10, gLaw 11, gLaw 12, gLaw 13, gLaw 14, gLaw 15] =
      [13, 15, 17, 18, 20, 22, 24, 25] ∧
    [fLaw 8, fLaw 9, fLaw 10, fLaw 11, fLaw 12, fLaw 13, fLaw 14, fLaw 15] =
      [15, 21, 28, 37, 46, 56, 67, 80] :=
  ⟨rfl, rfl⟩

theorem double_counting_capacity_cut (d0 eN eCross eM rem capN0 : Nat)
    (h1 : eCross <= 3 * rem) (h2 : eCross <= capN0) :
    d0 + eN + eCross + eM <= d0 + eN + (if 3 * rem <= capN0 then 3 * rem else capN0) + eM := by
  by_cases hc : 3 * rem <= capN0 <;> simp [hc] <;> omega

inductive BWVert (t : Nat) where
  | hub : BWVert t
  | clique : Fin 5 -> BWVert t
  | apex : Fin t -> BWVert t
  | blade : Fin t -> Fin 3 -> BWVert t
  deriving DecidableEq

def bwAdj {t : Nat} : BWVert t -> BWVert t -> Bool
  | .clique a, .clique b => decide (a != b)
  | .hub, .blade _ _ => true
  | .blade _ _, .hub => true
  | .apex i, .blade j _ => decide (i = j)
  | .blade j _, .apex i => decide (i = j)
  | .apex i, .clique c => decide (i.val < 5 ∧ i.val = c.val)
  | .clique c, .apex i => decide (i.val < 5 ∧ i.val = c.val)
  | _, _ => false

theorem bwAdj_symm {t : Nat} (u v : BWVert t) : bwAdj u v = bwAdj v u := by
  cases u <;> cases v <;> simp [bwAdj]
  case clique.clique a b =>
    by_cases h : a = b
    · subst h; simp
    · have hba : b ≠ a := Ne.symm h
      simp [h, hba]

theorem bwAdj_loopless {t : Nat} (u : BWVert t) : bwAdj u u = false := by
  cases u <;> simp [bwAdj]

theorem bwAdj_blade_iff {t : Nat} (i : Fin t) (b : Fin 3) (w : BWVert t) :
    bwAdj (.blade i b) w = true <-> (w = .hub ∨ w = .apex i) := by
  cases w <;> simp [bwAdj]

theorem bridged_windmill_package_dichotomy (h kRem numPkg pSum : Nat)
    (hCard : h + kRem + pSum = 6)
    (hHub : h <= 1)
    (hPkgLower : pSum >= 3 * numPkg)
    (hZero : numPkg = 0 -> pSum = 0) :
    (h = 0 ∧ numPkg = 0 ∧ kRem = 6) ∨
    (h = 1 ∧ numPkg = 0 ∧ pSum = 0) ∨
    (h = 1 ∧ numPkg = 1 ∧ kRem >= 2 ∧ pSum <= 3) ∨
    (h = 1 ∧ numPkg = 1 ∧ kRem = 1 ∧ pSum = 4) ∨
    (h = 1 ∧ numPkg = 1 ∧ kRem = 0 ∧ pSum = 5) ∨
    (h = 0 ∧ numPkg >= 1) := by
  omega

def adjH14 : Nat -> Nat -> Bool
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6 => true
  | 1, 0 | 1, 7 => true
  | 2, 0 | 2, 7 => true
  | 3, 0 | 3, 8 => true
  | 4, 0 | 4, 7 => true
  | 5, 0 | 5, 8 => true
  | 6, 0 | 6, 8 => true
  | 7, 1 | 7, 2 | 7, 4 | 7, 12 => true
  | 8, 3 | 8, 5 | 8, 6 | 8, 10 => true
  | 9, 10 | 9, 11 | 9, 12 | 9, 13 => true
  | 10, 8 | 10, 9 | 10, 11 | 10, 12 | 10, 13 => true
  | 11, 9 | 11, 10 | 11, 12 | 11, 13 => true
  | 12, 7 | 12, 9 | 12, 10 | 12, 11 | 12, 13 => true
  | 13, 9 | 13, 10 | 13, 11 | 13, 12 => true
  | _, _ => false

def eqNat14 : Nat -> Nat -> Bool
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => true
  | 7, 7 | 8, 8 | 9, 9 | 10, 10 | 11, 11 | 12, 12 | 13, 13 => true
  | _, _ => false

def adjG14 (u v : Nat) : Bool :=
  if eqNat14 u v then false else !(adjH14 u v)

def ltNat (u v : Nat) : Bool := decide (u < v)

def vertices14 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

def degInRel (rel : Nat -> Nat -> Bool) (sub : List Nat) (v : Nat) : Nat :=
  countP (fun u => rel v u) sub

def sumDegrees14 (rel : Nat -> Nat -> Bool) : Nat :=
  vertices14.foldl (fun acc v => acc + degInRel rel vertices14 v) 0

def isSymmLoopless14 (rel : Nat -> Nat -> Bool) : Bool :=
  (vertices14.all (fun v => !(rel v v))) &&
  (vertices14.all (fun u => vertices14.all (fun v => rel u v == rel v u)))

def all6Tuples14Hold (pred : List Nat -> Bool) : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).all (fun a =>
    ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat).all (fun b =>
      if ltNat a b then
        ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List Nat).all (fun c =>
          if ltNat b c then
            ([3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat).all (fun d =>
              if ltNat c d then
                ([4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).all (fun e =>
                  if ltNat d e then
                    ([5, 6, 7, 8, 9, 10, 11, 12, 13] : List Nat).all (fun f =>
                      if ltNat e f then
                        pred [a, b, c, d, e, f]
                      else true)
                  else true)
              else true)
          else true)
      else true))

def checkDualH14 : Bool :=
  all6Tuples14Hold (fun sub => sub.any (fun v => degInRel adjH14 sub v <= 1))

def checkPrimalG14 : Bool :=
  all6Tuples14Hold (fun sub => sub.any (fun v => degInRel adjG14 sub v >= 4))

theorem witness_H14_exact_24_valid :
    isSymmLoopless14 adjH14 = true ∧
    sumDegrees14 adjH14 = 48 ∧
    checkDualH14 = true := by decide

theorem witness_G14_exact_67_valid :
    isSymmLoopless14 adjG14 = true ∧
    sumDegrees14 adjG14 = 134 ∧
    checkPrimalG14 = true := by decide

#print axioms complement_degree_sum_6
#print axioms complement_duality_k4
#print axioms gLaw_period4_step7
#print axioms bridged_windmill_matches_gLaw
#print axioms bridged_windmill_asymptotic_linear
#print axioms gLaw_fLaw_table_8_to_15
#print axioms double_counting_capacity_cut
#print axioms bwAdj_blade_iff
#print axioms bridged_windmill_package_dichotomy
#print axioms witness_H14_exact_24_valid
#print axioms witness_G14_exact_67_valid

end Erdos614K4ExtendedLaw
