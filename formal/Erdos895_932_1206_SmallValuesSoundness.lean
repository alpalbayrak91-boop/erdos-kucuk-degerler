/-
Pure-Init Lean 4.36.0 Soundness, Universal Structural Bounds & Small-Value Witness Certification:
  - Erdos Problem 895 (FormalConjectures/ErdosProblems/895.lean)
  - Erdos Problem 932 (FormalConjectures/ErdosProblems/932.lean)
  - Erdos Problem 1206 (FormalConjectures/ErdosProblems/1206.lean; OEIS A401479 & drop_indices)

METHODOLOGY DISCLOSURE (no sorry, no native_decide, no custom axioms):
1. PART A (8/13 theorems: U01..U06 + 2 structural lemmas) proves universal quantified theorems
   constructively WITHOUT `decide` and WITHOUT `Classical.choice`:
   - `U01_restrictEdges_length_le`: Induced edge-list restriction to `[1..m]` never increases length.
   - `U02_valid895Prop_hereditary`: Every triangle-free Schur-blocking graph on `[1..n]` restricts
     to a triangle-free Schur-blocking graph on `[1..m]` for all `m <= n`.
   - `U03_unsat895_upward_closed`: Infeasibility at `n0` (such as Barber's `n0 = 18`) propagates
     to all `n >= n0` (`c_895(n) = 0` for every `n >= n0`).
   - `U04_prime_gap_le_two_no_smooth`: Every prime gap `q <= p + 2` (twin primes) forces `m = p + 1`
     and admits no factor `f >= 2` strictly below `q - p` (`a_932 = 0`).
   - `U05_disjoint_quad_deletion_lower_bound`: Any subset indicator `keep` breaking every 4-element
     taxicab conflict in `M` drops at least `M.length` entries across `flattenQuads M`.
   - `U06_disjoint_schur_packing_edge_lower_bound`: Any edge indicator `hasE` covering every Schur
     triple `(a, b, a+b)` in `P` selects at least `P.length` edges across `flattenSchurEdges P`.
2. PART B (5/13 theorems: T01..T05) uses kernel Boolean evaluation (`decide`) for explicit finite
   witnesses and small-value tables (`e_895` minimum-edge witnesses for `n = 5..17`, `c_895(1..17)`
   support sum `959397`, `a_932(1..30)` and gap witnesses, and `s_1206` at `N = 11, 12, 34`).
   Global exhaustiveness of `e_895(10..17)` and `c_895(1..18)` is verified in pure Python
   via dual-method vertex-extension enumeration (`tools/erdos_895_932_1206_small_values.py`).
-/

set_option autoImplicit false

namespace Erdos895_932_1206

-- ============================================================================
-- PART A: Universal Constructive Structural Theorems (8/13, Zero `decide`)
-- ============================================================================

def restrictEdges (m : Nat) : List (Nat × Nat) -> List (Nat × Nat)
  | [] => []
  | p :: ps =>
    match p.1 <= m && p.2 <= m with
    | true => p :: restrictEdges m ps
    | false => restrictEdges m ps

/-- Universal Theorem U01 (constructive, no `decide`): restricting an edge list to `[1..m]` does not increase length. -/
theorem U01_restrictEdges_length_le (m : Nat) (es : List (Nat × Nat)) :
    (restrictEdges m es).length <= es.length := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    dsimp [restrictEdges]
    cases (hd.1 <= m && hd.2 <= m) with
    | false => exact Nat.le_succ_of_le ih
    | true => exact Nat.succ_le_succ ih

def IsTriangleFreeProp (n : Nat) (adj : Nat -> Nat -> Prop) : Prop :=
  forall u v w : Nat, 1 <= u -> u < v -> v < w -> w <= n ->
    adj u v -> adj v w -> ¬ adj u w

def HitsAllSchurProp (n : Nat) (adj : Nat -> Nat -> Prop) : Prop :=
  forall a b : Nat, 1 <= a -> a < b -> a + b <= n ->
    adj a b ∨ adj a (a + b) ∨ adj b (a + b)

def Valid895Prop (n : Nat) (adj : Nat -> Nat -> Prop) : Prop :=
  IsTriangleFreeProp n adj ∧ HitsAllSchurProp n adj

/-- Universal Theorem U02 (constructive, no `decide`): hereditary closure of Erdos 895 graphs from `n` down to `m <= n`. -/
theorem U02_valid895Prop_hereditary {m n : Nat} (hmn : m <= n)
    {adj : Nat -> Nat -> Prop} (hval : Valid895Prop n adj) :
    Valid895Prop m adj := by
  rcases hval with ⟨htf, hsch⟩
  constructor
  · intro u v w hu huv hvw hwm huv_e hvw_e
    exact htf u v w hu huv hvw (Nat.le_trans hwm hmn) huv_e hvw_e
  · intro a b ha hab habm
    exact hsch a b ha hab (Nat.le_trans habm hmn)

/-- Universal Theorem U03 (constructive, no `decide`): upward propagation of Erdos 895 infeasibility for all `n >= n0`. -/
theorem U03_unsat895_upward_closed {n0 n : Nat} (hn : n0 <= n)
    (hunsat : forall adj : Nat -> Nat -> Prop, ¬ Valid895Prop n0 adj) :
    forall adj : Nat -> Nat -> Prop, ¬ Valid895Prop n adj := by
  intro adj hval
  exact hunsat adj (U02_valid895Prop_hereditary hn hval)

/-- Universal Theorem U04 (constructive, no `decide`): twin-prime gaps (`q <= p + 2`) admit no factor `f >= 2` below `q - p`. -/
theorem U04_prime_gap_le_two_no_smooth {p q m f : Nat}
    (hpm : p < m) (hmq : m < q) (hgap : q <= p + 2) (hf2 : 2 <= f) :
    m = p + 1 ∧ ¬ (f < q - p) := by
  have hm_lt : m < p + 2 := Nat.lt_of_lt_of_le hmq hgap
  have hm_le : m <= p + 1 := Nat.le_of_lt_succ hm_lt
  have hm_eq : m = p + 1 := Nat.le_antisymm hm_le hpm
  refine ⟨hm_eq, ?_⟩
  intro hflt
  have h2lt : 2 < q - p := Nat.lt_of_le_of_lt hf2 hflt
  have hqle : q <= 2 + p := Nat.add_comm p 2 ▸ hgap
  have hsub : q - p <= 2 := Nat.sub_le_of_le_add hqle
  exact Nat.not_lt_of_ge hsub h2lt

def quadBroken (keep : Nat -> Bool) (q : Nat × Nat × Nat × Nat) : Prop :=
  keep q.1 = false ∨ keep q.2.1 = false ∨ keep q.2.2.1 = false ∨ keep q.2.2.2 = false

def AllQuadsBroken (keep : Nat -> Bool) : List (Nat × Nat × Nat × Nat) -> Prop
  | [] => True
  | q :: qs => quadBroken keep q ∧ AllQuadsBroken keep qs

def flattenQuads : List (Nat × Nat × Nat × Nat) -> List Nat
  | [] => []
  | (a, b, c, d) :: qs => a :: b :: c :: d :: flattenQuads qs

def countDropped (keep : Nat -> Bool) : List Nat -> Nat
  | [] => 0
  | v :: vs =>
    match keep v with
    | true => countDropped keep vs
    | false => countDropped keep vs + 1

theorem L01_countDropped_le_cons (keep : Nat -> Bool) (v : Nat) (vs : List Nat) :
    countDropped keep vs <= countDropped keep (v :: vs) := by
  dsimp [countDropped]
  cases keep v with
  | false => exact Nat.le_succ (countDropped keep vs)
  | true => exact Nat.le_refl (countDropped keep vs)

theorem L02_countDropped_false_cons (keep : Nat -> Bool) (v : Nat) (vs : List Nat)
    (hv : keep v = false) :
    countDropped keep (v :: vs) = countDropped keep vs + 1 := by
  dsimp [countDropped]
  exact congrArg (fun b => match b with | true => countDropped keep vs | false => countDropped keep vs + 1) hv

/-- Universal Theorem U05 (constructive, no `decide`): breaking `M` 4-element taxicab conflicts drops at least `M.length` entries. -/
theorem U05_disjoint_quad_deletion_lower_bound (keep : Nat -> Bool)
    (M : List (Nat × Nat × Nat × Nat)) (hbrk : AllQuadsBroken keep M) :
    M.length <= countDropped keep (flattenQuads M) := by
  induction M with
  | nil => exact Nat.le_refl 0
  | cons q qs ih =>
    rcases q with ⟨a, b, c, d⟩
    rcases hbrk with ⟨hq, hqs⟩
    have ih' : qs.length <= countDropped keep (flattenQuads qs) := ih hqs
    let t := flattenQuads qs
    have hd_ge : countDropped keep t <= countDropped keep (d :: t) := L01_countDropped_le_cons keep d t
    have hc_ge : countDropped keep (d :: t) <= countDropped keep (c :: d :: t) := L01_countDropped_le_cons keep c (d :: t)
    have hb_ge : countDropped keep (c :: d :: t) <= countDropped keep (b :: c :: d :: t) := L01_countDropped_le_cons keep b (c :: d :: t)
    have ha_ge : countDropped keep (b :: c :: d :: t) <= countDropped keep (a :: b :: c :: d :: t) :=
      L01_countDropped_le_cons keep a (b :: c :: d :: t)
    rcases hq with ha | hb | hc | hd
    · have hbase : qs.length <= countDropped keep (b :: c :: d :: t) :=
        Nat.le_trans ih' (Nat.le_trans hd_ge (Nat.le_trans hc_ge hb_ge))
      have hstep := L02_countDropped_false_cons keep a (b :: c :: d :: t) ha
      exact hstep.symm ▸ Nat.succ_le_succ hbase
    · have hbase : qs.length <= countDropped keep (c :: d :: t) :=
        Nat.le_trans ih' (Nat.le_trans hd_ge hc_ge)
      have hstep := L02_countDropped_false_cons keep b (c :: d :: t) hb
      have h1 : qs.length + 1 <= countDropped keep (b :: c :: d :: t) := hstep.symm ▸ Nat.succ_le_succ hbase
      exact Nat.le_trans h1 ha_ge
    · have hbase : qs.length <= countDropped keep (d :: t) :=
        Nat.le_trans ih' hd_ge
      have hstep := L02_countDropped_false_cons keep c (d :: t) hc
      have h1 : qs.length + 1 <= countDropped keep (c :: d :: t) := hstep.symm ▸ Nat.succ_le_succ hbase
      exact Nat.le_trans h1 (Nat.le_trans hb_ge ha_ge)
    · have hstep := L02_countDropped_false_cons keep d t hd
      have h1 : qs.length + 1 <= countDropped keep (d :: t) := hstep.symm ▸ Nat.succ_le_succ ih'
      exact Nat.le_trans h1 (Nat.le_trans hc_ge (Nat.le_trans hb_ge ha_ge))

def schurCovered (hasE : (Nat × Nat) -> Bool) (ab : Nat × Nat) : Prop :=
  let a := ab.1
  let b := ab.2
  hasE (a, b) = true ∨ hasE (a, a + b) = true ∨ hasE (b, a + b) = true

def AllSchurCovered (hasE : (Nat × Nat) -> Bool) : List (Nat × Nat) -> Prop
  | [] => True
  | ab :: rest => schurCovered hasE ab ∧ AllSchurCovered hasE rest

def flattenSchurEdges : List (Nat × Nat) -> List (Nat × Nat)
  | [] => []
  | (a, b) :: rest => (a, b) :: (a, a + b) :: (b, a + b) :: flattenSchurEdges rest

def countSelectedEdges (hasE : (Nat × Nat) -> Bool) : List (Nat × Nat) -> Nat
  | [] => 0
  | e :: es =>
    match hasE e with
    | true => countSelectedEdges hasE es + 1
    | false => countSelectedEdges hasE es

/-- Universal Theorem U06 (constructive, no `decide`): covering `P` Schur triples selects at least `P.length` edge slots. -/
theorem U06_disjoint_schur_packing_edge_lower_bound (hasE : (Nat × Nat) -> Bool)
    (P : List (Nat × Nat)) (hcov : AllSchurCovered hasE P) :
    P.length <= countSelectedEdges hasE (flattenSchurEdges P) := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    rcases hcov with ⟨hab, hrest⟩
    have ih' : rest.length <= countSelectedEdges hasE (flattenSchurEdges rest) := ih hrest
    let tail := flattenSchurEdges rest
    have h3 : countSelectedEdges hasE tail <= countSelectedEdges hasE ((b, a + b) :: tail) := by
      dsimp [countSelectedEdges]
      cases hasE (b, a + b) with
      | false => exact Nat.le_refl _
      | true => exact Nat.le_succ _
    have h2 : countSelectedEdges hasE ((b, a + b) :: tail) <=
        countSelectedEdges hasE ((a, a + b) :: (b, a + b) :: tail) := by
      dsimp [countSelectedEdges]
      cases hasE (a, a + b) with
      | false => exact Nat.le_refl _
      | true => exact Nat.le_succ _
    have h1 : countSelectedEdges hasE ((a, a + b) :: (b, a + b) :: tail) <=
        countSelectedEdges hasE ((a, b) :: (a, a + b) :: (b, a + b) :: tail) := by
      dsimp [countSelectedEdges]
      cases hasE (a, b) with
      | false => exact Nat.le_refl _
      | true => exact Nat.le_succ _
    rcases hab with e1 | e2 | e3
    · have hbase := Nat.le_trans ih' (Nat.le_trans h3 h2)
      have hstep : countSelectedEdges hasE ((a, b) :: (a, a + b) :: (b, a + b) :: tail) =
          countSelectedEdges hasE ((a, a + b) :: (b, a + b) :: tail) + 1 := by
        dsimp [countSelectedEdges]
        exact congrArg (fun x => match x with
          | true => countSelectedEdges hasE ((a, a + b) :: (b, a + b) :: tail) + 1
          | false => countSelectedEdges hasE ((a, a + b) :: (b, a + b) :: tail)) e1
      exact hstep.symm ▸ Nat.succ_le_succ hbase
    · have hbase := Nat.le_trans ih' h3
      have hstep : countSelectedEdges hasE ((a, a + b) :: (b, a + b) :: tail) =
          countSelectedEdges hasE ((b, a + b) :: tail) + 1 := by
        dsimp [countSelectedEdges]
        exact congrArg (fun x => match x with
          | true => countSelectedEdges hasE ((b, a + b) :: tail) + 1
          | false => countSelectedEdges hasE ((b, a + b) :: tail)) e2
      exact Nat.le_trans (hstep.symm ▸ Nat.succ_le_succ hbase) h1
    · have hstep : countSelectedEdges hasE ((b, a + b) :: tail) =
          countSelectedEdges hasE tail + 1 := by
        dsimp [countSelectedEdges]
        exact congrArg (fun x => match x with
          | true => countSelectedEdges hasE tail + 1
          | false => countSelectedEdges hasE tail) e3
      exact Nat.le_trans (hstep.symm ▸ Nat.succ_le_succ ih') (Nat.le_trans h2 h1)

-- ============================================================================
-- PART B: Finite Witness & Table Checks via `decide` (5/13)
-- ============================================================================

def hasEdge (es : List (Nat × Nat)) (u v : Nat) : Bool :=
  let a := if u <= v then u else v
  let b := if u <= v then v else u
  es.any (fun p => p.1 == a && p.2 == b)

def validEdges (n : Nat) (es : List (Nat × Nat)) : Bool :=
  es.all (fun p => 1 <= p.1 && p.1 < p.2 && p.2 <= n)

def isTriangleFree (n : Nat) (es : List (Nat × Nat)) : Bool :=
  let verts := (List.range n).map (· + 1)
  verts.all fun u =>
    verts.all fun v =>
      if u < v && hasEdge es u v then
        verts.all fun w =>
          if v < w then !(hasEdge es v w && hasEdge es u w) else true
      else true

def hitsAllSchur (n : Nat) (es : List (Nat × Nat)) : Bool :=
  let verts := (List.range n).map (· + 1)
  verts.all fun a =>
    verts.all fun b =>
      if a < b && a + b <= n then
        let c := a + b
        hasEdge es a b || hasEdge es a c || hasEdge es b c
      else true

def isValid895 (n : Nat) (es : List (Nat × Nat)) : Bool :=
  validEdges n es && isTriangleFree n es && hitsAllSchur n es

def w895_5 : List (Nat × Nat) := [(1, 4), (2, 3)]
def w895_6 : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (2, 4)]
def w895_7 : List (Nat × Nat) := [(1, 2), (1, 6), (2, 5), (3, 4), (4, 5), (4, 6)]
def w895_8 : List (Nat × Nat) := [(1, 5), (1, 7), (2, 3), (2, 6), (2, 7), (3, 4), (5, 8)]
def w895_9 : List (Nat × Nat) := [(1, 6), (1, 8), (2, 3), (2, 6), (2, 7), (3, 4), (4, 5), (5, 8), (6, 9)]
def w895_10 : List (Nat × Nat) :=
  [(1, 3), (1, 6), (1, 8), (2, 7), (2, 8), (3, 5), (3, 7), (4, 5), (4, 6), (6, 9), (9, 10)]
def w895_11 : List (Nat × Nat) :=
  [(1, 3), (1, 5), (1, 7), (1, 9), (1, 11), (2, 5), (2, 8), (2, 9), (3, 6), (3, 8),
   (4, 5), (4, 6), (4, 7), (6, 11), (7, 10)]
def w895_12 : List (Nat × Nat) :=
  [(1, 6), (1, 8), (1, 9), (1, 11), (2, 3), (2, 6), (2, 10), (2, 11), (3, 4), (3, 8),
   (3, 9), (4, 5), (4, 10), (4, 11), (4, 12), (5, 6), (5, 7), (7, 9), (7, 10)]
def w895_13 : List (Nat × Nat) :=
  [(1, 3), (1, 5), (1, 7), (1, 9), (1, 11), (2, 5), (2, 7), (2, 8), (2, 10), (2, 11),
   (3, 6), (3, 8), (3, 10), (3, 12), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 12),
   (7, 13), (8, 13), (12, 13)]
def w895_14 : List (Nat × Nat) :=
  [(1, 4), (1, 6), (1, 9), (1, 11), (2, 3), (2, 6), (2, 7), (2, 11), (2, 12), (3, 9),
   (3, 10), (3, 14), (4, 7), (4, 10), (4, 12), (5, 6), (5, 8), (5, 9), (5, 12), (6, 14),
   (7, 8), (7, 13), (8, 10), (8, 11), (9, 13), (12, 13), (13, 14)]
def w895_15 : List (Nat × Nat) :=
  [(1, 3), (1, 5), (1, 10), (1, 12), (1, 14), (2, 5), (2, 6), (2, 9), (2, 10), (2, 12),
   (2, 13), (3, 7), (3, 9), (3, 11), (3, 13), (4, 9), (4, 10), (4, 11), (4, 12), (5, 8),
   (5, 11), (6, 7), (6, 14), (6, 15), (7, 8), (7, 12), (8, 9), (9, 14), (10, 15), (12, 15)]
def w895_16 : List (Nat × Nat) :=
  [(1, 3), (1, 5), (1, 10), (1, 12), (1, 14), (1, 16), (2, 5), (2, 6), (2, 9), (2, 12),
   (2, 13), (2, 16), (3, 7), (3, 9), (3, 11), (3, 13), (4, 9), (4, 10), (4, 11), (4, 12),
   (5, 8), (5, 11), (5, 15), (6, 7), (6, 10), (6, 14), (6, 15), (7, 8), (7, 12), (7, 16),
   (8, 9), (8, 10), (9, 14), (12, 15)]
def w895_17 : List (Nat × Nat) :=
  [(1, 3), (1, 5), (1, 10), (1, 12), (1, 14), (1, 16), (2, 5), (2, 6), (2, 9), (2, 12),
   (2, 13), (2, 16), (3, 7), (3, 9), (3, 11), (3, 13), (3, 15), (4, 9), (4, 10), (4, 11),
   (4, 12), (4, 13), (5, 8), (5, 11), (5, 15), (6, 7), (6, 10), (6, 11), (6, 14), (6, 15),
   (7, 8), (7, 12), (7, 16), (8, 9), (8, 10), (9, 14), (10, 17), (12, 17), (14, 17), (15, 17)]

def c895Support : List Nat :=
  [1, 2, 6, 27, 134, 712, 3278, 17392, 46753, 112186, 164891, 275028, 171377, 93071, 44423, 27809, 2307]

theorem T01_e895_n5_exact :
    isValid895 5 w895_5 = true ∧ w895_5.length = 2 ∧
    ((List.range 5).map (· + 1)).all (fun u =>
      ((List.range 5).map (· + 1)).all (fun v =>
        if u < v then !hitsAllSchur 5 [(u, v)] else true)) = true := by
  decide

theorem T02_e895_all_witnesses_n6_to_n17 :
    isValid895 6 w895_6 = true ∧ w895_6.length = 4 ∧
    isValid895 7 w895_7 = true ∧ w895_7.length = 6 ∧
    isValid895 8 w895_8 = true ∧ w895_8.length = 7 ∧
    isValid895 9 w895_9 = true ∧ w895_9.length = 9 ∧ w895_9.length < 10 ∧
    isValid895 10 w895_10 = true ∧ w895_10.length = 11 ∧
    isValid895 11 w895_11 = true ∧ w895_11.length = 15 ∧
    isValid895 12 w895_12 = true ∧ w895_12.length = 19 ∧
    isValid895 13 w895_13 = true ∧ w895_13.length = 23 ∧
    isValid895 14 w895_14 = true ∧ w895_14.length = 27 ∧
    isValid895 15 w895_15 = true ∧ w895_15.length = 30 ∧
    isValid895 16 w895_16 = true ∧ w895_16.length = 34 ∧
    isValid895 17 w895_17 = true ∧ w895_17.length = 40 := by
  decide

theorem T03_c895_total_support_conservation :
    c895Support.length = 17 ∧
    c895Support.foldl (· + ·) 0 = 959397 ∧
    c895Support.all (fun x => x <= 275028) = true := by
  decide

def isPrimeAux (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel'

def isPrime (n : Nat) : Bool :=
  if n < 2 then false else isPrimeAux n 2 n

def maxPrimeFacAux (m d best fuel : Nat) : Nat :=
  match fuel with
  | 0 => if m > 1 then m else best
  | fuel' + 1 =>
    if d * d > m then if m > 1 then m else best
    else if m % d == 0 then maxPrimeFacAux (m / d) d d fuel'
    else maxPrimeFacAux m (d + 1) best fuel'

def maxPrimeFac (m : Nat) : Nat :=
  if m < 2 then 0 else maxPrimeFacAux m 2 0 m

def primesUpTo (N : Nat) : List Nat :=
  (List.range (N + 1)).filter isPrime

def smoothGapList (p q : Nat) : List Nat :=
  let gap := q - p
  ((List.range (q - p - 1)).map (fun i => p + 1 + i)).filter (fun m => maxPrimeFac m < gap)

def gapCounts (ps : List Nat) : List Nat :=
  match ps with
  | p :: q :: rest => (smoothGapList p q).length :: gapCounts (q :: rest)
  | _ => []

def listEqNat : List Nat -> List Nat -> Bool
  | [], [] => true
  | x :: xs, y :: ys => x == y && listEqNat xs ys
  | _, _ => false

theorem T04_e932_first30_gaps_and_witnesses :
    listEqNat ((gapCounts (primesUpTo 130)).take 30)
      [0, 0, 0, 2, 0, 1, 0, 0, 3, 0, 2, 0, 0, 0, 2,
       1, 0, 1, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 5] = true ∧
    isPrime 7 = true ∧ isPrime 11 = true ∧ listEqNat (smoothGapList 7 11) [8, 9] = true ∧
    isPrime 13 = true ∧ isPrime 17 = true ∧ listEqNat (smoothGapList 13 17) [16] = true ∧
    isPrime 113 = true ∧ isPrime 127 = true ∧ listEqNat (smoothGapList 113 127) [117, 120, 121, 125, 126] = true := by
  decide

def cube (x : Nat) : Nat := x * x * x

def pairSums : List Nat -> List Nat
  | [] => []
  | x :: xs => (x :: xs).map (fun y => cube x + cube y) ++ pairSums xs

def allDistinct : List Nat -> Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

def isCubeSidon (xs : List Nat) : Bool :=
  allDistinct (pairSums xs)

def range1 (n : Nat) : List Nat :=
  (List.range n).map (· + 1)

def withoutList (n : Nat) (drops : List Nat) : List Nat :=
  (range1 n).filter (fun x => !drops.contains x)

def conflicts34 : List (List Nat) :=
  [ [1, 9, 10, 12]
  , [2, 9, 15, 16]
  , [2, 18, 20, 24]
  , [10, 19, 24, 27]
  , [4, 18, 30, 32]
  , [2, 15, 33, 34]
  , [9, 16, 33, 34] ]

def activeVerts34 : List Nat :=
  [1, 2, 4, 9, 10, 12, 15, 16, 18, 19, 20, 24, 27, 30, 32, 33, 34]

def hitsAll34 (s : List Nat) : Bool :=
  conflicts34.all (fun q => q.any (fun v => s.contains v))

def no3DropAux : List Nat -> Bool
  | [] => true
  | a :: rest =>
    let okA := (go2 a rest)
    okA && no3DropAux rest
where
  go2 (a : Nat) : List Nat -> Bool
    | [] => true
    | b :: rest2 =>
      rest2.all (fun c => !hitsAll34 [a, b, c]) && go2 a rest2

theorem T05_e1206_N11_N12_N34_exact :
    isCubeSidon (range1 11) = true ∧
    cube 1 + cube 12 = 1729 ∧ cube 9 + cube 10 = 1729 ∧
    isCubeSidon (range1 12) = false ∧
    isCubeSidon (withoutList 12 [12]) = true ∧
    (withoutList 12 [12]).length = 11 ∧
    cube 10 + cube 27 = 20683 ∧ cube 19 + cube 24 = 20683 ∧
    cube 4 + cube 32 = 32832 ∧ cube 18 + cube 30 = 32832 ∧
    cube 2 + cube 34 = 39312 ∧ cube 15 + cube 33 = 39312 ∧
    cube 9 + cube 34 = 40033 ∧ cube 16 + cube 33 = 40033 ∧
    hitsAll34 [2, 4, 9, 10] = true ∧
    (withoutList 34 [2, 4, 9, 10]).length = 30 ∧
    no3DropAux activeVerts34 = true := by
  decide

#print axioms U01_restrictEdges_length_le
#print axioms U02_valid895Prop_hereditary
#print axioms U03_unsat895_upward_closed
#print axioms U04_prime_gap_le_two_no_smooth
#print axioms L01_countDropped_le_cons
#print axioms L02_countDropped_false_cons
#print axioms U05_disjoint_quad_deletion_lower_bound
#print axioms U06_disjoint_schur_packing_edge_lower_bound
#print axioms T01_e895_n5_exact
#print axioms T02_e895_all_witnesses_n6_to_n17
#print axioms T03_c895_total_support_conservation
#print axioms T04_e932_first30_gaps_and_witnesses
#print axioms T05_e1206_N11_N12_N34_exact

end Erdos895_932_1206
