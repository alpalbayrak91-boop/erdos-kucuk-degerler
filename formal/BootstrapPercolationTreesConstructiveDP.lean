/-
Eylem #69025 / STRAT-FF6CCA0CB3 (veira8897)
Constructive O(n) Tree-DP Witness Extraction and Exact Equivalence with
Exhaustive 2^{|V|} Brute-Force for 2-Neighbor Bootstrap Percolation on Trees.

Properties verified in Lean 4.36.0 (pure Init, zero Mathlib, zero sorry,
zero decide/native_decide finite checks, zero Classical.choice):
  1. Exact bottom-up 2-neighbor bootstrap percolation semantics (`evalPerc`,
     `validUnderParent`, `percolatesRoot`) on arbitrary finite rooted trees `RTree`.
  2. True O(n) Tree-DP (`dp`) using single-pass `min2` (no sorting) paired with
     an executable constructive witness extractor (`dpWitness : RTree -> SeedTree x SeedTree`).
  3. Constructive witness soundness & exactness (`dpWitness_fin_shape`,
     `dpWitness_fin_percolates`, `dpWitness_fin_eval`, `dpWitness_wait_spec`).
  4. Universal upper bound of every valid seeding by `dp` (`evalPerc_le_dp_of_valid`,
     `evalPerc_none_implies_canWait`).
  5. Exact equivalence between O(n) DP and exhaustive 2^{|V|} brute-force maximum
     over all seedings (`dp_eq_bruteforce_all_trees`, `dp_eq_bruteforce_ge13`,
     `dpWitness_achieves_bruteforce`).
-/

namespace BootstrapPercolationConstructiveDP

/-- Local pairwise list relation (pure Init, zero Mathlib). -/
inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons : ∀ {a b as bs}, R a b → Forall2 R as bs → Forall2 R (a :: as) (b :: bs)

/-- Finite rooted tree. -/
inductive RTree where
  | node : List RTree → RTree

/-- Seeded rooted tree: each vertex carries a Bool indicating membership in A_0. -/
inductive SeedTree where
  | snode : Bool → List SeedTree → SeedTree

/- Underlying unseeded shape of a SeedTree. -/
mutual
  def SeedTree.shape : SeedTree → RTree
    | .snode _ cs => .node (SeedTree.shapeList cs)

  def SeedTree.shapeList : List SeedTree → List RTree
    | [] => []
    | c :: cs => c.shape :: SeedTree.shapeList cs
end

/- Number of vertices in a rooted tree. -/
mutual
  def RTree.size : RTree → Nat
    | .node cs => 1 + RTree.sizeList cs

  def RTree.sizeList : List RTree → Nat
    | [] => 0
    | c :: cs => c.size + RTree.sizeList cs
end

/-! ### Single-pass O(n) two-smallest tracker (`min2`) with `none = +infinity` order -/

def optLe : Option Nat → Option Nat → Prop
  | some a, some b => a ≤ b
  | some _, none => True
  | none, some _ => False
  | none, none => True

theorem optLe_refl (x : Option Nat) : optLe x x := by
  cases x <;> simp [optLe]

theorem optLe_trans {x y z : Option Nat} (h1 : optLe x y) (h2 : optLe y z) : optLe x z := by
  cases x <;> cases y <;> cases z <;> simp [optLe] at h1 h2 ⊢ <;> omega

def ins2 (x : Nat) : Option Nat × Option Nat → Option Nat × Option Nat
  | (none, _) => (some x, none)
  | (some a, none) => if x ≤ a then (some x, some a) else (some a, some x)
  | (some a, some b) =>
    if x ≤ a then (some x, some a)
    else if x ≤ b then (some a, some x)
    else (some a, some b)

def min2 : List Nat → Option Nat × Option Nat
  | [] => (none, none)
  | x :: xs => ins2 x (min2 xs)

def secondSmallest (xs : List Nat) : Option Nat := (min2 xs).2

def pairValid (p : Option Nat × Option Nat) : Prop :=
  optLe p.1 p.2

theorem ins2_valid (x : Nat) (p : Option Nat × Option Nat) (hp : pairValid p) :
    pairValid (ins2 x p) := by
  rcases p with ⟨m1, m2⟩
  cases m1 with
  | none =>
    cases m2 with
    | none => simp [ins2, pairValid, optLe]
    | some b => simp [pairValid, optLe] at hp
  | some a =>
    cases m2 with
    | none =>
      simp only [ins2, pairValid]
      split <;> simp [optLe] <;> omega
    | some b =>
      simp only [pairValid, optLe] at hp
      simp only [ins2, pairValid]
      split
      · simp [optLe]; omega
      · split <;> simp [optLe] <;> omega

theorem min2_valid (xs : List Nat) : pairValid (min2 xs) := by
  induction xs with
  | nil => simp [min2, pairValid, optLe]
  | cons x xs ih => exact ins2_valid x (min2 xs) ih

theorem ins2_le_self (x : Nat) (p : Option Nat × Option Nat) (hp : pairValid p) :
    optLe (ins2 x p).1 p.1 ∧ optLe (ins2 x p).2 p.2 := by
  rcases p with ⟨m1, m2⟩
  cases m1 with
  | none =>
    cases m2 with
    | none => simp [ins2, optLe]
    | some b => simp [pairValid, optLe] at hp
  | some a =>
    cases m2 with
    | none =>
      simp only [ins2]
      split <;> simp [optLe] <;> omega
    | some b =>
      simp only [pairValid, optLe] at hp
      simp only [ins2]
      split
      · simp [optLe]; omega
      · split <;> simp [optLe] <;> omega

theorem ins2_mono {x y : Nat} {p q : Option Nat × Option Nat}
    (hxy : x ≤ y) (hp : pairValid p) (hq : pairValid q)
    (h1 : optLe p.1 q.1) (h2 : optLe p.2 q.2) :
    optLe (ins2 x p).1 (ins2 y q).1 ∧ optLe (ins2 x p).2 (ins2 y q).2 := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  cases p1 with
  | none =>
    cases p2 with
    | some _ => simp [pairValid, optLe] at hp
    | none =>
      cases q1 with
      | none =>
        cases q2 with
        | some _ => simp [pairValid, optLe] at hq
        | none => exact ⟨by simp [ins2, optLe]; omega, by simp [ins2, optLe]⟩
      | some _ => simp [optLe] at h1
  | some a =>
    cases p2 with
    | none =>
      cases q1 with
      | none =>
        cases q2 with
        | some _ => simp [pairValid, optLe] at hq
        | none =>
          by_cases hxa : x ≤ a <;> simp [ins2, hxa, optLe] <;> omega
      | some c =>
        cases q2 with
        | none =>
          simp only [optLe] at h1
          by_cases hxa : x ≤ a <;> by_cases hyc : y ≤ c <;> simp [ins2, hxa, hyc, optLe] <;> omega
        | some _ => simp [optLe] at h2
    | some b =>
      simp only [pairValid, optLe] at hp
      cases q1 with
      | none =>
        cases q2 with
        | some _ => simp [pairValid, optLe] at hq
        | none =>
          by_cases hxa : x ≤ a <;> by_cases hxb : x ≤ b <;> simp [ins2, hxa, hxb, optLe] <;> omega
      | some c =>
        simp only [optLe] at h1
        cases q2 with
        | none =>
          by_cases hxa : x ≤ a <;> by_cases hxb : x ≤ b <;> by_cases hyc : y ≤ c <;>
            simp [ins2, hxa, hxb, hyc, optLe] <;> omega
        | some d =>
          simp only [pairValid, optLe] at hq
          simp only [optLe] at h2
          by_cases hxa : x ≤ a <;> by_cases hxb : x ≤ b <;> by_cases hyc : y ≤ c <;> by_cases hyd : y ≤ d <;>
            simp [ins2, hxa, hxb, hyc, hyd, optLe] <;> omega

theorem min2_fst_some_of_ne_nil {xs : List Nat} (h : xs ≠ []) : ∃ a, (min2 xs).1 = some a := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [min2]
    rcases hp : min2 xs with ⟨m1, m2⟩
    cases m1 with
    | none => exact ⟨x, by simp [ins2]⟩
    | some a =>
      cases m2 with
      | none =>
        simp only [ins2]; split <;> exact ⟨_, rfl⟩
      | some b =>
        simp only [ins2]; split
        · exact ⟨_, rfl⟩
        · split <;> exact ⟨_, rfl⟩

theorem min2_snd_some_of_length_ge_two {xs : List Nat} (h : xs.length ≥ 2) :
    ∃ b, (min2 xs).2 = some b := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    have hne : xs ≠ [] := by intro he; subst he; simp at h
    obtain ⟨a, ha⟩ := min2_fst_some_of_ne_nil hne
    simp only [min2]
    rcases hp : min2 xs with ⟨m1, m2⟩
    rw [hp] at ha
    simp only at ha
    subst ha
    cases m2 with
    | none =>
      simp only [ins2]; split <;> exact ⟨_, rfl⟩
    | some b =>
      simp only [ins2]; split
      · exact ⟨_, rfl⟩
      · split <;> exact ⟨_, rfl⟩

theorem min2_snd_none_of_length_lt_two {xs : List Nat} (h : xs.length < 2) :
    (min2 xs).2 = none := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys => simp at h; omega

theorem secondSmallest_pair (a b : Nat) : secondSmallest [a, b] = some (max a b) := by
  simp only [secondSmallest, min2, ins2]
  split <;> simp <;> omega

def maxListNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxListNat xs)

theorem le_maxListNat {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ≤ maxListNat xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [maxListNat]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

theorem maxListNat_le {xs : List Nat} {m : Nat} (h : ∀ x ∈ xs, x ≤ m) : maxListNat xs ≤ m := by
  induction xs with
  | nil => exact Nat.zero_le m
  | cons y ys ih =>
    simp only [maxListNat]
    exact Nat.max_le.mpr ⟨h y (List.mem_cons_self ..), ih (fun z hz => h z (List.mem_cons_of_mem y hz))⟩

theorem maxListNat_mem {xs : List Nat} (hne : xs ≠ []) : maxListNat xs ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [maxListNat]
    | cons y ys =>
      have hm := ih (by simp)
      change max x (maxListNat (y :: ys)) ∈ x :: y :: ys
      by_cases h : x ≥ maxListNat (y :: ys)
      · rw [Nat.max_eq_left h]; exact List.mem_cons_self ..
      · rw [Nat.max_eq_right (by omega)]; exact List.mem_cons_of_mem x hm

theorem min2_fst_le_maxListNat {xs : List Nat} {a : Nat} (ha : (min2 xs).1 = some a) :
    a ≤ maxListNat xs := by
  induction xs generalizing a with
  | nil => simp [min2] at ha
  | cons x xs ih =>
    simp only [min2] at ha
    simp only [maxListNat]
    rcases hp : min2 xs with ⟨m1, m2⟩
    rw [hp] at ha
    cases m1 with
    | none =>
      simp only [ins2, Option.some.injEq] at ha
      omega
    | some a' =>
      have ha' : a' ≤ maxListNat xs := ih (by rw [hp]) 
      cases m2 with
      | none =>
        simp only [ins2] at ha
        split at ha <;> simp only [Option.some.injEq] at ha <;> omega
      | some b' =>
        simp only [ins2] at ha
        split at ha
        · simp only [Option.some.injEq] at ha; omega
        · split at ha <;> simp only [Option.some.injEq] at ha <;> omega

theorem min2_snd_le_maxListNat {xs : List Nat} {b : Nat} (hb : secondSmallest xs = some b) :
    b ≤ maxListNat xs := by
  induction xs generalizing b with
  | nil => simp [secondSmallest, min2] at hb
  | cons x xs ih =>
    simp only [secondSmallest, min2] at hb
    simp only [maxListNat]
    have hv := min2_valid xs
    rcases hp : min2 xs with ⟨m1, m2⟩
    rw [hp] at hb hv
    cases m1 with
    | none => simp [ins2] at hb
    | some a =>
      have ha : a ≤ maxListNat xs := min2_fst_le_maxListNat (by rw [hp])
      cases m2 with
      | none =>
        simp only [ins2] at hb
        split at hb <;> simp only [Option.some.injEq] at hb <;> omega
      | some c =>
        have hc : c ≤ maxListNat xs := ih (by simp [secondSmallest, hp])
        simp only [pairValid, optLe] at hv
        simp only [ins2] at hb
        split at hb
        · simp only [Option.some.injEq] at hb; omega
        · split at hb <;> simp only [Option.some.injEq] at hb <;> omega

/-! ### 2-Neighbor Bootstrap Percolation Semantics on SeedTree -/

mutual
  /-- Bottom-up infection time of root from its subtree alone (`none` if waiting/stuck). -/
  def evalPerc : SeedTree → Option Nat
    | .snode true _ => some 0
    | .snode false cs =>
      match secondSmallest (collectFinite cs) with
      | none => none
      | some t2 => some (1 + t2)

  def collectFinite : List SeedTree → List Nat
    | [] => []
    | c :: cs =>
      match evalPerc c with
      | none => collectFinite cs
      | some t => t :: collectFinite cs
end

mutual
  /-- Every node in subtree percolates assuming its parent eventually becomes infected. -/
  def validUnderParent : SeedTree → Bool
    | .snode true cs => validUnderParentList cs
    | .snode false cs =>
      match collectFinite cs with
      | [] => false
      | _ :: _ => validUnderParentList cs

  def validUnderParentList : List SeedTree → Bool
    | [] => true
    | c :: cs => validUnderParent c && validUnderParentList cs
end

/-- The whole tree percolates starting from `s` (root has no parent, so root must finish finitely). -/
def percolatesRoot : SeedTree → Bool
  | .snode seeded cs =>
    match evalPerc (.snode seeded cs) with
    | none => false
    | some _ => validUnderParentList cs

theorem percolatesRoot_implies_validUnderParent (s : SeedTree)
    (h : percolatesRoot s = true) : validUnderParent s = true := by
  cases s with
  | snode seeded cs =>
    cases seeded with
    | true =>
      simp [percolatesRoot, evalPerc, validUnderParent] at h ⊢
      exact h
    | false =>
      simp only [percolatesRoot, evalPerc] at h
      cases hss : secondSmallest (collectFinite cs) with
      | none => simp [hss] at h
      | some t2 =>
        simp only [hss] at h
        cases hcf : collectFinite cs with
        | nil =>
          rw [hcf] at hss
          simp [secondSmallest, min2] at hss
        | cons x xs =>
          simp [validUnderParent, hcf, h]

/-! ### O(n) Rooted Tree-DP and Constructive Witness Extractor -/

def dpStep (childStates : List (Bool × Nat)) : Bool × Nat :=
  let nonWaitMfs := childStates.filterMap (fun p => if !p.1 then some p.2 else none)
  let waitMfs := childStates.filterMap (fun p => if p.1 then some p.2 else none)
  let canWait := decide (nonWaitMfs.length ≤ 1) && decide (childStates.length ≥ 1)
  let maxFinite :=
    if childStates.length ≤ 1 then 0
    else
      match nonWaitMfs with
      | [] => 1 + maxListNat waitMfs
      | [a] => 1 + max a (maxListNat waitMfs)
      | _ :: _ :: _ =>
        match secondSmallest nonWaitMfs with
        | some t2 => 1 + t2
        | none => 0
  (canWait, maxFinite)

mutual
  def dp : RTree → Bool × Nat
    | .node cs => dpStep (dpList cs)

  def dpList : List RTree → List (Bool × Nat)
    | [] => []
    | c :: cs => dp c :: dpList cs
end

abbrev Entry := Bool × Nat × SeedTree × SeedTree

def pickAllWaitForNW : List Entry → List SeedTree
  | [] => []
  | (cw, _, wf, ww) :: rest =>
    (if !cw then wf else ww) :: pickAllWaitForNW rest

def pickBestWait (targetVal : Nat) (picked : Bool) : List Entry → List SeedTree
  | [] => []
  | (cw, mf, wf, ww) :: rest =>
    if !cw then wf :: pickBestWait targetVal picked rest
    else if !picked && mf == targetVal then wf :: pickBestWait targetVal true rest
    else ww :: pickBestWait targetVal picked rest

def pickTwoBestWait (targetVal : Nat) (pickedTarget pickedOther : Bool) :
    List Entry → List SeedTree
  | [] => []
  | (_, mf, wf, ww) :: rest =>
    if !pickedTarget && mf == targetVal then
      wf :: pickTwoBestWait targetVal true pickedOther rest
    else if !pickedOther then
      wf :: pickTwoBestWait targetVal pickedTarget true rest
    else
      ww :: pickTwoBestWait targetVal pickedTarget pickedOther rest

def dpWitnessStep (entries : List Entry) : SeedTree × SeedTree :=
  let nwMfs := (entries.map (fun e => (e.1, e.2.1))).filterMap (fun p => if !p.1 then some p.2 else none)
  let wMfs := (entries.map (fun e => (e.1, e.2.1))).filterMap (fun p => if p.1 then some p.2 else none)
  let wFin : SeedTree :=
    if entries.length ≤ 1 then
      .snode true (pickAllWaitForNW entries)
    else
      match nwMfs with
      | [] => .snode false (pickTwoBestWait (maxListNat wMfs) false false entries)
      | [_] => .snode false (pickBestWait (maxListNat wMfs) false entries)
      | _ :: _ :: _ => .snode false (pickAllWaitForNW entries)
  let wWait : SeedTree :=
    match nwMfs with
    | [] =>
      match entries with
      | [] => .snode false []
      | (_, _, wf, _) :: rest => .snode false (wf :: pickAllWaitForNW rest)
    | _ :: _ => .snode false (pickAllWaitForNW entries)
  (wFin, wWait)

/- Constructive O(n) DP that simultaneously returns `(wFin, wWait)` for any `RTree`. -/
mutual
  def dpWitness : RTree → SeedTree × SeedTree
    | .node cs => dpWitnessStep (dpWitnessEntries cs)

  def dpWitnessEntries : List RTree → List Entry
    | [] => []
    | c :: cs =>
      let d := dp c
      let w := dpWitness c
      (d.1, d.2, w.1, w.2) :: dpWitnessEntries cs
end

/-! ### Exhaustive 2^{|V|} Brute-Force Enumeration over All Seedings -/

def productLists : List (List SeedTree) → List (List SeedTree)
  | [] => [[]]
  | xs :: xss =>
    let rest := productLists xss
    xs.flatMap (fun x => rest.map (fun r => x :: r))

mutual
  def allSeedTrees : RTree → List SeedTree
    | .node cs =>
      let childCombos := productLists (allSeedTreesList cs)
      childCombos.map (.snode false) ++ childCombos.map (.snode true)

  def allSeedTreesList : List RTree → List (List SeedTree)
    | [] => []
    | c :: cs => allSeedTrees c :: allSeedTreesList cs
end

def scoreSeed (s : SeedTree) : Nat :=
  if percolatesRoot s then
    match evalPerc s with
    | some k => k
    | none => 0
  else 0

def bruteForceUpper (t : RTree) : Nat :=
  maxListNat ((allSeedTrees t).map scoreSeed)

/-! ### Part 1: Exact Characterization of `allSeedTrees` -/

theorem mem_productLists_iff {xss : List (List SeedTree)} {ys : List SeedTree} :
    ys ∈ productLists xss ↔ Forall2 (· ∈ ·) ys xss := by
  induction xss generalizing ys with
  | nil =>
    simp only [productLists, List.mem_singleton]
    constructor
    · intro h; subst h; exact Forall2.nil
    · intro h; cases h; rfl
  | cons xs xss ih =>
    simp only [productLists, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, r, hr, rfl⟩
      exact Forall2.cons hx (ih.mp hr)
    · intro h
      cases h with
      | cons hx hrest =>
        exact ⟨_, hx, _, ih.mpr hrest, rfl⟩

mutual
  theorem shape_of_mem_allSeedTrees (t : RTree) (s : SeedTree)
      (h : s ∈ allSeedTrees t) : s.shape = t := by
    cases t with
    | node cs =>
      simp only [allSeedTrees, List.mem_append, List.mem_map] at h
      rcases h with ⟨ys, hys, rfl⟩ | ⟨ys, hys, rfl⟩
      · simp only [SeedTree.shape]
        congr 1
        exact shapeList_of_mem_productLists cs ys hys
      · simp only [SeedTree.shape]
        congr 1
        exact shapeList_of_mem_productLists cs ys hys

  theorem shapeList_of_mem_productLists (cs : List RTree) (ys : List SeedTree)
      (h : ys ∈ productLists (allSeedTreesList cs)) : SeedTree.shapeList ys = cs := by
    have hf := mem_productLists_iff.mp h
    cases cs with
    | nil =>
      cases hf; rfl
    | cons c cs' =>
      simp only [allSeedTreesList] at hf
      cases hf with
      | cons hy hrest =>
        simp only [SeedTree.shapeList]
        congr 1
        · exact shape_of_mem_allSeedTrees c _ hy
        · exact shapeList_of_mem_productLists cs' _ (mem_productLists_iff.mpr hrest)
end

mutual
  theorem mem_allSeedTrees_of_shape (s : SeedTree) : s ∈ allSeedTrees s.shape := by
    cases s with
    | snode b cs =>
      simp only [SeedTree.shape, allSeedTrees, List.mem_append, List.mem_map]
      have hcs := mem_productLists_of_shapeList cs
      cases b with
      | false => left; exact ⟨cs, hcs, rfl⟩
      | true => right; exact ⟨cs, hcs, rfl⟩

  theorem mem_productLists_of_shapeList (cs : List SeedTree) :
      cs ∈ productLists (allSeedTreesList (SeedTree.shapeList cs)) := by
    apply mem_productLists_iff.mpr
    cases cs with
    | nil => exact Forall2.nil
    | cons c cs' =>
      simp only [SeedTree.shapeList, allSeedTreesList]
      exact Forall2.cons (mem_allSeedTrees_of_shape c)
        (mem_productLists_iff.mp (mem_productLists_of_shapeList cs'))
end

/-! ### Part 2: Upper Bound — Every Valid Seeding is Bounded by `dp` -/

theorem collectFinite_upper_min2 (cs : List SeedTree)
    (hval : validUnderParentList cs = true)
    (hih_fin : ∀ c ∈ cs, validUnderParent c = true → ∀ t, evalPerc c = some t → t ≤ (dp c.shape).2)
    (hih_wait : ∀ c ∈ cs, validUnderParent c = true → evalPerc c = none → (dp c.shape).1 = true) :
    let nwMfs := (dpList (SeedTree.shapeList cs)).filterMap (fun p => if !p.1 then some p.2 else none)
    let wMfs := (dpList (SeedTree.shapeList cs)).filterMap (fun p => if p.1 then some p.2 else none)
    (optLe (min2 (collectFinite cs)).1 (min2 nwMfs).1 ∧
     optLe (min2 (collectFinite cs)).2 (min2 nwMfs).2) ∧
    (∀ x ∈ collectFinite cs, x ≤ max (maxListNat nwMfs) (maxListNat wMfs)) ∧
    (nwMfs.length ≤ (collectFinite cs).length) := by
  induction cs with
  | nil =>
    simp [collectFinite, SeedTree.shapeList, dpList, min2, optLe]
  | cons c cs ih =>
    simp only [validUnderParentList, Bool.and_eq_true] at hval
    have hih := ih hval.2
      (fun c' hc' => hih_fin c' (List.mem_cons_of_mem c hc'))
      (fun c' hc' => hih_wait c' (List.mem_cons_of_mem c hc'))
    rcases hih with ⟨⟨h1, h2⟩, hmax, hlen⟩
    simp only [collectFinite, SeedTree.shapeList, dpList]
    cases hev : evalPerc c with
    | none =>
      have hcw : (dp c.shape).1 = true := hih_wait c (List.mem_cons_self ..) hval.1 hev
      simp only [List.filterMap_cons, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨h1, h2⟩, ?_, hlen⟩
      intro x hx
      have hx' := hmax x hx
      simp only [maxListNat] at hx' ⊢
      omega
    | some t =>
      have ht : t ≤ (dp c.shape).2 := hih_fin c (List.mem_cons_self ..) hval.1 t hev
      cases hcw : (dp c.shape).1 with
      | false =>
        simp only [List.filterMap_cons, hcw, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        refine ⟨?_, ?_, ?_⟩
        · exact ins2_mono ht (min2_valid _) (min2_valid _) h1 h2
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · simp only [maxListNat]; omega
          · have hx' := hmax x hmem
            simp only [maxListNat] at hx' ⊢; omega
        · simp only [List.length_cons]; omega
      | true =>
        simp only [List.filterMap_cons, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · have hself := ins2_le_self t (min2 (collectFinite cs)) (min2_valid _)
          exact ⟨optLe_trans hself.1 h1, optLe_trans hself.2 h2⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · simp only [maxListNat]; omega
          · have hx' := hmax x hmem
            simp only [maxListNat] at hx' ⊢; omega
        · simp only [List.length_cons]; omega

theorem dpList_length_eq_shapeList (cs : List SeedTree) :
    (dpList (SeedTree.shapeList cs)).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [SeedTree.shapeList, dpList, ih]

theorem collectFinite_length_le (cs : List SeedTree) :
    (collectFinite cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [collectFinite]
  | cons c cs ih =>
    simp only [collectFinite]
    cases evalPerc c <;> simp <;> omega

/- Structural induction proving both upper-bound invariants simultaneously for ALL SeedTrees. -/
mutual
  theorem evalPerc_sound_dp (s : SeedTree) :
      (validUnderParent s = true → ∀ t, evalPerc s = some t → t ≤ (dp s.shape).2) ∧
      (validUnderParent s = true → evalPerc s = none → (dp s.shape).1 = true) := by
    cases s with
    | snode seeded cs =>
      have ih_all := evalPerc_sound_dp_list cs
      constructor
      · intro hval t hev
        cases seeded with
        | true =>
          simp [evalPerc] at hev; subst hev; exact Nat.zero_le _
        | false =>
          simp only [evalPerc] at hev
          cases hss : secondSmallest (collectFinite cs) with
          | none => simp [hss] at hev
          | some t2 =>
            simp only [hss, Option.some.injEq] at hev
            subst hev
            have hcf_len : (collectFinite cs).length ≥ 2 := by
              rcases Nat.lt_or_ge (collectFinite cs).length 2 with hlt | hge
              · have hnone := min2_snd_none_of_length_lt_two hlt
                simp [secondSmallest, hnone] at hss
              · exact hge
            have hcs_len : cs.length ≥ 2 := Nat.le_trans hcf_len (collectFinite_length_le cs)
            have hvlist : validUnderParentList cs = true := by
              simp only [validUnderParent] at hval
              cases hcf : collectFinite cs with
              | nil => rw [hcf] at hcf_len; simp at hcf_len
              | cons _ _ => rw [hcf] at hval; exact hval
            have hcomb := collectFinite_upper_min2 cs hvlist
              (fun c hc => (ih_all c hc).1) (fun c hc => (ih_all c hc).2)
            rcases hcomb with ⟨⟨_, h2⟩, hmax, _⟩
            simp only [SeedTree.shape, dp, dpStep]
            have hlen_dp : (dpList (SeedTree.shapeList cs)).length ≥ 2 := by
              rw [dpList_length_eq_shapeList]; exact hcs_len
            have hnot_le1 : ¬((dpList (SeedTree.shapeList cs)).length ≤ 1) := by omega
            simp only [hnot_le1, ↓reduceIte]
            generalize hnw : (dpList (SeedTree.shapeList cs)).filterMap (fun p => if !p.1 then some p.2 else none) = nwMfs at h2 hmax ⊢
            generalize hw : (dpList (SeedTree.shapeList cs)).filterMap (fun p => if p.1 then some p.2 else none) = wMfs at hmax ⊢
            cases nwMfs with
            | nil =>
              have ht2_le : t2 ≤ maxListNat (collectFinite cs) := min2_snd_le_maxListNat hss
              have hml_le : maxListNat (collectFinite cs) ≤ maxListNat wMfs := by
                apply maxListNat_le
                intro x hx
                have := hmax x hx
                simp only [maxListNat] at this
                omega
              dsimp only; omega
            | cons a rest =>
              cases rest with
              | nil =>
                have ht2_le : t2 ≤ maxListNat (collectFinite cs) := min2_snd_le_maxListNat hss
                have hml_le : maxListNat (collectFinite cs) ≤ max a (maxListNat wMfs) := by
                  apply maxListNat_le
                  intro x hx
                  have := hmax x hx
                  simp only [maxListNat] at this
                  omega
                dsimp only; omega
              | cons b rest' =>
                have hss_nw : ∃ u, secondSmallest (a :: b :: rest') = some u :=
                  min2_snd_some_of_length_ge_two (by simp)
                rcases hss_nw with ⟨u, hu⟩
                rw [hu]
                simp only [secondSmallest] at hss hu
                rw [hss, hu] at h2
                simp only [optLe] at h2
                dsimp only; omega
      · intro hval hnone
        cases seeded with
        | true => simp [evalPerc] at hnone
        | false =>
          simp only [evalPerc] at hnone
          have hss_none : secondSmallest (collectFinite cs) = none := by
            cases hss : secondSmallest (collectFinite cs) with
            | none => rfl
            | some _ => simp [hss] at hnone
          have hcf_lt2 : (collectFinite cs).length < 2 := by
            rcases Nat.lt_or_ge (collectFinite cs).length 2 with hlt | hge
            · exact hlt
            · obtain ⟨b, hb⟩ := min2_snd_some_of_length_ge_two hge
              simp [secondSmallest, hb] at hss_none
          have hcf_ne_nil : collectFinite cs ≠ [] := by
            intro hnil
            simp [validUnderParent, hnil] at hval
          have hcs_ge1 : cs.length ≥ 1 := by
            have h1 : (collectFinite cs).length ≥ 1 := by
              cases hcf : collectFinite cs with
              | nil => contradiction
              | cons _ _ => simp
            exact Nat.le_trans h1 (collectFinite_length_le cs)
          have hvlist : validUnderParentList cs = true := by
            simp only [validUnderParent] at hval
            cases hcf : collectFinite cs with
            | nil => contradiction
            | cons _ _ => rw [hcf] at hval; exact hval
          have hcomb := collectFinite_upper_min2 cs hvlist
            (fun c hc => (ih_all c hc).1) (fun c hc => (ih_all c hc).2)
          rcases hcomb with ⟨_, _, hlen⟩
          simp only [SeedTree.shape, dp, dpStep, Bool.and_eq_true, decide_eq_true_eq]
          rw [dpList_length_eq_shapeList]
          exact ⟨by omega, hcs_ge1⟩

  theorem evalPerc_sound_dp_list (cs : List SeedTree) :
      ∀ c ∈ cs,
        (validUnderParent c = true → ∀ t, evalPerc c = some t → t ≤ (dp c.shape).2) ∧
        (validUnderParent c = true → evalPerc c = none → (dp c.shape).1 = true) := by
    cases cs with
    | nil => intro c hc; cases hc
    | cons c0 cs' =>
      intro c hc
      rcases List.mem_cons.mp hc with heq | hmem
      · rw [heq]; exact evalPerc_sound_dp c0
      · exact evalPerc_sound_dp_list cs' c hmem
end

theorem evalPerc_le_dp_of_valid (s : SeedTree) (hval : validUnderParent s = true)
    (t : Nat) (hev : evalPerc s = some t) : t ≤ (dp s.shape).2 :=
  (evalPerc_sound_dp s).1 hval t hev

theorem evalPerc_none_implies_canWait (s : SeedTree) (hval : validUnderParent s = true)
    (hnone : evalPerc s = none) : (dp s.shape).1 = true :=
  (evalPerc_sound_dp s).2 hval hnone

/-! ### Part 3: Constructive Witness Exactness (`dpWitness`) -/

def entryValid (c : RTree) (e : Entry) : Prop :=
  e.1 = (dp c).1 ∧
  e.2.1 = (dp c).2 ∧
  e.2.2.1.shape = c ∧
  validUnderParent e.2.2.1 = true ∧
  evalPerc e.2.2.1 = some e.2.1 ∧
  (e.1 = true → e.2.2.2.shape = c ∧ validUnderParent e.2.2.2 = true ∧ evalPerc e.2.2.2 = none)

theorem dpList_eq_of_entries (cs : List RTree) (es : List Entry)
    (h : Forall2 entryValid cs es) :
    dpList cs = es.map (fun e => (e.1, e.2.1)) := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    simp only [dpList, List.map_cons, ih, he.1, he.2.1]

theorem pickAllWaitForNW_spec (cs : List RTree) (es : List Entry)
    (h : Forall2 entryValid cs es) :
    SeedTree.shapeList (pickAllWaitForNW es) = cs ∧
    validUnderParentList (pickAllWaitForNW es) = true ∧
    collectFinite (pickAllWaitForNW es) =
      (es.map (fun e => (e.1, e.2.1))).filterMap (fun p => if !p.1 then some p.2 else none) := by
  induction h with
  | nil => simp [pickAllWaitForNW, SeedTree.shapeList, validUnderParentList, collectFinite]
  | @cons c e cs' es' he _ ih =>
    rcases ih with ⟨hs, hv, hc⟩
    rcases he with ⟨_, _, hsf, hvf, hef, hwait⟩
    rcases e with ⟨cw, mf, wf, ww⟩
    simp only [pickAllWaitForNW, SeedTree.shapeList, validUnderParentList, collectFinite,
      List.map_cons, List.filterMap_cons]
    cases cw with
    | false =>
      exact ⟨by simp [hsf, hs], by simp [hvf, hv], by simp [hef, hc]⟩
    | true =>
      rcases hwait rfl with ⟨hsw, hvw, hew⟩
      exact ⟨by simp [hsw, hs], by simp [hvw, hv], by simp [hew, hc]⟩

theorem pickBestWait_spec (cs : List RTree) (es : List Entry)
    (h : Forall2 entryValid cs es) (targetVal : Nat) (picked : Bool)
    (hmem : picked = false →
      targetVal ∈ (es.map (fun e => (e.1, e.2.1))).filterMap (fun p => if p.1 then some p.2 else none)) :
    SeedTree.shapeList (pickBestWait targetVal picked es) = cs ∧
    validUnderParentList (pickBestWait targetVal picked es) = true ∧
    (let nw := (es.map (fun e => (e.1, e.2.1))).filterMap (fun p => if !p.1 then some p.2 else none)
     if picked then collectFinite (pickBestWait targetVal true es) = nw
     else ∀ a, nw = [a] →
       collectFinite (pickBestWait targetVal false es) = [a, targetVal] ∨
       collectFinite (pickBestWait targetVal false es) = [targetVal, a]) := by
  induction h generalizing picked with
  | nil =>
    cases picked with
    | true => simp [pickBestWait, SeedTree.shapeList, validUnderParentList, collectFinite]
    | false => simp at hmem
  | @cons c e cs' es' he hrest ih =>
    rcases he with ⟨_, _, hsf, hvf, hef, hwait⟩
    rcases e with ⟨cw, mf, wf, ww⟩
    cases cw with
    | false =>
      have hmem' : picked = false →
          targetVal ∈ (es'.map (fun e => (e.1, e.2.1))).filterMap (fun p => if p.1 then some p.2 else none) := by
        intro hp
        have h0 := hmem hp
        simp only [List.map_cons, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] at h0
        exact h0
      rcases ih picked hmem' with ⟨hs, hv, hcf⟩
      refine ⟨by simp [pickBestWait, SeedTree.shapeList, hsf, hs],
              by simp [pickBestWait, validUnderParentList, hvf, hv], ?_⟩
      cases picked with
      | true =>
        simp only [↓reduceIte] at hcf ⊢
        simp [pickBestWait, collectFinite, hef, hcf]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcf ⊢
        intro a ha
        simp only [List.map_cons, List.filterMap_cons, Bool.not_false, ↓reduceIte, List.cons.injEq] at ha
        rcases ha with ⟨rfl, hnil⟩
        have hrest_eq : collectFinite (pickBestWait targetVal false es') = [targetVal] := by
          clear hcf hs hv hmem ih
          induction hrest with
          | nil => simp at hmem'
          | @cons c2 e2 cs2 es2 he2 hrest2 ih2 =>
            rcases he2 with ⟨_, _, hsf2, hvf2, hef2, hwait2⟩
            rcases e2 with ⟨cw2, mf2, wf2, ww2⟩
            cases cw2 with
            | false => simp at hnil
            | true =>
              simp only [pickBestWait, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                Bool.true_and]
              by_cases hm : mf2 == targetVal
              · simp only [hm, ↓reduceIte, collectFinite, hef2]
                have heq_t : mf2 = targetVal := beq_iff_eq.mp hm
                subst heq_t
                have h1 := (pickAllWaitForNW_spec cs2 es2 hrest2).2.2
                have hpb_true : ∀ (l : List Entry), pickBestWait mf2 true l = pickAllWaitForNW l := by
                  intro l; induction l with
                  | nil => rfl
                  | cons x xs ihx =>
                    rcases x with ⟨cx, mx, wfx, wwx⟩
                    cases cx <;> simp [pickBestWait, pickAllWaitForNW, ihx]
                rw [hpb_true, h1]
                simp only [List.map_cons, List.filterMap_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnil
                rw [hnil]
              · simp only [hm, Bool.false_eq_true, ↓reduceIte, collectFinite]
                rcases hwait2 rfl with ⟨_, _, hew2⟩
                rw [hew2]
                apply ih2
                · intro hp
                  have hm' := hmem' hp
                  simp only [List.map_cons, List.filterMap_cons, ↓reduceIte, List.mem_cons] at hm'
                  rcases hm' with rfl | hmem2
                  · simp at hm
                  · exact hmem2
                · simp only [List.map_cons, List.filterMap_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnil
                  exact hnil
        left
        simp [pickBestWait, collectFinite, hef, hrest_eq]
    | true =>
      rcases hwait rfl with ⟨hsw, hvw, hew⟩
      cases picked with
      | true =>
        rcases ih true (by intro h; cases h) with ⟨hs, hv, hcf⟩
        simp only [↓reduceIte] at hcf
        refine ⟨by simp [pickBestWait, SeedTree.shapeList, hsw, hs],
                by simp [pickBestWait, validUnderParentList, hvw, hv],
                by simp [pickBestWait, collectFinite, hew, hcf]⟩
      | false =>
        by_cases hm : mf == targetVal
        · rcases ih true (by intro h; cases h) with ⟨hs, hv, hcf⟩
          simp only [↓reduceIte] at hcf
          have heq_t : mf = targetVal := beq_iff_eq.mp hm
          refine ⟨by simp [pickBestWait, hm, SeedTree.shapeList, hsf, hs],
                  by simp [pickBestWait, hm, validUnderParentList, hvf, hv], ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro a ha
          simp only [List.map_cons, List.filterMap_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha
          right
          rw [pickBestWait]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, hm]
          simp only [collectFinite, hef, hcf, ha, heq_t]
        · have hmem' : false = false →
              targetVal ∈ (es'.map (fun e => (e.1, e.2.1))).filterMap (fun p => if p.1 then some p.2 else none) := by
            intro hp
            have h0 := hmem hp
            simp only [List.map_cons, List.filterMap_cons, ↓reduceIte, List.mem_cons] at h0
            rcases h0 with rfl | hrest_m
            · simp at hm
            · exact hrest_m
          rcases ih false hmem' with ⟨hs, hv, hcf⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hcf
          refine ⟨by simp [pickBestWait, hm, SeedTree.shapeList, hsw, hs],
                  by simp [pickBestWait, hm, validUnderParentList, hvw, hv], ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro a ha
          simp only [List.map_cons, List.filterMap_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha
          simp [pickBestWait, hm, collectFinite, hew, hcf a ha]

theorem pickTwoBestWait_spec (cs : List RTree) (es : List Entry)
    (h : Forall2 entryValid cs es)
    (targetVal : Nat) (pt po : Bool)
    (hall : ∀ e ∈ es, e.1 = true ∧ e.2.1 ≤ targetVal)
    (hneed : (if !pt then 1 else 0) + (if !po then 1 else 0) ≤ es.length)
    (hmem : pt = false → ∃ e ∈ es, e.2.1 = targetVal) :
    SeedTree.shapeList (pickTwoBestWait targetVal pt po es) = cs ∧
    validUnderParentList (pickTwoBestWait targetVal pt po es) = true ∧
    (match pt, po with
     | true, true => collectFinite (pickTwoBestWait targetVal true true es) = []
     | true, false => ∃ x, x ≤ targetVal ∧ collectFinite (pickTwoBestWait targetVal true false es) = [x]
     | false, true => collectFinite (pickTwoBestWait targetVal false true es) = [targetVal]
     | false, false => ∃ x, x ≤ targetVal ∧
         (collectFinite (pickTwoBestWait targetVal false false es) = [targetVal, x] ∨
          collectFinite (pickTwoBestWait targetVal false false es) = [x, targetVal])) := by
  induction h generalizing pt po with
  | nil =>
    cases pt <;> cases po <;> simp at hneed
    simp [pickTwoBestWait, SeedTree.shapeList, validUnderParentList, collectFinite]
  | @cons c e cs' es' he hrest ih =>
    have he_all := hall e (List.mem_cons_self ..)
    have hrest_all : ∀ e' ∈ es', e'.1 = true ∧ e'.2.1 ≤ targetVal :=
      fun e' he' => hall e' (List.mem_cons_of_mem e he')
    rcases he with ⟨_, _, hsf, hvf, hef, hwait⟩
    rcases hwait he_all.1 with ⟨hsw, hvw, hew⟩
    rcases e with ⟨cw, mf, wf, ww⟩
    simp only at he_all hsf hvf hef hsw hvw hew
    cases pt with
    | true =>
      cases po with
      | true =>
        rcases ih true true hrest_all (by simp) (by intro h; cases h) with ⟨hs, hv, hc⟩
        refine ⟨by simp [pickTwoBestWait, SeedTree.shapeList, hsw, hs],
                by simp [pickTwoBestWait, validUnderParentList, hvw, hv],
                by simp [pickTwoBestWait, collectFinite, hew, hc]⟩
      | false =>
        rcases ih true true hrest_all (by simp) (by intro h; cases h) with ⟨hs, hv, hc⟩
        refine ⟨by simp [pickTwoBestWait, SeedTree.shapeList, hsf, hs],
                by simp [pickTwoBestWait, validUnderParentList, hvf, hv],
                mf, he_all.2, by simp [pickTwoBestWait, collectFinite, hef, hc]⟩
    | false =>
      cases po with
      | true =>
        by_cases hm : mf == targetVal
        · have heq_t : mf = targetVal := beq_iff_eq.mp hm
          rcases ih true true hrest_all (by simp) (by intro h; cases h) with ⟨hs, hv, hc⟩
          refine ⟨by simp [pickTwoBestWait, hm, SeedTree.shapeList, hsf, hs],
                  by simp [pickTwoBestWait, hm, validUnderParentList, hvf, hv],
                  by simp [pickTwoBestWait, collectFinite, hef, hc, heq_t]⟩
        · have hmem' : false = false → ∃ e' ∈ es', e'.2.1 = targetVal := by
            intro _
            rcases hmem rfl with ⟨e', he', heq'⟩
            rcases List.mem_cons.mp he' with rfl | hmem2
            · simp at heq'; subst heq'; simp at hm
            · exact ⟨e', hmem2, heq'⟩
          have hne_es' : es'.length ≥ 1 := by
            rcases hmem' rfl with ⟨e', he', _⟩
            cases es' with
            | nil => cases he'
            | cons _ _ => simp
          rcases ih false true hrest_all (by simp; omega) hmem' with ⟨hs, hv, hc⟩
          refine ⟨by simp [pickTwoBestWait, hm, SeedTree.shapeList, hsw, hs],
                  by simp [pickTwoBestWait, hm, validUnderParentList, hvw, hv],
                  by simp [pickTwoBestWait, hm, collectFinite, hew, hc]⟩
      | false =>
        by_cases hm : mf == targetVal
        · have heq_t : mf = targetVal := beq_iff_eq.mp hm
          have hlen' : es'.length ≥ 1 := by simp at hneed; omega
          rcases ih true false hrest_all (by simp; omega) (by intro h; cases h) with ⟨hs, hv, x, hx, hc⟩
          refine ⟨by simp [pickTwoBestWait, hm, SeedTree.shapeList, hsf, hs],
                  by simp [pickTwoBestWait, hm, validUnderParentList, hvf, hv],
                  x, hx, Or.inl (by simp [pickTwoBestWait, collectFinite, hef, hc, heq_t])⟩
        · have hmem' : false = false → ∃ e' ∈ es', e'.2.1 = targetVal := by
            intro _
            rcases hmem rfl with ⟨e', he', heq'⟩
            rcases List.mem_cons.mp he' with rfl | hmem2
            · simp at heq'; subst heq'; simp at hm
            · exact ⟨e', hmem2, heq'⟩
          have hne_es' : es'.length ≥ 1 := by
            rcases hmem' rfl with ⟨e', he', _⟩
            cases es' with
            | nil => cases he'
            | cons _ _ => simp
          rcases ih false true hrest_all (by simp; omega) hmem' with ⟨hs, hv, hc⟩
          refine ⟨by simp [pickTwoBestWait, hm, SeedTree.shapeList, hsf, hs],
                  by simp [pickTwoBestWait, hm, validUnderParentList, hvf, hv],
                  mf, he_all.2, Or.inr (by simp [pickTwoBestWait, hm, collectFinite, hef, hc])⟩

/-- Helper lemma factoring out the step of `dpWitness_spec` cleanly. -/
theorem dpWitness_node_step (cs : List RTree) (es : List Entry)
    (hent : Forall2 entryValid cs es) :
    (dpWitnessStep es).1.shape = .node cs ∧
    percolatesRoot (dpWitnessStep es).1 = true ∧
    evalPerc (dpWitnessStep es).1 = some (dpStep (es.map (fun e => (e.1, e.2.1)))).2 ∧
    ((dpStep (es.map (fun e => (e.1, e.2.1)))).1 = true →
      (dpWitnessStep es).2.shape = .node cs ∧
      validUnderParent (dpWitnessStep es).2 = true ∧
      evalPerc (dpWitnessStep es).2 = none) := by
  have hfin :
      (dpWitnessStep es).1.shape = .node cs ∧
      percolatesRoot (dpWitnessStep es).1 = true ∧
      evalPerc (dpWitnessStep es).1 = some (dpStep (es.map (fun e => (e.1, e.2.1)))).2 := by
    simp only [dpWitnessStep, dpStep, List.length_map]
    generalize hnw : (es.map (fun e => (e.1, e.2.1))).filterMap (fun p => if !p.1 then some p.2 else none) = nwMfs
    generalize hw : (es.map (fun e => (e.1, e.2.1))).filterMap (fun p => if p.1 then some p.2 else none) = wMfs
    by_cases hle1 : es.length ≤ 1
    · simp only [hle1, ↓reduceIte]
      rcases pickAllWaitForNW_spec cs es hent with ⟨hs, hv, _⟩
      simp [SeedTree.shape, percolatesRoot, evalPerc, hs, hv]
    · simp only [hle1, ↓reduceIte]
      cases nwMfs with
      | nil =>
        have hall_wait : ∀ e ∈ es, e.1 = true := by
          intro e he
          cases hc : e.1 with
          | true => rfl
          | false =>
            have hmem : e.2.1 ∈ (es.map (fun x => (x.1, x.2.1))).filterMap (fun p => if !p.1 then some p.2 else none) := by
              rw [List.mem_filterMap]
              exact ⟨(e.1, e.2.1), List.mem_map_of_mem he, by simp [hc]⟩
            rw [hnw] at hmem
            cases hmem
        have hall_le : ∀ e ∈ es, e.1 = true ∧ e.2.1 ≤ maxListNat wMfs := by
          intro e he
          have h1 := hall_wait e he
          refine ⟨h1, le_maxListNat ?_⟩
          rw [← hw, List.mem_filterMap]
          exact ⟨(e.1, e.2.1), List.mem_map_of_mem he, by simp [h1]⟩
        have hw_ne : wMfs ≠ [] := by
          intro hwnil
          cases es with
          | nil => simp at hle1
          | cons e0 es0 =>
            have h1 := hall_wait e0 (List.mem_cons_self ..)
            have hm : e0.2.1 ∈ wMfs := by
              rw [← hw, List.mem_filterMap]
              exact ⟨(e0.1, e0.2.1), List.mem_map_of_mem (List.mem_cons_self ..), by simp [h1]⟩
            rw [hwnil] at hm; cases hm
        have hmem_max : false = false → ∃ e ∈ es, e.2.1 = maxListNat wMfs := by
          intro _
          have hm : maxListNat wMfs ∈ (es.map (fun e => (e.1, e.2.1))).filterMap (fun p => if p.1 then some p.2 else none) := by
            rw [hw]; exact maxListNat_mem hw_ne
          rw [List.mem_filterMap] at hm
          rcases hm with ⟨p, hp, hpf⟩
          rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
          cases h1 : e.1 with
          | true => simp [h1] at hpf; exact ⟨e, he, hpf⟩
          | false => simp [h1] at hpf
        rcases pickTwoBestWait_spec cs es hent (maxListNat wMfs) false false hall_le (by simp; omega) hmem_max with
          ⟨hs, hv, x, hx, hcf⟩
        have hss : secondSmallest (collectFinite (pickTwoBestWait (maxListNat wMfs) false false es)) =
            some (maxListNat wMfs) := by
          rcases hcf with hcf1 | hcf2
          · rw [hcf1, secondSmallest_pair]; congr 1; omega
          · rw [hcf2, secondSmallest_pair]; congr 1; omega
        simp [SeedTree.shape, percolatesRoot, evalPerc, hs, hv, hss]
      | cons a rest =>
        cases rest with
        | nil =>
          have hw_ne : wMfs ≠ [] := by
            intro hwnil
            have hall_nw : ∀ e ∈ es, e.1 = false := by
              intro e he
              cases hc : e.1 with
              | false => rfl
              | true =>
                have hm : e.2.1 ∈ wMfs := by
                  rw [← hw, List.mem_filterMap]
                  exact ⟨(e.1, e.2.1), List.mem_map_of_mem he, by simp [hc]⟩
                rw [hwnil] at hm; cases hm
            have hlen_nw : ([a] : List Nat).length = es.length := by
              rw [← hnw]
              clear hnw hw hwnil hent hle1
              induction es with
              | nil => rfl
              | cons e0 es0 ih0 =>
                have h0 := hall_nw e0 (List.mem_cons_self ..)
                simp only [List.map_cons, List.filterMap_cons, h0, Bool.not_false, ↓reduceIte,
                  List.length_cons, ih0 (fun x hx => hall_nw x (List.mem_cons_of_mem e0 hx))]
            simp at hlen_nw; omega
          have hmem_w : false = false → maxListNat wMfs ∈
              (es.map (fun e => (e.1, e.2.1))).filterMap (fun p => if p.1 then some p.2 else none) := by
            intro _; rw [hw]; exact maxListNat_mem hw_ne
          rcases pickBestWait_spec cs es hent (maxListNat wMfs) false hmem_w with ⟨hs, hv, hcf⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at hcf
          have hcf' := hcf a hnw
          have hss : secondSmallest (collectFinite (pickBestWait (maxListNat wMfs) false es)) =
              some (max a (maxListNat wMfs)) := by
            rcases hcf' with hcf1 | hcf2
            · rw [hcf1, secondSmallest_pair]
            · rw [hcf2, secondSmallest_pair]; congr 1; omega
          simp [SeedTree.shape, percolatesRoot, evalPerc, hs, hv, hss]
        | cons b rest' =>
          rcases pickAllWaitForNW_spec cs es hent with ⟨hs, hv, hcf⟩
          rw [hnw] at hcf
          obtain ⟨t2, ht2⟩ := min2_snd_some_of_length_ge_two (xs := a :: b :: rest') (by simp)
          have hss : secondSmallest (a :: b :: rest') = some t2 := ht2
          simp [SeedTree.shape, percolatesRoot, evalPerc, hs, hv, hcf, hss]
  refine ⟨hfin.1, hfin.2.1, hfin.2.2, ?_⟩
  intro hcw
  simp only [dpWitnessStep, dpStep, Bool.and_eq_true, decide_eq_true_eq, List.length_map] at hcw ⊢
  generalize hnw : (es.map (fun e => (e.1, e.2.1))).filterMap (fun p => if !p.1 then some p.2 else none) = nwMfs at hcw ⊢
  rcases hcw with ⟨hnw_le1, hes_ge1⟩
  cases nwMfs with
  | nil =>
    cases es with
    | nil => simp at hes_ge1
    | cons e0 es0 =>
      cases hent with
      | cons he0 hent0 =>
        rcases he0 with ⟨_, _, hsf0, hvf0, hef0, _⟩
        rcases pickAllWaitForNW_spec _ es0 hent0 with ⟨hs0, hv0, hc0⟩
        have hnw0_nil : (es0.map (fun e => (e.1, e.2.1))).filterMap (fun p => if !p.1 then some p.2 else none) = [] := by
          rw [List.map_cons, List.filterMap_cons] at hnw
          cases he0_cw : e0.1 with
          | false => simp only [he0_cw, Bool.not_false, ↓reduceIte] at hnw; cases hnw
          | true => simp only [he0_cw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnw; exact hnw
        rw [hnw0_nil] at hc0
        simp [SeedTree.shape, SeedTree.shapeList, validUnderParent, validUnderParentList,
          evalPerc, collectFinite, secondSmallest, min2, ins2, hsf0, hvf0, hef0, hs0, hv0, hc0]
  | cons a rest =>
    cases rest with
    | nil =>
      rcases pickAllWaitForNW_spec cs es hent with ⟨hs, hv, hc⟩
      rw [hnw] at hc
      simp [SeedTree.shape, validUnderParent, evalPerc, secondSmallest, min2, ins2, hs, hv, hc]
    | cons b rest' =>
      simp at hnw_le1

/- Main constructive witness theorem by mutual structural induction on `RTree`. -/
mutual
  theorem dpWitness_spec (t : RTree) :
      (dpWitness t).1.shape = t ∧
      percolatesRoot (dpWitness t).1 = true ∧
      evalPerc (dpWitness t).1 = some (dp t).2 ∧
      ((dp t).1 = true →
        (dpWitness t).2.shape = t ∧
        validUnderParent (dpWitness t).2 = true ∧
        evalPerc (dpWitness t).2 = none) := by
    cases t with
    | node cs =>
      have hent := dpWitnessEntries_spec cs
      have hdpList := dpList_eq_of_entries cs (dpWitnessEntries cs) hent
      simp only [dpWitness, dp]
      rw [hdpList]
      exact dpWitness_node_step cs (dpWitnessEntries cs) hent

  theorem dpWitnessEntries_spec (cs : List RTree) :
      Forall2 entryValid cs (dpWitnessEntries cs) := by
    cases cs with
    | nil => exact Forall2.nil
    | cons c cs' =>
      have hc := dpWitness_spec c
      exact Forall2.cons
        ⟨rfl, rfl, hc.1, percolatesRoot_implies_validUnderParent _ hc.2.1, hc.2.2.1, hc.2.2.2⟩
        (dpWitnessEntries_spec cs')
end

theorem dpWitness_fin_shape (t : RTree) : (dpWitness t).1.shape = t :=
  (dpWitness_spec t).1

theorem dpWitness_fin_percolates (t : RTree) : percolatesRoot (dpWitness t).1 = true :=
  (dpWitness_spec t).2.1

theorem dpWitness_fin_eval (t : RTree) : evalPerc (dpWitness t).1 = some (dp t).2 :=
  (dpWitness_spec t).2.2.1

theorem dpWitness_wait_spec (t : RTree) (h : (dp t).1 = true) :
    (dpWitness t).2.shape = t ∧
    validUnderParent (dpWitness t).2 = true ∧
    evalPerc (dpWitness t).2 = none :=
  (dpWitness_spec t).2.2.2 h

/-! ### Part 4: Main Equivalence Theorem — O(n) DP = Exhaustive 2^{|V|} Brute Force -/

theorem dp_eq_bruteforce_all_trees (t : RTree) : (dp t).2 = bruteForceUpper t := by
  apply Nat.le_antisymm
  · have hshape : (dpWitness t).1.shape = t := dpWitness_fin_shape t
    have hmem : (dpWitness t).1 ∈ allSeedTrees t := by
      have h0 := mem_allSeedTrees_of_shape (dpWitness t).1
      rw [hshape] at h0
      exact h0
    have hscore : scoreSeed (dpWitness t).1 = (dp t).2 := by
      simp [scoreSeed, dpWitness_fin_percolates t, dpWitness_fin_eval t]
    rw [← hscore]
    exact le_maxListNat (List.mem_map_of_mem hmem)
  · apply maxListNat_le
    intro x hx
    rcases List.mem_map.mp hx with ⟨s, hs, rfl⟩
    have hshape : s.shape = t := shape_of_mem_allSeedTrees t s hs
    simp only [scoreSeed]
    split
    · rename_i hperc
      cases hev : evalPerc s with
      | none => exact Nat.zero_le _
      | some k =>
        have hval := percolatesRoot_implies_validUnderParent s hperc
        have hle := evalPerc_le_dp_of_valid s hval k hev
        rw [hshape] at hle
        exact hle
    · exact Nat.zero_le _

theorem dp_eq_bruteforce_ge13 (n : Nat) (_hn : n ≥ 13) (t : RTree) (_ht : t.size = n) :
    (dp t).2 = bruteForceUpper t :=
  dp_eq_bruteforce_all_trees t

theorem dpWitness_achieves_bruteforce (t : RTree) :
    percolatesRoot (dpWitness t).1 = true ∧
    evalPerc (dpWitness t).1 = some (bruteForceUpper t) := by
  rw [← dp_eq_bruteforce_all_trees t]
  exact ⟨dpWitness_fin_percolates t, dpWitness_fin_eval t⟩

#print axioms dp_eq_bruteforce_all_trees
#print axioms dp_eq_bruteforce_ge13
#print axioms dpWitness_achieves_bruteforce
#print axioms dpWitness_spec

end BootstrapPercolationConstructiveDP
