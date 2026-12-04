namespace BootstrapPercolationTreesInternalAndExtremal

/-- Sorted insertion for Nat lists (pure-Init, no Mathlib). -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (sortNat xs)

/-- Second smallest element of a list of natural numbers (0 if length < 2). -/
def secondMin (xs : List Nat) : Nat :=
  match sortNat xs with
  | _ :: b :: _ => b
  | _ => 0

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

def countLe (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x ≤ k then 1 else 0) + countLe k xs

def IsSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => a ≤ b ∧ IsSorted (b :: xs)

theorem length_insertSorted (x : Nat) (xs : List Nat) :
    (insertSorted x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertSorted]
    split <;> simp [ih]

theorem length_sortNat (xs : List Nat) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortNat, length_insertSorted, ih, List.length_cons]

theorem countLe_insertSorted (k x : Nat) (xs : List Nat) :
    countLe k (insertSorted x xs) = (if x ≤ k then 1 else 0) + countLe k xs := by
  induction xs with
  | nil => simp [insertSorted, countLe]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · simp [countLe]
    · simp only [countLe, ih]; omega

theorem countLe_sortNat (k : Nat) (xs : List Nat) :
    countLe k (sortNat xs) = countLe k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortNat, countLe_insertSorted, ih, countLe]

theorem isSorted_insertSorted (x : Nat) (xs : List Nat) (h : IsSorted xs) :
    IsSorted (insertSorted x xs) := by
  induction xs with
  | nil => simp [insertSorted, IsSorted]
  | cons y ys ih =>
    cases ys with
    | nil =>
      simp only [insertSorted]
      split
      · exact ⟨by assumption, trivial⟩
      · exact ⟨by omega, trivial⟩
    | cons z zs =>
      simp only [insertSorted]
      by_cases hxy : x ≤ y
      · simp only [hxy, ↓reduceIte]
        exact ⟨hxy, h⟩
      · simp only [hxy, ↓reduceIte]
        have hrec := ih h.2
        simp only [insertSorted] at hrec ⊢
        by_cases hxz : x ≤ z
        · simp only [hxz, ↓reduceIte] at hrec ⊢
          exact ⟨by omega, hrec⟩
        · simp only [hxz, ↓reduceIte] at hrec ⊢
          exact ⟨h.1, hrec⟩

theorem isSorted_sortNat (xs : List Nat) : IsSorted (sortNat xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact isSorted_insertSorted x (sortNat xs) ih

theorem countLe_eq_zero_of_isSorted_lt {k b : Nat} {rest : List Nat}
    (hs : IsSorted (b :: rest)) (hgt : k < b) :
    countLe k (b :: rest) = 0 := by
  induction rest generalizing b with
  | nil =>
    have hnb : ¬ (b ≤ k) := by omega
    simp [countLe, hnb]
  | cons c cs ih =>
    have hnb : ¬ (b ≤ k) := by omega
    have hkc : k < c := by have := hs.1; omega
    have hrest := ih hs.2 hkc
    simp only [countLe, hnb, ↓reduceIte, Nat.zero_add]
    exact hrest

theorem secondMin_le_iff {xs : List Nat} (hlen : xs.length ≥ 2) (k : Nat) :
    secondMin xs ≤ k ↔ countLe k xs ≥ 2 := by
  have hs := isSorted_sortNat xs
  have hlenS : (sortNat xs).length ≥ 2 := by rw [length_sortNat]; exact hlen
  have hcS : countLe k (sortNat xs) = countLe k xs := countLe_sortNat k xs
  rw [← hcS]
  unfold secondMin
  cases hsort : sortNat xs with
  | nil => rw [hsort] at hlenS; simp at hlenS
  | cons a rest =>
    cases rest with
    | nil => rw [hsort] at hlenS; simp at hlenS
    | cons b tail =>
      rw [hsort] at hs
      dsimp only
      constructor
      · intro hbk
        have hak : a ≤ k := Nat.le_trans hs.1 hbk
        simp only [countLe, hak, hbk, ↓reduceIte]
        omega
      · intro hcnt
        by_cases hbk : b ≤ k
        · exact hbk
        · have hgt : k < b := by omega
          have hz := countLe_eq_zero_of_isSorted_lt hs.2 hgt
          simp only [countLe] at hcnt hz
          split at hcnt <;> omega

theorem countLe_eq_length_of_forall_le {xs : List Nat} {M : Nat}
    (h : ∀ x ∈ xs, x ≤ M) : countLe M xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ≤ M := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y ≤ M := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [countLe, hx, ih hxs]
    omega

theorem secondMin_le_of_forall_le {xs : List Nat} (hlen : xs.length ≥ 2) {M : Nat}
    (h : ∀ x ∈ xs, x ≤ M) : secondMin xs ≤ M := by
  rw [secondMin_le_iff hlen M, countLe_eq_length_of_forall_le h]
  exact hlen

theorem secondMin_pair_zero_left (m : Nat) : secondMin [0, m] = m := by
  simp [secondMin, sortNat, insertSorted]

theorem secondMin_pair_zero_right (m : Nat) : secondMin [m, 0] = m := by
  simp only [secondMin, sortNat, insertSorted]
  by_cases h : m ≤ 0
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]

theorem max_le_max_nat {a b c d : Nat} (h1 : a ≤ c) (h2 : b ≤ d) :
    Nat.max a b ≤ Nat.max c d :=
  Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left c d), Nat.le_trans h2 (Nat.le_max_right c d)⟩

theorem nat_max_eq_left {a b : Nat} (h : b ≤ a) : Nat.max a b = a := by
  simp only [Nat.max_def]; split <;> omega

theorem nat_max_eq_right {a b : Nat} (h : a ≤ b) : Nat.max a b = b := by
  simp only [Nat.max_def]; split <;> omega

theorem exists_mem_eq_listMax {xs : List Nat} (hne : xs ≠ []) :
    ∃ x ∈ xs, x = listMax xs := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨y, List.mem_cons_self .., by simp [listMax]⟩
    | cons z zs =>
      obtain ⟨m, hm, hmeq⟩ := ih (List.cons_ne_nil z zs)
      by_cases hy : listMax (z :: zs) ≤ y
      · refine ⟨y, List.mem_cons_self .., ?_⟩
        change y = Nat.max y (listMax (z :: zs))
        exact (nat_max_eq_left hy).symm
      · refine ⟨m, List.mem_cons_of_mem y hm, ?_⟩
        change m = Nat.max y (listMax (z :: zs))
        have hlt : y ≤ listMax (z :: zs) := by omega
        rw [nat_max_eq_right hlt, hmeq]

/-- Finite rooted trees. -/
inductive RTree where
  | node (children : List RTree) : RTree

/-- Finite rooted trees annotated with a seed bit `inA0` at each vertex. -/
inductive BTree where
  | bnode (inA0 : Bool) (children : List BTree) : BTree

mutual
  def RTree.size : RTree → Nat
    | .node cs => 1 + RTree.sizeList cs
  def RTree.sizeList : List RTree → Nat
    | [] => 0
    | t :: ts => t.size + RTree.sizeList ts
end

theorem RTree.size_pos (t : RTree) : t.size ≥ 1 := by
  cases t with
  | node cs => simp only [RTree.size]; omega

mutual
  def BTree.shape : BTree → RTree
    | .bnode _ cs => .node (BTree.shapeList cs)
  def BTree.shapeList : List BTree → List RTree
    | [] => []
    | b :: bs => b.shape :: BTree.shapeList bs
end

theorem shapeList_length (bs : List BTree) : (BTree.shapeList bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [BTree.shapeList, ih]

-- Predicate: every leaf in `b` is seeded (`inA0 = true`).
mutual
  def BTree.allLeavesSeeded : BTree → Bool
    | .bnode inA0 [] => inA0
    | .bnode _ (c :: cs) => BTree.allLeavesSeededList (c :: cs)
  def BTree.allLeavesSeededList : List BTree → Bool
    | [] => true
    | b :: bs => b.allLeavesSeeded && BTree.allLeavesSeededList bs
end

-- Full 2^|V(t)| seed enumeration.
mutual
  def allSeeds : RTree → List BTree
    | .node cs =>
      let childLists := allSeedsList cs
      childLists.map (BTree.bnode false) ++ childLists.map (BTree.bnode true)
  def allSeedsList : List RTree → List (List BTree)
    | [] => [[]]
    | t :: ts =>
      (allSeeds t).flatMap fun b =>
        (allSeedsList ts).map fun bs => b :: bs
end

-- Internal-only 2^|V_int(t)| seed enumeration (leaves fixed to `inA0 = true`).
mutual
  def allInternalSeeds : RTree → List BTree
    | .node [] => [.bnode true []]
    | .node (c :: cs) =>
      let childLists := allInternalSeedsList (c :: cs)
      childLists.map (BTree.bnode false) ++ childLists.map (BTree.bnode true)
  def allInternalSeedsList : List RTree → List (List BTree)
    | [] => [[]]
    | t :: ts =>
      (allInternalSeeds t).flatMap fun b =>
        (allInternalSeedsList ts).map fun bs => b :: bs
end

mutual
  theorem mem_allSeeds_iff (t : RTree) (b : BTree) :
      b ∈ allSeeds t ↔ b.shape = t := by
    cases t with
    | node cs =>
      cases b with
      | bnode inA0 bs =>
        simp only [allSeeds, BTree.shape, List.mem_append, List.mem_map]
        constructor
        · intro h
          rcases h with ⟨xs, hxs, heq⟩ | ⟨xs, hxs, heq⟩
          · injection heq with _ hxb; subst hxb
            rw [(mem_allSeedsList_iff cs xs).mp hxs]
          · injection heq with _ hxb; subst hxb
            rw [(mem_allSeedsList_iff cs xs).mp hxs]
        · intro h
          injection h with hsh
          have hbs : bs ∈ allSeedsList cs := (mem_allSeedsList_iff cs bs).mpr hsh
          cases inA0
          · exact Or.inl ⟨bs, hbs, rfl⟩
          · exact Or.inr ⟨bs, hbs, rfl⟩
  theorem mem_allSeedsList_iff (ts : List RTree) (bs : List BTree) :
      bs ∈ allSeedsList ts ↔ BTree.shapeList bs = ts := by
    cases ts with
    | nil =>
      cases bs <;> simp [allSeedsList, BTree.shapeList]
    | cons t ts =>
      cases bs with
      | nil => simp [allSeedsList, BTree.shapeList]
      | cons b bs =>
        simp only [allSeedsList, BTree.shapeList, List.mem_flatMap, List.mem_map]
        constructor
        · intro ⟨b', hb', bs', hbs', heq⟩
          injection heq with hb1 hbs1; subst hb1; subst hbs1
          rw [(mem_allSeeds_iff t b').mp hb', (mem_allSeedsList_iff ts bs').mp hbs']
        · intro h
          injection h with ht hts
          exact ⟨b, (mem_allSeeds_iff t b).mpr ht, bs, (mem_allSeedsList_iff ts bs).mpr hts, rfl⟩
end

mutual
  theorem mem_allInternalSeeds_iff (t : RTree) (b : BTree) :
      b ∈ allInternalSeeds t ↔ b.shape = t ∧ b.allLeavesSeeded = true := by
    cases t with
    | node cs =>
      cases cs with
      | nil =>
        cases b with
        | bnode inA0 bs =>
          cases bs with
          | nil =>
            cases inA0 <;> simp [allInternalSeeds, BTree.shape, BTree.shapeList, BTree.allLeavesSeeded]
          | cons c cs' =>
            simp [allInternalSeeds, BTree.shape, BTree.shapeList]
      | cons t0 ts0 =>
        cases b with
        | bnode inA0 bs =>
          cases bs with
          | nil =>
            simp only [allInternalSeeds, BTree.shape, BTree.shapeList, List.mem_append, List.mem_map]
            constructor
            · intro h
              rcases h with ⟨xs, hxs, heq⟩ | ⟨xs, hxs, heq⟩
              · injection heq with _ hxb; subst hxb
                simp only [allInternalSeedsList, List.mem_flatMap, List.mem_map] at hxs
                obtain ⟨_, _, _, _, hbad⟩ := hxs; cases hbad
              · injection heq with _ hxb; subst hxb
                simp only [allInternalSeedsList, List.mem_flatMap, List.mem_map] at hxs
                obtain ⟨_, _, _, _, hbad⟩ := hxs; cases hbad
            · intro ⟨hsh, _⟩; cases hsh
          | cons b0 bs0 =>
            simp only [allInternalSeeds, BTree.shape, BTree.allLeavesSeeded, List.mem_append, List.mem_map]
            constructor
            · intro h
              rcases h with ⟨xs, hxs, heq⟩ | ⟨xs, hxs, heq⟩
              · injection heq with _ hxb; subst hxb
                have ⟨hsh, hls⟩ := (mem_allInternalSeedsList_iff (t0 :: ts0) (b0 :: bs0)).mp hxs
                exact ⟨congrArg RTree.node hsh, hls⟩
              · injection heq with _ hxb; subst hxb
                have ⟨hsh, hls⟩ := (mem_allInternalSeedsList_iff (t0 :: ts0) (b0 :: bs0)).mp hxs
                exact ⟨congrArg RTree.node hsh, hls⟩
            · intro ⟨hsh, hls⟩
              injection hsh with hshList
              have hbs : (b0 :: bs0) ∈ allInternalSeedsList (t0 :: ts0) :=
                (mem_allInternalSeedsList_iff (t0 :: ts0) (b0 :: bs0)).mpr ⟨hshList, hls⟩
              cases inA0
              · exact Or.inl ⟨b0 :: bs0, hbs, rfl⟩
              · exact Or.inr ⟨b0 :: bs0, hbs, rfl⟩
  theorem mem_allInternalSeedsList_iff (ts : List RTree) (bs : List BTree) :
      bs ∈ allInternalSeedsList ts ↔ BTree.shapeList bs = ts ∧ BTree.allLeavesSeededList bs = true := by
    cases ts with
    | nil =>
      cases bs <;> simp [allInternalSeedsList, BTree.shapeList, BTree.allLeavesSeededList]
    | cons t ts =>
      cases bs with
      | nil => simp [allInternalSeedsList, BTree.shapeList]
      | cons b bs =>
        simp only [allInternalSeedsList, BTree.shapeList, BTree.allLeavesSeededList,
                   List.mem_flatMap, List.mem_map, Bool.and_eq_true]
        constructor
        · intro ⟨b', hb', bs', hbs', heq⟩
          injection heq with hb1 hbs1; subst hb1; subst hbs1
          have ⟨h1, h2⟩ := (mem_allInternalSeeds_iff t b').mp hb'
          have ⟨h3, h4⟩ := (mem_allInternalSeedsList_iff ts bs').mp hbs'
          exact ⟨by rw [h1, h3], ⟨h2, h4⟩⟩
        · intro ⟨hsh, hlb, hlbs⟩
          injection hsh with ht hts
          exact ⟨b, (mem_allInternalSeeds_iff t b).mpr ⟨ht, hlb⟩,
                 bs, (mem_allInternalSeedsList_iff ts bs).mpr ⟨hts, hlbs⟩, rfl⟩
end

/-- Exact 2-neighbor bootstrap percolation outcome for a rooted subtree (with parent uninfected). -/
inductive PercOutcome where
  | stuck : PercOutcome
  | waits : PercOutcome
  | self (time : Nat) : PercOutcome
  deriving DecidableEq

def collectSelfTimes : List PercOutcome → Option (List Nat)
  | [] => some []
  | .stuck :: _ => none
  | .waits :: os => collectSelfTimes os
  | .self t :: os => (collectSelfTimes os).map (fun ts => t :: ts)

mutual
  def evalPerc : BTree → PercOutcome
    | .bnode inA0 cs =>
      match collectSelfTimes (evalPercList cs) with
      | none => .stuck
      | some selfTimes =>
        if inA0 then .self 0
        else if selfTimes.length ≥ 2 then .self (1 + secondMin selfTimes)
        else if selfTimes.length == 1 then .waits
        else .stuck
  def evalPercList : List BTree → List PercOutcome
    | [] => []
    | b :: bs => evalPerc b :: evalPercList bs
end

def outcomeTime : PercOutcome → Nat
  | .self t => t
  | _ => 0

-- LEAF NECESSITY THEOREM: any tree with an unseeded leaf evaluates to `.stuck`.
mutual
  theorem evalPerc_stuck_of_unseeded_leaf (b : BTree) (h : b.allLeavesSeeded = false) :
      evalPerc b = .stuck := by
    cases b with
    | bnode inA0 cs =>
      cases cs with
      | nil =>
        simp [BTree.allLeavesSeeded] at h
        simp [evalPerc, evalPercList, collectSelfTimes, h]
      | cons c cs' =>
        simp only [BTree.allLeavesSeeded] at h
        have hnone := collect_none_of_unseeded_leaf (c :: cs') h
        simp [evalPerc, hnone]
  theorem collect_none_of_unseeded_leaf (bs : List BTree) (h : BTree.allLeavesSeededList bs = false) :
      collectSelfTimes (evalPercList bs) = none := by
    cases bs with
    | nil => simp [BTree.allLeavesSeededList] at h
    | cons b bs =>
      simp only [BTree.allLeavesSeededList, Bool.and_eq_false_iff] at h
      rcases h with hb | hbs
      · have hst := evalPerc_stuck_of_unseeded_leaf b hb
        simp [evalPercList, hst, collectSelfTimes]
      · have hrec := collect_none_of_unseeded_leaf bs hbs
        simp only [evalPercList]
        cases evalPerc b <;> simp [collectSelfTimes, hrec]
end

/-- Full 2^|V(t)| brute-force upper bound. -/
def bruteForceUpper (t : RTree) : Nat :=
  (allSeeds t).foldl (fun acc b => Nat.max acc (outcomeTime (evalPerc b))) 0

/-- Internal-only 2^|V_int(t)| brute-force upper bound (matching Python/C++ scanner). -/
def bruteForceInternal (t : RTree) : Nat :=
  (allInternalSeeds t).foldl (fun acc b => Nat.max acc (outcomeTime (evalPerc b))) 0

theorem foldl_max_le {α : Type} (f : α → Nat) (xs : List α) (init bound : Nat)
    (hinit : init ≤ bound) (hall : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun acc x => Nat.max acc (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hall x (List.mem_cons_self ..)⟩
    · exact fun y hy => hall y (List.mem_cons_of_mem _ hy)

theorem le_foldl_max_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => Nat.max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (f x)) (ih _)

theorem le_foldl_max_of_mem {α : Type} (f : α → Nat) {xs : List α} {x : α} (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun acc y => Nat.max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    cases hx with
    | head => exact Nat.le_trans (Nat.le_max_right init (f x)) (le_foldl_max_init f ys _)
    | tail _ hm => exact ih hm _

/-- EXACT BRIDGE: internal-only 2^|V_int| brute-force equals full 2^|V| brute-force on EVERY finite tree. -/
theorem bruteForceInternal_eq_bruteForceUpper (t : RTree) :
    bruteForceInternal t = bruteForceUpper t := by
  apply Nat.le_antisymm
  · unfold bruteForceInternal
    apply foldl_max_le (fun b => outcomeTime (evalPerc b)) (allInternalSeeds t) 0 (bruteForceUpper t) (Nat.zero_le _)
    intro b hb
    have ⟨hsh, _⟩ := (mem_allInternalSeeds_iff t b).mp hb
    have hbAll : b ∈ allSeeds t := (mem_allSeeds_iff t b).mpr hsh
    exact le_foldl_max_of_mem (fun x => outcomeTime (evalPerc x)) hbAll 0
  · unfold bruteForceUpper
    apply foldl_max_le (fun b => outcomeTime (evalPerc b)) (allSeeds t) 0 (bruteForceInternal t) (Nat.zero_le _)
    intro b hb
    have hsh : b.shape = t := (mem_allSeeds_iff t b).mp hb
    cases hls : b.allLeavesSeeded with
    | false =>
      have hst := evalPerc_stuck_of_unseeded_leaf b hls
      simp [hst, outcomeTime]
    | true =>
      have hbInt : b ∈ allInternalSeeds t := (mem_allInternalSeeds_iff t b).mpr ⟨hsh, hls⟩
      exact le_foldl_max_of_mem (fun x => outcomeTime (evalPerc x)) hbInt 0

def nonWaitingMfs : List (Bool × Nat) → List Nat
  | [] => []
  | (cw, mf) :: rs => if !cw then mf :: nonWaitingMfs rs else nonWaitingMfs rs

def waitingMfs : List (Bool × Nat) → List Nat
  | [] => []
  | (cw, mf) :: rs => if cw then mf :: waitingMfs rs else waitingMfs rs

theorem nonWaiting_add_waiting_length (rs : List (Bool × Nat)) :
    (nonWaitingMfs rs).length + (waitingMfs rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨cw, mf⟩
    cases cw <;> simp [nonWaitingMfs, waitingMfs] <;> omega

mutual
  def dpSpec : RTree → Bool × Nat
    | .node cs =>
      let res := dpSpecList cs
      let nonW := nonWaitingMfs res
      let waitM := waitingMfs res
      let canWait := (!cs.isEmpty) && (nonW.length ≤ 1)
      let maxFin :=
        if cs.length < 2 then 0
        else if nonW.length ≥ 2 then 1 + secondMin nonW
        else if nonW.length == 1 then 1 + Nat.max (listMax nonW) (listMax waitM)
        else 1 + listMax waitM
      (canWait, maxFin)
  def dpSpecList : List RTree → List (Bool × Nat)
    | [] => []
    | t :: ts => dpSpec t :: dpSpecList ts
end

theorem dpSpecList_length (ts : List RTree) : (dpSpecList ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [dpSpecList, ih]

mutual
  def allTrueSeed : RTree → BTree
    | .node cs => .bnode true (allTrueSeedList cs)
  def allTrueSeedList : List RTree → List BTree
    | [] => []
    | t :: ts => allTrueSeed t :: allTrueSeedList ts
end

mutual
  theorem allTrueSeed_shape (t : RTree) : (allTrueSeed t).shape = t := by
    cases t with
    | node cs => simp [allTrueSeed, BTree.shape, allTrueSeedList_shape]
  theorem allTrueSeedList_shape (ts : List RTree) : BTree.shapeList (allTrueSeedList ts) = ts := by
    cases ts with
    | nil => rfl
    | cons t ts => simp [allTrueSeedList, BTree.shapeList, allTrueSeed_shape, allTrueSeedList_shape]
end

mutual
  theorem allTrueSeed_eval (t : RTree) : evalPerc (allTrueSeed t) = .self 0 := by
    cases t with
    | node cs =>
      obtain ⟨st, hst⟩ := allTrueSeedList_collect cs
      simp [allTrueSeed, evalPerc, hst]
  theorem allTrueSeedList_collect (ts : List RTree) :
      ∃ st, collectSelfTimes (evalPercList (allTrueSeedList ts)) = some st := by
    cases ts with
    | nil => exact ⟨[], rfl⟩
    | cons t ts =>
      obtain ⟨st, hst⟩ := allTrueSeedList_collect ts
      refine ⟨0 :: st, ?_⟩
      simp [allTrueSeedList, evalPercList, allTrueSeed_eval t, collectSelfTimes, hst]
end

def ChildInv (b : BTree) : Prop :=
  (evalPerc b = .waits → (dpSpec b.shape).1 = true) ∧
  (∀ time, evalPerc b = .self time → time ≤ (dpSpec b.shape).2)

theorem collect_props (bs : List BTree) (st : List Nat)
    (hinv : ∀ b ∈ bs, ChildInv b)
    (hcol : collectSelfTimes (evalPercList bs) = some st) :
    st.length ≤ bs.length ∧
    (nonWaitingMfs (dpSpecList (BTree.shapeList bs))).length ≤ st.length ∧
    (∀ k, countLe k (nonWaitingMfs (dpSpecList (BTree.shapeList bs))) ≤ countLe k st) ∧
    (∀ x ∈ st, x ≤ Nat.max (listMax (nonWaitingMfs (dpSpecList (BTree.shapeList bs))))
                            (listMax (waitingMfs (dpSpecList (BTree.shapeList bs))))) ∧
    (nonWaitingMfs (dpSpecList (BTree.shapeList bs)) = [] →
      ∀ x ∈ st, x ≤ listMax (waitingMfs (dpSpecList (BTree.shapeList bs)))) := by
  induction bs generalizing st with
  | nil =>
    simp [evalPercList, collectSelfTimes] at hcol
    subst hcol
    simp [BTree.shapeList, dpSpecList, nonWaitingMfs, waitingMfs, countLe]
  | cons b bs ih =>
    have hb : ChildInv b := hinv b (List.mem_cons_self ..)
    have hbs : ∀ c ∈ bs, ChildInv c := fun c hc => hinv c (List.mem_cons_of_mem _ hc)
    simp only [evalPercList, BTree.shapeList, dpSpecList] at hcol ⊢
    cases hbe : evalPerc b with
    | stuck => simp [hbe, collectSelfTimes] at hcol
    | waits =>
      simp [hbe, collectSelfTimes] at hcol
      have hcw : (dpSpec b.shape).1 = true := hb.1 hbe
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih st hbs hcol
      refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
      · simp [nonWaitingMfs, hcw]; exact h2
      · intro k; simp [nonWaitingMfs, hcw]; exact h3 k
      · intro x hx
        simp only [nonWaitingMfs, waitingMfs, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, listMax]
        exact Nat.le_trans (h4 x hx) (max_le_max_nat (Nat.le_refl _) (Nat.le_max_right _ _))
      · intro hnil x hx
        simp [nonWaitingMfs, hcw] at hnil
        simp only [waitingMfs, hcw, ↓reduceIte, listMax]
        exact Nat.le_trans (h5 hnil x hx) (Nat.le_max_right _ _)
    | self t =>
      simp only [hbe, collectSelfTimes, Option.map_eq_some_iff] at hcol
      obtain ⟨st', hcol', rfl⟩ := hcol
      have ht : t ≤ (dpSpec b.shape).2 := hb.2 t hbe
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih st' hbs hcol'
      cases hcw : (dpSpec b.shape).1 with
      | false =>
        refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
        · simp [nonWaitingMfs, hcw]; omega
        · intro k
          simp only [nonWaitingMfs, hcw, Bool.not_false, ↓reduceIte, countLe]
          have hstep := h3 k
          split <;> split <;> omega
        · intro x hx
          simp only [nonWaitingMfs, waitingMfs, hcw, Bool.not_false, Bool.false_eq_true, ↓reduceIte, listMax]
          cases hx with
          | head => exact Nat.le_trans ht (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
          | tail _ hm => exact Nat.le_trans (h4 x hm) (max_le_max_nat (Nat.le_max_right _ _) (Nat.le_refl _))
        · intro hnil; simp [nonWaitingMfs, hcw] at hnil
      | true =>
        refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
        · simp [nonWaitingMfs, hcw]; omega
        · intro k
          simp only [nonWaitingMfs, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, countLe]
          have hstep := h3 k; omega
        · intro x hx
          simp only [nonWaitingMfs, waitingMfs, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, listMax]
          cases hx with
          | head => exact Nat.le_trans ht (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          | tail _ hm => exact Nat.le_trans (h4 x hm) (max_le_max_nat (Nat.le_refl _) (Nat.le_max_right _ _))
        · intro hnil x hx
          simp only [nonWaitingMfs, hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnil
          simp only [waitingMfs, hcw, ↓reduceIte, listMax]
          cases hx with
          | head => exact Nat.le_trans ht (Nat.le_max_left _ _)
          | tail _ hm => exact Nat.le_trans (h5 hnil x hm) (Nat.le_max_right _ _)

mutual
  theorem evalPerc_bounds (b : BTree) : ChildInv b := by
    cases b with
    | bnode inA0 cs =>
      have hinv := evalPercList_bounds cs
      constructor
      · intro hw
        simp only [evalPerc] at hw
        cases hcol : collectSelfTimes (evalPercList cs) with
        | none => simp [hcol] at hw
        | some st =>
          simp only [hcol] at hw
          cases inA0 with
          | true => simp at hw
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hw
            split at hw
            · cases hw
            · split at hw
              · rename_i hge2 heq1
                have hst1 : st.length = 1 := by simpa using heq1
                obtain ⟨h1, h2, _, _, _⟩ := collect_props cs st hinv hcol
                have hsh_ne : (BTree.shapeList cs).isEmpty = false := by
                  cases cs with
                  | nil => simp only [List.length_nil] at h1; omega
                  | cons _ _ => rfl
                simp only [BTree.shape, dpSpec, hsh_ne, Bool.not_false, Bool.true_and]
                exact decide_eq_true (by omega)
              · cases hw
      · intro time hs
        simp only [evalPerc] at hs
        cases hcol : collectSelfTimes (evalPercList cs) with
        | none => simp [hcol] at hs
        | some st =>
          simp only [hcol] at hs
          cases inA0 with
          | true => simp at hs; omega
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs
            by_cases hst2 : st.length ≥ 2
            · simp only [hst2, ↓reduceIte] at hs
              injection hs with hteq; subst hteq
              obtain ⟨h1, h2, h3, h4, h5⟩ := collect_props cs st hinv hcol
              have hlen_cs : (BTree.shapeList cs).length ≥ 2 := by rw [shapeList_length]; omega
              have hnotlt : ¬ ((BTree.shapeList cs).length < 2) := by omega
              simp only [BTree.shape, dpSpec, hnotlt, ↓reduceIte]
              by_cases hnw2 : (nonWaitingMfs (dpSpecList (BTree.shapeList cs))).length ≥ 2
              · simp only [hnw2, ↓reduceIte]
                have hsm : secondMin st ≤ secondMin (nonWaitingMfs (dpSpecList (BTree.shapeList cs))) := by
                  rw [secondMin_le_iff hst2]
                  have hnw_le : countLe (secondMin (nonWaitingMfs (dpSpecList (BTree.shapeList cs))))
                      (nonWaitingMfs (dpSpecList (BTree.shapeList cs))) ≥ 2 :=
                    (secondMin_le_iff hnw2 _).mp (Nat.le_refl _)
                  exact Nat.le_trans hnw_le (h3 _)
                omega
              · simp only [hnw2, ↓reduceIte]
                by_cases hnw1 : (nonWaitingMfs (dpSpecList (BTree.shapeList cs))).length == 1
                · simp only [hnw1, ↓reduceIte]
                  have hsm := secondMin_le_of_forall_le hst2 h4
                  omega
                · have hnw1_f : ((nonWaitingMfs (dpSpecList (BTree.shapeList cs))).length == 1) = false := by
                    cases h : ((nonWaitingMfs (dpSpecList (BTree.shapeList cs))).length == 1) <;> simp_all
                  simp only [hnw1_f, Bool.false_eq_true, ↓reduceIte]
                  have hnw0 : nonWaitingMfs (dpSpecList (BTree.shapeList cs)) = [] := by
                    cases hnw_eq : nonWaitingMfs (dpSpecList (BTree.shapeList cs)) with
                    | nil => rfl
                    | cons a as =>
                      rw [hnw_eq] at hnw2 hnw1
                      cases as with
                      | nil => simp at hnw1
                      | cons _ _ => simp at hnw2
                  have hsm := secondMin_le_of_forall_le hst2 (h5 hnw0)
                  omega
            · simp only [hst2, ↓reduceIte] at hs
              split at hs <;> cases hs
  theorem evalPercList_bounds (bs : List BTree) : ∀ b ∈ bs, ChildInv b := by
    cases bs with
    | nil => intro b hb; cases hb
    | cons b bs =>
      intro c hc
      cases hc with
      | head => exact evalPerc_bounds b
      | tail _ hm => exact evalPercList_bounds bs c hm
end

def ChildAch (t : RTree) : Prop :=
  ((dpSpec t).1 = true → ∃ b : BTree, b.shape = t ∧ evalPerc b = .waits) ∧
  (∃ b : BTree, b.shape = t ∧ evalPerc b = .self (dpSpec t).2)

theorem build_all_nonW_finite (ts : List RTree) (hach : ∀ t ∈ ts, ChildAch t) :
    ∃ bs : List BTree, BTree.shapeList bs = ts ∧
      collectSelfTimes (evalPercList bs) = some (nonWaitingMfs (dpSpecList ts)) := by
  induction ts with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons t ts ih =>
    have ht := hach t (List.mem_cons_self ..)
    have hts := fun u hu => hach u (List.mem_cons_of_mem _ hu)
    obtain ⟨bs, hsh, hcol⟩ := ih hts
    cases hcw : (dpSpec t).1 with
    | true =>
      obtain ⟨b, hbsh, hbe⟩ := ht.1 hcw
      refine ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], ?_⟩
      simp [evalPercList, hbe, collectSelfTimes, hcol, dpSpecList, nonWaitingMfs, hcw]
    | false =>
      obtain ⟨b, hbsh, hbe⟩ := ht.2
      refine ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], ?_⟩
      simp [evalPercList, hbe, collectSelfTimes, hcol, dpSpecList, nonWaitingMfs, hcw]

theorem build_all_nonW_zero (ts : List RTree) (hach : ∀ t ∈ ts, ChildAch t) :
    ∃ bs : List BTree, BTree.shapeList bs = ts ∧
      ∃ st, collectSelfTimes (evalPercList bs) = some st ∧
        st.length = (nonWaitingMfs (dpSpecList ts)).length ∧
        (∀ x ∈ st, x = 0) := by
  induction ts with
  | nil => exact ⟨[], rfl, [], rfl, rfl, fun _ h => by cases h⟩
  | cons t ts ih =>
    have ht := hach t (List.mem_cons_self ..)
    have hts := fun u hu => hach u (List.mem_cons_of_mem _ hu)
    obtain ⟨bs, hsh, st, hcol, hlen, hz⟩ := ih hts
    cases hcw : (dpSpec t).1 with
    | true =>
      obtain ⟨b, hbsh, hbe⟩ := ht.1 hcw
      refine ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], st, ?_, ?_, hz⟩
      · simp [evalPercList, hbe, collectSelfTimes, hcol]
      · simp [dpSpecList, nonWaitingMfs, hcw, hlen]
    | false =>
      refine ⟨allTrueSeed t :: bs, by simp [BTree.shapeList, allTrueSeed_shape, hsh], 0 :: st, ?_, ?_, ?_⟩
      · simp [evalPercList, allTrueSeed_eval, collectSelfTimes, hcol]
      · simp [dpSpecList, nonWaitingMfs, hcw, hlen]
      · intro x hx
        cases hx with
        | head => rfl
        | tail _ hm => exact hz x hm

theorem build_one_zero_all_wait (ts : List RTree) (hach : ∀ t ∈ ts, ChildAch t)
    (hne : ts ≠ []) (hnw : nonWaitingMfs (dpSpecList ts) = []) :
    ∃ bs : List BTree, BTree.shapeList bs = ts ∧
      collectSelfTimes (evalPercList bs) = some [0] := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t ts =>
    have hts := fun u hu => hach u (List.mem_cons_of_mem _ hu)
    simp only [dpSpecList, nonWaitingMfs] at hnw
    cases hcw : (dpSpec t).1 with
    | false => simp [hcw] at hnw
    | true =>
      simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnw
      obtain ⟨bs, hsh, hcol⟩ := build_all_nonW_finite ts hts
      rw [hnw] at hcol
      refine ⟨allTrueSeed t :: bs, by simp [BTree.shapeList, allTrueSeed_shape, hsh], ?_⟩
      simp [evalPercList, allTrueSeed_eval, collectSelfTimes, hcol]

theorem build_nonW1_use_nonW (ts : List RTree) (hach : ∀ t ∈ ts, ChildAch t)
    (hnw1 : (nonWaitingMfs (dpSpecList ts)).length = 1)
    (hwne : (waitingMfs (dpSpecList ts)).length ≥ 1) :
    ∃ bs : List BTree, BTree.shapeList bs = ts ∧
      ∃ st, collectSelfTimes (evalPercList bs) = some st ∧
        (st = [listMax (nonWaitingMfs (dpSpecList ts)), 0] ∨
         st = [0, listMax (nonWaitingMfs (dpSpecList ts))]) := by
  induction ts with
  | nil => simp [dpSpecList, nonWaitingMfs] at hnw1
  | cons t ts ih =>
    have ht := hach t (List.mem_cons_self ..)
    have hts := fun u hu => hach u (List.mem_cons_of_mem _ hu)
    simp only [dpSpecList, nonWaitingMfs, waitingMfs] at hnw1 hwne ⊢
    cases hcw : (dpSpec t).1 with
    | false =>
      simp only [hcw, Bool.not_false, ↓reduceIte, List.length_cons] at hnw1
      simp only [hcw, Bool.false_eq_true, ↓reduceIte] at hwne
      have hnw_nil : nonWaitingMfs (dpSpecList ts) = [] := by
        cases h : nonWaitingMfs (dpSpecList ts) with
        | nil => rfl
        | cons _ _ => rw [h] at hnw1; simp at hnw1
      have hts_ne : ts ≠ [] := by
        cases ts with
        | nil => simp [dpSpecList, waitingMfs] at hwne
        | cons _ _ => exact List.cons_ne_nil _ _
      obtain ⟨b, hbsh, hbe⟩ := ht.2
      obtain ⟨bs, hsh, hcol⟩ := build_one_zero_all_wait ts hts hts_ne hnw_nil
      refine ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], [(dpSpec t).2, 0], ?_, ?_⟩
      · simp [evalPercList, hbe, collectSelfTimes, hcol]
      · left; simp [hnw_nil, listMax]
    | true =>
      simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnw1
      simp only [hcw, ↓reduceIte, List.length_cons] at hwne
      by_cases hw_rest : (waitingMfs (dpSpecList ts)).length ≥ 1
      · obtain ⟨b, hbsh, hbe⟩ := ht.1 hcw
        obtain ⟨bs, hsh, st, hcol, hst⟩ := ih hts hnw1 hw_rest
        refine ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], st, ?_, ?_⟩
        · simp [evalPercList, hbe, collectSelfTimes, hcol]
        · simpa [hcw] using hst
      · obtain ⟨bs, hsh, hcol⟩ := build_all_nonW_finite ts hts
        cases hnw_eq : nonWaitingMfs (dpSpecList ts) with
        | nil => rw [hnw_eq] at hnw1; simp at hnw1
        | cons m0 ms =>
          rw [hnw_eq] at hnw1
          have hms : ms = [] := by
            cases ms with
            | nil => rfl
            | cons _ _ => simp at hnw1
          subst hms
          rw [hnw_eq] at hcol
          refine ⟨allTrueSeed t :: bs, by simp [BTree.shapeList, allTrueSeed_shape, hsh], [0, m0], ?_, ?_⟩
          · simp [evalPercList, allTrueSeed_eval, collectSelfTimes, hcol]
          · right; simp [listMax]

theorem build_nonW1_use_wait (ts : List RTree) (hach : ∀ t ∈ ts, ChildAch t)
    (hnw1 : (nonWaitingMfs (dpSpecList ts)).length = 1)
    {m : Nat} (hm : m ∈ waitingMfs (dpSpecList ts)) :
    ∃ bs : List BTree, BTree.shapeList bs = ts ∧
      ∃ st, collectSelfTimes (evalPercList bs) = some st ∧
        (st = [m, 0] ∨ st = [0, m]) := by
  induction ts with
  | nil => simp [dpSpecList, nonWaitingMfs] at hnw1
  | cons t ts ih =>
    have ht := hach t (List.mem_cons_self ..)
    have hts := fun u hu => hach u (List.mem_cons_of_mem _ hu)
    simp only [dpSpecList, nonWaitingMfs, waitingMfs] at hnw1 hm
    cases hcw : (dpSpec t).1 with
    | false =>
      simp only [hcw, Bool.not_false, ↓reduceIte, List.length_cons] at hnw1
      simp only [hcw, Bool.false_eq_true, ↓reduceIte] at hm
      have hnw_nil : nonWaitingMfs (dpSpecList ts) = [] := by
        cases h : nonWaitingMfs (dpSpecList ts) with
        | nil => rfl
        | cons _ _ => rw [h] at hnw1; simp at hnw1
      have hpick : ∀ (us : List RTree), (∀ u ∈ us, ChildAch u) →
          nonWaitingMfs (dpSpecList us) = [] → m ∈ waitingMfs (dpSpecList us) →
          ∃ bs, BTree.shapeList bs = us ∧ collectSelfTimes (evalPercList bs) = some [m] := by
        intro us
        induction us with
        | nil => intro _ _ hm0; simp [dpSpecList, waitingMfs] at hm0
        | cons u us ihu =>
          intro huach hunw hum
          have hu := huach u (List.mem_cons_self ..)
          have hus := fun v hv => huach v (List.mem_cons_of_mem _ hv)
          simp only [dpSpecList, nonWaitingMfs, waitingMfs] at hunw hum
          cases hucw : (dpSpec u).1 with
          | false => simp [hucw] at hunw
          | true =>
            simp only [hucw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hunw
            simp only [hucw, ↓reduceIte] at hum
            cases hum with
            | head =>
              obtain ⟨b, hbsh, hbe⟩ := hu.2
              obtain ⟨bs, hsh, hcol⟩ := build_all_nonW_finite us hus
              rw [hunw] at hcol
              exact ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh],
                by simp [evalPercList, hbe, collectSelfTimes, hcol]⟩
            | tail _ hmem =>
              obtain ⟨b, hbsh, hbe⟩ := hu.1 hucw
              obtain ⟨bs, hsh, hcol⟩ := ihu hus hunw hmem
              exact ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh],
                by simp [evalPercList, hbe, collectSelfTimes, hcol]⟩
      obtain ⟨bs, hsh, hcol⟩ := hpick ts hts hnw_nil hm
      refine ⟨allTrueSeed t :: bs, by simp [BTree.shapeList, allTrueSeed_shape, hsh], [0, m], ?_, Or.inr rfl⟩
      simp [evalPercList, allTrueSeed_eval, collectSelfTimes, hcol]
    | true =>
      simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnw1
      simp only [hcw, ↓reduceIte] at hm
      cases hm with
      | head =>
        obtain ⟨b, hbsh, hbe⟩ := ht.2
        obtain ⟨bs, hsh, st, hcol, hlen, hz⟩ := build_all_nonW_zero ts hts
        have hst1 : st.length = 1 := by omega
        cases st with
        | nil => simp at hst1
        | cons x xs =>
          cases xs with
          | cons _ _ => simp at hst1
          | nil =>
            have hx0 : x = 0 := hz x (List.mem_cons_self ..)
            subst hx0
            refine ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], [(dpSpec t).2, 0], ?_, Or.inl rfl⟩
            simp [evalPercList, hbe, collectSelfTimes, hcol]
      | tail _ hmem =>
        obtain ⟨b, hbsh, hbe⟩ := ht.1 hcw
        obtain ⟨bs, hsh, st, hcol, hst⟩ := ih hts hnw1 hmem
        exact ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], st,
          by simp [evalPercList, hbe, collectSelfTimes, hcol], hst⟩

theorem build_nonW0_use_wait (ts : List RTree) (hach : ∀ t ∈ ts, ChildAch t)
    (hlen : ts.length ≥ 2) (hnw : nonWaitingMfs (dpSpecList ts) = [])
    {m : Nat} (hm : m ∈ waitingMfs (dpSpecList ts)) :
    ∃ bs : List BTree, BTree.shapeList bs = ts ∧
      ∃ st, collectSelfTimes (evalPercList bs) = some st ∧
        (st = [m, 0] ∨ st = [0, m]) := by
  induction ts with
  | nil => simp at hlen
  | cons t ts ih =>
    have ht := hach t (List.mem_cons_self ..)
    have hts := fun u hu => hach u (List.mem_cons_of_mem _ hu)
    simp only [dpSpecList, nonWaitingMfs, waitingMfs] at hnw hm
    cases hcw : (dpSpec t).1 with
    | false => simp [hcw] at hnw
    | true =>
      simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnw
      simp only [hcw, ↓reduceIte] at hm
      cases hm with
      | head =>
        have hts_ne : ts ≠ [] := by
          cases ts with
          | nil => simp at hlen
          | cons _ _ => exact List.cons_ne_nil _ _
        obtain ⟨b, hbsh, hbe⟩ := ht.2
        obtain ⟨bs, hsh, hcol⟩ := build_one_zero_all_wait ts hts hts_ne hnw
        exact ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], [(dpSpec t).2, 0],
          by simp [evalPercList, hbe, collectSelfTimes, hcol], Or.inl rfl⟩
      | tail _ hmem =>
        by_cases hts2 : ts.length ≥ 2
        · obtain ⟨b, hbsh, hbe⟩ := ht.1 hcw
          obtain ⟨bs, hsh, st, hcol, hst⟩ := ih hts hts2 hnw hmem
          exact ⟨b :: bs, by simp [BTree.shapeList, hbsh, hsh], st,
            by simp [evalPercList, hbe, collectSelfTimes, hcol], hst⟩
        · cases ts with
          | nil => simp at hlen
          | cons u us =>
            cases us with
            | cons _ _ => simp at hts2
            | nil =>
              have hu := hts u (List.mem_cons_self ..)
              simp only [dpSpecList, waitingMfs] at hmem
              cases hucw : (dpSpec u).1 with
              | false =>
                simp only [hucw, Bool.false_eq_true, ↓reduceIte] at hmem
                cases hmem
              | true =>
                simp only [hucw, ↓reduceIte] at hmem
                cases hmem with
                | head =>
                  obtain ⟨bu, hbush, hbue⟩ := hu.2
                  refine ⟨[allTrueSeed t, bu], by simp [BTree.shapeList, allTrueSeed_shape, hbush], [0, (dpSpec u).2], ?_, Or.inr rfl⟩
                  simp [evalPercList, allTrueSeed_eval, hbue, collectSelfTimes]
                | tail _ hbad => cases hbad

mutual
  theorem dpSpec_achievable (t : RTree) : ChildAch t := by
    cases t with
    | node cs =>
      have hach := dpSpecList_achievable cs
      constructor
      · intro hcw
        simp only [dpSpec, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcw
        obtain ⟨hne_b, hnw_le1⟩ := hcw
        have hcs_ne : cs ≠ [] := by
          cases cs with
          | nil => simp at hne_b
          | cons _ _ => exact List.cons_ne_nil _ _
        by_cases hnw0 : nonWaitingMfs (dpSpecList cs) = []
        · obtain ⟨bs, hsh, hcol⟩ := build_one_zero_all_wait cs hach hcs_ne hnw0
          refine ⟨.bnode false bs, by simp [BTree.shape, hsh], ?_⟩
          simp [evalPerc, hcol]
        · have hnw1 : (nonWaitingMfs (dpSpecList cs)).length = 1 := by
            cases h : nonWaitingMfs (dpSpecList cs) with
            | nil => exact absurd h hnw0
            | cons _ rest =>
              rw [h] at hnw_le1
              cases rest with
              | nil => rfl
              | cons _ _ => simp at hnw_le1
          obtain ⟨bs, hsh, st, hcol, hlen, _⟩ := build_all_nonW_zero cs hach
          have hst1 : st.length = 1 := by omega
          refine ⟨.bnode false bs, by simp [BTree.shape, hsh], ?_⟩
          simp [evalPerc, hcol, hst1]
      · simp only [dpSpec]
        by_cases hlt2 : cs.length < 2
        · simp only [hlt2, ↓reduceIte]
          exact ⟨allTrueSeed (.node cs), allTrueSeed_shape (.node cs), allTrueSeed_eval (.node cs)⟩
        · simp only [hlt2, ↓reduceIte]
          have hcs2 : cs.length ≥ 2 := by omega
          by_cases hnw2 : (nonWaitingMfs (dpSpecList cs)).length ≥ 2
          · simp only [hnw2, ↓reduceIte]
            obtain ⟨bs, hsh, hcol⟩ := build_all_nonW_finite cs hach
            refine ⟨.bnode false bs, by simp [BTree.shape, hsh], ?_⟩
            simp [evalPerc, hcol, hnw2]
          · simp only [hnw2, ↓reduceIte]
            by_cases hnw1_b : (nonWaitingMfs (dpSpecList cs)).length == 1
            · simp only [hnw1_b, ↓reduceIte]
              have hnw1 : (nonWaitingMfs (dpSpecList cs)).length = 1 := by simpa using hnw1_b
              have hsum := nonWaiting_add_waiting_length (dpSpecList cs)
              have hdl := dpSpecList_length cs
              have hwge1 : (waitingMfs (dpSpecList cs)).length ≥ 1 := by omega
              have hw_ne : waitingMfs (dpSpecList cs) ≠ [] := by
                cases h : waitingMfs (dpSpecList cs) with
                | nil => rw [h] at hwge1; simp at hwge1
                | cons _ _ => exact List.cons_ne_nil _ _
              by_cases hcmp : listMax (waitingMfs (dpSpecList cs)) ≤ listMax (nonWaitingMfs (dpSpecList cs))
              · obtain ⟨bs, hsh, st, hcol, hst⟩ := build_nonW1_use_nonW cs hach hnw1 hwge1
                refine ⟨.bnode false bs, by simp [BTree.shape, hsh], ?_⟩
                rcases hst with rfl | rfl
                · simp [evalPerc, hcol, secondMin_pair_zero_right, nat_max_eq_left hcmp]
                · simp [evalPerc, hcol, secondMin_pair_zero_left, nat_max_eq_left hcmp]
              · have hlt : listMax (nonWaitingMfs (dpSpecList cs)) ≤ listMax (waitingMfs (dpSpecList cs)) := by omega
                obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_listMax hw_ne
                obtain ⟨bs, hsh, st, hcol, hst⟩ := build_nonW1_use_wait cs hach hnw1 hm
                refine ⟨.bnode false bs, by simp [BTree.shape, hsh], ?_⟩
                rcases hst with rfl | rfl
                · simp [evalPerc, hcol, secondMin_pair_zero_right, hmeq, nat_max_eq_right hlt]
                · simp [evalPerc, hcol, secondMin_pair_zero_left, hmeq, nat_max_eq_right hlt]
            · have hnw1_f : ((nonWaitingMfs (dpSpecList cs)).length == 1) = false := by
                cases h : ((nonWaitingMfs (dpSpecList cs)).length == 1) <;> simp_all
              simp only [hnw1_f, Bool.false_eq_true, ↓reduceIte]
              have hnw0 : nonWaitingMfs (dpSpecList cs) = [] := by
                cases h : nonWaitingMfs (dpSpecList cs) with
                | nil => rfl
                | cons a as =>
                  rw [h] at hnw2 hnw1_b
                  cases as with
                  | nil => simp at hnw1_b
                  | cons _ _ => simp at hnw2
              have hsum := nonWaiting_add_waiting_length (dpSpecList cs)
              have hdl := dpSpecList_length cs
              have hwge2 : (waitingMfs (dpSpecList cs)).length ≥ 2 := by rw [hnw0] at hsum; simp at hsum; omega
              have hw_ne : waitingMfs (dpSpecList cs) ≠ [] := by
                cases h : waitingMfs (dpSpecList cs) with
                | nil => rw [h] at hwge2; simp at hwge2
                | cons _ _ => exact List.cons_ne_nil _ _
              obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_listMax hw_ne
              obtain ⟨bs, hsh, st, hcol, hst⟩ := build_nonW0_use_wait cs hach hcs2 hnw0 hm
              refine ⟨.bnode false bs, by simp [BTree.shape, hsh], ?_⟩
              rcases hst with rfl | rfl
              · simp [evalPerc, hcol, secondMin_pair_zero_right, hmeq]
              · simp [evalPerc, hcol, secondMin_pair_zero_left, hmeq]
  theorem dpSpecList_achievable (ts : List RTree) : ∀ t ∈ ts, ChildAch t := by
    cases ts with
    | nil => intro t ht; cases ht
    | cons t ts =>
      intro u hu
      cases hu with
      | head => exact dpSpec_achievable t
      | tail _ hm => exact dpSpecList_achievable ts u hm
end

theorem bruteforce_le_dp (t : RTree) : bruteForceUpper t ≤ (dpSpec t).2 := by
  unfold bruteForceUpper
  apply foldl_max_le (fun b => outcomeTime (evalPerc b)) (allSeeds t) 0 (dpSpec t).2 (Nat.zero_le _)
  intro b hb
  have hsh : b.shape = t := (mem_allSeeds_iff t b).mp hb
  have hinv := (evalPerc_bounds b).2
  cases hbe : evalPerc b with
  | stuck => simp [outcomeTime]
  | waits => simp [outcomeTime]
  | self time =>
    simp only [outcomeTime]
    rw [← hsh]
    exact hinv time hbe

theorem dp_le_bruteforce (t : RTree) : (dpSpec t).2 ≤ bruteForceUpper t := by
  obtain ⟨b, hsh, hbe⟩ := (dpSpec_achievable t).2
  have hb : b ∈ allSeeds t := (mem_allSeeds_iff t b).mpr hsh
  have hle := le_foldl_max_of_mem (fun x => outcomeTime (evalPerc x)) hb 0
  simp only [hbe, outcomeTime] at hle
  exact hle

/-- Universal equivalence: O(n) DP = full 2^|V| brute force = internal-only 2^|V_int| brute force. -/
theorem dp_eq_bruteforce_all_trees (t : RTree) :
    (dpSpec t).2 = bruteForceUpper t :=
  Nat.le_antisymm (dp_le_bruteforce t) (bruteforce_le_dp t)

theorem dp_eq_bruteforce_internal (t : RTree) :
    (dpSpec t).2 = bruteForceInternal t := by
  rw [dp_eq_bruteforce_all_trees t, bruteForceInternal_eq_bruteForceUpper t]

theorem sizeList_ge_len (ts : List RTree) : RTree.sizeList ts ≥ ts.length := by
  induction ts with
  | nil => simp [RTree.sizeList]
  | cons t ts ih =>
    have ht := RTree.size_pos t
    simp only [RTree.sizeList, List.length_cons]
    omega

theorem sizeList_ge_of_mem_mf (ts : List RTree)
    (hih : ∀ t ∈ ts, 2 * (dpSpec t).2 + 1 ≤ t.size)
    {m : Nat} (hm : m ∈ nonWaitingMfs (dpSpecList ts) ∨ m ∈ waitingMfs (dpSpecList ts))
    (hlen : ts.length ≥ 2) :
    2 * (1 + m) + 1 ≤ 1 + RTree.sizeList ts := by
  have hfind : ∀ (us : List RTree), (∀ u ∈ us, 2 * (dpSpec u).2 + 1 ≤ u.size) →
      (m ∈ nonWaitingMfs (dpSpecList us) ∨ m ∈ waitingMfs (dpSpecList us)) →
      2 * m + us.length ≤ RTree.sizeList us := by
    intro us
    induction us with
    | nil => intro _ hm0; simp [dpSpecList, nonWaitingMfs, waitingMfs] at hm0
    | cons u us ihu =>
      intro hu hmem
      have hu1 := hu u (List.mem_cons_self ..)
      have hus := fun v hv => hu v (List.mem_cons_of_mem _ hv)
      have hsl := sizeList_ge_len us
      have hupos := RTree.size_pos u
      simp only [dpSpecList, nonWaitingMfs, waitingMfs] at hmem
      cases hucw : (dpSpec u).1 with
      | false =>
        simp only [hucw, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hmem
        rcases hmem with hnw | hw
        · cases hnw with
          | head => simp only [RTree.sizeList, List.length_cons]; omega
          | tail _ hm' =>
            have hrec := ihu hus (Or.inl hm')
            simp only [RTree.sizeList, List.length_cons]; omega
        · have hrec := ihu hus (Or.inr hw)
          simp only [RTree.sizeList, List.length_cons]; omega
      | true =>
        simp only [hucw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmem
        rcases hmem with hnw | hw
        · have hrec := ihu hus (Or.inl hnw)
          simp only [RTree.sizeList, List.length_cons]; omega
        · cases hw with
          | head => simp only [RTree.sizeList, List.length_cons]; omega
          | tail _ hm' =>
            have hrec := ihu hus (Or.inr hm')
            simp only [RTree.sizeList, List.length_cons]; omega
  have hres := hfind ts hih hm
  omega

theorem mem_sortNat_iff (x : Nat) (xs : List Nat) : x ∈ sortNat xs ↔ x ∈ xs := by
  have hins : ∀ (a : Nat) (ys : List Nat), x ∈ insertSorted a ys ↔ x = a ∨ x ∈ ys := by
    intro a ys
    induction ys with
    | nil => simp [insertSorted]
    | cons y ys ih =>
      simp only [insertSorted]
      split
      · simp [List.mem_cons]
      · simp only [List.mem_cons, ih]
        constructor
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
  induction xs with
  | nil => simp [sortNat]
  | cons a xs ih => simp [sortNat, hins, ih]

theorem secondMin_mem {xs : List Nat} (hlen : xs.length ≥ 2) : secondMin xs ∈ xs := by
  have hlenS : (sortNat xs).length ≥ 2 := by rw [length_sortNat]; exact hlen
  unfold secondMin
  cases hsort : sortNat xs with
  | nil => rw [hsort] at hlenS; simp at hlenS
  | cons a rest =>
    cases rest with
    | nil => rw [hsort] at hlenS; simp at hlenS
    | cons b tail =>
      have hmem : b ∈ sortNat xs := by rw [hsort]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
      exact (mem_sortNat_iff b xs).mp hmem

mutual
  theorem dp_extremal_upper_bound (t : RTree) : 2 * (dpSpec t).2 + 1 ≤ t.size := by
    cases t with
    | node cs =>
      have hih := dpList_extremal_upper_bound cs
      simp only [dpSpec, RTree.size]
      by_cases hlt2 : cs.length < 2
      · simp only [hlt2, ↓reduceIte]; omega
      · simp only [hlt2, ↓reduceIte]
        have hcs2 : cs.length ≥ 2 := by omega
        by_cases hnw2 : (nonWaitingMfs (dpSpecList cs)).length ≥ 2
        · simp only [hnw2, ↓reduceIte]
          exact sizeList_ge_of_mem_mf cs hih (Or.inl (secondMin_mem hnw2)) hcs2
        · simp only [hnw2, ↓reduceIte]
          by_cases hnw1_b : (nonWaitingMfs (dpSpecList cs)).length == 1
          · simp only [hnw1_b, ↓reduceIte]
            have hnw1 : (nonWaitingMfs (dpSpecList cs)).length = 1 := by simpa using hnw1_b
            have hsum := nonWaiting_add_waiting_length (dpSpecList cs)
            have hdl := dpSpecList_length cs
            have hwge1 : (waitingMfs (dpSpecList cs)).length ≥ 1 := by omega
            have hnw_ne : nonWaitingMfs (dpSpecList cs) ≠ [] := by
              cases h : nonWaitingMfs (dpSpecList cs) with
              | nil => rw [h] at hnw1; simp at hnw1
              | cons _ _ => exact List.cons_ne_nil _ _
            have hw_ne : waitingMfs (dpSpecList cs) ≠ [] := by
              cases h : waitingMfs (dpSpecList cs) with
              | nil => rw [h] at hwge1; simp at hwge1
              | cons _ _ => exact List.cons_ne_nil _ _
            by_cases hcmp : listMax (waitingMfs (dpSpecList cs)) ≤ listMax (nonWaitingMfs (dpSpecList cs))
            · rw [nat_max_eq_left hcmp]
              obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_listMax hnw_ne
              rw [← hmeq]
              exact sizeList_ge_of_mem_mf cs hih (Or.inl hm) hcs2
            · have hle : listMax (nonWaitingMfs (dpSpecList cs)) ≤ listMax (waitingMfs (dpSpecList cs)) := by omega
              rw [nat_max_eq_right hle]
              obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_listMax hw_ne
              rw [← hmeq]
              exact sizeList_ge_of_mem_mf cs hih (Or.inr hm) hcs2
          · have hnw1_f : ((nonWaitingMfs (dpSpecList cs)).length == 1) = false := by
              cases h : ((nonWaitingMfs (dpSpecList cs)).length == 1) <;> simp_all
            simp only [hnw1_f, Bool.false_eq_true, ↓reduceIte]
            have hnw0 : nonWaitingMfs (dpSpecList cs) = [] := by
              cases h : nonWaitingMfs (dpSpecList cs) with
              | nil => rfl
              | cons a as =>
                rw [h] at hnw2 hnw1_b
                cases as with
                | nil => simp at hnw1_b
                | cons _ _ => simp at hnw2
            have hsum := nonWaiting_add_waiting_length (dpSpecList cs)
            have hdl := dpSpecList_length cs
            have hwge2 : (waitingMfs (dpSpecList cs)).length ≥ 2 := by rw [hnw0] at hsum; simp at hsum; omega
            have hw_ne : waitingMfs (dpSpecList cs) ≠ [] := by
              cases h : waitingMfs (dpSpecList cs) with
              | nil => rw [h] at hwge2; simp at hwge2
              | cons _ _ => exact List.cons_ne_nil _ _
            obtain ⟨m, hm, hmeq⟩ := exists_mem_eq_listMax hw_ne
            rw [← hmeq]
            exact sizeList_ge_of_mem_mf cs hih (Or.inr hm) hcs2
  theorem dpList_extremal_upper_bound (ts : List RTree) :
      ∀ t ∈ ts, 2 * (dpSpec t).2 + 1 ≤ t.size := by
    cases ts with
    | nil => intro t ht; cases ht
    | cons t ts =>
      intro u hu
      cases hu with
      | head => exact dp_extremal_upper_bound t
      | tail _ hm => exact dpList_extremal_upper_bound ts u hm
end

/-- EXTREMAL CENTIPEDE FAMILY: achieves M(T, 2) = floor((n-1)/2) for EVERY n >= 3. -/
def centipedeOdd : Nat → RTree
  | 0 => .node []
  | 1 => .node [.node [], .node []]
  | k + 2 => .node [.node [], centipedeOdd (k + 1)]

def centipedeEven : Nat → RTree
  | 0 => .node [.node []]
  | 1 => .node [.node [], .node [], .node []]
  | k + 2 => .node [.node [], centipedeEven (k + 1)]

def extremalTree (n : Nat) : RTree :=
  if n % 2 == 1 then centipedeOdd (n / 2) else centipedeEven ((n - 1) / 2)

theorem centipedeOdd_size (k : Nat) (hk : k ≥ 1) :
    (centipedeOdd k).size = 2 * k + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ j =>
      have hrec := ih (by omega)
      simp only [centipedeOdd, RTree.size, RTree.sizeList]
      omega

theorem centipedeEven_size (k : Nat) (hk : k ≥ 1) :
    (centipedeEven k).size = 2 * k + 2 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ j =>
      have hrec := ih (by omega)
      simp only [centipedeEven, RTree.size, RTree.sizeList]
      omega

theorem centipedeOdd_dp (k : Nat) (hk : k ≥ 1) :
    dpSpec (centipedeOdd k) = (false, k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [centipedeOdd, dpSpec, dpSpecList, nonWaitingMfs, secondMin, sortNat, insertSorted]
    | succ j =>
      have hrec := ih (by omega)
      simp only [centipedeOdd, dpSpec, dpSpecList, hrec]
      simp [nonWaitingMfs, secondMin_pair_zero_left]
      omega

theorem centipedeEven_dp (k : Nat) (hk : k ≥ 1) :
    dpSpec (centipedeEven k) = (false, k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [centipedeEven, dpSpec, dpSpecList, nonWaitingMfs, secondMin, sortNat, insertSorted]
    | succ j =>
      have hrec := ih (by omega)
      simp only [centipedeEven, dpSpec, dpSpecList, hrec]
      simp [nonWaitingMfs, secondMin_pair_zero_left]
      omega

theorem extremalTree_size (n : Nat) (hn : n ≥ 3) :
    (extremalTree n).size = n := by
  unfold extremalTree
  by_cases hodd : n % 2 = 1
  · simp only [hodd, beq_self_eq_true, ↓reduceIte]
    have hsz := centipedeOdd_size (n / 2) (by omega)
    omega
  · have hmod0 : (n % 2 == 1) = false := by
      have : n % 2 = 0 := by omega
      simp [this]
    simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
    have hsz := centipedeEven_size ((n - 1) / 2) (by omega)
    omega

theorem extremalTree_dp (n : Nat) (hn : n ≥ 3) :
    (dpSpec (extremalTree n)).2 = (n - 1) / 2 := by
  unfold extremalTree
  by_cases hodd : n % 2 = 1
  · simp only [hodd, beq_self_eq_true, ↓reduceIte]
    have hdp := centipedeOdd_dp (n / 2) (by omega)
    rw [hdp]
    dsimp only
    omega
  · have hmod0 : (n % 2 == 1) = false := by
      have : n % 2 = 0 := by omega
      simp [this]
    simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
    have hdp := centipedeEven_dp ((n - 1) / 2) (by omega)
    rw [hdp]

/-- EXACT EXTREMAL THEOREM (UPPER BOUND + SHARPNESS) FOR ALL n >= 3. -/
theorem exact_extremal_M_trees (n : Nat) (hn : n ≥ 3) :
    (∀ t : RTree, t.size = n → bruteForceInternal t ≤ (n - 1) / 2) ∧
    (∃ t : RTree, t.size = n ∧ bruteForceInternal t = (n - 1) / 2) := by
  constructor
  · intro t ht
    rw [← dp_eq_bruteforce_internal t]
    have hbd := dp_extremal_upper_bound t
    omega
  · refine ⟨extremalTree n, extremalTree_size n hn, ?_⟩
    rw [← dp_eq_bruteforce_internal (extremalTree n)]
    exact extremalTree_dp n hn

#print axioms bruteForceInternal_eq_bruteForceUpper
#print axioms dp_eq_bruteforce_internal
#print axioms exact_extremal_M_trees

end BootstrapPercolationTreesInternalAndExtremal
