/-!
# Eylem #69025 / STRAT-5717D1F6E3: 2-Neighbor Bootstrap Percolation on Finite Trees
Pure-Init Lean 4.36.0 + Lake 5.0.0 formalization (zero `sorry`, zero `decide`/`native_decide`).

Proves:
1. Universal equivalence between the O(n) Tree-DP (`maxFinite`), full 2^{|V|} brute-force
   (`bruteForceUpper`), and 2^{|V_int|} internal-vertex brute-force (`bruteForceInternal`)
   on all finite trees (`dp_eq_bruteforce_all_trees`, `dp_eq_bruteforce_internal`,
   `bruteForceInternal_eq_bruteForceUpper`, `dp_eq_bruteforce_ge13`).
2. Universal internal-vertex upper bound (`dp_le_internalCount`, `bruteforce_le_internalCount`).
3. Universal seed-subset monotonicity (`evalRoot_mono`): adding seeds never breaks percolation
   and never slows down infection time.
4. Universal extremal upper bound `M(T, 2) <= (n - 1) / 2` and sharpness for all `n >= 3`
   and `n >= 13` (`bruteforce_le_half_size`, `extremal_sharpness_all_n`, `extremal_sharpness_ge13`).
-/

namespace BootstrapPercolationLake

/-! ## 1. Auxiliary list relations, sorting, and `secondMin` -/

inductive RelList {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : RelList R [] []
  | cons {a b as bs} : R a b → RelList R as bs → RelList R (a :: as) (b :: bs)

theorem RelList.length_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : RelList R as bs) : as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (isort xs)

def isSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ isSorted (b :: rest)

theorem insertNat_length (x : Nat) (l : List Nat) : (insertNat x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertNat]
    split
    · rfl
    · simp [ih]

theorem isort_length (l : List Nat) : (isort l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [isort, insertNat_length, ih]

theorem mem_insertNat {x y : Nat} {l : List Nat} :
    y ∈ insertNat x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertNat]
  | cons z zs ih =>
    simp only [insertNat]
    split
    · simp
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
             fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩

theorem mem_isort {y : Nat} {l : List Nat} : y ∈ isort l ↔ y ∈ l := by
  induction l with
  | nil => simp [isort]
  | cons x xs ih => simp [isort, mem_insertNat, ih]

theorem insertNat_sorted (x : Nat) {l : List Nat} (hl : isSorted l) : isSorted (insertNat x l) := by
  induction l with
  | nil => trivial
  | cons y ys ih =>
    simp only [insertNat]
    split
    · rename_i hxy
      exact ⟨hxy, hl⟩
    · rename_i hxy
      have hyx : y ≤ x := Nat.le_of_not_ge hxy
      cases ys with
      | nil => exact ⟨hyx, trivial⟩
      | cons z zs =>
        simp only [insertNat]
        split
        · rename_i hxz
          exact ⟨hyx, hxz, hl.2⟩
        · rename_i hxz; have ih2 := ih hl.2; simp only [insertNat, hxz, ite_false] at ih2; exact ⟨hl.1, ih2⟩

theorem isort_sorted (l : List Nat) : isSorted (isort l) := by
  induction l with
  | nil => trivial
  | cons x xs ih => exact insertNat_sorted x ih

def secondMin (l : List Nat) : Nat :=
  match isort l with
  | _ :: b :: _ => b
  | _ => 0

def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxList xs)

theorem le_maxList {x : Nat} {l : List Nat} (hx : x ∈ l) : x ≤ maxList l := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

theorem maxList_le {M : Nat} {l : List Nat} (h : ∀ x ∈ l, x ≤ M) : maxList l ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    exact Nat.max_le.mpr ⟨h y (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem exists_mem_eq_maxList {l : List Nat} (hne : l ≠ []) : ∃ x ∈ l, x = maxList l := by
  induction l with
  | nil => exact absurd rfl hne
  | cons y ys ih =>
    cases ys with
    | nil => exact ⟨y, List.mem_cons_self .., by simp [maxList]⟩
    | cons z zs =>
      obtain ⟨m, hm, heq⟩ := ih (by simp)
      by_cases hle : y ≤ maxList (z :: zs)
      · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
        change m = Nat.max y (maxList (z :: zs))
        rw [heq]; simp [hle]
      · refine ⟨y, List.mem_cons_self .., ?_⟩
        change y = Nat.max y (maxList (z :: zs))
        simp [Nat.max_def, hle]

theorem secondMin_le_of_all_le {l : List Nat} {M : Nat} (h : ∀ x ∈ l, x ≤ M) :
    secondMin l ≤ M := by
  unfold secondMin
  cases hs : isort l with
  | nil => exact Nat.zero_le _
  | cons a rest =>
    cases rest with
    | nil => exact Nat.zero_le _
    | cons b bs =>
      have hb : b ∈ isort l := by rw [hs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      exact h b (mem_isort.mp hb)

def countLe (t : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x ≤ t then 1 else 0) + countLe t xs

theorem countLe_insertNat (t x : Nat) (l : List Nat) :
    countLe t (insertNat x l) = (if x ≤ t then 1 else 0) + countLe t l := by
  induction l with
  | nil => simp [insertNat, countLe]
  | cons y ys ih =>
    simp only [insertNat]
    split
    · simp [countLe]
    · simp only [countLe, ih]
      omega

theorem countLe_isort (t : Nat) (l : List Nat) : countLe t (isort l) = countLe t l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [isort, countLe_insertNat, countLe, ih]

theorem sorted_head_le_all {a : Nat} {l : List Nat} (h : isSorted (a :: l)) :
    ∀ x ∈ l, a ≤ x := by
  induction l generalizing a with
  | nil => intro _ hx; cases hx
  | cons b bs ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact Nat.le_trans h.1 (ih h.2 x hx)

theorem countLe_zero_of_lt_head {t a : Nat} {l : List Nat} (h : isSorted (a :: l)) (hta : t < a) :
    countLe t (a :: l) = 0 := by
  have hnot : ¬ (a ≤ t) := Nat.not_le_of_gt hta
  have hall : ∀ x ∈ l, ¬ (x ≤ t) := fun x hx =>
    Nat.not_le_of_gt (Nat.lt_of_lt_of_le hta (sorted_head_le_all h x hx))
  suffices ∀ ys, (∀ x ∈ ys, ¬ (x ≤ t)) → countLe t ys = 0 by
    simp only [countLe, hnot, ite_false, Nat.zero_add]
    exact this l hall
  intro ys hys
  induction ys with
  | nil => rfl
  | cons z zs ih =>
    have hz : ¬ (z ≤ t) := hys z (List.mem_cons_self ..)
    simp only [countLe, hz, ite_false, Nat.zero_add]
    exact ih (fun x hx => hys x (List.mem_cons_of_mem _ hx))

theorem secondMin_le_iff {l : List Nat} (hlen : 2 ≤ l.length) (t : Nat) :
    secondMin l ≤ t ↔ 2 ≤ countLe t l := by
  rw [← countLe_isort]
  unfold secondMin
  have hsort := isort_sorted l
  have hlen' : 2 ≤ (isort l).length := by rw [isort_length]; exact hlen
  cases hs : isort l with
  | nil => rw [hs] at hlen'; simp at hlen'
  | cons a rest =>
    cases rest with
    | nil => rw [hs] at hlen'; simp at hlen'
    | cons b bs =>
      rw [hs] at hsort
      constructor
      · intro hbt
        have hat : a ≤ t := Nat.le_trans hsort.1 hbt
        simp only [countLe, hat, hbt, ite_true]
        omega
      · intro hcnt
        by_cases hle : b ≤ t
        · exact hle
        · have hgt : t < b := Nat.lt_of_not_ge hle
          have h0 : countLe t (b :: bs) = 0 := countLe_zero_of_lt_head hsort.2 hgt
          have hstep : countLe t (a :: b :: bs) = (if a ≤ t then 1 else 0) + countLe t (b :: bs) := rfl
          rw [hstep, h0] at hcnt
          split at hcnt <;> omega

theorem secondMin_le_of_countLe {l1 l2 : List Nat} (h1 : 2 ≤ l1.length) (h2 : 2 ≤ l2.length)
    (hcnt : ∀ t, countLe t l2 ≤ countLe t l1) : secondMin l1 ≤ secondMin l2 := by
  rw [secondMin_le_iff h1]
  have hself : 2 ≤ countLe (secondMin l2) l2 := (secondMin_le_iff h2 (secondMin l2)).mp (Nat.le_refl _)
  exact Nat.le_trans hself (hcnt (secondMin l2))

theorem secondMin_two (a b : Nat) : secondMin [a, b] = Nat.max a b := by
  unfold secondMin
  simp only [isort, insertNat]
  by_cases h : a ≤ b
  · simp [h, Nat.max_eq_right h]
  · have hba : b ≤ a := Nat.le_of_not_ge h
    simp [h, Nat.max_eq_left hba]

/-! ## 2. Finite Rooted Trees, Seeds, and 2-Neighbor Bootstrap Percolation -/

inductive RTree where
  | node (children : List RTree) : RTree

def RTree.size : RTree → Nat
  | .node cs => 1 + sizeList cs
where
  sizeList : List RTree → Nat
    | [] => 0
    | c :: cs => c.size + sizeList cs

theorem RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t with
  | node cs => simp [RTree.size]

def RTree.internalCount : RTree → Nat
  | .node cs => (if cs.isEmpty then 0 else 1) + internalList cs
where
  internalList : List RTree → Nat
    | [] => 0
    | c :: cs => c.internalCount + internalList cs

inductive Seed where
  | snode (seeded : Bool) (children : List Seed) : Seed

inductive PercRes where
  | stuck : PercRes
  | wait : PercRes
  | finite (t : Nat) : PercRes
  deriving DecidableEq

def collectFinites : List PercRes → Option (List Nat)
  | [] => some []
  | .stuck :: _ => none
  | .wait :: rs => collectFinites rs
  | .finite k :: rs =>
    match collectFinites rs with
    | none => none
    | some ks => some (k :: ks)

def combineRoot (b : Bool) (rs : List PercRes) : PercRes :=
  match collectFinites rs with
  | none => .stuck
  | some ks =>
    if b then
      .finite 0
    else
      match ks with
      | [] => .stuck
      | [_] => .wait
      | _ :: _ :: _ => .finite (1 + secondMin ks)

def evalRoot : RTree → Seed → PercRes
  | .node cs, .snode b ss => combineRoot b (evalList cs ss)
where
  evalList : List RTree → List Seed → List PercRes
    | [], [] => []
    | c :: cs, s :: ss => evalRoot c s :: evalList cs ss
    | _, _ => [.stuck]

/-- Exhaustive enumeration of all 2^{|V|} seed assignments on a tree. -/
def allSeeds : RTree → List Seed
  | .node cs =>
    let childCombos := allSeedsList cs
    childCombos.map (Seed.snode false) ++ childCombos.map (Seed.snode true)
where
  allSeedsList : List RTree → List (List Seed)
    | [] => [[]]
    | c :: cs =>
      (allSeeds c).flatMap (fun s => (allSeedsList cs).map (fun ss => s :: ss))

/-- Exhaustive enumeration of all 2^{|V_int|} internal-vertex seed assignments (leaves seeded). -/
def allInternalSeeds : RTree → List Seed
  | .node [] => [Seed.snode true []]
  | .node (c :: cs) =>
    let childCombos := allInternalSeedsList (c :: cs)
    childCombos.map (Seed.snode false) ++ childCombos.map (Seed.snode true)
where
  allInternalSeedsList : List RTree → List (List Seed)
    | [] => [[]]
    | c :: cs =>
      (allInternalSeeds c).flatMap (fun s => (allInternalSeedsList cs).map (fun ss => s :: ss))

def percTime : PercRes → Nat
  | .finite k => k
  | _ => 0

def bruteForceUpper (t : RTree) : Nat :=
  maxList ((allSeeds t).map (fun s => percTime (evalRoot t s)))

def bruteForceInternal (t : RTree) : Nat :=
  maxList ((allInternalSeeds t).map (fun s => percTime (evalRoot t s)))

/-! ## 3. O(n) Tree-DP Definition -/

structure DPState where
  canWait : Bool
  maxFin : Nat
  deriving DecidableEq

def combineDP (states : List DPState) : DPState :=
  let nw := states.filter (fun st => !st.canWait)
  let w := states.filter (fun st => st.canWait)
  let cw := (!states.isEmpty) && (nw.length ≤ 1)
  let mf :=
    if states.length ≤ 1 then
      0
    else if 2 ≤ nw.length then
      1 + secondMin (nw.map DPState.maxFin)
    else if nw.length == 1 then
      match nw with
      | [st0] => 1 + Nat.max st0.maxFin (maxList (w.map DPState.maxFin))
      | _ => 0
    else
      1 + maxList (w.map DPState.maxFin)
  { canWait := cw, maxFin := mf }

def dp : RTree → DPState
  | .node cs => combineDP (dpList cs)
where
  dpList : List RTree → List DPState
    | [] => []
    | c :: cs => dp c :: dpList cs

def maxFinite (t : RTree) : Nat := (dp t).maxFin
def canWait (t : RTree) : Bool := (dp t).canWait

theorem mem_dpList_iff {st : DPState} {cs : List RTree} :
    st ∈ dp.dpList cs ↔ ∃ c ∈ cs, dp c = st := by
  induction cs with
  | nil => simp [dp.dpList]
  | cons c rest ih =>
    simp only [dp.dpList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact ⟨c, Or.inl rfl, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    · rintro ⟨x, rfl | hx, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, rfl⟩

theorem dpList_length (cs : List RTree) : (dp.dpList cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp [dp.dpList, ih]

theorem filter_partition_length (states : List DPState) :
    (states.filter (fun st => !st.canWait)).length +
    (states.filter (fun st => st.canWait)).length = states.length := by
  induction states with
  | nil => rfl
  | cons st sts ih =>
    cases h : st.canWait <;> simp [List.filter, h] <;> omega

/-! ## 4. Compatibility & Exhaustive Membership (All Seeds vs Internal Seeds) -/

inductive Compatible : RTree → Seed → Prop where
  | mk {cs ss b} : RelList Compatible cs ss → Compatible (.node cs) (.snode b ss)

inductive LeafSeeded : RTree → Seed → Prop where
  | leaf : LeafSeeded (.node []) (.snode true [])
  | internal {c cs ss b} :
      RelList LeafSeeded (c :: cs) ss → LeafSeeded (.node (c :: cs)) (.snode b ss)

theorem leafSeeded_imp_compatible : ∀ {t s}, LeafSeeded t s → Compatible t s
  | _, _, .leaf => .mk .nil
  | _, _, .internal h => .mk (aux h)
where
  aux : ∀ {cs ss}, RelList LeafSeeded cs ss → RelList Compatible cs ss
    | _, _, .nil => .nil
    | _, _, .cons h1 h2 => .cons (leafSeeded_imp_compatible h1) (aux h2)

mutual
theorem mem_allSeeds_iff : ∀ (t : RTree) (s : Seed), s ∈ allSeeds t ↔ Compatible t s
  | .node cs, .snode b ss => by
    simp only [allSeeds, List.mem_append, List.mem_map]
    constructor
    · intro h
      rcases h with ⟨ss', hss', heq⟩ | ⟨ss', hss', heq⟩ <;>
        · injection heq with _ hss
          subst hss
          exact .mk ((mem_allSeedsList_iff cs ss').mp hss')
    · intro h
      cases h with
      | mk hrel =>
        have hmem := (mem_allSeedsList_iff cs ss).mpr hrel
        cases b
        · exact Or.inl ⟨ss, hmem, rfl⟩
        · exact Or.inr ⟨ss, hmem, rfl⟩

theorem mem_allSeedsList_iff : ∀ (cs : List RTree) (ss : List Seed),
    ss ∈ allSeeds.allSeedsList cs ↔ RelList Compatible cs ss
  | [], [] => by simp [allSeeds.allSeedsList]; exact RelList.nil
  | [], _ :: _ => by simp [allSeeds.allSeedsList]; intro h; cases h
  | _ :: _, [] => by simp [allSeeds.allSeedsList]; intro h; cases h
  | c :: cs, s :: ss => by
    simp only [allSeeds.allSeedsList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨s0, hs0, ss0, hss0, heq⟩
      injection heq with h1 h2
      subst h1; subst h2
      exact .cons ((mem_allSeeds_iff c s0).mp hs0) ((mem_allSeedsList_iff cs ss0).mp hss0)
    · intro h
      cases h with
      | cons hc hcs =>
        exact ⟨s, (mem_allSeeds_iff c s).mpr hc, ss, (mem_allSeedsList_iff cs ss).mpr hcs, rfl⟩
end

mutual
theorem mem_allInternalSeeds_iff : ∀ (t : RTree) (s : Seed), s ∈ allInternalSeeds t ↔ LeafSeeded t s
  | .node [], .snode b ss => by
    simp only [allInternalSeeds, List.mem_singleton]
    constructor
    · intro h
      injection h with hb hss
      subst hb; subst hss
      exact .leaf
    · intro h
      cases h
      rfl
  | .node (c :: cs), .snode b ss => by
    simp only [allInternalSeeds, List.mem_append, List.mem_map]
    constructor
    · intro h
      rcases h with ⟨ss', hss', heq⟩ | ⟨ss', hss', heq⟩ <;>
        · injection heq with _ hss
          subst hss
          exact .internal ((mem_allInternalSeedsList_iff (c :: cs) ss').mp hss')
    · intro h
      cases h with
      | internal hrel =>
        have hmem := (mem_allInternalSeedsList_iff (c :: cs) ss).mpr hrel
        cases b
        · exact Or.inl ⟨ss, hmem, rfl⟩
        · exact Or.inr ⟨ss, hmem, rfl⟩

theorem mem_allInternalSeedsList_iff : ∀ (cs : List RTree) (ss : List Seed),
    ss ∈ allInternalSeeds.allInternalSeedsList cs ↔ RelList LeafSeeded cs ss
  | [], [] => by simp [allInternalSeeds.allInternalSeedsList]; exact RelList.nil
  | [], _ :: _ => by simp [allInternalSeeds.allInternalSeedsList]; intro h; cases h
  | _ :: _, [] => by simp [allInternalSeeds.allInternalSeedsList]; intro h; cases h
  | c :: cs, s :: ss => by
    simp only [allInternalSeeds.allInternalSeedsList, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨s0, hs0, ss0, hss0, heq⟩
      injection heq with h1 h2
      subst h1; subst h2
      exact .cons ((mem_allInternalSeeds_iff c s0).mp hs0) ((mem_allInternalSeedsList_iff cs ss0).mp hss0)
    · intro h
      cases h with
      | cons hc hcs =>
        exact ⟨s, (mem_allInternalSeeds_iff c s).mpr hc, ss, (mem_allInternalSeedsList_iff cs ss).mpr hcs, rfl⟩
end

theorem collectFinites_none_of_mem_stuck {rs : List PercRes} (h : .stuck ∈ rs) :
    collectFinites rs = none := by
  induction rs with
  | nil => cases h
  | cons r rs ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · cases r <;> simp [collectFinites, ih h]

theorem evalRoot_not_stuck_imp_leafSeeded : ∀ {t s}, Compatible t s → evalRoot t s ≠ .stuck → LeafSeeded t s
  | .node [], .snode b ss, .mk hrel, hns => by
    cases hrel
    cases b
    · exfalso; apply hns; rfl
    · exact .leaf
  | .node (c :: cs), .snode b ss, .mk hrel, hns => by
    refine .internal (aux hrel ?_)
    intro r hr
    intro hst
    apply hns
    simp only [evalRoot, combineRoot]
    rw [collectFinites_none_of_mem_stuck (hst ▸ hr)]
where
  aux : ∀ {cs ss}, RelList Compatible cs ss →
      (∀ r ∈ evalRoot.evalList cs ss, r ≠ .stuck) → RelList LeafSeeded cs ss
    | [], [], .nil, _ => .nil
    | c :: cs, s :: ss, .cons hc hcs, hns =>
      .cons
        (evalRoot_not_stuck_imp_leafSeeded hc (hns (evalRoot c s) (List.mem_cons_self ..)))
        (aux hcs (fun r hr => hns r (List.mem_cons_of_mem _ hr)))

theorem bruteForceInternal_eq_bruteForceUpper (t : RTree) :
    bruteForceInternal t = bruteForceUpper t := by
  apply Nat.le_antisymm
  · unfold bruteForceInternal bruteForceUpper
    apply maxList_le
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨s, hs, rfl⟩
    apply le_maxList
    simp only [List.mem_map]
    exact ⟨s, (mem_allSeeds_iff t s).mpr (leafSeeded_imp_compatible ((mem_allInternalSeeds_iff t s).mp hs)), rfl⟩
  · unfold bruteForceInternal bruteForceUpper
    apply maxList_le
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨s, hs, rfl⟩
    cases he : evalRoot t s with
    | stuck => exact Nat.zero_le _
    | wait => exact Nat.zero_le _
    | finite k =>
      have hls : LeafSeeded t s :=
        evalRoot_not_stuck_imp_leafSeeded ((mem_allSeeds_iff t s).mp hs) (by rw [he]; simp)
      apply le_maxList
      simp only [List.mem_map]
      exact ⟨s, (mem_allInternalSeeds_iff t s).mpr hls, by simp [he, percTime]⟩

/-! ## 5. Soundness (Upper Bound) and Completeness (Achievability) of O(n) DP -/

def ValidRes (st : DPState) : PercRes → Prop
  | .stuck => True
  | .wait => st.canWait = true
  | .finite k => k ≤ st.maxFin

theorem validRes_collect_props {states : List DPState} {rs : List PercRes}
    (hrel : RelList ValidRes states rs) :
    ∀ ks, collectFinites rs = some ks →
      (∀ k ∈ ks, ∃ st ∈ states, k ≤ st.maxFin) ∧
      (∀ t, countLe t ((states.filter (fun st => !st.canWait)).map DPState.maxFin) ≤ countLe t ks) ∧
      (states.filter (fun st => !st.canWait)).length ≤ ks.length ∧
      ks.length ≤ states.length := by
  induction hrel with
  | nil =>
    intro ks hcol
    simp [collectFinites] at hcol
    subst hcol
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk; cases hk
    · intro _; exact Nat.le_refl 0
    · exact Nat.le_refl 0
    · exact Nat.le_refl 0
  | cons hr hrest ih =>
    rename_i st r sts rs'
    intro ks hcol
    cases r with
    | stuck => simp [collectFinites] at hcol
    | wait =>
      simp only [collectFinites] at hcol
      obtain ⟨hmem, hcnt, hnwlen, hklen⟩ := ih ks hcol
      have hcw : st.canWait = true := hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk
        obtain ⟨st', hst', hk'⟩ := hmem k hk
        exact ⟨st', List.mem_cons_of_mem _ hst', hk'⟩
      · intro t; simp [hcw]; exact hcnt t
      · simp [hcw]; exact hnwlen
      · simp; omega
    | finite k0 =>
      simp only [collectFinites] at hcol
      cases hc' : collectFinites rs' with
      | none => rw [hc'] at hcol; cases hcol
      | some ks' =>
        rw [hc'] at hcol
        injection hcol with hks
        subst hks
        obtain ⟨hmem, hcnt, hnwlen, hklen⟩ := ih ks' hc'
        have hk0 : k0 ≤ st.maxFin := hr
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          simp only [List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact ⟨st, List.mem_cons_self .., hk0⟩
          · obtain ⟨st', hst', hk'⟩ := hmem k hk
            exact ⟨st', List.mem_cons_of_mem _ hst', hk'⟩
        · intro t
          cases hcw : st.canWait with
          | true =>
            simp only [List.filter, hcw, Bool.not_true, countLe]
            have := hcnt t; omega
          | false =>
            simp only [List.filter, hcw, Bool.not_false, List.map, countLe]
            have hstep : (if st.maxFin ≤ t then 1 else 0) ≤ (if k0 ≤ t then 1 else 0) := by
              by_cases hle : st.maxFin ≤ t
              · have hk0t : k0 ≤ t := Nat.le_trans hk0 hle
                simp [hle, hk0t]
              · simp [hle]
            exact Nat.add_le_add hstep (hcnt t)
        · cases hcw : st.canWait with
          | true => simp [hcw]; omega
          | false => simp [hcw]; omega
        · simp; omega

theorem combineDP_sound {states : List DPState} {rs : List PercRes} (b : Bool)
    (hrel : RelList ValidRes states rs) :
    ValidRes (combineDP states) (combineRoot b rs) := by
  unfold combineRoot
  cases hcol : collectFinites rs with
  | none => trivial
  | some ks =>
    by_cases hb : b = true
    · subst hb; simp only [ite_true]; exact Nat.zero_le _
    · simp only [hb, Bool.false_eq_true, ite_false]
      obtain ⟨hmem, hcnt, hnwlen, hklen⟩ := validRes_collect_props hrel ks hcol
      cases hks : ks with
      | nil => trivial
      | cons k1 rest =>
        cases rest with
        | nil =>
          rw [hks] at hnwlen hklen
          simp only [ValidRes, combineDP, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            decide_eq_true_eq]
          constructor
          · intro hemp
            rw [hemp] at hklen
            simp at hklen
          · exact hnwlen
        | cons k2 rest2 =>
          rw [hks] at hmem hcnt hnwlen hklen
          have hstlen : ¬ (states.length ≤ 1) := by simp at hklen; omega
          simp only [ValidRes, combineDP, hstlen, ite_false]
          by_cases hnw2 : 2 ≤ (states.filter (fun st => !st.canWait)).length
          · simp only [hnw2, ite_true]
            apply Nat.add_le_add_left
            exact secondMin_le_of_countLe (by simp) (by simp [hnw2]) hcnt
          · simp only [hnw2, ite_false]
            by_cases hnw1 : ((states.filter (fun st => !st.canWait)).length == 1) = true
            · simp only [hnw1, ite_true]
              have hnw1' : (states.filter (fun st => !st.canWait)).length = 1 := by simpa using hnw1
              cases hnw_eq : states.filter (fun st => !st.canWait) with
              | nil => rw [hnw_eq] at hnw1'; simp at hnw1'
              | cons st0 nw_rest =>
                cases nw_rest with
                | cons _ _ => rw [hnw_eq] at hnw1'; simp at hnw1'
                | nil =>
                  apply Nat.add_le_add_left
                  apply secondMin_le_of_all_le
                  intro k hk
                  obtain ⟨st, hst, hkst⟩ := hmem k hk
                  cases hcw : st.canWait with
                  | false =>
                    have hst_nw : st ∈ states.filter (fun st => !st.canWait) :=
                      List.mem_filter.mpr ⟨hst, by simp [hcw]⟩
                    rw [hnw_eq, List.mem_singleton] at hst_nw
                    subst hst_nw
                    exact Nat.le_trans hkst (Nat.le_max_left _ _)
                  | true =>
                    have hst_w : st ∈ states.filter (fun st => st.canWait) :=
                      List.mem_filter.mpr ⟨hst, by simp [hcw]⟩
                    have hst_wmap : st.maxFin ∈ (states.filter (fun st => st.canWait)).map DPState.maxFin :=
                      List.mem_map.mpr ⟨st, hst_w, rfl⟩
                    exact Nat.le_trans hkst (Nat.le_trans (le_maxList hst_wmap) (Nat.le_max_right _ _))
            · simp only [hnw1]
              have hnw0 : (states.filter (fun st => !st.canWait)).length = 0 := by
                have hne : (states.filter (fun st => !st.canWait)).length ≠ 1 := by
                  intro h; apply hnw1; simp [h]
                omega
              apply Nat.add_le_add_left
              apply secondMin_le_of_all_le
              intro k hk
              obtain ⟨st, hst, hkst⟩ := hmem k hk
              cases hcw : st.canWait with
              | false =>
                have hst_nw : st ∈ states.filter (fun st => !st.canWait) :=
                  List.mem_filter.mpr ⟨hst, by simp [hcw]⟩
                have hpos : 0 < (states.filter (fun st => !st.canWait)).length :=
                  List.length_pos_of_mem hst_nw
                omega
              | true =>
                have hst_w : st ∈ states.filter (fun st => st.canWait) :=
                  List.mem_filter.mpr ⟨hst, by simp [hcw]⟩
                have hst_wmap : st.maxFin ∈ (states.filter (fun st => st.canWait)).map DPState.maxFin :=
                  List.mem_map.mpr ⟨st, hst_w, rfl⟩
                exact Nat.le_trans hkst (le_maxList hst_wmap)

mutual
theorem evalRoot_le_dp : ∀ (t : RTree) (s : Seed), Compatible t s → ValidRes (dp t) (evalRoot t s)
  | .node cs, .snode b ss, .mk hrel => by
    simp only [dp, evalRoot]
    exact combineDP_sound b (evalList_le_dpList cs ss hrel)

theorem evalList_le_dpList : ∀ (cs : List RTree) (ss : List Seed),
    RelList Compatible cs ss → RelList ValidRes (dp.dpList cs) (evalRoot.evalList cs ss)
  | [], [], .nil => .nil
  | c :: cs, s :: ss, .cons hc hcs =>
    .cons (evalRoot_le_dp c s hc) (evalList_le_dpList cs ss hcs)
end

/-! ### Constructive Achievability of DP States -/

def seedAll : RTree → Seed
  | .node cs => .snode true (seedAllList cs)
where
  seedAllList : List RTree → List Seed
    | [] => []
    | c :: cs => seedAll c :: seedAllList cs

mutual
theorem seedAll_compat : ∀ t : RTree, Compatible t (seedAll t)
  | .node cs => .mk (seedAllList_compat cs)

theorem seedAllList_compat : ∀ cs : List RTree, RelList Compatible cs (seedAll.seedAllList cs)
  | [] => .nil
  | c :: cs => .cons (seedAll_compat c) (seedAllList_compat cs)
end

mutual
theorem evalRoot_seedAll : ∀ t : RTree, evalRoot t (seedAll t) = .finite 0
  | .node cs => by
    simp only [seedAll, evalRoot, combineRoot]
    obtain ⟨ks, hks⟩ := evalList_seedAllList cs
    rw [hks]
    rfl

theorem evalList_seedAllList : ∀ cs : List RTree,
    ∃ ks, collectFinites (evalRoot.evalList cs (seedAll.seedAllList cs)) = some ks
  | [] => ⟨[], rfl⟩
  | c :: cs => by
    obtain ⟨ks, hks⟩ := evalList_seedAllList cs
    refine ⟨0 :: ks, ?_⟩
    simp [seedAll.seedAllList, evalRoot.evalList, evalRoot_seedAll c, collectFinites, hks]
end

def Achievable (t : RTree) : Prop :=
  (∃ s, Compatible t s ∧ evalRoot t s = .finite (maxFinite t)) ∧
  (canWait t = true → ∃ s, Compatible t s ∧ evalRoot t s = .wait)

theorem build_all_wait {cs : List RTree} (hach : ∀ c ∈ cs, Achievable c)
    (hw : ∀ c ∈ cs, canWait c = true) :
    ∃ ss, RelList Compatible cs ss ∧ collectFinites (evalRoot.evalList cs ss) = some [] := by
  induction cs with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons c rest ih =>
    obtain ⟨sc, hsc, hec⟩ := (hach c (List.mem_cons_self ..)).2 (hw c (List.mem_cons_self ..))
    obtain ⟨ss, hss, hess⟩ := ih (fun x hx => hach x (List.mem_cons_of_mem _ hx))
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    exact ⟨sc :: ss, .cons hsc hss, by simp [evalRoot.evalList, hec, collectFinites, hess]⟩

theorem build_nw_only {cs : List RTree} (hach : ∀ c ∈ cs, Achievable c) :
    ∃ ss, RelList Compatible cs ss ∧
      collectFinites (evalRoot.evalList cs ss) =
        some (((dp.dpList cs).filter (fun st => !st.canWait)).map DPState.maxFin) := by
  induction cs with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons c rest ih =>
    obtain ⟨ss, hss, hess⟩ := ih (fun x hx => hach x (List.mem_cons_of_mem _ hx))
    cases hcw : (dp c).canWait with
    | true =>
      obtain ⟨sc, hsc, hec⟩ := (hach c (List.mem_cons_self ..)).2 hcw
      refine ⟨sc :: ss, .cons hsc hss, ?_⟩
      simp [dp.dpList, evalRoot.evalList, hec, collectFinites, hcw, hess]
    | false =>
      obtain ⟨sc, hsc, hec⟩ := (hach c (List.mem_cons_self ..)).1
      refine ⟨sc :: ss, .cons hsc hss, ?_⟩
      simp [dp.dpList, evalRoot.evalList, hec, collectFinites, hcw, hess, maxFinite]

theorem build_all_wait_pick_one {cs : List RTree} (hach : ∀ c ∈ cs, Achievable c)
    (hw : ∀ c ∈ cs, canWait c = true) (c0 : RTree) (hc0 : c0 ∈ cs) :
    ∃ ss, RelList Compatible cs ss ∧
      collectFinites (evalRoot.evalList cs ss) = some [maxFinite c0] := by
  induction cs with
  | nil => cases hc0
  | cons c rest ih =>
    simp only [List.mem_cons] at hc0
    rcases hc0 with rfl | hc0
    · obtain ⟨sc, hsc, hec⟩ := (hach c0 (List.mem_cons_self ..)).1
      obtain ⟨ss, hss, hess⟩ := build_all_wait (fun x hx => hach x (List.mem_cons_of_mem _ hx))
        (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      exact ⟨sc :: ss, .cons hsc hss, by simp [evalRoot.evalList, hec, collectFinites, hess]⟩
    · obtain ⟨sc, hsc, hec⟩ := (hach c (List.mem_cons_self ..)).2 (hw c (List.mem_cons_self ..))
      obtain ⟨ss, hss, hess⟩ := ih (fun x hx => hach x (List.mem_cons_of_mem _ hx))
        (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hc0
      exact ⟨sc :: ss, .cons hsc hss, by simp [evalRoot.evalList, hec, collectFinites, hess]⟩

theorem build_all_wait_pick_two {cs : List RTree} (hach : ∀ c ∈ cs, Achievable c)
    (hw : ∀ c ∈ cs, canWait c = true) (hlen : 2 ≤ cs.length) (c0 : RTree) (hc0 : c0 ∈ cs) :
    ∃ ss a b, RelList Compatible cs ss ∧
      collectFinites (evalRoot.evalList cs ss) = some [a, b] ∧
      (a = maxFinite c0 ∨ b = maxFinite c0) ∧
      a ≤ maxList ((dp.dpList cs).map DPState.maxFin) ∧
      b ≤ maxList ((dp.dpList cs).map DPState.maxFin) := by
  induction cs with
  | nil => simp at hlen
  | cons c rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons c2 rest2 =>
      simp only [List.mem_cons] at hc0
      rcases hc0 with rfl | hc0
      · obtain ⟨sc, hsc, hec⟩ := (hach c0 (List.mem_cons_self ..)).1
        obtain ⟨ss, hss, hess⟩ := build_all_wait_pick_one
          (fun x hx => hach x (List.mem_cons_of_mem _ hx))
          (fun x hx => hw x (List.mem_cons_of_mem _ hx)) c2 (List.mem_cons_self ..)
        refine ⟨sc :: ss, maxFinite c0, maxFinite c2, .cons hsc hss,
          by simp [evalRoot.evalList, hec, collectFinites, hess], Or.inl rfl, ?_, ?_⟩
        · exact le_maxList (by simp [dp.dpList, maxFinite])
        · exact le_maxList (by simp [dp.dpList, maxFinite])
      · cases rest2 with
        | nil =>
          have hc0_eq : c0 = c2 := by
            rcases hc0 with rfl | hmem
            · rfl
            · cases hmem
          subst hc0_eq
          obtain ⟨sc, hsc, hec⟩ := (hach c (List.mem_cons_self ..)).1
          obtain ⟨sc2, hsc2, hec2⟩ := (hach c0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
          refine ⟨[sc, sc2], maxFinite c, maxFinite c0, .cons hsc (.cons hsc2 .nil),
            by simp [evalRoot.evalList, hec, hec2, collectFinites], Or.inr rfl, ?_, ?_⟩
          · exact le_maxList (by simp [dp.dpList, maxFinite])
          · exact le_maxList (by simp [dp.dpList, maxFinite])
        | cons c3 rest3 =>
          have hc0_in : c0 ∈ c2 :: c3 :: rest3 := by
            rcases hc0 with rfl | hmem
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ hmem
          obtain ⟨sc, hsc, hec⟩ := (hach c (List.mem_cons_self ..)).2 (hw c (List.mem_cons_self ..))
          obtain ⟨ss, a, b, hss, hess, hab, ha, hb⟩ := ih
            (fun x hx => hach x (List.mem_cons_of_mem _ hx))
            (fun x hx => hw x (List.mem_cons_of_mem _ hx))
            (by simp) hc0_in
          refine ⟨sc :: ss, a, b, .cons hsc hss,
            by simp [evalRoot.evalList, hec, collectFinites, hess], hab, ?_, ?_⟩
          · exact Nat.le_trans ha (Nat.le_max_right _ _)
          · exact Nat.le_trans hb (Nat.le_max_right _ _)

theorem build_one_nw_plus_one_w {cs : List RTree} (hach : ∀ c ∈ cs, Achievable c)
    (st0 : DPState) (hnw : (dp.dpList cs).filter (fun st => !st.canWait) = [st0])
    (cw0 : RTree) (hcw0_mem : cw0 ∈ cs) (hcw0 : canWait cw0 = true) :
    ∃ ss a b, RelList Compatible cs ss ∧
      collectFinites (evalRoot.evalList cs ss) = some [a, b] ∧
      ((a = st0.maxFin ∧ b = maxFinite cw0) ∨ (a = maxFinite cw0 ∧ b = st0.maxFin)) := by
  induction cs with
  | nil => simp [dp.dpList] at hnw
  | cons c rest ih =>
    simp only [List.mem_cons] at hcw0_mem
    cases hcw : (dp c).canWait with
    | false =>
      have hne : cw0 ≠ c := by
        intro heq; subst heq; unfold canWait at hcw0; rw [hcw] at hcw0; cases hcw0
      have hcw0_rest : cw0 ∈ rest := by
        rcases hcw0_mem with rfl | hr
        · exact absurd rfl hne
        · exact hr
      simp only [dp.dpList, List.filter, hcw, Bool.not_false] at hnw
      injection hnw with hst0 hrest_nw
      have hall_w : ∀ x ∈ rest, canWait x = true := by
        intro x hx
        cases hx_cw : (dp x).canWait with
        | true => exact hx_cw
        | false =>
          exfalso
          have hmem_dp : dp x ∈ dp.dpList rest := mem_dpList_iff.mpr ⟨x, hx, rfl⟩
          have hmem_f : dp x ∈ (dp.dpList rest).filter (fun st => !st.canWait) :=
            List.mem_filter.mpr ⟨hmem_dp, by simp [hx_cw]⟩
          rw [hrest_nw] at hmem_f
          cases hmem_f
      obtain ⟨sc, hsc, hec⟩ := (hach c (List.mem_cons_self ..)).1
      obtain ⟨ss, hss, hess⟩ := build_all_wait_pick_one
        (fun x hx => hach x (List.mem_cons_of_mem _ hx)) hall_w cw0 hcw0_rest
      refine ⟨sc :: ss, maxFinite c, maxFinite cw0, .cons hsc hss,
        by simp [evalRoot.evalList, hec, collectFinites, hess], Or.inl ⟨by simp [maxFinite, hst0], rfl⟩⟩
    | true =>
      simp only [dp.dpList, List.filter, hcw, Bool.not_true] at hnw
      rcases hcw0_mem with rfl | hcw0_rest
      · obtain ⟨sc, hsc, hec⟩ := (hach cw0 (List.mem_cons_self ..)).1
        obtain ⟨ss, hss, hess⟩ := build_nw_only (fun x hx => hach x (List.mem_cons_of_mem _ hx))
        rw [hnw] at hess
        refine ⟨sc :: ss, maxFinite cw0, st0.maxFin, .cons hsc hss,
          by simp [evalRoot.evalList, hec, collectFinites, hess], Or.inr ⟨rfl, rfl⟩⟩
      · obtain ⟨sc, hsc, hec⟩ := (hach c (List.mem_cons_self ..)).2 hcw
        obtain ⟨ss, a, b, hss, hess, hab⟩ := ih
          (fun x hx => hach x (List.mem_cons_of_mem _ hx)) hnw hcw0_rest
        exact ⟨sc :: ss, a, b, .cons hsc hss, by simp [evalRoot.evalList, hec, collectFinites, hess], hab⟩

theorem dp_achievable : ∀ t : RTree, Achievable t
  | .node cs => by
    have hach : ∀ c ∈ cs, Achievable c := aux cs
    constructor
    · by_cases hlen1 : (dp.dpList cs).length ≤ 1
      · refine ⟨seedAll (.node cs), seedAll_compat (.node cs), ?_⟩
        rw [evalRoot_seedAll]
        simp only [maxFinite, dp, combineDP, hlen1, ite_true]
      · by_cases hnw2 : 2 ≤ ((dp.dpList cs).filter (fun st => !st.canWait)).length
        · obtain ⟨ss, hss, hess⟩ := build_nw_only hach
          refine ⟨.snode false ss, .mk hss, ?_⟩
          simp only [evalRoot, combineRoot, hess, Bool.false_eq_true, ite_false]
          have hmaplen : 2 ≤ (((dp.dpList cs).filter (fun st => !st.canWait)).map DPState.maxFin).length := by
            simp [hnw2]
          cases hks : ((dp.dpList cs).filter (fun st => !st.canWait)).map DPState.maxFin with
          | nil => rw [hks] at hmaplen; simp at hmaplen
          | cons a rest =>
            cases rest with
            | nil => rw [hks] at hmaplen; simp at hmaplen
            | cons b bs =>
              simp only [maxFinite, dp, combineDP, hlen1, hnw2, ite_false, ite_true, hks]
        · by_cases hnw1 : (((dp.dpList cs).filter (fun st => !st.canWait)).length == 1) = true
          · have hnw1' : ((dp.dpList cs).filter (fun st => !st.canWait)).length = 1 := by simpa using hnw1
            cases hnw_eq : (dp.dpList cs).filter (fun st => !st.canWait) with
            | nil => rw [hnw_eq] at hnw1'; simp at hnw1'
            | cons st0 nw_rest =>
              cases nw_rest with
              | cons _ _ => rw [hnw_eq] at hnw1'; simp at hnw1'
              | nil =>
                have hw_ne : (dp.dpList cs).filter (fun st => st.canWait) ≠ [] := by
                  intro hw_empty
                  have hsum := filter_partition_length (dp.dpList cs)
                  rw [hnw_eq, hw_empty] at hsum
                  simp at hsum
                  omega
                have hwmap_ne : ((dp.dpList cs).filter (fun st => st.canWait)).map DPState.maxFin ≠ [] := by
                  intro h; apply hw_ne
                  cases hw_c : (dp.dpList cs).filter (fun st => st.canWait) with
                  | nil => rfl
                  | cons _ _ => rw [hw_c] at h; cases h
                obtain ⟨mw, hmw_mem, hmw_eq⟩ := exists_mem_eq_maxList hwmap_ne
                obtain ⟨stw, hstw_w, hstw_mf⟩ := List.mem_map.mp hmw_mem
                obtain ⟨hstw_st, hstw_cw⟩ := List.mem_filter.mp hstw_w
                obtain ⟨cw0, hcw0_mem, hcw0_dp⟩ := mem_dpList_iff.mp hstw_st
                have hcw0 : canWait cw0 = true := by unfold canWait; rw [hcw0_dp]; exact hstw_cw
                obtain ⟨ss, a, b, hss, hess, hab⟩ := build_one_nw_plus_one_w hach st0 hnw_eq cw0 hcw0_mem hcw0
                refine ⟨.snode false ss, .mk hss, ?_⟩
                simp only [evalRoot, combineRoot, hess, Bool.false_eq_true, ite_false, secondMin_two]
                simp only [maxFinite, dp, combineDP, hlen1, ite_false, hnw_eq]
                have hmf_cw0 : maxFinite cw0 = maxList (((dp.dpList cs).filter (fun st => st.canWait)).map DPState.maxFin) := by
                  unfold maxFinite; rw [hcw0_dp, hstw_mf, hmw_eq]
                rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simp [hmf_cw0]
                · simp [hmf_cw0, Nat.max_def]; split <;> split <;> omega
          · have hnw0 : ((dp.dpList cs).filter (fun st => !st.canWait)).length = 0 := by
              have hne : ((dp.dpList cs).filter (fun st => !st.canWait)).length ≠ 1 := by
                intro h; apply hnw1; simp [h]
              omega
            have hall_w : ∀ c ∈ cs, canWait c = true := by
              intro c hc
              cases hcw : (dp c).canWait with
              | true => exact hcw
              | false =>
                exfalso
                have hmem : dp c ∈ (dp.dpList cs).filter (fun st => !st.canWait) :=
                  List.mem_filter.mpr ⟨mem_dpList_iff.mpr ⟨c, hc, rfl⟩, by simp [hcw]⟩
                have hpos : 0 < ((dp.dpList cs).filter (fun st => !st.canWait)).length :=
                  List.length_pos_of_mem hmem
                omega
            have hw_eq : (dp.dpList cs).filter (fun st => st.canWait) = dp.dpList cs := by
              have hpred : ∀ st ∈ dp.dpList cs, st.canWait = true := by
                intro st hst
                obtain ⟨c, hc, rfl⟩ := mem_dpList_iff.mp hst
                exact hall_w c hc
              have : ∀ xs : List DPState, (∀ st ∈ xs, st.canWait = true) →
                  xs.filter (fun st => st.canWait) = xs := by
                intro xs hxs
                induction xs with
                | nil => rfl
                | cons st sts ih =>
                  simp [List.filter, hxs st (List.mem_cons_self ..),
                    ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))]
              exact this (dp.dpList cs) hpred
            have hcs_len : 2 ≤ cs.length := by rw [← dpList_length]; omega
            have hst_ne : (dp.dpList cs).map DPState.maxFin ≠ [] := by
              intro h
              cases hdp : dp.dpList cs with
              | nil => rw [hdp] at hlen1; simp at hlen1
              | cons _ _ => rw [hdp] at h; cases h
            obtain ⟨mw, hmw_mem, hmw_eq⟩ := exists_mem_eq_maxList hst_ne
            obtain ⟨stw, hstw_st, hstw_mf⟩ := List.mem_map.mp hmw_mem
            obtain ⟨cw0, hcw0_mem, hcw0_dp⟩ := mem_dpList_iff.mp hstw_st
            obtain ⟨ss, a, b, hss, hess, hab, ha, hb⟩ := build_all_wait_pick_two hach hall_w hcs_len cw0 hcw0_mem
            refine ⟨.snode false ss, .mk hss, ?_⟩
            simp only [evalRoot, combineRoot, hess, Bool.false_eq_true, ite_false, secondMin_two]
            simp only [maxFinite, dp, combineDP, hlen1, hnw2, hnw1, ite_false, hw_eq]
            have hmf_cw0 : maxFinite cw0 = maxList ((dp.dpList cs).map DPState.maxFin) := by
              unfold maxFinite; rw [hcw0_dp, hstw_mf, hmw_eq]
            rcases hab with rfl | rfl
            · simp [hmf_cw0, Nat.max_def]; omega
            · simp [hmf_cw0, Nat.max_def]; omega
    · intro hcw_root
      simp only [canWait, dp, combineDP, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, decide_eq_true_eq] at hcw_root
      obtain ⟨hst_ne, hnw_le1⟩ := hcw_root
      by_cases hnw0 : ((dp.dpList cs).filter (fun st => !st.canWait)).length = 0
      · have hall_w : ∀ c ∈ cs, canWait c = true := by
          intro c hc
          cases hcw : (dp c).canWait with
          | true => exact hcw
          | false =>
            exfalso
            have hmem : dp c ∈ (dp.dpList cs).filter (fun st => !st.canWait) :=
              List.mem_filter.mpr ⟨mem_dpList_iff.mpr ⟨c, hc, rfl⟩, by simp [hcw]⟩
            have hpos : 0 < ((dp.dpList cs).filter (fun st => !st.canWait)).length :=
              List.length_pos_of_mem hmem
            omega
        cases hcs : cs with
        | nil => rw [hcs] at hst_ne; exact absurd rfl hst_ne
        | cons c0 rest =>
          rw [hcs] at hach hall_w
          obtain ⟨ss, hss, hess⟩ := build_all_wait_pick_one hach hall_w c0 (List.mem_cons_self ..)
          refine ⟨.snode false ss, .mk hss, ?_⟩
          simp [evalRoot, combineRoot, hess]
      · have hnw1 : ((dp.dpList cs).filter (fun st => !st.canWait)).length = 1 := by omega
        obtain ⟨ss, hss, hess⟩ := build_nw_only hach
        have hmaplen : (((dp.dpList cs).filter (fun st => !st.canWait)).map DPState.maxFin).length = 1 := by
          simp [hnw1]
        cases hks : ((dp.dpList cs).filter (fun st => !st.canWait)).map DPState.maxFin with
        | nil => rw [hks] at hmaplen; simp at hmaplen
        | cons k0 rest =>
          cases rest with
          | cons _ _ => rw [hks] at hmaplen; simp at hmaplen
          | nil =>
            rw [hks] at hess
            refine ⟨.snode false ss, .mk hss, ?_⟩
            simp [evalRoot, combineRoot, hess]
where
  aux : ∀ cs : List RTree, ∀ c ∈ cs, Achievable c
    | [], _, hc => by cases hc
    | c :: rest, x, hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact dp_achievable x
      · exact aux rest x hx

/-! ## 6. Main Theorem 1: Universal Equivalence of O(n) DP and Exhaustive Brute Force -/

theorem dp_eq_bruteforce_all_trees (t : RTree) : maxFinite t = bruteForceUpper t := by
  apply Nat.le_antisymm
  · obtain ⟨s, hs_compat, hs_eval⟩ := (dp_achievable t).1
    unfold bruteForceUpper
    apply le_maxList
    simp only [List.mem_map]
    exact ⟨s, (mem_allSeeds_iff t s).mpr hs_compat, by simp [hs_eval, percTime]⟩
  · unfold bruteForceUpper
    apply maxList_le
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have hv := evalRoot_le_dp t s ((mem_allSeeds_iff t s).mp hs)
    cases he : evalRoot t s with
    | stuck => exact Nat.zero_le _
    | wait => exact Nat.zero_le _
    | finite k =>
      rw [he] at hv
      exact hv

theorem dp_eq_bruteforce_internal (t : RTree) : maxFinite t = bruteForceInternal t := by
  rw [bruteForceInternal_eq_bruteForceUpper, dp_eq_bruteforce_all_trees]

theorem dp_eq_bruteforce_ge13 (n : Nat) (_hn : 13 ≤ n) (t : RTree) (_ht : t.size = n) :
    maxFinite t = bruteForceInternal t ∧ maxFinite t = bruteForceUpper t :=
  ⟨dp_eq_bruteforce_internal t, dp_eq_bruteforce_all_trees t⟩

/-! ## 7. Main Theorem 2 (NEW): Universal Internal-Vertex Upper Bound -/

theorem maxFinite_le_internalCount : ∀ t : RTree, maxFinite t ≤ t.internalCount
  | .node [] => Nat.le_refl 0
  | .node (c :: cs) => by
    have hchild : ∀ x ∈ (c :: cs), maxFinite x ≤ x.internalCount := aux (c :: cs)
    have hsum : ∀ x ∈ (c :: cs), x.internalCount ≤ RTree.internalCount.internalList (c :: cs) :=
      le_internalList (c :: cs)
    have hbound : ∀ st ∈ dp.dpList (c :: cs), st.maxFin ≤ RTree.internalCount.internalList (c :: cs) := by
      intro st hst
      obtain ⟨x, hx, rfl⟩ := mem_dpList_iff.mp hst
      exact Nat.le_trans (hchild x hx) (hsum x hx)
    simp only [RTree.internalCount, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    simp only [maxFinite, dp, combineDP]
    split
    · exact Nat.zero_le _
    · split
      · apply Nat.add_le_add_left
        apply secondMin_le_of_all_le
        intro k hk
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hk
        exact hbound st (List.mem_filter.mp hst).1
      · split
        · split
          · rename_i st0 hnw_eq
            apply Nat.add_le_add_left
            apply Nat.max_le.mpr
            constructor
            · have hmem : st0 ∈ (dp.dpList (c :: cs)).filter (fun st => !st.canWait) := by
                rw [hnw_eq]; exact List.mem_cons_self ..
              exact hbound st0 (List.mem_filter.mp hmem).1
            · apply maxList_le
              intro k hk
              obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hk
              exact hbound st (List.mem_filter.mp hst).1
          · exact Nat.zero_le _
        · apply Nat.add_le_add_left
          apply maxList_le
          intro k hk
          obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hk
          exact hbound st (List.mem_filter.mp hst).1
where
  aux : ∀ cs : List RTree, ∀ x ∈ cs, maxFinite x ≤ x.internalCount
    | [], _, hx => by cases hx
    | c :: rest, x, hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact maxFinite_le_internalCount x
      · exact aux rest x hx
  le_internalList : ∀ cs : List RTree, ∀ x ∈ cs, x.internalCount ≤ RTree.internalCount.internalList cs
    | [], _, hx => by cases hx
    | c :: rest, x, hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [RTree.internalCount.internalList]
      · have h := le_internalList rest x hx
        simp only [RTree.internalCount.internalList]
        omega

theorem bruteforce_le_internalCount (t : RTree) : bruteForceUpper t ≤ t.internalCount := by
  rw [← dp_eq_bruteforce_all_trees]
  exact maxFinite_le_internalCount t

/-! ## 8. Main Theorem 3 (NEW): Universal Seed-Subset Monotonicity -/

inductive SeedLe : Seed → Seed → Prop where
  | mk {b1 b2 ss1 ss2} :
      (b1 = true → b2 = true) → RelList SeedLe ss1 ss2 →
      SeedLe (.snode b1 ss1) (.snode b2 ss2)

def PercLe : PercRes → PercRes → Prop
  | .stuck, _ => True
  | .wait, .stuck => False
  | .wait, .wait => True
  | .wait, .finite _ => True
  | .finite _, .stuck => False
  | .finite _, .wait => False
  | .finite k1, .finite k2 => k2 ≤ k1

theorem collectFinites_mono {rs1 rs2 : List PercRes} (hrs : RelList PercLe rs1 rs2) :
    ∀ ks1, collectFinites rs1 = some ks1 →
      ∃ ks2, collectFinites rs2 = some ks2 ∧
        ks1.length ≤ ks2.length ∧ ∀ t, countLe t ks1 ≤ countLe t ks2 := by
  induction hrs with
  | nil =>
    intro ks1 hc1
    simp [collectFinites] at hc1
    subst hc1
    exact ⟨[], rfl, Nat.le_refl 0, fun _ => Nat.le_refl 0⟩
  | cons hr hrest ih =>
    rename_i r1 r2 rs1' rs2'
    intro ks1 hc1
    cases r1 with
    | stuck => simp [collectFinites] at hc1
    | wait =>
      simp only [collectFinites] at hc1
      obtain ⟨ks2', hc2', hlen', hcnt'⟩ := ih ks1 hc1
      cases r2 with
      | stuck => cases hr
      | wait => exact ⟨ks2', by simp [collectFinites, hc2'], hlen', hcnt'⟩
      | finite k2 =>
        refine ⟨k2 :: ks2', by simp [collectFinites, hc2'], by simp; omega, fun t => ?_⟩
        simp only [countLe]; have := hcnt' t; omega
    | finite k1 =>
      simp only [collectFinites] at hc1
      cases hc1' : collectFinites rs1' with
      | none => rw [hc1'] at hc1; cases hc1
      | some ks1' =>
        rw [hc1'] at hc1
        injection hc1 with hks1
        subst hks1
        obtain ⟨ks2', hc2', hlen', hcnt'⟩ := ih ks1' hc1'
        cases r2 with
        | stuck => cases hr
        | wait => cases hr
        | finite k2 =>
          have hk21 : k2 ≤ k1 := hr
          refine ⟨k2 :: ks2', by simp [collectFinites, hc2'], by simp; omega, fun t => ?_⟩
          simp only [countLe]
          have hstep : (if k1 ≤ t then 1 else 0) ≤ (if k2 ≤ t then 1 else 0) := by
            by_cases hle : k1 ≤ t
            · have hk2t : k2 ≤ t := Nat.le_trans hk21 hle
              simp [hle, hk2t]
            · simp [hle]
          exact Nat.add_le_add hstep (hcnt' t)

theorem combineRoot_mono {b1 b2 : Bool} {rs1 rs2 : List PercRes}
    (hb : b1 = true → b2 = true) (hrs : RelList PercLe rs1 rs2) :
    PercLe (combineRoot b1 rs1) (combineRoot b2 rs2) := by
  unfold combineRoot
  cases hc1 : collectFinites rs1 with
  | none => trivial
  | some ks1 =>
    obtain ⟨ks2, hc2, hlen, hcnt⟩ := collectFinites_mono hrs ks1 hc1
    rw [hc2]
    cases b1 with
    | true =>
      rw [hb rfl]
      exact Nat.le_refl 0
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases b2 with
      | true =>
        cases ks1 with
        | nil => trivial
        | cons _ rest =>
          cases rest with
          | nil => trivial
          | cons _ _ => exact Nat.zero_le _
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases ks1 with
        | nil => trivial
        | cons a1 rest1 =>
          cases rest1 with
          | nil =>
            cases ks2 with
            | nil => simp at hlen
            | cons _ rest2 =>
              cases rest2 with
              | nil => trivial
              | cons _ _ => trivial
          | cons b1' rest1' =>
            cases ks2 with
            | nil => simp at hlen
            | cons a2 rest2 =>
              cases rest2 with
              | nil => simp at hlen
              | cons b2' rest2' =>
                apply Nat.add_le_add_left
                exact secondMin_le_of_countLe (by simp) (by simp) hcnt

mutual
theorem evalRoot_mono : ∀ (t : RTree) (s1 s2 : Seed),
    Compatible t s1 → SeedLe s1 s2 → PercLe (evalRoot t s1) (evalRoot t s2)
  | .node cs, .snode b1 ss1, .snode b2 ss2, .mk hcompat, .mk hb hss => by
    simp only [evalRoot]
    exact combineRoot_mono hb (evalList_mono cs ss1 ss2 hcompat hss)

theorem evalList_mono : ∀ (cs : List RTree) (ss1 ss2 : List Seed),
    RelList Compatible cs ss1 → RelList SeedLe ss1 ss2 →
    RelList PercLe (evalRoot.evalList cs ss1) (evalRoot.evalList cs ss2)
  | [], [], [], .nil, .nil => .nil
  | c :: cs, s1 :: ss1, s2 :: ss2, .cons hc hcs, .cons hs hss =>
    .cons (evalRoot_mono c s1 s2 hc hs) (evalList_mono cs ss1 ss2 hcs hss)
end

/-! ## 9. Main Theorem 4: Universal Extremal Upper Bound & Sharpness for All n >= 3 -/

theorem max_child_size_bound {cs : List RTree} (h2 : 2 ≤ cs.length)
    (hchild : ∀ c ∈ cs, 2 * maxFinite c + 1 ≤ c.size) :
    ∀ c ∈ cs, 2 * maxFinite c + 2 ≤ RTree.size.sizeList cs := by
  induction cs with
  | nil => simp at h2
  | cons a rest ih =>
    cases rest with
    | nil => simp at h2
    | cons b rest2 =>
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc2
      · have ha := hchild c (List.mem_cons_self ..)
        have hb := b.size_pos
        simp only [RTree.size.sizeList]; omega
      · have hb := hchild c (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have ha := a.size_pos
        simp only [RTree.size.sizeList]; omega
      · have hrest : 2 ≤ (b :: rest2).length := by
          cases rest2 with
          | nil => cases hc2
          | cons _ _ => simp
        have hrec := ih hrest (fun x hx => hchild x (List.mem_cons_of_mem _ hx)) c (List.mem_cons_of_mem _ hc2)
        have ha := a.size_pos
        have hstep : RTree.size.sizeList (a :: b :: rest2) = a.size + RTree.size.sizeList (b :: rest2) := rfl
        omega

theorem sizeList_ge_two {cs : List RTree} (h2 : 2 ≤ cs.length) : 2 ≤ RTree.size.sizeList cs := by
  cases cs with
  | nil => simp at h2
  | cons a rest =>
    cases rest with
    | nil => simp at h2
    | cons b _ =>
      have ha := a.size_pos; have hb := b.size_pos
      simp [RTree.size.sizeList]; omega

theorem maxFinite_le_half_size : ∀ t : RTree, 2 * maxFinite t + 1 ≤ t.size
  | .node cs => by
    have hchild : ∀ c ∈ cs, 2 * maxFinite c + 1 ≤ c.size := aux cs
    simp only [maxFinite, dp, combineDP, RTree.size]
    split
    · omega
    · rename_i hnot1
      have hcs2 : 2 ≤ cs.length := by rw [← dpList_length]; omega
      have hsz2 : 2 ≤ RTree.size.sizeList cs := sizeList_ge_two hcs2
      have hbound : ∀ st ∈ dp.dpList cs, 2 * st.maxFin + 2 ≤ RTree.size.sizeList cs := by
        intro st hst
        obtain ⟨c, hc, rfl⟩ := mem_dpList_iff.mp hst
        exact max_child_size_bound hcs2 hchild c hc
      split
      · have hsm : secondMin (((dp.dpList cs).filter (fun st => !st.canWait)).map DPState.maxFin) ≤
            (RTree.size.sizeList cs - 2) / 2 := by
          apply secondMin_le_of_all_le
          intro k hk
          obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hk
          have hb := hbound st (List.mem_filter.mp hst).1
          omega
        omega
      · split
        · split
          · rename_i st0 hnw_eq
            have hst0_b : 2 * st0.maxFin + 2 ≤ RTree.size.sizeList cs := by
              have hmem : st0 ∈ (dp.dpList cs).filter (fun st => !st.canWait) := by
                rw [hnw_eq]; exact List.mem_cons_self ..
              exact hbound st0 (List.mem_filter.mp hmem).1
            have hw_b : maxList (((dp.dpList cs).filter (fun st => st.canWait)).map DPState.maxFin) ≤
                (RTree.size.sizeList cs - 2) / 2 := by
              apply maxList_le
              intro k hk
              obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hk
              have hb := hbound st (List.mem_filter.mp hst).1
              omega
            have hmax_b : Nat.max st0.maxFin
                (maxList (((dp.dpList cs).filter (fun st => st.canWait)).map DPState.maxFin)) ≤
                (RTree.size.sizeList cs - 2) / 2 :=
              Nat.max_le.mpr ⟨by omega, hw_b⟩
            omega
          · omega
        · have hw_b : maxList (((dp.dpList cs).filter (fun st => st.canWait)).map DPState.maxFin) ≤
              (RTree.size.sizeList cs - 2) / 2 := by
            apply maxList_le
            intro k hk
            obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hk
            have hb := hbound st (List.mem_filter.mp hst).1
            omega
          omega
where
  aux : ∀ cs : List RTree, ∀ c ∈ cs, 2 * maxFinite c + 1 ≤ c.size
    | [], _, hc => by cases hc
    | c :: rest, x, hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact maxFinite_le_half_size x
      · exact aux rest x hx

theorem bruteforce_le_half_size (t : RTree) : bruteForceUpper t ≤ (t.size - 1) / 2 := by
  rw [← dp_eq_bruteforce_all_trees]
  have h := maxFinite_le_half_size t
  omega

/-- Extremal odd centipede tree on `2 * k + 3` vertices achieving `M = k + 1`. -/
def centipedeOdd : Nat → RTree
  | 0 => .node [.node [], .node []]
  | k + 1 => .node [.node [], centipedeOdd k]

theorem centipedeOdd_size (k : Nat) : (centipedeOdd k).size = 2 * k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [centipedeOdd, RTree.size, RTree.size.sizeList, ih]
    omega

theorem centipedeOdd_dp (k : Nat) : dp (centipedeOdd k) = { canWait := false, maxFin := k + 1 } := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [centipedeOdd, dp, dp.dpList, ih]
    have hleaf : combineDP [] = { canWait := false, maxFin := 0 } := rfl
    rw [hleaf]
    simp [combineDP, secondMin_two]
    omega

/-- Extremal even tree on `2 * k + 4` vertices achieving `M = k + 1`. -/
def centipedeEven : Nat → RTree
  | 0 => .node [.node [], .node [.node []]]
  | k + 1 => .node [.node [.node []], centipedeOdd k]

theorem centipedeEven_size (k : Nat) : (centipedeEven k).size = 2 * k + 4 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [centipedeEven, RTree.size, RTree.size.sizeList, centipedeOdd_size]
    omega

theorem centipedeEven_dp (k : Nat) : maxFinite (centipedeEven k) = k + 1 := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [maxFinite, centipedeEven, dp, dp.dpList, centipedeOdd_dp]
    have hp2 : combineDP [combineDP []] = { canWait := true, maxFin := 0 } := rfl
    rw [hp2]
    simp [combineDP, maxList]
    omega

theorem extremal_sharpness_all_n (n : Nat) (hn : 3 ≤ n) :
    ∃ t : RTree, t.size = n ∧ bruteForceUpper t = (n - 1) / 2 ∧ bruteForceInternal t = (n - 1) / 2 := by
  by_cases hodd : n % 2 = 1
  · refine ⟨centipedeOdd ((n - 3) / 2), ?_, ?_, ?_⟩
    · rw [centipedeOdd_size]; omega
    · rw [← dp_eq_bruteforce_all_trees, maxFinite, centipedeOdd_dp]; simp only; omega
    · rw [← dp_eq_bruteforce_internal, maxFinite, centipedeOdd_dp]; simp only; omega
  · have h4 : 4 ≤ n := by omega
    refine ⟨centipedeEven ((n - 4) / 2), ?_, ?_, ?_⟩
    · rw [centipedeEven_size]; omega
    · rw [← dp_eq_bruteforce_all_trees, centipedeEven_dp]; omega
    · rw [← dp_eq_bruteforce_internal, centipedeEven_dp]; omega

theorem extremal_sharpness_ge13 (n : Nat) (hn : 13 ≤ n) :
    ∃ t : RTree, t.size = n ∧ bruteForceUpper t = (n - 1) / 2 ∧ bruteForceInternal t = (n - 1) / 2 :=
  extremal_sharpness_all_n n (by omega)

end BootstrapPercolationLake

#print axioms BootstrapPercolationLake.dp_eq_bruteforce_all_trees
#print axioms BootstrapPercolationLake.dp_eq_bruteforce_internal
#print axioms BootstrapPercolationLake.dp_eq_bruteforce_ge13
#print axioms BootstrapPercolationLake.bruteforce_le_internalCount
#print axioms BootstrapPercolationLake.evalRoot_mono
#print axioms BootstrapPercolationLake.bruteforce_le_half_size
#print axioms BootstrapPercolationLake.extremal_sharpness_all_n
#print axioms BootstrapPercolationLake.extremal_sharpness_ge13
