/-!
# Erdos #872 Primitive-Set Saturation Game: Abstract Minimax Model & Exact Reductions

## What this file PROVES (zero sorry, pure Lean 4 Init / no Mathlib):
1. **Abstract Finite Saturation Game Model (`ConflictGraph`, `step`, `gameVal`)**:
   A general finite saturation (independent-set) game over `Nat` vertices with a
   decidable, reflexive, symmetric conflict relation (`conflict`). Prolonger (`true`)
   maximizes total moves played until saturation; Shortener (`false`) minimizes.
2. **Universal Termination & Bounds (for ALL finite graphs `G` and ALL vertex lists `A`)**:
   - `step_length_lt`: Picking any `u ∈ A` strictly decreases `A.length`.
   - `gameVal_nil`: Empty state has value `0`.
   - `gameVal_pos_of_nonempty`: Any non-empty state has value `≥ 1`.
   - `gameVal_le_length`: `gameVal G A p ≤ A.length`.
3. **Universal Clique Component Theorem (`gameVal_clique`)**:
   If `A` is non-empty and pairwise conflicting (a clique), `gameVal G A p = 1`
   for both players.
4. **Universal True-Twin Reduction Theorem (`step_eq_of_trueTwin`, `listMax_eq_of_mem_iff`, `listMin_eq_of_mem_iff`)**:
   If `u, v` have identical closed neighborhoods inside `A`, then `step G A u = step G A v`.
   Consequently, deduplicating moves with identical successor states preserves both
   `listMax` and `listMin` exactly.
5. **Universal Isolated-Pair (+2) Pairing Strategy Theorem (`gameVal_isolated_pair`)**:
   For ANY conflict graph `G`, ANY remaining vertex list `A`, and ANY two vertices
   `u, v` that conflict with neither each other nor any vertex in `A`:
     `gameVal G (u :: v :: A) p = gameVal G A p + 2`
   for both Prolonger (`p = true`) and Shortener (`p = false`).
6. **Structural Evaluator Equivalence (`gameVal_eq_fuel`)**:
   Proves that the well-founded minimax function `gameVal G A p` equals the
   structurally recursive fuel-bounded evaluator `gameValFuel fuel G A p` whenever
   `A.length ≤ fuel`, enabling kernel-checked exact evaluation on concrete graphs.
7. **General-Graph Counterexample to `L(G) ≥ S(G)` (`c6_L_lt_S`, `not_forall_S_le_L`)**:
   On the 6-cycle `C_6`, `L(C_6) = 2 < 3 = S(C_6)`.
8. **Erdos #872 Divisibility Graph Instantiation (`erdos872Graph`)**:
   Proves reflexivity and symmetry of the Erdos #872 divisibility conflict relation
   on `{2, ..., n}` and verifies exact values for `n = 1..9` (`L(9) = 5, S(9) = 4`).

## What this file DOES NOT prove:
- It does NOT prove the open asymptotic conjecture of Erdos #872 (`L(n)` / `S(n)`
  asymptotic growth rates as `n → ∞`).
- It does NOT formally verify inside Lean the large-`n` Python computations (`n = 10..35`),
  which are independently computed and cross-checked in `tools/verify_erdos872_minimax.py`.
-/

namespace Erdos872Minimax

/-- A conflict relation on `Nat` vertices that is reflexive and symmetric. -/
structure ConflictGraph where
  conflict : Nat → Nat → Bool
  refl : ∀ x, conflict x x = true
  symm : ∀ x y, conflict x y = conflict y x

/-- Remove `u` and all vertices conflicting with `u` from the remaining list `A`. -/
def step (G : ConflictGraph) (A : List Nat) (u : Nat) : List Nat :=
  A.filter (fun x => !G.conflict u x)

theorem mem_of_mem_step {G : ConflictGraph} {A : List Nat} {u x : Nat}
    (hx : x ∈ step G A u) : x ∈ A := by
  unfold step at hx
  exact (List.mem_filter.mp hx).1

theorem length_filter_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    simp only [List.filter_cons]
    cases p h
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
    · simp only [↓reduceIte, List.length_cons]; omega

theorem length_filter_lt_of_mem_false {α : Type} (p : α → Bool) (l : List α) (u : α)
    (hmem : u ∈ l) (hfalse : p u = false) :
    (l.filter p).length < l.length := by
  induction l with
  | nil => cases hmem
  | cons h t ih =>
    simp only [List.filter_cons]
    cases hmem with
    | head =>
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := length_filter_le p t
      omega
    | tail _ hmem' =>
      have hlt := ih hmem'
      cases p h
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · simp only [↓reduceIte, List.length_cons]; omega

/-- Every legal move strictly reduces the number of remaining vertices. -/
theorem step_length_lt (G : ConflictGraph) (A : List Nat) (u : Nat) (hmem : u ∈ A) :
    (step G A u).length < A.length := by
  unfold step
  apply length_filter_lt_of_mem_false _ A u hmem
  rw [G.refl u]
  rfl

/-- Maximum of a non-empty list of natural numbers (0 on empty list). -/
def listMax : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => max x (listMax (y :: rest))

/-- Minimum of a non-empty list of natural numbers (0 on empty list). -/
def listMin : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: y :: rest => min x (listMin (y :: rest))

theorem le_listMax_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    cases t with
    | nil =>
      cases h with
      | head => exact Nat.le_refl _
      | tail _ h' => cases h'
    | cons b rest =>
      simp only [listMax]
      cases h with
      | head => exact Nat.le_max_left _ _
      | tail _ h' => exact Nat.le_trans (ih h') (Nat.le_max_right _ _)

theorem listMax_le_of_forall {l : List Nat} {bound : Nat}
    (hne : l ≠ []) (hall : ∀ x ∈ l, x ≤ bound) : listMax l ≤ bound := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact hall a (List.Mem.head _)
    | cons b rest =>
      simp only [listMax]
      have ha : a ≤ bound := hall a (List.Mem.head _)
      have ht : listMax (b :: rest) ≤ bound :=
        ih (by simp) (fun x hx => hall x (List.Mem.tail _ hx))
      omega

theorem listMax_mem {l : List Nat} (hne : l ≠ []) : listMax l ∈ l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact List.Mem.head _
    | cons b rest =>
      simp only [listMax]
      have hmem := ih (by simp)
      by_cases hle : a ≤ listMax (b :: rest)
      · have hmax : max a (listMax (b :: rest)) = listMax (b :: rest) := Nat.max_eq_right hle
        rw [hmax]
        exact List.Mem.tail _ hmem
      · have hmax : max a (listMax (b :: rest)) = a := Nat.max_eq_left (by omega)
        rw [hmax]
        exact List.Mem.head _

theorem listMin_le_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : listMin l ≤ x := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    cases t with
    | nil =>
      cases h with
      | head => exact Nat.le_refl _
      | tail _ h' => cases h'
    | cons b rest =>
      simp only [listMin]
      cases h with
      | head => exact Nat.min_le_left _ _
      | tail _ h' => exact Nat.le_trans (Nat.min_le_right _ _) (ih h')

theorem le_listMin_of_forall {l : List Nat} {bound : Nat}
    (hne : l ≠ []) (hall : ∀ x ∈ l, bound ≤ x) : bound ≤ listMin l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact hall a (List.Mem.head _)
    | cons b rest =>
      simp only [listMin]
      have ha : bound ≤ a := hall a (List.Mem.head _)
      have ht : bound ≤ listMin (b :: rest) :=
        ih (by simp) (fun x hx => hall x (List.Mem.tail _ hx))
      omega

theorem listMin_mem {l : List Nat} (hne : l ≠ []) : listMin l ∈ l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact List.Mem.head _
    | cons b rest =>
      simp only [listMin]
      have hmem := ih (by simp)
      by_cases hle : a ≤ listMin (b :: rest)
      · have hmin : min a (listMin (b :: rest)) = a := Nat.min_eq_left hle
        rw [hmin]
        exact List.Mem.head _
      · have hmin : min a (listMin (b :: rest)) = listMin (b :: rest) := Nat.min_eq_right (by omega)
        rw [hmin]
        exact List.Mem.tail _ hmem

/-- `listMax` depends only on membership (supports duplicate/twin deduplication). -/
theorem listMax_eq_of_mem_iff {l₁ l₂ : List Nat} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    listMax l₁ = listMax l₂ := by
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exfalso; exact absurd ((h b).mpr (List.Mem.head _)) (by simp)
  | cons a t₁ =>
    have hne₁ : a :: t₁ ≠ [] := by simp
    have hne₂ : l₂ ≠ [] := by
      intro hnil
      rw [hnil] at h
      exact absurd ((h a).mp (List.Mem.head _)) (by simp)
    apply Nat.le_antisymm
    · apply listMax_le_of_forall hne₁
      intro x hx
      exact le_listMax_of_mem ((h x).mp hx)
    · apply listMax_le_of_forall hne₂
      intro x hx
      exact le_listMax_of_mem ((h x).mpr hx)

/-- `listMin` depends only on membership (supports duplicate/twin deduplication). -/
theorem listMin_eq_of_mem_iff {l₁ l₂ : List Nat} (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    listMin l₁ = listMin l₂ := by
  cases l₁ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exfalso; exact absurd ((h b).mpr (List.Mem.head _)) (by simp)
  | cons a t₁ =>
    have hne₁ : a :: t₁ ≠ [] := by simp
    have hne₂ : l₂ ≠ [] := by
      intro hnil
      rw [hnil] at h
      exact absurd ((h a).mp (List.Mem.head _)) (by simp)
    apply Nat.le_antisymm
    · apply le_listMin_of_forall hne₂
      intro x hx
      exact listMin_le_of_mem ((h x).mpr hx)
    · apply le_listMin_of_forall hne₁
      intro x hx
      exact listMin_le_of_mem ((h x).mp hx)

/-- Helper to map a function over a list carrying membership proofs. -/
def mapWithMem {α β : Type} : (l : List α) → ((x : α) → x ∈ l → β) → List β
  | [], _ => []
  | a :: t, f => f a (List.Mem.head _) :: mapWithMem t (fun x hx => f x (List.Mem.tail _ hx))

theorem mem_mapWithMem {α β : Type} {l : List α} {f : (x : α) → x ∈ l → β} {y : β} :
    y ∈ mapWithMem l f ↔ ∃ (x : α) (hx : x ∈ l), f x hx = y := by
  induction l with
  | nil => simp [mapWithMem]
  | cons a t ih =>
    constructor
    · intro h
      cases h with
      | head => exact ⟨a, List.Mem.head _, rfl⟩
      | tail _ hrest =>
        rcases ih.mp hrest with ⟨x, hx, heq⟩
        exact ⟨x, List.Mem.tail _ hx, heq⟩
    · intro h
      rcases h with ⟨x, hx, heq⟩
      cases hx with
      | head => rw [← heq]; exact List.Mem.head _
      | tail _ hx' => exact List.Mem.tail _ (ih.mpr ⟨x, hx', heq⟩)

theorem mapWithMem_ne_nil {α β : Type} {l : List α} {f : (x : α) → x ∈ l → β}
    (hne : l ≠ []) : mapWithMem l f ≠ [] := by
  cases l with
  | nil => contradiction
  | cons _ _ => simp [mapWithMem]

/--
Exact minimax value of the saturation game on remaining vertices `A`.
- `isProlonger = true`: Prolonger moves next (maximizes total moves).
- `isProlonger = false`: Shortener moves next (minimizes total moves).
Terminates structurally via `A.length` using `step_length_lt`.
-/
def gameVal (G : ConflictGraph) (A : List Nat) (isProlonger : Bool) : Nat :=
  match A with
  | [] => 0
  | a :: t =>
    let childVals :=
      mapWithMem (a :: t) (fun u hu =>
        have _ : (step G (a :: t) u).length < (a :: t).length := step_length_lt G (a :: t) u hu
        1 + gameVal G (step G (a :: t) u) (!isProlonger))
    if isProlonger then listMax childVals else listMin childVals
termination_by A.length

theorem gameVal_nil (G : ConflictGraph) (p : Bool) : gameVal G [] p = 0 := by
  unfold gameVal
  rfl

/-- Characterization of Prolonger's minimax value on a non-empty state. -/
theorem gameVal_true_ge_move (G : ConflictGraph) (A : List Nat) (u : Nat) (hu : u ∈ A) :
    1 + gameVal G (step G A u) false ≤ gameVal G A true := by
  cases A with
  | nil => cases hu
  | cons a t =>
    rw [gameVal]
    simp only [Bool.not_true, ↓reduceIte]
    apply le_listMax_of_mem
    rw [mem_mapWithMem]
    exact ⟨u, hu, rfl⟩

theorem gameVal_true_le (G : ConflictGraph) (A : List Nat) (hne : A ≠ []) (bound : Nat)
    (hall : ∀ u ∈ A, 1 + gameVal G (step G A u) false ≤ bound) :
    gameVal G A true ≤ bound := by
  cases A with
  | nil => contradiction
  | cons a t =>
    rw [gameVal]
    simp only [Bool.not_true, ↓reduceIte]
    apply listMax_le_of_forall (mapWithMem_ne_nil hne)
    intro y hy
    rw [mem_mapWithMem] at hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hall u hu

theorem gameVal_true_exists_opt (G : ConflictGraph) (A : List Nat) (hne : A ≠ []) :
    ∃ u ∈ A, gameVal G A true = 1 + gameVal G (step G A u) false := by
  cases A with
  | nil => contradiction
  | cons a t =>
    rw [gameVal]
    simp only [Bool.not_true, ↓reduceIte]
    have hmem := listMax_mem (mapWithMem_ne_nil (l := a :: t) (f := fun u hu =>
      have _ : (step G (a :: t) u).length < (a :: t).length := step_length_lt G (a :: t) u hu
      1 + gameVal G (step G (a :: t) u) false) hne)
    rw [mem_mapWithMem] at hmem
    rcases hmem with ⟨u, hu, heq⟩
    exact ⟨u, hu, heq.symm⟩

/-- Characterization of Shortener's minimax value on a non-empty state. -/
theorem gameVal_false_le_move (G : ConflictGraph) (A : List Nat) (u : Nat) (hu : u ∈ A) :
    gameVal G A false ≤ 1 + gameVal G (step G A u) true := by
  cases A with
  | nil => cases hu
  | cons a t =>
    rw [gameVal]
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    apply listMin_le_of_mem
    rw [mem_mapWithMem]
    exact ⟨u, hu, rfl⟩

theorem gameVal_false_ge (G : ConflictGraph) (A : List Nat) (hne : A ≠ []) (bound : Nat)
    (hall : ∀ u ∈ A, bound ≤ 1 + gameVal G (step G A u) true) :
    bound ≤ gameVal G A false := by
  cases A with
  | nil => contradiction
  | cons a t =>
    rw [gameVal]
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    apply le_listMin_of_forall (mapWithMem_ne_nil hne)
    intro y hy
    rw [mem_mapWithMem] at hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hall u hu

theorem gameVal_false_exists_opt (G : ConflictGraph) (A : List Nat) (hne : A ≠ []) :
    ∃ u ∈ A, gameVal G A false = 1 + gameVal G (step G A u) true := by
  cases A with
  | nil => contradiction
  | cons a t =>
    rw [gameVal]
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    have hmem := listMin_mem (mapWithMem_ne_nil (l := a :: t) (f := fun u hu =>
      have _ : (step G (a :: t) u).length < (a :: t).length := step_length_lt G (a :: t) u hu
      1 + gameVal G (step G (a :: t) u) true) hne)
    rw [mem_mapWithMem] at hmem
    rcases hmem with ⟨u, hu, heq⟩
    exact ⟨u, hu, heq.symm⟩

/-- Universal lower bound: any non-empty state takes at least 1 move. -/
theorem gameVal_pos_of_nonempty (G : ConflictGraph) (A : List Nat) (p : Bool) (hne : A ≠ []) :
    1 ≤ gameVal G A p := by
  cases p with
  | true =>
    rcases gameVal_true_exists_opt G A hne with ⟨u, _, heq⟩
    omega
  | false =>
    apply gameVal_false_ge G A hne
    intro u _
    omega

/-- Universal upper bound: the game length never exceeds the number of remaining vertices. -/
theorem gameVal_le_length (G : ConflictGraph) (A : List Nat) (p : Bool) :
    gameVal G A p ≤ A.length := by
  match A with
  | [] => simp [gameVal_nil]
  | a :: t =>
    have hne : a :: t ≠ [] := by simp
    cases p with
    | true =>
      apply gameVal_true_le G (a :: t) hne
      intro u hu
      have hlt : (step G (a :: t) u).length < (a :: t).length := step_length_lt G (a :: t) u hu
      have ih := gameVal_le_length G (step G (a :: t) u) false
      omega
    | false =>
      have hmem : a ∈ a :: t := List.Mem.head _
      have hle := gameVal_false_le_move G (a :: t) a hmem
      have hlt : (step G (a :: t) a).length < (a :: t).length := step_length_lt G (a :: t) a hmem
      have ih := gameVal_le_length G (step G (a :: t) a) true
      omega
termination_by A.length

/-- Universal Clique Component Theorem: any non-empty clique terminates in exactly 1 move. -/
theorem step_eq_nil_of_clique (G : ConflictGraph) (A : List Nat) (u : Nat)
    (hclique : ∀ x ∈ A, G.conflict u x = true) :
    step G A u = [] := by
  unfold step
  induction A with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    have ha : G.conflict u a = true := hclique a (List.Mem.head _)
    rw [ha]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun x hx => hclique x (List.Mem.tail _ hx))

theorem gameVal_clique (G : ConflictGraph) (A : List Nat) (p : Bool)
    (hne : A ≠ []) (hclique : ∀ u ∈ A, ∀ x ∈ A, G.conflict u x = true) :
    gameVal G A p = 1 := by
  have hstep : ∀ u ∈ A, 1 + gameVal G (step G A u) (!p) = 1 := by
    intro u hu
    rw [step_eq_nil_of_clique G A u (hclique u hu), gameVal_nil]
  cases p with
  | true =>
    rcases gameVal_true_exists_opt G A hne with ⟨u, hu, heq⟩
    rw [heq]
    exact hstep u hu
  | false =>
    rcases gameVal_false_exists_opt G A hne with ⟨u, hu, heq⟩
    rw [heq]
    exact hstep u hu

/--
Universal True-Twin Reduction Theorem:
Two vertices `u, v` with identical closed neighborhoods inside `A` induce the exact
same successor state `step G A u = step G A v`.
-/
theorem step_eq_of_trueTwin (G : ConflictGraph) (A : List Nat) (u v : Nat)
    (htwin : ∀ x ∈ A, G.conflict u x = G.conflict v x) :
    step G A u = step G A v := by
  unfold step
  induction A with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons]
    rw [htwin a (List.Mem.head _)]
    have htail := ih (fun x hx => htwin x (List.Mem.tail _ hx))
    cases G.conflict v a <;> simp [htail]

/-- Helper: filtering a list where all elements satisfy the predicate returns the list. -/
theorem filter_eq_self_of_forall {α : Type} (p : α → Bool) (l : List α)
    (hall : ∀ x ∈ l, p x = true) : l.filter p = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filter_cons, hall a (List.Mem.head _), ↓reduceIte]
    rw [ih (fun x hx => hall x (List.Mem.tail _ hx))]

theorem step_cons_of_nonconflict (G : ConflictGraph) (u : Nat) (A : List Nat) (w : Nat)
    (hnc : G.conflict w u = false) :
    step G (u :: A) w = u :: step G A w := by
  unfold step
  simp [hnc]

theorem step_of_isolated_head (G : ConflictGraph) (u : Nat) (A : List Nat)
    (hiso : ∀ x ∈ A, G.conflict u x = false) :
    step G (u :: A) u = A := by
  unfold step
  simp only [List.filter_cons, G.refl u, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply filter_eq_self_of_forall
  intro x hx
  rw [hiso x hx]
  rfl

theorem step_isolated_pair_left (G : ConflictGraph) (u v : Nat) (A : List Nat)
    (huv : G.conflict u v = false) (huA : ∀ x ∈ A, G.conflict u x = false) :
    step G (u :: v :: A) u = v :: A := by
  apply step_of_isolated_head G u (v :: A)
  intro x hx
  cases hx with
  | head => exact huv
  | tail _ hx' => exact huA x hx'

theorem step_isolated_pair_right (G : ConflictGraph) (u v : Nat) (A : List Nat)
    (huv : G.conflict u v = false) (hvA : ∀ x ∈ A, G.conflict v x = false) :
    step G (u :: v :: A) v = u :: A := by
  have hvu : G.conflict v u = false := by rw [G.symm]; exact huv
  rw [step_cons_of_nonconflict G u (v :: A) v hvu]
  rw [step_of_isolated_head G v A hvA]

theorem step_isolated_pair_other (G : ConflictGraph) (u v w : Nat) (A : List Nat)
    (huw : G.conflict u w = false) (hvw : G.conflict v w = false) :
    step G (u :: v :: A) w = u :: v :: step G A w := by
  have hwu : G.conflict w u = false := by rw [G.symm]; exact huw
  have hwv : G.conflict w v = false := by rw [G.symm]; exact hvw
  rw [step_cons_of_nonconflict G u (v :: A) w hwu]
  rw [step_cons_of_nonconflict G v A w hwv]

/--
Universal Isolated-Pair (+2) Pairing Strategy Theorem (Reduction 1):
For ANY conflict graph `G`, ANY remaining list `A`, and ANY two vertices `u, v` that
conflict with neither each other nor any vertex in `A`, removing the pair `(u, v)`
decreases the exact minimax value by exactly 2 for BOTH players.
-/
theorem gameVal_isolated_pair (G : ConflictGraph) (u v : Nat) (A : List Nat) (p : Bool)
    (huv : G.conflict u v = false)
    (huA : ∀ x ∈ A, G.conflict u x = false)
    (hvA : ∀ x ∈ A, G.conflict v x = false) :
    gameVal G (u :: v :: A) p = gameVal G A p + 2 := by
  have hne_uvA : u :: v :: A ≠ [] := by simp
  have hstep_u : step G (u :: v :: A) u = v :: A := step_isolated_pair_left G u v A huv huA
  have hstep_v : step G (u :: v :: A) v = u :: A := step_isolated_pair_right G u v A huv hvA
  have hstep_vA_v : step G (v :: A) v = A := step_of_isolated_head G v A hvA
  have hstep_uA_u : step G (u :: A) u = A := step_of_isolated_head G u A huA
  cases p with
  | true =>
    apply Nat.le_antisymm
    · apply gameVal_true_le G (u :: v :: A) hne_uvA
      intro w hw
      cases hw with
      | head =>
        rw [hstep_u]
        have hpair := gameVal_false_le_move G (v :: A) v (List.Mem.head _)
        rw [hstep_vA_v] at hpair
        omega
      | tail _ hw' =>
        cases hw' with
        | head =>
          rw [hstep_v]
          have hpair := gameVal_false_le_move G (u :: A) u (List.Mem.head _)
          rw [hstep_uA_u] at hpair
          omega
        | tail _ hwA =>
          rw [step_isolated_pair_other G u v w A (huA w hwA) (hvA w hwA)]
          have hlt : (step G A w).length < A.length := step_length_lt G A w hwA
          have hu' : ∀ x ∈ step G A w, G.conflict u x = false :=
            fun x hx => huA x (mem_of_mem_step hx)
          have hv' : ∀ x ∈ step G A w, G.conflict v x = false :=
            fun x hx => hvA x (mem_of_mem_step hx)
          have ih := gameVal_isolated_pair G u v (step G A w) false huv hu' hv'
          have hmv := gameVal_true_ge_move G A w hwA
          omega
    · cases A with
      | nil =>
        rw [gameVal_nil]
        have h1 := gameVal_true_ge_move G [u, v] u (List.Mem.head _)
        rw [hstep_u] at h1
        have h2 := gameVal_pos_of_nonempty G [v] false (by simp)
        omega
      | cons a t =>
        rcases gameVal_true_exists_opt G (a :: t) (by simp) with ⟨w, hwA, hopt⟩
        have h1 := gameVal_true_ge_move G (u :: v :: a :: t) w
          (List.Mem.tail _ (List.Mem.tail _ hwA))
        rw [step_isolated_pair_other G u v w (a :: t) (huA w hwA) (hvA w hwA)] at h1
        have hlt : (step G (a :: t) w).length < (a :: t).length := step_length_lt G (a :: t) w hwA
        have hu' : ∀ x ∈ step G (a :: t) w, G.conflict u x = false :=
          fun x hx => huA x (mem_of_mem_step hx)
        have hv' : ∀ x ∈ step G (a :: t) w, G.conflict v x = false :=
          fun x hx => hvA x (mem_of_mem_step hx)
        have ih := gameVal_isolated_pair G u v (step G (a :: t) w) false huv hu' hv'
        omega
  | false =>
    apply Nat.le_antisymm
    · cases A with
      | nil =>
        rw [gameVal_nil]
        have h1 := gameVal_false_le_move G [u, v] u (List.Mem.head _)
        rw [hstep_u] at h1
        have h2 := gameVal_le_length G [v] true
        simp at h2
        omega
      | cons a t =>
        rcases gameVal_false_exists_opt G (a :: t) (by simp) with ⟨w, hwA, hopt⟩
        have h1 := gameVal_false_le_move G (u :: v :: a :: t) w
          (List.Mem.tail _ (List.Mem.tail _ hwA))
        rw [step_isolated_pair_other G u v w (a :: t) (huA w hwA) (hvA w hwA)] at h1
        have hlt : (step G (a :: t) w).length < (a :: t).length := step_length_lt G (a :: t) w hwA
        have hu' : ∀ x ∈ step G (a :: t) w, G.conflict u x = false :=
          fun x hx => huA x (mem_of_mem_step hx)
        have hv' : ∀ x ∈ step G (a :: t) w, G.conflict v x = false :=
          fun x hx => hvA x (mem_of_mem_step hx)
        have ih := gameVal_isolated_pair G u v (step G (a :: t) w) true huv hu' hv'
        omega
    · apply gameVal_false_ge G (u :: v :: A) hne_uvA
      intro w hw
      cases hw with
      | head =>
        rw [hstep_u]
        have hpair := gameVal_true_ge_move G (v :: A) v (List.Mem.head _)
        rw [hstep_vA_v] at hpair
        omega
      | tail _ hw' =>
        cases hw' with
        | head =>
          rw [hstep_v]
          have hpair := gameVal_true_ge_move G (u :: A) u (List.Mem.head _)
          rw [hstep_uA_u] at hpair
          omega
        | tail _ hwA =>
          rw [step_isolated_pair_other G u v w A (huA w hwA) (hvA w hwA)]
          have hlt : (step G A w).length < A.length := step_length_lt G A w hwA
          have hu' : ∀ x ∈ step G A w, G.conflict u x = false :=
            fun x hx => huA x (mem_of_mem_step hx)
          have hv' : ∀ x ∈ step G A w, G.conflict v x = false :=
            fun x hx => hvA x (mem_of_mem_step hx)
          have ih := gameVal_isolated_pair G u v (step G A w) true huv hu' hv'
          have hmv := gameVal_false_le_move G A w hwA
          omega
termination_by A.length

/--
Structurally recursive fuel-bounded evaluator for `gameVal`, used to bridge the
well-founded minimax definition to kernel-computable concrete graph evaluations.
-/
def gameValFuel : Nat → ConflictGraph → List Nat → Bool → Nat
  | 0, _, _, _ => 0
  | fuel + 1, G, A, isProlonger =>
    match A with
    | [] => 0
    | _ :: _ =>
      let childVals := A.map (fun u => 1 + gameValFuel fuel G (step G A u) (!isProlonger))
      if isProlonger then listMax childVals else listMin childVals

theorem mapWithMem_eq_map {α β : Type} (l : List α) (f : (x : α) → x ∈ l → β) (g : α → β)
    (heq : ∀ x (hx : x ∈ l), f x hx = g x) :
    mapWithMem l f = l.map g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [mapWithMem, List.map_cons]
    rw [heq a (List.Mem.head _)]
    congr 1
    exact ih (fun x hx => f x (List.Mem.tail _ hx)) (fun x hx => heq x (List.Mem.tail _ hx))

theorem gameVal_eq_fuel (fuel : Nat) (G : ConflictGraph) (A : List Nat) (p : Bool)
    (hfuel : A.length ≤ fuel) :
    gameVal G A p = gameValFuel fuel G A p := by
  induction fuel generalizing A p with
  | zero =>
    cases A with
    | nil => simp [gameVal_nil, gameValFuel]
    | cons _ _ => simp at hfuel
  | succ k ih =>
    cases A with
    | nil => simp [gameVal_nil, gameValFuel]
    | cons a t =>
      rw [gameVal, gameValFuel]
      have hmap :
          mapWithMem (a :: t) (fun u hu =>
            have _ : (step G (a :: t) u).length < (a :: t).length := step_length_lt G (a :: t) u hu
            1 + gameVal G (step G (a :: t) u) (!p))
          = (a :: t).map (fun u => 1 + gameValFuel k G (step G (a :: t) u) (!p)) := by
        apply mapWithMem_eq_map
        intro u hu
        have hlt := step_length_lt G (a :: t) u hu
        have hle : (step G (a :: t) u).length ≤ k := by omega
        rw [ih (step G (a :: t) u) (!p) hle]
      rw [hmap]

theorem beq_nat_comm (x y : Nat) : (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h; rfl
  · have h1 : (x == y) = false := beq_false_of_ne h
    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]

/--
## Counterexample to `L(G) ≥ S(G)` on General Graphs: the 6-Cycle `C_6`
On `C_6` (vertices `0..5` with edges `(i, (i+1) mod 6)`), `L(C_6) = 2 < 3 = S(C_6)`.
-/
def c6Conflict (x y : Nat) : Bool :=
  ((x % 6) == (y % 6)) || (((x % 6) + 1) % 6 == (y % 6)) || (((y % 6) + 1) % 6 == (x % 6))

def c6Graph : ConflictGraph where
  conflict := c6Conflict
  refl := by intro x; simp [c6Conflict]
  symm := by
    intro x y
    unfold c6Conflict
    rw [beq_nat_comm (x % 6) (y % 6)]
    cases (y % 6 == x % 6) <;> cases ((x % 6 + 1) % 6 == y % 6) <;>
      cases ((y % 6 + 1) % 6 == x % 6) <;> rfl

theorem c6_L_eq_2 : gameVal c6Graph [0, 1, 2, 3, 4, 5] true = 2 := by
  rw [gameVal_eq_fuel 6 c6Graph [0, 1, 2, 3, 4, 5] true (by simp)]
  rfl

theorem c6_S_eq_3 : gameVal c6Graph [0, 1, 2, 3, 4, 5] false = 3 := by
  rw [gameVal_eq_fuel 6 c6Graph [0, 1, 2, 3, 4, 5] false (by simp)]
  rfl

theorem c6_L_lt_S :
    gameVal c6Graph [0, 1, 2, 3, 4, 5] true < gameVal c6Graph [0, 1, 2, 3, 4, 5] false := by
  rw [c6_L_eq_2, c6_S_eq_3]
  omega

/-- Disproof of the universal inequality `∀ G A, S(G, A) ≤ L(G, A)` on general graphs. -/
theorem not_forall_S_le_L : ¬ (∀ (G : ConflictGraph) (A : List Nat),
    gameVal G A false ≤ gameVal G A true) := by
  intro hall
  have h := hall c6Graph [0, 1, 2, 3, 4, 5]
  have hlt := c6_L_lt_S
  omega

/--
## Erdos #872 Divisibility Conflict Graph
Two integers `a, b ∈ {2, ..., n}` conflict iff `a ∣ b` or `b ∣ a`.
-/
def divConflict (a b : Nat) : Bool :=
  (a == b) || (b % a == 0) || (a % b == 0)

def erdos872Graph : ConflictGraph where
  conflict := divConflict
  refl := by intro x; simp [divConflict]
  symm := by
    intro x y
    unfold divConflict
    rw [beq_nat_comm x y]
    cases (y == x) <;> cases (y % x == 0) <;> cases (x % y == 0) <;> rfl

/-- Vertex list `[2, 3, ..., n]` for Erdos #872. -/
def verticesUpTo (n : Nat) : List Nat :=
  (List.range (n - 1)).map (fun i => i + 2)

theorem verticesUpTo_length (n : Nat) : (verticesUpTo n).length = n - 1 := by
  unfold verticesUpTo
  simp

/-- Small verified Erdos #872 values matching teorth/erdosproblems#708 (`n = 1..9`). -/
theorem erdos872_L_9 : gameVal erdos872Graph (verticesUpTo 9) true = 5 := by
  rw [gameVal_eq_fuel 8 erdos872Graph (verticesUpTo 9) true (by rw [verticesUpTo_length]; decide)]
  rfl

theorem erdos872_S_9 : gameVal erdos872Graph (verticesUpTo 9) false = 4 := by
  rw [gameVal_eq_fuel 8 erdos872Graph (verticesUpTo 9) false (by rw [verticesUpTo_length]; decide)]
  rfl

theorem erdos872_L_1_to_9 :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9].map (fun n => gameValFuel 8 erdos872Graph (verticesUpTo n) true))
    = [0, 1, 2, 2, 3, 3, 4, 4, 5] := by rfl

theorem erdos872_S_1_to_9 :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9].map (fun n => gameValFuel 8 erdos872Graph (verticesUpTo n) false))
    = [0, 1, 2, 2, 3, 3, 4, 4, 4] := by rfl

end Erdos872Minimax

#print axioms Erdos872Minimax.step_length_lt
#print axioms Erdos872Minimax.gameVal_le_length
#print axioms Erdos872Minimax.gameVal_clique
#print axioms Erdos872Minimax.step_eq_of_trueTwin
#print axioms Erdos872Minimax.gameVal_isolated_pair
#print axioms Erdos872Minimax.gameVal_eq_fuel
#print axioms Erdos872Minimax.not_forall_S_le_L
#print axioms Erdos872Minimax.erdos872_L_9
#print axioms Erdos872Minimax.erdos872_S_9
