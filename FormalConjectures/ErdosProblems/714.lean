/-!
# Erdős Problem #714 — Finite Extremal Witness and Exact Equality `ex(10; K_{3,3}) = 30`

- **Target Path:** `FormalConjectures/ErdosProblems/714.lean`
- **Package:** `EYLEM-2463-12021550` | **Topic:** `KONU-4-ONCU-ARGE-VITRIN` | **Series:** `IS-ERDOS-OEIS-09`
- **References:**
  - [erdosproblems.com/714](https://www.erdosproblems.com/714)
  - [google-deepmind/formal-conjectures `FormalConjectures/ErdosProblems/714.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/714.lean)
  - [Br66] W. G. Brown, *On graphs that do not contain a Thomsen graph*, Canad. Math. Bull. (1966), 281–285.
  - [KST54] T. Kővári, V. T. Sós, P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. (1954), 50–57.
- **Compatibility:** Pure-Init Lean 4.36.0 (`--trust=0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, no custom axioms).
- **Contents:**
  1. Explicit `Fin 10` Petersen graph (`15` edges, 3-regular) and its complement `petersenComplement` (`30` edges, 6-regular).
  2. Finite `decide` verification that `petersenComplement` is a simple `K_{3,3}`-free graph on 10 vertices with `30` edges (`ex(10; K_{3,3}) ≥ 30`).
  3. Complete kernel-verified proof that every simple `K_{3,3}`-free graph on `Fin 10` has at most `30` edges (`ex(10; K_{3,3}) ≤ 30`), via Kővári–Sós–Turán triple double counting, degree-excess potential analysis, and complement neighborhood expansion.
  4. Combined exact extremal equality theorem `ex_10_K33_eq_30`.
-/

set_option autoImplicit false

namespace FormalConjectures.ErdosProblems.Erdos714

/-! ### 1. Basic List & Arithmetic Utilities -/

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_map_add {α : Type} (l : List α) (f g : α → Nat) :
    sumNat (l.map (fun x => f x + g x)) = sumNat (l.map f) + sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, sumNat, ih]
    omega

theorem sumNat_map_const {α : Type} (l : List α) (c : Nat) :
    sumNat (l.map (fun _ => c)) = c * l.length := by
  induction l with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [List.map_cons, sumNat, ih, List.length_cons, Nat.mul_succ]
    omega

theorem sumNat_map_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    sumNat (l.map (fun x => c * f x)) = c * sumNat (l.map f) := by
  induction l with
  | nil => simp [sumNat]
  | cons x rest ih =>
    simp only [List.map_cons, sumNat, ih, Nat.mul_add]

theorem sumNat_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) :
    sumNat (l.map f) ≤ sumNat (l.map g) := by
  induction l with
  | nil => simp [sumNat]
  | cons x rest ih =>
    have hx : f x ≤ g x := h x (List.mem_cons_self ..)
    have hrest : sumNat (rest.map f) ≤ sumNat (rest.map g) :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, sumNat]
    omega

theorem sumNat_map_eq {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    sumNat (l.map f) = sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    have hx : f x = g x := h x (List.mem_cons_self ..)
    have hrest : sumNat (rest.map f) = sumNat (rest.map g) :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, sumNat, hx, hrest]

theorem sumNat_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat (xs.map (fun x => sumNat (ys.map (fun y => f x y)))) =
    sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, sumNat]
    induction ys with
    | nil => rfl
    | cons y rest ih =>
      simp only [List.map_cons, sumNat]
      rw [← ih]
  | cons x rest ih =>
    simp only [List.map_cons, sumNat, ih]
    rw [← sumNat_map_add]

theorem filter_length_eq_sumNat {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = sumNat (l.map (fun x => if p x then 1 else 0)) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    cases hpx : p x <;> simp only [List.filter_cons, List.map_cons, sumNat, hpx,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, ih] <;> omega

theorem elem_le_sumNat_map {α : Type} (l : List α) (f : α → Nat) {x : α} (hx : x ∈ l) :
    f x ≤ sumNat (l.map f) := by
  induction l with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.map_cons, sumNat]
    cases hx with
    | head => omega
    | tail _ hmem =>
      have := ih hmem
      omega

theorem nodup_inj_card_le {α β : Type} [DecidableEq β]
    (xs : List α) (ys : List β) (f : α → β)
    (hnodup : xs.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x1 ∈ xs, ∀ x2 ∈ xs, f x1 = f x2 → x1 = x2) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    have hx_not_in : x ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hfx_in : f x ∈ ys := hmem x (List.mem_cons_self ..)
    let ys' := ys.erase (f x)
    have hsub : ∀ z ∈ rest, f z ∈ ys' := by
      intro z hz
      have hfz_in : f z ∈ ys := hmem z (List.mem_cons_of_mem x hz)
      have hne : f z ≠ f x := by
        intro heq
        exact hx_not_in (hinj z (List.mem_cons_of_mem x hz) x (List.mem_cons_self ..) heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr hfz_in
    have hrest_inj : ∀ z1 ∈ rest, ∀ z2 ∈ rest, f z1 = f z2 → z1 = z2 := by
      intro z1 hz1 z2 hz2 heq
      exact hinj z1 (List.mem_cons_of_mem x hz1) z2 (List.mem_cons_of_mem x hz2) heq
    have hle := ih ys' hrest_nodup hsub hrest_inj
    have hlen_erase : ys'.length = ys.length - 1 := List.length_erase_of_mem hfx_in
    have hy_pos : 1 ≤ ys.length := by
      cases ys with
      | nil => cases hfx_in
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

/-! ### 2. Binomial Coefficients & Ordered Pairs / Triples -/

def choose2 : Nat → Nat
  | 0 => 0
  | n + 1 => n + choose2 n

def choose3 : Nat → Nat
  | 0 => 0
  | n + 1 => choose2 n + choose3 n

def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

def orderedTriples {α : Type} : List α → List (α × α × α)
  | [] => []
  | x :: xs => (orderedPairs xs).map (fun p => (x, p.1, p.2)) ++ orderedTriples xs

theorem filter_eq_nil_of_false {α : Type} (l : List α) (f : α → Bool) (hf : ∀ a, f a = false) :
    l.filter f = [] := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.filter_cons, hf y]
    exact ih

theorem orderedPairs_filter_length {α : Type} (l : List α) (p : α → Bool) :
    ((orderedPairs l).filter (fun q => p q.1 && p q.2)).length = choose2 (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [orderedPairs, List.filter_append, List.length_append, List.filter_map, List.length_map]
    cases hpx : p x
    · have hcomp : List.filter ((fun q : α × α => p q.1 && p q.2) ∘ fun y => (x, y)) rest = [] :=
        filter_eq_nil_of_false rest _ (fun y => by simp [hpx])
      rw [hcomp, ih]
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]
    · have hcomp :
          List.filter ((fun q : α × α => p q.1 && p q.2) ∘ fun y => (x, y)) rest =
          List.filter p rest := by
        apply List.filter_congr
        intro y _
        simp [hpx]
      rw [hcomp, ih]
      simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons, choose2]

theorem orderedTriples_filter_length {α : Type} (l : List α) (p : α → Bool) :
    ((orderedTriples l).filter (fun t => p t.1 && p t.2.1 && p t.2.2)).length =
    choose3 (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [orderedTriples, List.filter_append, List.length_append, List.filter_map, List.length_map]
    cases hpx : p x
    · have hcomp : List.filter ((fun t : α × α × α => p t.1 && p t.2.1 && p t.2.2) ∘ fun q => (x, q.1, q.2)) (orderedPairs rest) = [] :=
        filter_eq_nil_of_false (orderedPairs rest) _ (fun q => by simp [hpx])
      rw [hcomp, ih]
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add]
    · have hcomp :
          List.filter ((fun t : α × α × α => p t.1 && p t.2.1 && p t.2.2) ∘ fun q => (x, q.1, q.2))
            (orderedPairs rest) =
          List.filter (fun q => p q.1 && p q.2) (orderedPairs rest) := by
        apply List.filter_congr
        intro q _
        simp [hpx]
      rw [hcomp, orderedPairs_filter_length rest p, ih]
      simp only [List.filter_cons, hpx, ↓reduceIte, List.length_cons, choose3]

theorem mem_orderedPairs_get {α : Type} :
    ∀ (l : List α) (i j : Nat) (hij : i < j) (hj : j < l.length),
      (l[i]'(Nat.lt_trans hij hj), l[j]'hj) ∈ orderedPairs l
  | [], _, _, _, hj => by cases hj
  | x :: xs, 0, j + 1, _, hj => by
    simp only [orderedPairs, List.mem_append, List.mem_map]
    exact Or.inl ⟨xs[j]'(Nat.lt_of_succ_lt_succ hj), List.getElem_mem _, rfl⟩
  | x :: xs, i + 1, j + 1, hij, hj => by
    simp only [orderedPairs, List.mem_append]
    exact Or.inr (mem_orderedPairs_get xs i j (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj))

theorem mem_orderedTriples_get {α : Type} :
    ∀ (l : List α) (i j k : Nat) (hij : i < j) (hjk : j < k) (hk : k < l.length),
      (l[i]'(Nat.lt_trans (Nat.lt_trans hij hjk) hk), l[j]'(Nat.lt_trans hjk hk), l[k]'hk) ∈ orderedTriples l
  | [], _, _, _, _, _, hk => by cases hk
  | x :: xs, 0, j + 1, k + 1, _, hjk, hk => by
    simp only [orderedTriples, List.mem_append, List.mem_map]
    exact Or.inl ⟨(xs[j]'(Nat.lt_trans (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk)),
      xs[k]'(Nat.lt_of_succ_lt_succ hk)),
      mem_orderedPairs_get xs j k (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk), rfl⟩
  | x :: xs, i + 1, j + 1, k + 1, hij, hjk, hk => by
    simp only [orderedTriples, List.mem_append]
    exact Or.inr (mem_orderedTriples_get xs i j k (Nat.lt_of_succ_lt_succ hij)
      (Nat.lt_of_succ_lt_succ hjk) (Nat.lt_of_succ_lt_succ hk))

/-! ### 3. Simple Graphs on `Fin 10`, `K_{3,3}`-Freeness, and Petersen Complement -/

abbrev Graph10 := Fin 10 → Fin 10 → Bool

def allFin10 : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def pairs10 : List (Fin 10 × Fin 10) := orderedPairs allFin10

def triples10 : List (Fin 10 × Fin 10 × Fin 10) := orderedTriples allFin10

theorem mem_allFin10 (x : Fin 10) : x ∈ allFin10 := by
  cases x with
  | mk v hv =>
    match v, hv with
    | 0, _ => simp [allFin10]
    | 1, _ => simp [allFin10]
    | 2, _ => simp [allFin10]
    | 3, _ => simp [allFin10]
    | 4, _ => simp [allFin10]
    | 5, _ => simp [allFin10]
    | 6, _ => simp [allFin10]
    | 7, _ => simp [allFin10]
    | 8, _ => simp [allFin10]
    | 9, _ => simp [allFin10]

theorem allFin10_getElem (x : Fin 10) (hx : x.val < allFin10.length) :
    allFin10[x.val]'hx = x := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl

theorem nodup_allFin10 : allFin10.Nodup := by decide

theorem length_allFin10 : allFin10.length = 10 := by decide

theorem length_pairs10 : pairs10.length = 45 := by decide

theorem length_triples10 : triples10.length = 120 := by decide

theorem triples10_distinct :
    ∀ t ∈ triples10, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  have hall : triples10.all (fun t => decide (t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)) = true := by
    decide
  intro t ht
  have h := List.all_eq_true.mp hall t ht
  exact decide_eq_true_eq.mp h

theorem mem_triples10_of_lt (a b c : Fin 10) (hab : a.val < b.val) (hbc : b.val < c.val) :
    (a, b, c) ∈ triples10 := by
  have hc : c.val < allFin10.length := by rw [length_allFin10]; exact c.isLt
  have hmem := mem_orderedTriples_get allFin10 a.val b.val c.val hab hbc hc
  rw [allFin10_getElem a, allFin10_getElem b, allFin10_getElem c] at hmem
  exact hmem

def IsSimple10 (G : Graph10) : Prop :=
  (∀ u : Fin 10, G u u = false) ∧ (∀ u v : Fin 10, G u v = G v u)

def degree (G : Graph10) (v : Fin 10) : Nat :=
  (allFin10.filter (fun u => G v u)).length

def edgeCount (G : Graph10) : Nat :=
  (pairs10.filter (fun p => G p.1 p.2)).length

def complement (G : Graph10) : Graph10 :=
  fun u v => decide (u ≠ v) && !(G u v)

def commonNeighbors3 (G : Graph10) (a1 a2 a3 : Fin 10) : List (Fin 10) :=
  allFin10.filter (fun b => G a1 b && G a2 b && G a3 b)

def HasK33 (G : Graph10) : Prop :=
  ∃ a1 a2 a3 b1 b2 b3 : Fin 10,
    a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
    b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
    a1 ≠ b1 ∧ a1 ≠ b2 ∧ a1 ≠ b3 ∧
    a2 ≠ b1 ∧ a2 ≠ b2 ∧ a2 ≠ b3 ∧
    a3 ≠ b1 ∧ a3 ≠ b2 ∧ a3 ≠ b3 ∧
    G a1 b1 = true ∧ G a1 b2 = true ∧ G a1 b3 = true ∧
    G a2 b1 = true ∧ G a2 b2 = true ∧ G a2 b3 = true ∧
    G a3 b1 = true ∧ G a3 b2 = true ∧ G a3 b3 = true

def K33Free (G : Graph10) : Prop := ¬ HasK33 G

def isK33Free (G : Graph10) : Bool :=
  triples10.all (fun t => decide ((commonNeighbors3 G t.1 t.2.1 t.2.2).length ≤ 2))

theorem complement_isSimple {G : Graph10} (hG : IsSimple10 G) : IsSimple10 (complement G) := by
  constructor
  · intro u
    simp [complement]
  · intro u v
    unfold complement
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := fun h => huv h.symm
      simp [huv, hvu, hG.2 u v]

theorem k33Free_commonNeighbors3_le_two {G : Graph10} (hG : IsSimple10 G) (hfree : K33Free G)
    (a1 a2 a3 : Fin 10) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    (commonNeighbors3 G a1 a2 a3).length ≤ 2 := by
  by_cases hle : (commonNeighbors3 G a1 a2 a3).length ≤ 2
  · exact hle
  · exfalso
    apply hfree
    have hnodup : (commonNeighbors3 G a1 a2 a3).Nodup := nodup_allFin10.filter _
    match hcn : commonNeighbors3 G a1 a2 a3 with
    | [] => simp [hcn] at hle
    | [_] => simp [hcn] at hle
    | [_, _] => simp [hcn] at hle
    | b1 :: b2 :: b3 :: rest =>
      rw [hcn] at hnodup
      have hb1_not : b1 ∉ b2 :: b3 :: rest := (List.nodup_cons.mp hnodup).1
      have hnodup2 : (b2 :: b3 :: rest).Nodup := (List.nodup_cons.mp hnodup).2
      have hb2_not : b2 ∉ b3 :: rest := (List.nodup_cons.mp hnodup2).1
      have hb12 : b1 ≠ b2 := fun h => hb1_not (h ▸ List.mem_cons_self ..)
      have hb13 : b1 ≠ b3 := fun h => hb1_not (h ▸ List.mem_cons_of_mem b2 (List.mem_cons_self ..))
      have hb23 : b2 ≠ b3 := fun h => hb2_not (h ▸ List.mem_cons_self ..)
      have hmem1 : b1 ∈ commonNeighbors3 G a1 a2 a3 := hcn ▸ List.mem_cons_self ..
      have hmem2 : b2 ∈ commonNeighbors3 G a1 a2 a3 :=
        hcn ▸ List.mem_cons_of_mem b1 (List.mem_cons_self ..)
      have hmem3 : b3 ∈ commonNeighbors3 G a1 a2 a3 :=
        hcn ▸ List.mem_cons_of_mem b1 (List.mem_cons_of_mem b2 (List.mem_cons_self ..))
      have hadj : ∀ b, b ∈ commonNeighbors3 G a1 a2 a3 →
          G a1 b = true ∧ G a2 b = true ∧ G a3 b = true := by
        intro b hb
        have hc := (List.mem_filter.mp hb).2
        simp only [Bool.and_eq_true] at hc
        exact ⟨hc.1.1, hc.1.2, hc.2⟩
      have ⟨e11, e21, e31⟩ := hadj b1 hmem1
      have ⟨e12, e22, e32⟩ := hadj b2 hmem2
      have ⟨e13, e23, e33⟩ := hadj b3 hmem3
      have hne_of_adj : ∀ u v, G u v = true → u ≠ v := by
        intro u v huv heq
        subst heq
        rw [hG.1 u] at huv
        cases huv
      exact ⟨a1, a2, a3, b1, b2, b3,
        h12, h13, h23, hb12, hb13, hb23,
        hne_of_adj _ _ e11, hne_of_adj _ _ e12, hne_of_adj _ _ e13,
        hne_of_adj _ _ e21, hne_of_adj _ _ e22, hne_of_adj _ _ e23,
        hne_of_adj _ _ e31, hne_of_adj _ _ e32, hne_of_adj _ _ e33,
        e11, e12, e13, e21, e22, e23, e31, e32, e33⟩

theorem list_length_ge_three_of_three_mem {α : Type} [DecidableEq α] {l : List α}
    {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ l) (hy : y ∈ l) (hz : z ∈ l) : 3 ≤ l.length := by
  have hnodup : [x, y, z].Nodup := by
    simp [hxy, hxz, hyz]
  have h := nodup_inj_card_le [x, y, z] l id hnodup
    (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption)
    (by intro _ _ _ _ heq; exact heq)
  simpa using h

theorem k33Free_of_isK33Free {G : Graph10} (hcheck : isK33Free G = true) : K33Free G := by
  intro ⟨a1, a2, a3, b1, b2, b3,
    h12, h13, h23, hb12, hb13, hb23,
    _, _, _, _, _, _, _, _, _,
    e11, e12, e13, e21, e22, e23, e31, e32, e33⟩
  have hne12 : a1.val ≠ a2.val := fun h => h12 (Fin.ext h)
  have hne13 : a1.val ≠ a3.val := fun h => h13 (Fin.ext h)
  have hne23 : a2.val ≠ a3.val := fun h => h23 (Fin.ext h)
  have hcontra : ∀ x1 x2 x3 : Fin 10,
      x1.val < x2.val → x2.val < x3.val →
      G x1 b1 = true → G x1 b2 = true → G x1 b3 = true →
      G x2 b1 = true → G x2 b2 = true → G x2 b3 = true →
      G x3 b1 = true → G x3 b2 = true → G x3 b3 = true → False := by
    intro x1 x2 x3 hlt1 hlt2 f11 f12 f13 f21 f22 f23 f31 f32 f33
    have hmemt : (x1, x2, x3) ∈ triples10 := mem_triples10_of_lt x1 x2 x3 hlt1 hlt2
    have hle : (commonNeighbors3 G x1 x2 x3).length ≤ 2 := by
      have h := List.all_eq_true.mp hcheck (x1, x2, x3) hmemt
      exact decide_eq_true_eq.mp h
    have hb1 : b1 ∈ commonNeighbors3 G x1 x2 x3 := by
      rw [commonNeighbors3, List.mem_filter]
      exact ⟨mem_allFin10 b1, by simp [f11, f21, f31]⟩
    have hb2 : b2 ∈ commonNeighbors3 G x1 x2 x3 := by
      rw [commonNeighbors3, List.mem_filter]
      exact ⟨mem_allFin10 b2, by simp [f12, f22, f32]⟩
    have hb3 : b3 ∈ commonNeighbors3 G x1 x2 x3 := by
      rw [commonNeighbors3, List.mem_filter]
      exact ⟨mem_allFin10 b3, by simp [f13, f23, f33]⟩
    have hge3 := list_length_ge_three_of_three_mem hb12 hb13 hb23 hb1 hb2 hb3
    omega
  by_cases c12 : a1.val < a2.val
  · by_cases c23 : a2.val < a3.val
    · exact hcontra a1 a2 a3 c12 c23 e11 e12 e13 e21 e22 e23 e31 e32 e33
    · by_cases c13 : a1.val < a3.val
      · exact hcontra a1 a3 a2 c13 (by omega) e11 e12 e13 e31 e32 e33 e21 e22 e23
      · exact hcontra a3 a1 a2 (by omega) c12 e31 e32 e33 e11 e12 e13 e21 e22 e23
  · by_cases c13 : a1.val < a3.val
    · exact hcontra a2 a1 a3 (by omega) c13 e21 e22 e23 e11 e12 e13 e31 e32 e33
    · by_cases c23 : a2.val < a3.val
      · exact hcontra a2 a3 a1 c23 (by omega) e21 e22 e23 e31 e32 e33 e11 e12 e13
      · exact hcontra a3 a2 a1 (by omega) (by omega) e31 e32 e33 e21 e22 e23 e11 e12 e13

/-! ### 4. Finite Witness (`decide`): Petersen Complement (`n = 10`, `30` edges, `K_{3,3}`-free) -/

/-- Standard Petersen graph on `Fin 10`:
    outer 5-cycle `0-1-2-3-4-0`, inner 5-star `5-7-9-6-8-5`, spokes `i-(i+5)`. -/
def petersenEdge (u v : Fin 10) : Bool :=
  match u.val with
  | 0 => v.val == 1 || v.val == 4 || v.val == 5
  | 1 => v.val == 0 || v.val == 2 || v.val == 6
  | 2 => v.val == 1 || v.val == 3 || v.val == 7
  | 3 => v.val == 2 || v.val == 4 || v.val == 8
  | 4 => v.val == 3 || v.val == 0 || v.val == 9
  | 5 => v.val == 0 || v.val == 7 || v.val == 8
  | 6 => v.val == 1 || v.val == 8 || v.val == 9
  | 7 => v.val == 2 || v.val == 5 || v.val == 9
  | 8 => v.val == 3 || v.val == 5 || v.val == 6
  | 9 => v.val == 4 || v.val == 6 || v.val == 7
  | _ => false

/-- Complement of the Petersen graph on `Fin 10`. -/
def petersenComplement : Graph10 := complement petersenEdge

/-- Finite `decide` check: Petersen graph is simple, 3-regular, and has 15 edges. -/
theorem petersen_properties_by_decide :
    (allFin10.all (fun u => !(petersenEdge u u))) = true ∧
    (allFin10.all (fun u => allFin10.all (fun v => petersenEdge u v == petersenEdge v u))) = true ∧
    edgeCount petersenEdge = 15 ∧
    (allFin10.all (fun v => degree petersenEdge v == 3)) = true := by
  decide

/-- Finite `decide` check: `petersenComplement` is simple, 6-regular, has 30 edges,
    and is `K_{3,3}`-free. -/
theorem petersenComplement_witness_by_decide :
    (allFin10.all (fun u => !(petersenComplement u u))) = true ∧
    (allFin10.all (fun u => allFin10.all (fun v => petersenComplement u v == petersenComplement v u))) = true ∧
    edgeCount petersenComplement = 30 ∧
    (allFin10.all (fun v => degree petersenComplement v == 6)) = true ∧
    isK33Free petersenComplement = true := by
  decide

theorem petersenComplement_isSimple : IsSimple10 petersenComplement := by
  have h := petersenComplement_witness_by_decide
  constructor
  · intro u
    have hu := List.all_eq_true.mp h.1 u (mem_allFin10 u)
    cases hval : petersenComplement u u
    · rfl
    · rw [hval] at hu; cases hu
  · intro u v
    have huv := List.all_eq_true.mp (List.all_eq_true.mp h.2.1 u (mem_allFin10 u)) v (mem_allFin10 v)
    exact beq_iff_eq.mp huv

theorem petersenComplement_edgeCount : edgeCount petersenComplement = 30 :=
  petersenComplement_witness_by_decide.2.2.1

theorem petersenComplement_k33Free : K33Free petersenComplement :=
  k33Free_of_isK33Free petersenComplement_witness_by_decide.2.2.2.2

/-- Lower bound: `ex(10; K_{3,3}) ≥ 30` (witnessed by `petersenComplement` via `decide`). -/
theorem ex_10_K33_ge_30 :
    ∃ G : Graph10, IsSimple10 G ∧ K33Free G ∧ edgeCount G = 30 :=
  ⟨petersenComplement, petersenComplement_isSimple, petersenComplement_k33Free,
    petersenComplement_edgeCount⟩

/-! ### 5. Exact Upper Bound: Every Simple `K_{3,3}`-Free Graph on `Fin 10` Has `≤ 30` Edges -/

theorem handshaking_aux {α : Type} (G : α → α → Bool)
    (hirr : ∀ u, G u u = false) (hsym : ∀ u v, G u v = G v u) (l : List α) :
    sumNat (l.map (fun u => (l.filter (fun v => G u v)).length)) =
    2 * ((orderedPairs l).filter (fun p => G p.1 p.2)).length := by
  induction l with
  | nil => simp [sumNat, orderedPairs]
  | cons x rest ih =>
    simp only [List.map_cons, sumNat, orderedPairs, List.filter_append, List.length_append,
      List.filter_map]
    have hhead : ((x :: rest).filter (fun v => G x v)).length = (rest.filter (fun v => G x v)).length := by
      simp [hirr x]
    have htail :
        sumNat (rest.map (fun u => ((x :: rest).filter (fun v => G u v)).length)) =
        (rest.filter (fun u => G x u)).length +
        sumNat (rest.map (fun u => (rest.filter (fun v => G u v)).length)) := by
      have hstep :
          sumNat (rest.map (fun u => ((x :: rest).filter (fun v => G u v)).length)) =
          sumNat (rest.map (fun u => (if G x u then 1 else 0) + (rest.filter (fun v => G u v)).length)) := by
        apply sumNat_map_eq
        intro u _
        rw [List.filter_cons, hsym u x]
        cases G x u <;> simp <;> omega
      rw [hstep, sumNat_map_add, ← filter_length_eq_sumNat]
    have hmap : (List.filter ((fun p : α × α => G p.1 p.2) ∘ fun y => (x, y)) rest).length =
        (rest.filter (fun y => G x y)).length := by
      rfl
    rw [hhead, htail, ih, List.length_map, hmap]
    omega

theorem handshaking (G : Graph10) (hG : IsSimple10 G) :
    sumNat (allFin10.map (fun v => degree G v)) = 2 * edgeCount G :=
  handshaking_aux G hG.1 hG.2 allFin10

theorem degree_add_complement (G : Graph10) (hG : IsSimple10 G) (v : Fin 10) :
    degree G v + degree (complement G) v = 9 := by
  unfold degree
  rw [filter_length_eq_sumNat, filter_length_eq_sumNat, ← sumNat_map_add]
  have hpt :
      sumNat (allFin10.map (fun u => (if G v u then 1 else 0) + (if complement G v u then 1 else 0))) =
      sumNat (allFin10.map (fun u => if decide (v ≠ u) then 1 else 0)) := by
    apply sumNat_map_eq
    intro u _
    by_cases hvu : v = u
    · subst hvu; simp [hG.1 v, complement]
    · simp only [complement, hvu, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      cases G v u <;> rfl
  rw [hpt, ← filter_length_eq_sumNat]
  have hcount : ∀ w : Fin 10, (allFin10.filter (fun u => decide (w ≠ u))).length = 9 := by
    have hall : allFin10.all (fun w => (allFin10.filter (fun u => decide (w ≠ u))).length == 9) = true := by
      decide
    intro w
    exact beq_iff_eq.mp (List.all_eq_true.mp hall w (mem_allFin10 w))
  exact hcount v

theorem sum_complement_degrees (G : Graph10) (hG : IsSimple10 G) :
    sumNat (allFin10.map (fun v => degree (complement G) v)) + 2 * edgeCount G = 90 := by
  have hsum :
      sumNat (allFin10.map (fun v => degree G v + degree (complement G) v)) = 90 := by
    rw [sumNat_map_eq allFin10 _ (fun _ => 9) (fun v _ => degree_add_complement G hG v),
      sumNat_map_const, length_allFin10]
  rw [sumNat_map_add] at hsum
  have hh := handshaking G hG
  change sumNat (allFin10.map (degree G)) + sumNat (allFin10.map (degree (complement G))) = 90 at hsum
  change sumNat (allFin10.map (degree G)) = 2 * edgeCount G at hh
  change sumNat (allFin10.map (degree (complement G))) + 2 * edgeCount G = 90
  omega

/-- Kővári–Sós–Turán triple double counting on `Fin 10`:
    for every `K_{3,3}`-free simple graph `G`, `∑_v C(deg_G(v), 3) ≤ 240`. -/
theorem kst_triple_bound (G : Graph10) (hG : IsSimple10 G) (hfree : K33Free G) :
    sumNat (allFin10.map (fun v => choose3 (degree G v))) ≤ 240 := by
  have hlhs :
      sumNat (allFin10.map (fun v => choose3 (degree G v))) =
      sumNat (allFin10.map (fun v =>
        sumNat (triples10.map (fun t => if G t.1 v && G t.2.1 v && G t.2.2 v then 1 else 0)))) := by
    apply sumNat_map_eq
    intro v _
    have hsym_deg : degree G v = (allFin10.filter (fun u => G u v)).length := by
      unfold degree
      congr 1
      apply List.filter_congr
      intro u _
      exact hG.2 v u
    rw [hsym_deg, ← orderedTriples_filter_length allFin10 (fun u => G u v),
      filter_length_eq_sumNat]
    rfl
  rw [hlhs, sumNat_swap]
  have hrhs :
      sumNat (triples10.map (fun t =>
        sumNat (allFin10.map (fun v => if G t.1 v && G t.2.1 v && G t.2.2 v then 1 else 0)))) =
      sumNat (triples10.map (fun t => (commonNeighbors3 G t.1 t.2.1 t.2.2).length)) := by
    apply sumNat_map_eq
    intro t _
    rw [← filter_length_eq_sumNat]
    rfl
  rw [hrhs]
  have hle :
      sumNat (triples10.map (fun t => (commonNeighbors3 G t.1 t.2.1 t.2.2).length)) ≤
      sumNat (triples10.map (fun _ => 2)) := by
    apply sumNat_map_le
    intro t ht
    have ⟨h12, h13, h23⟩ := triples10_distinct t ht
    exact k33Free_commonNeighbors3_le_two hG hfree t.1 t.2.1 t.2.2 h12 h13 h23
  rw [sumNat_map_const, length_triples10] at hle
  exact hle

/-- Degree-excess potential for complement degree `k = deg_H(v) = 9 - deg_G(v)`. -/
def degExcess (k : Nat) : Nat :=
  choose3 (9 - k) + 15 * k - 65

theorem degExcess_eq (k : Nat) (hk : k ≤ 9) :
    choose3 (9 - k) + 15 * k = 65 + degExcess k := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | _ + 10 => omega

theorem degExcess_le_10_bounds (k : Nat) (hk : k ≤ 9) (he : degExcess k ≤ 10) :
    1 ≤ k ∧ k ≤ 4 := by
  match k with
  | 0 => simp [degExcess, choose3, choose2] at he
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => simp [degExcess, choose3, choose2] at he
  | 6 => simp [degExcess, choose3, choose2] at he
  | 7 => simp [degExcess, choose3, choose2] at he
  | 8 => simp [degExcess, choose3, choose2] at he
  | 9 => simp [degExcess, choose3] at he
  | _ + 10 => omega

/-- Complement neighborhood expansion: for any 3 distinct vertices `a1, a2, a3`,
    their complement neighborhoods outside `{a1, a2, a3}` sum to at least `5`. -/
theorem complement_expansion_sum (G : Graph10) (hG : IsSimple10 G) (hfree : K33Free G)
    (a1 a2 a3 : Fin 10) (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    5 ≤ (allFin10.filter (fun b => decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && complement G a1 b)).length +
        (allFin10.filter (fun b => decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && complement G a2 b)).length +
        (allFin10.filter (fun b => decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && complement G a3 b)).length := by
  let H := complement G
  have hcn := k33Free_commonNeighbors3_le_two hG hfree a1 a2 a3 h12 h13 h23
  have hpt : ∀ b ∈ allFin10,
      1 ≤ (if b == a1 then 1 else 0) +
          (if b == a2 then 1 else 0) +
          (if b == a3 then 1 else 0) +
          (if G a1 b && G a2 b && G a3 b then 1 else 0) +
          (if decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && H a1 b then 1 else 0) +
          (if decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && H a2 b then 1 else 0) +
          (if decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && H a3 b then 1 else 0) := by
    intro b _
    by_cases hb1 : b = a1
    · subst hb1; simp; omega
    · by_cases hb2 : b = a2
      · subst hb2; simp; omega
      · by_cases hb3 : b = a3
        · subst hb3; simp; omega
        · have hout : decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) = true :=
            decide_eq_true ⟨hb1, hb2, hb3⟩
          have h1 : a1 ≠ b := fun h => hb1 h.symm
          have h2 : a2 ≠ b := fun h => hb2 h.symm
          have h3 : a3 ≠ b := fun h => hb3 h.symm
          cases g1 : G a1 b <;> cases g2 : G a2 b <;> cases g3 : G a3 b <;>
            simp [H, complement, hout, h1, h2, h3, g1, g2, g3]
  have hsum := sumNat_map_le allFin10 (fun _ => 1) _ hpt
  rw [sumNat_map_const, length_allFin10] at hsum
  simp only [Nat.one_mul] at hsum
  repeat rw [sumNat_map_add] at hsum
  have hsing : ∀ x : Fin 10, sumNat (allFin10.map (fun b => if b == x then 1 else 0)) = 1 := by
    have hall : allFin10.all (fun x => sumNat (allFin10.map (fun b => if b == x then 1 else 0)) == 1) = true := by
      decide
    intro x
    exact beq_iff_eq.mp (List.all_eq_true.mp hall x (mem_allFin10 x))
  rw [hsing a1, hsing a2, hsing a3] at hsum
  rw [← filter_length_eq_sumNat, ← filter_length_eq_sumNat,
      ← filter_length_eq_sumNat, ← filter_length_eq_sumNat] at hsum
  dsimp only [H] at hsum
  change 10 ≤ 1 + 1 + 1 + (commonNeighbors3 G a1 a2 a3).length +
    (allFin10.filter (fun b => decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && complement G a1 b)).length +
    (allFin10.filter (fun b => decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && complement G a2 b)).length +
    (allFin10.filter (fun b => decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && complement G a3 b)).length at hsum
  omega

theorem deg_out_le_sub_one (H : Graph10) (x y z : Fin 10)
    (hadj : H x y = true) :
    (allFin10.filter (fun b => decide (b ≠ x ∧ b ≠ y ∧ b ≠ z) && H x b)).length + 1 ≤ degree H x := by
  unfold degree
  rw [filter_length_eq_sumNat, filter_length_eq_sumNat]
  have hpt : ∀ b ∈ allFin10,
      (if decide (b ≠ x ∧ b ≠ y ∧ b ≠ z) && H x b then 1 else 0) + (if b == y then 1 else 0) ≤
      (if H x b then 1 else 0) := by
    intro b _
    by_cases hby : b = y
    · subst hby
      simp [hadj]
    · simp only [beq_iff_eq, hby, ↓reduceIte, Nat.add_zero]
      cases H x b <;> cases decide (b ≠ x ∧ b ≠ y ∧ b ≠ z) <;> simp
  have hsum := sumNat_map_le allFin10 _ _ hpt
  rw [sumNat_map_add] at hsum
  have hsing : sumNat (allFin10.map (fun b => if b == y then 1 else 0)) = 1 := by
    have hall : allFin10.all (fun w => sumNat (allFin10.map (fun b => if b == w then 1 else 0)) == 1) = true := by
      decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall y (mem_allFin10 y))
  rw [hsing] at hsum
  exact hsum

theorem deg_out_le_sub_two (H : Graph10) (x y z : Fin 10)
    (hyz : y ≠ z) (hadj1 : H x y = true) (hadj2 : H x z = true) :
    (allFin10.filter (fun b => decide (b ≠ x ∧ b ≠ y ∧ b ≠ z) && H x b)).length + 2 ≤ degree H x := by
  unfold degree
  rw [filter_length_eq_sumNat, filter_length_eq_sumNat]
  have hpt : ∀ b ∈ allFin10,
      (if decide (b ≠ x ∧ b ≠ y ∧ b ≠ z) && H x b then 1 else 0) +
      (if b == y then 1 else 0) + (if b == z then 1 else 0) ≤
      (if H x b then 1 else 0) := by
    intro b _
    by_cases hby : b = y
    · subst hby
      have hne : (b == z) = false := beq_false_of_ne hyz
      simp [hadj1, hne]
    · by_cases hbz : b = z
      · subst hbz
        have hne : (b == y) = false := beq_false_of_ne (fun h => hyz h.symm)
        simp [hadj2, hne]
      · simp only [beq_iff_eq, hby, hbz, ↓reduceIte, Nat.add_zero]
        cases H x b <;> cases decide (b ≠ x ∧ b ≠ y ∧ b ≠ z) <;> simp
  have hsum := sumNat_map_le allFin10 _ _ hpt
  rw [sumNat_map_add, sumNat_map_add] at hsum
  have hsing : ∀ w : Fin 10, sumNat (allFin10.map (fun b => if b == w then 1 else 0)) = 1 := by
    have hall : allFin10.all (fun w => sumNat (allFin10.map (fun b => if b == w then 1 else 0)) == 1) = true := by
      decide
    intro w
    exact beq_iff_eq.mp (List.all_eq_true.mp hall w (mem_allFin10 w))
  rw [hsing y, hsing z] at hsum
  omega

theorem deg_out_perm2 (H : Graph10) (a1 a2 a3 : Fin 10) :
    (allFin10.filter (fun b => decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && H a2 b)).length =
    (allFin10.filter (fun b => decide (b ≠ a2 ∧ b ≠ a1 ∧ b ≠ a3) && H a2 b)).length := by
  congr 1
  apply List.filter_congr
  intro b _
  by_cases h1 : b = a1 <;> by_cases h2 : b = a2 <;> by_cases h3 : b = a3 <;> simp [h1, h2, h3]

theorem deg_out_perm3 (H : Graph10) (a1 a2 a3 : Fin 10) :
    (allFin10.filter (fun b => decide (b ≠ a1 ∧ b ≠ a2 ∧ b ≠ a3) && H a3 b)).length =
    (allFin10.filter (fun b => decide (b ≠ a3 ∧ b ≠ a1 ∧ b ≠ a2) && H a3 b)).length := by
  congr 1
  apply List.filter_congr
  intro b _
  by_cases h1 : b = a1 <;> by_cases h2 : b = a2 <;> by_cases h3 : b = a3 <;> simp [h1, h2, h3]

theorem exists_neighbor_of_degree_pos (H : Graph10) (v : Fin 10) (hpos : 1 ≤ degree H v) :
    ∃ u : Fin 10, H v u = true := by
  unfold degree at hpos
  match hf : allFin10.filter (fun u => H v u) with
  | [] => simp [hf] at hpos
  | u :: _ =>
    have hmem : u ∈ allFin10.filter (fun w => H v w) := hf ▸ List.mem_cons_self ..
    exact ⟨u, (List.mem_filter.mp hmem).2⟩

theorem exists_two_neighbors_of_degree_ge_two (H : Graph10) (v : Fin 10) (hge : 2 ≤ degree H v) :
    ∃ u w : Fin 10, u ≠ w ∧ H v u = true ∧ H v w = true := by
  unfold degree at hge
  have hnodup : (allFin10.filter (fun u => H v u)).Nodup := nodup_allFin10.filter _
  match hf : allFin10.filter (fun u => H v u) with
  | [] => simp [hf] at hge
  | [_] => simp [hf] at hge
  | u :: w :: rest =>
    rw [hf] at hnodup
    have hnot : u ∉ w :: rest := (List.nodup_cons.mp hnodup).1
    have huw : u ≠ w := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hmu : u ∈ allFin10.filter (fun z => H v z) := hf ▸ List.mem_cons_self ..
    have hmw : w ∈ allFin10.filter (fun z => H v z) :=
      hf ▸ List.mem_cons_of_mem u (List.mem_cons_self ..)
    exact ⟨u, w, huw, (List.mem_filter.mp hmu).2, (List.mem_filter.mp hmw).2⟩

theorem exists_other_neighbor_of_degree_ge_two (H : Graph10) (v x : Fin 10)
    (hge : 2 ≤ degree H v) :
    ∃ w : Fin 10, w ≠ x ∧ H v w = true := by
  rcases exists_two_neighbors_of_degree_ge_two H v hge with ⟨u, w, huw, hvu, hvw⟩
  by_cases hux : u = x
  · exact ⟨w, fun h => huw (hux.trans h.symm), hvw⟩
  · exact ⟨u, hux, hvu⟩

/-- Upper bound: every simple `K_{3,3}`-free graph on `Fin 10` has at most `30` edges. -/
theorem ex_10_K33_le_30 (G : Graph10) (hG : IsSimple10 G) (hfree : K33Free G) :
    edgeCount G ≤ 30 := by
  by_cases hle : edgeCount G ≤ 30
  · exact hle
  · exfalso
    let H := complement G
    have hH : IsSimple10 H := complement_isSimple hG
    have hsumH : sumNat (allFin10.map (fun v => degree H v)) ≤ 28 := by
      have htot := sum_complement_degrees G hG
      change sumNat (allFin10.map (fun v => degree H v)) + 2 * edgeCount G = 90 at htot
      omega
    have hkst := kst_triple_bound G hG hfree
    have hdeg_le9 : ∀ v : Fin 10, degree H v ≤ 9 := by
      intro v
      have h := degree_add_complement G hG v
      change degree G v + degree H v = 9 at h
      omega
    have hdeg_G_eq : ∀ v : Fin 10, degree G v = 9 - degree H v := by
      intro v
      have h := degree_add_complement G hG v
      change degree G v + degree H v = 9 at h
      omega
    have hexcess_sum : sumNat (allFin10.map (fun v => degExcess (degree H v))) ≤ 10 := by
      have hcomb :
          sumNat (allFin10.map (fun v => choose3 (9 - degree H v) + 15 * degree H v)) =
          sumNat (allFin10.map (fun v => 65 + degExcess (degree H v))) := by
        apply sumNat_map_eq
        intro v _
        exact degExcess_eq (degree H v) (hdeg_le9 v)
      rw [sumNat_map_add, sumNat_map_mul_left, sumNat_map_add,
          sumNat_map_const, length_allFin10] at hcomb
      change sumNat (allFin10.map (degree H)) ≤ 28 at hsumH
      have hkst' : sumNat (allFin10.map (fun v => choose3 (9 - degree H v))) ≤ 240 := by
        have heq : sumNat (allFin10.map (fun v => choose3 (degree G v))) =
            sumNat (allFin10.map (fun v => choose3 (9 - degree H v))) := by
          apply sumNat_map_eq
          intro v _
          rw [hdeg_G_eq v]
        rw [← heq]
        exact hkst
      omega
    have hdeg_band : ∀ v : Fin 10, 1 ≤ degree H v ∧ degree H v ≤ 4 := by
      intro v
      have hv_le : degExcess (degree H v) ≤ 10 :=
        Nat.le_trans (elem_le_sumNat_map allFin10 (fun w => degExcess (degree H w)) (mem_allFin10 v))
          hexcess_sum
      exact degExcess_le_10_bounds (degree H v) (hdeg_le9 v) hv_le
    let n1 := (allFin10.filter (fun v => degree H v == 1)).length
    let n2 := (allFin10.filter (fun v => degree H v == 2)).length
    let n3 := (allFin10.filter (fun v => degree H v == 3)).length
    let n4 := (allFin10.filter (fun v => degree H v == 4)).length
    have hcount_sum : n1 + n2 + n3 + n4 = 10 := by
      dsimp only [n1, n2, n3, n4]
      repeat rw [filter_length_eq_sumNat]
      repeat rw [← sumNat_map_add]
      rw [sumNat_map_eq allFin10 _ (fun _ => 1) (by
        intro v _
        have ⟨h1, h4⟩ := hdeg_band v
        have hcases : degree H v = 1 ∨ degree H v = 2 ∨ degree H v = 3 ∨ degree H v = 4 := by omega
        rcases hcases with hv | hv | hv | hv <;> simp [hv])]
      rw [sumNat_map_const, length_allFin10]
    have hdeg_lin : n1 + 2 * n2 + 3 * n3 + 4 * n4 ≤ 28 := by
      have heq : sumNat (allFin10.map (fun v => degree H v)) = n1 + 2 * n2 + 3 * n3 + 4 * n4 := by
        dsimp only [n1, n2, n3, n4]
        repeat rw [filter_length_eq_sumNat]
        repeat rw [← sumNat_map_mul_left]
        repeat rw [← sumNat_map_add]
        apply sumNat_map_eq
        intro v _
        have ⟨h1, h4⟩ := hdeg_band v
        have hcases : degree H v = 1 ∨ degree H v = 2 ∨ degree H v = 3 ∨ degree H v = 4 := by omega
        rcases hcases with hv | hv | hv | hv <;> simp [hv]
      omega
    have hexcess_lin : 6 * n1 + 5 * n4 ≤ 10 := by
      have heq : sumNat (allFin10.map (fun v => degExcess (degree H v))) = 6 * n1 + 5 * n4 := by
        dsimp only [n1, n4]
        repeat rw [filter_length_eq_sumNat]
        repeat rw [← sumNat_map_mul_left]
        rw [← sumNat_map_add]
        apply sumNat_map_eq
        intro v _
        have ⟨h1, h4⟩ := hdeg_band v
        have hcases : degree H v = 1 ∨ degree H v = 2 ∨ degree H v = 3 ∨ degree H v = 4 := by omega
        rcases hcases with hv | hv | hv | hv <;> simp [hv, degExcess, choose3, choose2]
      omega
    have hne_of_H : ∀ x y, H x y = true → x ≠ y := by
      intro x y hxy heq
      subst heq
      rw [hH.1 x] at hxy
      cases hxy
    by_cases hn1 : 1 ≤ n1
    · -- Subcase A: `n1 = 1`, `n4 = 0`, all vertices have `degree H ≤ 3`.
      have hdeg_le3 : ∀ w : Fin 10, degree H w ≤ 3 := by
        intro w
        have ⟨_, h4⟩ := hdeg_band w
        by_cases hw4 : degree H w = 4
        · have hmem : w ∈ allFin10.filter (fun z => degree H z == 4) := by
            rw [List.mem_filter]
            exact ⟨mem_allFin10 w, by simp [hw4]⟩
          have hpos : 1 ≤ n4 := by
            dsimp only [n4]
            cases hf : allFin10.filter (fun z => degree H z == 4) with
            | nil => rw [hf] at hmem; cases hmem
            | cons _ _ => simp
          omega
        · omega
      match hfilt1 : allFin10.filter (fun z => degree H z == 1) with
      | [] =>
        have : n1 = 0 := by dsimp only [n1]; rw [hfilt1]; rfl
        omega
      | v :: _ =>
        have hv_mem : v ∈ allFin10.filter (fun z => degree H z == 1) := hfilt1 ▸ List.mem_cons_self ..
        have hv1 : degree H v = 1 := beq_iff_eq.mp (List.mem_filter.mp hv_mem).2
        rcases exists_neighbor_of_degree_pos H v (by omega) with ⟨u, hvu⟩
        have hvu_ne : v ≠ u := hne_of_H v u hvu
        have huv : H u v = true := (hH.2 v u) ▸ hvu
        have hu_ge2 : 2 ≤ degree H u := by
          have ⟨hu1, _⟩ := hdeg_band u
          by_cases hdeg_u1 : degree H u = 1
          · have hu_mem : u ∈ allFin10.filter (fun z => degree H z == 1) := by
              rw [List.mem_filter]
              exact ⟨mem_allFin10 u, by simp [hdeg_u1]⟩
            have hge2 : 2 ≤ n1 := by
              dsimp only [n1]
              rw [hfilt1] at hu_mem ⊢
              cases hu_mem with
              | head => exact absurd rfl hvu_ne
              | tail _ hmem_t =>
                cases hmem_t with
                | head => simp
                | tail _ _ => simp
            omega
          · omega
        rcases exists_other_neighbor_of_degree_ge_two H u v hu_ge2 with ⟨w, hwv, huw⟩
        have huw_ne : u ≠ w := hne_of_H u w huw
        have hvw_ne : v ≠ w := fun h => hwv h.symm
        have hwu : H w u = true := (hH.2 u w) ▸ huw
        have hexp := complement_expansion_sum G hG hfree v u w hvu_ne hvw_ne huw_ne
        have hv_out := deg_out_le_sub_one H v u w hvu
        have hu_out := deg_out_le_sub_two H u v w hvw_ne huv huw
        have hw_out := deg_out_le_sub_one H w u v hwu
        rw [deg_out_perm2 H v u w] at hexp
        have hw_perm :
            (allFin10.filter (fun b => decide (b ≠ v ∧ b ≠ u ∧ b ≠ w) && H w b)).length =
            (allFin10.filter (fun b => decide (b ≠ w ∧ b ≠ u ∧ b ≠ v) && H w b)).length := by
          congr 1
          apply List.filter_congr
          intro b _
          by_cases h1 : b = v <;> by_cases h2 : b = u <;> by_cases h3 : b = w <;> simp [h1, h2, h3]
        rw [hw_perm] at hexp
        have hu3 := hdeg_le3 u
        have hw3 := hdeg_le3 w
        change 5 ≤ (allFin10.filter (fun b => decide (b ≠ v ∧ b ≠ u ∧ b ≠ w) && H v b)).length +
          (allFin10.filter (fun b => decide (b ≠ u ∧ b ≠ v ∧ b ≠ w) && H u b)).length +
          (allFin10.filter (fun b => decide (b ≠ w ∧ b ≠ u ∧ b ≠ v) && H w b)).length at hexp
        omega
    · -- Subcase B: `n1 = 0`, so every vertex has `2 ≤ degree H ≤ 4`, `n4 ≤ 2`, and `n2 ≥ n4 + 2`.
      have hn2_gt_n4 : n4 < n2 := by omega
      have hdeg2_has_deg4 : ∀ v : Fin 10, degree H v = 2 →
          ∃ z : Fin 10, H v z = true ∧ degree H z = 4 := by
        intro v hv2
        rcases exists_two_neighbors_of_degree_ge_two H v (by omega) with ⟨u, w, huw, hvu, hvw⟩
        have hvu_ne : v ≠ u := hne_of_H v u hvu
        have hvw_ne : v ≠ w := hne_of_H v w hvw
        have huv : H u v = true := (hH.2 v u) ▸ hvu
        have hwu : H w v = true := (hH.2 v w) ▸ hvw
        have hexp := complement_expansion_sum G hG hfree v u w hvu_ne hvw_ne huw
        have hv_out := deg_out_le_sub_two H v u w huw hvu hvw
        have hu_out := deg_out_le_sub_one H u v w huv
        have hw_out := deg_out_le_sub_one H w v u hwu
        rw [deg_out_perm2 H v u w, deg_out_perm3 H v u w] at hexp
        have hu4 := (hdeg_band u).2
        have hw4 := (hdeg_band w).2
        change 5 ≤ (allFin10.filter (fun b => decide (b ≠ v ∧ b ≠ u ∧ b ≠ w) && H v b)).length +
          (allFin10.filter (fun b => decide (b ≠ u ∧ b ≠ v ∧ b ≠ w) && H u b)).length +
          (allFin10.filter (fun b => decide (b ≠ w ∧ b ≠ v ∧ b ≠ u) && H w b)).length at hexp
        by_cases hu_eq4 : degree H u = 4
        · exact ⟨u, hvu, hu_eq4⟩
        · exact ⟨w, hvw, by omega⟩
      let V2 := allFin10.filter (fun v => degree H v == 2)
      let V4 := allFin10.filter (fun v => degree H v == 4)
      let pick4 : Fin 10 → Fin 10 := fun v =>
        match allFin10.find? (fun z => H v z && (degree H z == 4)) with
        | some z => z
        | none => v
      have hpick4 : ∀ v ∈ V2, H v (pick4 v) = true ∧ pick4 v ∈ V4 := by
        intro v hv
        have hv2 : degree H v = 2 := beq_iff_eq.mp (List.mem_filter.mp hv).2
        rcases hdeg2_has_deg4 v hv2 with ⟨z0, hvz0, hz04⟩
        dsimp only [pick4]
        match hfind : allFin10.find? (fun z => H v z && (degree H z == 4)) with
        | some z =>
          have hcond := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          exact ⟨hcond.1, List.mem_filter.mpr ⟨mem_allFin10 z, by simp [hcond.2]⟩⟩
        | none =>
          have hnone := List.find?_eq_none.mp hfind z0 (mem_allFin10 z0)
          simp [hvz0, hz04] at hnone
      have hnot_inj : ¬ (∀ v1 ∈ V2, ∀ v2 ∈ V2, pick4 v1 = pick4 v2 → v1 = v2) := by
        intro hinj
        have hle_card := nodup_inj_card_le V2 V4 pick4 (nodup_allFin10.filter _)
          (fun v hv => (hpick4 v hv).2) hinj
        exact Nat.not_le_of_gt hn2_gt_n4 hle_card
      have hexists_pair : ∃ v1 ∈ V2, ∃ v2 ∈ V2, v1 ≠ v2 ∧ pick4 v1 = pick4 v2 := by
        apply Classical.byContradiction
        intro hno
        apply hnot_inj
        intro v1 hv1 v2 hv2 heq
        apply Classical.byContradiction
        intro hne
        exact hno ⟨v1, hv1, v2, hv2, hne, heq⟩
      rcases hexists_pair with ⟨v1, hv1, v2, hv2, hv12, heq⟩
      let z := pick4 v1
      have hv1_deg : degree H v1 = 2 := beq_iff_eq.mp (List.mem_filter.mp hv1).2
      have hv2_deg : degree H v2 = 2 := beq_iff_eq.mp (List.mem_filter.mp hv2).2
      have hv1z : H v1 z = true := (hpick4 v1 hv1).1
      have hv2z : H v2 z = true := by
        have h := (hpick4 v2 hv2).1
        rw [← heq] at h
        exact h
      have hz_deg : degree H z = 4 := beq_iff_eq.mp (List.mem_filter.mp (hpick4 v1 hv1).2).2
      have hv1z_ne : v1 ≠ z := hne_of_H v1 z hv1z
      have hv2z_ne : v2 ≠ z := hne_of_H v2 z hv2z
      have hzv1 : H z v1 = true := (hH.2 v1 z) ▸ hv1z
      have hzv2 : H z v2 = true := (hH.2 v2 z) ▸ hv2z
      have hexp := complement_expansion_sum G hG hfree v1 v2 z hv12 hv1z_ne hv2z_ne
      have hv1_out := deg_out_le_sub_one H v1 z v2 hv1z
      have hv2_out := deg_out_le_sub_one H v2 z v1 hv2z
      have hz_out := deg_out_le_sub_two H z v1 v2 hv12 hzv1 hzv2
      have hp1 :
          (allFin10.filter (fun b => decide (b ≠ v1 ∧ b ≠ v2 ∧ b ≠ z) && H v1 b)).length =
          (allFin10.filter (fun b => decide (b ≠ v1 ∧ b ≠ z ∧ b ≠ v2) && H v1 b)).length := by
        congr 1; apply List.filter_congr; intro b _
        by_cases h1 : b = v1 <;> by_cases h2 : b = v2 <;> by_cases h3 : b = z <;> simp [h1, h2, h3]
      have hp2 :
          (allFin10.filter (fun b => decide (b ≠ v1 ∧ b ≠ v2 ∧ b ≠ z) && H v2 b)).length =
          (allFin10.filter (fun b => decide (b ≠ v2 ∧ b ≠ z ∧ b ≠ v1) && H v2 b)).length := by
        congr 1; apply List.filter_congr; intro b _
        by_cases h1 : b = v1 <;> by_cases h2 : b = v2 <;> by_cases h3 : b = z <;> simp [h1, h2, h3]
      rw [hp1, hp2, deg_out_perm3 H v1 v2 z] at hexp
      change 5 ≤ (allFin10.filter (fun b => decide (b ≠ v1 ∧ b ≠ z ∧ b ≠ v2) && H v1 b)).length +
        (allFin10.filter (fun b => decide (b ≠ v2 ∧ b ≠ z ∧ b ≠ v1) && H v2 b)).length +
        (allFin10.filter (fun b => decide (b ≠ z ∧ b ≠ v1 ∧ b ≠ v2) && H z b)).length at hexp
      omega

/-! ### 6. Main Exact Extremal Theorem: `ex(10; K_{3,3}) = 30` -/

/-- Exact Turán extremal number for `K_{3,3}` at `n = 10`:
    `ex(10; K_{3,3}) = 30`, achieved by `petersenComplement` (verified by `decide`)
    and bounded above by `30` for all simple `K_{3,3}`-free graphs on `Fin 10`. -/
theorem ex_10_K33_eq_30 :
    (∃ G : Graph10, IsSimple10 G ∧ K33Free G ∧ edgeCount G = 30) ∧
    (∀ G : Graph10, IsSimple10 G → K33Free G → edgeCount G ≤ 30) :=
  ⟨ex_10_K33_ge_30, ex_10_K33_le_30⟩

#print axioms petersen_properties_by_decide
#print axioms petersenComplement_witness_by_decide
#print axioms ex_10_K33_ge_30
#print axioms ex_10_K33_le_30
#print axioms ex_10_K33_eq_30

end FormalConjectures.ErdosProblems.Erdos714
