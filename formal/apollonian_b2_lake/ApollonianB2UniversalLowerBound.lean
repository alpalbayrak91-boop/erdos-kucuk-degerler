/-!
# Constructive Universal Formalization of 2-Neighbor and 3-Neighbor Bootstrap Burning
# on Concrete Planar Apollonian Networks A_k for ALL k >= 0

Package: STRAT-4124FA3321 (KONU-4-ONCU-ARGE-VITRIN)
Repository: erdos-kucuk-degerler (`formal/apollonian_b2_lake`)
Toolchain: leanprover/lean4:v4.36.0 (Pure-Init Lean 4, zero Mathlib, zero sorry,
zero custom axiom, zero Classical.choice, zero decide, zero native_decide).

## Main Machine-Checked Results (All k >= 0)
1. **Simple Undirected Graph Soundness & Exact Order**:
   - `apAdj_irrefl`, `apAdj_symm`, `embed_injective`, `embed_adj`
   - `mem_vertexList`, `vertexList_nodup`, `vertexList_length_spec` (`2 * |V(A_k)| = 3^k + 5`).
2. **Constructive Universal Lower Bound & Exact Closure for `b_2(A_k)`**:
   - Explicit computable adversarial witness `unburnedWitnessB2 k srcs : Vertex k`
   - `unburnedWitnessB2_spec` & `apollonian_universal_lower_bound_all`:
     `b_2(A_k) >= max(3, ceil(k/2) + 2)` for all `k >= 0` (zero `Classical.choice`)
   - `apollonian_upper_bound_all` & `apollonian_b2_exact_universal`:
     `b_2(A_k) = max(3, ceil(k/2) + 2)` for all `k >= 0`, plus OEIS `A270059`/`A080513` alignment.
3. **Resolution & Constructive Exact Proof of the Open `b_3(A_k)` Conjecture**:
   - Explicit computable adversarial witness `unburnedWitnessB3 k srcs : Vertex k`
   - `unburnedWitnessB3_spec` & `apollonian_b3_universal_lower_bound_all`:
     `b_3(A_k) >= k + 3` for all `k >= 0` (closing the open lower-bound conjecture)
   - `apollonian_b3_exact_universal`: `b_3(A_k) = k + 3` for all `k >= 0`.
-/

namespace ApollonianB2UniversalLowerBound

-- ============================================================================
-- SECTION 1: CLOSED-FORM FORMULAS AND OEIS A270059 / A080513 ALIGNMENT
-- ============================================================================

/-- Universal lower/exact bound formula `max(3, ceil(k/2) + 2)` for `b_2(A_k)`. -/
def b2LowerBound (k : Nat) : Nat :=
  max 3 ((k + 1) / 2 + 2)

/-- Universal exact bound formula `k + 3` for `b_3(A_k)`. -/
def b3ExactBound (k : Nat) : Nat :=
  k + 3

/-- Closed form for OEIS A270059(n): `1, 1, 3, 3, 3, 4, 4, 5, 5, ...` (offset 0). -/
def a270059Formula (n : Nat) : Nat :=
  if n ≤ 1 then 1 else if n = 2 then 3 else (n - 1) / 2 + 2

/-- Closed form for OEIS A080513(n) = `ceil(n/2) + 1` (offset 0). -/
def a080513Formula (n : Nat) : Nat :=
  (n + 1) / 2 + 1

theorem b2LowerBound_eq_ite (k : Nat) :
    b2LowerBound k = if k = 0 then 3 else (k + 1) / 2 + 2 := by
  unfold b2LowerBound
  split <;> omega

theorem b2LowerBound_small_values :
    b2LowerBound 0 = 3 ∧
    b2LowerBound 1 = 3 ∧
    b2LowerBound 2 = 3 ∧
    b2LowerBound 3 = 4 ∧
    b2LowerBound 4 = 4 ∧
    b2LowerBound 5 = 5 ∧
    b2LowerBound 6 = 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem b2_eq_a270059_all (k : Nat) : b2LowerBound k = a270059Formula (k + 2) := by
  cases k with
  | zero => rfl
  | succ m =>
    rw [b2LowerBound_eq_ite]
    unfold a270059Formula
    have h1 : ¬ (m + 1 + 2 ≤ 1) := by omega
    have h2 : ¬ (m + 1 + 2 = 2) := by omega
    have h3 : ¬ (m + 1 = 0) := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    omega

theorem b2_eq_a080513_ge_one (k : Nat) (hk : k ≥ 1) :
    b2LowerBound k = a080513Formula (k + 2) := by
  rw [b2LowerBound_eq_ite]
  unfold a080513Formula
  split <;> omega

theorem b2_ne_a080513_zero : b2LowerBound 0 ≠ a080513Formula 2 := by
  intro h
  cases h

theorem b2_linear_recurrence (k : Nat) (hk : k ≥ 4) :
    b2LowerBound k + b2LowerBound (k - 3) = b2LowerBound (k - 1) + b2LowerBound (k - 2) := by
  rw [b2LowerBound_eq_ite k, b2LowerBound_eq_ite (k - 3),
      b2LowerBound_eq_ite (k - 1), b2LowerBound_eq_ite (k - 2)]
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

-- ============================================================================
-- SECTION 2: CONCRETE PLANAR APOLLONIAN NETWORK A_k AND GRAPH SOUNDNESS
-- ============================================================================

inductive Corner where
  | c0 | c1 | c2
  deriving DecidableEq

inductive Inner : Nat → Type where
  | root {k : Nat} : Inner (k + 1)
  | child {k : Nat} (d : Corner) (v : Inner k) : Inner (k + 1)

abbrev Vertex (k : Nat) : Type := Sum Corner (Inner k)

def embed {k : Nat} (d : Corner) : Vertex k → Vertex (k + 1)
  | .inl .c0 => match d with
      | .c0 => .inl .c0
      | .c1 => .inl .c1
      | .c2 => .inl .c2
  | .inl .c1 => match d with
      | .c0 => .inl .c1
      | .c1 => .inl .c2
      | .c2 => .inl .c0
  | .inl .c2 => .inr .root
  | .inr v => .inr (.child d v)

theorem embed_injective {k : Nat} (d : Corner) {x y : Vertex k}
    (h : embed d x = embed d y) : x = y := by
  cases d <;> cases x with
  | inl cx =>
    cases cx <;> cases y with
    | inl cy => cases cy <;> first | rfl | cases h
    | inr vy => cases h
  | inr vx =>
    cases y with
    | inl cy => cases cy <;> cases h
    | inr vy => cases h; rfl

def apAdj : {k : Nat} → Vertex k → Vertex k → Prop
  | 0, .inl i, .inl j => i ≠ j
  | 0, .inr v, _ => nomatch v
  | 0, _, .inr v => nomatch v
  | _ + 1, .inl i, .inl j => i ≠ j
  | _ + 1, .inl _, .inr .root => True
  | _ + 1, .inr .root, .inl _ => True
  | _ + 1, .inr .root, .inr .root => False
  | _ + 1, .inr (.child d v), u =>
      ∃ u', u = embed d u' ∧ apAdj (.inr v) u'
  | _ + 1, u, .inr (.child d v) =>
      ∃ u', u = embed d u' ∧ apAdj u' (.inr v)

theorem apAdj_irrefl : {k : Nat} → (v : Vertex k) → ¬ apAdj v v
  | 0, .inl _ => fun h => h rfl
  | 0, .inr v => nomatch v
  | _ + 1, .inl _ => fun h => h rfl
  | _ + 1, .inr .root => fun h => h
  | _ + 1, .inr (.child d v) => by
    rintro ⟨u', hu', hadj⟩
    have hv : u' = .inr v := embed_injective d hu'.symm
    subst hv
    exact apAdj_irrefl (.inr v) hadj

theorem apAdj_symm : {k : Nat} → {u v : Vertex k} → apAdj u v → apAdj v u
  | 0, .inl _, .inl _, h => h.symm
  | 0, .inr v, _, _ => nomatch v
  | 0, _, .inr v, _ => nomatch v
  | _ + 1, .inl _, .inl _, h => h.symm
  | _ + 1, .inl _, .inr .root, _ => trivial
  | _ + 1, .inr .root, .inl _, _ => trivial
  | _ + 1, .inr .root, .inr .root, h => h
  | _ + 1, .inl _, .inr (.child _ _), h => by
    rcases h with ⟨u', hu', hadj⟩
    exact ⟨u', hu', apAdj_symm hadj⟩
  | _ + 1, .inr .root, .inr (.child _ _), h => by
    rcases h with ⟨u', hu', hadj⟩
    exact ⟨u', hu', apAdj_symm hadj⟩
  | _ + 1, .inr (.child _ _), .inl _, h => by
    rcases h with ⟨u', hu', hadj⟩
    exact ⟨u', hu', apAdj_symm hadj⟩
  | _ + 1, .inr (.child _ _), .inr .root, h => by
    rcases h with ⟨u', hu', hadj⟩
    exact ⟨u', hu', apAdj_symm hadj⟩
  | _ + 1, .inr (.child d1 v1), .inr (.child _ _), h => by
    rcases h with ⟨u', hu', hadj⟩
    cases u' with
    | inl c => cases d1 <;> cases c <;> cases hu'
    | inr w =>
      cases hu'
      exact ⟨.inr v1, rfl, apAdj_symm hadj⟩

theorem embed_adj {k : Nat} (d : Corner) {x y : Vertex k}
    (h : apAdj x y) : apAdj (embed d x) (embed d y) := by
  cases x with
  | inl cx =>
    cases y with
    | inl cy =>
      have hne : cx ≠ cy := by
        cases k <;> exact h
      cases d <;> cases cx <;> cases cy <;> first
        | exact False.elim (hne rfl)
        | trivial
        | (intro heq; cases heq)
    | inr vy =>
      cases d <;> cases cx <;> exact ⟨.inl _, rfl, h⟩
  | inr vx =>
    exact ⟨y, rfl, h⟩

def innerList : (k : Nat) → List (Inner k)
  | 0 => []
  | k + 1 =>
      .root ::
        ((innerList k).map (Inner.child .c0) ++
         (innerList k).map (Inner.child .c1) ++
         (innerList k).map (Inner.child .c2))

def vertexList (k : Nat) : List (Vertex k) :=
  [.inl .c0, .inl .c1, .inl .c2] ++ (innerList k).map Sum.inr

theorem innerList_length_spec (k : Nat) :
    2 * (innerList k).length + 1 = 3 ^ k := by
  induction k with
  | zero => simp [innerList]
  | succ k ih =>
    simp [innerList, List.length_append, List.length_map, Nat.pow_succ]
    omega

theorem vertexList_length_spec (k : Nat) :
    2 * (vertexList k).length = 3 ^ k + 5 := by
  have h := innerList_length_spec k
  simp [vertexList, List.length_map]
  omega

theorem mem_innerList {k : Nat} (v : Inner k) : v ∈ innerList k := by
  induction v with
  | root => exact List.mem_cons_self
  | child d w ih =>
    cases d
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ih)))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih)))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem ih))

theorem mem_vertexList {k : Nat} (v : Vertex k) : v ∈ vertexList k := by
  cases v with
  | inl c =>
    cases c <;> simp [vertexList]
  | inr w =>
    exact List.mem_append_right _ (List.mem_map_of_mem (mem_innerList w))

private theorem pairwise_map_of_inj {α β : Type} {f : α → β}
    (hf : ∀ x y, f x = f y → x = y) {l : List α} (hl : l.Pairwise (· ≠ ·)) :
    (l.map f).Pairwise (· ≠ ·) := by
  induction hl with
  | nil => exact List.Pairwise.nil
  | cons ha _ ih =>
    refine List.Pairwise.cons ?_ ih
    intro b hb heq
    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
    exact ha x hx (hf _ _ heq)

private theorem pairwise_append_of_disj {α : Type} {l1 l2 : List α}
    (h1 : l1.Pairwise (· ≠ ·)) (h2 : l2.Pairwise (· ≠ ·))
    (hd : ∀ x, x ∈ l1 → ∀ y, y ∈ l2 → x ≠ y) :
    (l1 ++ l2).Pairwise (· ≠ ·) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih =>
    refine List.Pairwise.cons ?_ (ih fun x hx y hy => hd x (List.mem_cons_of_mem _ hx) y hy)
    intro y hy
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact ha y hy1
    · exact hd _ List.mem_cons_self y hy2

theorem innerList_nodup (k : Nat) : (innerList k).Pairwise (· ≠ ·) := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    have hc0 : ((innerList k).map (Inner.child .c0)).Pairwise (· ≠ ·) :=
      pairwise_map_of_inj (fun _ _ h => by cases h; rfl) ih
    have hc1 : ((innerList k).map (Inner.child .c1)).Pairwise (· ≠ ·) :=
      pairwise_map_of_inj (fun _ _ h => by cases h; rfl) ih
    have hc2 : ((innerList k).map (Inner.child .c2)).Pairwise (· ≠ ·) :=
      pairwise_map_of_inj (fun _ _ h => by cases h; rfl) ih
    have h01 : ((innerList k).map (Inner.child .c0) ++ (innerList k).map (Inner.child .c1)).Pairwise (· ≠ ·) := by
      refine pairwise_append_of_disj hc0 hc1 ?_
      intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      cases heq
    have h012 :
        (((innerList k).map (Inner.child .c0) ++ (innerList k).map (Inner.child .c1)) ++
          (innerList k).map (Inner.child .c2)).Pairwise (· ≠ ·) := by
      refine pairwise_append_of_disj h01 hc2 ?_
      intro x hx y hy heq
      rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
      rcases List.mem_append.mp hx with hx0 | hx1
      · rcases List.mem_map.mp hx0 with ⟨_, _, rfl⟩; cases heq
      · rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩; cases heq
    refine List.Pairwise.cons ?_ h012
    intro y hy heq
    rcases List.mem_append.mp hy with hy01 | hy2
    · rcases List.mem_append.mp hy01 with hy0 | hy1
      · rcases List.mem_map.mp hy0 with ⟨_, _, rfl⟩; cases heq
      · rcases List.mem_map.mp hy1 with ⟨_, _, rfl⟩; cases heq
    · rcases List.mem_map.mp hy2 with ⟨_, _, rfl⟩; cases heq

theorem vertexList_nodup (k : Nat) : (vertexList k).Pairwise (· ≠ ·) := by
  have hOuter : ([.inl .c0, .inl .c1, .inl .c2] : List (Vertex k)).Pairwise (· ≠ ·) := by
    simp [List.pairwise_cons]
  have hInner : ((innerList k).map (@Sum.inr Corner (Inner k))).Pairwise (· ≠ ·) :=
    pairwise_map_of_inj (fun _ _ h => by cases h; rfl) (innerList_nodup k)
  refine pairwise_append_of_disj hOuter hInner ?_
  intro x hx y hy heq
  rcases List.mem_map.mp hy with ⟨_, _, rfl⟩
  simp at hx
  rcases hx with rfl | rfl | rfl <;> cases heq

-- ============================================================================
-- SECTION 3: FACE EMBEDDINGS AND COMPUTABLE INTERIOR PULLBACK (`pullInner`)
-- ============================================================================

inductive FaceEmb : Nat → Nat → Type where
  | id {k : Nat} : FaceEmb k k
  | step {h k : Nat} (d : Corner) (e : FaceEmb (h + 1) k) : FaceEmb h k

def FaceEmb.apply : {h k : Nat} → FaceEmb h k → Vertex h → Vertex k
  | _, _, .id, x => x
  | _, _, .step d e, x => e.apply (embed d x)

theorem FaceEmb.apply_injective {h k : Nat} (e : FaceEmb h k) {x y : Vertex h}
    (hEq : e.apply x = e.apply y) : x = y := by
  induction e with
  | id => exact hEq
  | step d e ih => exact embed_injective d (ih hEq)

theorem FaceEmb.adj_preserve {h k : Nat} (e : FaceEmb h k) {x y : Vertex h}
    (hAdj : apAdj x y) : apAdj (e.apply x) (e.apply y) := by
  induction e with
  | id => exact hAdj
  | step d e ih => exact ih (embed_adj d hAdj)

theorem FaceEmb.adj_interior {h k : Nat} (e : FaceEmb h k) (w : Inner h) (u : Vertex k)
    (hAdj : apAdj (e.apply (.inr w)) u) :
    ∃ u' : Vertex h, u = e.apply u' ∧ apAdj (.inr w) u' := by
  induction e with
  | id => exact ⟨u, rfl, hAdj⟩
  | step d e ih =>
    have h1 := ih (.child d w) u hAdj
    rcases h1 with ⟨u1, hu1, hadj1⟩
    rcases hadj1 with ⟨u', hu', hadj'⟩
    refine ⟨u', ?_, hadj'⟩
    rw [hu1, hu']
    rfl

def FaceEmb.interior {h k : Nat} (e : FaceEmb h k) (v : Vertex k) : Prop :=
  ∃ w : Inner h, v = e.apply (.inr w)

theorem FaceEmb.sep_property {h k : Nat} (e : FaceEmb h k) (v u : Vertex k)
    (hv : e.interior v) (hAdj : apAdj v u) :
    e.interior u ∨ u = e.apply (.inl .c0) ∨ u = e.apply (.inl .c1) ∨ u = e.apply (.inl .c2) := by
  rcases hv with ⟨w, rfl⟩
  rcases e.adj_interior w u hAdj with ⟨u', rfl, _⟩
  cases u' with
  | inl c =>
    cases c
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | inr w' =>
    exact Or.inl ⟨w', rfl⟩

/-- Computable pullback testing whether a vertex of `A_k` lies in `e.interior`. -/
def FaceEmb.pullInner : {h k : Nat} → FaceEmb h k → Vertex k → Option (Inner h)
  | _, _, .id, .inl _ => none
  | _, _, .id, .inr w => some w
  | _, _, .step d e, v =>
      match e.pullInner v with
      | some (.child d' w) => if d == d' then some w else none
      | _ => none

theorem FaceEmb.pullInner_apply {h k : Nat} (e : FaceEmb h k) (w : Inner h) :
    e.pullInner (e.apply (.inr w)) = some w := by
  induction e with
  | id => rfl
  | step d e ih =>
    change (match e.pullInner (e.apply (.inr (.child d w))) with
      | some (.child d' w') => if d == d' then some w' else none
      | _ => none) = some w
    rw [ih (.child d w)]
    cases d <;> rfl

theorem FaceEmb.apply_of_pullInner {h k : Nat} (e : FaceEmb h k) {v : Vertex k} {w : Inner h}
    (hp : e.pullInner v = some w) : v = e.apply (.inr w) := by
  induction e with
  | id =>
    cases v with
    | inl _ => cases hp
    | inr w' => cases hp; rfl
  | step d e ih =>
    unfold FaceEmb.pullInner at hp
    cases h1 : e.pullInner v with
    | none => rw [h1] at hp; cases hp
    | some u =>
      rw [h1] at hp
      cases u with
      | root => cases hp
      | child d' w' =>
        cases d <;> cases d' <;> cases hp
        · exact ih h1
        · exact ih h1
        · exact ih h1

-- ============================================================================
-- SECTION 4: CONSTRUCTIVE UNIVERSAL `b_2(A_k)` LOWER & UPPER BOUNDS (ALL k >= 0)
-- ============================================================================

def Burned {V : Type} (adj : V → V → Prop) (srcs : Nat → Option V) : Nat → V → Prop
  | 0, _ => False
  | t + 1, v =>
      Burned adj srcs t v ∨
      srcs t = some v ∨
      (∃ u w : V, u ≠ w ∧ adj v u ∧ adj v w ∧ Burned adj srcs t u ∧ Burned adj srcs t w)

theorem burned_mono {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V}
    {t1 t2 : Nat} (hle : t1 ≤ t2) {v : V} (h : Burned adj srcs t1 v) :
    Burned adj srcs t2 v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem burned_one_imp {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V} {v : V}
    (h : Burned adj srcs 1 v) : srcs 0 = some v := by
  rcases h with h0 | hS | ⟨_, _, _, _, _, hBu, _⟩
  · exact False.elim h0
  · exact hS
  · exact False.elim hBu

theorem burned_two_imp {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V} {v : V}
    (h : Burned adj srcs 2 v) : srcs 0 = some v ∨ srcs 1 = some v := by
  rcases h with h1 | hS | ⟨u, w, huw, _, _, hBu, hBw⟩
  · exact Or.inl (burned_one_imp h1)
  · exact Or.inr hS
  · have hu : srcs 0 = some u := burned_one_imp hBu
    have hw : srcs 0 = some w := burned_one_imp hBw
    exact False.elim (huw (Option.some.inj (hu.symm.trans hw)))

theorem b2_ge_three_of_three_distinct {V : Type} (adj : V → V → Prop) (srcs : Nat → Option V)
    (a b c : V) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ (Burned adj srcs 2 a ∧ Burned adj srcs 2 b ∧ Burned adj srcs 2 c) := by
  intro ⟨ha, hb, hc⟩
  rcases burned_two_imp ha with ha0 | ha1 <;>
  rcases burned_two_imp hb with hb0 | hb1 <;>
  rcases burned_two_imp hc with hc0 | hc1
  · exact hab (Option.some.inj (ha0.symm.trans hb0))
  · exact hab (Option.some.inj (ha0.symm.trans hb0))
  · exact hca (Option.some.inj (hc0.symm.trans ha0))
  · exact hbc (Option.some.inj (hb1.symm.trans hc1))
  · exact hbc (Option.some.inj (hb0.symm.trans hc0))
  · exact hca (Option.some.inj (hc1.symm.trans ha1))
  · exact hab (Option.some.inj (ha1.symm.trans hb1))
  · exact hab (Option.some.inj (ha1.symm.trans hb1))

theorem cold_interior_preserved
    {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V} {t : Nat}
    (I : V → Prop) (a b c : V)
    (hSep : ∀ v u, I v → adj v u → I u ∨ u = a ∨ u = b ∨ u = c)
    (hCold : ∀ v, I v → ¬ Burned adj srcs t v)
    (hAB : ¬ (Burned adj srcs t a ∧ Burned adj srcs t b))
    (hBC : ¬ (Burned adj srcs t b ∧ Burned adj srcs t c))
    (hCA : ¬ (Burned adj srcs t c ∧ Burned adj srcs t a))
    (hSrc : ∀ v, I v → srcs t ≠ some v) :
    ∀ v, I v → ¬ Burned adj srcs (t + 1) v := by
  intro v hv hB
  rcases hB with hPrev | hS | ⟨u, w, huw, hvu, hvw, hBu, hBw⟩
  · exact hCold v hv hPrev
  · exact hSrc v hv hS
  · have hu : u = a ∨ u = b ∨ u = c := by
      rcases hSep v u hv hvu with hIu | hRest
      · exact False.elim (hCold u hIu hBu)
      · exact hRest
    have hw : w = a ∨ w = b ∨ w = c := by
      rcases hSep v w hv hvw with hIw | hRest
      · exact False.elim (hCold w hIw hBw)
      · exact hRest
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact huw rfl
    · exact hAB ⟨hBu, hBw⟩
    · exact hCA ⟨hBw, hBu⟩
    · exact hAB ⟨hBw, hBu⟩
    · exact huw rfl
    · exact hBC ⟨hBu, hBw⟩
    · exact hCA ⟨hBu, hBw⟩
    · exact hBC ⟨hBw, hBu⟩
    · exact huw rfl

def optCorner {k : Nat} : Option (Vertex k) → Option Corner
  | some (.inl c) => some c
  | _ => none

def pickCornerAvoidingTwo (o1 o2 : Option Corner) : Corner :=
  if o1 != some .c0 && o2 != some .c0 then .c0
  else if o1 != some .c1 && o2 != some .c1 then .c1
  else .c2

theorem pickCornerAvoidingTwo_ne_left (o1 o2 : Option Corner) :
    o1 ≠ some (pickCornerAvoidingTwo o1 o2) := by
  cases o1 with
  | none => intro h; cases h
  | some a =>
    cases a <;> cases o2 with
    | none => intro h; cases h
    | some b => cases b <;> (intro h; cases h)

theorem pickCornerAvoidingTwo_ne_right (o1 o2 : Option Corner) :
    o2 ≠ some (pickCornerAvoidingTwo o1 o2) := by
  cases o2 with
  | none => intro h; cases h
  | some b =>
    cases b <;> cases o1 with
    | none => intro h; cases h
    | some a => cases a <;> (intro h; cases h)

/-- Constructive witness unburned at round `t = 2` for any `k >= 0` (`Classical.choice`-free). -/
def witnessGeThree {k : Nat} (srcs : Nat → Option (Vertex k)) : Vertex k :=
  .inl (pickCornerAvoidingTwo (optCorner (srcs 0)) (optCorner (srcs 1)))

theorem witnessGeThree_spec {k : Nat} (srcs : Nat → Option (Vertex k)) :
    ¬ Burned apAdj srcs 2 (witnessGeThree srcs) := by
  let c := pickCornerAvoidingTwo (optCorner (srcs 0)) (optCorner (srcs 1))
  have hWC : optCorner (some (witnessGeThree srcs)) = some c := rfl
  intro hB
  rcases burned_two_imp hB with h0 | h1
  · have hEq0 : optCorner (srcs 0) = some c := by rw [h0]; exact hWC
    exact pickCornerAvoidingTwo_ne_left (optCorner (srcs 0)) (optCorner (srcs 1)) hEq0
  · have hEq1 : optCorner (srcs 1) = some c := by rw [h1]; exact hWC
    exact pickCornerAvoidingTwo_ne_right (optCorner (srcs 0)) (optCorner (srcs 1)) hEq1

theorem apollonian_ge_three (k : Nat) (srcs : Nat → Option (Vertex k)) :
    ∃ v : Vertex k, ¬ Burned apAdj srcs 2 v :=
  ⟨witnessGeThree srcs, witnessGeThree_spec srcs⟩

def FaceEmb.IsColdAt {h k : Nat} (e : FaceEmb h k) (srcs : Nat → Option (Vertex k)) (t : Nat) : Prop :=
  ∀ v, e.interior v → ¬ Burned apAdj srcs t v

/-- Computable branching survival step (`Classical.choice`-free). -/
def FaceEmb.nextColdB2 {h k : Nat} (e : FaceEmb (h + 2) k)
    (srcs : Nat → Option (Vertex k)) (t : Nat) : FaceEmb h k :=
  let e1 : FaceEmb h k := FaceEmb.step .c1 (FaceEmb.step .c0 e)
  let e2 : FaceEmb h k := FaceEmb.step .c2 (FaceEmb.step .c0 e)
  match srcs t with
  | some v =>
      match e1.pullInner v with
      | some _ => e2
      | none => e1
  | none => e1

theorem FaceEmb.nextColdB2_spec {h k : Nat} (e : FaceEmb (h + 2) k)
    (srcs : Nat → Option (Vertex k)) (t : Nat)
    (hCold : e.IsColdAt srcs t) :
    (e.nextColdB2 srcs t).IsColdAt srcs (t + 1) := by
  let e1 : FaceEmb h k := FaceEmb.step .c1 (FaceEmb.step .c0 e)
  let e2 : FaceEmb h k := FaceEmb.step .c2 (FaceEmb.step .c0 e)
  have hDisj : ∀ v, e1.interior v → e2.interior v → False := by
    intro v ⟨w1, h1⟩ ⟨w2, h2⟩
    have hEq : e.apply (.inr (.child .c0 (.child .c1 w1))) = e.apply (.inr (.child .c0 (.child .c2 w2))) :=
      h1.symm.trans h2
    have hInj := e.apply_injective hEq
    cases hInj
  have hSub1 : ∀ v, e1.interior v → e.interior v := by
    intro v ⟨w, hw⟩; exact ⟨.child .c0 (.child .c1 w), hw⟩
  have hSub2 : ∀ v, e2.interior v → e.interior v := by
    intro v ⟨w, hw⟩; exact ⟨.child .c0 (.child .c2 w), hw⟩
  have hNotRoot : ¬ Burned apAdj srcs t (e.apply (.inr .root)) :=
    hCold _ ⟨.root, rfl⟩
  have hNotC0Root : ¬ Burned apAdj srcs t (e.apply (.inr (.child .c0 .root))) :=
    hCold _ ⟨.child .c0 .root, rfl⟩
  dsimp only [FaceEmb.nextColdB2]
  cases hSt : srcs t with
  | none =>
    dsimp only
    apply cold_interior_preserved e1.interior
      (e1.apply (.inl .c0)) (e1.apply (.inl .c1)) (e1.apply (.inl .c2))
    · exact e1.sep_property
    · intro v hv; exact hCold v (hSub1 v hv)
    · intro ⟨_, hB⟩; exact hNotRoot hB
    · intro ⟨hB, _⟩; exact hNotRoot hB
    · intro ⟨hC, _⟩; exact hNotC0Root hC
    · intro v _ hSv; rw [hSt] at hSv; cases hSv
  | some v0 =>
    dsimp only
    cases hP : (FaceEmb.step .c1 (FaceEmb.step .c0 e)).pullInner v0 with
    | some w0 =>
      dsimp only
      have hv0 : e1.interior v0 := ⟨w0, e1.apply_of_pullInner hP⟩
      apply cold_interior_preserved e2.interior
        (e2.apply (.inl .c0)) (e2.apply (.inl .c1)) (e2.apply (.inl .c2))
      · exact e2.sep_property
      · intro v hv; exact hCold v (hSub2 v hv)
      · intro ⟨hA, _⟩; exact hNotRoot hA
      · intro ⟨_, hC⟩; exact hNotC0Root hC
      · intro ⟨hC, _⟩; exact hNotC0Root hC
      · intro v hv hSv
        rw [hSt] at hSv
        have hEq : v0 = v := Option.some.inj hSv
        exact hDisj v0 hv0 (hEq ▸ hv)
    | none =>
      dsimp only
      apply cold_interior_preserved e1.interior
        (e1.apply (.inl .c0)) (e1.apply (.inl .c1)) (e1.apply (.inl .c2))
      · exact e1.sep_property
      · intro v hv; exact hCold v (hSub1 v hv)
      · intro ⟨_, hB⟩; exact hNotRoot hB
      · intro ⟨hB, _⟩; exact hNotRoot hB
      · intro ⟨hC, _⟩; exact hNotC0Root hC
      · intro v ⟨w, hw⟩ hSv
        rw [hSt] at hSv
        have hEq : v0 = e1.apply (.inr w) := (Option.some.inj hSv).trans hw
        have hApp : (FaceEmb.step .c1 (FaceEmb.step .c0 e)).pullInner v0 = some w := by
          rw [hEq]; exact e1.pullInner_apply w
        rw [hP] at hApp
        cases hApp

def FaceEmb.iterColdB2 {k : Nat} (srcs : Nat → Option (Vertex k)) :
    (r h t : Nat) → FaceEmb (h + 2 * r) k → FaceEmb h k
  | 0, _, _, e => e
  | r + 1, h, t, e =>
      have hEq : h + 2 * (r + 1) = (h + 2 * r) + 2 := by omega
      let eCast : FaceEmb ((h + 2 * r) + 2) k := hEq ▸ e
      FaceEmb.iterColdB2 srcs r h (t + 1) (eCast.nextColdB2 srcs t)

theorem FaceEmb.iterColdB2_spec {k : Nat} (srcs : Nat → Option (Vertex k)) :
    ∀ (r h t : Nat) (e : FaceEmb (h + 2 * r) k),
      e.IsColdAt srcs t → (FaceEmb.iterColdB2 srcs r h t e).IsColdAt srcs (t + r)
  | 0, _, _, _, he => he
  | r + 1, h, t, e, he => by
    have hEq : h + 2 * (r + 1) = (h + 2 * r) + 2 := by omega
    unfold FaceEmb.iterColdB2
    cases hEq
    have hStep := e.nextColdB2_spec srcs t he
    have hIH := FaceEmb.iterColdB2_spec srcs r h (t + 1) (e.nextColdB2 srcs t) hStep
    have ht : (t + 1) + r = t + (r + 1) := by omega
    rw [ht] at hIH
    exact hIH

def d2Face {m : Nat} (p : Corner × Corner) : FaceEmb (m + 1) (m + 3) :=
  FaceEmb.step p.2 (FaceEmb.step p.1 FaceEmb.id)

def innerD2 {m : Nat} : Option (Vertex (m + 3)) → Option (Corner × Corner)
  | some (.inr (.child d1 (.child d2 _))) => some (d1, d2)
  | _ => none

theorem innerD2_eq_of_interior {m : Nat} {p : Corner × Corner} {v : Vertex (m + 3)}
    {opt : Option (Vertex (m + 3))}
    (hv : (d2Face p).interior v) (hopt : opt = some v) :
    innerD2 opt = some p := by
  rcases hv with ⟨w, rfl⟩
  subst hopt
  cases p with | mk p1 p2 => rfl

def d2Tag {m : Nat} : Vertex (m + 3) → Nat
  | .inl .c0 => 0
  | .inl .c1 => 1
  | .inl .c2 => 2
  | .inr .root => 3
  | .inr (.child .c0 .root) => 4
  | .inr (.child .c1 .root) => 5
  | .inr (.child .c2 .root) => 6
  | _ => 7

def d2EdgeFaces (a b : Nat) : Option (Corner × Corner) × Option (Corner × Corner) :=
  let (u, v) := if a ≤ b then (a, b) else (b, a)
  match u, v with
  | 0, 1 => (some (.c0, .c0), none)
  | 1, 2 => (some (.c1, .c0), none)
  | 0, 2 => (some (.c2, .c0), none)
  | 0, 3 => (some (.c0, .c2), some (.c2, .c1))
  | 1, 3 => (some (.c0, .c1), some (.c1, .c2))
  | 2, 3 => (some (.c1, .c1), some (.c2, .c2))
  | 0, 4 => (some (.c0, .c0), some (.c0, .c2))
  | 1, 4 => (some (.c0, .c0), some (.c0, .c1))
  | 3, 4 => (some (.c0, .c1), some (.c0, .c2))
  | 1, 5 => (some (.c1, .c0), some (.c1, .c2))
  | 2, 5 => (some (.c1, .c0), some (.c1, .c1))
  | 3, 5 => (some (.c1, .c1), some (.c1, .c2))
  | 2, 6 => (some (.c2, .c0), some (.c2, .c2))
  | 0, 6 => (some (.c2, .c0), some (.c2, .c1))
  | 3, 6 => (some (.c2, .c1), some (.c2, .c2))
  | _, _ => (none, none)

def d2OnBdry {m : Nat} (p : Corner × Corner) (x : Vertex (m + 3)) : Prop :=
  x = (d2Face p).apply (.inl .c0) ∨
  x = (d2Face p).apply (.inl .c1) ∨
  x = (d2Face p).apply (.inl .c2)

theorem d2_bdry_hits {m : Nat} {p : Corner × Corner} {x y : Vertex (m + 3)}
    (hxy : x ≠ y) (hx : d2OnBdry p x) (hy : d2OnBdry p y) :
    (d2EdgeFaces (d2Tag x) (d2Tag y)).1 = some p ∨
    (d2EdgeFaces (d2Tag x) (d2Tag y)).2 = some p := by
  rcases p with ⟨p1, p2⟩
  cases p1 <;> cases p2 <;>
  · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact False.elim (hxy rfl)
      | (left; rfl)
      | (right; rfl)

def allCornerPairs : List (Corner × Corner) :=
  [(.c0, .c0), (.c0, .c1), (.c0, .c2),
   (.c1, .c0), (.c1, .c1), (.c1, .c2),
   (.c2, .c0), (.c2, .c1), (.c2, .c2)]

def pickAvoidingFive (f1 f2 f3 f4 f5 : Option (Corner × Corner)) : Corner × Corner :=
  let l1 := allCornerPairs.filter (fun p => !(f1 == some p))
  let l2 := l1.filter (fun p => !(f2 == some p))
  let l3 := l2.filter (fun p => !(f3 == some p))
  let l4 := l3.filter (fun p => !(f4 == some p))
  let l5 := l4.filter (fun p => !(f5 == some p))
  match l5 with
  | p :: _ => p
  | [] => (.c0, .c0)

theorem pickAvoidingFive_spec (f1 f2 f3 f4 f5 : Option (Corner × Corner)) :
    let p := pickAvoidingFive f1 f2 f3 f4 f5
    f1 ≠ some p ∧ f2 ≠ some p ∧ f3 ≠ some p ∧ f4 ≠ some p ∧ f5 ≠ some p := by
  have hCount : ∀ (o : Option (Corner × Corner)) (l : List (Corner × Corner)),
      l.Pairwise (· ≠ ·) →
      l.length ≤ (l.filter (fun p => !(o == some p))).length + 1 := by
    intro o l hnd
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hnd with
      | cons ha hndT =>
        cases hEq : (o == some a) with
        | true =>
          have ho : o = some a := beq_iff_eq.mp hEq
          have hNone : ∀ x, x ∈ t → (o == some x) = false := by
            intro x hx
            cases hox : (o == some x) with
            | false => rfl
            | true =>
              have hxEq : o = some x := beq_iff_eq.mp hox
              have hax : a = x := Option.some.inj (ho.symm.trans hxEq)
              exact False.elim (ha x hx hax)
          have hFilt : t.filter (fun p => !(o == some p)) = t := by
            apply List.filter_eq_self.mpr
            intro x hx; simp [hNone x hx]
          simp [hEq, hFilt]
        | false =>
          have hIH := ih hndT
          simp [hEq]; omega
  have hnd0 : allCornerPairs.Pairwise (· ≠ ·) := by simp [allCornerPairs, List.pairwise_cons]
  let l1 := allCornerPairs.filter (fun p => !(f1 == some p))
  let l2 := l1.filter (fun p => !(f2 == some p))
  let l3 := l2.filter (fun p => !(f3 == some p))
  let l4 := l3.filter (fun p => !(f4 == some p))
  let l5 := l4.filter (fun p => !(f5 == some p))
  have hPick : pickAvoidingFive f1 f2 f3 f4 f5 = (match l5 with | p :: _ => p | [] => (.c0, .c0)) := rfl
  have hnd1 : l1.Pairwise (· ≠ ·) := hnd0.filter _
  have hnd2 : l2.Pairwise (· ≠ ·) := hnd1.filter _
  have hnd3 : l3.Pairwise (· ≠ ·) := hnd2.filter _
  have hnd4 : l4.Pairwise (· ≠ ·) := hnd3.filter _
  have h1 : allCornerPairs.length ≤ l1.length + 1 := hCount f1 allCornerPairs hnd0
  have h2 : l1.length ≤ l2.length + 1 := hCount f2 l1 hnd1
  have h3 : l2.length ≤ l3.length + 1 := hCount f3 l2 hnd2
  have h4 : l3.length ≤ l4.length + 1 := hCount f4 l3 hnd3
  have h5 : l4.length ≤ l5.length + 1 := hCount f5 l4 hnd4
  have hlen0 : allCornerPairs.length = 9 := rfl
  have hPos : l5.length ≥ 4 := by omega
  dsimp only
  rw [hPick]
  cases hl5 : l5 with
  | nil => rw [hl5] at hPos; simp at hPos
  | cons p _ =>
    dsimp only
    have hp5 : p ∈ l5 := by rw [hl5]; exact List.mem_cons_self
    have hp4 : p ∈ l4 ∧ f5 ≠ some p := by
      have h := List.mem_filter.mp hp5; exact ⟨h.1, fun heq => by simp [heq] at h⟩
    have hp3 : p ∈ l3 ∧ f4 ≠ some p := by
      have h := List.mem_filter.mp hp4.1; exact ⟨h.1, fun heq => by simp [heq] at h⟩
    have hp2 : p ∈ l2 ∧ f3 ≠ some p := by
      have h := List.mem_filter.mp hp3.1; exact ⟨h.1, fun heq => by simp [heq] at h⟩
    have hp1 : p ∈ l1 ∧ f2 ≠ some p := by
      have h := List.mem_filter.mp hp2.1; exact ⟨h.1, fun heq => by simp [heq] at h⟩
    have hp0 : f1 ≠ some p := by
      have h := List.mem_filter.mp hp1.1; exact fun heq => by simp [heq] at h
    exact ⟨hp0, hp1.2, hp2.2, hp3.2, hp4.2⟩

def baseColdFaceB2 (m : Nat) (srcs : Nat → Option (Vertex (m + 3))) :
    FaceEmb (m + 1) (m + 3) :=
  let f1 := innerD2 (srcs 0)
  let f2 := innerD2 (srcs 1)
  let f3 := innerD2 (srcs 2)
  let bPair : Option (Corner × Corner) × Option (Corner × Corner) :=
    match srcs 0, srcs 1 with
    | some x, some y => d2EdgeFaces (d2Tag x) (d2Tag y)
    | _, _ => (none, none)
  d2Face (pickAvoidingFive f1 f2 f3 bPair.1 bPair.2)

theorem baseColdFaceB2_spec (m : Nat) (srcs : Nat → Option (Vertex (m + 3))) :
    (baseColdFaceB2 m srcs).IsColdAt srcs 3 := by
  let f1 := innerD2 (srcs 0)
  let f2 := innerD2 (srcs 1)
  let f3 := innerD2 (srcs 2)
  let bPair : Option (Corner × Corner) × Option (Corner × Corner) :=
    match srcs 0, srcs 1 with
    | some x, some y => d2EdgeFaces (d2Tag x) (d2Tag y)
    | _, _ => (none, none)
  let p := pickAvoidingFive f1 f2 f3 bPair.1 bPair.2
  rcases pickAvoidingFive_spec f1 f2 f3 bPair.1 bPair.2 with ⟨h1, h2, h3, h4, h5⟩
  change (d2Face p).IsColdAt srcs 3
  have hPairDisj : ∀ a b : Vertex (m + 3), a ≠ b → d2OnBdry p a → d2OnBdry p b →
      ¬ (Burned apAdj srcs 2 a ∧ Burned apAdj srcs 2 b) := by
    intro a b hab ha hb ⟨hBa, hBb⟩
    rcases burned_two_imp hBa with ha0 | ha1 <;> rcases burned_two_imp hBb with hb0 | hb1
    · exact hab (Option.some.inj (ha0.symm.trans hb0))
    · have hbp : bPair = d2EdgeFaces (d2Tag a) (d2Tag b) := by simp [bPair, ha0, hb1]
      rcases d2_bdry_hits hab ha hb with hL | hR
      · have hEq4 : bPair.1 = some p := by rw [hbp]; exact hL
        exact h4 hEq4
      · have hEq5 : bPair.2 = some p := by rw [hbp]; exact hR
        exact h5 hEq5
    · have hbp : bPair = d2EdgeFaces (d2Tag b) (d2Tag a) := by simp [bPair, hb0, ha1]
      rcases d2_bdry_hits hab.symm hb ha with hL | hR
      · have hEq4 : bPair.1 = some p := by rw [hbp]; exact hL
        exact h4 hEq4
      · have hEq5 : bPair.2 = some p := by rw [hbp]; exact hR
        exact h5 hEq5
    · exact hab (Option.some.inj (ha1.symm.trans hb1))
  apply cold_interior_preserved (d2Face p).interior
    ((d2Face p).apply (.inl .c0)) ((d2Face p).apply (.inl .c1)) ((d2Face p).apply (.inl .c2))
  · exact (d2Face p).sep_property
  · intro v hv hB2
    rcases burned_two_imp hB2 with hs0 | hs1
    · exact h1 (innerD2_eq_of_interior hv hs0)
    · exact h2 (innerD2_eq_of_interior hv hs1)
  · exact hPairDisj _ _ (fun hEq => by cases (d2Face p).apply_injective hEq)
      (Or.inl rfl) (Or.inr (Or.inl rfl))
  · exact hPairDisj _ _ (fun hEq => by cases (d2Face p).apply_injective hEq)
      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  · exact hPairDisj _ _ (fun hEq => by cases (d2Face p).apply_injective hEq)
      (Or.inr (Or.inr rfl)) (Or.inl rfl)
  · intro v hv hS2
    exact h3 (innerD2_eq_of_interior hv hS2)

theorem FaceEmb.cast_isColdAt {h1 h2 k : Nat} (hEq : h1 = h2)
    (e : FaceEmb h1 k) (srcs : Nat → Option (Vertex k)) (t : Nat)
    (hc : e.IsColdAt srcs t) : (hEq ▸ e).IsColdAt srcs t := by
  subst hEq; exact hc

def FaceEmb.pickRoot : {h k : Nat} → (1 ≤ h) → FaceEmb h k → Vertex k
  | 0, _, hh, _ => False.elim (Nat.not_succ_le_zero 0 hh)
  | _ + 1, _, _, e => e.apply (.inr .root)

theorem FaceEmb.pickRoot_not_burned {h k : Nat} (hh : 1 ≤ h) (e : FaceEmb h k)
    (srcs : Nat → Option (Vertex k)) (t : Nat) (hc : e.IsColdAt srcs t) :
    ¬ Burned apAdj srcs t (e.pickRoot hh) := by
  cases h with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hh)
  | succ _ => exact hc _ ⟨.root, rfl⟩

def witnessB2Ge3 (m : Nat) (srcs : Nat → Option (Vertex (m + 3))) : Vertex (m + 3) :=
  let r : Nat := m / 2
  let h : Nat := m + 1 - 2 * r
  have hEqHeight : m + 1 = h + 2 * r := by omega
  have hhPos : 1 ≤ h := by omega
  let e0 : FaceEmb (h + 2 * r) (m + 3) := hEqHeight ▸ baseColdFaceB2 m srcs
  let eFin : FaceEmb h (m + 3) := FaceEmb.iterColdB2 srcs r h 3 e0
  eFin.pickRoot hhPos

theorem witnessB2Ge3_spec (m : Nat) (srcs : Nat → Option (Vertex (m + 3))) :
    ¬ Burned apAdj srcs ((m + 3 + 1) / 2 + 1) (witnessB2Ge3 m srcs) := by
  let r : Nat := m / 2
  let h : Nat := m + 1 - 2 * r
  have hEqHeight : m + 1 = h + 2 * r := by omega
  have hhPos : 1 ≤ h := by omega
  have hEqTime : 3 + r = (m + 3 + 1) / 2 + 1 := by omega
  have hBase : (hEqHeight ▸ baseColdFaceB2 m srcs).IsColdAt srcs 3 :=
    FaceEmb.cast_isColdAt hEqHeight (baseColdFaceB2 m srcs) srcs 3 (baseColdFaceB2_spec m srcs)
  have hFin := FaceEmb.iterColdB2_spec srcs r h 3 (hEqHeight ▸ baseColdFaceB2 m srcs) hBase
  rw [← hEqTime]
  exact FaceEmb.pickRoot_not_burned hhPos _ srcs (3 + r) hFin

/-- Total computable adversarial witness for `b_2(A_k) >= max(3, ceil(k/2) + 2)` (`Classical.choice`-free). -/
def unburnedWitnessB2 : (k : Nat) → (Nat → Option (Vertex k)) → Vertex k
  | 0, srcs => witnessGeThree srcs
  | 1, srcs => witnessGeThree srcs
  | 2, srcs => witnessGeThree srcs
  | m + 3, srcs => witnessB2Ge3 m srcs

theorem unburnedWitnessB2_spec (k : Nat) (srcs : Nat → Option (Vertex k)) :
    ¬ Burned apAdj srcs (b2LowerBound k - 1) (unburnedWitnessB2 k srcs) := by
  match k with
  | 0 => exact witnessGeThree_spec srcs
  | 1 => exact witnessGeThree_spec srcs
  | 2 => exact witnessGeThree_spec srcs
  | m + 3 =>
    have hEq : b2LowerBound (m + 3) - 1 = (m + 3 + 1) / 2 + 1 := by
      unfold b2LowerBound; omega
    rw [hEq]
    exact witnessB2Ge3_spec m srcs

/-- MAIN THEOREM 1 (Constructive Universal Lower Bound for ALL `k >= 0`): -/
theorem apollonian_universal_lower_bound_all (k : Nat) (srcs : Nat → Option (Vertex k)) :
    ∃ v : Vertex k, ¬ Burned apAdj srcs (b2LowerBound k - 1) v :=
  ⟨unburnedWitnessB2 k srcs, unburnedWitnessB2_spec k srcs⟩

theorem apollonian_universal_lower_bound_ge3 (k : Nat) (hk : k ≥ 3)
    (srcs : Nat → Option (Vertex k)) :
    ∃ v : Vertex k, ¬ Burned apAdj srcs ((k + 1) / 2 + 1) v := by
  have hEq : (k + 1) / 2 + 1 = b2LowerBound k - 1 := by
    unfold b2LowerBound; omega
  rw [hEq]
  exact apollonian_universal_lower_bound_all k srcs

theorem burn_from_two {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V} {t : Nat}
    {v u w : V} (huw : u ≠ w) (hvu : adj v u) (hvw : adj v w)
    (hBu : Burned adj srcs t u) (hBw : Burned adj srcs t w) :
    Burned adj srcs (t + 1) v :=
  Or.inr (Or.inr ⟨u, w, huw, hvu, hvw, hBu, hBw⟩)

def FaceEmb.CornersBurned {h k : Nat} (e : FaceEmb h k)
    (srcs : Nat → Option (Vertex k)) (t : Nat) : Prop :=
  Burned apAdj srcs t (e.apply (.inl .c0)) ∧
  Burned apAdj srcs t (e.apply (.inl .c1)) ∧
  Burned apAdj srcs t (e.apply (.inl .c2))

theorem FaceEmb.burn_all_of_corners {k : Nat} (srcs : Nat → Option (Vertex k)) :
    ∀ (h : Nat) (e : FaceEmb h k) (t : Nat),
      e.CornersBurned srcs t →
      ∀ x : Vertex h, Burned apAdj srcs (t + (h + 1) / 2) (e.apply x)
  | 0, _, _, ⟨h0, h1, h2⟩, x => by
    cases x with
    | inl c =>
      cases c
      · exact h0
      · exact h1
      · exact h2
    | inr v => exact nomatch v
  | 1, e, t, ⟨h0, h1, h2⟩, x => by
    have hT : t + (1 + 1) / 2 = t + 1 := by omega
    rw [hT]
    cases x with
    | inl c =>
      cases c
      · exact Or.inl h0
      · exact Or.inl h1
      · exact Or.inl h2
    | inr v =>
      cases v with
      | root =>
        have hne : e.apply (.inl .c0) ≠ e.apply (.inl .c1) := fun hEq => by
          have hInj := e.apply_injective hEq; cases hInj
        exact burn_from_two hne
          (e.adj_preserve (x := .inr .root) (y := .inl .c0) trivial)
          (e.adj_preserve (x := .inr .root) (y := .inl .c1) trivial)
          h0 h1
      | child _ w => exact nomatch w
  | h + 2, e, t, ⟨h0, h1, h2⟩, x => by
    have hne01 : e.apply (.inl .c0) ≠ e.apply (.inl .c1) := fun hEq => by
      have hInj := e.apply_injective hEq; cases hInj
    have hRoot : Burned apAdj srcs (t + 1) (e.apply (.inr .root)) :=
      burn_from_two hne01
        (e.adj_preserve (x := .inr .root) (y := .inl .c0) trivial)
        (e.adj_preserve (x := .inr .root) (y := .inl .c1) trivial)
        h0 h1
    have hChildRoot : ∀ d : Corner, Burned apAdj srcs (t + 1) (e.apply (.inr (.child d .root))) := by
      intro d
      let ed : FaceEmb (h + 1) k := FaceEmb.step d e
      have hEd0 : Burned apAdj srcs t (ed.apply (.inl .c0)) := by
        cases d <;> assumption
      have hEd1 : Burned apAdj srcs t (ed.apply (.inl .c1)) := by
        cases d <;> assumption
      have hneEd : ed.apply (.inl .c0) ≠ ed.apply (.inl .c1) := fun hEq => by
        have hInj := ed.apply_injective hEq; cases hInj
      exact burn_from_two hneEd
        (ed.adj_preserve (x := .inr .root) (y := .inl .c0) trivial)
        (ed.adj_preserve (x := .inr .root) (y := .inl .c1) trivial)
        hEd0 hEd1
    have hTle : t + 1 ≤ t + (h + 2 + 1) / 2 := by omega
    have hT0le : t ≤ t + (h + 2 + 1) / 2 := by omega
    cases x with
    | inl c =>
      cases c
      · exact burned_mono hT0le h0
      · exact burned_mono hT0le h1
      · exact burned_mono hT0le h2
    | inr v =>
      cases v with
      | root => exact burned_mono hTle hRoot
      | child d1 v1 =>
        cases v1 with
        | root => exact burned_mono hTle (hChildRoot d1)
        | child d2 w =>
          let e2 : FaceEmb h k := FaceEmb.step d2 (FaceEmb.step d1 e)
          have hCB2 : e2.CornersBurned srcs (t + 1) := by
            refine ⟨?_, ?_, ?_⟩
            · cases d1 <;> cases d2 <;> first | exact Or.inl h0 | exact Or.inl h1 | exact Or.inl h2 | exact hRoot
            · cases d1 <;> cases d2 <;> first | exact Or.inl h0 | exact Or.inl h1 | exact Or.inl h2 | exact hRoot
            · exact hChildRoot d1
          have hIH := FaceEmb.burn_all_of_corners srcs h e2 (t + 1) hCB2 (.inr w)
          have hTEq : (t + 1) + (h + 1) / 2 = t + (h + 2 + 1) / 2 := by omega
          rw [hTEq] at hIH
          exact hIH

def srcsOdd {k : Nat} : Nat → Option (Vertex k)
  | 0 => some (.inl .c0)
  | 1 => some (.inl .c1)
  | _ => none

def srcsEven {m : Nat} : Nat → Option (Vertex (m + 2))
  | 0 => some (.inl .c1)
  | 1 => some (.inr .root)
  | 2 => some (.inr (.child .c2 .root))
  | _ => none

theorem upper_bound_zero : ∀ v : Vertex 0, Burned apAdj (@srcsOdd 0) 3 v := by
  have hc0_1 : Burned apAdj (@srcsOdd 0) 1 (.inl .c0) := Or.inr (Or.inl rfl)
  have hc0_2 : Burned apAdj (@srcsOdd 0) 2 (.inl .c0) := Or.inl hc0_1
  have hc1_2 : Burned apAdj (@srcsOdd 0) 2 (.inl .c1) := Or.inr (Or.inl rfl)
  have hne01 : (.inl .c0 : Vertex 0) ≠ .inl .c1 := fun h => by cases h
  have hadj20 : apAdj (.inl .c2 : Vertex 0) (.inl .c0) := fun h => by cases h
  have hadj21 : apAdj (.inl .c2 : Vertex 0) (.inl .c1) := fun h => by cases h
  have hc2_3 : Burned apAdj (@srcsOdd 0) 3 (.inl .c2) :=
    burn_from_two hne01 hadj20 hadj21 hc0_2 hc1_2
  intro v
  cases v with
  | inl c =>
    cases c
    · exact Or.inl hc0_2
    · exact Or.inl hc1_2
    · exact hc2_3
  | inr w => exact nomatch w

theorem upper_bound_odd (m : Nat) :
    ∀ v : Vertex (2 * m + 1), Burned apAdj (@srcsOdd (2 * m + 1)) (m + 3) v := by
  have hc0_1 : Burned apAdj (@srcsOdd (2 * m + 1)) 1 (.inl .c0) := Or.inr (Or.inl rfl)
  have hc0_2 : Burned apAdj (@srcsOdd (2 * m + 1)) 2 (.inl .c0) := Or.inl hc0_1
  have hc1_2 : Burned apAdj (@srcsOdd (2 * m + 1)) 2 (.inl .c1) := Or.inr (Or.inl rfl)
  have hc0_3 : Burned apAdj (@srcsOdd (2 * m + 1)) 3 (.inl .c0) := Or.inl hc0_2
  have hc1_3 : Burned apAdj (@srcsOdd (2 * m + 1)) 3 (.inl .c1) := Or.inl hc1_2
  have hne01 : (.inl .c0 : Vertex (2 * m + 1)) ≠ .inl .c1 := fun h => by cases h
  have hadj20 : apAdj (.inl .c2 : Vertex (2 * m + 1)) (.inl .c0) := fun h => by cases h
  have hadj21 : apAdj (.inl .c2 : Vertex (2 * m + 1)) (.inl .c1) := fun h => by cases h
  have hc2_3 : Burned apAdj (@srcsOdd (2 * m + 1)) 3 (.inl .c2) :=
    burn_from_two hne01 hadj20 hadj21 hc0_2 hc1_2
  have hRoot_3 : Burned apAdj (@srcsOdd (2 * m + 1)) 3 (.inr .root) :=
    burn_from_two hne01 trivial trivial hc0_2 hc1_2
  intro v
  have h3le : 3 ≤ m + 3 := by omega
  cases v with
  | inl c =>
    cases c
    · exact burned_mono h3le hc0_3
    · exact burned_mono h3le hc1_3
    · exact burned_mono h3le hc2_3
  | inr w =>
    cases w with
    | root => exact burned_mono h3le hRoot_3
    | child d u =>
      let ed : FaceEmb (2 * m) (2 * m + 1) := FaceEmb.step d FaceEmb.id
      have hCB : ed.CornersBurned (@srcsOdd (2 * m + 1)) 3 := by
        refine ⟨?_, ?_, hRoot_3⟩
        · cases d <;> assumption
        · cases d <;> assumption
      have hBurn := FaceEmb.burn_all_of_corners (@srcsOdd (2 * m + 1)) (2 * m) ed 3 hCB (.inr u)
      have hTEq : 3 + (2 * m + 1) / 2 = m + 3 := by omega
      rw [hTEq] at hBurn
      exact hBurn

theorem upper_bound_even (m : Nat) :
    ∀ v : Vertex (2 * m + 2), Burned apAdj (@srcsEven (2 * m)) (m + 3) v := by
  have hc1_1 : Burned apAdj (@srcsEven (2 * m)) 1 (.inl .c1) := Or.inr (Or.inl rfl)
  have hc1_2 : Burned apAdj (@srcsEven (2 * m)) 2 (.inl .c1) := Or.inl hc1_1
  have hR_2 : Burned apAdj (@srcsEven (2 * m)) 2 (.inr .root) := Or.inr (Or.inl rfl)
  have hc1_3 : Burned apAdj (@srcsEven (2 * m)) 3 (.inl .c1) := Or.inl hc1_2
  have hR_3 : Burned apAdj (@srcsEven (2 * m)) 3 (.inr .root) := Or.inl hR_2
  have hne1R : (.inl .c1 : Vertex (2 * m + 2)) ≠ .inr .root := fun h => by cases h
  have hadj01 : apAdj (.inl .c0 : Vertex (2 * m + 2)) (.inl .c1) := fun h => by cases h
  have hadj21 : apAdj (.inl .c2 : Vertex (2 * m + 2)) (.inl .c1) := fun h => by cases h
  have hc0_3 : Burned apAdj (@srcsEven (2 * m)) 3 (.inl .c0) :=
    burn_from_two hne1R hadj01 trivial hc1_2 hR_2
  have hc2_3 : Burned apAdj (@srcsEven (2 * m)) 3 (.inl .c2) :=
    burn_from_two hne1R hadj21 trivial hc1_2 hR_2
  have hC0R_3 : Burned apAdj (@srcsEven (2 * m)) 3 (.inr (.child .c0 .root)) :=
    burn_from_two hne1R ⟨.inl .c1, rfl, trivial⟩ ⟨.inl .c2, rfl, trivial⟩ hc1_2 hR_2
  have hC1R_3 : Burned apAdj (@srcsEven (2 * m)) 3 (.inr (.child .c1 .root)) :=
    burn_from_two hne1R ⟨.inl .c0, rfl, trivial⟩ ⟨.inl .c2, rfl, trivial⟩ hc1_2 hR_2
  have hC2R_3 : Burned apAdj (@srcsEven (2 * m)) 3 (.inr (.child .c2 .root)) :=
    Or.inr (Or.inl rfl)
  intro v
  have h3le : 3 ≤ m + 3 := by omega
  cases v with
  | inl c =>
    cases c
    · exact burned_mono h3le hc0_3
    · exact burned_mono h3le hc1_3
    · exact burned_mono h3le hc2_3
  | inr w =>
    cases w with
    | root => exact burned_mono h3le hR_3
    | child d1 w1 =>
      cases w1 with
      | root =>
        cases d1
        · exact burned_mono h3le hC0R_3
        · exact burned_mono h3le hC1R_3
        · exact burned_mono h3le hC2R_3
      | child d2 u =>
        let e2 : FaceEmb (2 * m) (2 * m + 2) := FaceEmb.step d2 (FaceEmb.step d1 FaceEmb.id)
        have hCB2 : e2.CornersBurned (@srcsEven (2 * m)) 3 := by
          refine ⟨?_, ?_, ?_⟩
          · cases d1 <;> cases d2 <;> assumption
          · cases d1 <;> cases d2 <;> assumption
          · cases d1 <;> assumption
        have hBurn := FaceEmb.burn_all_of_corners (@srcsEven (2 * m)) (2 * m) e2 3 hCB2 (.inr u)
        have hTEq : 3 + (2 * m + 1) / 2 = m + 3 := by omega
        rw [hTEq] at hBurn
        exact hBurn

/-- Constructive optimal schedule selector for `b_2(A_k)` (`Classical.choice`-free). -/
def optimalScheduleB2 : (k : Nat) → (Nat → Option (Vertex k))
  | 0 => @srcsOdd 0
  | n + 1 =>
      if h : n % 2 = 0 then
        have hEq : 2 * (n / 2) + 1 = n + 1 := by omega
        hEq ▸ @srcsOdd (2 * (n / 2) + 1)
      else
        have hEq : 2 * (n / 2) + 2 = n + 1 := by omega
        hEq ▸ @srcsEven (2 * (n / 2))

theorem cast_burned_all {k1 k2 : Nat} (hEq : k1 = k2)
    (srcs : Nat → Option (Vertex k1)) (T : Nat)
    (hAll : ∀ v : Vertex k1, Burned apAdj srcs T v) :
    ∀ v : Vertex k2, Burned apAdj (hEq ▸ srcs) T v := by
  subst hEq; exact hAll

theorem optimalScheduleB2_spec (k : Nat) :
    ∀ v : Vertex k, Burned apAdj (optimalScheduleB2 k) (b2LowerBound k) v := by
  match k with
  | 0 => exact upper_bound_zero
  | n + 1 =>
    dsimp only [optimalScheduleB2]
    by_cases hmod : n % 2 = 0
    · simp only [hmod, ↓reduceDIte]
      let m : Nat := n / 2
      have hEq : 2 * m + 1 = n + 1 := by omega
      have hForm : b2LowerBound (n + 1) = m + 3 := by unfold b2LowerBound; omega
      rw [hForm]
      exact cast_burned_all hEq (@srcsOdd (2 * m + 1)) (m + 3) (upper_bound_odd m)
    · simp only [hmod, ↓reduceDIte]
      let m : Nat := n / 2
      have hEq : 2 * m + 2 = n + 1 := by omega
      have hForm : b2LowerBound (n + 1) = m + 3 := by unfold b2LowerBound; omega
      rw [hForm]
      exact cast_burned_all hEq (@srcsEven (2 * m)) (m + 3) (upper_bound_even m)

theorem apollonian_upper_bound_all (k : Nat) :
    ∃ srcs : Nat → Option (Vertex k), ∀ v : Vertex k, Burned apAdj srcs (b2LowerBound k) v :=
  ⟨optimalScheduleB2 k, optimalScheduleB2_spec k⟩

theorem apollonian_b2_exact_universal (k : Nat) :
    (∀ srcs : Nat → Option (Vertex k), ∃ v : Vertex k, ¬ Burned apAdj srcs (b2LowerBound k - 1) v) ∧
    (∃ srcs : Nat → Option (Vertex k), ∀ v : Vertex k, Burned apAdj srcs (b2LowerBound k) v) :=
  ⟨apollonian_universal_lower_bound_all k, apollonian_upper_bound_all k⟩

-- ============================================================================
-- SECTION 5: RESOLUTION OF OPEN CONJECTURE `b_3(A_k) = k + 3` FOR ALL `k >= 0`
-- ============================================================================

def Burned3 {V : Type} (adj : V → V → Prop) (srcs : Nat → Option V) : Nat → V → Prop
  | 0, _ => False
  | t + 1, v =>
      Burned3 adj srcs t v ∨
      srcs t = some v ∨
      (∃ u1 u2 u3 : V,
        u1 ≠ u2 ∧ u2 ≠ u3 ∧ u3 ≠ u1 ∧
        adj v u1 ∧ adj v u2 ∧ adj v u3 ∧
        Burned3 adj srcs t u1 ∧ Burned3 adj srcs t u2 ∧ Burned3 adj srcs t u3)

theorem burned3_mono {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V}
    {t1 t2 : Nat} (hle : t1 ≤ t2) {v : V} (h : Burned3 adj srcs t1 v) :
    Burned3 adj srcs t2 v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem burned3_one_imp {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V} {v : V}
    (h : Burned3 adj srcs 1 v) : srcs 0 = some v := by
  rcases h with h0 | hS | ⟨_, _, _, _, _, _, _, _, _, hB1, _, _⟩
  · exact False.elim h0
  · exact hS
  · exact False.elim hB1

theorem burned3_two_imp {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V} {v : V}
    (h : Burned3 adj srcs 2 v) : srcs 0 = some v ∨ srcs 1 = some v := by
  rcases h with h1 | hS | ⟨u1, u2, _, h12, _, _, _, _, _, hB1, hB2, _⟩
  · exact Or.inl (burned3_one_imp h1)
  · exact Or.inr hS
  · have hu1 := burned3_one_imp hB1
    have hu2 := burned3_one_imp hB2
    exact False.elim (h12 (Option.some.inj (hu1.symm.trans hu2)))

theorem burned3_three_imp {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V} {v : V}
    (h : Burned3 adj srcs 3 v) :
    srcs 0 = some v ∨ srcs 1 = some v ∨ srcs 2 = some v := by
  rcases h with h2 | hS | ⟨u1, u2, u3, h12, h23, h31, _, _, _, hB1, hB2, hB3⟩
  · rcases burned3_two_imp h2 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr hS)
  · rcases burned3_two_imp hB1 with a0 | a1 <;>
    rcases burned3_two_imp hB2 with b0 | b1 <;>
    rcases burned3_two_imp hB3 with c0 | c1
    · exact False.elim (h12 (Option.some.inj (a0.symm.trans b0)))
    · exact False.elim (h12 (Option.some.inj (a0.symm.trans b0)))
    · exact False.elim (h31 (Option.some.inj (c0.symm.trans a0)))
    · exact False.elim (h23 (Option.some.inj (b1.symm.trans c1)))
    · exact False.elim (h23 (Option.some.inj (b0.symm.trans c0)))
    · exact False.elim (h31 (Option.some.inj (c1.symm.trans a1)))
    · exact False.elim (h12 (Option.some.inj (a1.symm.trans b1)))
    · exact False.elim (h12 (Option.some.inj (a1.symm.trans b1)))

theorem cold3_interior_preserved
    {V : Type} {adj : V → V → Prop} {srcs : Nat → Option V} {t : Nat}
    (I : V → Prop) (a b c : V)
    (hSep : ∀ v u, I v → adj v u → I u ∨ u = a ∨ u = b ∨ u = c)
    (hCold : ∀ v, I v → ¬ Burned3 adj srcs t v)
    (hNotAll3 : ¬ (Burned3 adj srcs t a ∧ Burned3 adj srcs t b ∧ Burned3 adj srcs t c))
    (hSrc : ∀ v, I v → srcs t ≠ some v) :
    ∀ v, I v → ¬ Burned3 adj srcs (t + 1) v := by
  intro v hv hB
  rcases hB with hPrev | hS | ⟨u1, u2, u3, h12, h23, h31, hv1, hv2, hv3, hB1, hB2, hB3⟩
  · exact hCold v hv hPrev
  · exact hSrc v hv hS
  · have hu1 : u1 = a ∨ u1 = b ∨ u1 = c := by
      rcases hSep v u1 hv hv1 with hI1 | hR1
      · exact False.elim (hCold u1 hI1 hB1)
      · exact hR1
    have hu2 : u2 = a ∨ u2 = b ∨ u2 = c := by
      rcases hSep v u2 hv hv2 with hI2 | hR2
      · exact False.elim (hCold u2 hI2 hB2)
      · exact hR2
    have hu3 : u3 = a ∨ u3 = b ∨ u3 = c := by
      rcases hSep v u3 hv hv3 with hI3 | hR3
      · exact False.elim (hCold u3 hI3 hB3)
      · exact hR3
    rcases hu1 with rfl | rfl | rfl <;>
    rcases hu2 with rfl | rfl | rfl <;>
    rcases hu3 with rfl | rfl | rfl
    all_goals first
      | exact h12 rfl
      | exact h23 rfl
      | exact h31 rfl
      | exact hNotAll3 ⟨hB1, hB2, hB3⟩
      | exact hNotAll3 ⟨hB1, hB3, hB2⟩
      | exact hNotAll3 ⟨hB2, hB1, hB3⟩
      | exact hNotAll3 ⟨hB2, hB3, hB1⟩
      | exact hNotAll3 ⟨hB3, hB1, hB2⟩
      | exact hNotAll3 ⟨hB3, hB2, hB1⟩

def FaceEmb.IsCold3At {h k : Nat} (e : FaceEmb h k) (srcs : Nat → Option (Vertex k)) (t : Nat) : Prop :=
  ∀ v, e.interior v → ¬ Burned3 apAdj srcs t v

def FaceEmb.nextColdB3 {h k : Nat} (e : FaceEmb (h + 1) k)
    (srcs : Nat → Option (Vertex k)) (t : Nat) : FaceEmb h k :=
  let e0 : FaceEmb h k := FaceEmb.step .c0 e
  let e1 : FaceEmb h k := FaceEmb.step .c1 e
  match srcs t with
  | some v =>
      match e0.pullInner v with
      | some _ => e1
      | none => e0
  | none => e0

theorem FaceEmb.nextColdB3_spec {h k : Nat} (e : FaceEmb (h + 1) k)
    (srcs : Nat → Option (Vertex k)) (t : Nat)
    (hCold : e.IsCold3At srcs t) :
    (e.nextColdB3 srcs t).IsCold3At srcs (t + 1) := by
  let e0 : FaceEmb h k := FaceEmb.step .c0 e
  let e1 : FaceEmb h k := FaceEmb.step .c1 e
  have hDisj : ∀ v, e0.interior v → e1.interior v → False := by
    intro v ⟨w0, h0⟩ ⟨w1, h1⟩
    have hEq : e.apply (.inr (.child .c0 w0)) = e.apply (.inr (.child .c1 w1)) :=
      h0.symm.trans h1
    have hInj := e.apply_injective hEq
    cases hInj
  have hSub0 : ∀ v, e0.interior v → e.interior v := by
    intro v ⟨w, hw⟩; exact ⟨.child .c0 w, hw⟩
  have hSub1 : ∀ v, e1.interior v → e.interior v := by
    intro v ⟨w, hw⟩; exact ⟨.child .c1 w, hw⟩
  have hNotRoot : ¬ Burned3 apAdj srcs t (e.apply (.inr .root)) :=
    hCold _ ⟨.root, rfl⟩
  dsimp only [FaceEmb.nextColdB3]
  cases hSt : srcs t with
  | none =>
    dsimp only
    apply cold3_interior_preserved e0.interior
      (e0.apply (.inl .c0)) (e0.apply (.inl .c1)) (e0.apply (.inl .c2))
    · exact e0.sep_property
    · intro v hv; exact hCold v (hSub0 v hv)
    · intro ⟨_, _, hC⟩; exact hNotRoot hC
    · intro v _ hSv; rw [hSt] at hSv; cases hSv
  | some v0 =>
    dsimp only
    cases hP : (FaceEmb.step .c0 e).pullInner v0 with
    | some w0 =>
      dsimp only
      have hv0 : e0.interior v0 := ⟨w0, e0.apply_of_pullInner hP⟩
      apply cold3_interior_preserved e1.interior
        (e1.apply (.inl .c0)) (e1.apply (.inl .c1)) (e1.apply (.inl .c2))
      · exact e1.sep_property
      · intro v hv; exact hCold v (hSub1 v hv)
      · intro ⟨_, _, hC⟩; exact hNotRoot hC
      · intro v hv hSv
        rw [hSt] at hSv
        have hEq : v0 = v := Option.some.inj hSv
        exact hDisj v0 hv0 (hEq ▸ hv)
    | none =>
      dsimp only
      apply cold3_interior_preserved e0.interior
        (e0.apply (.inl .c0)) (e0.apply (.inl .c1)) (e0.apply (.inl .c2))
      · exact e0.sep_property
      · intro v hv; exact hCold v (hSub0 v hv)
      · intro ⟨_, _, hC⟩; exact hNotRoot hC
      · intro v ⟨w, hw⟩ hSv
        rw [hSt] at hSv
        have hEq : v0 = e0.apply (.inr w) := (Option.some.inj hSv).trans hw
        have hApp : (FaceEmb.step .c0 e).pullInner v0 = some w := by
          rw [hEq]; exact e0.pullInner_apply w
        rw [hP] at hApp
        cases hApp

def FaceEmb.iterColdB3 {k : Nat} (srcs : Nat → Option (Vertex k)) :
    (r h t : Nat) → FaceEmb (h + r) k → FaceEmb h k
  | 0, _, _, e => e
  | r + 1, h, t, e =>
      have hEq : h + (r + 1) = (h + r) + 1 := by omega
      let eCast : FaceEmb ((h + r) + 1) k := hEq ▸ e
      FaceEmb.iterColdB3 srcs r h (t + 1) (eCast.nextColdB3 srcs t)

theorem FaceEmb.iterColdB3_spec {k : Nat} (srcs : Nat → Option (Vertex k)) :
    ∀ (r h t : Nat) (e : FaceEmb (h + r) k),
      e.IsCold3At srcs t → (FaceEmb.iterColdB3 srcs r h t e).IsCold3At srcs (t + r)
  | 0, _, _, _, he => he
  | r + 1, h, t, e, he => by
    have hEq : h + (r + 1) = (h + r) + 1 := by omega
    unfold FaceEmb.iterColdB3
    cases hEq
    have hStep := e.nextColdB3_spec srcs t he
    have hIH := FaceEmb.iterColdB3_spec srcs r h (t + 1) (e.nextColdB3 srcs t) hStep
    have ht : (t + 1) + r = t + (r + 1) := by omega
    rw [ht] at hIH
    exact hIH

/-- Base witness for `k = 0` (`b_3(A_0) >= 3`). -/
def witnessB3Zero (srcs : Nat → Option (Vertex 0)) : Vertex 0 :=
  .inl (pickCornerAvoidingTwo (optCorner (srcs 0)) (optCorner (srcs 1)))

theorem witnessB3Zero_spec (srcs : Nat → Option (Vertex 0)) :
    ¬ Burned3 apAdj srcs 2 (witnessB3Zero srcs) := by
  let c := pickCornerAvoidingTwo (optCorner (srcs 0)) (optCorner (srcs 1))
  have hWC : optCorner (some (witnessB3Zero srcs)) = some c := rfl
  intro hB
  rcases burned3_two_imp hB with h0 | h1
  · have hEq0 : optCorner (srcs 0) = some c := by rw [h0]; exact hWC
    exact pickCornerAvoidingTwo_ne_left (optCorner (srcs 0)) (optCorner (srcs 1)) hEq0
  · have hEq1 : optCorner (srcs 1) = some c := by rw [h1]; exact hWC
    exact pickCornerAvoidingTwo_ne_right (optCorner (srcs 0)) (optCorner (srcs 1)) hEq1

/-- Base witness for `k = 1` (`b_3(A_1) >= 4`). -/
inductive V1Tag where
  | t0 | t1 | t2 | t3
  deriving DecidableEq

def tagToV1 : V1Tag → Vertex 1
  | .t0 => .inl .c0
  | .t1 => .inl .c1
  | .t2 => .inl .c2
  | .t3 => .inr .root

def optV1Tag : Option (Vertex 1) → Option V1Tag
  | some (.inl .c0) => some .t0
  | some (.inl .c1) => some .t1
  | some (.inl .c2) => some .t2
  | some (.inr .root) => some .t3
  | _ => none

def pickV1AvoidingThree (o1 o2 o3 : Option V1Tag) : V1Tag :=
  let l0 : List V1Tag := [.t0, .t1, .t2, .t3]
  let l1 := l0.filter (fun x => !(o1 == some x))
  let l2 := l1.filter (fun x => !(o2 == some x))
  let l3 := l2.filter (fun x => !(o3 == some x))
  match l3 with
  | x :: _ => x
  | [] => .t0

theorem pickV1AvoidingThree_spec (o1 o2 o3 : Option V1Tag) :
    let x := pickV1AvoidingThree o1 o2 o3
    o1 ≠ some x ∧ o2 ≠ some x ∧ o3 ≠ some x := by
  have hCount : ∀ (o : Option V1Tag) (l : List V1Tag),
      l.Pairwise (· ≠ ·) →
      l.length ≤ (l.filter (fun x => !(o == some x))).length + 1 := by
    intro o l hnd
    induction l with
    | nil => simp
    | cons a t ih =>
      cases hnd with
      | cons ha hndT =>
        cases hEq : (o == some a) with
        | true =>
          have ho : o = some a := beq_iff_eq.mp hEq
          have hNone : ∀ x, x ∈ t → (o == some x) = false := by
            intro x hx
            cases hox : (o == some x) with
            | false => rfl
            | true =>
              have hxEq : o = some x := beq_iff_eq.mp hox
              have hax : a = x := Option.some.inj (ho.symm.trans hxEq)
              exact False.elim (ha x hx hax)
          have hFilt : t.filter (fun x => !(o == some x)) = t := by
            apply List.filter_eq_self.mpr
            intro x hx; simp [hNone x hx]
          simp [hEq, hFilt]
        | false =>
          have hIH := ih hndT
          simp [hEq]; omega
  let l0 : List V1Tag := [.t0, .t1, .t2, .t3]
  have hnd0 : l0.Pairwise (· ≠ ·) := by simp [l0, List.pairwise_cons]
  let l1 := l0.filter (fun x => !(o1 == some x))
  let l2 := l1.filter (fun x => !(o2 == some x))
  let l3 := l2.filter (fun x => !(o3 == some x))
  have hPick : pickV1AvoidingThree o1 o2 o3 = (match l3 with | x :: _ => x | [] => .t0) := rfl
  have h1 : l0.length ≤ l1.length + 1 := hCount o1 l0 hnd0
  have h2 : l1.length ≤ l2.length + 1 := hCount o2 l1 (hnd0.filter _)
  have h3 : l2.length ≤ l3.length + 1 := hCount o3 l2 ((hnd0.filter _).filter _)
  have hlen0 : l0.length = 4 := rfl
  have hPos : l3.length ≥ 1 := by omega
  dsimp only
  rw [hPick]
  cases hl3 : l3 with
  | nil => rw [hl3] at hPos; simp at hPos
  | cons x _ =>
    dsimp only
    have hx3 : x ∈ l3 := by rw [hl3]; exact List.mem_cons_self
    have hx2 : x ∈ l2 ∧ o3 ≠ some x := by
      have h := List.mem_filter.mp hx3; exact ⟨h.1, fun heq => by simp [heq] at h⟩
    have hx1 : x ∈ l1 ∧ o2 ≠ some x := by
      have h := List.mem_filter.mp hx2.1; exact ⟨h.1, fun heq => by simp [heq] at h⟩
    have hx0 : o1 ≠ some x := by
      have h := List.mem_filter.mp hx1.1; exact fun heq => by simp [heq] at h
    exact ⟨hx0, hx1.2, hx2.2⟩

def witnessB3One (srcs : Nat → Option (Vertex 1)) : Vertex 1 :=
  tagToV1 (pickV1AvoidingThree (optV1Tag (srcs 0)) (optV1Tag (srcs 1)) (optV1Tag (srcs 2)))

theorem witnessB3One_spec (srcs : Nat → Option (Vertex 1)) :
    ¬ Burned3 apAdj srcs 3 (witnessB3One srcs) := by
  rcases pickV1AvoidingThree_spec (optV1Tag (srcs 0)) (optV1Tag (srcs 1)) (optV1Tag (srcs 2))
    with ⟨h0, h1, h2⟩
  let x := pickV1AvoidingThree (optV1Tag (srcs 0)) (optV1Tag (srcs 1)) (optV1Tag (srcs 2))
  have hTag : optV1Tag (some (tagToV1 x)) = some x := by cases x <;> rfl
  intro hB
  have hW : witnessB3One srcs = tagToV1 x := rfl
  rcases burned3_three_imp hB with hs0 | hs1 | hs2
  · have hEq0 : optV1Tag (srcs 0) = some x := by rw [hs0, hW]; exact hTag
    exact h0 hEq0
  · have hEq1 : optV1Tag (srcs 1) = some x := by rw [hs1, hW]; exact hTag
    exact h1 hEq1
  · have hEq2 : optV1Tag (srcs 2) = some x := by rw [hs2, hW]; exact hTag
    exact h2 hEq2

-- Unified Depth-2 Skeleton Analysis for k = 2 and all k = m + 3 >= 3
inductive Skel2 where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6
  deriving DecidableEq

abbrev D2Loc : Type := Sum Skel2 (Corner × Corner)

def skel2Vertex {n : Nat} : Skel2 → Vertex (n + 2)
  | .s0 => .inl .c0
  | .s1 => .inl .c1
  | .s2 => .inl .c2
  | .s3 => .inr .root
  | .s4 => .inr (.child .c0 .root)
  | .s5 => .inr (.child .c1 .root)
  | .s6 => .inr (.child .c2 .root)

def classifyV2 {n : Nat} : Vertex (n + 2) → D2Loc
  | .inl .c0 => .inl .s0
  | .inl .c1 => .inl .s1
  | .inl .c2 => .inl .s2
  | .inr .root => .inl .s3
  | .inr (.child .c0 .root) => .inl .s4
  | .inr (.child .c1 .root) => .inl .s5
  | .inr (.child .c2 .root) => .inl .s6
  | .inr (.child d1 (.child d2 _)) => .inr (d1, d2)

theorem classifyV2_skel {n : Nat} (s : Skel2) :
    classifyV2 (skel2Vertex (n := n) s) = .inl s := by
  cases s <;> rfl

theorem skel2Vertex_inj {n : Nat} {a b : Skel2}
    (h : skel2Vertex (n := n) a = skel2Vertex (n := n) b) : a = b := by
  have hc := congrArg classifyV2 h
  rw [classifyV2_skel, classifyV2_skel] at hc
  cases hc
  rfl

theorem eq_skel2_of_classifyV2 {n : Nat} {u : Vertex (n + 2)} {s : Skel2}
    (h : classifyV2 u = .inl s) : u = skel2Vertex s := by
  cases u with
  | inl c => cases c <;> cases h <;> rfl
  | inr w =>
    cases w with
    | root => cases h; rfl
    | child d1 w1 =>
      cases w1 with
      | root => cases d1 <;> cases h <;> rfl
      | child d2 _ => cases d1 <;> cases h

theorem classifyV2_of_d2Interior {m : Nat} {p : Corner × Corner} {v : Vertex (m + 3)}
    (hv : (d2Face p).interior v) : classifyV2 v = .inr p := by
  rcases hv with ⟨w, rfl⟩
  cases p with | mk d1 d2 => cases d1 <;> cases d2 <;> rfl

def skelAdj (a b : Skel2) : Bool :=
  match a, b with
  | .s0, .s1 | .s0, .s2 | .s0, .s3 | .s0, .s4 | .s0, .s6 => true
  | .s1, .s0 | .s1, .s2 | .s1, .s3 | .s1, .s4 | .s1, .s5 => true
  | .s2, .s0 | .s2, .s1 | .s2, .s3 | .s2, .s5 | .s2, .s6 => true
  | .s3, .s0 | .s3, .s1 | .s3, .s2 | .s3, .s4 | .s3, .s5 | .s3, .s6 => true
  | .s4, .s0 | .s4, .s1 | .s4, .s3 => true
  | .s5, .s1 | .s5, .s2 | .s5, .s3 => true
  | .s6, .s2 | .s6, .s0 | .s6, .s3 => true
  | _, _ => false

def faceCorners : Corner × Corner → Skel2 × Skel2 × Skel2
  | (.c0, .c0) => (.s0, .s1, .s4)
  | (.c0, .c1) => (.s1, .s3, .s4)
  | (.c0, .c2) => (.s3, .s0, .s4)
  | (.c1, .c0) => (.s1, .s2, .s5)
  | (.c1, .c1) => (.s2, .s3, .s5)
  | (.c1, .c2) => (.s3, .s1, .s5)
  | (.c2, .c0) => (.s2, .s0, .s6)
  | (.c2, .c1) => (.s0, .s3, .s6)
  | (.c2, .c2) => (.s3, .s2, .s6)

theorem d2Face_corner0_eq {m : Nat} (p : Corner × Corner) :
    (d2Face (m := m) p).apply (.inl .c0) = skel2Vertex (faceCorners p).1 := by
  rcases p with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> rfl

theorem d2Face_corner1_eq {m : Nat} (p : Corner × Corner) :
    (d2Face (m := m) p).apply (.inl .c1) = skel2Vertex (faceCorners p).2.1 := by
  rcases p with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> rfl

theorem d2Face_corner2_eq {m : Nat} (p : Corner × Corner) :
    (d2Face (m := m) p).apply (.inl .c2) = skel2Vertex (faceCorners p).2.2 := by
  rcases p with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> rfl

def onFaceBdry (p : Corner × Corner) (s : Skel2) : Bool :=
  let (a, b, c) := faceCorners p
  (s == a) || (s == b) || (s == c)

def locAdj (s : Skel2) : D2Loc → Bool
  | .inl s' => skelAdj s s'
  | .inr p => onFaceBdry p s

def locAdjOpt (s : Skel2) : Option D2Loc → Bool
  | some d => locAdj s d
  | none => false

theorem apAdj_skel_skel_imp {n : Nat} (a b : Skel2)
    (h : apAdj (skel2Vertex (n := n) a) (skel2Vertex (n := n) b)) :
    skelAdj a b = true := by
  cases a <;> cases b <;> first
    | rfl
    | exact False.elim (apAdj_irrefl _ h)
    | (rcases h with ⟨u', hu', hadj⟩;
       cases u' with
       | inl c => cases c <;> cases hu'
       | inr w => cases w <;> cases hu')

theorem apAdj_skel_imp_locAdj {n : Nat} (s : Skel2) (u : Vertex (n + 2))
    (h : apAdj (skel2Vertex s) u) : locAdj s (classifyV2 u) = true := by
  cases hcl : classifyV2 u with
  | inl s' =>
    have hu := eq_skel2_of_classifyV2 hcl
    rw [hu] at h
    exact apAdj_skel_skel_imp s s' h
  | inr p =>
    cases n with
    | zero =>
      cases u with
      | inl c => cases c <;> cases hcl
      | inr w =>
        cases w with
        | root => cases hcl
        | child d1 w1 =>
          cases w1 with
          | root => cases d1 <;> cases hcl
          | child _ w2 => exact nomatch w2
    | succ m =>
      have hv : (d2Face p).interior u := by
        cases u with
        | inl c => cases c <;> cases hcl
        | inr w =>
          cases w with
          | root => cases hcl
          | child d1 w1 =>
            cases w1 with
            | root => cases d1 <;> cases hcl
            | child d2 w2 =>
              cases d1 <;> cases hcl <;> exact ⟨w2, rfl⟩
      rcases (d2Face p).sep_property u (skel2Vertex s) hv (apAdj_symm h) with
        hInt | hC0 | hC1 | hC2
      · have hContr := classifyV2_of_d2Interior hInt
        rw [classifyV2_skel] at hContr
        cases hContr
      · rw [d2Face_corner0_eq] at hC0
        have hs := skel2Vertex_inj hC0
        subst hs
        rcases p with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> rfl
      · rw [d2Face_corner1_eq] at hC1
        have hs := skel2Vertex_inj hC1
        subst hs
        rcases p with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> rfl
      · rw [d2Face_corner2_eq] at hC2
        have hs := skel2Vertex_inj hC2
        subst hs
        rcases p with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> rfl

def isSameSkel : Option D2Loc → Option D2Loc → Bool
  | some (.inl a), some (.inl b) => a == b
  | _, _ => false

def isValidTriple (L0 L1 L2 : Option D2Loc) : Bool :=
  L0.isSome && L1.isSome && L2.isSome &&
  !(isSameSkel L0 L1) && !(isSameSkel L1 L2) && !(isSameSkel L2 L0)

def mayBurn3Pass (L0 L1 L2 : Option D2Loc) (s : Skel2) : Bool :=
  (L0 == some (.inl s)) || (L1 == some (.inl s)) || (L2 == some (.inl s)) ||
  (isValidTriple L0 L1 L2 && locAdjOpt s L0 && locAdjOpt s L1 && locAdjOpt s L2)

def mayBurn4 (L0 L1 L2 L3 : Option D2Loc) (s : Skel2) : Bool :=
  mayBurn3Pass L0 L1 L2 s || (L3 == some (.inl s))

theorem three_distinct_perm_of_three {α : Type} {u1 u2 u3 : α} {o0 o1 o2 : Option α}
    (h12 : u1 ≠ u2) (h23 : u2 ≠ u3) (h31 : u3 ≠ u1)
    (hu1 : o0 = some u1 ∨ o1 = some u1 ∨ o2 = some u1)
    (hu2 : o0 = some u2 ∨ o1 = some u2 ∨ o2 = some u2)
    (hu3 : o0 = some u3 ∨ o1 = some u3 ∨ o2 = some u3) :
    ∃ x0 x1 x2 : α,
      o0 = some x0 ∧ o1 = some x1 ∧ o2 = some x2 ∧
      x0 ≠ x1 ∧ x1 ≠ x2 ∧ x2 ≠ x0 ∧
      (x0 = u1 ∨ x0 = u2 ∨ x0 = u3) ∧
      (x1 = u1 ∨ x1 = u2 ∨ x1 = u3) ∧
      (x2 = u1 ∨ x2 = u2 ∨ x2 = u3) := by
  rcases hu1 with a0 | a1 | a2 <;>
  rcases hu2 with b0 | b1 | b2 <;>
  rcases hu3 with c0 | c1 | c2
  all_goals try exact False.elim (h12 (Option.some.inj (a0.symm.trans b0)))
  all_goals try exact False.elim (h12 (Option.some.inj (a1.symm.trans b1)))
  all_goals try exact False.elim (h12 (Option.some.inj (a2.symm.trans b2)))
  all_goals try exact False.elim (h23 (Option.some.inj (b0.symm.trans c0)))
  all_goals try exact False.elim (h23 (Option.some.inj (b1.symm.trans c1)))
  all_goals try exact False.elim (h23 (Option.some.inj (b2.symm.trans c2)))
  all_goals try exact False.elim (h31 (Option.some.inj (c0.symm.trans a0)))
  all_goals try exact False.elim (h31 (Option.some.inj (c1.symm.trans a1)))
  all_goals try exact False.elim (h31 (Option.some.inj (c2.symm.trans a2)))
  · exact ⟨u1, u2, u3, a0, b1, c2, h12, h23, h31,
      Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  · exact ⟨u1, u3, u2, a0, c1, b2, h31.symm, h23.symm, h12.symm,
      Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
  · exact ⟨u2, u1, u3, b0, a1, c2, h12.symm, h31.symm, h23.symm,
      Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨u3, u1, u2, c0, a1, b2, h31, h12, h23,
      Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨u2, u3, u1, b0, c1, a2, h23, h31, h12,
      Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩
  · exact ⟨u3, u2, u1, c0, b1, a2, h23.symm, h12.symm, h31.symm,
      Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩

theorem burned3_four_skel_imp_mayBurn4 {n : Nat}
    (srcs : Nat → Option (Vertex (n + 2))) (s : Skel2)
    (hB : Burned3 apAdj srcs 4 (skel2Vertex s)) :
    mayBurn4 ((srcs 0).map classifyV2) ((srcs 1).map classifyV2)
      ((srcs 2).map classifyV2) ((srcs 3).map classifyV2) s = true := by
  rcases hB with h3 | hS3 | ⟨u1, u2, u3, h12, h23, h31, ha1, ha2, ha3, hB1, hB2, hB3⟩
  · rcases burned3_three_imp h3 with hs0 | hs1 | hs2
    · simp [mayBurn4, mayBurn3Pass, hs0, classifyV2_skel]
    · simp [mayBurn4, mayBurn3Pass, hs1, classifyV2_skel]
    · simp [mayBurn4, mayBurn3Pass, hs2, classifyV2_skel]
  · simp [mayBurn4, hS3, classifyV2_skel]
  · rcases three_distinct_perm_of_three h12 h23 h31
      (burned3_three_imp hB1) (burned3_three_imp hB2) (burned3_three_imp hB3)
      with ⟨x0, x1, x2, hx0, hx1, hx2, hne01, hne12, hne20, hm0, hm1, hm2⟩
    have hadj0 : apAdj (skel2Vertex s) x0 := by rcases hm0 with rfl | rfl | rfl <;> assumption
    have hadj1 : apAdj (skel2Vertex s) x1 := by rcases hm1 with rfl | rfl | rfl <;> assumption
    have hadj2 : apAdj (skel2Vertex s) x2 := by rcases hm2 with rfl | rfl | rfl <;> assumption
    have hl0 := apAdj_skel_imp_locAdj s x0 hadj0
    have hl1 := apAdj_skel_imp_locAdj s x1 hadj1
    have hl2 := apAdj_skel_imp_locAdj s x2 hadj2
    have hns01 : isSameSkel (some (classifyV2 x0)) (some (classifyV2 x1)) = false := by
      cases hc0 : classifyV2 x0 with
      | inr _ => rfl
      | inl a0 =>
        cases hc1 : classifyV2 x1 with
        | inr _ => rfl
        | inl a1 =>
          simp [isSameSkel]
          intro heq; subst heq
          exact hne01 ((eq_skel2_of_classifyV2 hc0).trans (eq_skel2_of_classifyV2 hc1).symm)
    have hns12 : isSameSkel (some (classifyV2 x1)) (some (classifyV2 x2)) = false := by
      cases hc1 : classifyV2 x1 with
      | inr _ => rfl
      | inl a1 =>
        cases hc2 : classifyV2 x2 with
        | inr _ => rfl
        | inl a2 =>
          simp [isSameSkel]
          intro heq; subst heq
          exact hne12 ((eq_skel2_of_classifyV2 hc1).trans (eq_skel2_of_classifyV2 hc2).symm)
    have hns20 : isSameSkel (some (classifyV2 x2)) (some (classifyV2 x0)) = false := by
      cases hc2 : classifyV2 x2 with
      | inr _ => rfl
      | inl a2 =>
        cases hc0 : classifyV2 x0 with
        | inr _ => rfl
        | inl a0 =>
          simp [isSameSkel]
          intro heq; subst heq
          exact hne20 ((eq_skel2_of_classifyV2 hc2).trans (eq_skel2_of_classifyV2 hc0).symm)
    have hvt : isValidTriple (some (classifyV2 x0)) (some (classifyV2 x1)) (some (classifyV2 x2)) = true := by
      simp [isValidTriple, hns01, hns12, hns20]
    simp [mayBurn4, mayBurn3Pass, hx0, hx1, hx2, hvt, locAdjOpt, hl0, hl1, hl2]

-- Counting & Pigeonhole on `Skel2` (7 vertices) and `Corner × Corner` (9 faces)
def b2n (b : Bool) : Nat := if b then 1 else 0

def countSkel (f : Skel2 → Bool) : Nat :=
  b2n (f .s0) + b2n (f .s1) + b2n (f .s2) + b2n (f .s3) +
  b2n (f .s4) + b2n (f .s5) + b2n (f .s6)

def countFaces (g : Corner × Corner → Bool) : Nat :=
  b2n (g (.c0, .c0)) + b2n (g (.c0, .c1)) + b2n (g (.c0, .c2)) +
  b2n (g (.c1, .c0)) + b2n (g (.c1, .c1)) + b2n (g (.c1, .c2)) +
  b2n (g (.c2, .c0)) + b2n (g (.c2, .c1)) + b2n (g (.c2, .c2))

def isHit3 (L0 L1 L2 : Option D2Loc) (p : Corner × Corner) : Bool :=
  (L0 == some (.inr p)) || (L1 == some (.inr p)) || (L2 == some (.inr p))

def isHit4 (L0 L1 L2 L3 : Option D2Loc) (p : Corner × Corner) : Bool :=
  isHit3 L0 L1 L2 p || (L3 == some (.inr p))

def isHit5 (L0 L1 L2 L3 L4 : Option D2Loc) (p : Corner × Corner) : Bool :=
  isHit4 L0 L1 L2 L3 p || (L4 == some (.inr p))

theorem b2n_or_le_add (a b : Bool) : b2n (a || b) ≤ b2n a + b2n b := by
  cases a <;> cases b <;> simp [b2n]

theorem b2n_mono {a b : Bool} (h : a = true → b = true) : b2n a ≤ b2n b := by
  cases a with
  | false => exact Nat.zero_le _
  | true => rw [h rfl]; exact Nat.le_refl _

theorem countSkel_mono {f g : Skel2 → Bool} (h : ∀ s, f s = true → g s = true) :
    countSkel f ≤ countSkel g := by
  have h0 := b2n_mono (h .s0)
  have h1 := b2n_mono (h .s1)
  have h2 := b2n_mono (h .s2)
  have h3 := b2n_mono (h .s3)
  have h4 := b2n_mono (h .s4)
  have h5 := b2n_mono (h .s5)
  have h6 := b2n_mono (h .s6)
  unfold countSkel
  omega

theorem countSkel_add_one (f : Skel2 → Bool) (a : Skel2) :
    countSkel (fun s => f s || (s == a)) ≤ countSkel f + 1 := by
  have h0 := b2n_or_le_add (f .s0) (.s0 == a)
  have h1 := b2n_or_le_add (f .s1) (.s1 == a)
  have h2 := b2n_or_le_add (f .s2) (.s2 == a)
  have h3 := b2n_or_le_add (f .s3) (.s3 == a)
  have h4 := b2n_or_le_add (f .s4) (.s4 == a)
  have h5 := b2n_or_le_add (f .s5) (.s5 == a)
  have h6 := b2n_or_le_add (f .s6) (.s6 == a)
  have hOne : b2n (.s0 == a) + b2n (.s1 == a) + b2n (.s2 == a) + b2n (.s3 == a) +
      b2n (.s4 == a) + b2n (.s5 == a) + b2n (.s6 == a) = 1 := by
    cases a <;> rfl
  unfold countSkel
  dsimp only
  omega

theorem countSkel_add_opt (f : Skel2 → Bool) (L : Option D2Loc) :
    countSkel (fun s => f s || (L == some (.inl s))) ≤
    countSkel f + (match L with | some (.inl _) => 1 | _ => 0) := by
  cases L with
  | none =>
    have hFalse : ∀ s : Skel2, ((none : Option D2Loc) == some (.inl s)) = false :=
      fun _ => rfl
    simp only [hFalse, Bool.or_false, Nat.add_zero]
    exact Nat.le_refl _
  | some d =>
    cases d with
    | inr p =>
      have hFalse : ∀ s : Skel2, ((some (.inr p) : Option D2Loc) == some (.inl s)) = false :=
        fun _ => rfl
      simp only [hFalse, Bool.or_false, Nat.add_zero]
      exact Nat.le_refl _
    | inl a =>
      have hEq : ∀ s : Skel2, ((some (.inl a) : Option D2Loc) == some (.inl s)) = (s == a) := by
        intro s; cases a <;> cases s <;> rfl
      simp only [hEq]
      exact countSkel_add_one f a

theorem countFaces_add_one (g : Corner × Corner → Bool) (p0 : Corner × Corner) :
    countFaces (fun p => g p || (p == p0)) ≤ countFaces g + 1 := by
  have h00 := b2n_or_le_add (g (.c0, .c0)) ((.c0, .c0) == p0)
  have h01 := b2n_or_le_add (g (.c0, .c1)) ((.c0, .c1) == p0)
  have h02 := b2n_or_le_add (g (.c0, .c2)) ((.c0, .c2) == p0)
  have h10 := b2n_or_le_add (g (.c1, .c0)) ((.c1, .c0) == p0)
  have h11 := b2n_or_le_add (g (.c1, .c1)) ((.c1, .c1) == p0)
  have h12 := b2n_or_le_add (g (.c1, .c2)) ((.c1, .c2) == p0)
  have h20 := b2n_or_le_add (g (.c2, .c0)) ((.c2, .c0) == p0)
  have h21 := b2n_or_le_add (g (.c2, .c1)) ((.c2, .c1) == p0)
  have h22 := b2n_or_le_add (g (.c2, .c2)) ((.c2, .c2) == p0)
  have hOne :
      b2n ((.c0, .c0) == p0) + b2n ((.c0, .c1) == p0) + b2n ((.c0, .c2) == p0) +
      b2n ((.c1, .c0) == p0) + b2n ((.c1, .c1) == p0) + b2n ((.c1, .c2) == p0) +
      b2n ((.c2, .c0) == p0) + b2n ((.c2, .c1) == p0) + b2n ((.c2, .c2) == p0) = 1 := by
    rcases p0 with ⟨b1, b2⟩; cases b1 <;> cases b2 <;> rfl
  unfold countFaces
  dsimp only
  omega

theorem countFaces_add_opt (g : Corner × Corner → Bool) (L : Option D2Loc) :
    countFaces (fun p => g p || (L == some (.inr p))) ≤
    countFaces g + (match L with | some (.inr _) => 1 | _ => 0) := by
  cases L with
  | none =>
    have hFalse : ∀ p : Corner × Corner, ((none : Option D2Loc) == some (.inr p)) = false :=
      fun _ => rfl
    simp only [hFalse, Bool.or_false, Nat.add_zero]
    exact Nat.le_refl _
  | some d =>
    cases d with
    | inl a =>
      have hFalse : ∀ p : Corner × Corner, ((some (.inl a) : Option D2Loc) == some (.inr p)) = false :=
        fun _ => rfl
      simp only [hFalse, Bool.or_false, Nat.add_zero]
      exact Nat.le_refl _
    | inr p0 =>
      have hEq : ∀ p : Corner × Corner,
          ((some (.inr p0) : Option D2Loc) == some (.inr p)) = (p == p0) := by
        intro p
        rcases p0 with ⟨a1, a2⟩; rcases p with ⟨b1, b2⟩
        cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
      simp only [hEq]
      exact countFaces_add_one g p0

theorem isHit3_le_add (L0 L1 L2 : Option D2Loc) :
    countFaces (isHit3 L0 L1 L2) ≤
      (match L0 with | some (.inr _) => 1 | _ => 0) +
      (match L1 with | some (.inr _) => 1 | _ => 0) +
      (match L2 with | some (.inr _) => 1 | _ => 0) := by
  have hz : countFaces (fun _ => false) = 0 := rfl
  have h1 := countFaces_add_opt (fun _ => false) L0
  have h2 := countFaces_add_opt (fun p => false || (L0 == some (.inr p))) L1
  have h3 := countFaces_add_opt
    (fun p => (false || (L0 == some (.inr p))) || (L1 == some (.inr p))) L2
  have hEq : isHit3 L0 L1 L2 =
      (fun p => ((false || (L0 == some (.inr p))) || (L1 == some (.inr p))) || (L2 == some (.inr p))) := by
    funext p; unfold isHit3; simp
  rw [hEq]
  omega

theorem mayBurn3Pass_iff (L0 L1 L2 : Option D2Loc) (s : Skel2) :
    mayBurn3Pass L0 L1 L2 s = true ↔
      (L0 == some (.inl s)) = true ∨
      (L1 == some (.inl s)) = true ∨
      (L2 == some (.inl s)) = true ∨
      (isValidTriple L0 L1 L2 = true ∧
       locAdjOpt s L0 = true ∧
       locAdjOpt s L1 = true ∧
       locAdjOpt s L2 = true) := by
  unfold mayBurn3Pass
  simp only [Bool.or_eq_true, Bool.and_eq_true, or_assoc, and_assoc]

theorem opt_inl_beq_skel (a s : Skel2) :
    ((some (.inl a) : Option D2Loc) == some (.inl s)) = (a == s) := rfl

theorem opt_inr_beq_skel_false (p : Corner × Corner) (s : Skel2) :
    ((some (.inr p) : Option D2Loc) == some (.inl s)) = false := rfl

theorem skel_beq_comm (a b : Skel2) : (a == b) = (b == a) := by
  cases a <;> cases b <;> rfl

-- Finite structural sublemmas for `countSkel (mayBurn3Pass L0 L1 L2) + countFaces (isHit3 L0 L1 L2) <= 5`
theorem skel_three_distinct_bound (a b c : Skel2)
    (hab : (a == b) = false) (hbc : (b == c) = false) (hca : (c == a) = false) :
    countSkel (fun s => (a == s) || (b == s) || (c == s) ||
      (skelAdj s a && skelAdj s b && skelAdj s c)) ≤ 5 := by
  cases a <;> cases b <;> cases c <;> (unfold countSkel b2n skelAdj at *; simp_all)

theorem one_face_two_skel_bound (p : Corner × Corner) (a b : Skel2)
    (hab : (a == b) = false) :
    countSkel (fun s => (a == s) || (b == s) ||
      (onFaceBdry p s && skelAdj s a && skelAdj s b)) ≤ 4 := by
  rcases p with ⟨d1, d2⟩
  cases d1 <;> cases d2 <;> cases a <;> cases b <;>
    (unfold countSkel b2n onFaceBdry faceCorners skelAdj at *; simp_all)

theorem one_face_one_skel_bound (p : Corner × Corner) (a : Skel2) :
    countSkel (fun s => (a == s) || onFaceBdry p s) ≤ 4 := by
  rcases p with ⟨d1, d2⟩
  cases d1 <;> cases d2 <;> cases a <;>
    (unfold countSkel b2n onFaceBdry faceCorners; simp)

theorem two_faces_common_bound (p1 p2 : Corner × Corner) (hne : p1 ≠ p2) :
    countSkel (fun s => onFaceBdry p1 s && onFaceBdry p2 s) ≤ 2 := by
  rcases p1 with ⟨a1, a2⟩; rcases p2 with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> first
    | exact False.elim (hne rfl)
    | (unfold countSkel b2n onFaceBdry faceCorners; simp)

theorem one_face_only_bound (p : Corner × Corner) :
    countSkel (fun s => onFaceBdry p s) ≤ 3 := by
  rcases p with ⟨d1, d2⟩
  cases d1 <;> cases d2 <;> (unfold countSkel b2n onFaceBdry faceCorners; simp)

theorem countFaces_single (p0 : Corner × Corner) :
    countFaces (fun p => p0 == p) = 1 := by
  rcases p0 with ⟨a1, a2⟩
  cases a1 <;> cases a2 <;> rfl

theorem mayBurn3Pass_hit3_le_five (L0 L1 L2 : Option D2Loc) :
    countSkel (mayBurn3Pass L0 L1 L2) + countFaces (isHit3 L0 L1 L2) ≤ 5 := by
  cases hvt : isValidTriple L0 L1 L2 with
  | false =>
    have hSkelEq : countSkel (mayBurn3Pass L0 L1 L2) =
        countSkel (fun s => ((false || (L0 == some (.inl s))) || (L1 == some (.inl s))) || (L2 == some (.inl s))) := by
      have hFun : mayBurn3Pass L0 L1 L2 =
          (fun s => ((false || (L0 == some (.inl s))) || (L1 == some (.inl s))) || (L2 == some (.inl s))) := by
        funext s; unfold mayBurn3Pass; rw [hvt]; simp
      rw [hFun]
    have hs0 := countSkel_add_opt (fun _ => false) L0
    have hs1 := countSkel_add_opt (fun s => false || (L0 == some (.inl s))) L1
    have hs2 := countSkel_add_opt (fun s => (false || (L0 == some (.inl s))) || (L1 == some (.inl s))) L2
    have hzS : countSkel (fun _ => false) = 0 := rfl
    have hf := isHit3_le_add L0 L1 L2
    have hb0 : (match L0 with | some (.inl _) => 1 | _ => 0) + (match L0 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by
      cases L0 with | none => simp | some d => cases d <;> simp
    have hb1 : (match L1 with | some (.inl _) => 1 | _ => 0) + (match L1 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by
      cases L1 with | none => simp | some d => cases d <;> simp
    have hb2 : (match L2 with | some (.inl _) => 1 | _ => 0) + (match L2 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by
      cases L2 with | none => simp | some d => cases d <;> simp
    rw [hSkelEq]
    omega
  | true =>
    cases L0 with
    | none => simp [isValidTriple] at hvt
    | some d0 =>
      cases L1 with
      | none => simp [isValidTriple] at hvt
      | some d1 =>
        cases L2 with
        | none => simp [isValidTriple] at hvt
        | some d2 =>
          cases d0 with
          | inl a =>
            cases d1 with
            | inl b =>
              cases d2 with
              | inl c =>
                simp [isValidTriple, isSameSkel] at hvt
                rcases hvt with ⟨⟨hab, hbc⟩, hca⟩
                have hab' : (a == b) = false := by cases h : (a == b) <;> simp_all
                have hbc' : (b == c) = false := by cases h : (b == c) <;> simp_all
                have hca' : (c == a) = false := by cases h : (c == a) <;> simp_all
                have hF := isHit3_le_add (some (.inl a)) (some (.inl b)) (some (.inl c))
                dsimp only at hF
                have hS : countSkel (mayBurn3Pass (some (.inl a)) (some (.inl b)) (some (.inl c))) ≤ 5 := by
                  refine Nat.le_trans (countSkel_mono ?_) (skel_three_distinct_bound a b c hab' hbc' hca')
                  intro s hs
                  rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, ha1, ha2⟩
                  · simp only [opt_inl_beq_skel] at h0; simp [h0]
                  · simp only [opt_inl_beq_skel] at h1; simp [h1]
                  · simp only [opt_inl_beq_skel] at h2; simp [h2]
                  · dsimp only [locAdjOpt, locAdj] at ha0 ha1 ha2; simp [ha0, ha1, ha2]
                omega
              | inr p =>
                simp [isValidTriple, isSameSkel] at hvt
                have hab' : (a == b) = false := by cases h : (a == b) <;> simp_all
                have hF := isHit3_le_add (some (.inl a)) (some (.inl b)) (some (.inr p))
                dsimp only at hF
                have hS : countSkel (mayBurn3Pass (some (.inl a)) (some (.inl b)) (some (.inr p))) ≤ 4 := by
                  refine Nat.le_trans (countSkel_mono ?_) (one_face_two_skel_bound p a b hab')
                  intro s hs
                  rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, ha1, ha2⟩
                  · simp only [opt_inl_beq_skel] at h0; simp [h0]
                  · simp only [opt_inl_beq_skel] at h1; simp [h1]
                  · cases h2
                  · dsimp only [locAdjOpt, locAdj] at ha0 ha1 ha2; simp [ha0, ha1, ha2]
                omega
            | inr p =>
              cases d2 with
              | inl b =>
                simp [isValidTriple, isSameSkel] at hvt
                have hab' : (a == b) = false := by cases a <;> cases b <;> simp_all
                have hF := isHit3_le_add (some (.inl a)) (some (.inr p)) (some (.inl b))
                dsimp only at hF
                have hS : countSkel (mayBurn3Pass (some (.inl a)) (some (.inr p)) (some (.inl b))) ≤ 4 := by
                  refine Nat.le_trans (countSkel_mono ?_) (one_face_two_skel_bound p a b hab')
                  intro s hs
                  rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, ha1, ha2⟩
                  · simp only [opt_inl_beq_skel] at h0; simp [h0]
                  · cases h1
                  · simp only [opt_inl_beq_skel] at h2; simp [h2]
                  · dsimp only [locAdjOpt, locAdj] at ha0 ha1 ha2; simp [ha0, ha1, ha2]
                omega
              | inr p2 =>
                by_cases hpEq : p = p2
                · subst hpEq
                  have hId : isHit3 (some (.inl a)) (some (.inr p)) (some (.inr p)) =
                      isHit3 (some (.inl a)) none (some (.inr p)) := by
                    funext q; unfold isHit3; simp
                  have hF := isHit3_le_add (some (.inl a)) none (some (.inr p))
                  dsimp only at hF
                  rw [← hId] at hF
                  have hS : countSkel (mayBurn3Pass (some (.inl a)) (some (.inr p)) (some (.inr p))) ≤ 4 := by
                    refine Nat.le_trans (countSkel_mono ?_) (one_face_one_skel_bound p a)
                    intro s hs
                    rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, _, ha1, _⟩
                    · simp only [opt_inl_beq_skel] at h0; simp [h0]
                    · cases h1
                    · cases h2
                    · dsimp only [locAdjOpt, locAdj] at ha1; simp [ha1]
                  omega
                · have hF := isHit3_le_add (some (.inl a)) (some (.inr p)) (some (.inr p2))
                  dsimp only at hF
                  have h1 := countSkel_add_one (fun s => onFaceBdry p s && onFaceBdry p2 s) a
                  have h2 := two_faces_common_bound p p2 hpEq
                  have hBound3 : countSkel (fun s => (onFaceBdry p s && onFaceBdry p2 s) || (s == a)) ≤ 3 := by
                    omega
                  have hS : countSkel (mayBurn3Pass (some (.inl a)) (some (.inr p)) (some (.inr p2))) ≤ 3 := by
                    refine Nat.le_trans (countSkel_mono ?_) hBound3
                    intro s hs
                    rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, _, ha1, ha2⟩
                    · simp only [opt_inl_beq_skel, skel_beq_comm a s] at h0; simp [h0]
                    · cases h1
                    · cases h2
                    · dsimp only [locAdjOpt, locAdj] at ha1 ha2; simp [ha1, ha2]
                  omega
          | inr p =>
            cases d1 with
            | inl a =>
              cases d2 with
              | inl b =>
                simp [isValidTriple, isSameSkel] at hvt
                have hab' : (a == b) = false := by cases h : (a == b) <;> simp_all
                have hF := isHit3_le_add (some (.inr p)) (some (.inl a)) (some (.inl b))
                dsimp only at hF
                have hS : countSkel (mayBurn3Pass (some (.inr p)) (some (.inl a)) (some (.inl b))) ≤ 4 := by
                  refine Nat.le_trans (countSkel_mono ?_) (one_face_two_skel_bound p a b hab')
                  intro s hs
                  rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, ha1, ha2⟩
                  · cases h0
                  · simp only [opt_inl_beq_skel] at h1; simp [h1]
                  · simp only [opt_inl_beq_skel] at h2; simp [h2]
                  · dsimp only [locAdjOpt, locAdj] at ha0 ha1 ha2; simp [ha0, ha1, ha2]
                omega
              | inr p2 =>
                by_cases hpEq : p = p2
                · subst hpEq
                  have hId : isHit3 (some (.inr p)) (some (.inl a)) (some (.inr p)) =
                      isHit3 none (some (.inl a)) (some (.inr p)) := by
                    funext q; unfold isHit3
                    have hFalse : ((some (.inl a) : Option D2Loc) == some (.inr q)) = false := rfl
                    simp [hFalse]
                  have hF := isHit3_le_add none (some (.inl a)) (some (.inr p))
                  dsimp only at hF
                  rw [← hId] at hF
                  have hS : countSkel (mayBurn3Pass (some (.inr p)) (some (.inl a)) (some (.inr p))) ≤ 4 := by
                    refine Nat.le_trans (countSkel_mono ?_) (one_face_one_skel_bound p a)
                    intro s hs
                    rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, _, _⟩
                    · cases h0
                    · simp only [opt_inl_beq_skel] at h1; simp [h1]
                    · cases h2
                    · dsimp only [locAdjOpt, locAdj] at ha0; simp [ha0]
                  omega
                · have hF := isHit3_le_add (some (.inr p)) (some (.inl a)) (some (.inr p2))
                  dsimp only at hF
                  have h1 := countSkel_add_one (fun s => onFaceBdry p s && onFaceBdry p2 s) a
                  have h2 := two_faces_common_bound p p2 hpEq
                  have hBound3 : countSkel (fun s => (onFaceBdry p s && onFaceBdry p2 s) || (s == a)) ≤ 3 := by
                    omega
                  have hS : countSkel (mayBurn3Pass (some (.inr p)) (some (.inl a)) (some (.inr p2))) ≤ 3 := by
                    refine Nat.le_trans (countSkel_mono ?_) hBound3
                    intro s hs
                    rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, _, ha2⟩
                    · cases h0
                    · simp only [opt_inl_beq_skel, skel_beq_comm a s] at h1; simp [h1]
                    · cases h2
                    · dsimp only [locAdjOpt, locAdj] at ha0 ha2; simp [ha0, ha2]
                  omega
            | inr p2 =>
              cases d2 with
              | inl a =>
                by_cases hpEq : p = p2
                · subst hpEq
                  have hId : isHit3 (some (.inr p)) (some (.inr p)) (some (.inl a)) =
                      isHit3 none (some (.inr p)) (some (.inl a)) := by
                    funext q; unfold isHit3; simp
                  have hF := isHit3_le_add none (some (.inr p)) (some (.inl a))
                  dsimp only at hF
                  rw [← hId] at hF
                  have hS : countSkel (mayBurn3Pass (some (.inr p)) (some (.inr p)) (some (.inl a))) ≤ 4 := by
                    refine Nat.le_trans (countSkel_mono ?_) (one_face_one_skel_bound p a)
                    intro s hs
                    rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, _, _⟩
                    · cases h0
                    · cases h1
                    · simp only [opt_inl_beq_skel] at h2; simp [h2]
                    · dsimp only [locAdjOpt, locAdj] at ha0; simp [ha0]
                  omega
                · have hF := isHit3_le_add (some (.inr p)) (some (.inr p2)) (some (.inl a))
                  dsimp only at hF
                  have h1 := countSkel_add_one (fun s => onFaceBdry p s && onFaceBdry p2 s) a
                  have h2 := two_faces_common_bound p p2 hpEq
                  have hBound3 : countSkel (fun s => (onFaceBdry p s && onFaceBdry p2 s) || (s == a)) ≤ 3 := by
                    omega
                  have hS : countSkel (mayBurn3Pass (some (.inr p)) (some (.inr p2)) (some (.inl a))) ≤ 3 := by
                    refine Nat.le_trans (countSkel_mono ?_) hBound3
                    intro s hs
                    rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, ha1, _⟩
                    · cases h0
                    · cases h1
                    · simp only [opt_inl_beq_skel, skel_beq_comm a s] at h2; simp [h2]
                    · dsimp only [locAdjOpt, locAdj] at ha0 ha1; simp [ha0, ha1]
                  omega
              | inr p3 =>
                cases hp12 : (p == p2) with
                | false =>
                  have hne12 : p ≠ p2 := fun h => by subst h; simp at hp12
                  have hF := isHit3_le_add (some (.inr p)) (some (.inr p2)) (some (.inr p3))
                  dsimp only at hF
                  have hS : countSkel (mayBurn3Pass (some (.inr p)) (some (.inr p2)) (some (.inr p3))) ≤ 2 := by
                    refine Nat.le_trans (countSkel_mono ?_) (two_faces_common_bound p p2 hne12)
                    intro s hs
                    rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, ha1, _⟩
                    · cases h0
                    · cases h1
                    · cases h2
                    · dsimp only [locAdjOpt, locAdj] at ha0 ha1; simp [ha0, ha1]
                  omega
                | true =>
                  have heq12 : p = p2 := beq_iff_eq.mp hp12
                  subst heq12
                  cases hp13 : (p == p3) with
                  | true =>
                    have heq13 : p = p3 := beq_iff_eq.mp hp13
                    subst heq13
                    have hId : isHit3 (some (.inr p)) (some (.inr p)) (some (.inr p)) =
                        isHit3 none none (some (.inr p)) := by
                      funext q; unfold isHit3; simp
                    have hF := isHit3_le_add none none (some (.inr p))
                    dsimp only at hF
                    rw [← hId] at hF
                    have hS : countSkel (mayBurn3Pass (some (.inr p)) (some (.inr p)) (some (.inr p))) ≤ 3 := by
                      refine Nat.le_trans (countSkel_mono ?_) (one_face_only_bound p)
                      intro s hs
                      rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, _, _⟩
                      · cases h0
                      · cases h1
                      · cases h2
                      · dsimp only [locAdjOpt, locAdj] at ha0; exact ha0
                    omega
                  | false =>
                    have hne13 : p ≠ p3 := fun h => by subst h; simp at hp13
                    have hId : isHit3 (some (.inr p)) (some (.inr p)) (some (.inr p3)) =
                        isHit3 none (some (.inr p)) (some (.inr p3)) := by
                      funext q; unfold isHit3; simp
                    have hF := isHit3_le_add none (some (.inr p)) (some (.inr p3))
                    dsimp only at hF
                    rw [← hId] at hF
                    have hS : countSkel (mayBurn3Pass (some (.inr p)) (some (.inr p)) (some (.inr p3))) ≤ 2 := by
                      refine Nat.le_trans (countSkel_mono ?_) (two_faces_common_bound p p3 hne13)
                      intro s hs
                      rcases (mayBurn3Pass_iff _ _ _ s).mp hs with h0 | h1 | h2 | ⟨_, ha0, _, ha2⟩
                      · cases h0
                      · cases h1
                      · cases h2
                      · dsimp only [locAdjOpt, locAdj] at ha0 ha2; simp [ha0, ha2]
                    omega

theorem mayBurn4_hit4_le_six (L0 L1 L2 L3 : Option D2Loc) :
    countSkel (mayBurn4 L0 L1 L2 L3) + countFaces (isHit4 L0 L1 L2 L3) ≤ 6 := by
  have h3 := mayBurn3Pass_hit3_le_five L0 L1 L2
  have hs := countSkel_add_opt (mayBurn3Pass L0 L1 L2) L3
  have hf := countFaces_add_opt (isHit3 L0 L1 L2) L3
  have hb : (match L3 with | some (.inl _) => 1 | _ => 0) +
            (match L3 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by
    cases L3 with | none => simp | some d => cases d <;> simp
  unfold mayBurn4 isHit4
  omega

-- Constructive picker for `k = 2`
def pickSkelFalse (f : Skel2 → Bool) : Skel2 :=
  if !(f .s0) then .s0
  else if !(f .s1) then .s1
  else if !(f .s2) then .s2
  else if !(f .s3) then .s3
  else if !(f .s4) then .s4
  else if !(f .s5) then .s5
  else .s6

theorem pickSkelFalse_spec (f : Skel2 → Bool) (h : countSkel f < 7) :
    f (pickSkelFalse f) = false := by
  unfold countSkel b2n pickSkelFalse at *
  cases h0 : f .s0 <;> cases h1 : f .s1 <;> cases h2 : f .s2 <;> cases h3 : f .s3 <;>
  cases h4 : f .s4 <;> cases h5 : f .s5 <;> cases h6 : f .s6 <;> simp_all

def witnessB3Two (srcs : Nat → Option (Vertex 2)) : Vertex 2 :=
  let f := mayBurn4 ((srcs 0).map classifyV2) ((srcs 1).map classifyV2)
    ((srcs 2).map classifyV2) ((srcs 3).map classifyV2)
  skel2Vertex (pickSkelFalse f)

theorem witnessB3Two_spec (srcs : Nat → Option (Vertex 2)) :
    ¬ Burned3 apAdj srcs 4 (witnessB3Two srcs) := by
  let L0 := (srcs 0).map classifyV2
  let L1 := (srcs 1).map classifyV2
  let L2 := (srcs 2).map classifyV2
  let L3 := (srcs 3).map classifyV2
  have hsum := mayBurn4_hit4_le_six L0 L1 L2 L3
  have hlt : countSkel (mayBurn4 L0 L1 L2 L3) < 7 := by omega
  have hFalse := pickSkelFalse_spec (mayBurn4 L0 L1 L2 L3) hlt
  intro hB
  have hTrue := burned3_four_skel_imp_mayBurn4 srcs (pickSkelFalse (mayBurn4 L0 L1 L2 L3)) hB
  rw [hFalse] at hTrue
  cases hTrue

-- Constructive protected-unhit depth-2 face picker for `k = m + 3 >= 3`
def isProtectedFace (f : Skel2 → Bool) (p : Corner × Corner) : Bool :=
  let (a, b, c) := faceCorners p
  !(f a) || !(f b) || !(f c)

theorem protected_expansion_bound (f : Skel2 → Bool) (h : countSkel f ≤ 6) :
    countFaces (isProtectedFace f) ≥ min 9 (7 - countSkel f + 2) := by
  unfold countSkel countFaces isProtectedFace faceCorners b2n at *
  cases h0 : f .s0 <;> cases h1 : f .s1 <;> cases h2 : f .s2 <;> cases h3 : f .s3 <;>
  cases h4 : f .s4 <;> cases h5 : f .s5 <;> cases h6 : f .s6 <;> simp_all

theorem countFaces_le_nine (g : Corner × Corner → Bool) : countFaces g ≤ 9 := by
  have h00 : b2n (g (.c0, .c0)) ≤ 1 := by cases g (.c0, .c0) <;> simp [b2n]
  have h01 : b2n (g (.c0, .c1)) ≤ 1 := by cases g (.c0, .c1) <;> simp [b2n]
  have h02 : b2n (g (.c0, .c2)) ≤ 1 := by cases g (.c0, .c2) <;> simp [b2n]
  have h10 : b2n (g (.c1, .c0)) ≤ 1 := by cases g (.c1, .c0) <;> simp [b2n]
  have h11 : b2n (g (.c1, .c1)) ≤ 1 := by cases g (.c1, .c1) <;> simp [b2n]
  have h12 : b2n (g (.c1, .c2)) ≤ 1 := by cases g (.c1, .c2) <;> simp [b2n]
  have h20 : b2n (g (.c2, .c0)) ≤ 1 := by cases g (.c2, .c0) <;> simp [b2n]
  have h21 : b2n (g (.c2, .c1)) ≤ 1 := by cases g (.c2, .c1) <;> simp [b2n]
  have h22 : b2n (g (.c2, .c2)) ≤ 1 := by cases g (.c2, .c2) <;> simp [b2n]
  unfold countFaces
  omega

theorem isHit4_le_four (L0 L1 L2 L3 : Option D2Loc) :
    countFaces (isHit4 L0 L1 L2 L3) ≤ 4 := by
  have h3 := isHit3_le_add L0 L1 L2
  have h4 := countFaces_add_opt (isHit3 L0 L1 L2) L3
  have b0 : (match L0 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by cases L0 with | none => simp | some d => cases d <;> simp
  have b1 : (match L1 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by cases L1 with | none => simp | some d => cases d <;> simp
  have b2 : (match L2 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by cases L2 with | none => simp | some d => cases d <;> simp
  have b3 : (match L3 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by cases L3 with | none => simp | some d => cases d <;> simp
  unfold isHit4
  omega

def pickProtUnhitFace (prot hit : Corner × Corner → Bool) : Corner × Corner :=
  if prot (.c0, .c0) && !(hit (.c0, .c0)) then (.c0, .c0)
  else if prot (.c0, .c1) && !(hit (.c0, .c1)) then (.c0, .c1)
  else if prot (.c0, .c2) && !(hit (.c0, .c2)) then (.c0, .c2)
  else if prot (.c1, .c0) && !(hit (.c1, .c0)) then (.c1, .c0)
  else if prot (.c1, .c1) && !(hit (.c1, .c1)) then (.c1, .c1)
  else if prot (.c1, .c2) && !(hit (.c1, .c2)) then (.c1, .c2)
  else if prot (.c2, .c0) && !(hit (.c2, .c0)) then (.c2, .c0)
  else if prot (.c2, .c1) && !(hit (.c2, .c1)) then (.c2, .c1)
  else (.c2, .c2)

theorem b2n_le_of_not_and {p h : Bool} (hne : (p && !h) = false) : b2n p ≤ b2n h := by
  cases p <;> cases h <;> simp_all [b2n]

theorem pickProtUnhitFace_spec (prot hit : Corner × Corner → Bool)
    (hlt : countFaces hit < countFaces prot) :
    (prot (pickProtUnhitFace prot hit) && !(hit (pickProtUnhitFace prot hit))) = true := by
  unfold pickProtUnhitFace
  cases h00 : (prot (.c0, .c0) && !(hit (.c0, .c0)))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h01 : (prot (.c0, .c1) && !(hit (.c0, .c1)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h02 : (prot (.c0, .c2) && !(hit (.c0, .c2)))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h10 : (prot (.c1, .c0) && !(hit (.c1, .c0)))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h11 : (prot (.c1, .c1) && !(hit (.c1, .c1)))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases h12 : (prot (.c1, .c2) && !(hit (.c1, .c2)))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases h20 : (prot (.c2, .c0) && !(hit (.c2, .c0)))
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases h21 : (prot (.c2, .c1) && !(hit (.c2, .c1)))
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  cases h22 : (prot (.c2, .c2) && !(hit (.c2, .c2)))
                  · have l00 := b2n_le_of_not_and h00
                    have l01 := b2n_le_of_not_and h01
                    have l02 := b2n_le_of_not_and h02
                    have l10 := b2n_le_of_not_and h10
                    have l11 := b2n_le_of_not_and h11
                    have l12 := b2n_le_of_not_and h12
                    have l20 := b2n_le_of_not_and h20
                    have l21 := b2n_le_of_not_and h21
                    have l22 := b2n_le_of_not_and h22
                    unfold countFaces at hlt
                    omega
                  · rfl
                · simp only [↓reduceIte]; exact h21
              · simp only [↓reduceIte]; exact h20
            · simp only [↓reduceIte]; exact h12
          · simp only [↓reduceIte]; exact h11
        · simp only [↓reduceIte]; exact h10
      · simp only [↓reduceIte]; exact h02
    · simp only [↓reduceIte]; exact h01
  · simp only [↓reduceIte]; exact h00

def baseColdFaceB3 (m : Nat) (srcs : Nat → Option (Vertex (m + 3))) :
    FaceEmb (m + 1) (m + 3) :=
  let L0 := (srcs 0).map classifyV2
  let L1 := (srcs 1).map classifyV2
  let L2 := (srcs 2).map classifyV2
  let L3 := (srcs 3).map classifyV2
  let L4 := (srcs 4).map classifyV2
  let prot := isProtectedFace (mayBurn4 L0 L1 L2 L3)
  let hit := isHit5 L0 L1 L2 L3 L4
  d2Face (pickProtUnhitFace prot hit)

theorem baseColdFaceB3_spec (m : Nat) (srcs : Nat → Option (Vertex (m + 3))) :
    (baseColdFaceB3 m srcs).IsCold3At srcs 5 := by
  let L0 := (srcs 0).map classifyV2
  let L1 := (srcs 1).map classifyV2
  let L2 := (srcs 2).map classifyV2
  let L3 := (srcs 3).map classifyV2
  let L4 := (srcs 4).map classifyV2
  let f := mayBurn4 L0 L1 L2 L3
  let prot := isProtectedFace f
  let hit := isHit5 L0 L1 L2 L3 L4
  have hsum : countSkel f + countFaces (isHit4 L0 L1 L2 L3) ≤ 6 := mayBurn4_hit4_le_six L0 L1 L2 L3
  have hfLe6 : countSkel f ≤ 6 := by omega
  have hProt : countFaces prot ≥ min 9 (7 - countSkel f + 2) := protected_expansion_bound f hfLe6
  have hHit4Le4 : countFaces (isHit4 L0 L1 L2 L3) ≤ 4 := isHit4_le_four L0 L1 L2 L3
  have hb4 : (match L4 with | some (.inr _) => 1 | _ => 0) ≤ 1 := by
    cases L4 with | none => simp | some d => cases d <;> simp
  have hHit5 : countFaces hit ≤ countFaces (isHit4 L0 L1 L2 L3) + 1 := by
    have hStep := countFaces_add_opt (isHit4 L0 L1 L2 L3) L4
    change countFaces (fun p => isHit4 L0 L1 L2 L3 p || (L4 == some (.inr p))) ≤ _
    omega
  have hlt : countFaces hit < countFaces prot := by omega
  let p := pickProtUnhitFace prot hit
  have hSpec : (prot p && !(hit p)) = true := pickProtUnhitFace_spec prot hit hlt
  change (d2Face p).IsCold3At srcs 5
  have hProtP : prot p = true := by
    cases hp : prot p <;> simp [hp] at hSpec ⊢
  have hUnhitP : hit p = false := by
    cases hh : hit p <;> simp [hh] at hSpec ⊢
  have hNotAllCorners4 :
      ¬ (Burned3 apAdj srcs 4 ((d2Face p).apply (.inl .c0)) ∧
         Burned3 apAdj srcs 4 ((d2Face p).apply (.inl .c1)) ∧
         Burned3 apAdj srcs 4 ((d2Face p).apply (.inl .c2))) := by
    rintro ⟨hC0, hC1, hC2⟩
    rw [d2Face_corner0_eq] at hC0
    rw [d2Face_corner1_eq] at hC1
    rw [d2Face_corner2_eq] at hC2
    have hm0 : f (faceCorners p).1 = true := burned3_four_skel_imp_mayBurn4 srcs (faceCorners p).1 hC0
    have hm1 : f (faceCorners p).2.1 = true := burned3_four_skel_imp_mayBurn4 srcs (faceCorners p).2.1 hC1
    have hm2 : f (faceCorners p).2.2 = true := burned3_four_skel_imp_mayBurn4 srcs (faceCorners p).2.2 hC2
    change (!(f (faceCorners p).1) || !(f (faceCorners p).2.1) || !(f (faceCorners p).2.2)) = true at hProtP
    rw [hm0, hm1, hm2] at hProtP
    cases hProtP
  have hMiss : ∀ t : Nat, t < 5 → (srcs t).map classifyV2 ≠ some (.inr p) := by
    intro t ht hEq
    have hHitTrue : hit p = true := by
      unfold hit isHit5 isHit4 isHit3
      match t with
      | 0 => change L0 = some (.inr p) at hEq; simp [hEq]
      | 1 => change L1 = some (.inr p) at hEq; simp [hEq]
      | 2 => change L2 = some (.inr p) at hEq; simp [hEq]
      | 3 => change L3 = some (.inr p) at hEq; simp [hEq]
      | 4 => change L4 = some (.inr p) at hEq; simp [hEq]
      | _ + 5 => omega
    rw [hUnhitP] at hHitTrue
    cases hHitTrue
  have hStep : ∀ (t : Nat), t ≤ 4 → (d2Face p).IsCold3At srcs t := by
    intro t ht
    induction t with
    | zero => intro _ _ hB; exact hB
    | succ t ih =>
      have hPrev := ih (by omega)
      apply cold3_interior_preserved (d2Face p).interior
        ((d2Face p).apply (.inl .c0)) ((d2Face p).apply (.inl .c1)) ((d2Face p).apply (.inl .c2))
      · exact (d2Face p).sep_property
      · exact hPrev
      · rintro ⟨ha, hb, hc⟩
        have hle : t ≤ 4 := by omega
        exact hNotAllCorners4 ⟨burned3_mono hle ha, burned3_mono hle hb, burned3_mono hle hc⟩
      · intro v hv hSt
        have hCl : (srcs t).map classifyV2 = some (.inr p) := by
          rw [hSt]; simp [classifyV2_of_d2Interior hv]
        exact hMiss t (by omega) hCl
  apply cold3_interior_preserved (d2Face p).interior
    ((d2Face p).apply (.inl .c0)) ((d2Face p).apply (.inl .c1)) ((d2Face p).apply (.inl .c2))
  · exact (d2Face p).sep_property
  · exact hStep 4 (Nat.le_refl 4)
  · exact hNotAllCorners4
  · intro v hv hS4
    have hCl : (srcs 4).map classifyV2 = some (.inr p) := by
      rw [hS4]; simp [classifyV2_of_d2Interior hv]
    exact hMiss 4 (by omega) hCl

theorem FaceEmb.cast_isCold3At {h1 h2 k : Nat} (hEq : h1 = h2)
    (e : FaceEmb h1 k) (srcs : Nat → Option (Vertex k)) (t : Nat)
    (hc : e.IsCold3At srcs t) : (hEq ▸ e).IsCold3At srcs t := by
  subst hEq; exact hc

def witnessB3Ge3 (m : Nat) (srcs : Nat → Option (Vertex (m + 3))) : Vertex (m + 3) :=
  have hEq : m + 1 = 1 + m := Nat.add_comm m 1
  let e0 : FaceEmb (1 + m) (m + 3) := hEq ▸ baseColdFaceB3 m srcs
  let eFin : FaceEmb 1 (m + 3) := FaceEmb.iterColdB3 srcs m 1 5 e0
  eFin.apply (.inr .root)

theorem witnessB3Ge3_spec (m : Nat) (srcs : Nat → Option (Vertex (m + 3))) :
    ¬ Burned3 apAdj srcs (m + 5) (witnessB3Ge3 m srcs) := by
  have hEq : m + 1 = 1 + m := Nat.add_comm m 1
  have hBase : (hEq ▸ baseColdFaceB3 m srcs).IsCold3At srcs 5 :=
    FaceEmb.cast_isCold3At hEq (baseColdFaceB3 m srcs) srcs 5 (baseColdFaceB3_spec m srcs)
  have hFin := FaceEmb.iterColdB3_spec srcs m 1 5 (hEq ▸ baseColdFaceB3 m srcs) hBase
  have hTEq : 5 + m = m + 5 := Nat.add_comm 5 m
  rw [hTEq] at hFin
  exact hFin _ ⟨.root, rfl⟩

/-- Total computable adversarial witness for `b_3(A_k) >= k + 3` (`Classical.choice`-free). -/
def unburnedWitnessB3 : (k : Nat) → (Nat → Option (Vertex k)) → Vertex k
  | 0, srcs => witnessB3Zero srcs
  | 1, srcs => witnessB3One srcs
  | 2, srcs => witnessB3Two srcs
  | m + 3, srcs => witnessB3Ge3 m srcs

theorem unburnedWitnessB3_spec (k : Nat) (srcs : Nat → Option (Vertex k)) :
    ¬ Burned3 apAdj srcs (b3ExactBound k - 1) (unburnedWitnessB3 k srcs) := by
  match k with
  | 0 => exact witnessB3Zero_spec srcs
  | 1 => exact witnessB3One_spec srcs
  | 2 => exact witnessB3Two_spec srcs
  | m + 3 =>
    have hEq : b3ExactBound (m + 3) - 1 = m + 5 := by
      unfold b3ExactBound; omega
    rw [hEq]
    exact witnessB3Ge3_spec m srcs

/-- MAIN THEOREM 2 (Constructive Universal Lower Bound `b_3(A_k) >= k + 3` for ALL `k >= 0`): -/
theorem apollonian_b3_universal_lower_bound_all (k : Nat) (srcs : Nat → Option (Vertex k)) :
    ∃ v : Vertex k, ¬ Burned3 apAdj srcs (b3ExactBound k - 1) v :=
  ⟨unburnedWitnessB3 k srcs, unburnedWitnessB3_spec k srcs⟩

-- Matching Constructive Upper Bound `b_3(A_k) <= k + 3`
def FaceEmb.CornersBurned3 {h k : Nat} (e : FaceEmb h k)
    (srcs : Nat → Option (Vertex k)) (t : Nat) : Prop :=
  Burned3 apAdj srcs t (e.apply (.inl .c0)) ∧
  Burned3 apAdj srcs t (e.apply (.inl .c1)) ∧
  Burned3 apAdj srcs t (e.apply (.inl .c2))

theorem FaceEmb.burn3_all_of_corners {k : Nat} (srcs : Nat → Option (Vertex k)) :
    ∀ (h : Nat) (e : FaceEmb h k) (t : Nat),
      e.CornersBurned3 srcs t →
      ∀ x : Vertex h, Burned3 apAdj srcs (t + h) (e.apply x)
  | 0, _, _, ⟨h0, h1, h2⟩, x => by
    cases x with
    | inl c =>
      cases c
      · exact h0
      · exact h1
      · exact h2
    | inr v => exact nomatch v
  | h + 1, e, t, ⟨h0, h1, h2⟩, x => by
    have hne01 : e.apply (.inl .c0) ≠ e.apply (.inl .c1) := fun hEq => by
      have hInj := e.apply_injective hEq; cases hInj
    have hne12 : e.apply (.inl .c1) ≠ e.apply (.inl .c2) := fun hEq => by
      have hInj := e.apply_injective hEq; cases hInj
    have hne20 : e.apply (.inl .c2) ≠ e.apply (.inl .c0) := fun hEq => by
      have hInj := e.apply_injective hEq; cases hInj
    have hRoot : Burned3 apAdj srcs (t + 1) (e.apply (.inr .root)) :=
      Or.inr (Or.inr ⟨e.apply (.inl .c0), e.apply (.inl .c1), e.apply (.inl .c2),
        hne01, hne12, hne20,
        e.adj_preserve (x := .inr .root) (y := .inl .c0) trivial,
        e.adj_preserve (x := .inr .root) (y := .inl .c1) trivial,
        e.adj_preserve (x := .inr .root) (y := .inl .c2) trivial,
        h0, h1, h2⟩)
    cases x with
    | inl c =>
      have hle : t ≤ t + (h + 1) := by omega
      cases c
      · exact burned3_mono hle h0
      · exact burned3_mono hle h1
      · exact burned3_mono hle h2
    | inr v =>
      cases v with
      | root => exact burned3_mono (by omega) hRoot
      | child d w =>
        let ed : FaceEmb h k := FaceEmb.step d e
        have hCBd : ed.CornersBurned3 srcs (t + 1) := by
          refine ⟨?_, ?_, hRoot⟩
          · cases d <;> first | exact Or.inl h0 | exact Or.inl h1 | exact Or.inl h2
          · cases d <;> first | exact Or.inl h0 | exact Or.inl h1 | exact Or.inl h2
        have hIH := FaceEmb.burn3_all_of_corners srcs h ed (t + 1) hCBd (.inr w)
        have hTEq : (t + 1) + h = t + (h + 1) := by omega
        rw [hTEq] at hIH
        exact hIH

def optimalScheduleB3 {k : Nat} : Nat → Option (Vertex k)
  | 0 => some (.inl .c0)
  | 1 => some (.inl .c1)
  | 2 => some (.inl .c2)
  | _ => none

theorem optimalScheduleB3_spec (k : Nat) :
    ∀ v : Vertex k, Burned3 apAdj (@optimalScheduleB3 k) (b3ExactBound k) v := by
  have hc0 : Burned3 apAdj (@optimalScheduleB3 k) 3 (.inl .c0) :=
    Or.inl (Or.inl (Or.inr (Or.inl rfl)))
  have hc1 : Burned3 apAdj (@optimalScheduleB3 k) 3 (.inl .c1) :=
    Or.inl (Or.inr (Or.inl rfl))
  have hc2 : Burned3 apAdj (@optimalScheduleB3 k) 3 (.inl .c2) :=
    Or.inr (Or.inl rfl)
  intro v
  have hAll := FaceEmb.burn3_all_of_corners (@optimalScheduleB3 k) k FaceEmb.id 3 ⟨hc0, hc1, hc2⟩ v
  have hTEq : 3 + k = b3ExactBound k := by unfold b3ExactBound; omega
  rw [hTEq] at hAll
  exact hAll

theorem apollonian_b3_upper_bound_all (k : Nat) :
    ∃ srcs : Nat → Option (Vertex k), ∀ v : Vertex k, Burned3 apAdj srcs (b3ExactBound k) v :=
  ⟨@optimalScheduleB3 k, optimalScheduleB3_spec k⟩

/-- MAIN THEOREM 3 (Exact Two-Sided Universal Closure `b_3(A_k) = k + 3` for ALL `k >= 0`): -/
theorem apollonian_b3_exact_universal (k : Nat) :
    (∀ srcs : Nat → Option (Vertex k), ∃ v : Vertex k, ¬ Burned3 apAdj srcs (b3ExactBound k - 1) v) ∧
    (∃ srcs : Nat → Option (Vertex k), ∀ v : Vertex k, Burned3 apAdj srcs (b3ExactBound k) v) :=
  ⟨apollonian_b3_universal_lower_bound_all k, apollonian_b3_upper_bound_all k⟩

#print axioms apAdj_irrefl
#print axioms apAdj_symm
#print axioms vertexList_length_spec
#print axioms mem_vertexList
#print axioms vertexList_nodup
#print axioms b2_eq_a270059_all
#print axioms b2_eq_a080513_ge_one
#print axioms unburnedWitnessB2_spec
#print axioms apollonian_universal_lower_bound_all
#print axioms apollonian_upper_bound_all
#print axioms apollonian_b2_exact_universal
#print axioms unburnedWitnessB3_spec
#print axioms apollonian_b3_universal_lower_bound_all
#print axioms apollonian_b3_exact_universal

end ApollonianB2UniversalLowerBound
