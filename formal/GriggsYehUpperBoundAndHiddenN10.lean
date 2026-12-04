/-!
# Griggs-Yeh (1992) Universal Tree Upper Bound `lambda(T) <= Delta(T) + 2` and the `n = 10` Hidden Obstruction Theorem

Task ID: STRAT-257E1A3FC9 (EYLEM-69815) | KONU-10-DISIPLINLERARASI-BILIM
Account: hortazork@gmail.com | Package: SAAT-hortazork-202612040650

WHAT THIS FILE PROVES (pure Lean 4 Init, zero Mathlib, zero `sorry`, zero `decide` on universal theorems):
1. **Universal Griggs-Yeh (1992) Upper Bound (`griggs_yeh_tree_upper_bound`)**:
   For EVERY finite rooted tree `T : RTree` of maximum degree at most `D : Nat`,
   there exists a valid `L(2,1)`-labeling of `T` with span at most `D + 2` (colors in `{0, ..., D + 2}`),
   constructed explicitly by top-down greedy coloring (`colorTree`) and verified by structural induction.
2. **Universal `n = 10` Hidden Type-2 Obstruction (`hidden_n10_obstruction_forces_type2`)**:
   In ANY graph `(V, adj)` with `D = 3`, if a 3-major vertex `u0` is connected via two distinct
   bridge vertices `b1 != b2` to two 3-major vertices `u1` and `u2` (`adj u0 b1`, `adj b1 u1`,
   `adj u0 b2`, `adj b2 u2`, `u0 != u1`, `u0 != u2`), then NO `L(2,1)`-labeling of span `<= 4` exists.
   Proof is purely logical (`omega` + pigeonhole), with ZERO `decide`.
3. **Concrete `n = 10` Hidden Tree Instantiation (`n10_hidden_tree_is_type2`)**:
   Instantiates the unique 10-vertex hidden Type-2 tree `T_10` (`H2(10) = 1`, degrees `[3,2,3,1,1,2,3,1,1,1]`)
   that avoids both local major obstructions (`P_3` of majors and 3 major neighbors of a single vertex)
   yet admits NO span-4 `L(2,1)`-labeling.
-/

namespace GriggsYehL21

/-! ## Part 1: List Pigeonhole Helpers (Pure Init) -/

private theorem length_erase_of_mem [BEq α] [LawfulBEq α] {a : α} {l : List α} (h : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.erase_cons]
    cases hbeq : (x == a) with
    | true => simp
    | false =>
      have hne : x ≠ a := by intro heq; subst heq; simp at hbeq
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hne
        | tail _ hm => exact hm
      simp [ih hmem]

/-- General finite subset pigeonhole: a duplicate-free list contained in `l2` has length `<= l2.length`. -/
theorem nodup_subset_length_le [BEq α] [LawfulBEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a xs ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ xs, x ∈ l2.erase a := by
      intro x hx
      have hxa : x ≠ a := by intro heq; subst heq; exact hnd.1 hx
      have hxl2 : x ∈ l2 := hsub x (List.mem_cons_of_mem _ hx)
      exact (List.mem_erase_of_ne hxa).mpr hxl2
    have hle := ih (l2.erase a) hnd.2 hsub'
    have her := length_erase_of_mem ha
    simp only [List.length_cons]
    omega

private theorem length_filter_add_not (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx] <;> omega

private theorem nodup_filter {l : List α} {p : α → Bool} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    cases hpx : p x with
    | false =>
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      exact ih h.2
    | true =>
      simp only [List.filter_cons, hpx, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      exact h.1 (List.mem_filter.mp hmem).1

private theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

/-! ## Part 2: Griggs & Yeh (1992) Universal Tree Upper Bound `lambda(T) <= Delta(T) + 2` -/

/-- Finite rooted tree. -/
inductive RTree where
  | node (children : List RTree) : RTree

/-- Colored rooted tree. -/
inductive CTree where
  | cnode (color : Nat) (children : List CTree) : CTree

def CTree.color : CTree → Nat
  | .cnode c _ => c

def CTree.shape : CTree → RTree
  | .cnode _ cs => .node (cs.map CTree.shape)

/-- Every non-root subtree has at most `k` children at every node (so degree `<= k + 1`). -/
def SubtreeMaxChildren (k : Nat) : RTree → Prop
  | .node cs => cs.length ≤ k ∧ ∀ c ∈ cs, SubtreeMaxChildren k c

/-- Rooted tree of maximum degree at most `D`: root has `<= D` children,
and every non-root node has `<= D - 1` children (plus 1 parent = degree `<= D`). -/
def RootMaxDeg (D : Nat) : RTree → Prop
  | .node cs => cs.length ≤ D ∧ ∀ c ∈ cs, SubtreeMaxChildren (D - 1) c

/-- Valid `L(2,1)`-labeling of a colored rooted tree with span `<= span`, given optional parent color `cp`:
- every vertex color is `<= span`,
- adjacent vertices (parent-child) differ by at least 2,
- distance-2 pairs (grandparent-child and sibling-sibling) have distinct colors. -/
def ValidTreeL21 (span : Nat) : Option Nat → CTree → Prop
  | cp, .cnode cu cs =>
    cu ≤ span ∧
    (∀ p, cp = some p → cu + 2 ≤ p ∨ p + 2 ≤ cu) ∧
    (∀ ch ∈ cs, cu + 2 ≤ ch.color ∨ ch.color + 2 ≤ cu) ∧
    (∀ p, cp = some p → ∀ ch ∈ cs, ch.color ≠ p) ∧
    (cs.map CTree.color).Nodup ∧
    (∀ ch ∈ cs, ValidTreeL21 span (some cu) ch)

/-- Available colors in `{0, ..., D + 2}` for children of a vertex colored `cu` with optional parent color `cp`. -/
def availPred (cu : Nat) (cp : Option Nat) (x : Nat) : Bool :=
  decide (cu + 2 ≤ x ∨ x + 2 ≤ cu) && match cp with
    | none => true
    | some p => decide (x ≠ p)

def availColors (D cu : Nat) (cp : Option Nat) : List Nat :=
  (List.range (D + 3)).filter (availPred cu cp)

theorem availColors_nodup (D cu : Nat) (cp : Option Nat) : (availColors D cu cp).Nodup :=
  nodup_filter (nodup_range (D + 3))

theorem availColors_spec {D cu : Nat} {cp : Option Nat} {x : Nat}
    (hx : x ∈ availColors D cu cp) :
    x ≤ D + 2 ∧ (cu + 2 ≤ x ∨ x + 2 ≤ cu) ∧ (∀ p, cp = some p → x ≠ p) := by
  rw [availColors, List.mem_filter] at hx
  rcases hx with ⟨hr, hp⟩
  rw [List.mem_range] at hr
  simp only [availPred, Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨by omega, hp.1, ?_⟩
  intro p hcp
  subst hcp
  simpa using hp.2

/-- Key counting lemma (non-root case): removing `{cu - 1, cu, cu + 1, p}` from `{0..D+2}`
leaves at least `D - 1` available colors. -/
theorem availColors_length_some (D cu p : Nat) :
    D - 1 ≤ (availColors D cu (some p)).length := by
  have hsum := length_filter_add_not (List.range (D + 3)) (availPred cu (some p))
  rw [List.length_range] at hsum
  have hbad_nd : ((List.range (D + 3)).filter (fun x => !availPred cu (some p) x)).Nodup :=
    nodup_filter (nodup_range (D + 3))
  have hbad_sub : ∀ x ∈ (List.range (D + 3)).filter (fun x => !availPred cu (some p) x),
      x ∈ [cu - 1, cu, cu + 1, p] := by
    intro x hx
    rw [List.mem_filter] at hx
    have hnp : availPred cu (some p) x = false := by cases h : availPred cu (some p) x <;> simp_all
    simp only [availPred, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnp
    simp only [List.mem_cons]
    rcases hnp with h1 | h2
    · omega
    · right; right; right; left; omega
  have hbad_le := nodup_subset_length_le _ [cu - 1, cu, cu + 1, p] hbad_nd hbad_sub
  simp only [List.length_cons, List.length_nil] at hbad_le
  dsimp [availColors]
  omega

/-- Key counting lemma (root case, `cu = 0, cp = none`): removing `{0, 1}` from `{0..D+2}`
leaves at least `D + 1` (hence `>= D`) available colors. -/
theorem availColors_length_root (D : Nat) :
    D ≤ (availColors D 0 none).length := by
  have hsum := length_filter_add_not (List.range (D + 3)) (availPred 0 none)
  rw [List.length_range] at hsum
  have hbad_nd : ((List.range (D + 3)).filter (fun x => !availPred 0 none x)).Nodup :=
    nodup_filter (nodup_range (D + 3))
  have hbad_sub : ∀ x ∈ (List.range (D + 3)).filter (fun x => !availPred 0 none x),
      x ∈ [0, 1] := by
    intro x hx
    rw [List.mem_filter] at hx
    have hnp : availPred 0 none x = false := by cases h : availPred 0 none x <;> simp_all
    simp only [availPred, Bool.and_true, decide_eq_false_iff_not] at hnp
    simp only [List.mem_cons]
    omega
  have hbad_le := nodup_subset_length_le _ [0, 1] hbad_nd hbad_sub
  simp only [List.length_cons, List.length_nil] at hbad_le
  dsimp [availColors]
  omega

/-- Top-down greedy `L(2,1)`-coloring of a rooted tree using colors `{0, ..., D + 2}`. -/
def colorSubtree (D : Nat) (cu : Nat) (cp : Option Nat) : RTree → CTree
  | .node cs =>
    let cols := availColors D cu cp
    let rec go : List RTree → List Nat → List CTree
      | [], _ => []
      | _, [] => []
      | t :: ts, c :: rest => colorSubtree D c (some cu) t :: go ts rest
    .cnode cu (go cs cols)

def colorTree (D : Nat) (t : RTree) : CTree :=
  colorSubtree D 0 none t

private theorem colorSubtree_color (D cu : Nat) (cp : Option Nat) (t : RTree) :
    (colorSubtree D cu cp t).color = cu := by
  cases t; rfl

private theorem go_colors_subset (D cu : Nat) :
    ∀ (ts : List RTree) (cols : List Nat) (x : Nat),
      x ∈ (colorSubtree.go D cu ts cols).map CTree.color → x ∈ cols := by
  intro ts
  induction ts with
  | nil =>
    intro cols x hx
    cases cols <;> simp [colorSubtree.go] at hx
  | cons u us ihu =>
    intro cols x hx
    cases cols with
    | nil => simp [colorSubtree.go] at hx
    | cons r rs =>
      simp only [colorSubtree.go, List.map_cons, colorSubtree_color, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (ihu rs x hx')

private theorem go_shape_and_valid (D cu : Nat) (cp : Option Nat)
    (ts : List RTree) (cols : List Nat)
    (hlen : ts.length ≤ cols.length)
    (hcols_nd : cols.Nodup)
    (hcols_spec : ∀ c ∈ cols, c ≤ D + 2 ∧ (cu + 2 ≤ c ∨ c + 2 ≤ cu) ∧ (∀ p, cp = some p → c ≠ p))
    (hsub : ∀ t ∈ ts, SubtreeMaxChildren (D - 1) t)
    (hih : ∀ t ∈ ts, ∀ c ∈ cols,
      (colorSubtree D c (some cu) t).shape = t ∧
      ValidTreeL21 (D + 2) (some cu) (colorSubtree D c (some cu) t)) :
    let res := colorSubtree.go D cu ts cols
    res.map CTree.shape = ts ∧
    (∀ ch ∈ res, cu + 2 ≤ ch.color ∨ ch.color + 2 ≤ cu) ∧
    (∀ p, cp = some p → ∀ ch ∈ res, ch.color ≠ p) ∧
    (res.map CTree.color).Nodup ∧
    (∀ ch ∈ res, ValidTreeL21 (D + 2) (some cu) ch) := by
  induction ts generalizing cols with
  | nil =>
    cases cols <;> simp [colorSubtree.go]
  | cons t ts' ih =>
    cases cols with
    | nil => simp at hlen
    | cons c rest =>
      rw [List.nodup_cons] at hcols_nd
      have htc := hih t (List.mem_cons_self ..) c (List.mem_cons_self ..)
      have hc_spec := hcols_spec c (List.mem_cons_self ..)
      have hih_tail := ih rest (by simp at hlen; omega) hcols_nd.2
        (fun x hx => hcols_spec x (List.mem_cons_of_mem _ hx))
        (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => hih x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      rcases hih_tail with ⟨hsh_tail, hadj_tail, hgp_tail, hnd_tail, hval_tail⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [colorSubtree.go, List.map_cons, htc.1, hsh_tail]
      · intro ch hch
        simp only [colorSubtree.go, List.mem_cons] at hch
        rcases hch with rfl | hch'
        · rw [colorSubtree_color]; exact hc_spec.2.1
        · exact hadj_tail ch hch'
      · intro p hcp ch hch
        simp only [colorSubtree.go, List.mem_cons] at hch
        rcases hch with rfl | hch'
        · rw [colorSubtree_color]; exact hc_spec.2.2 p hcp
        · exact hgp_tail p hcp ch hch'
      · simp only [colorSubtree.go, List.map_cons, colorSubtree_color, List.nodup_cons]
        refine ⟨?_, hnd_tail⟩
        intro hmem
        exact hcols_nd.1 (go_colors_subset D cu ts' rest c hmem)
      · intro ch hch
        simp only [colorSubtree.go, List.mem_cons] at hch
        rcases hch with rfl | hch'
        · exact htc.2
        · exact hval_tail ch hch'

private theorem colorSubtree_sound (D : Nat) (t : RTree) (ht : SubtreeMaxChildren (D - 1) t) :
    ∀ (cu p : Nat), cu ≤ D + 2 → (cu + 2 ≤ p ∨ p + 2 ≤ cu) →
      (colorSubtree D cu (some p) t).shape = t ∧
      ValidTreeL21 (D + 2) (some p) (colorSubtree D cu (some p) t) := by
  match t with
  | .node cs =>
    intro cu p hcu hsep
    unfold SubtreeMaxChildren at ht
    rcases ht with ⟨hlen, hcs⟩
    have hcol_len : cs.length ≤ (availColors D cu (some p)).length :=
      Nat.le_trans hlen (availColors_length_some D cu p)
    have hih : ∀ ch ∈ cs, ∀ c ∈ availColors D cu (some p),
        (colorSubtree D c (some cu) ch).shape = ch ∧
        ValidTreeL21 (D + 2) (some cu) (colorSubtree D c (some cu) ch) := by
      intro ch hch c hc
      have hcspec := availColors_spec hc
      exact colorSubtree_sound D ch (hcs ch hch) c cu hcspec.1 (Or.symm hcspec.2.1)
    have hgo := go_shape_and_valid D cu (some p) cs (availColors D cu (some p))
      hcol_len (availColors_nodup D cu (some p)) (fun _ hx => availColors_spec hx) hcs hih
    rcases hgo with ⟨hsh, hadj, hgp, hnd, hval⟩
    refine ⟨?_, ?_⟩
    · simp only [colorSubtree, CTree.shape, hsh]
    · dsimp only [colorSubtree]; unfold ValidTreeL21
      refine ⟨hcu, ?_, hadj, hgp, hnd, hval⟩
      intro q hq; injection hq with hqp; subst hqp; exact hsep

/-- **Theorem 1 (Griggs & Yeh 1992, Universal Upper Bound `lambda(T) <= Delta(T) + 2`)**:
For EVERY finite rooted tree `T` of maximum degree `<= D`, `colorTree D T` preserves the
exact tree shape `T` and is a valid `L(2,1)`-labeling with span `<= D + 2`. -/
theorem griggs_yeh_tree_upper_bound (D : Nat) (t : RTree) (ht : RootMaxDeg D t) :
    (colorTree D t).shape = t ∧ ValidTreeL21 (D + 2) none (colorTree D t) := by
  cases t with
  | node cs =>
    dsimp [RootMaxDeg] at ht
    rcases ht with ⟨hlen, hcs⟩
    have hcol_len : cs.length ≤ (availColors D 0 none).length :=
      Nat.le_trans hlen (availColors_length_root D)
    have hih : ∀ ch ∈ cs, ∀ c ∈ availColors D 0 none,
        (colorSubtree D c (some 0) ch).shape = ch ∧
        ValidTreeL21 (D + 2) (some 0) (colorSubtree D c (some 0) ch) := by
      intro ch hch c hc
      have hcspec := availColors_spec hc
      exact colorSubtree_sound D ch (hcs ch hch) c 0 hcspec.1 (Or.symm hcspec.2.1)
    have hgo := go_shape_and_valid D 0 none cs (availColors D 0 none)
      hcol_len (availColors_nodup D 0 none) (fun _ hx => availColors_spec hx) hcs hih
    rcases hgo with ⟨hsh, hadj, hgp, hnd, hval⟩
    refine ⟨?_, ?_⟩
    · simp only [colorTree, colorSubtree, CTree.shape, hsh]
    · dsimp only [colorTree, colorSubtree]; unfold ValidTreeL21
      refine ⟨Nat.zero_le _, ?_, hadj, hgp, hnd, hval⟩
      intro _ h; cases h

/-! ## Part 3: Universal `n = 10` Hidden Type-2 Obstruction Theorem (`D = 3`, Zero `decide`) -/

/-- A valid `L(2,1)`-labeling of span `<= D + 1` on an arbitrary graph `(V, adj)`. -/
structure ValidL21 {V : Type} (adj : V → V → Prop) (D : Nat) (c : V → Nat) : Prop where
  bound : ∀ x, c x ≤ D + 1
  adj_sep : ∀ x y, adj x y → c x + 2 ≤ c y ∨ c y + 2 ≤ c x
  dist2_ne : ∀ x y z, adj x y → adj x z → y ≠ z → c y ≠ c z

/-- A vertex `u` is `D`-major if it has `D` pairwise-distinct neighbors. -/
def IsMajor {V : Type} (adj : V → V → Prop) (D : Nat) (u : V) : Prop :=
  ∃ ns : List V, ns.length = D ∧ ns.Nodup ∧ (∀ v ∈ ns, adj u v)

private theorem nodup_map_on {α β : Type} (f : α → β) {l : List α}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    have hya : y = a := hinj y (List.mem_cons_of_mem _ hy) a (List.mem_cons_self ..) hfy
    subst hya
    exact hnd.1 hy

/-- Any 3-major vertex in a span-4 `L(2,1)`-labeling must receive extreme color `0` or `4`. -/
theorem major3_extreme_color {V : Type} {adj : V → V → Prop} {c : V → Nat}
    (hL : ValidL21 adj 3 c) {u : V} (hM : IsMajor adj 3 u) :
    c u = 0 ∨ c u = 4 := by
  rcases hM with ⟨ns, hlen, hnd, hnb⟩
  by_cases h0 : c u = 0
  · exact Or.inl h0
  · by_cases h4 : c u = 4
    · exact Or.inr h4
    · exfalso
      have hcu_le : c u ≤ 4 := hL.bound u
      have hinj : ∀ x ∈ ns, ∀ y ∈ ns, c x = c y → x = y := by
        intro x hx y hy hxy
        by_cases heq : x = y
        · exact heq
        · exact absurd hxy (hL.dist2_ne u x y (hnb x hx) (hnb y hy) heq)
      have hnd_c : (ns.map c).Nodup := nodup_map_on c hnd hinj
      have hcases : c u = 1 ∨ c u = 2 ∨ c u = 3 := by omega
      rcases hcases with h1 | h2 | h3
      · have hsub : ∀ x ∈ ns.map c, x ∈ [3, 4] := by
          intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨v, hv, rfl⟩
          have := hL.adj_sep u v (hnb v hv); have := hL.bound v
          simp only [List.mem_cons]; omega
        have hle := nodup_subset_length_le (ns.map c) [3, 4] hnd_c hsub
        rw [List.length_map, hlen] at hle; simp at hle
      · have hsub : ∀ x ∈ ns.map c, x ∈ [0, 4] := by
          intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨v, hv, rfl⟩
          have := hL.adj_sep u v (hnb v hv); have := hL.bound v
          simp only [List.mem_cons]; omega
        have hle := nodup_subset_length_le (ns.map c) [0, 4] hnd_c hsub
        rw [List.length_map, hlen] at hle; simp at hle
      · have hsub : ∀ x ∈ ns.map c, x ∈ [0, 1] := by
          intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨v, hv, rfl⟩
          have := hL.adj_sep u v (hnb v hv); have := hL.bound v
          simp only [List.mem_cons]; omega
        have hle := nodup_subset_length_le (ns.map c) [0, 1] hnd_c hsub
        rw [List.length_map, hlen] at hle; simp at hle

/-- **Theorem 2 (Universal `n = 10` Hidden Type-2 Obstruction, `D = 3`, Zero `decide`)**:
In ANY graph `(V, adj)`, if a 3-major vertex `u0` is connected via two distinct bridges
`b1 != b2` to two 3-major vertices `u1` and `u2` (`u0 != u1`, `u0 != u2`), then NO
valid span-4 `L(2,1)`-labeling exists — even though no two majors are adjacent (`no P_3`)
and no vertex has 3 major neighbors! -/
theorem hidden_n10_obstruction_forces_type2 {V : Type} {adj : V → V → Prop}
    {u0 b1 u1 b2 u2 : V}
    (hM0 : IsMajor adj 3 u0) (hM1 : IsMajor adj 3 u1) (hM2 : IsMajor adj 3 u2)
    (h0b1 : adj u0 b1) (hb10 : adj b1 u0) (hb11 : adj b1 u1)
    (h0b2 : adj u0 b2) (hb20 : adj b2 u0) (hb22 : adj b2 u2)
    (hb12 : b1 ≠ b2) (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) :
    ¬ ∃ c : V → Nat, ValidL21 adj 3 c := by
  rintro ⟨c, hL⟩
  have hc0 := major3_extreme_color hL hM0
  have hc1 := major3_extreme_color hL hM1
  have hc2 := major3_extreme_color hL hM2
  have hb1_le := hL.bound b1
  have hb2_le := hL.bound b2
  have hne01 : c u0 ≠ c u1 := hL.dist2_ne b1 u0 u1 hb10 hb11 h01
  have hne02 : c u0 ≠ c u2 := hL.dist2_ne b2 u0 u2 hb20 hb22 h02
  have hsb10 := hL.adj_sep b1 u0 hb10
  have hsb11 := hL.adj_sep b1 u1 hb11
  have hsb20 := hL.adj_sep b2 u0 hb20
  have hsb22 := hL.adj_sep b2 u2 hb22
  have hneb12 : c b1 ≠ c b2 := hL.dist2_ne u0 b1 b2 h0b1 h0b2 hb12
  omega

/-! ## Part 4: Concrete `n = 10` Hidden Tree Instantiation (`T_10`, `H2(10) = 1`) -/

/-- Adjacency of the unique 10-vertex hidden Type-2 tree `T_10`:
`0` (major: 1, 5, 9), `1` (bridge: 0, 2), `2` (major: 1, 3, 4), `5` (bridge: 0, 6), `6` (major: 5, 7, 8). -/
def n10Adj (u v : Fin 10) : Prop :=
  (u.val = 0 ∧ (v.val = 1 ∨ v.val = 5 ∨ v.val = 9)) ∨
  (u.val = 1 ∧ (v.val = 0 ∨ v.val = 2)) ∨
  (u.val = 2 ∧ (v.val = 1 ∨ v.val = 3 ∨ v.val = 4)) ∨
  (u.val = 3 ∧ v.val = 2) ∨
  (u.val = 4 ∧ v.val = 2) ∨
  (u.val = 5 ∧ (v.val = 0 ∨ v.val = 6)) ∨
  (u.val = 6 ∧ (v.val = 5 ∨ v.val = 7 ∨ v.val = 8)) ∨
  (u.val = 7 ∧ v.val = 6) ∨
  (u.val = 8 ∧ v.val = 6) ∨
  (u.val = 9 ∧ v.val = 0)

private theorem n10_v0_major : IsMajor n10Adj 3 ⟨0, by omega⟩ :=
  ⟨[⟨1, by omega⟩, ⟨5, by omega⟩, ⟨9, by omega⟩], rfl, by decide, by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp [n10Adj]⟩

private theorem n10_v2_major : IsMajor n10Adj 3 ⟨2, by omega⟩ :=
  ⟨[⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩], rfl, by decide, by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp [n10Adj]⟩

private theorem n10_v6_major : IsMajor n10Adj 3 ⟨6, by omega⟩ :=
  ⟨[⟨5, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩], rfl, by decide, by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp [n10Adj]⟩

/-- **Theorem 3 (`n10_hidden_tree_is_type2`)**:
The 10-vertex hidden Type-2 tree `T_10` admits NO span-4 `L(2,1)`-labeling (`lambda(T_10) = 5`),
proved directly via `hidden_n10_obstruction_forces_type2`. -/
theorem n10_hidden_tree_is_type2 : ¬ ∃ c : Fin 10 → Nat, ValidL21 n10Adj 3 c :=
  hidden_n10_obstruction_forces_type2
    (b1 := ⟨1, by omega⟩) (b2 := ⟨5, by omega⟩)
    n10_v0_major n10_v2_major n10_v6_major
    (by simp [n10Adj]) (by simp [n10Adj]) (by simp [n10Adj])
    (by simp [n10Adj]) (by simp [n10Adj]) (by simp [n10Adj])
    (by decide) (by decide) (by decide)

end GriggsYehL21

#print axioms GriggsYehL21.griggs_yeh_tree_upper_bound
#print axioms GriggsYehL21.hidden_n10_obstruction_forces_type2
#print axioms GriggsYehL21.n10_hidden_tree_is_type2
