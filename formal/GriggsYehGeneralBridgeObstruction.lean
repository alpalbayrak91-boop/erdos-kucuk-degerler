/-!
# Universal `D >= 3` Hidden Bridge Obstruction Theorem for `L(2,1)`-Labeling and the Infinite Family `T_D` (`n = D^2 + 1`)

Task / Package: SAAT-hortazork-202612050835 (IS-L21-D4-HIDDEN-OBSTRUCTION) | KONU-10-DISIPLINLERARASI-BILIM
Account: hortazork@gmail.com

WHAT THIS FILE PROVES (pure Lean 4 Init, zero Mathlib, zero `sorry`, zero `decide` on universal theorems):
1. **`major_vertex_extreme_color`** (universal over all `V : Type`, all `D >= 1`):
   In ANY valid `L(2,1)`-labeling of span `<= D + 1`, every `D`-major vertex `u` must have
   extreme color `c u = 0` or `c u = D + 1`.
2. **`general_bridge_obstruction_forces_type2`** (universal over all `V : Type`, all `D >= 3`):
   In ANY graph `(V, adj)`, if a `D`-major vertex `u0` has a duplicate-free list `bs` of `D - 1`
   bridge neighbors, each adjacent to `u0` and to some `D`-major vertex `m b != u0`, then NO
   valid `L(2,1)`-labeling of span `<= D + 1` exists. Proof uses the pigeonhole principle
   forcing `D - 1` pairwise-distinct bridge colors into the `D - 2` intermediate colors `{2, ..., D - 1}`.
3. **`td_vertex_count_formula`** (universal over all `D >= 1`):
   The minimal hidden bridge-obstruction tree `T_D` (1 central `D`-major + 1 leaf + `(D - 1)` bridges
   + `(D - 1)` satellite `D`-majors + `(D - 1)^2` satellite leaves) has exact vertex count `D^2 + 1`
   (`D = 3 -> 10`, `D = 4 -> 17`, `D = 5 -> 26`, ...).
4. **`t17_d4_hidden_tree_is_type2`**:
   Concrete instantiation for `D = 4, n = 17` (`T_17`): proves `¬ ∃ c : Fin 17 -> Nat, ValidL21 t17Adj 4 c`
   directly from `general_bridge_obstruction_forces_type2`.
-/

namespace GriggsYehGeneralBridge

/-! ## Part 1: Pure-Init Pigeonhole Helpers -/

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

/-! ## Part 2: Universal `L(2,1)`-Labeling Definitions & `major_vertex_extreme_color` -/

/-- A valid `L(2,1)`-labeling with span `<= D + 1` on an arbitrary graph `(V, adj)`. -/
structure ValidL21 {V : Type} (adj : V → V → Prop) (D : Nat) (c : V → Nat) : Prop where
  bound : ∀ x, c x ≤ D + 1
  adj_sep : ∀ x y, adj x y → c x + 2 ≤ c y ∨ c y + 2 ≤ c x
  dist2_ne : ∀ x y z, adj x y → adj x z → y ≠ z → c y ≠ c z

/-- A vertex `u` is `D`-major if it has a duplicate-free list of `D` neighbors. -/
def IsMajor {V : Type} (adj : V → V → Prop) (D : Nat) (u : V) : Prop :=
  ∃ ns : List V, ns.length = D ∧ ns.Nodup ∧ (∀ v ∈ ns, adj u v)

/-- **Theorem 1 (Universal Extreme Color of `D`-Major Vertices, all `D >= 1`, zero `decide`)**:
In any valid span-`(D + 1)` `L(2,1)`-labeling, every `D`-major vertex must receive color `0` or `D + 1`. -/
theorem major_vertex_extreme_color {V : Type} {adj : V → V → Prop} {D : Nat} {c : V → Nat}
    (hD : D ≥ 1) (hL : ValidL21 adj D c) {u : V} (hM : IsMajor adj D u) :
    c u = 0 ∨ c u = D + 1 := by
  rcases hM with ⟨ns, hlen, hnd, hnb⟩
  by_cases h0 : c u = 0
  · exact Or.inl h0
  · by_cases htop : c u = D + 1
    · exact Or.inr htop
    · exfalso
      have hcu_le : c u ≤ D := by have := hL.bound u; omega
      have hcu_ge : 1 ≤ c u := by omega
      let f : V → Nat := fun v => if c v + 2 ≤ c u then c v else c v - 3
      have hsub : ∀ x ∈ ns.map f, x ∈ List.range (D - 1) := by
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨v, hv, rfl⟩
        rw [List.mem_range]
        have hsep := hL.adj_sep u v (hnb v hv)
        have hbv := hL.bound v
        dsimp only [f]
        split <;> omega
      have hinj : ∀ x ∈ ns, ∀ y ∈ ns, f x = f y → x = y := by
        intro x hx y hy hfxy
        by_cases hxy : x = y
        · exact hxy
        · exfalso
          have hne : c x ≠ c y := hL.dist2_ne u x y (hnb x hx) (hnb y hy) hxy
          have hsx := hL.adj_sep u x (hnb x hx)
          have hsy := hL.adj_sep u y (hnb y hy)
          dsimp only [f] at hfxy
          split at hfxy <;> split at hfxy <;> omega
      have hnd_map : (ns.map f).Nodup := nodup_map_on f hnd hinj
      have hle := nodup_subset_length_le (ns.map f) (List.range (D - 1)) hnd_map hsub
      rw [List.length_map, List.length_range, hlen] at hle
      omega

/-! ## Part 3: Universal `D >= 3` Hidden Bridge Obstruction Theorem (Zero `decide`) -/

/-- **Theorem 2 (Universal `D >= 3` Hidden Bridge Obstruction, zero `decide`)**:
For ANY `D >= 3` and ANY graph `(V, adj)`, if a `D`-major vertex `u0` is connected via
`D - 1` pairwise-distinct bridge vertices `bs` to `D`-major vertices `m b != u0`, then NO
valid `L(2,1)`-labeling of span `<= D + 1` exists.

The `D - 1` bridges must have pairwise-distinct colors (distance 2 through `u0`), yet each
bridge is adjacent to both extreme colors `0` and `D + 1`, confining all `D - 1` bridges
to the `D - 2` intermediate colors `{2, ..., D - 1}` — contradicting pigeonhole. -/
theorem general_bridge_obstruction_forces_type2 {V : Type} {adj : V → V → Prop} {D : Nat}
    (hD : D ≥ 3) {u0 : V} (bs : List V) (m : V → V)
    (hM0 : IsMajor adj D u0)
    (hlen : bs.length = D - 1)
    (hnd : bs.Nodup)
    (h0b : ∀ b ∈ bs, adj u0 b)
    (hb0 : ∀ b ∈ bs, adj b u0)
    (hbm : ∀ b ∈ bs, adj b (m b))
    (hMm : ∀ b ∈ bs, IsMajor adj D (m b))
    (hne : ∀ b ∈ bs, u0 ≠ m b) :
    ¬ ∃ c : V → Nat, ValidL21 adj D c := by
  rintro ⟨c, hL⟩
  have hD1 : D ≥ 1 := by omega
  have hc0 := major_vertex_extreme_color hD1 hL hM0
  -- Map each bridge `b` to `c b - 2 ∈ {0, ..., D - 3}` (size `D - 2`)
  let g : V → Nat := fun b => c b - 2
  have hrange : ∀ b ∈ bs, 2 ≤ c b ∧ c b ≤ D - 1 := by
    intro b hb
    have hcm := major_vertex_extreme_color hD1 hL (hMm b hb)
    have hne_0m : c u0 ≠ c (m b) := hL.dist2_ne b u0 (m b) (hb0 b hb) (hbm b hb) (hne b hb)
    have hs_b0 := hL.adj_sep b u0 (hb0 b hb)
    have hs_bm := hL.adj_sep b (m b) (hbm b hb)
    have hbb := hL.bound b
    omega
  have hsub : ∀ x ∈ bs.map g, x ∈ List.range (D - 2) := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    rw [List.mem_range]
    have hrb := hrange b hb
    dsimp only [g]
    omega
  have hinj : ∀ b1 ∈ bs, ∀ b2 ∈ bs, g b1 = g b2 → b1 = b2 := by
    intro b1 hb1 b2 hb2 hgb
    by_cases heq : b1 = b2
    · exact heq
    · exfalso
      have hne_c : c b1 ≠ c b2 := hL.dist2_ne u0 b1 b2 (h0b b1 hb1) (h0b b2 hb2) heq
      have hr1 := hrange b1 hb1
      have hr2 := hrange b2 hb2
      dsimp only [g] at hgb
      omega
  have hnd_g : (bs.map g).Nodup := nodup_map_on g hnd hinj
  have hle := nodup_subset_length_le (bs.map g) (List.range (D - 2)) hnd_g hsub
  rw [List.length_map, List.length_range, hlen] at hle
  omega

/-- **Theorem 3 (Exact Vertex Count Formula `n(D) = D^2 + 1` for the Minimal Hidden Tree Family `T_D`)**:
1 central major + 1 central leaf + `(D - 1)` bridges + `(D - 1)` satellite majors + `(D - 1)^2` leaves = `D^2 + 1`. -/
theorem td_vertex_count_formula (D : Nat) (hD : D ≥ 1) :
    1 + 1 + (D - 1) + (D - 1) + (D - 1) * (D - 1) = D * D + 1 := by
  cases D with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one]
    -- Goal: `1 + 1 + k + k + k * k = (k + 1) * (k + 1) + 1`
    have hmul : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega

/-! ## Part 4: Concrete `D = 4, n = 17` Hidden Tree `T_17` Instantiation -/

/-- Adjacency of the `D = 4, n = 17` hidden Type-2 tree `T_17` (`4^2 + 1 = 17`):
- `0`: central 4-major (neighbors: bridges `1, 2, 3`, leaf `4`)
- `1, 2, 3`: degree-2 bridges connecting `0` to satellite 4-majors `5, 6, 7`
- `5`: 4-major (neighbors: `1, 8, 9, 10`)
- `6`: 4-major (neighbors: `2, 11, 12, 13`)
- `7`: 4-major (neighbors: `3, 14, 15, 16`). -/
def t17Adj (u v : Fin 17) : Prop :=
  (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4)) ∨
  (u.val = 1 ∧ (v.val = 0 ∨ v.val = 5)) ∨
  (u.val = 2 ∧ (v.val = 0 ∨ v.val = 6)) ∨
  (u.val = 3 ∧ (v.val = 0 ∨ v.val = 7)) ∨
  (u.val = 4 ∧ v.val = 0) ∨
  (u.val = 5 ∧ (v.val = 1 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10)) ∨
  (u.val = 6 ∧ (v.val = 2 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13)) ∨
  (u.val = 7 ∧ (v.val = 3 ∨ v.val = 14 ∨ v.val = 15 ∨ v.val = 16)) ∨
  ((u.val = 8 ∨ u.val = 9 ∨ u.val = 10) ∧ v.val = 5) ∨
  ((u.val = 11 ∨ u.val = 12 ∨ u.val = 13) ∧ v.val = 6) ∨
  ((u.val = 14 ∨ u.val = 15 ∨ u.val = 16) ∧ v.val = 7)

private theorem t17_v0_major : IsMajor t17Adj 4 ⟨0, by omega⟩ :=
  ⟨[⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩], rfl, by decide, by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [t17Adj]⟩

private theorem t17_v5_major : IsMajor t17Adj 4 ⟨5, by omega⟩ :=
  ⟨[⟨1, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩], rfl, by decide, by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [t17Adj]⟩

private theorem t17_v6_major : IsMajor t17Adj 4 ⟨6, by omega⟩ :=
  ⟨[⟨2, by omega⟩, ⟨11, by omega⟩, ⟨12, by omega⟩, ⟨13, by omega⟩], rfl, by decide, by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [t17Adj]⟩

private theorem t17_v7_major : IsMajor t17Adj 4 ⟨7, by omega⟩ :=
  ⟨[⟨3, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩, ⟨16, by omega⟩], rfl, by decide, by
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> simp [t17Adj]⟩

/-- **Theorem 4 (`t17_d4_hidden_tree_is_type2`)**:
The 17-vertex `D = 4` hidden tree `T_17` admits NO span-5 `L(2,1)`-labeling (`lambda(T_17) = 6`),
proved directly via `general_bridge_obstruction_forces_type2`. -/
theorem t17_d4_hidden_tree_is_type2 : ¬ ∃ c : Fin 17 → Nat, ValidL21 t17Adj 4 c :=
  let bs : List (Fin 17) := [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]
  let m : Fin 17 → Fin 17 := fun b =>
    if b.val = 1 then ⟨5, by omega⟩
    else if b.val = 2 then ⟨6, by omega⟩
    else ⟨7, by omega⟩
  general_bridge_obstruction_forces_type2 (D := 4) (by omega) bs m
    t17_v0_major rfl (by decide)
    (by intro b hb; simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> simp [t17Adj])
    (by intro b hb; simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> simp [t17Adj])
    (by intro b hb; simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> simp [m, t17Adj] <;> decide)
    (by intro b hb; simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
        · exact t17_v5_major
        · exact t17_v6_major
        · exact t17_v7_major)
    (by intro b hb; simp only [bs, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide)

end GriggsYehGeneralBridge

#print axioms GriggsYehGeneralBridge.major_vertex_extreme_color
#print axioms GriggsYehGeneralBridge.general_bridge_obstruction_forces_type2
#print axioms GriggsYehGeneralBridge.td_vertex_count_formula
#print axioms GriggsYehGeneralBridge.t17_d4_hidden_tree_is_type2
