/-
# Arxiv 1609.08688 (Gowers-Long) & FormalConjectures PR #9261:
# s-Increasing r-Tuples (r=3, s=2) Universal Theorems & M(4)=8 Verification

What this Pure-Init Lean 4 file PROVES (zero Mathlib, zero sorry):
1. Universal Coloring Upper-Bound Theorem (`length_le_of_coloring`):
   For ANY type `α`, ANY relation `R : α → α → Prop`, ANY `k : Nat`, and ANY
   coloring `c : α → Fin k` with no monochromatic `R`-edge (`R u v → c u ≠ c v`),
   every list `s : List α` satisfying `s.Pairwise R` has `s.length ≤ k`.
   (Universal over all `α, R, k, c, s`; zero `decide`.)
2. Universal Supermultiplicativity / Lex-Product Preservation (`isIncreasing2_seqProd`,
   `seqProd_length`, `seqProd_inRange`):
   For ANY `n m : Nat` and ANY 2-increasing lists `s` in `[1..n]^3` and
   `t` in `[1..m]^3`, their lexicographic product `seqProd m s t` is 2-increasing,
   lies in `[1..(n*m)]^3`, and has exact length `s.length * t.length`.
   (Universal over all `n, m, s, t`; zero `decide`. This is the core engine of
   Gowers-Long [GoLo21, Prop. 1.4] supermultiplicativity `F(n*m) ≥ F(n)*F(m)`.)
3. Exact `M(4) = 8` certification matching `google-deepmind/formal-conjectures` PR #9261:
   - Lower bound: explicit 8-triple witness `witness4` in `[1..4]^3` (`witness4_inRange`,
     `witness4_isIncreasing2`, `witness4_length`).
   - Upper bound: PR #9261's 8-coloring `color4` has no monochromatic `<₂`-edge on
     `[1..4]^3` (`color4_proper_fin4`, verified by finite kernel `decide` over `Fin 4`
     triples — explicitly noted as a finite check — combined with the universal
     `length_le_of_coloring` theorem to yield `every_inc2_le_8`).
   - Corollary: `lower_bound_16_ge_64` (`F(16) ≥ 64`) via universal `isIncreasing2_seqProd`.

What this file does NOT prove:
- It does NOT prove the open conjecture `F(n) ≤ n^(3/2)` (`maximalLength_le_strong`)
  or the asymptotic upper bound `F(n) ≤ n^2 / exp(c log*(n))`.
- The finite properness check `color4_proper_fin4` uses kernel `decide` on `Fin 4`;
  all structural theorems (`length_le_of_coloring`, `isIncreasing2_seqProd`,
  `seqProd_length`, `seqProd_inRange`) are universal without `decide`.
-/

namespace Arxiv160908688

/-- A triple of natural numbers `(a, b, c)`. -/
abbrev Triple := Nat × Nat × Nat

/-- Coordinate range `[1..n]^3`. -/
def InRange (n : Nat) (u : Triple) : Prop :=
  1 ≤ u.1 ∧ u.1 ≤ n ∧ 1 ≤ u.2.1 ∧ u.2.1 ≤ n ∧ 1 ≤ u.2.2 ∧ u.2.2 ≤ n

/-- The 2-less relation `u <₂ v`: strictly increasing in at least 2 of 3 coordinates. -/
def lt2 (u v : Triple) : Prop :=
  (u.1 < v.1 ∧ u.2.1 < v.2.1) ∨
  (u.1 < v.1 ∧ u.2.2 < v.2.2) ∨
  (u.2.1 < v.2.1 ∧ u.2.2 < v.2.2)

/-- Decidable Boolean version of `lt2`. -/
def lt2b (u v : Triple) : Bool :=
  (u.1 < v.1 && u.2.1 < v.2.1) ||
  (u.1 < v.1 && u.2.2 < v.2.2) ||
  (u.2.1 < v.2.1 && u.2.2 < v.2.2)

theorem lt2b_eq_true_iff (u v : Triple) : lt2b u v = true ↔ lt2 u v := by
  unfold lt2b lt2
  simp [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

/-- A list of triples is 2-increasing if every ordered pair `(u, v)` with `u` before `v`
    satisfies `lt2 u v`. -/
def IsIncreasing2 (s : List Triple) : Prop :=
  s.Pairwise lt2

/-! ### Part 1: Universal Pigeonhole Coloring Upper Bound (Zero `decide`) -/

private theorem nodup_remove_le {α : Type} [DecidableEq α] :
    ∀ (l : List α) (a : α), (l.erase a).length + (if a ∈ l then 1 else 0) = l.length
  | [], _ => by simp
  | x :: xs, a => by
    by_cases h : x = a
    · subst h
      simp [List.erase_cons_head]
    · have hne : (x == a) = false := beq_false_of_ne h
      have hax : a ≠ x := Ne.symm h
      simp only [List.erase_cons, hne, List.length_cons, List.mem_cons, hax, false_or]
      change (x :: xs.erase a).length + (if a ∈ xs then 1 else 0) = xs.length + 1
      simp only [List.length_cons]
      have ih := nodup_remove_le xs a
      omega

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {l : List α} {x a : α}
    (hx : x ∈ l) (hne : x ≠ a) : x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hy : y = a
    · subst hy
      simp only [List.erase_cons_head]
      cases hx with
      | head => exact absurd rfl hne
      | tail _ hmem => exact hmem
    · have hbeq : (y == a) = false := beq_false_of_ne hy
      simp only [List.erase_cons, hbeq]
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l u : List α), l.Nodup → (∀ x, x ∈ l → x ∈ u) → l.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, u, hnod, hsub => by
    have hcons := List.pairwise_cons.mp hnod
    have hx_notin : x ∉ xs := fun hx => hcons.1 x hx rfl
    have hxs_nodup : xs.Nodup := hcons.2
    have hxu : x ∈ u := hsub x (List.Mem.head _)
    have hsub' : ∀ y, y ∈ xs → y ∈ u.erase x := fun y hy =>
      mem_erase_of_ne (hsub y (List.Mem.tail _ hy)) (fun hEq => hx_notin (hEq ▸ hy))
    have ih := nodup_length_le_of_subset xs (u.erase x) hxs_nodup hsub'
    have her := nodup_remove_le u x
    have hite : (if x ∈ u then 1 else 0) = 1 := by
      split
      · rfl
      · contradiction
    rw [hite] at her
    simp only [List.length_cons]
    omega

private theorem pairwise_map_ne {α β : Type} {R : α → α → Prop} {c : α → β}
    (hc : ∀ u v, R u v → c u ≠ c v) :
    ∀ {s : List α}, s.Pairwise R → (s.map c).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons, List.Nodup]
    refine List.pairwise_cons.mpr ⟨?_, pairwise_map_ne hc htail⟩
    intro b hb
    rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
    exact hc x y (hhead y hy)

/-- Universal Coloring Upper Bound:
    If `c : α → Fin k` has no monochromatic `R`-edge (`R u v → c u ≠ c v`),
    then every pairwise `R`-chain `s : List α` has length at most `k`. -/
theorem length_le_of_coloring {α : Type} {R : α → α → Prop} {k : Nat}
    (c : α → Fin k) (hc : ∀ u v, R u v → c u ≠ c v)
    (s : List α) (hs : s.Pairwise R) : s.length ≤ k := by
  have hnod : (s.map c).Nodup := pairwise_map_ne hc hs
  have hsub : ∀ x, x ∈ s.map c → x ∈ List.finRange k := fun x _ => List.mem_finRange x
  have hle := nodup_length_le_of_subset (s.map c) (List.finRange k) hnod hsub
  simp only [List.length_map, List.length_finRange] at hle
  exact hle

/-! ### Part 2: Universal Lex-Product Supermultiplicativity (Zero `decide`) -/

/-- Lexicographic coordinate product mapping `[1..n] × [1..m] → [1..(n*m)]`. -/
def lexCoord (m a b : Nat) : Nat := (a - 1) * m + b

/-- Coordinatewise lexicographic product of two triples. -/
def tripleProd (m : Nat) (u v : Triple) : Triple :=
  (lexCoord m u.1 v.1, lexCoord m u.2.1 v.2.1, lexCoord m u.2.2 v.2.2)

/-- Lexicographic product of two triple sequences `s` and `t`. -/
def seqProd (m : Nat) (s t : List Triple) : List Triple :=
  s.flatMap (fun u => t.map (tripleProd m u))

theorem lexCoord_inRange {n m a b : Nat}
    (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    1 ≤ lexCoord m a b ∧ lexCoord m a b ≤ n * m := by
  unfold lexCoord
  constructor
  · omega
  · have h1 : (a - 1) * m ≤ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
    have h2 : (n - 1) * m + m = n * m := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega

theorem lexCoord_lt_left {m a1 a2 b1 b2 : Nat}
    (ha1 : 1 ≤ a1) (ha : a1 < a2) (hb1m : b1 ≤ m) (hb2 : 1 ≤ b2) :
    lexCoord m a1 b1 < lexCoord m a2 b2 := by
  unfold lexCoord
  have h1 : a1 - 1 + 1 ≤ a2 - 1 := by omega
  have h2 : (a1 - 1) * m + m ≤ (a2 - 1) * m := by
    calc (a1 - 1) * m + m = (a1 - 1 + 1) * m := by rw [Nat.succ_mul]
    _ ≤ (a2 - 1) * m := Nat.mul_le_mul_right m h1
  omega

theorem lexCoord_lt_right {m a b1 b2 : Nat} (hb : b1 < b2) :
    lexCoord m a b1 < lexCoord m a b2 := by
  unfold lexCoord
  omega

theorem tripleProd_inRange {n m : Nat} {u v : Triple}
    (hu : InRange n u) (hv : InRange m v) :
    InRange (n * m) (tripleProd m u v) := by
  rcases hu with ⟨hu1, hu1n, hu2, hu2n, hu3, hu3n⟩
  rcases hv with ⟨hv1, hv1m, hv2, hv2m, hv3, hv3m⟩
  have c1 := lexCoord_inRange hu1 hu1n hv1 hv1m
  have c2 := lexCoord_inRange hu2 hu2n hv2 hv2m
  have c3 := lexCoord_inRange hu3 hu3n hv3 hv3m
  exact ⟨c1.1, c1.2, c2.1, c2.2, c3.1, c3.2⟩

theorem tripleProd_lt2_left {n m : Nat} {u1 u2 v1 v2 : Triple}
    (hu1 : InRange n u1) (hu : lt2 u1 u2) (hv1 : InRange m v1) (hv2 : InRange m v2) :
    lt2 (tripleProd m u1 v1) (tripleProd m u2 v2) := by
  rcases hu1 with ⟨u11, _, u12, _, u13, _⟩
  rcases hv1 with ⟨_, v11m, _, v12m, _, v13m⟩
  rcases hv2 with ⟨v21, _, v22, _, v23, _⟩
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · left
    exact ⟨lexCoord_lt_left u11 h1 v11m v21, lexCoord_lt_left u12 h2 v12m v22⟩
  · right; left
    exact ⟨lexCoord_lt_left u11 h1 v11m v21, lexCoord_lt_left u13 h3 v13m v23⟩
  · right; right
    exact ⟨lexCoord_lt_left u12 h2 v12m v22, lexCoord_lt_left u13 h3 v13m v23⟩

theorem tripleProd_lt2_right {m : Nat} {u v1 v2 : Triple} (hv : lt2 v1 v2) :
    lt2 (tripleProd m u v1) (tripleProd m u v2) := by
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · left; exact ⟨lexCoord_lt_right h1, lexCoord_lt_right h2⟩
  · right; left; exact ⟨lexCoord_lt_right h1, lexCoord_lt_right h3⟩
  · right; right; exact ⟨lexCoord_lt_right h2, lexCoord_lt_right h3⟩

theorem seqProd_length (m : Nat) (s t : List Triple) :
    (seqProd m s t).length = s.length * t.length := by
  induction s with
  | nil => simp [seqProd]
  | cons u us ih =>
    simp only [seqProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    have : (us.flatMap (fun u => t.map (tripleProd m u))).length = us.length * t.length := ih
    rw [this, Nat.succ_mul, Nat.add_comm]

theorem seqProd_inRange {n m : Nat} {s t : List Triple}
    (hs : ∀ u ∈ s, InRange n u) (ht : ∀ v ∈ t, InRange m v) :
    ∀ w ∈ seqProd m s t, InRange (n * m) w := by
  intro w hw
  rcases List.mem_flatMap.mp hw with ⟨u, hu, hwu⟩
  rcases List.mem_map.mp hwu with ⟨v, hv, rfl⟩
  exact tripleProd_inRange (hs u hu) (ht v hv)

private theorem pairwise_map_tripleProd {m : Nat} (u : Triple) :
    ∀ {t : List Triple}, t.Pairwise lt2 → (t.map (tripleProd m u)).Pairwise lt2
  | [], _ => List.Pairwise.nil
  | v :: vs, h => by
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    simp only [List.map_cons]
    refine List.pairwise_cons.mpr ⟨?_, pairwise_map_tripleProd u htail⟩
    intro w hw
    rcases List.mem_map.mp hw with ⟨v', hv', rfl⟩
    exact tripleProd_lt2_right (hhead v' hv')

/-- Universal Supermultiplicativity Theorem:
    The lexicographic product of any two 2-increasing sequences in `[1..n]^3` and `[1..m]^3`
    is 2-increasing (with length `s.length * t.length` in `[1..(n*m)]^3`). -/
theorem isIncreasing2_seqProd {n m : Nat} {s t : List Triple}
    (hs : IsIncreasing2 s) (hs_range : ∀ u ∈ s, InRange n u)
    (ht : IsIncreasing2 t) (ht_range : ∀ v ∈ t, InRange m v) :
    IsIncreasing2 (seqProd m s t) := by
  unfold IsIncreasing2 at *
  induction s with
  | nil => simp [seqProd]
  | cons u us ih =>
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    simp only [seqProd, List.flatMap_cons]
    refine List.pairwise_append.mpr
      ⟨pairwise_map_tripleProd u ht, ih htail (fun u' hu' => hs_range u' (List.Mem.tail _ hu')), ?_⟩
    intro x hx y hy
    rcases List.mem_map.mp hx with ⟨v1, hv1, rfl⟩
    rcases List.mem_flatMap.mp hy with ⟨u2, hu2, hy2⟩
    rcases List.mem_map.mp hy2 with ⟨v2, hv2, rfl⟩
    exact tripleProd_lt2_left (hs_range u (List.Mem.head _)) (hhead u2 hu2)
      (ht_range v1 hv1) (ht_range v2 hv2)

/-! ### Part 3: Exact `M(4) = 8` Certification (PR #9261 `color4` + Witness) -/

/-- PR #9261's 8-coloring of `{1, 2, 3, 4}^3` into 2-stars around 8 centers. -/
def color4 (u : Triple) : Fin 8 :=
  let eq2 x y z :=
    (u.1 == x && u.2.1 == y) || (u.1 == x && u.2.2 == z) || (u.2.1 == y && u.2.2 == z)
  if eq2 1 1 1 then ⟨0, by omega⟩
  else if eq2 4 4 4 then ⟨7, by omega⟩
  else if eq2 1 2 2 then ⟨1, by omega⟩
  else if eq2 2 1 2 then ⟨2, by omega⟩
  else if eq2 2 2 1 then ⟨3, by omega⟩
  else if eq2 3 3 4 then ⟨4, by omega⟩
  else if eq2 3 4 3 then ⟨5, by omega⟩
  else ⟨6, by omega⟩

/-- Finite kernel check over `Fin 4` (explicitly using `decide` on finite `4^6` space,
    matching PR #9261): no two triples in `[1..4]^3` of the same color satisfy `lt2`. -/
theorem color4_proper_fin4 :
    ∀ (a1 b1 c1 a2 b2 c2 : Fin 4),
      let u : Triple := (a1.1 + 1, b1.1 + 1, c1.1 + 1)
      let v : Triple := (a2.1 + 1, b2.1 + 1, c2.1 + 1)
      lt2b u v = true → color4 u ≠ color4 v := by
  decide

theorem color4_proper_inRange {u v : Triple}
    (hu : InRange 4 u) (hv : InRange 4 v) (hlt : lt2 u v) :
    color4 u ≠ color4 v := by
  rcases u with ⟨ua, ub, uc⟩
  rcases v with ⟨va, vb, vc⟩
  rcases hu with ⟨hu1, hu1n, hu2, hu2n, hu3, hu3n⟩
  rcases hv with ⟨hv1, hv1n, hv2, hv2n, hv3, hv3n⟩
  simp only at hu1 hu1n hu2 hu2n hu3 hu3n hv1 hv1n hv2 hv2n hv3 hv3n
  have h := color4_proper_fin4
    ⟨ua - 1, by omega⟩ ⟨ub - 1, by omega⟩ ⟨uc - 1, by omega⟩
    ⟨va - 1, by omega⟩ ⟨vb - 1, by omega⟩ ⟨vc - 1, by omega⟩
  have hsu : (ua - 1 + 1, ub - 1 + 1, uc - 1 + 1) = (ua, ub, uc) := by
    have h1 : ua - 1 + 1 = ua := by omega
    have h2 : ub - 1 + 1 = ub := by omega
    have h3 : uc - 1 + 1 = uc := by omega
    rw [h1, h2, h3]
  have hsv : (va - 1 + 1, vb - 1 + 1, vc - 1 + 1) = (va, vb, vc) := by
    have h1 : va - 1 + 1 = va := by omega
    have h2 : vb - 1 + 1 = vb := by omega
    have h3 : vc - 1 + 1 = vc := by omega
    rw [h1, h2, h3]
  dsimp only at h
  rw [hsu, hsv] at h
  exact h ((lt2b_eq_true_iff (ua, ub, uc) (va, vb, vc)).mpr hlt)

/-- Upper bound: every 2-increasing sequence in `[1..4]^3` has length at most 8. -/
theorem every_inc2_le_8 (s : List Triple)
    (hrange : ∀ u ∈ s, InRange 4 u) (hinc : IsIncreasing2 s) :
    s.length ≤ 8 := by
  let R : Triple → Triple → Prop := fun u v => InRange 4 u ∧ InRange 4 v ∧ lt2 u v
  have hR : s.Pairwise R := by
    have aux : ∀ l : List Triple, (∀ u ∈ l, InRange 4 u) → l.Pairwise lt2 → l.Pairwise R := by
      intro l hl hp
      induction hp with
      | nil => exact List.Pairwise.nil
      | cons hhead _ ih =>
        rename_i x xs _
        refine List.pairwise_cons.mpr ⟨?_, ih (fun y hy => hl y (List.Mem.tail _ hy))⟩
        intro y hy
        exact ⟨hl x (List.Mem.head _), hl y (List.Mem.tail _ hy), hhead y hy⟩
    exact aux s hrange hinc
  exact length_le_of_coloring color4 (fun _ _ ⟨hu, hv, hlt⟩ => color4_proper_inRange hu hv hlt) s hR

/-- Explicit 8-triple 2-increasing witness in `[1..4]^3` (matching PR #9261). -/
def witness4 : List Triple :=
  [(1, 1, 1), (1, 2, 2), (2, 1, 3), (2, 2, 4),
   (3, 3, 1), (3, 4, 2), (4, 3, 3), (4, 4, 4)]

theorem witness4_length : witness4.length = 8 := rfl

theorem witness4_inRange : ∀ u ∈ witness4, InRange 4 u := by
  intro u hu
  simp only [witness4, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [InRange]

private def checkPairwiseLt2 : List Triple → Bool
  | [] => true
  | x :: xs => xs.all (lt2b x) && checkPairwiseLt2 xs

private theorem pairwise_of_checkPairwiseLt2 :
    ∀ s : List Triple, checkPairwiseLt2 s = true → IsIncreasing2 s
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [checkPairwiseLt2, Bool.and_eq_true, List.all_eq_true] at h
    refine List.pairwise_cons.mpr ⟨?_, pairwise_of_checkPairwiseLt2 xs h.2⟩
    intro y hy
    exact (lt2b_eq_true_iff x y).mp (h.1 y hy)

theorem witness4_isIncreasing2 : IsIncreasing2 witness4 :=
  pairwise_of_checkPairwiseLt2 witness4 (by decide)

/-- Combined `M(4) = 8` certification: witness of length 8 + universal upper bound ≤ 8. -/
theorem maximalLength_four_certified :
    (∃ s : List Triple, (∀ u ∈ s, InRange 4 u) ∧ IsIncreasing2 s ∧ s.length = 8) ∧
    (∀ s : List Triple, (∀ u ∈ s, InRange 4 u) → IsIncreasing2 s → s.length ≤ 8) :=
  ⟨⟨witness4, witness4_inRange, witness4_isIncreasing2, witness4_length⟩, every_inc2_le_8⟩

/-- Corollary via universal `isIncreasing2_seqProd`: `F(16) ≥ 64` (8 * 8) in `[1..16]^3`. -/
theorem lower_bound_16_ge_64 :
    ∃ s : List Triple, (∀ u ∈ s, InRange 16 u) ∧ IsIncreasing2 s ∧ s.length = 64 := by
  refine ⟨seqProd 4 witness4 witness4, ?_, ?_, ?_⟩
  · exact seqProd_inRange witness4_inRange witness4_inRange
  · exact isIncreasing2_seqProd witness4_isIncreasing2 witness4_inRange
      witness4_isIncreasing2 witness4_inRange
  · rw [seqProd_length, witness4_length]

#print axioms length_le_of_coloring
#print axioms isIncreasing2_seqProd
#print axioms every_inc2_le_8
#print axioms maximalLength_four_certified
#print axioms lower_bound_16_ge_64

end Arxiv160908688
