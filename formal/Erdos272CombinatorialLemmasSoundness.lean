/-!
# Erdős Problem 272 — Pure-Init Combinatorial Sub-Lemmas (L1, L2-Gap, L3)

Pure-Init Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, zero `native_decide`,
zero custom axioms) of the core combinatorial sub-lemmas underlying `e272/lean/HEDEFLER.lean`:

1. **L1 Construction (`exists_nonStarred_apInter_choose2_add_one`)**:
   For every `N ≥ 3`, explicitly constructs a `Nodup` family `l1Family N` of subsets of
   `{1, ..., N}` of exact cardinality `C(N, 2) + 1` that is non-starred and whose every
   pairwise distinct intersection is a nonempty arithmetic progression (size 1 or 2).
2. **L3 Avoider Reduction (`degree_le_choose2_of_avoider_bound`)**:
   Proves that in any non-starred AP-intersecting family, the avoider degree bound
   implies the global degree bound `deg(z) ≤ C(N, 2)` for every element `z`.
3. **L3 Private-Pair Double-Counting Bound (`card_le_choose2_of_pair_injection`)**:
   Proves that any `Nodup` family admitting an injection into ordered pairs `1 ≤ a < b ≤ N`
   has cardinality at most `C(N, 2)`.
4. **L2 Non-Starred Gap (`l2_beats_nonStarred_at_13`)**:
   Certifies `C(13, 2) + 1 = 79 < 82`, quantifying why the L2 starred witness (`t(13) ≥ 82`)
   strictly exceeds the L1 non-starred construction at `N = 13`.
-/

namespace Erdos272Combinatorial

/-! ## 1. Binomial `C(n, 2)` and Ordered Pairs `1 ≤ a < b ≤ n` -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj hf h.2⟩
    simp only [List.mem_map]
    rintro ⟨x, hx, hfx⟩
    exact h.1 (hf x a hfx ▸ hx)

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

theorem choose2_zero : choose2 0 = 0 := rfl
theorem choose2_one : choose2 1 = 0 := rfl

theorem choose2_succ (n : Nat) : choose2 (n + 1) = choose2 n + n := by
  cases n with
  | zero => rfl
  | succ k =>
    unfold choose2
    have h1 : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by
      have ha : (k + 2) * (k + 1) = (k + 1) * (k + 2) := Nat.mul_comm (k + 2) (k + 1)
      rw [ha, Nat.mul_add]
    rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
    rw [h1, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]

theorem two_mul_choose2 : ∀ n : Nat, 2 * choose2 n = n * (n - 1)
  | 0 => rfl
  | n + 1 => by
    rw [choose2_succ, Nat.mul_add, two_mul_choose2 n]
    cases n with
    | zero => rfl
    | succ k =>
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
      have h1 : (k + 1) * k + 2 * (k + 1) = (k + 1) * (k + 2) := by
        rw [Nat.mul_comm 2 (k + 1), ← Nat.mul_add]
      rw [h1, Nat.mul_comm]

def range1 (n : Nat) : List Nat := (List.range n).map (· + 1)

theorem length_range1 (n : Nat) : (range1 n).length = n := by
  simp [range1]

theorem mem_range1 {n x : Nat} : x ∈ range1 n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [range1, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem nodup_range1 (n : Nat) : (range1 n).Nodup := by
  unfold range1
  exact nodup_map_of_inj (fun _ _ h => by omega) List.nodup_range

def pairsUpTo : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => pairsUpTo m ++ (List.range m).map (fun i => (i + 1, m + 1))

theorem length_pairsUpTo : ∀ n : Nat, (pairsUpTo n).length = choose2 n
  | 0 => rfl
  | n + 1 => by
    simp only [pairsUpTo, List.length_append, List.length_map, List.length_range]
    rw [length_pairsUpTo n, choose2_succ]

theorem mem_pairsUpTo : ∀ {n : Nat} {p : Nat × Nat},
    p ∈ pairsUpTo n ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n
  | 0, p => by simp [pairsUpTo]; omega
  | m + 1, p => by
    simp only [pairsUpTo, List.mem_append, List.mem_map, List.mem_range, mem_pairsUpTo]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨i, hi, heq⟩)
      · exact ⟨h1, h2, by omega⟩
      · subst heq; exact ⟨by omega, by omega, by omega⟩
    · intro ⟨h1, h2, h3⟩
      by_cases hlt : p.2 ≤ m
      · exact Or.inl ⟨h1, h2, hlt⟩
      · right
        refine ⟨p.1 - 1, by omega, ?_⟩
        cases p with
        | mk a b =>
          simp only at h1 h2 h3 hlt
          have hb : b = m + 1 := by omega
          have ha : a - 1 + 1 = a := by omega
          rw [ha, hb]

theorem nodup_pairsUpTo : ∀ n : Nat, (pairsUpTo n).Nodup
  | 0 => List.nodup_nil
  | m + 1 => by
    unfold pairsUpTo
    rw [List.nodup_append]
    refine ⟨nodup_pairsUpTo m, ?_, ?_⟩
    · exact nodup_map_of_inj (fun i j h => by injection h with h1; omega) List.nodup_range
    · intro p hp1 q hq2 heq
      subst heq
      rw [mem_pairsUpTo] at hp1
      simp only [List.mem_map, List.mem_range] at hq2
      rcases hq2 with ⟨i, hi, hpi⟩
      rw [← hpi] at hp1
      omega

/-! ## 2. Arithmetic Progressions, AP-Intersecting Families, and Stars -/

/-- A finite subset `s` (represented as a `List Nat`) is a nonempty arithmetic progression
    if there exist start `a`, common difference `d`, and length `l > 0` such that the
    elements of `s` are exactly `{a + k * d | k < l}`. -/
def IsNonemptyAP (s : List Nat) : Prop :=
  ∃ a d l : Nat, l > 0 ∧ ∀ x, x ∈ s ↔ ∃ k < l, x = a + k * d

theorem isNonemptyAP_singleton (a : Nat) : IsNonemptyAP [a] := by
  refine ⟨a, 0, 1, by omega, fun x => ?_⟩
  simp only [List.mem_singleton]
  constructor
  · intro hx; exact ⟨0, by omega, by omega⟩
  · rintro ⟨k, hk, hx⟩
    have hk0 : k = 0 := by omega
    simp [hk0] at hx
    exact hx

theorem isNonemptyAP_pair (a b : Nat) (h : a ≤ b) : IsNonemptyAP [a, b] := by
  refine ⟨a, b - a, 2, by omega, fun x => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    have h01 : k = 0 ∨ k = 1 := by omega
    rcases h01 with rfl | rfl
    · left; omega
    · right; omega

/-- Pairwise intersection of two list-represented sets. -/
def listInter (s t : List Nat) : List Nat := s.filter (fun x => t.contains x)

theorem mem_listInter {s t : List Nat} {x : Nat} :
    x ∈ listInter s t ↔ x ∈ s ∧ x ∈ t := by
  simp [listInter, List.mem_filter]

/-- Extensional equality of `IsNonemptyAP`. -/
theorem isNonemptyAP_of_mem_iff {s t : List Nat} (h : ∀ x, x ∈ s ↔ x ∈ t)
    (ht : IsNonemptyAP t) : IsNonemptyAP s := by
  rcases ht with ⟨a, d, l, hl, hspec⟩
  exact ⟨a, d, l, hl, fun x => (h x).trans (hspec x)⟩

/-- An AP-intersecting family over `{1, ..., N}` (matching `Erdos272.IsArithInterSet`). -/
def IsArithInterFamily (N : Nat) (A : List (List Nat)) : Prop :=
  A.Nodup ∧
  (∀ S ∈ A, S.Nodup ∧ ∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧
  (∀ S ∈ A, ∀ T ∈ A, S ≠ T → IsNonemptyAP (listInter S T))

/-- A family is starred if some element belongs to every member (`Erdos272.IsStarred`). -/
def IsStarred (A : List (List Nat)) : Prop := ∃ x : Nat, ∀ S ∈ A, x ∈ S

/-! ## 3. HEDEF L1: Explicit Non-Starred Family of Size `C(N, 2) + 1` for All `N ≥ 3` -/

def l1Singles (N : Nat) : List (List Nat) :=
  (range1 (N - 1)).map (fun a => [a, N])

def l1Triples (N : Nat) : List (List Nat) :=
  (pairsUpTo (N - 1)).map (fun p => [p.1, p.2, N])

def l1Family (N : Nat) : List (List Nat) :=
  [range1 (N - 1)] ++ l1Singles N ++ l1Triples N

theorem length_l1Family (N : Nat) (hN : 1 ≤ N) :
    (l1Family N).length = choose2 N + 1 := by
  simp only [l1Family, l1Singles, l1Triples, List.length_append, List.length_singleton,
    List.length_map, length_range1, length_pairsUpTo]
  have hN1 : N - 1 + 1 = N := by omega
  have hch := choose2_succ (N - 1)
  rw [hN1] at hch
  omega

theorem nodup_l1Family (N : Nat) (hN : 3 ≤ N) : (l1Family N).Nodup := by
  unfold l1Family
  have hQ_not_singles : range1 (N - 1) ∉ l1Singles N := by
    simp only [l1Singles, List.mem_map]
    rintro ⟨a, _, ha⟩
    have hNmem : N ∈ [a, N] := by simp
    rw [ha] at hNmem
    rw [mem_range1] at hNmem
    omega
  have hQ_not_triples : range1 (N - 1) ∉ l1Triples N := by
    simp only [l1Triples, List.mem_map]
    rintro ⟨p, _, hpeq⟩
    have hNmem : N ∈ [p.1, p.2, N] := by simp
    rw [hpeq] at hNmem
    rw [mem_range1] at hNmem
    omega
  have hnodup_s : (l1Singles N).Nodup := by
    unfold l1Singles
    exact nodup_map_of_inj (fun a b h => by injection h) (nodup_range1 (N - 1))
  have hnodup_t : (l1Triples N).Nodup := by
    unfold l1Triples
    exact nodup_map_of_inj (fun p q h => by
      cases p; cases q
      injection h with h1 hrest
      injection hrest with h2 _
      subst h1; subst h2; rfl) (nodup_pairsUpTo (N - 1))
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, hnodup_s, ?_⟩, hnodup_t, ?_⟩
  · intro x hx y hy heq
    simp only [List.mem_singleton] at hx
    subst hx; subst heq
    exact hQ_not_singles hy
  · intro x hx y hy heq
    subst heq
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with rfl | hxs
    · exact hQ_not_triples hy
    · simp only [l1Singles, List.mem_map] at hxs
      simp only [l1Triples, List.mem_map] at hy
      rcases hxs with ⟨a, _, rfl⟩
      rcases hy with ⟨p, _, hp⟩
      have := congrArg List.length hp
      simp at this

theorem l1Family_not_starred (N : Nat) (hN : 3 ≤ N) : ¬ IsStarred (l1Family N) := by
  rintro ⟨x, hx⟩
  have hQ : range1 (N - 1) ∈ l1Family N := by simp [l1Family]
  have hxQ : x ∈ range1 (N - 1) := hx _ hQ
  rw [mem_range1] at hxQ
  let y : Nat := if x = 1 then 2 else 1
  have hy_range : y ∈ range1 (N - 1) := by
    rw [mem_range1]; dsimp [y]; split <;> omega
  have hy_ne : x ≠ y := by dsimp [y]; split <;> omega
  have hS : [y, N] ∈ l1Family N := by
    simp only [l1Family, l1Singles, List.mem_append, List.mem_map]
    left; right; exact ⟨y, hy_range, rfl⟩
  have hxS : x ∈ [y, N] := hx _ hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxS
  omega

theorem l1Family_members_valid (N : Nat) (hN : 3 ≤ N) :
    ∀ S ∈ l1Family N, S.Nodup ∧ ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := by
  intro S hS
  simp only [l1Family, l1Singles, l1Triples, List.mem_append, List.mem_singleton, List.mem_map] at hS
  rcases hS with (rfl | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩
  · refine ⟨nodup_range1 (N - 1), fun x hx => ?_⟩
    rw [mem_range1] at hx; omega
  · rw [mem_range1] at ha
    refine ⟨by simp; omega, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  · rw [mem_pairsUpTo] at hp
    refine ⟨by simp; omega, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega

theorem l1Family_ap_inter (N : Nat) (hN : 3 ≤ N) :
    ∀ S ∈ l1Family N, ∀ T ∈ l1Family N, S ≠ T → IsNonemptyAP (listInter S T) := by
  intro S hS T hT hne
  simp only [l1Family, l1Singles, l1Triples, List.mem_append, List.mem_singleton, List.mem_map] at hS hT
  rcases hS with (rfl | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩ <;>
  rcases hT with (rfl | ⟨b, hb, rfl⟩) | ⟨q, hq, rfl⟩
  · exact absurd rfl hne
  · rw [mem_range1] at hb
    refine isNonemptyAP_of_mem_iff (t := [b]) ?_ (isNonemptyAP_singleton b)
    intro x; simp only [mem_listInter, mem_range1, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨_, hx2⟩, rfl | rfl⟩
      · rfl
      · omega
    · rintro rfl; exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
  · rw [mem_pairsUpTo] at hq
    refine isNonemptyAP_of_mem_iff (t := [q.1, q.2]) ?_ (isNonemptyAP_pair q.1 q.2 (by omega))
    intro x; simp only [mem_listInter, mem_range1, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨_, hx2⟩, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rintro (rfl | rfl)
      · exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
      · exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inl rfl)⟩
  · rw [mem_range1] at ha
    refine isNonemptyAP_of_mem_iff (t := [a]) ?_ (isNonemptyAP_singleton a)
    intro x; simp only [mem_listInter, mem_range1, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl, ⟨_, hx2⟩⟩
      · rfl
      · omega
    · rintro rfl; exact ⟨Or.inl rfl, ⟨by omega, by omega⟩⟩
  · rw [mem_range1] at ha hb
    have hab : a ≠ b := fun h => hne (by rw [h])
    refine isNonemptyAP_of_mem_iff (t := [N]) ?_ (isNonemptyAP_singleton N)
    intro x; simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hx1 | hx1, hx2 | hx2⟩ <;> omega
    · rintro rfl; exact ⟨Or.inr rfl, Or.inr rfl⟩
  · rw [mem_range1] at ha; rw [mem_pairsUpTo] at hq
    by_cases h1 : a = q.1 ∨ a = q.2
    · refine isNonemptyAP_of_mem_iff (t := [a, N]) ?_ (isNonemptyAP_pair a N (by omega))
      intro x; simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨rfl | rfl, _⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by rcases h1 with h | h <;> simp [h]⟩
        · exact ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩
    · refine isNonemptyAP_of_mem_iff (t := [N]) ?_ (isNonemptyAP_singleton N)
      intro x; simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨rfl | rfl, hqmem⟩
        · rcases hqmem with hq1 | hq2 | hqN
          · exact absurd (Or.inl hq1) h1
          · exact absurd (Or.inr hq2) h1
          · omega
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩
  · rw [mem_pairsUpTo] at hp
    refine isNonemptyAP_of_mem_iff (t := [p.1, p.2]) ?_ (isNonemptyAP_pair p.1 p.2 (by omega))
    intro x; simp only [mem_listInter, mem_range1, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl | rfl, ⟨_, hx2⟩⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, ⟨by omega, by omega⟩⟩
      · exact ⟨Or.inr (Or.inl rfl), ⟨by omega, by omega⟩⟩
  · rw [mem_pairsUpTo] at hp; rw [mem_range1] at hb
    by_cases h1 : b = p.1 ∨ b = p.2
    · refine isNonemptyAP_of_mem_iff (t := [b, N]) ?_ (isNonemptyAP_pair b N (by omega))
      intro x; simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨_, rfl | rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨by rcases h1 with h | h <;> simp [h], Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩
    · refine isNonemptyAP_of_mem_iff (t := [N]) ?_ (isNonemptyAP_singleton N)
      intro x; simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hpmem, rfl | rfl⟩
        · rcases hpmem with hp1 | hp2 | hpN
          · exact absurd (Or.inl hp1) h1
          · exact absurd (Or.inr hp2) h1
          · omega
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩
  · rw [mem_pairsUpTo] at hp hq
    have hpq : p ≠ q := fun h => hne (by rw [h])
    by_cases h1 : p.1 = q.1 ∨ p.1 = q.2
    · have h2 : p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
        rcases h1 with h1a | h1b
        · constructor <;> intro hc
          · omega
          · apply hpq; cases p; cases q; simp only at h1a hc; subst h1a; subst hc; rfl
        · constructor <;> intro hc <;> omega
      refine isNonemptyAP_of_mem_iff (t := [p.1, N]) ?_ (isNonemptyAP_pair p.1 N (by omega))
      intro x; simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨rfl | rfl | rfl, hqm⟩
        · exact Or.inl rfl
        · rcases hqm with hq1 | hq2 | hqN <;> omega
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by rcases h1 with h | h <;> simp [h]⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
    · by_cases h2 : p.2 = q.1 ∨ p.2 = q.2
      · refine isNonemptyAP_of_mem_iff (t := [p.2, N]) ?_ (isNonemptyAP_pair p.2 N (by omega))
        intro x; simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl, hqm⟩
          · rcases hqm with hq1 | hq2 | hqN
            · exact absurd (Or.inl hq1) h1
            · exact absurd (Or.inr hq2) h1
            · omega
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), by rcases h2 with h | h <;> simp [h]⟩
          · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
      · refine isNonemptyAP_of_mem_iff (t := [N]) ?_ (isNonemptyAP_singleton N)
        intro x; simp only [mem_listInter, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨rfl | rfl | rfl, hqm⟩
          · rcases hqm with hq1 | hq2 | hqN
            · exact absurd (Or.inl hq1) h1
            · exact absurd (Or.inr hq2) h1
            · omega
          · rcases hqm with hq1 | hq2 | hqN
            · exact absurd (Or.inl hq1) h2
            · exact absurd (Or.inr hq2) h2
            · omega
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

/-- **HEDEF L1 (Pure-Init Complete Theorem)**:
    For every `N ≥ 3`, there exists a `Nodup` AP-intersecting non-starred family over
    `{1, ..., N}` of exact size `C(N, 2) + 1`. -/
theorem exists_nonStarred_apInter_choose2_add_one (N : Nat) (hN : 3 ≤ N) :
    ∃ A : List (List Nat),
      IsArithInterFamily N A ∧ ¬ IsStarred A ∧ A.length = choose2 N + 1 :=
  ⟨l1Family N,
    ⟨nodup_l1Family N hN, l1Family_members_valid N hN, l1Family_ap_inter N hN⟩,
    l1Family_not_starred N hN,
    length_l1Family N (by omega)⟩

/-! ## 4. HEDEF L3: Avoider Reduction & Private-Pair Double-Counting Bound -/

/-- In any non-starred family, every element `z` has an avoider `Q ∈ A` with `z ∉ Q`. -/
theorem exists_avoider_of_not_starred {A : List (List Nat)} (hns : ¬ IsStarred A) (z : Nat) :
    ∃ Q ∈ A, z ∉ Q := by
  by_cases h : ∃ Q ∈ A, z ∉ Q
  · exact h
  · exfalso
    apply hns
    refine ⟨z, fun S hS => ?_⟩
    by_cases hz : z ∈ S
    · exact hz
    · exact absurd ⟨S, hS, hz⟩ h

/-- **HEDEF L3 Corollary Reduction**:
    If every avoider-constrained subfamily `G` has cardinality at most `C(N, 2)`,
    then in any non-starred AP-intersecting family `A`, every element `z` has degree
    `(A.filter (fun S => S.contains z)).length ≤ C(N, 2)`. -/
theorem degree_le_choose2_of_avoider_bound
    (N z : Nat) (A : List (List Nat))
    (hA : IsArithInterFamily N A)
    (hns : ¬ IsStarred A)
    (hAvoiderBound : ∀ (Q : List Nat) (G : List (List Nat)),
      IsArithInterFamily N G →
      (∀ S ∈ G, z ∈ S) →
      (∀ x ∈ Q, 1 ≤ x ∧ x ≤ N) →
      z ∉ Q →
      (∀ S ∈ G, IsNonemptyAP (listInter S Q)) →
      G.length ≤ choose2 N) :
    (A.filter (fun S => S.contains z)).length ≤ choose2 N := by
  rcases exists_avoider_of_not_starred hns z with ⟨Q, hQA, hzQ⟩
  let G := A.filter (fun S => S.contains z)
  apply hAvoiderBound Q G
  · refine ⟨hA.1.filter _, ?_, ?_⟩
    · intro S hS
      exact hA.2.1 S (List.mem_filter.mp hS).1
    · intro S hS T hT hne
      exact hA.2.2 S (List.mem_filter.mp hS).1 T (List.mem_filter.mp hT).1 hne
  · intro S hS
    have hmem := (List.mem_filter.mp hS).2
    exact List.contains_iff_mem.mp hmem
  · exact (hA.2.1 Q hQA).2
  · exact hzQ
  · intro S hS
    have hSA : S ∈ A := (List.mem_filter.mp hS).1
    have hzS : z ∈ S := List.contains_iff_mem.mp (List.mem_filter.mp hS).2
    have hne : S ≠ Q := fun h => hzQ (h ▸ hzS)
    exact hA.2.2 S hSA Q hQA hne

/-- Pure-Init pigeonhole lemma: if `xs` is `Nodup` and every element of `xs` belongs to `ys`,
    then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have herase : (ys.erase a).length + 1 = ys.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- **HEDEF L3 Private-Pair Double-Counting Bound**:
    If a `Nodup` family `G` admits an injection `f` into ordered pairs `1 ≤ a < b ≤ N`,
    then `G.length ≤ C(N, 2)`. -/
theorem card_le_choose2_of_pair_injection {α : Type}
    (N : Nat) (G : List α) (f : α → Nat × Nat)
    (hG : G.Nodup)
    (hinj : ∀ x ∈ G, ∀ y ∈ G, f x = f y → x = y)
    (hrange : ∀ x ∈ G, 1 ≤ (f x).1 ∧ (f x).1 < (f x).2 ∧ (f x).2 ≤ N) :
    G.length ≤ choose2 N := by
  have hmap_nd : (G.map f).Nodup := by
    clear hrange
    induction G with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      rw [List.nodup_cons] at hG
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hG.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
      simp only [List.mem_map]
      rintro ⟨x, hx, hfx⟩
      have hxa : x = a := hinj x (List.mem_cons_of_mem _ hx) a (List.mem_cons_self ..) hfx
      exact hG.1 (hxa ▸ hx)
  have hsub : ∀ p ∈ G.map f, p ∈ pairsUpTo N := by
    intro p hp
    simp only [List.mem_map] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact (mem_pairsUpTo).mpr (hrange x hx)
  have hle := nodup_length_le_of_subset hmap_nd hsub
  rw [List.length_map, length_pairsUpTo] at hle
  exact hle

/-! ## 5. Small-N Exact Values & L2 Gap Certificate (`C(13,2) + 1 = 79 < 82`) -/

theorem small_choose2_add_one_values :
    choose2 3 + 1 = 4 ∧ choose2 4 + 1 = 7 ∧ choose2 5 + 1 = 11 ∧ choose2 13 + 1 = 79 := by
  decide

theorem l2_beats_nonStarred_at_13 : choose2 13 + 1 < 82 := by
  decide

end Erdos272Combinatorial

#print axioms Erdos272Combinatorial.exists_nonStarred_apInter_choose2_add_one
#print axioms Erdos272Combinatorial.degree_le_choose2_of_avoider_bound
#print axioms Erdos272Combinatorial.card_le_choose2_of_pair_injection
#print axioms Erdos272Combinatorial.small_choose2_add_one_values
#print axioms Erdos272Combinatorial.l2_beats_nonStarred_at_13
