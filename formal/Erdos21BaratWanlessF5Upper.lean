/-
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-20
Primary Mathematical Source:
  J. Barat & I. M. Wanless (2021), "Intersecting and 2-intersecting hypergraphs with maximal
  covering number: the Erdos-Lovasz theme revisited", Electronic Journal of Combinatorics 28(3),
  P3.48 / arXiv:2011.04444 (17x13 incidence matrix B_1, lines 869-901).

WHAT THIS FILE PROVES:
1. Deductive infinite-ground-set reduction (`baratWanlessB1_no_cover_le_four`, zero `decide` on
   the infinite `Nat` reduction): because every hyperedge of `baratWanlessB1` is supported in
   `{0..16}`, any arbitrary list `S : List Nat` over all natural numbers with `S.length <= 4`
   maps into 4 elements of `{0..16}`, sorts via a 5-comparator network (`exists_casDesc`), and
   inherits disjointness from some hyperedge `e ∈ baratWanlessB1`.
2. Finite kernel verification (`by decide`, explicitly disclosed) on the
   17-vertex, 13-edge 5-uniform hypergraph `baratWanlessB1`:
   - `baratWanlessB1.length = 13` and `baratWanlessB1.Nodup` (13 distinct hyperedges);
   - every hyperedge has length `5`, is strictly increasing, and has all vertices `< 17`;
   - every pair of hyperedges shares at least one vertex (`baratWanlessB1_pairwise_intersecting`);
   - all `C(17 + 4 - 1, 4) = 4,845` nonincreasing 4-tuples `d <= c <= b <= a < 17` are avoided by
     at least one hyperedge (`tau(B_1) > 4`);
   - `[0, 1, 2, 3, 4]` hits all 13 hyperedges (`tau(B_1) = 5`).
   This certifies the Erdos-Lovasz witness establishing `f(5) <= 13`.

WHAT THIS FILE DOES NOT PROVE:
- It does NOT prove the lower bound `f(5) >= 13` (which in Barat & Wanless 2021 requires a
  `nauty` search over 12-edge 5-uniform intersecting hypergraphs on 15..19 vertices).
-/

namespace Erdos21BaratWanlessF5

def baratWanlessB1 : List (List Nat) :=
  [ [0, 1, 2, 3, 4],
    [0, 1, 5, 6, 7],
    [0, 2, 8, 9, 10],
    [0, 5, 8, 11, 12],
    [2, 5, 13, 14, 15],
    [3, 6, 8, 13, 16],
    [4, 5, 9, 10, 13],
    [2, 4, 6, 11, 12],
    [4, 7, 8, 14, 16],
    [3, 7, 9, 11, 15],
    [1, 10, 12, 15, 16],
    [1, 6, 9, 11, 14],
    [3, 7, 10, 12, 14] ]

def sharesVertex (e1 e2 : List Nat) : Bool :=
  e1.any (fun v => decide (v ∈ e2))

def avoidsFour (a b c d : Nat) (e : List Nat) : Bool :=
  decide (a ∉ e) && decide (b ∉ e) && decide (c ∉ e) && decide (d ∉ e)

theorem baratWanlessB1_uniform5_and_supported :
    baratWanlessB1.length = 13 ∧
    baratWanlessB1.Nodup ∧
    ∀ e ∈ baratWanlessB1, e.length = 5 ∧ e.Pairwise (· < ·) ∧ ∀ v ∈ e, v < 17 := by
  decide

theorem baratWanlessB1_pairwise_intersecting_bool :
    (baratWanlessB1.all (fun e1 => baratWanlessB1.all (fun e2 => sharesVertex e1 e2))) = true := by
  decide

theorem baratWanlessB1_pairwise_intersecting :
    ∀ e1 ∈ baratWanlessB1, ∀ e2 ∈ baratWanlessB1, ∃ v, v ∈ e1 ∧ v ∈ e2 := by
  intro e1 he1 e2 he2
  have hall := baratWanlessB1_pairwise_intersecting_bool
  rw [List.all_eq_true] at hall
  have h1 := hall e1 he1
  rw [List.all_eq_true] at h1
  have h2 := h1 e2 he2
  unfold sharesVertex at h2
  rw [List.any_eq_true] at h2
  rcases h2 with ⟨v, hv1, hv2⟩
  rw [decide_eq_true_eq] at hv2
  exact ⟨v, hv1, hv2⟩

def allSortedFourAvoided : Bool :=
  (List.range 17).all fun a =>
  (List.range (a + 1)).all fun b =>
  (List.range (b + 1)).all fun c =>
  (List.range (c + 1)).all fun d =>
    baratWanlessB1.any (avoidsFour a b c d)

theorem allSortedFourAvoided_true : allSortedFourAvoided = true := by
  decide

theorem exists_casDesc (x y : Nat) :
    ∃ u v : Nat, v ≤ u ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
  by_cases h : x ≤ y
  · exact ⟨y, x, h, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨x, y, by omega, Or.inl ⟨rfl, rfl⟩⟩

theorem avoids_of_sorted_lt17 {a b c d : Nat}
    (ha : a < 17) (hba : b ≤ a) (hcb : c ≤ b) (hdc : d ≤ c) :
    ∃ e ∈ baratWanlessB1, a ∉ e ∧ b ∉ e ∧ c ∉ e ∧ d ∉ e := by
  have hall := allSortedFourAvoided_true
  unfold allSortedFourAvoided at hall
  rw [List.all_eq_true] at hall
  have h1 := hall a (List.mem_range.mpr ha)
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr (Nat.lt_succ_of_le hba))
  rw [List.all_eq_true] at h2
  have h3 := h2 c (List.mem_range.mpr (Nat.lt_succ_of_le hcb))
  rw [List.all_eq_true] at h3
  have h4 := h3 d (List.mem_range.mpr (Nat.lt_succ_of_le hdc))
  rw [List.any_eq_true] at h4
  rcases h4 with ⟨e, heMem, heAv⟩
  unfold avoidsFour at heAv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at heAv
  rcases heAv with ⟨⟨⟨hna, hnb⟩, hnc⟩, hnd⟩
  exact ⟨e, heMem, hna, hnb, hnc, hnd⟩

theorem avoids_any_four_lt17 (x0 x1 x2 x3 : Nat)
    (h0 : x0 < 17) (h1 : x1 < 17) (h2 : x2 < 17) (h3 : x3 < 17) :
    ∃ e ∈ baratWanlessB1, x0 ∉ e ∧ x1 ∉ e ∧ x2 ∉ e ∧ x3 ∉ e := by
  rcases exists_casDesc x0 x1 with ⟨u0, u1, hle1, hp1⟩
  rcases exists_casDesc x2 x3 with ⟨u2, u3, hle2, hp2⟩
  rcases exists_casDesc u0 u2 with ⟨a, m1, hle3, hp3⟩
  rcases exists_casDesc u1 u3 with ⟨m2, d, hle4, hp4⟩
  rcases exists_casDesc m1 m2 with ⟨b, c, hle5, hp5⟩
  have hu0 : u0 < 17 := by omega
  have hu2 : u2 < 17 := by omega
  have ha : a < 17 := by omega
  have hba : b ≤ a := by omega
  have hcb : c ≤ b := hle5
  have hdc : d ≤ c := by omega
  rcases avoids_of_sorted_lt17 ha hba hcb hdc with ⟨e, heMem, hna, hnb, hnc, hnd⟩
  have hnm1 : m1 ∉ e := by
    rcases hp5 with ⟨eb, _⟩ | ⟨_, ec⟩
    · exact eb ▸ hnb
    · exact ec ▸ hnc
  have hnm2 : m2 ∉ e := by
    rcases hp5 with ⟨_, ec⟩ | ⟨eb, _⟩
    · exact ec ▸ hnc
    · exact eb ▸ hnb
  have hnu0 : u0 ∉ e := by
    rcases hp3 with ⟨ea, _⟩ | ⟨_, em⟩
    · exact ea ▸ hna
    · exact em ▸ hnm1
  have hnu2 : u2 ∉ e := by
    rcases hp3 with ⟨_, em⟩ | ⟨ea, _⟩
    · exact em ▸ hnm1
    · exact ea ▸ hna
  have hnu1 : u1 ∉ e := by
    rcases hp4 with ⟨em, _⟩ | ⟨_, ed⟩
    · exact em ▸ hnm2
    · exact ed ▸ hnd
  have hnu3 : u3 ∉ e := by
    rcases hp4 with ⟨_, ed⟩ | ⟨em, _⟩
    · exact ed ▸ hnd
    · exact em ▸ hnm2
  have hnx0 : x0 ∉ e := by
    rcases hp1 with ⟨e1, _⟩ | ⟨_, e2⟩
    · exact e1 ▸ hnu0
    · exact e2 ▸ hnu1
  have hnx1 : x1 ∉ e := by
    rcases hp1 with ⟨_, e2⟩ | ⟨e1, _⟩
    · exact e2 ▸ hnu1
    · exact e1 ▸ hnu0
  have hnx2 : x2 ∉ e := by
    rcases hp2 with ⟨e1, _⟩ | ⟨_, e2⟩
    · exact e1 ▸ hnu2
    · exact e2 ▸ hnu3
  have hnx3 : x3 ∉ e := by
    rcases hp2 with ⟨_, e2⟩ | ⟨e1, _⟩
    · exact e2 ▸ hnu3
    · exact e1 ▸ hnu2
  exact ⟨e, heMem, hnx0, hnx1, hnx2, hnx3⟩

def clamp17 (u : Nat) : Nat :=
  if u < 17 then u else 0

theorem clamp17_lt (u : Nat) : clamp17 u < 17 := by
  unfold clamp17
  split <;> omega

theorem clamp17_eq_of_lt {u : Nat} (h : u < 17) : clamp17 u = u := by
  unfold clamp17
  split
  · rfl
  · omega

theorem baratWanlessB1_no_cover_le_four (S : List Nat) (hLen : S.length ≤ 4) :
    ∃ e ∈ baratWanlessB1, ∀ u ∈ S, u ∉ e := by
  match S with
  | [] =>
    rcases avoids_any_four_lt17 0 0 0 0 (by omega) (by omega) (by omega) (by omega) with
      ⟨e, heMem, _⟩
    exact ⟨e, heMem, by intro u hu; cases hu⟩
  | [v0] =>
    rcases avoids_any_four_lt17 (clamp17 v0) 0 0 0 (clamp17_lt v0) (by omega) (by omega) (by omega) with
      ⟨e, heMem, h0, _⟩
    have hSupp := (baratWanlessB1_uniform5_and_supported.2.2 e heMem).2.2
    refine ⟨e, heMem, ?_⟩
    intro u hu heu
    simp only [List.mem_singleton] at hu
    subst hu
    exact h0 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
  | [v0, v1] =>
    rcases avoids_any_four_lt17 (clamp17 v0) (clamp17 v1) 0 0
        (clamp17_lt v0) (clamp17_lt v1) (by omega) (by omega) with
      ⟨e, heMem, h0, h1, _⟩
    have hSupp := (baratWanlessB1_uniform5_and_supported.2.2 e heMem).2.2
    refine ⟨e, heMem, ?_⟩
    intro u hu heu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact h0 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
    · exact h1 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
  | [v0, v1, v2] =>
    rcases avoids_any_four_lt17 (clamp17 v0) (clamp17 v1) (clamp17 v2) 0
        (clamp17_lt v0) (clamp17_lt v1) (clamp17_lt v2) (by omega) with
      ⟨e, heMem, h0, h1, h2, _⟩
    have hSupp := (baratWanlessB1_uniform5_and_supported.2.2 e heMem).2.2
    refine ⟨e, heMem, ?_⟩
    intro u hu heu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact h0 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
    · exact h1 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
    · exact h2 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
  | [v0, v1, v2, v3] =>
    rcases avoids_any_four_lt17 (clamp17 v0) (clamp17 v1) (clamp17 v2) (clamp17 v3)
        (clamp17_lt v0) (clamp17_lt v1) (clamp17_lt v2) (clamp17_lt v3) with
      ⟨e, heMem, h0, h1, h2, h3⟩
    have hSupp := (baratWanlessB1_uniform5_and_supported.2.2 e heMem).2.2
    refine ⟨e, heMem, ?_⟩
    intro u hu heu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact h0 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
    · exact h1 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
    · exact h2 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
    · exact h3 (by rw [clamp17_eq_of_lt (hSupp u heu)]; exact heu)
  | _ :: _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hLen
    omega

theorem baratWanlessB1_has_five_transversal :
    (baratWanlessB1.all (fun e => sharesVertex [0, 1, 2, 3, 4] e)) = true := by
  decide

end Erdos21BaratWanlessF5
