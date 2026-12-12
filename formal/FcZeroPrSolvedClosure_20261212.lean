/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Hajos' conjecture (1961) — disproved (Catlin 1979 counterexample family for all k >= 7)

Upstream target: `FormalConjectures/Wikipedia/HajosConjecture.lean`

## Explicit Scope & Verification Disclosure
- **Proved here (`0` sorry, `0` admit, `0` custom axiom, `0` native_decide, `0` ASCII-36):**
  1. `HajosConjecture.hajos_conjecture.variants.catlin` for every `k >= 7` via Catlin's balanced
     `C_5` blow-up graph `catlinGraph k` on `2 * k - 1` vertices (`chromaticNumber >= k` and
     `¬ ContainsSubdivision (completeGraph (Fin k)) (catlinGraph k)`).
  2. `HajosConjecture.hajos_conjecture` (universal disproof instantiated at `k = 7`).
- **Not proved here:** `hajos_conjecture.variants.le_four` (Dirac 1952 `k <= 4` positive case)
  and `hajos_conjecture.variants.five_six` (open research problem for `k in {5, 6}`).
- **Use of `decide`:** Restricted strictly to finite `Fin 5` / `Bool` tables (`c5Close_of_three`,
  `c5_not_sh2_of_start`, `c5_step_dichotomy`, `five_bool_adj`, `huniv5`) and finite base regimes
  `7 <= k <= 16` (`catlinSmallWitnessExists_false`) plus `k in {17, 18}` (`k_le_M_mul_sub_of_ge_17`);
  all `k >= 19` are proved symbolically via `c5_nonedge_lower_bound` and `k_le_M_mul_sub_of_ge_17`.
-/

open SimpleGraph

namespace HajosConjecture

variable {V W : Type*}

/-- A **subdivision model** of `H` in `G`: an injective map `f` of the vertices of `H` to
*branch vertices* of `G`, together with, for each edge `w w'` of `H`, a path in `G` from
`f w` to `f w'` whose internal vertices avoid all branch vertices and are disjoint from the
internal vertices of the paths of all other edges. -/
structure IsSubdivisionModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')) : Prop where
  injective : Function.Injective f
  isPath : ∀ w w' h, (P w w' h).IsPath
  internal_avoid : ∀ w w' h x, x ∈ (P w w' h).support.tail.dropLast → x ∉ Set.range f
  internal_disjoint : ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
    ∀ x, x ∈ (P w₁ w₁' h₁).support.tail.dropLast → x ∉ (P w₂ w₂' h₂).support.tail.dropLast

/-- `G` contains a **subdivision** of `H` (i.e. `H` is a topological minor of `G`). -/
def ContainsSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), IsSubdivisionModel H G f P

private lemma dite_pos_eq {α : Sort*} {P : Prop} [Decidable P] (h : P)
    (t : P → α) (e : ¬ P → α) : (if hp : P then t hp else e hp) = t h := by
  split
  · rfl
  · next hnp => exact (hnp h).elim

private def c5Cls {n : ℕ} (v : Fin n) : Fin 5 :=
  ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩

private def c5Close (a b : Fin 5) : Prop :=
  a = b ∨ (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val

private instance instDecidableC5Close (a b : Fin 5) : Decidable (c5Close a b) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private lemma c5Close_symm {a b : Fin 5} (h : c5Close a b) : c5Close b a := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private lemma c5Close_of_three (a b c : Fin 5) :
    c5Close a b ∨ c5Close a c ∨ c5Close b c := by
  revert a b c
  decide

/-- Catlin's balanced `C_5` blow-up graph on `2k - 1` vertices. -/
private def catlinGraph (k : ℕ) : SimpleGraph (Fin (2 * k - 1)) where
  Adj u v := u ≠ v ∧ c5Close (c5Cls u) (c5Cls v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, c5Close_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma catlinGraph_color_fiber_le_two {k m : ℕ}
    (C : (catlinGraph k).Coloring (Fin m)) (j : Fin m) :
    (Finset.univ.filter (fun v : Fin (2 * k - 1) => C v = j)).card ≤ 2 := by
  by_contra hgt
  have hlt : 2 < (Finset.univ.filter (fun v : Fin (2 * k - 1) => C v = j)).card := by omega
  rw [Finset.two_lt_card] at hlt
  rcases hlt with ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv hw
  rcases c5Close_of_three (c5Cls u) (c5Cls v) (c5Cls w) with h12 | h13 | h23
  · exact C.valid ⟨huv, h12⟩ (hu.trans hv.symm)
  · exact C.valid ⟨huw, h13⟩ (hu.trans hw.symm)
  · exact C.valid ⟨hvw, h23⟩ (hv.trans hw.symm)

private lemma catlinGraph_chromaticNumber_ge (k : ℕ) (hk : 1 ≤ k) :
    (k : ℕ∞) ≤ (catlinGraph k).chromaticNumber := by
  rw [le_chromaticNumber_iff_coloring]
  intro m C
  have hsum :
      (Finset.univ : Finset (Fin (2 * k - 1))).card =
        ∑ j : Fin m, (Finset.univ.filter (fun v : Fin (2 * k - 1) => C v = j)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (2 * k - 1))))
      (t := (Finset.univ : Finset (Fin m)))
      (f := C)
      (fun v _ => Finset.mem_univ (C v)))
  have hle :
      ∑ j : Fin m, (Finset.univ.filter (fun v : Fin (2 * k - 1) => C v = j)).card ≤
        ∑ _j : Fin m, 2 :=
    Finset.sum_le_sum (fun j _ => catlinGraph_color_fiber_le_two C j)
  rw [← hsum, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hle
  omega

private def sh1 (i : Fin 5) : Fin 5 := ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
private def sh2 (i : Fin 5) : Fin 5 := ⟨(i.val + 2) % 5, Nat.mod_lt _ (by decide)⟩
private def sh3 (i : Fin 5) : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by decide)⟩
private def sh4 (i : Fin 5) : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by decide)⟩

private lemma sh_identities (j : Fin 5) :
    sh1 (sh4 j) = j ∧ sh4 j ≠ j ∧ sh2 (sh4 j) ≠ j ∧
    sh4 (sh1 j) = j ∧ sh1 j ≠ j ∧ sh2 (sh1 j) ≠ j ∧
    sh3 (sh2 j) = j ∧ sh2 j ≠ j ∧ sh2 (sh2 j) ≠ j ∧
    sh4 j ≠ sh1 j ∧ sh4 j ≠ sh2 j ∧ sh1 j ≠ sh2 j := by
  revert j
  decide

private lemma c5_not_sh2_of_start (i a : Fin 5) (ha : a = i ∨ a = sh4 i) : a ≠ sh2 i := by
  revert i a
  decide

private lemma c5_step_dichotomy (i a b : Fin 5)
    (ha : a = i ∨ a = sh4 i) (hb : b ≠ sh1 i) (hcl : c5Close a b) :
    (b = i ∨ b = sh4 i) ∨ (a = sh4 i ∧ b = sh3 i) := by
  revert i a b
  decide

private lemma walk_mem_dropLast_of_ne_end {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hz : z ∈ p.support) (hzv : z ≠ v) :
    z ∈ p.support.dropLast := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hzv hz).elim
  | @cons a b c h q ih =>
    rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hmem hzv)

private lemma walk_mem_internal_of_ne_endpoints {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    z ∈ p.support.tail.dropLast := by
  cases p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hzu hz).elim
  | cons h q =>
    simp only [Walk.support_cons, List.tail_cons]
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · exact (hzu rfl).elim
    · exact walk_mem_dropLast_of_ne_end q hmem hzv

private lemma catlin_walk_far_both {k : ℕ} {i : Fin 5} {u v : Fin (2 * k - 1)}
    (p : (catlinGraph k).Walk u v)
    (hu : c5Cls u = i ∨ c5Cls u = sh4 i)
    (hv : c5Cls v = sh2 i)
    (hno : ∀ z ∈ p.support, c5Cls z ≠ sh1 i) :
    (∃ z ∈ p.support, c5Cls z = sh4 i) ∧ (∃ z ∈ p.support, c5Cls z = sh3 i) := by
  induction p with
  | nil =>
    exact (c5_not_sh2_of_start i _ hu hv).elim
  | @cons a b c hadj q ih =>
    have hnob : c5Cls b ≠ sh1 i := hno b (Walk.support_cons _ _ ▸ List.mem_cons_of_mem a (Walk.start_mem_support q))
    rcases c5_step_dichotomy i (c5Cls a) (c5Cls b) hu hnob hadj.2 with hb_next | ⟨ha4, hb3⟩
    · have hsub : ∀ z ∈ q.support, c5Cls z ≠ sh1 i := fun z hz =>
        hno z (Walk.support_cons _ _ ▸ List.mem_cons_of_mem a hz)
      rcases ih hb_next hv hsub with ⟨⟨z1, hz1, hc1⟩, ⟨z2, hz2, hc2⟩⟩
      exact ⟨⟨z1, Walk.support_cons _ _ ▸ List.mem_cons_of_mem a hz1, hc1⟩,
             ⟨z2, Walk.support_cons _ _ ▸ List.mem_cons_of_mem a hz2, hc2⟩⟩
    · exact ⟨⟨a, Walk.start_mem_support _, ha4⟩,
             ⟨b, Walk.support_cons _ _ ▸ List.mem_cons_of_mem a (Walk.start_mem_support q), hb3⟩⟩

private lemma sym2_disjoint_across_sh2 {k : ℕ} {f : Fin k → Fin (2 * k - 1)}
    {i₁ i₂ : Fin 5} {p₁ p₂ : Fin k × Fin k}
    (h₁ : c5Cls (f p₁.1) = i₁ ∧ c5Cls (f p₁.2) = sh2 i₁)
    (h₂ : c5Cls (f p₂.1) = i₂ ∧ c5Cls (f p₂.2) = sh2 i₂)
    (heq : s(p₁.1, p₁.2) = s(p₂.1, p₂.2)) : i₁ = i₂ ∧ p₁ = p₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
  · have hi : i₁ = i₂ := by rw [← h₁.1, ← h₂.1, hw1]
    exact ⟨hi, Prod.ext hw1 hw2⟩
  · exfalso
    have hA : i₁ = sh2 i₂ := by rw [← h₁.1, hw1, h₂.2]
    have hB : sh2 i₁ = i₂ := by rw [← h₁.2, hw2, h₂.1]
    have hbad : ∀ a b : Fin 5, a = sh2 b → sh2 a = b → False := by decide
    exact hbad i₁ i₂ hA hB

private def sFn (k i : ℕ) : ℕ := ((2 * k - 1) + 4 - i) / 5

private lemma card_sCls_le_M (k : ℕ) (hk : 1 ≤ k) (i : Fin 5) :
    (Finset.univ.filter (fun v : Fin (2 * k - 1) => c5Cls v = i)).card ≤ (2 * k + 3) / 5 := by
  let S := Finset.univ.filter (fun v : Fin (2 * k - 1) => c5Cls v = i)
  let M := (2 * k + 3) / 5
  have hmap : ∀ v ∈ S, v.val / 5 ∈ Finset.range M := by
    intro v _
    rw [Finset.mem_range]
    have hv := v.isLt
    omega
  have hinj : Set.InjOn (fun v : Fin (2 * k - 1) => v.val / 5) (S : Set (Fin (2 * k - 1))) := by
    intro u hu v hv huv
    have hu_mem : u ∈ S := hu
    have hv_mem : v ∈ S := hv
    have hu_cls : c5Cls u = i := (Finset.mem_filter.mp hu_mem).2
    have hv_cls : c5Cls v = i := (Finset.mem_filter.mp hv_mem).2
    have hmod : u.val % 5 = v.val % 5 := by
      have hu' : (c5Cls u).val = i.val := congrArg Fin.val hu_cls
      have hv' : (c5Cls v).val = i.val := congrArg Fin.val hv_cls
      dsimp [c5Cls] at hu' hv'
      omega
    have hdiv : u.val / 5 = v.val / 5 := huv
    have hud := Nat.div_add_mod u.val 5
    have hvd := Nat.div_add_mod v.val 5
    rw [hdiv, hmod] at hud
    exact Fin.ext (hud.symm.trans hvd)
  calc S.card ≤ (Finset.range M).card := Finset.card_le_card_of_injOn (fun v => v.val / 5) hmap hinj
    _ = M := Finset.card_range M

private lemma card_sCls_eq_small (k : ℕ) (hk7 : 7 ≤ k) (_hk16 : k ≤ 16) (i : Fin 5) :
    (Finset.univ.filter (fun v : Fin (2 * k - 1) => c5Cls v = i)).card = sFn k i.val := by
  let S := Finset.univ.filter (fun v : Fin (2 * k - 1) => c5Cls v = i)
  have hi_lt : i.val < 5 := i.isLt
  apply Nat.le_antisymm
  · have hmap : ∀ v ∈ S, v.val / 5 ∈ Finset.range (sFn k i.val) := by
      intro v hv
      rw [Finset.mem_range]
      have hv_lt := v.isLt
      have hv_cls : (c5Cls v).val = i.val := congrArg Fin.val (Finset.mem_filter.mp hv).2
      dsimp [c5Cls, sFn] at hv_cls ⊢
      omega
    have hinj : Set.InjOn (fun v : Fin (2 * k - 1) => v.val / 5) (S : Set (Fin (2 * k - 1))) := by
      intro u hu v hv huv
      have hu_mem : u ∈ S := hu
      have hv_mem : v ∈ S := hv
      have hu_cls : (c5Cls u).val = i.val := congrArg Fin.val (Finset.mem_filter.mp hu_mem).2
      have hv_cls : (c5Cls v).val = i.val := congrArg Fin.val (Finset.mem_filter.mp hv_mem).2
      dsimp [c5Cls] at hu_cls hv_cls
      have hmod : u.val % 5 = v.val % 5 := by omega
      have hdiv : u.val / 5 = v.val / 5 := huv
      have hud := Nat.div_add_mod u.val 5
      have hvd := Nat.div_add_mod v.val 5
      rw [hdiv, hmod] at hud
      exact Fin.ext (hud.symm.trans hvd)
    calc S.card ≤ (Finset.range (sFn k i.val)).card :=
          Finset.card_le_card_of_injOn (fun v => v.val / 5) hmap hinj
      _ = sFn k i.val := Finset.card_range _
  · let U := (Finset.univ : Finset (Fin (sFn k i.val)))
    let g (m : Fin (sFn k i.val)) : Fin (2 * k - 1) :=
      ⟨5 * m.val + i.val, by
        have hm := m.isLt
        dsimp [sFn] at hm
        omega⟩
    have hmap : ∀ m ∈ U, g m ∈ S := by
      intro m _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change (5 * m.val + i.val) % 5 = i.val
      omega
    have hinj : Set.InjOn g (U : Set (Fin (sFn k i.val))) := by
      intro m1 _ m2 _ heq
      have hval : 5 * m1.val + i.val = 5 * m2.val + i.val := congrArg Fin.val heq
      exact Fin.ext (by omega)
    have hU : sFn k i.val = U.card := by simp [U]
    rw [hU]
    exact Finset.card_le_card_of_injOn g hmap hinj

private def catlinSmallWitnessExists (k : ℕ) : Bool :=
  let s0 := sFn k 0
  let s1 := sFn k 1
  let s2 := sFn k 2
  let s3 := sFn k 3
  let s4 := sFn k 4
  (List.range (s0 + 1)).any fun c0 =>
  (List.range (min s1 (k - c0) + 1)).any fun c1 =>
  (List.range (min s2 (k - c0 - c1) + 1)).any fun c2 =>
  (List.range (min s3 (k - c0 - c1 - c2) + 1)).any fun c3 =>
    let s0123 := c0 + c1 + c2 + c3
    let c4 := k - s0123
    Nat.ble c4 s4 &&
      let r0 := s0 - c0
      let r1 := s1 - c1
      let r2 := s2 - c2
      let r3 := s3 - c3
      let r4 := s4 - c4
      let e0 := c0 * c2
      let e1 := c1 * c3
      let e2 := c2 * c4
      let e3 := c3 * c0
      let e4 := c4 * c1
      let l0 := e0 - r1
      let l1 := e1 - r2
      let l2 := e2 - r3
      let l3 := e3 - r4
      let l4 := e4 - r0
      Nat.ble ((e0 + e1 + e2 + e3 + e4) + (l0 + l1 + l2 + l3 + l4)) (k - 1) &&
        Nat.ble (l1 + l2) r0 && Nat.ble (l2 + l3) r1 && Nat.ble (l3 + l4) r2 &&
        Nat.ble (l4 + l0) r3 && Nat.ble (l0 + l1) r4

private lemma catlinSmallWitnessExists_false (k : ℕ) (hk7 : 7 ≤ k) (hk16 : k ≤ 16) :
    catlinSmallWitnessExists k = false := by
  rcases (by omega : k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
      k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma rot_quad_lower_bound {M a b c : ℕ} (d e : ℕ)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M)
    (hab : M ≤ a + b) (hbc : M ≤ b + c) :
    M * (a + b + c + d + e) ≤ 2 * (M * M) + (a * c + c * e + e * b + b * d + d * a) := by
  let u := M - a
  let v := M - c
  have hu : a + u = M := Nat.add_sub_of_le ha
  have hv : c + v = M := Nat.add_sub_of_le hc
  have h1 : M * a + M * c ≤ M * M + a * c := by
    have hid : (c + v) * a + (a + u) * c + u * v = (a + u) * (c + v) + a * c := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm v a]
      omega
    rw [hu, hv] at hid
    rw [← hid]
    exact Nat.le_add_right _ _
  have h2 : M * b ≤ M * M := Nat.mul_le_mul_left M hb
  have h3 : M * e ≤ c * e + e * b := by
    have h := Nat.mul_le_mul_right e hbc
    rw [Nat.add_mul, Nat.mul_comm b e, Nat.add_comm (e * b) (c * e)] at h
    exact h
  have h4 : M * d ≤ b * d + d * a := by
    have h := Nat.mul_le_mul_right d hab
    rw [Nat.add_mul, Nat.mul_comm a d, Nat.add_comm (d * a) (b * d)] at h
    exact h
  have hexp : M * (a + b + c + d + e) =
      (M * a + M * c) + M * b + M * e + M * d := by
    simp only [Nat.mul_add]
    omega
  have hrhs : 2 * (M * M) + (a * c + c * e + e * b + b * d + d * a) =
      (M * M + a * c) + M * M + (c * e + e * b) + (b * d + d * a) := by
    rw [Nat.two_mul]
    omega
  rw [hexp, hrhs]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4

private lemma rot_quad_lower_bound_blue {M a b c d e : ℕ}
    (hd : d ≤ M) (he : e ≤ M)
    (hab : a + b ≤ M) (hbc : b + c ≤ M) :
    M * (a + b + c + d + e) ≤ 2 * (M * M) + (a * c + c * e + e * b + b * d + d * a) := by
  let u := M - (a + b)
  let v := M - (b + c)
  let w := M - d
  let z := M - e
  have hu : a + b + u = M := Nat.add_sub_of_le hab
  have hv : b + c + v = M := Nat.add_sub_of_le hbc
  have hw : d + w = M := Nat.add_sub_of_le hd
  have hz : e + z = M := Nat.add_sub_of_le he
  have hid1 : M * M + (d * a + b * d) = M * d + M * a + M * b + u * w := by
    calc M * M + (d * a + b * d)
        = M * (d + w) + (d * a + b * d) := by rw [hw]
      _ = M * d + (a + b + u) * w + (d * a + b * d) := by rw [Nat.mul_add, ← hu]
      _ = M * d + a * (d + w) + b * (d + w) + u * w := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]
          omega
      _ = M * d + M * a + M * b + u * w := by rw [hw, Nat.mul_comm a M, Nat.mul_comm b M]
  have hid2 : M * M + (e * b + c * e) = M * e + M * b + M * c + v * z := by
    calc M * M + (e * b + c * e)
        = M * (e + z) + (e * b + c * e) := by rw [hz]
      _ = M * e + (b + c + v) * z + (e * b + c * e) := by rw [Nat.mul_add, ← hv]
      _ = M * e + b * (e + z) + c * (e + z) + v * z := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm e b]
          omega
      _ = M * e + M * b + M * c + v * z := by rw [hz, Nat.mul_comm b M, Nat.mul_comm c M]
  have hfull : 2 * (M * M) + (a * c + c * e + e * b + b * d + d * a) =
      M * (a + b + c + d + e) + (M * b + u * w + v * z + a * c) := by
    calc 2 * (M * M) + (a * c + c * e + e * b + b * d + d * a)
        = (M * M + (d * a + b * d)) + (M * M + (e * b + c * e)) + a * c := by
            rw [Nat.two_mul]; omega
      _ = (M * d + M * a + M * b + u * w) + (M * e + M * b + M * c + v * z) + a * c := by
            rw [hid1, hid2]
      _ = M * (a + b + c + d + e) + (M * b + u * w + v * z + a * c) := by
            simp only [Nat.mul_add]; omega
  rw [hfull]
  exact Nat.le_add_right _ _

private lemma five_bool_adj (b0 b1 b2 b3 b4 : Bool) :
    (b0 = true ∧ b1 = true) ∨ (b1 = true ∧ b2 = true) ∨
    (b2 = true ∧ b3 = true) ∨ (b3 = true ∧ b4 = true) ∨
    (b4 = true ∧ b0 = true) ∨
    (b0 = false ∧ b1 = false) ∨ (b1 = false ∧ b2 = false) ∨
    (b2 = false ∧ b3 = false) ∨ (b3 = false ∧ b4 = false) ∨
    (b4 = false ∧ b0 = false) := by
  revert b0 b1 b2 b3 b4
  decide

private lemma le_of_ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.ble_eq.mp h

private lemma le_of_ble_false {a b : ℕ} (h : Nat.ble a b = false) : b ≤ a := by
  have hnot : ¬ (a ≤ b) := fun hle => by
    rw [Nat.ble_eq.mpr hle] at h
    exact Bool.noConfusion h
  omega

private lemma c5_nonedge_lower_bound {M k c0 c1 c2 c3 c4 : ℕ}
    (h0 : c0 ≤ M) (h1 : c1 ≤ M) (h2 : c2 ≤ M) (h3 : c3 ≤ M) (h4 : c4 ≤ M)
    (hsum : c0 + c1 + c2 + c3 + c4 = k) (hk2 : 2 * M ≤ k) :
    M * (k - 2 * M) ≤ c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by
  have hmul : M * (k - 2 * M) + 2 * (M * M) = M * k := by
    have h2m : 2 * (M * M) = M * (2 * M) := by
      calc 2 * (M * M) = M * M + M * M := Nat.two_mul (M * M)
        _ = M * (M + M) := (Nat.mul_add M M M).symm
        _ = M * (2 * M) := by rw [← Nat.two_mul M]
    calc M * (k - 2 * M) + 2 * (M * M)
        = M * (k - 2 * M) + M * (2 * M) := by rw [h2m]
      _ = M * (k - 2 * M + 2 * M) := (Nat.mul_add M (k - 2 * M) (2 * M)).symm
      _ = M * k := by rw [Nat.sub_add_cancel hk2]
  have hfinish : ∀ {E : ℕ}, M * k ≤ 2 * (M * M) + E → M * (k - 2 * M) ≤ E := by
    intro E hle
    rw [← hmul, Nat.add_comm (M * (k - 2 * M)) (2 * (M * M))] at hle
    exact Nat.le_of_add_le_add_left hle
  rcases five_bool_adj (Nat.ble M (c0 + c1)) (Nat.ble M (c1 + c2))
      (Nat.ble M (c2 + c3)) (Nat.ble M (c3 + c4)) (Nat.ble M (c4 + c0)) with
    ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
    ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hq := rot_quad_lower_bound c3 c4 h0 h1 h2 (le_of_ble_true ha) (le_of_ble_true hb)
    rw [hsum] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound c4 c0 h1 h2 h3 (le_of_ble_true ha) (le_of_ble_true hb)
    have hs' : c1 + c2 + c3 + c4 + c0 = k := by omega
    have he' : c1 * c3 + c3 * c0 + c0 * c2 + c2 * c4 + c4 * c1 =
        c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by omega
    rw [hs', he'] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound c0 c1 h2 h3 h4 (le_of_ble_true ha) (le_of_ble_true hb)
    have hs' : c2 + c3 + c4 + c0 + c1 = k := by omega
    have he' : c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 + c0 * c2 =
        c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by omega
    rw [hs', he'] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound c1 c2 h3 h4 h0 (le_of_ble_true ha) (le_of_ble_true hb)
    have hs' : c3 + c4 + c0 + c1 + c2 = k := by omega
    have he' : c3 * c0 + c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 =
        c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by omega
    rw [hs', he'] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound c2 c3 h4 h0 h1 (le_of_ble_true ha) (le_of_ble_true hb)
    have hs' : c4 + c0 + c1 + c2 + c3 = k := by omega
    have he' : c4 * c1 + c1 * c3 + c3 * c0 + c0 * c2 + c2 * c4 =
        c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by omega
    rw [hs', he'] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound_blue h3 h4 (le_of_ble_false ha) (le_of_ble_false hb)
    rw [hsum] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound_blue h4 h0 (le_of_ble_false ha) (le_of_ble_false hb)
    have hs' : c1 + c2 + c3 + c4 + c0 = k := by omega
    have he' : c1 * c3 + c3 * c0 + c0 * c2 + c2 * c4 + c4 * c1 =
        c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by omega
    rw [hs', he'] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound_blue h0 h1 (le_of_ble_false ha) (le_of_ble_false hb)
    have hs' : c2 + c3 + c4 + c0 + c1 = k := by omega
    have he' : c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 + c0 * c2 =
        c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by omega
    rw [hs', he'] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound_blue h1 h2 (le_of_ble_false ha) (le_of_ble_false hb)
    have hs' : c3 + c4 + c0 + c1 + c2 = k := by omega
    have he' : c3 * c0 + c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 =
        c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by omega
    rw [hs', he'] at hq; exact hfinish hq
  · have hq := rot_quad_lower_bound_blue h2 h3 (le_of_ble_false ha) (le_of_ble_false hb)
    have hs' : c4 + c0 + c1 + c2 + c3 = k := by omega
    have he' : c4 * c1 + c1 * c3 + c3 * c0 + c0 * c2 + c2 * c4 =
        c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 := by omega
    rw [hs', he'] at hq; exact hfinish hq

private lemma k_le_M_mul_sub_of_ge_17 {k : ℕ} (hk : 17 ≤ k) :
    k ≤ ((2 * k + 3) / 5) * (k - 2 * ((2 * k + 3) / 5)) := by
  rcases (by omega : k = 17 ∨ k = 18 ∨ 19 ≤ k) with rfl | rfl | hk19
  · decide
  · decide
  · let M := (2 * k + 3) / 5
    have h5M : 2 * k - 1 ≤ 5 * M := by dsimp [M]; omega
    have h5D : k - 6 ≤ 5 * (k - 2 * M) := by dsimp [M]; omega
    have hprod : (2 * k - 1) * (k - 6) ≤ (5 * M) * (5 * (k - 2 * M)) :=
      Nat.mul_le_mul h5M h5D
    have h25 : (5 * M) * (5 * (k - 2 * M)) = 25 * (M * (k - 2 * M)) := by
      calc (5 * M) * (5 * (k - 2 * M)) = 5 * (M * (5 * (k - 2 * M))) := Nat.mul_assoc 5 M _
        _ = 5 * (5 * (M * (k - 2 * M))) := by rw [Nat.mul_left_comm M 5 _]
        _ = 25 * (M * (k - 2 * M)) := (Nat.mul_assoc 5 5 _).symm
    have h37 : 37 ≤ 2 * k - 1 := by omega
    have hmul37 : 37 * (k - 6) ≤ (2 * k - 1) * (k - 6) := Nat.mul_le_mul_right (k - 6) h37
    have hlin : 25 * k ≤ 37 * (k - 6) := by omega
    have h25_le : 25 * k ≤ 25 * (M * (k - 2 * M)) := by
      rw [← h25]
      exact le_trans hlin (le_trans hmul37 hprod)
    exact Nat.le_of_mul_le_mul_left h25_le (by decide : 0 < 25)

private lemma sub_le_of_add_eq_of_le {x y e r : ℕ} (he : x + y = e) (hx : x ≤ r) :
    e - r ≤ y := by omega

private lemma pair_le_of_triple_le {a b c r : ℕ} (h : a + b + c ≤ r) :
    a ≤ r ∧ b + c ≤ r := by omega

private lemma catlin_pure_nat_contradiction
    (k c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 r0 r1 r2 r3 r4 x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 : ℕ)
    (hk : 7 ≤ k)
    (hc_tot : c0 + c1 + c2 + c3 + c4 = k)
    (hs_tot : s0 + s1 + s2 + s3 + s4 = 2 * k - 1)
    (hr0 : c0 ≤ s0 ∧ r0 = s0 - c0)
    (hr1 : c1 ≤ s1 ∧ r1 = s1 - c1)
    (hr2 : c2 ≤ s2 ∧ r2 = s2 - c2)
    (hr3 : c3 ≤ s3 ∧ r3 = s3 - c3)
    (hr4 : c4 ≤ s4 ∧ r4 = s4 - c4)
    (he0 : x0 + y0 = c0 * c2)
    (he1 : x1 + y1 = c1 * c3)
    (he2 : x2 + y2 = c2 * c4)
    (he3 : x3 + y3 = c3 * c0)
    (he4 : x4 + y4 = c4 * c1)
    (hb0 : x4 + y1 + y2 ≤ r0)
    (hb1 : x0 + y2 + y3 ≤ r1)
    (hb2 : x1 + y3 + y4 ≤ r2)
    (hb3 : x2 + y4 + y0 ≤ r3)
    (hb4 : x3 + y0 + y1 ≤ r4)
    (hsmall_s : k ≤ 16 → s0 = sFn k 0 ∧ s1 = sFn k 1 ∧ s2 = sFn k 2 ∧ s3 = sFn k 3 ∧ s4 = sFn k 4)
    (hlarge_s : 17 ≤ k → s0 ≤ (2 * k + 3) / 5 ∧ s1 ≤ (2 * k + 3) / 5 ∧ s2 ≤ (2 * k + 3) / 5 ∧
      s3 ≤ (2 * k + 3) / 5 ∧ s4 ≤ (2 * k + 3) / 5) : False := by
  have hr_tot : r0 + r1 + r2 + r3 + r4 = k - 1 := by omega
  have hxy_budget : (c0 * c2 + c1 * c3 + c2 * c4 + c3 * c0 + c4 * c1) +
      (y0 + y1 + y2 + y3 + y4) ≤ k - 1 := by
    have hadd : (x4 + y1 + y2) + (x0 + y2 + y3) + (x1 + y3 + y4) + (x2 + y4 + y0) + (x3 + y0 + y1) ≤
        r0 + r1 + r2 + r3 + r4 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb0 hb1) hb2) hb3) hb4
    have hlhs : (x4 + y1 + y2) + (x0 + y2 + y3) + (x1 + y3 + y4) + (x2 + y4 + y0) + (x3 + y0 + y1) =
        ((x0 + y0) + (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4)) + (y0 + y1 + y2 + y3 + y4) := by
      omega
    rw [hlhs, he0, he1, he2, he3, he4, hr_tot] at hadd
    exact hadd
  by_cases hk16 : k ≤ 16
  · rcases hsmall_s hk16 with ⟨hs0_eq, hs1_eq, hs2_eq, hs3_eq, hs4_eq⟩
    have hl0 : c0 * c2 - r1 ≤ y0 := sub_le_of_add_eq_of_le he0 (pair_le_of_triple_le hb1).1
    have hl1 : c1 * c3 - r2 ≤ y1 := sub_le_of_add_eq_of_le he1 (pair_le_of_triple_le hb2).1
    have hl2 : c2 * c4 - r3 ≤ y2 := sub_le_of_add_eq_of_le he2 (pair_le_of_triple_le hb3).1
    have hl3 : c3 * c0 - r4 ≤ y3 := sub_le_of_add_eq_of_le he3 (pair_le_of_triple_le hb4).1
    have hl4 : c4 * c1 - r0 ≤ y4 := sub_le_of_add_eq_of_le he4 (pair_le_of_triple_le hb0).1
    have hc1_sub : c1 ≤ k - c0 := by omega
    have hc2_sub : c2 ≤ k - c0 - c1 := by omega
    have hc3_sub : c3 ≤ k - c0 - c1 - c2 := by omega
    have hc4_eq : k - (c0 + c1 + c2 + c3) = c4 := by omega
    have hr0_eq : sFn k 0 - c0 = r0 := by rw [← hs0_eq, ← hr0.2]
    have hr1_eq : sFn k 1 - c1 = r1 := by rw [← hs1_eq, ← hr1.2]
    have hr2_eq : sFn k 2 - c2 = r2 := by rw [← hs2_eq, ← hr2.2]
    have hr3_eq : sFn k 3 - c3 = r3 := by rw [← hs3_eq, ← hr3.2]
    have hr4_eq : sFn k 4 - c4 = r4 := by rw [← hs4_eq, ← hr4.2]
    have htrue : catlinSmallWitnessExists k = true := by
      unfold catlinSmallWitnessExists
      dsimp only
      rw [List.any_eq_true]; refine ⟨c0, List.mem_range.mpr (Nat.lt_succ_of_le (hs0_eq ▸ hr0.1)), ?_⟩
      rw [List.any_eq_true]; refine ⟨c1, List.mem_range.mpr (Nat.lt_succ_of_le (le_min (hs1_eq ▸ hr1.1) hc1_sub)), ?_⟩
      rw [List.any_eq_true]; refine ⟨c2, List.mem_range.mpr (Nat.lt_succ_of_le (le_min (hs2_eq ▸ hr2.1) hc2_sub)), ?_⟩
      rw [List.any_eq_true]; refine ⟨c3, List.mem_range.mpr (Nat.lt_succ_of_le (le_min (hs3_eq ▸ hr3.1) hc3_sub)), ?_⟩
      simp only [hc4_eq, hr0_eq, hr1_eq, hr2_eq, hr3_eq, hr4_eq, Bool.and_eq_true, Nat.ble_eq]
      refine ⟨hs4_eq ▸ hr4.1, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · exact le_trans
          (Nat.add_le_add_left
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hl0 hl1) hl2) hl3) hl4) _)
          hxy_budget
      · exact le_trans (Nat.add_le_add hl1 hl2) (pair_le_of_triple_le hb0).2
      · exact le_trans (Nat.add_le_add hl2 hl3) (pair_le_of_triple_le hb1).2
      · exact le_trans (Nat.add_le_add hl3 hl4) (pair_le_of_triple_le hb2).2
      · exact le_trans (Nat.add_le_add hl4 hl0) (pair_le_of_triple_le hb3).2
      · exact le_trans (Nat.add_le_add hl0 hl1) (pair_le_of_triple_le hb4).2
    have hfalse := catlinSmallWitnessExists_false k hk hk16
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · have hk17 : 17 ≤ k := by omega
    rcases hlarge_s hk17 with ⟨hs0M, hs1M, hs2M, hs3M, hs4M⟩
    let M := (2 * k + 3) / 5
    have hm0 : c0 ≤ M := le_trans hr0.1 hs0M
    have hm1 : c1 ≤ M := le_trans hr1.1 hs1M
    have hm2 : c2 ≤ M := le_trans hr2.1 hs2M
    have hm3 : c3 ≤ M := le_trans hr3.1 hs3M
    have hm4 : c4 ≤ M := le_trans hr4.1 hs4M
    have hk2M : 2 * M ≤ k := by dsimp [M]; omega
    have hquad := c5_nonedge_lower_bound hm0 hm1 hm2 hm3 hm4 hc_tot hk2M
    have hklb : k ≤ M * (k - 2 * M) := k_le_M_mul_sub_of_ge_17 hk17
    have hcomm : c0 * c2 + c2 * c4 + c4 * c1 + c1 * c3 + c3 * c0 =
        c0 * c2 + c1 * c3 + c2 * c4 + c3 * c0 + c4 * c1 := by omega
    rw [hcomm] at hquad
    have hk_le_sub : k ≤ k - 1 :=
      le_trans hklb (le_trans hquad (le_trans (Nat.le_add_right _ _) hxy_budget))
    exact absurd hk_le_sub (by omega)

private lemma catlinGraph_not_containsSubdivision (k : ℕ) (hk : 7 ≤ k) :
    ¬ ContainsSubdivision (completeGraph (Fin k)) (catlinGraph k) := by
  rintro ⟨f, P, hmod⟩
  classical
  let SCls (i : Fin 5) : Finset (Fin (2 * k - 1)) :=
    Finset.univ.filter (fun v => c5Cls v = i)
  let WCls (i : Fin 5) : Finset (Fin k) :=
    Finset.univ.filter (fun w => c5Cls (f w) = i)
  let B : Finset (Fin (2 * k - 1)) := Finset.univ.image f
  let RCls (i : Fin 5) : Finset (Fin (2 * k - 1)) :=
    (SCls i) \ B
  let Pairs (i : Fin 5) : Finset (Fin k × Fin k) :=
    WCls i ×ˢ WCls (sh2 i)
  have hpair_adj : ∀ {i : Fin 5} {p : Fin k × Fin k}, p ∈ Pairs i →
      (completeGraph (Fin k)).Adj p.1 p.2 := by
    intro i p hp
    simp only [Pairs, WCls, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    change p.1 ≠ p.2
    intro heq
    rw [heq, hp.2] at hp
    have hne : ∀ a : Fin 5, sh2 a ≠ a := by decide
    exact hne i hp.1
  let PairsMid (i : Fin 5) : Finset (Fin k × Fin k) :=
    (Pairs i).filter (fun p =>
      if h : p ∈ Pairs i then
        ∃ z ∈ (P p.1 p.2 (hpair_adj h)).support, c5Cls z = sh1 i
      else False)
  let PairsFar (i : Fin 5) : Finset (Fin k × Fin k) :=
    (Pairs i) \ (PairsMid i)
  have hxy_sum : ∀ i : Fin 5,
      (PairsMid i).card + (PairsFar i).card = (WCls i).card * (WCls (sh2 i)).card := by
    intro i
    have hsub : PairsMid i ⊆ Pairs i := Finset.filter_subset _ _
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub, Finset.card_product]
  have hc_le_s : ∀ i : Fin 5, (WCls i).card ≤ (SCls i).card ∧
      (RCls i).card = (SCls i).card - (WCls i).card := by
    intro i
    have himg : (WCls i).image f = (SCls i) ∩ B := by
      ext v
      simp only [WCls, SCls, B, Finset.mem_image, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨hw, w, rfl⟩
      · rintro ⟨hv, w, rfl⟩; exact ⟨w, hv, rfl⟩
    have hcard_img : ((WCls i).image f).card = (WCls i).card :=
      Finset.card_image_of_injective _ hmod.injective
    have hsub : (SCls i) ∩ B ⊆ SCls i := Finset.inter_subset_left
    have hsdiff : RCls i = (SCls i) \ ((SCls i) ∩ B) := by
      ext v; simp only [RCls, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hadd_rw : (RCls i).card + (WCls i).card = (SCls i).card := by
      calc (RCls i).card + (WCls i).card
          = ((SCls i) \ ((SCls i) ∩ B)).card + ((WCls i).image f).card := by rw [hsdiff, hcard_img]
        _ = ((SCls i) \ ((SCls i) ∩ B)).card + ((SCls i) ∩ B).card := by rw [himg]
        _ = (SCls i).card := Finset.card_sdiff_add_card_eq_card hsub
    exact ⟨by omega, by omega⟩
  have hc_sum : ∑ i : Fin 5, (WCls i).card = k := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin k)))
      (t := (Finset.univ : Finset (Fin 5)))
      (f := fun w => c5Cls (f w))
      (fun w _ => Finset.mem_univ _)
    simpa [WCls] using h.symm
  have hs_sum : ∑ i : Fin 5, (SCls i).card = 2 * k - 1 := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin (2 * k - 1))))
      (t := (Finset.univ : Finset (Fin 5)))
      (f := c5Cls)
      (fun v _ => Finset.mem_univ _)
    simpa [SCls] using h.symm
  have hbudget : ∀ j : Fin 5,
      (PairsMid (sh4 j)).card + (PairsFar (sh1 j)).card + (PairsFar (sh2 j)).card ≤
        (RCls j).card := by
    intro j
    let tag0 : Fin 3 := ⟨0, by decide⟩
    let tag1 : Fin 3 := ⟨1, by decide⟩
    let tag2 : Fin 3 := ⟨2, by decide⟩
    let U0 : Finset (Fin 3 × (Fin k × Fin k)) := (PairsMid (sh4 j)).image (fun p => (tag0, p))
    let U1 : Finset (Fin 3 × (Fin k × Fin k)) := (PairsFar (sh1 j)).image (fun p => (tag1, p))
    let U2 : Finset (Fin 3 × (Fin k × Fin k)) := (PairsFar (sh2 j)).image (fun p => (tag2, p))
    have hd01 : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]; rintro _ ha hb
      rcases Finset.mem_image.mp ha with ⟨_, _, h1⟩
      rcases Finset.mem_image.mp hb with ⟨_, _, h2⟩
      have : tag0 = tag1 := (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      exact absurd (congrArg Fin.val this) (by decide)
    have hd012 : Disjoint (U0 ∪ U1) U2 := by
      rw [Finset.disjoint_left]; rintro _ ha hb
      rcases Finset.mem_image.mp hb with ⟨_, _, h2⟩
      rcases Finset.mem_union.mp ha with ha0 | ha1
      · rcases Finset.mem_image.mp ha0 with ⟨_, _, h0⟩
        have : tag0 = tag2 := (Prod.mk.inj h0).1.trans (Prod.mk.inj h2).1.symm
        exact absurd (congrArg Fin.val this) (by decide)
      · rcases Finset.mem_image.mp ha1 with ⟨_, _, h1⟩
        have : tag1 = tag2 := (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
        exact absurd (congrArg Fin.val this) (by decide)
    let U := (U0 ∪ U1) ∪ U2
    have hU_card : U.card =
        (PairsMid (sh4 j)).card + (PairsFar (sh1 j)).card + (PairsFar (sh2 j)).card := by
      dsimp [U]
      rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hex : ∀ t ∈ U, ∃ i_t : Fin 5,
        ((t.1 = tag0 ∧ i_t = sh4 j) ∨ (t.1 = tag1 ∧ i_t = sh1 j) ∨ (t.1 = tag2 ∧ i_t = sh2 j)) ∧
        ∃ hp : t.2 ∈ Pairs i_t,
          ∃ z ∈ (P t.2.1 t.2.2 (hpair_adj hp)).support.tail.dropLast, z ∈ RCls j := by
      intro t ht
      have hmk_internal : ∀ (i_t : Fin 5) (hp : t.2 ∈ Pairs i_t)
          (hne1 : i_t ≠ j) (hne2 : sh2 i_t ≠ j)
          (z : Fin (2 * k - 1)) (hz : z ∈ (P t.2.1 t.2.2 (hpair_adj hp)).support)
          (hcz : c5Cls z = j),
          z ∈ (P t.2.1 t.2.2 (hpair_adj hp)).support.tail.dropLast ∧ z ∈ RCls j := by
        intro i_t hp hne1 hne2 z hz hcz
        have hp' := hp
        simp only [Pairs, WCls, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp'
        have hzu : z ≠ f t.2.1 := fun h => hne1 (by rw [← hp'.1, ← h, hcz])
        have hzv : z ≠ f t.2.2 := fun h => hne2 (by rw [← hp'.2, ← h, hcz])
        have hint := walk_mem_internal_of_ne_endpoints _ hz hzu hzv
        have havoid := hmod.internal_avoid t.2.1 t.2.2 (hpair_adj hp) z hint
        have hnotB : z ∉ B := by
          simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
          exact havoid
        exact ⟨hint, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz⟩, hnotB⟩⟩
      rcases Finset.mem_union.mp ht with ht01 | ht2
      · rcases Finset.mem_union.mp ht01 with ht0 | ht1
        · rcases Finset.mem_image.mp ht0 with ⟨p, hpM, rfl⟩
          have hp : p ∈ Pairs (sh4 j) := (Finset.mem_filter.mp hpM).1
          have hcond := (Finset.mem_filter.mp hpM).2
          rw [dite_pos_eq hp] at hcond
          rcases hcond with ⟨z, hz, hcz⟩
          have hsh : sh1 (sh4 j) = j := (sh_identities j).1
          rw [hsh] at hcz
          have hne1 : sh4 j ≠ j := (sh_identities j).2.1
          have hne2 : sh2 (sh4 j) ≠ j := (sh_identities j).2.2.1
          rcases hmk_internal (sh4 j) hp hne1 hne2 z hz hcz with ⟨hint, hR⟩
          exact ⟨sh4 j, Or.inl ⟨rfl, rfl⟩, hp, z, hint, hR⟩
        · rcases Finset.mem_image.mp ht1 with ⟨p, hpF, rfl⟩
          have hp : p ∈ Pairs (sh1 j) := (Finset.mem_sdiff.mp hpF).1
          have hnotM : p ∉ PairsMid (sh1 j) := (Finset.mem_sdiff.mp hpF).2
          have hno : ∀ z ∈ (P p.1 p.2 (hpair_adj hp)).support, c5Cls z ≠ sh1 (sh1 j) := by
            intro z hz hcz
            apply hnotM
            refine Finset.mem_filter.mpr ⟨hp, ?_⟩
            rw [dite_pos_eq hp]; exact ⟨z, hz, hcz⟩
          have hp' := hp
          simp only [Pairs, WCls, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp'
          rcases catlin_walk_far_both (P p.1 p.2 (hpair_adj hp)) (Or.inl hp'.1) hp'.2 hno with
            ⟨⟨z, hz, hcz⟩, _⟩
          have hsh : sh4 (sh1 j) = j := (sh_identities j).2.2.2.1
          rw [hsh] at hcz
          have hne1 : sh1 j ≠ j := (sh_identities j).2.2.2.2.1
          have hne2 : sh2 (sh1 j) ≠ j := (sh_identities j).2.2.2.2.2.1
          rcases hmk_internal (sh1 j) hp hne1 hne2 z hz hcz with ⟨hint, hR⟩
          exact ⟨sh1 j, Or.inr (Or.inl ⟨rfl, rfl⟩), hp, z, hint, hR⟩
      · rcases Finset.mem_image.mp ht2 with ⟨p, hpF, rfl⟩
        have hp : p ∈ Pairs (sh2 j) := (Finset.mem_sdiff.mp hpF).1
        have hnotM : p ∉ PairsMid (sh2 j) := (Finset.mem_sdiff.mp hpF).2
        have hno : ∀ z ∈ (P p.1 p.2 (hpair_adj hp)).support, c5Cls z ≠ sh1 (sh2 j) := by
          intro z hz hcz
          apply hnotM
          refine Finset.mem_filter.mpr ⟨hp, ?_⟩
          rw [dite_pos_eq hp]; exact ⟨z, hz, hcz⟩
        have hp' := hp
        simp only [Pairs, WCls, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp'
        rcases catlin_walk_far_both (P p.1 p.2 (hpair_adj hp)) (Or.inl hp'.1) hp'.2 hno with
          ⟨_, ⟨z, hz, hcz⟩⟩
        have hsh : sh3 (sh2 j) = j := (sh_identities j).2.2.2.2.2.2.1
        rw [hsh] at hcz
        have hne1 : sh2 j ≠ j := (sh_identities j).2.2.2.2.2.2.2.1
        have hne2 : sh2 (sh2 j) ≠ j := (sh_identities j).2.2.2.2.2.2.2.2.1
        rcases hmk_internal (sh2 j) hp hne1 hne2 z hz hcz with ⟨hint, hR⟩
        exact ⟨sh2 j, Or.inr (Or.inr ⟨rfl, rfl⟩), hp, z, hint, hR⟩
    let pick (t : Fin 3 × (Fin k × Fin k)) : Fin (2 * k - 1) :=
      if ht : t ∈ U then
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hex t ht)).2) else ⟨0, by omega⟩
    have hpick_mem : ∀ t ∈ U, pick t ∈ RCls j := by
      intro t ht
      dsimp [pick]; rw [dite_pos_eq ht]
      exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex t ht)).2)).2
    have hpick_inj : Set.InjOn pick (U : Set (Fin 3 × (Fin k × Fin k))) := by
      intro t1 ht1 t2 ht2 heq
      by_contra hne
      have h1_i := Classical.choose_spec (hex t1 ht1)
      have h2_i := Classical.choose_spec (hex t2 ht2)
      let i1 := Classical.choose (hex t1 ht1)
      let i2 := Classical.choose (hex t2 ht2)
      let hp1 := Classical.choose h1_i.2
      let hp2 := Classical.choose h2_i.2
      have hz1 := (Classical.choose_spec (Classical.choose_spec h1_i.2)).1
      have hz2 := (Classical.choose_spec (Classical.choose_spec h2_i.2)).1
      have hp1_pair : c5Cls (f t1.2.1) = i1 ∧ c5Cls (f t1.2.2) = sh2 i1 := by
        have h : t1.2 ∈ Pairs i1 := hp1
        simp only [Pairs, WCls, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and] at h
        exact h
      have hp2_pair : c5Cls (f t2.2.1) = i2 ∧ c5Cls (f t2.2.2) = sh2 i2 := by
        have h : t2.2 ∈ Pairs i2 := hp2
        simp only [Pairs, WCls, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and] at h
        exact h
      have hsym_ne : s(t1.2.1, t1.2.2) ≠ s(t2.2.1, t2.2.2) := by
        intro hsym
        rcases sym2_disjoint_across_sh2 hp1_pair hp2_pair hsym with ⟨hi_eq, hp_eq⟩
        have htag_eq : t1.1 = t2.1 := by
          have hdistinct : sh4 j ≠ sh1 j ∧ sh4 j ≠ sh2 j ∧ sh1 j ≠ sh2 j := (sh_identities j).2.2.2.2.2.2.2.2.2
          rcases h1_i.1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
          rcases h2_i.1 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact h1a.trans h2a.symm
          · exact (hdistinct.1 (h1b.symm.trans (hi_eq.trans h2b))).elim
          · exact (hdistinct.2.1 (h1b.symm.trans (hi_eq.trans h2b))).elim
          · exact (hdistinct.1 (h2b.symm.trans (hi_eq.symm.trans h1b))).elim
          · exact h1a.trans h2a.symm
          · exact (hdistinct.2.2 (h1b.symm.trans (hi_eq.trans h2b))).elim
          · exact (hdistinct.2.1 (h2b.symm.trans (hi_eq.symm.trans h1b))).elim
          · exact (hdistinct.2.2 (h2b.symm.trans (hi_eq.symm.trans h1b))).elim
          · exact h1a.trans h2a.symm
        exact hne (Prod.ext htag_eq hp_eq)
      have ht1U : t1 ∈ U := ht1
      have ht2U : t2 ∈ U := ht2
      have hp1_eq : pick t1 = Classical.choose (Classical.choose_spec h1_i.2) := by
        dsimp only [pick]; exact dite_pos_eq ht1U _ _
      have hp2_eq : pick t2 = Classical.choose (Classical.choose_spec h2_i.2) := by
        dsimp only [pick]; exact dite_pos_eq ht2U _ _
      rw [← hp1_eq] at hz1
      rw [← hp2_eq, ← heq] at hz2
      exact hmod.internal_disjoint t1.2.1 t1.2.2 (hpair_adj hp1) t2.2.1 t2.2.2 (hpair_adj hp2)
        hsym_ne (pick t1) hz1 hz2
    rw [← hU_card]
    exact Finset.card_le_card_of_injOn pick hpick_mem hpick_inj
  let f0 : Fin 5 := ⟨0, by decide⟩
  let f1 : Fin 5 := ⟨1, by decide⟩
  let f2 : Fin 5 := ⟨2, by decide⟩
  let f3 : Fin 5 := ⟨3, by decide⟩
  let f4 : Fin 5 := ⟨4, by decide⟩
  have huniv5 : (Finset.univ : Finset (Fin 5)) = {f0, f1, f2, f3, f4} := by decide
  have hsum5 : ∀ g : Fin 5 → ℕ, ∑ i : Fin 5, g i = g f0 + g f1 + g f2 + g f3 + g f4 := by
    intro g
    rw [huniv5]
    simp only [Finset.sum_insert (show f0 ∉ ({f1, f2, f3, f4} : Finset (Fin 5)) by decide),
      Finset.sum_insert (show f1 ∉ ({f2, f3, f4} : Finset (Fin 5)) by decide),
      Finset.sum_insert (show f2 ∉ ({f3, f4} : Finset (Fin 5)) by decide),
      Finset.sum_insert (show f3 ∉ ({f4} : Finset (Fin 5)) by decide),
      Finset.sum_singleton]
    omega
  let c0 := (WCls f0).card; let c1 := (WCls f1).card; let c2 := (WCls f2).card
  let c3 := (WCls f3).card; let c4 := (WCls f4).card
  let s0 := (SCls f0).card; let s1 := (SCls f1).card; let s2 := (SCls f2).card
  let s3 := (SCls f3).card; let s4 := (SCls f4).card
  let r0 := (RCls f0).card; let r1 := (RCls f1).card; let r2 := (RCls f2).card
  let r3 := (RCls f3).card; let r4 := (RCls f4).card
  let x0 := (PairsMid f0).card; let x1 := (PairsMid f1).card; let x2 := (PairsMid f2).card
  let x3 := (PairsMid f3).card; let x4 := (PairsMid f4).card
  let y0 := (PairsFar f0).card; let y1 := (PairsFar f1).card; let y2 := (PairsFar f2).card
  let y3 := (PairsFar f3).card; let y4 := (PairsFar f4).card
  have hc_tot : c0 + c1 + c2 + c3 + c4 = k := (hsum5 (fun i => (WCls i).card)).symm.trans hc_sum
  have hs_tot : s0 + s1 + s2 + s3 + s4 = 2 * k - 1 := (hsum5 (fun i => (SCls i).card)).symm.trans hs_sum
  have hr0 := hc_le_s f0; have hr1 := hc_le_s f1; have hr2 := hc_le_s f2
  have hr3 := hc_le_s f3; have hr4 := hc_le_s f4
  have he0 : x0 + y0 = c0 * c2 := by
    have h := hxy_sum f0; rw [show sh2 f0 = f2 by decide] at h; exact h
  have he1 : x1 + y1 = c1 * c3 := by
    have h := hxy_sum f1; rw [show sh2 f1 = f3 by decide] at h; exact h
  have he2 : x2 + y2 = c2 * c4 := by
    have h := hxy_sum f2; rw [show sh2 f2 = f4 by decide] at h; exact h
  have he3 : x3 + y3 = c3 * c0 := by
    have h := hxy_sum f3; rw [show sh2 f3 = f0 by decide] at h; exact h
  have he4 : x4 + y4 = c4 * c1 := by
    have h := hxy_sum f4; rw [show sh2 f4 = f1 by decide] at h; exact h
  have hb0 : x4 + y1 + y2 ≤ r0 := by
    have h := hbudget f0
    rw [show sh4 f0 = f4 by decide, show sh1 f0 = f1 by decide, show sh2 f0 = f2 by decide] at h
    exact h
  have hb1 : x0 + y2 + y3 ≤ r1 := by
    have h := hbudget f1
    rw [show sh4 f1 = f0 by decide, show sh1 f1 = f2 by decide, show sh2 f1 = f3 by decide] at h
    exact h
  have hb2 : x1 + y3 + y4 ≤ r2 := by
    have h := hbudget f2
    rw [show sh4 f2 = f1 by decide, show sh1 f2 = f3 by decide, show sh2 f2 = f4 by decide] at h
    exact h
  have hb3 : x2 + y4 + y0 ≤ r3 := by
    have h := hbudget f3
    rw [show sh4 f3 = f2 by decide, show sh1 f3 = f4 by decide, show sh2 f3 = f0 by decide] at h
    exact h
  have hb4 : x3 + y0 + y1 ≤ r4 := by
    have h := hbudget f4
    rw [show sh4 f4 = f3 by decide, show sh1 f4 = f0 by decide, show sh2 f4 = f1 by decide] at h
    exact h
  exact catlin_pure_nat_contradiction k c0 c1 c2 c3 c4 s0 s1 s2 s3 s4 r0 r1 r2 r3 r4
    x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 hk hc_tot hs_tot hr0 hr1 hr2 hr3 hr4 he0 he1 he2 he3 he4
    hb0 hb1 hb2 hb3 hb4
    (fun hk16 => ⟨card_sCls_eq_small k hk hk16 f0, card_sCls_eq_small k hk hk16 f1,
      card_sCls_eq_small k hk hk16 f2, card_sCls_eq_small k hk hk16 f3,
      card_sCls_eq_small k hk hk16 f4⟩)
    (fun hk17 => ⟨card_sCls_le_M k (by omega) f0, card_sCls_le_M k (by omega) f1,
      card_sCls_le_M k (by omega) f2, card_sCls_le_M k (by omega) f3,
      card_sCls_le_M k (by omega) f4⟩)

/--
**Catlin (1979): counterexamples for every k >= 7.**

*Reference:* [Ca79].
-/
theorem hajos_conjecture.variants.catlin (k : ℕ) (hk : 7 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (k : ℕ∞) ≤ G.chromaticNumber ∧ ¬ ContainsSubdivision (completeGraph (Fin k)) G :=
  ⟨Fin (2 * k - 1), inferInstance, catlinGraph k,
    catlinGraph_chromaticNumber_ge k (by omega),
    catlinGraph_not_containsSubdivision k hk⟩

/--
**Hajos' conjecture (1961) — disproved.**

Hajos conjectured that every graph with chromatic number at least k contains a subdivision of
K_k (a strengthening of Hadwiger's conjecture). This is **false**: Catlin [Ca79] gave
counterexamples for every k >= 7, and Erdos and Fajtlowicz [EF81] showed that almost all
graphs are counterexamples.
-/
theorem hajos_conjecture : ¬
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ),
      (k : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin k)) G := by
  intro h
  obtain ⟨V₀, instF, G₀, hchi, hno⟩ := hajos_conjecture.variants.catlin 7 (by omega)
  exact hno (@h V₀ instF G₀ 7 hchi)

/-- The identity map with trivial paths is a subdivision model of `G` in itself. -/
lemma containsSubdivision_self (G : SimpleGraph V) : ContainsSubdivision G G := by
  refine ⟨id, fun u v h => Walk.cons h Walk.nil, ⟨Function.injective_id, fun u v h => ?_,
    fun u v h x hx => ?_, fun u₁ v₁ h₁ u₂ v₂ h₂ _ x hx => ?_⟩⟩
  · exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj h)
  · simp at hx
  · simp at hx

end HajosConjecture
