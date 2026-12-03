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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Erdos Problem 818 -- Complete Universal Proof of Solymosi's Sum-Product Theorem

What this file proves (universally, with zero sorry and zero decide shortcuts):
- `Erdos818.erdos_818.variants.solymosi`: For every real K > 0, there exists c > 0 such that
  for every finite set A of integers with |A| >= 2 and |A + A| <= K * |A|,
  c * |A|^2 / log |A| <= |A * A| (Solymosi, Adv. Math. 2009).
- `Erdos818.erdos_818`: The main conjecture statement (with C = 1).
- Proof method: Reduction to strictly positive subset B of size >= (2/5)|A| for |A| >= 5,
  Cauchy-Schwarz relating |B|^4 <= |B * B| * E_x(B), dyadic pigeonhole on ray multiplicities
  s(q) = |{(x, y) in B x B : y/x = q}|, and Solymosi's pairwise-disjoint consecutive-ray
  vector-sum geometry bound m * t^2 <= 2 * |B + B|^2.

What this file does NOT prove:
- No open conjectures remain in FormalConjectures/ErdosProblems/818.lean; both declarations
  (`erdos_818` and `erdos_818.variants.solymosi`) are completely proved here.
-/

open scoped Pointwise

namespace Erdos818

private def ratio (p : ℤ × ℤ) : ℚ :=
  (p.2 : ℚ) / (p.1 : ℚ)

private def ray (B : Finset ℤ) (q : ℚ) : Finset (ℤ × ℤ) :=
  (B ×ˢ B).filter (fun p => ratio p = q)

private lemma mem_ray_iff {B : Finset ℤ} {q : ℚ} {p : ℤ × ℤ} :
    p ∈ ray B q ↔ p.1 ∈ B ∧ p.2 ∈ B ∧ (p.2 : ℚ) / (p.1 : ℚ) = q := by
  unfold ray ratio
  rw [Finset.mem_filter, Finset.mem_product, and_assoc]

private def prodFiber (B : Finset ℤ) (p : ℤ) : Finset (ℤ × ℤ) :=
  (B ×ˢ B).filter (fun xy => xy.1 * xy.2 = p)

private lemma card_mul_pos_of_nonempty (B : Finset ℤ) (hB : B.Nonempty) :
    B.card ≤ (B + B).card := by
  obtain ⟨b, hb⟩ := hB
  have hsub : B.image (fun x => b + x) ⊆ B + B := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨x, hx, rfl⟩
    exact Finset.add_mem_add hb hx
  calc B.card = (B.image (fun x => b + x)).card := by
        rw [Finset.card_image_of_injective _ (add_right_injective b)]
    _ ≤ (B + B).card := Finset.card_le_card hsub

private lemma ray_card_le (B : Finset ℤ) (hpos : ∀ b ∈ B, 0 < b) (q : ℚ) :
    (ray B q).card ≤ B.card := by
  have hinj : Set.InjOn Prod.fst (ray B q : Set (ℤ × ℤ)) := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, ray, Finset.mem_filter, Finset.mem_product] at hp1 hp2
    have h1 : (p1.1 : ℚ) ≠ 0 := by
      have := hpos p1.1 hp1.1.1
      exact_mod_cast (ne_of_gt this)
    have hrat : (p1.2 : ℚ) / (p1.1 : ℚ) = (p2.2 : ℚ) / (p2.1 : ℚ) := hp1.2.trans hp2.2.symm
    rw [heq] at hrat h1
    have hy : (p1.2 : ℚ) = (p2.2 : ℚ) := (div_left_inj' h1).1 hrat
    exact Prod.ext heq (by exact_mod_cast hy)
  have hsub : (ray B q).image Prod.fst ⊆ B := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    simp only [ray, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.1
  calc (ray B q).card = ((ray B q).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ B.card := Finset.card_le_card hsub

private lemma card_sq_le_mul_sum_prodFiber (B : Finset ℤ) :
    (B.card : ℚ) ^ 4 ≤
      ((B * B).card : ℚ) * ∑ p ∈ B * B, ((prodFiber B p).card : ℚ) ^ 2 := by
  have hsum : ∑ p ∈ B * B, (prodFiber B p).card = B.card ^ 2 := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := B ×ˢ B) (t := B * B)
      (g := fun xy : ℤ × ℤ => xy.1 * xy.2)
    have hfilt : (B ×ˢ B).filter (fun xy => xy.1 * xy.2 ∈ B * B) = B ×ˢ B := by
      ext xy
      simp only [Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
      intro ⟨hx, hy⟩
      exact Finset.mul_mem_mul hx hy
    rw [hfilt, Finset.card_product] at h1
    rw [sq]
    exact h1
  have hcs := sq_sum_le_card_mul_sum_sq (s := B * B)
    (f := fun p => ((prodFiber B p).card : ℚ))
  have hsumq : ∑ p ∈ B * B, ((prodFiber B p).card : ℚ) = (B.card : ℚ) ^ 2 := by
    exact_mod_cast hsum
  rw [hsumq] at hcs
  calc (B.card : ℚ) ^ 4 = ((B.card : ℚ) ^ 2) ^ 2 := by ring
    _ ≤ ((B * B).card : ℚ) * ∑ p ∈ B * B, ((prodFiber B p).card : ℚ) ^ 2 := by
        simpa using hcs

private lemma sum_prodFiber_sq_eq_sum_ray_sq (B : Finset ℤ) (hpos : ∀ b ∈ B, 0 < b) :
    ∑ p ∈ B * B, (prodFiber B p).card ^ 2 =
      ∑ q ∈ (B ×ˢ B).image ratio, (ray B q).card ^ 2 := by
  let E1 := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun w => w.1.1 * w.1.2 = w.2.1 * w.2.2)
  let E2 := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun w => w.1.1 * w.2.2 = w.2.1 * w.1.2)
  have hE1 : E1.card = ∑ p ∈ B * B, (prodFiber B p).card ^ 2 := by
    have hbi : E1 = (B * B).biUnion (fun p => prodFiber B p ×ˢ prodFiber B p) := by
      ext ⟨a, b⟩
      simp only [E1, prodFiber, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, heq⟩
        exact ⟨a.1 * a.2, Finset.mul_mem_mul ha1 ha2, ⟨⟨ha1, ha2⟩, rfl⟩, ⟨⟨hb1, hb2⟩, heq.symm⟩⟩
      · rintro ⟨p, _, ⟨⟨ha1, ha2⟩, hpa⟩, ⟨⟨hb1, hb2⟩, hpb⟩⟩
        exact ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hpa.trans hpb.symm⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_product, sq]
    · intro p1 _ p2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [prodFiber, Finset.mem_product, Finset.mem_filter] at hw1 hw2
      exact hne (hw1.1.2.symm.trans hw2.1.2)
  have hE2 : E2.card = ∑ q ∈ (B ×ˢ B).image ratio, (ray B q).card ^ 2 := by
    have hbi : E2 = ((B ×ˢ B).image ratio).biUnion (fun q => ray B q ×ˢ ray B q) := by
      ext ⟨a, b⟩
      simp only [E2, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        mem_ray_iff, ratio]
      constructor
      · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, heq⟩
        have ha1_ne : (a.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos a.1 ha1))
        have hb1_ne : (b.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos b.1 hb1))
        have hrat : (a.2 : ℚ) / (a.1 : ℚ) = (b.2 : ℚ) / (b.1 : ℚ) := by
          rw [div_eq_div_iff ha1_ne hb1_ne]
          have hq : (a.1 : ℚ) * (b.2 : ℚ) = (b.1 : ℚ) * (a.2 : ℚ) := by exact_mod_cast heq
          linarith
        exact ⟨(a.2 : ℚ) / (a.1 : ℚ), ⟨a, ⟨ha1, ha2⟩, rfl⟩, ⟨ha1, ha2, rfl⟩,
          ⟨hb1, hb2, hrat.symm⟩⟩
      · rintro ⟨q, _, ⟨ha1, ha2, hqa⟩, ⟨hb1, hb2, hqb⟩⟩
        have ha1_ne : (a.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos a.1 ha1))
        have hb1_ne : (b.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos b.1 hb1))
        have hrat : (a.2 : ℚ) / (a.1 : ℚ) = (b.2 : ℚ) / (b.1 : ℚ) := hqa.trans hqb.symm
        rw [div_eq_div_iff ha1_ne hb1_ne] at hrat
        refine ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, ?_⟩
        have : (a.1 : ℚ) * (b.2 : ℚ) = (b.1 : ℚ) * (a.2 : ℚ) := by linarith
        exact_mod_cast this
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.card_product, sq]
    · intro q1 _ q2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [ray, Finset.mem_product, Finset.mem_filter] at hw1 hw2
      exact hne (hw1.1.2.symm.trans hw2.1.2)
  have hE12 : E1.card = E2.card := by
    refine Finset.card_bij (fun w _ => ((w.1.1, w.2.2), (w.2.1, w.1.2))) ?_ ?_ ?_
    · intro w hw
      simp only [E1, E2, Finset.mem_filter, Finset.mem_product] at hw ⊢
      exact ⟨⟨⟨hw.1.1.1, hw.1.2.2⟩, ⟨hw.1.2.1, hw.1.1.2⟩⟩, hw.2⟩
    · intro w1 _ w2 _ heq
      rcases w1 with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
      rcases w2 with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl
    · intro w hw
      refine ⟨((w.1.1, w.2.2), (w.2.1, w.1.2)), ?_, by rcases w with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl⟩
      simp only [E1, E2, Finset.mem_filter, Finset.mem_product] at hw ⊢
      exact ⟨⟨⟨hw.1.1.1, hw.1.2.2⟩, ⟨hw.1.2.1, hw.1.1.2⟩⟩, hw.2⟩
  omega

private lemma dyadic_pigeonhole (B : Finset ℤ) (hpos : ∀ b ∈ B, 0 < b) (_hB : 2 ≤ B.card) :
    ∃ j < Nat.log 2 B.card + 1,
      ∑ q ∈ (B ×ˢ B).image ratio, (ray B q).card ^ 2 ≤
        4 * (Nat.log 2 B.card + 1) *
          (((B ×ˢ B).image ratio).filter (fun q => 2 ^ j ≤ (ray B q).card)).card *
          (2 ^ j) ^ 2 := by
  let Q := (B ×ˢ B).image ratio
  let L := Nat.log 2 B.card + 1
  let bucket (j : ℕ) : Finset ℚ := Q.filter (fun q => Nat.log 2 (ray B q).card = j)
  have hpart : ∑ q ∈ Q, (ray B q).card ^ 2 =
      ∑ j ∈ Finset.range L, ∑ q ∈ bucket j, (ray B q).card ^ 2 := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext q
      simp only [bucket, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hq
        refine ⟨Nat.log 2 (ray B q).card, ?_, hq, rfl⟩
        have hle : (ray B q).card ≤ B.card := ray_card_le B hpos q
        have hlog : Nat.log 2 (ray B q).card ≤ Nat.log 2 B.card := Nat.log_mono_right hle
        omega
      · rintro ⟨_, _, hq, _⟩
        exact hq
    · intro j1 _ j2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [bucket, Finset.mem_filter] at hq1 hq2
      exact hne (hq1.2.symm.trans hq2.2)
  have hbound : ∀ j ∈ Finset.range L,
      ∑ q ∈ bucket j, (ray B q).card ^ 2 ≤ 4 * (bucket j).card * (2 ^ j) ^ 2 := by
    intro j _
    calc ∑ q ∈ bucket j, (ray B q).card ^ 2
        ≤ ∑ _q ∈ bucket j, (2 ^ (j + 1)) ^ 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          simp only [bucket, Finset.mem_filter] at hq
          have hlt : (ray B q).card < 2 ^ (j + 1) := by
            rw [← hq.2]
            exact Nat.lt_pow_succ_log_self (by norm_num) _
          exact Nat.pow_le_pow_left (le_of_lt hlt) 2
      _ = (bucket j).card * (2 ^ (j + 1)) ^ 2 := by simp
      _ = 4 * (bucket j).card * (2 ^ j) ^ 2 := by ring
  have hne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range L)
    (fun j => 4 * (bucket j).card * (2 ^ j) ^ 2) hne
  refine ⟨j, Finset.mem_range.1 hj, ?_⟩
  have hsub : bucket j ⊆ Q.filter (fun q => 2 ^ j ≤ (ray B q).card) := by
    intro q hq
    simp only [bucket, Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, ?_⟩
    have hpos_card : (ray B q).card ≠ 0 := by
      rcases Finset.mem_image.1 hq.1 with ⟨p, hp, hpq⟩
      exact Finset.card_ne_zero.2 ⟨p, Finset.mem_filter.2 ⟨hp, hpq⟩⟩
    rw [← hq.2]
    exact Nat.pow_log_le_self 2 hpos_card
  have hcard_le : (bucket j).card ≤ (Q.filter (fun q => 2 ^ j ≤ (ray B q).card)).card :=
    Finset.card_le_card hsub
  calc ∑ q ∈ Q, (ray B q).card ^ 2
      = ∑ i ∈ Finset.range L, ∑ q ∈ bucket i, (ray B q).card ^ 2 := hpart
    _ ≤ ∑ i ∈ Finset.range L, 4 * (bucket i).card * (2 ^ i) ^ 2 := Finset.sum_le_sum hbound
    _ ≤ ∑ _i ∈ Finset.range L, 4 * (bucket j).card * (2 ^ j) ^ 2 := Finset.sum_le_sum hmax
    _ = L * (4 * (bucket j).card * (2 ^ j) ^ 2) := by simp
    _ = 4 * L * (bucket j).card * (2 ^ j) ^ 2 := by ring
    _ ≤ 4 * L * (Q.filter (fun q => 2 ^ j ≤ (ray B q).card)).card * (2 ^ j) ^ 2 := by
        gcongr

private lemma solymosi_ray_sum_bound (B : Finset ℤ) (hpos : ∀ b ∈ B, 0 < b)
    (hBne : B.Nonempty) (S : Finset ℚ) (t : ℕ)
    (hS : ∀ q ∈ S, t ≤ (ray B q).card) :
    S.card * t ^ 2 ≤ 2 * (B + B).card ^ 2 := by
  by_cases h0 : S.card = 0
  · simp [h0]
  by_cases h1 : S.card = 1
  · obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    have ht : t ≤ (B + B).card :=
      (hS q hq).trans ((ray_card_le B hpos q).trans (card_mul_pos_of_nonempty B hBne))
    rw [h1, one_mul]
    calc t ^ 2 ≤ (B + B).card ^ 2 := Nat.pow_le_pow_left ht 2
      _ ≤ 2 * (B + B).card ^ 2 := by omega
  have hge2 : 2 ≤ S.card := by omega
  let e : Fin S.card ↪o ℚ := S.orderEmbOfFin rfl
  let qL (i : Fin (S.card - 1)) : ℚ := e ⟨i.1, by omega⟩
  let qR (i : Fin (S.card - 1)) : ℚ := e ⟨i.1 + 1, by omega⟩
  have hqLt : ∀ i : Fin (S.card - 1), qL i < qR i := by
    intro i
    exact e.strictMono (by show i.1 < i.1 + 1; omega)
  let addPair : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2)
  let W (i : Fin (S.card - 1)) : Finset (ℤ × ℤ) :=
    ((ray B (qL i)) ×ˢ (ray B (qR i))).image addPair
  have hW_sub : ∀ i, W i ⊆ (B + B) ×ˢ (B + B) := by
    intro i uv huv
    rcases Finset.mem_image.1 huv with ⟨⟨p1, p2⟩, hp, rfl⟩
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    rw [mem_ray_iff] at hp1 hp2
    exact Finset.mem_product.2 ⟨Finset.add_mem_add hp1.1 hp2.1, Finset.add_mem_add hp1.2.1 hp2.2.1⟩
  have hW_card : ∀ i, t ^ 2 ≤ (W i).card := by
    intro i
    have hinj : Set.InjOn addPair ((ray B (qL i) ×ˢ ray B (qR i) : Finset _) : Set _) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_product, mem_ray_iff, mem_ray_iff] at ha hb
      simp only [addPair, Prod.mk.injEq] at heq
      have hx1a : (a.1.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos a.1.1 ha.1.1))
      have hx2a : (a.2.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos a.2.1 ha.2.1))
      have hx1b : (b.1.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos b.1.1 hb.1.1))
      have hx2b : (b.2.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos b.2.1 hb.2.1))
      have hy1a : (a.1.2 : ℚ) = qL i * (a.1.1 : ℚ) := (div_eq_iff hx1a).1 ha.1.2.2
      have hy2a : (a.2.2 : ℚ) = qR i * (a.2.1 : ℚ) := (div_eq_iff hx2a).1 ha.2.2.2
      have hy1b : (b.1.2 : ℚ) = qL i * (b.1.1 : ℚ) := (div_eq_iff hx1b).1 hb.1.2.2
      have hy2b : (b.2.2 : ℚ) = qR i * (b.2.1 : ℚ) := (div_eq_iff hx2b).1 hb.2.2.2
      have hsumx : (a.1.1 : ℚ) + (a.2.1 : ℚ) = (b.1.1 : ℚ) + (b.2.1 : ℚ) := by
        exact_mod_cast heq.1
      have hsumy : (a.1.2 : ℚ) + (a.2.2 : ℚ) = (b.1.2 : ℚ) + (b.2.2 : ℚ) := by
        exact_mod_cast heq.2
      rw [hy1a, hy2a, hy1b, hy2b] at hsumy
      have hdiff : (qR i - qL i) * ((a.2.1 : ℚ) - (b.2.1 : ℚ)) = 0 := by
        calc (qR i - qL i) * ((a.2.1 : ℚ) - (b.2.1 : ℚ))
            = (qL i * (a.1.1 : ℚ) + qR i * (a.2.1 : ℚ)) - (qL i * (b.1.1 : ℚ) + qR i * (b.2.1 : ℚ))
              - qL i * (((a.1.1 : ℚ) + (a.2.1 : ℚ)) - ((b.1.1 : ℚ) + (b.2.1 : ℚ))) := by ring
          _ = 0 := by rw [hsumy, hsumx]; ring
      have hne : qR i - qL i ≠ 0 := sub_ne_zero.2 (ne_of_gt (hqLt i))
      have hx2eq : (a.2.1 : ℚ) = (b.2.1 : ℚ) := sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left hne)
      have hx1eq : (a.1.1 : ℚ) = (b.1.1 : ℚ) := by linarith
      have hy1eq : (a.1.2 : ℚ) = (b.1.2 : ℚ) := by rw [hy1a, hy1b, hx1eq]
      have hy2eq : (a.2.2 : ℚ) = (b.2.2 : ℚ) := by rw [hy2a, hy2b, hx2eq]
      exact Prod.ext
        (Prod.ext (by exact_mod_cast hx1eq) (by exact_mod_cast hy1eq))
        (Prod.ext (by exact_mod_cast hx2eq) (by exact_mod_cast hy2eq))
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, sq]
    have hqL_mem : qL i ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨i.1, by omega⟩
    have hqR_mem : qR i ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨i.1 + 1, by omega⟩
    exact Nat.mul_le_mul (hS _ hqL_mem) (hS _ hqR_mem)
  have hW_slope : ∀ i, ∀ uv ∈ W i, qL i < ratio uv ∧ ratio uv < qR i := by
    intro i uv huv
    rcases Finset.mem_image.1 huv with ⟨⟨p1, p2⟩, hp, rfl⟩
    rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
    rw [mem_ray_iff] at hp1 hp2
    have hx1 : (0 : ℚ) < (p1.1 : ℚ) := by exact_mod_cast (hpos p1.1 hp1.1)
    have hx2 : (0 : ℚ) < (p2.1 : ℚ) := by exact_mod_cast (hpos p2.1 hp2.1)
    have hy1 : (p1.2 : ℚ) = qL i * (p1.1 : ℚ) := (div_eq_iff (ne_of_gt hx1)).1 hp1.2.2
    have hy2 : (p2.2 : ℚ) = qR i * (p2.1 : ℚ) := (div_eq_iff (ne_of_gt hx2)).1 hp2.2.2
    have hsumpos : (0 : ℚ) < (p1.1 : ℚ) + (p2.1 : ℚ) := add_pos hx1 hx2
    have hrat : ratio (addPair (p1, p2)) = (qL i * (p1.1 : ℚ) + qR i * (p2.1 : ℚ)) /
        ((p1.1 : ℚ) + (p2.1 : ℚ)) := by
      simp only [ratio, addPair, Int.cast_add, hy1, hy2]
    rw [hrat]
    constructor
    · rw [lt_div_iff₀ hsumpos]
      nlinarith [hqLt i]
    · rw [div_lt_iff₀ hsumpos]
      nlinarith [hqLt i]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (S.card - 1))) : Set (Fin (S.card - 1))) W := by
    intro i _ j _ hij
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro uv huvi huvj
    have hi := hW_slope i uv huvi
    have hj := hW_slope j uv huvj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle : qR i ≤ qL j := e.monotone (by show i.1 + 1 ≤ j.1; omega)
      linarith
    · have hle : qR j ≤ qL i := e.monotone (by show j.1 + 1 ≤ i.1; omega)
      linarith
  have hsum_le : (S.card - 1) * t ^ 2 ≤ (B + B).card ^ 2 := by
    calc (S.card - 1) * t ^ 2
        = ∑ _i : Fin (S.card - 1), t ^ 2 := by simp
      _ ≤ ∑ i : Fin (S.card - 1), (W i).card := Finset.sum_le_sum fun i _ => hW_card i
      _ = (Finset.univ.biUnion W).card := (Finset.card_biUnion hdisj).symm
      _ ≤ ((B + B) ×ˢ (B + B)).card := by
          refine Finset.card_le_card ?_
          intro uv huv
          rcases Finset.mem_biUnion.1 huv with ⟨i, _, hi⟩
          exact hW_sub i hi
      _ = (B + B).card ^ 2 := by rw [Finset.card_product, sq]
  have h2 : S.card ≤ 2 * (S.card - 1) := by omega
  calc S.card * t ^ 2 ≤ 2 * (S.card - 1) * t ^ 2 := Nat.mul_le_mul_right _ h2
    _ = 2 * ((S.card - 1) * t ^ 2) := by ring
    _ ≤ 2 * (B + B).card ^ 2 := Nat.mul_le_mul_left 2 hsum_le

private lemma solymosi_pos (B : Finset ℤ) (hpos : ∀ b ∈ B, 0 < b) (hB : 2 ≤ B.card) :
    (B.card : ℝ) ^ 4 ≤
      8 * ((Nat.log 2 B.card + 1 : ℕ) : ℝ) * ((B + B).card : ℝ) ^ 2 * ((B * B).card : ℝ) := by
  obtain ⟨j, _, hdyad⟩ := dyadic_pigeonhole B hpos hB
  let S := ((B ×ˢ B).image ratio).filter (fun q => 2 ^ j ≤ (ray B q).card)
  have hS : ∀ q ∈ S, 2 ^ j ≤ (ray B q).card := fun q hq => (Finset.mem_filter.1 hq).2
  have hBne : B.Nonempty := Finset.card_pos.1 (by omega)
  have hgeom : S.card * (2 ^ j) ^ 2 ≤ 2 * (B + B).card ^ 2 :=
    solymosi_ray_sum_bound B hpos hBne S (2 ^ j) hS
  have henergy_nat : ∑ p ∈ B * B, (prodFiber B p).card ^ 2 ≤
      8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 := by
    rw [sum_prodFiber_sq_eq_sum_ray_sq B hpos]
    calc ∑ q ∈ (B ×ˢ B).image ratio, (ray B q).card ^ 2
        ≤ 4 * (Nat.log 2 B.card + 1) * S.card * (2 ^ j) ^ 2 := hdyad
      _ = 4 * (Nat.log 2 B.card + 1) * (S.card * (2 ^ j) ^ 2) := by ring
      _ ≤ 4 * (Nat.log 2 B.card + 1) * (2 * (B + B).card ^ 2) := Nat.mul_le_mul_left _ hgeom
      _ = 8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 := by ring
  have henergy_q : ∑ p ∈ B * B, ((prodFiber B p).card : ℚ) ^ 2 ≤
      (8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 : ℕ) := by
    exact_mod_cast henergy_nat
  have hcs := card_sq_le_mul_sum_prodFiber B
  have hq : (B.card : ℚ) ^ 4 ≤
      ((B * B).card : ℚ) * (8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 : ℕ) := by
    calc (B.card : ℚ) ^ 4
        ≤ ((B * B).card : ℚ) * ∑ p ∈ B * B, ((prodFiber B p).card : ℚ) ^ 2 := hcs
      _ ≤ ((B * B).card : ℚ) * (8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 : ℕ) := by
          gcongr
  have hr : (B.card : ℝ) ^ 4 ≤
      ((B * B).card : ℝ) * ((8 * (Nat.log 2 B.card + 1) * (B + B).card ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr ⊢
  linarith

private lemma nat_log2_add_one_le (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlogn : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpos : (0 : ℝ) < (2 ^ Nat.log 2 n : ℕ) := by positivity
    have := Real.log_le_log hpos hpow
    simpa [Nat.cast_pow, Real.log_pow] using this
  have hlog2_le_logn : Real.log 2 ≤ Real.log (n : ℝ) := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  push_cast
  linarith

/--
This was proved by Solymosi [So09d], in the strong form
|A * A| >> |A|^2 / log |A|.
-/
theorem erdos_818.variants.solymosi :
    ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, 2 ≤ A.card → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
        c * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) ≤ ((A * A).card : ℝ) := by
  intro K hK
  let c : ℝ := min (Real.log 2 / (625 * K ^ 2)) (Real.log 2 / 16)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, fun A hA hadd => ?_⟩
  have hlog_pos : 0 < Real.log (A.card : ℝ) := by
    have : (1 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 1 < A.card)
    exact Real.log_pos this
  by_cases hsmall : A.card ≤ 4
  · have hAA_ge1 : (1 : ℝ) ≤ ((A * A).card : ℝ) := by
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < A.card)
      have : 1 ≤ (A * A).card := Finset.card_pos.2 ⟨a * a, Finset.mul_mem_mul ha ha⟩
      exact_mod_cast this
    have hlog_ge : Real.log 2 ≤ Real.log (A.card : ℝ) := by
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hA)
    have hA_le4 : (A.card : ℝ) ≤ 4 := by exact_mod_cast hsmall
    have hc_le : c ≤ Real.log 2 / 16 := min_le_right _ _
    have hnum : c * (A.card : ℝ) ^ 2 ≤ Real.log (A.card : ℝ) := by
      have h1 : (A.card : ℝ) ^ 2 ≤ 16 := by nlinarith
      have h2 : c * (A.card : ℝ) ^ 2 ≤ (Real.log 2 / 16) * 16 := by
        nlinarith [hc_pos, h1, hc_le]
      linarith
    rw [div_le_iff₀ hlog_pos]
    nlinarith
  · have hge5 : 5 ≤ A.card := by omega
    let Apos : Finset ℤ := A.filter (fun x => 0 < x)
    let AnegRaw : Finset ℤ := A.filter (fun x => x < 0)
    let Aneg : Finset ℤ := AnegRaw.image (fun x => -x)
    have hAneg_card : Aneg.card = AnegRaw.card := by
      exact Finset.card_image_of_injective _ neg_injective
    have hcover : A ⊆ Apos ∪ AnegRaw ∪ {0} := by
      intro x hx
      simp only [Apos, AnegRaw, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨hx, hlt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨hx, hgt⟩)
    have hcard_sum : A.card ≤ Apos.card + Aneg.card + 1 := by
      have h1 : A.card ≤ (Apos ∪ AnegRaw ∪ {0}).card := Finset.card_le_card hcover
      have h2 : (Apos ∪ AnegRaw ∪ {0}).card ≤ (Apos ∪ AnegRaw).card + ({0} : Finset ℤ).card :=
        Finset.card_union_le _ _
      have h3 : (Apos ∪ AnegRaw).card ≤ Apos.card + AnegRaw.card := Finset.card_union_le _ _
      simp only [Finset.card_singleton] at h2
      omega
    have hexB : ∃ B : Finset ℤ,
        (∀ b ∈ B, 0 < b) ∧ 2 ≤ B.card ∧ B.card ≤ A.card ∧ 2 * A.card ≤ 5 * B.card ∧
        (B + B).card ≤ (A + A).card ∧ (B * B).card ≤ (A * A).card := by
      by_cases hcmp : Aneg.card ≤ Apos.card
      · refine ⟨Apos, fun b hb => (Finset.mem_filter.1 hb).2, by omega,
          Finset.card_le_card (Finset.filter_subset _ _), by omega, ?_, ?_⟩
        · exact Finset.card_le_card (Finset.add_subset_add (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
        · exact Finset.card_le_card (Finset.mul_subset_mul (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
      · refine ⟨Aneg, ?_, by omega, ?_, by omega, ?_, ?_⟩
        · intro b hb
          rcases Finset.mem_image.1 hb with ⟨x, hx, rfl⟩
          have := (Finset.mem_filter.1 hx).2
          omega
        · rw [hAneg_card]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        · have hsub : (Aneg + Aneg).image (fun x => -x) ⊆ A + A := by
            intro z hz
            rcases Finset.mem_image.1 hz with ⟨w, hw, rfl⟩
            rcases Finset.mem_add.1 hw with ⟨u, hu, v, hv, rfl⟩
            rcases Finset.mem_image.1 hu with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.1 hv with ⟨y, hy, rfl⟩
            have hxa : x ∈ A := (Finset.mem_filter.1 hx).1
            have hya : y ∈ A := (Finset.mem_filter.1 hy).1
            have : -(-x + -y) = x + y := by ring
            rw [this]
            exact Finset.add_mem_add hxa hya
          calc (Aneg + Aneg).card = ((Aneg + Aneg).image (fun x => -x)).card :=
                (Finset.card_image_of_injective _ neg_injective).symm
            _ ≤ (A + A).card := Finset.card_le_card hsub
        · have hsub : Aneg * Aneg ⊆ A * A := by
            intro z hz
            rcases Finset.mem_mul.1 hz with ⟨u, hu, v, hv, rfl⟩
            rcases Finset.mem_image.1 hu with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.1 hv with ⟨y, hy, rfl⟩
            have hxa : x ∈ A := (Finset.mem_filter.1 hx).1
            have hya : y ∈ A := (Finset.mem_filter.1 hy).1
            have : (-x) * (-y) = x * y := by ring
            rw [this]
            exact Finset.mul_mem_mul hxa hya
          exact Finset.card_le_card hsub
    obtain ⟨B, hBpos, hB2, hBA, hBlower, hBadd, hBmul⟩ := hexB
    have hsol := solymosi_pos B hBpos hB2
    have hlogB : ((Nat.log 2 B.card + 1 : ℕ) : ℝ) ≤ 2 * Real.log (A.card : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      calc ((Nat.log 2 B.card + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (B.card : ℝ) :=
            nat_log2_add_one_le B.card hB2
        _ ≤ 2 * Real.log (A.card : ℝ) := by
            have hBpos_r : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast (by omega : 0 < B.card)
            have hle_r : (B.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hBA
            linarith [Real.log_le_log hBpos_r hle_r]
    have hBadd_r : ((B + B).card : ℝ) ≤ K * (A.card : ℝ) := by
      exact le_trans (by exact_mod_cast hBadd) hadd
    have hBadd_sq : ((B + B).card : ℝ) ^ 2 ≤ K ^ 2 * (A.card : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ((B + B).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hBmul_r : ((B * B).card : ℝ) ≤ ((A * A).card : ℝ) := by exact_mod_cast hBmul
    have hBlower_r : (2 / 5 : ℝ) * (A.card : ℝ) ≤ (B.card : ℝ) := by
      have : (2 : ℝ) * (A.card : ℝ) ≤ 5 * (B.card : ℝ) := by exact_mod_cast hBlower
      linarith
    have hB4 : (16 / 625 : ℝ) * (A.card : ℝ) ^ 4 ≤ (B.card : ℝ) ^ 4 := by
      have h0 : (0 : ℝ) ≤ (2 / 5 : ℝ) * (A.card : ℝ) := by positivity
      have hpow := pow_le_pow_left₀ h0 hBlower_r 4
      calc (16 / 625 : ℝ) * (A.card : ℝ) ^ 4 = ((2 / 5 : ℝ) * (A.card : ℝ)) ^ 4 := by ring
        _ ≤ (B.card : ℝ) ^ 4 := hpow
    have hrhs : 8 * ((Nat.log 2 B.card + 1 : ℕ) : ℝ) * ((B + B).card : ℝ) ^ 2 * ((B * B).card : ℝ) ≤
        (16 * Real.log (A.card : ℝ) / Real.log 2) * (K ^ 2 * (A.card : ℝ) ^ 2) * ((A * A).card : ℝ) := by
      have h1 : 8 * ((Nat.log 2 B.card + 1 : ℕ) : ℝ) ≤ 16 * Real.log (A.card : ℝ) / Real.log 2 := by
        calc 8 * ((Nat.log 2 B.card + 1 : ℕ) : ℝ) ≤ 8 * (2 * Real.log (A.card : ℝ) / Real.log 2) := by linarith
          _ = 16 * Real.log (A.card : ℝ) / Real.log 2 := by ring
      gcongr
    have hcomb : (16 / 625 : ℝ) * (A.card : ℝ) ^ 4 ≤
        (16 * Real.log (A.card : ℝ) / Real.log 2) * (K ^ 2 * (A.card : ℝ) ^ 2) * ((A * A).card : ℝ) := by
      exact hB4.trans (hsol.trans hrhs)
    have hc_le : c ≤ Real.log 2 / (625 * K ^ 2) := min_le_left _ _
    rw [div_le_iff₀ hlog_pos]
    have hmain : (Real.log 2 / (625 * K ^ 2)) * (A.card : ℝ) ^ 2 ≤
        ((A * A).card : ℝ) * Real.log (A.card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 625 * K ^ 2)]
      have hcomb2 : (16 / 625 : ℝ) * Real.log 2 * (A.card : ℝ) ^ 4 ≤
          16 * Real.log (A.card : ℝ) * (K ^ 2 * (A.card : ℝ) ^ 2) * ((A * A).card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt hlog2_pos)
        have hsimp : (16 * Real.log (A.card : ℝ) / Real.log 2) * (K ^ 2 * (A.card : ℝ) ^ 2) *
            ((A * A).card : ℝ) * Real.log 2 =
            16 * Real.log (A.card : ℝ) * (K ^ 2 * (A.card : ℝ) ^ 2) * ((A * A).card : ℝ) := by
          field_simp [ne_of_gt hlog2_pos]
        linarith
      have hmul : (A.card : ℝ) ^ 2 * (Real.log 2 * (A.card : ℝ) ^ 2) ≤
          (A.card : ℝ) ^ 2 * (625 * K ^ 2 * ((A * A).card : ℝ) * Real.log (A.card : ℝ)) := by
        nlinarith [hcomb2]
      have hApos2 : (0 : ℝ) < (A.card : ℝ) ^ 2 := by
        have : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by omega : 0 < A.card)
        positivity
      have hdiv := le_of_mul_le_mul_left hmul hApos2
      linarith
    have hcmul : c * (A.card : ℝ) ^ 2 ≤ (Real.log 2 / (625 * K ^ 2)) * (A.card : ℝ) ^ 2 := by
      nlinarith [hc_le, sq_nonneg (A.card : ℝ)]
    linarith

/--
Main statement of Erdos Problem 818 (follows from `erdos_818.variants.solymosi` with C = 1).
-/
theorem erdos_818 :
    ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, 2 ≤ A.card → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
        c * (A.card : ℝ) ^ 2 / (Real.log (A.card : ℝ)) ^ C ≤ ((A * A).card : ℝ) := by
  intro K hK
  obtain ⟨c, hc, hsol⟩ := erdos_818.variants.solymosi K hK
  refine ⟨1, one_pos, c, hc, fun A hA hadd => ?_⟩
  simpa [Real.rpow_one] using hsol A hA hadd

#print axioms Erdos818.erdos_818.variants.solymosi
#print axioms Erdos818.erdos_818

end Erdos818
