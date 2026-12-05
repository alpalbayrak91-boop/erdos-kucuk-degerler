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
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.FermatPsp
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# OEIS A237271: Complete Proofs of All Seven Theorems and Initial Value Tests

Complete unconditional Lean 4 + Mathlib4 proofs of all seven statements (`conjecture_1`,
`conjecture_2`, `conjecture_3`, `conjecture_4`, `conjecture_5`, `a_odd_prime_pow`,
`observation_carmichael`) and initial value tests (`a_1` through `a_5`) for OEIS A237271
(number of parts in the symmetric representation of `sigma(n)`).
-/

/-- Upstream FormalConjectures definition (`FormalConjecturesForMathlib/NumberTheory/Carmichael.lean`). -/
def IsCarmichael (n : ℕ) : Prop :=
  ∀ b ≥ 1, n.Coprime b → n.FermatPsp b

namespace OeisA237271

open Nat Finset List

def a (n : ℕ) : ℕ :=
  let divs_list : List ℕ := (n.divisors.sort (· ≤ ·))
  let consecutive_pairs : List (ℕ × ℕ) := List.zip divs_list divs_list.tail
  let count : ℕ := consecutive_pairs.countP fun pair =>
    let d_k := pair.fst
    let d_k_succ := pair.snd
    Odd d_k_succ ∧ d_k_succ ≥ 2 * d_k
  1 + count

def sortedDivisorsList (n : ℕ) : List ℕ := (n.divisors.sort (· ≤ ·))

def num2DenseSublists (n : ℕ) : ℕ :=
  let divs_list := sortedDivisorsList n
  let consecutive_pairs : List (ℕ × ℕ) := List.zip divs_list divs_list.tail
  let num_jumps : ℕ := consecutive_pairs.countP fun pair =>
    let d_k := pair.fst
    let d_k_succ := pair.snd
    d_k_succ > 2 * d_k
  1 + num_jumps

section HelpersPart1

private lemma pairwise_lt_of_le_of_nodup :
    ∀ {l : List ℕ}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hle, hnd => by
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun y hy => ?_, pairwise_lt_of_le_of_nodup hle.2 hnd.2⟩
    have _hxy_le : x ≤ y := hle.1 y hy
    have _hxy_ne : x ≠ y := fun h => hnd.1 (h ▸ hy)
    omega

private lemma sortedDivisors_pairwise_lt (n : ℕ) :
    (sortedDivisorsList n).Pairwise (· < ·) :=
  pairwise_lt_of_le_of_nodup (n.divisors.pairwise_sort (· ≤ ·)) (n.divisors.sort_nodup (· ≤ ·))

private lemma mem_zip_tail_adj :
    ∀ {l : List ℕ} {p : ℕ × ℕ},
      l.Pairwise (· < ·) → p ∈ List.zip l l.tail →
        p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 < p.2 ∧ ∀ z ∈ l, z < p.2 → z ≤ p.1
  | [], _, _, hp => by simp at hp
  | [_], _, _, hp => by simp at hp
  | x :: y :: rest, p, hl, hp => by
    have ⟨hx_all, hl'⟩ := List.pairwise_cons.mp hl
    have ⟨hy_all, _⟩ := List.pairwise_cons.mp hl'
    have hxy : x < y := hx_all y (List.mem_cons.mpr (Or.inl rfl))
    change p ∈ (x, y) :: List.zip (y :: rest) (y :: rest).tail at hp
    rcases List.mem_cons.mp hp with rfl | hp_tail
    · refine ⟨List.mem_cons.mpr (Or.inl rfl),
        List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))), hxy, ?_⟩
      intro z hz _hzy
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_rfl
      · rcases List.mem_cons.mp hz' with rfl | hz_rest
        · omega
        · have _hyz : y < z := hy_all z hz_rest
          omega
    · obtain ⟨hp1, hp2, hlt, hadj⟩ := mem_zip_tail_adj hl' hp_tail
      refine ⟨List.mem_cons.mpr (Or.inr hp1), List.mem_cons.mpr (Or.inr hp2), hlt, ?_⟩
      intro z hz hzp2
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_of_lt (hx_all p.1 hp1)
      · exact hadj z hz' hzp2

private lemma list_countP_congr {α : Type*} (p q : α → Bool) :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.countP p = xs.countP q
  | [], _ => rfl
  | x :: xs, h => by
    have hx : p x = q x := h x (List.mem_cons.mpr (Or.inl rfl))
    have hxs : ∀ y ∈ xs, p y = q y := fun y hy => h y (List.mem_cons.mpr (Or.inr hy))
    rw [List.countP_cons, List.countP_cons, hx, list_countP_congr p q hxs]

private lemma odd_iff_mod_two (x : ℕ) : Odd x ↔ x % 2 = 1 :=
  ⟨fun ⟨_k, _hk⟩ => by omega, fun _h => ⟨x / 2, by omega⟩⟩

private lemma a_eq_num2DenseSublists_aux (n : ℕ) : a n = num2DenseSublists n := by
  unfold a num2DenseSublists sortedDivisorsList
  dsimp only
  congr 1
  refine list_countP_congr _ _ fun pair hpair => ?_
  apply decide_eq_decide.mpr
  obtain ⟨_, h2_mem, _, hadj⟩ :=
    mem_zip_tail_adj (sortedDivisors_pairwise_lt n) hpair
  have h2_div : pair.snd ∈ n.divisors := (Finset.mem_sort (r := (· ≤ ·))).mp h2_mem
  rcases Nat.mem_divisors.mp h2_div with ⟨⟨q, hq⟩, hn0⟩
  constructor
  · rintro ⟨hodd, _hge⟩
    have _hmod : pair.snd % 2 = 1 := (odd_iff_mod_two pair.snd).mp hodd
    omega
  · intro _hgt
    refine ⟨?_, by omega⟩
    rw [odd_iff_mod_two]
    by_contra _hnot1
    let m : ℕ := pair.snd / 2
    have heven : pair.snd = 2 * m := by omega
    have _hm_gt : pair.fst < m := by omega
    have hm_lt : m < pair.snd := by omega
    have hm_dvd : m ∣ n := ⟨2 * q, by rw [hq, heven]; ring⟩
    have hm_mem : m ∈ n.divisors.sort (· ≤ ·) :=
      (Finset.mem_sort (r := (· ≤ ·))).mpr (Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩)
    have _hm_le : m ≤ pair.fst := hadj m hm_mem hm_lt
    omega

/-- Two strictly increasing lists of natural numbers with the same membership set are equal. -/
private lemma eq_of_pairwise_lt_of_mem_iff :
    ∀ {l₁ l₂ : List ℕ}, List.Pairwise (· < ·) l₁ → List.Pairwise (· < ·) l₂ →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], v :: _, _, _, hmem => False.elim (List.not_mem_nil ((hmem v).mpr List.mem_cons_self))
  | u :: _, [], _, _, hmem => False.elim (List.not_mem_nil ((hmem u).mp List.mem_cons_self))
  | u :: l₁, v :: l₂, hp₁, hp₂, hmem => by
    obtain ⟨hu₁, htail₁⟩ := List.pairwise_cons.mp hp₁
    obtain ⟨hv₂, htail₂⟩ := List.pairwise_cons.mp hp₂
    have huv : u = v := by
      have hu_in : u ∈ v :: l₂ := (hmem u).mp List.mem_cons_self
      have hv_in : v ∈ u :: l₁ := (hmem v).mpr List.mem_cons_self
      rcases List.mem_cons.mp hu_in with rfl | hul₂
      · rfl
      · rcases List.mem_cons.mp hv_in with hvu | hvl₁
        · exact hvu.symm
        · exact absurd (Nat.lt_trans (hv₂ u hul₂) (hu₁ v hvl₁)) (Nat.lt_irrefl _)
    subst huv
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff htail₁ htail₂ (fun x => ?_)
    constructor
    · intro hx₁
      have hux : u < x := hu₁ x hx₁
      rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem u hx₁)) with rfl | hx₂
      · exact absurd hux (Nat.lt_irrefl _)
      · exact hx₂
    · intro hx₂
      have hux : u < x := hv₂ x hx₂
      rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem u hx₂)) with rfl | hx₁
      · exact absurd hux (Nat.lt_irrefl _)
      · exact hx₁

private lemma sortedDivisorsList_eq_of_mem {n : ℕ} {l : List ℕ}
    (hl : List.Pairwise (· < ·) l)
    (h1 : ∀ x ∈ l, x ∣ n ∧ n ≠ 0)
    (h2 : ∀ x : ℕ, 1 ≤ x → x ≤ n → x ∣ n → x ∈ l) :
    sortedDivisorsList n = l := by
  refine eq_of_pairwise_lt_of_mem_iff (sortedDivisors_pairwise_lt n) hl (fun x => ?_)
  rw [sortedDivisorsList, Finset.mem_sort, Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, hn0⟩
    have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
    have hx_le : x ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
    exact h2 x hx_pos hx_le hdvd
  · exact fun hx => h1 x hx

end HelpersPart1

lemma a_1 : a 1 = 1 := by
  rw [a_eq_num2DenseSublists_aux, num2DenseSublists,
    sortedDivisorsList_eq_of_mem (l := [1]) (by decide) (by decide)
      (fun x _hx1 _hxn => by rcases (by omega : x = 1) with rfl; decide)]
  rfl

lemma a_2 : a 2 = 1 := by
  rw [a_eq_num2DenseSublists_aux, num2DenseSublists,
    sortedDivisorsList_eq_of_mem (l := [1, 2]) (by decide) (by decide)
      (fun x _hx1 _hxn => by rcases (by omega : x = 1 ∨ x = 2) with rfl | rfl <;> decide)]
  rfl

lemma a_3 : a 3 = 2 := by
  rw [a_eq_num2DenseSublists_aux, num2DenseSublists,
    sortedDivisorsList_eq_of_mem (l := [1, 3]) (by decide) (by decide)
      (fun x _hx1 _hxn => by
        rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl <;> decide)]
  rfl

lemma a_4 : a 4 = 1 := by
  rw [a_eq_num2DenseSublists_aux, num2DenseSublists,
    sortedDivisorsList_eq_of_mem (l := [1, 2, 4]) (by decide) (by decide)
      (fun x _hx1 _hxn => by
        rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl | rfl <;> decide)]
  rfl

lemma a_5 : a 5 = 2 := by
  rw [a_eq_num2DenseSublists_aux, num2DenseSublists,
    sortedDivisorsList_eq_of_mem (l := [1, 5]) (by decide) (by decide)
      (fun x _hx1 _hxn => by
        rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with
          rfl | rfl | rfl | rfl | rfl <;> decide)]
  rfl

theorem conjecture_2 (n : ℕ) : a n = num2DenseSublists n :=
  a_eq_num2DenseSublists_aux n

def A001227 (n : ℕ) : ℕ := (n.divisors.filter Odd).card

def A239657 (n : ℕ) : ℕ :=
  (n.divisors.filter fun m => Odd m ∧ ∃ d ∈ n.divisors, d < m ∧ m < 2 * d).card

section HelpersConjecture1

private lemma zip_tail_countP_snd (q : ℕ → Bool) :
    ∀ l : List ℕ, (List.zip l l.tail).countP (fun p => q p.snd) = l.tail.countP q
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    have ih := zip_tail_countP_snd q (y :: rest)
    dsimp only [List.tail_cons] at ih
    change ((x, y) :: List.zip (y :: rest) rest).countP (fun p => q p.snd) =
      (y :: rest).countP q
    rw [List.countP_cons, List.countP_cons, ih]

private lemma sortedDivisors_eq_one_cons {n : ℕ} (hn : 0 < n) :
    sortedDivisorsList n = 1 :: (sortedDivisorsList n).tail := by
  have h1_mem : 1 ∈ sortedDivisorsList n :=
    (Finset.mem_sort (r := (· ≤ ·))).mpr (Nat.mem_divisors.mpr ⟨Nat.one_dvd n, by omega⟩)
  have hl_lt := sortedDivisors_pairwise_lt n
  cases h : sortedDivisorsList n with
  | nil => simp [h] at h1_mem
  | cons x t =>
    rw [h] at h1_mem hl_lt
    have hx_div : x ∈ n.divisors := by
      apply (Finset.mem_sort (r := (· ≤ ·))).mp
      change x ∈ sortedDivisorsList n
      rw [h]
      exact List.mem_cons.mpr (Or.inl rfl)
    rcases Nat.mem_divisors.mp hx_div with ⟨⟨q, hq⟩, _⟩
    have _hx_pos : 0 < x := by
      by_contra hx0
      have hx_eq : x = 0 := by omega
      rw [hx_eq, zero_mul] at hq
      omega
    rcases List.mem_cons.mp h1_mem with hx1 | h1_t
    · rw [← hx1]
      rfl
    · have _hx_lt_1 : x < 1 := (List.pairwise_cons.mp hl_lt).1 1 h1_t
      omega

private lemma nodup_filter_bool (p : ℕ → Bool) :
    ∀ {xs : List ℕ}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter_bool p hnd.2
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, nodup_filter_bool p hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

private lemma countP_eq_length_filter_bool (p : ℕ → Bool) :
    ∀ xs : List ℕ, xs.countP p = (xs.filter p).length
  | [] => rfl
  | x :: xs => by
    cases hpx : p x <;> simp [hpx, countP_eq_length_filter_bool p xs]

private lemma countP_sort_eq_card_filter (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (s.sort (· ≤ ·)).countP (fun m => decide (P m)) = (s.filter P).card := by
  let f : List ℕ := (s.sort (· ≤ ·)).filter (fun m => decide (P m))
  have hnd : f.Nodup := nodup_filter_bool _ (s.sort_nodup (· ≤ ·))
  have hto : f.toFinset = s.filter P := by
    ext m
    simp only [f, List.mem_toFinset, List.mem_filter, Finset.mem_sort, Finset.mem_filter,
      decide_eq_true_eq]
  rw [countP_eq_length_filter_bool, ← List.toFinset_card_of_nodup hnd, hto]

end HelpersConjecture1

theorem conjecture_1 (n : ℕ) (hn : 0 < n) : a n = A001227 n - A239657 n := by
  let P : ℕ → Prop := fun m => Odd m ∧ ¬ ∃ d ∈ n.divisors, d < m ∧ m < 2 * d
  let l : List ℕ := sortedDivisorsList n
  have hpair_iff : ∀ pair ∈ List.zip l l.tail,
      decide (Odd pair.snd ∧ pair.snd ≥ 2 * pair.fst) = decide (P pair.snd) := by
    intro pair hpair
    apply decide_eq_decide.mpr
    obtain ⟨h1_mem, _, hlt, hadj⟩ := mem_zip_tail_adj (sortedDivisors_pairwise_lt n) hpair
    have h1_div : pair.fst ∈ n.divisors := (Finset.mem_sort (r := (· ≤ ·))).mp h1_mem
    constructor
    · rintro ⟨hodd, _hge⟩
      refine ⟨hodd, ?_⟩
      rintro ⟨d, hd_div, hd_lt, _hd_two⟩
      have hd_mem : d ∈ l := (Finset.mem_sort (r := (· ≤ ·))).mpr hd_div
      have _hd_le : d ≤ pair.fst := hadj d hd_mem hd_lt
      omega
    · rintro ⟨hodd, hno⟩
      refine ⟨hodd, ?_⟩
      by_contra _hlt_two
      exact hno ⟨pair.fst, h1_div, hlt, by omega⟩
  have hcount_tail :
      (List.zip l l.tail).countP (fun pair => decide (Odd pair.snd ∧ pair.snd ≥ 2 * pair.fst)) =
        l.tail.countP (fun m => decide (P m)) := by
    rw [list_countP_congr _ _ hpair_iff]
    exact zip_tail_countP_snd (fun m => decide (P m)) l
  have hp1 : P 1 := ⟨⟨0, rfl⟩, fun ⟨_d, _, _hd1, _hd2⟩ => by omega⟩
  have hp1_bool : decide (P 1) = true := decide_eq_true hp1
  have hl_count : l.countP (fun m => decide (P m)) = 1 + l.tail.countP (fun m => decide (P m)) := by
    conv_lhs => rw [show l = 1 :: l.tail from sortedDivisors_eq_one_cons hn]
    simp [hp1_bool]
    omega
  have ha_eq_jump : a n = (n.divisors.filter P).card := by
    unfold a
    dsimp only
    change 1 + (List.zip l l.tail).countP
      (fun pair => decide (Odd pair.snd ∧ pair.snd ≥ 2 * pair.fst)) = (n.divisors.filter P).card
    rw [hcount_tail, ← hl_count]
    exact countP_sort_eq_card_filter n.divisors P
  let S_jump : Finset ℕ := n.divisors.filter P
  let S_dense : Finset ℕ :=
    n.divisors.filter (fun m => Odd m ∧ ∃ d ∈ n.divisors, d < m ∧ m < 2 * d)
  let S_odd : Finset ℕ := n.divisors.filter Odd
  have hdisj : Disjoint S_jump S_dense := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact (Finset.mem_filter.mp hm1).2.2 (Finset.mem_filter.mp hm2).2.2
  have hunion : S_jump ∪ S_dense = S_odd := by
    ext m
    simp only [S_jump, S_dense, S_odd, P, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hm, hodd, _⟩ | ⟨hm, hodd, _⟩) <;> exact ⟨hm, hodd⟩
    · rintro ⟨hm, hodd⟩
      by_cases hex : ∃ d ∈ n.divisors, d < m ∧ m < 2 * d
      · exact Or.inr ⟨hm, hodd, hex⟩
      · exact Or.inl ⟨hm, hodd, hex⟩
  have _hcard_sum : S_jump.card + S_dense.card = S_odd.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [ha_eq_jump]
  unfold A001227 A239657
  change S_jump.card = S_odd.card - S_dense.card
  omega

theorem a_odd_prime_pow (p k : ℕ) (hp : p.Prime) (ho : Odd p) : a (p ^ k) = k + 1 := by
  have hp_pos : 0 < p := hp.pos
  have hp3 : 3 ≤ p := by
    have _h2 : 2 ≤ p := hp.two_le
    have _hmod : p % 2 = 1 := (odd_iff_mod_two p).mp ho
    omega
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp_pos
  rw [conjecture_1 (p ^ k) hpk_pos]
  have hdivs : (p ^ k).divisors = (Finset.range (k + 1)).image (fun i => p ^ i) := by
    ext m
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hdvd, _⟩
      rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨i, _hik, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, _hi, rfl⟩
      exact ⟨(Nat.dvd_prime_pow hp).mpr ⟨i, by omega, rfl⟩, by omega⟩
  have hstep_pow : ∀ {i j : ℕ}, i < j → 3 * p ^ i ≤ p ^ j := by
    intro i j _hij
    have _h1 : p ^ (i + 1) ≤ p ^ j := Nat.pow_le_pow_right hp_pos (by omega : i + 1 ≤ j)
    have _h2 : 3 * p ^ i ≤ p * p ^ i := Nat.mul_le_mul_right (p ^ i) hp3
    have _h3 : p ^ (i + 1) = p * p ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hinj : Function.Injective (fun i : ℕ => p ^ i) := by
    intro i j _hij
    dsimp only at _hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      have _hpos : 0 < p ^ i := Nat.pow_pos hp_pos
      have _h3 := hstep_pow hlt
      omega
    · rfl
    · exfalso
      have _hpos : 0 < p ^ j := Nat.pow_pos hp_pos
      have _h3 := hstep_pow hgt
      omega
  have hodd_pow : ∀ i : ℕ, Odd (p ^ i) := by
    intro i
    induction i with
    | zero => exact ⟨0, rfl⟩
    | succ _i ih =>
      rcases ih with ⟨x, hx⟩
      rcases ho with ⟨y, hy⟩
      refine ⟨2 * x * y + x + y, ?_⟩
      rw [Nat.pow_succ, hx, hy]
      ring
  have hfilt_odd : (p ^ k).divisors.filter Odd = (p ^ k).divisors := by
    ext m
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hm
    rw [hdivs, Finset.mem_image] at hm
    rcases hm with ⟨i, _, rfl⟩
    exact hodd_pow i
  have h1227 : A001227 (p ^ k) = k + 1 := by
    unfold A001227
    rw [hfilt_odd, hdivs, Finset.card_image_of_injective _ hinj, Finset.card_range]
  have h239657 : A239657 (p ^ k) = 0 := by
    unfold A239657
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm_div, _, d, hd_div, _hdm, _hm2d⟩
    rw [hdivs, Finset.mem_image] at hm_div hd_div
    rcases hm_div with ⟨i, _, rfl⟩
    rcases hd_div with ⟨j, _, rfl⟩
    have _hpi_pos : 0 < p ^ i := Nat.pow_pos hp_pos
    have _hpj_pos : 0 < p ^ j := Nat.pow_pos hp_pos
    rcases lt_trichotomy j i with hji | rfl | hij
    · have _h3 := hstep_pow hji
      omega
    · omega
    · have _h3 := hstep_pow hij
      omega
  rw [h1227, h239657]
  omega

theorem conjecture_3 (n : ℕ) :
    a n = 1 + ((sortedDivisorsList n).zip (sortedDivisorsList n).tail).countP
      fun pair => pair.snd > 2 * pair.fst :=
  conjecture_2 n

section HelpersPart2

private abbrev divsList (n : ℕ) : List ℕ := n.divisors.sort (· ≤ ·)

private def divGet (n i : ℕ) : ℕ := ((divsList n)[i]?).getD 0

private lemma divGet_eq_getElem (n : ℕ) {i : ℕ} (hi : i < (divsList n).length) :
    divGet n i = (divsList n)[i]'hi := by
  simp [divGet, List.getElem?_eq_getElem hi]

private lemma divsList_pairwise_lt (n : ℕ) : List.Pairwise (· < ·) (divsList n) :=
  (Finset.sortedLT_sort n.divisors).pairwise

private lemma divsList_strictMono (n : ℕ) {i j : ℕ} (hij : i < j) (hj : j < (divsList n).length) :
    (divsList n)[i]'(Nat.lt_trans hij hj) < (divsList n)[j]'hj :=
  List.pairwise_iff_getElem.mp (divsList_pairwise_lt n) i j (Nat.lt_trans hij hj) hj hij

private lemma divsList_mono (n : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < (divsList n).length) :
    (divsList n)[i]'(Nat.lt_of_le_of_lt hij hj) ≤ (divsList n)[j]'hj := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt (divsList_strictMono n hlt hj)

private lemma divsList_mem_divisors (n : ℕ) {i : ℕ} (hi : i < (divsList n).length) :
    (divsList n)[i]'hi ∈ n.divisors :=
  (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)

private lemma divsList_pos {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i < (divsList n).length) :
    0 < (divsList n)[i]'hi :=
  Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (divsList_mem_divisors n hi)).1 hn

/-- Divisor-complement symmetry: reversing `divsList N` and mapping `d ↦ N / d` recovers `divsList N`. -/
private lemma divsList_reverse_map_div {N : ℕ} (hN : 0 < N) :
    (divsList N).reverse.map (fun d => N / d) = divsList N := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt hN
  apply eq_of_pairwise_lt_of_mem_iff
  · rw [List.pairwise_map, List.pairwise_reverse]
    refine List.Pairwise.imp_of_mem ?_ (divsList_pairwise_lt N)
    intro d₁ d₂ hd₁ hd₂ hlt
    have hd₁_dvd : d₁ ∣ N := (Nat.mem_divisors.mp ((Finset.mem_sort (· ≤ ·)).mp hd₁)).1
    have hd₂_dvd : d₂ ∣ N := (Nat.mem_divisors.mp ((Finset.mem_sort (· ≤ ·)).mp hd₂)).1
    have hmul₁ : d₁ * (N / d₁) = N := Nat.mul_div_cancel' hd₁_dvd
    have hmul₂ : d₂ * (N / d₂) = N := Nat.mul_div_cancel' hd₂_dvd
    have hq₂_pos : 0 < N / d₂ := by
      by_contra h0
      have hq0 : N / d₂ = 0 := Nat.eq_zero_of_not_pos h0
      rw [hq0, mul_zero] at hmul₂
      exact hN0 hmul₂.symm
    by_contra hle
    have hge : N / d₁ ≤ N / d₂ := Nat.le_of_not_lt hle
    nlinarith
  · exact divsList_pairwise_lt N
  · intro x
    rw [List.mem_map]
    constructor
    · rintro ⟨d, hd_rev, rfl⟩
      have hd : d ∈ N.divisors := (Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hd_rev)
      have hd_dvd : d ∣ N := (Nat.mem_divisors.mp hd).1
      exact (Finset.mem_sort (· ≤ ·)).mpr
        (Nat.mem_divisors.mpr ⟨⟨d, (Nat.div_mul_cancel hd_dvd).symm⟩, hN0⟩)
    · intro hx
      have hx_div : x ∈ N.divisors := (Finset.mem_sort (· ≤ ·)).mp hx
      have hx_dvd : x ∣ N := (Nat.mem_divisors.mp hx_div).1
      refine ⟨N / x, ?_, ?_⟩
      · rw [List.mem_reverse, Finset.mem_sort]
        exact Nat.mem_divisors.mpr ⟨⟨x, (Nat.div_mul_cancel hx_dvd).symm⟩, hN0⟩
      · have hmul : (N / x) * x = N := Nat.div_mul_cancel hx_dvd
        have hq_pos : 0 < N / x := by
          by_contra h0
          have hq0 : N / x = 0 := Nat.eq_zero_of_not_pos h0
          rw [hq0, zero_mul] at hmul
          exact hN0 hmul.symm
        calc
          N / (N / x) = ((N / x) * x) / (N / x) := by rw [hmul]
          _ = x := Nat.mul_div_cancel_left x hq_pos

private lemma divsList_mul_symm {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i < (divsList N).length) :
    (divsList N)[i]'hi *
      (divsList N)[(divsList N).length - 1 - i]'(by omega) = N := by
  have hrev := divsList_reverse_map_div hN
  have hi_map : i < ((divsList N).reverse.map (fun d => N / d)).length := by
    simp only [List.length_map, List.length_reverse]
    exact hi
  have hget : ((divsList N).reverse.map (fun d => N / d))[i]'hi_map = (divsList N)[i]'hi := by
    simp only [hrev]
  rw [List.getElem_map, List.getElem_reverse] at hget
  have hj : (divsList N).length - 1 - i < (divsList N).length := by omega
  have hd_dvd : ((divsList N)[(divsList N).length - 1 - i]'hj) ∣ N :=
    (Nat.mem_divisors.mp (divsList_mem_divisors N hj)).1
  rw [← hget]
  exact Nat.div_mul_cancel hd_dvd

private lemma divsList_mul_of_idx_sum {N : ℕ} (hN : 0 < N) {i k : ℕ}
    (hi : i < (divsList N).length) (hk : k < (divsList N).length)
    (_hsum : i + k + 1 = (divsList N).length) :
    (divsList N)[i]'hi * (divsList N)[k]'hk = N := by
  have h := divsList_mul_symm hN hi
  have hk_eq : (divsList N).length - 1 - i = k := by omega
  have hget : (divsList N)[(divsList N).length - 1 - i]'(by omega) = (divsList N)[k]'hk := by
    simp only [hk_eq]
  rwa [hget] at h

private lemma countP_eq_card_range_filter {α : Type*} (P : List α) (q : α → Bool) :
    P.countP q = ((Finset.range P.length).filter (fun i => (P[i]?).any q = true)).card := by
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add, List.length_append,
      List.length_singleton, Finset.range_add_one, Finset.filter_insert]
    have hfilt_eq :
        (Finset.range xs.length).filter (fun i => ((xs ++ [x])[i]?).any q = true) =
        (Finset.range xs.length).filter (fun i => (xs[i]?).any q = true) := by
      refine Finset.filter_congr fun i hi => ?_
      rw [List.getElem?_append_left (Finset.mem_range.mp hi)]
    have hlast_get : ((xs ++ [x])[xs.length]?).any q = q x := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have hnotmem : xs.length ∉ (Finset.range xs.length).filter (fun i => (xs[i]?).any q = true) := by
      intro hm
      exact (Nat.lt_irrefl xs.length) (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    rw [hfilt_eq, hlast_get]
    cases q x
    · simp [ih]
    · simp [Finset.card_insert_of_notMem hnotmem, ih]

private lemma consecutive_pred_iff_jump (N : ℕ) {i : ℕ} (hi : i + 1 < (divsList N).length) :
    (Odd ((divsList N)[i + 1]'hi) ∧ (divsList N)[i + 1]'hi ≥ 2 * (divsList N)[i]'(by omega)) ↔
      2 * (divsList N)[i]'(by omega) < (divsList N)[i + 1]'hi := by
  have hi0 : i < (divsList N).length := by omega
  set d₀ := (divsList N)[i]'hi0
  set d₁ := (divsList N)[i + 1]'hi
  constructor
  · rintro ⟨⟨_r, _hr⟩, _hge⟩
    omega
  · intro hgt
    refine ⟨?_, Nat.le_of_lt hgt⟩
    by_contra hnot_odd
    have heven : Even d₁ := Nat.not_odd_iff_even.mp hnot_odd
    rcases heven with ⟨m, _hm⟩
    have hm2 : d₁ = 2 * m := by omega
    have hd₀_lt_m : d₀ < m := by omega
    have hm_lt_d₁ : m < d₁ := by omega
    have hd₁_div : d₁ ∈ N.divisors := divsList_mem_divisors N hi
    have hN0 : N ≠ 0 := (Nat.mem_divisors.mp hd₁_div).2
    have hm_dvd_N : m ∣ N := dvd_trans ⟨2, by rw [hm2, mul_comm]⟩ (Nat.mem_divisors.mp hd₁_div).1
    have hm_mem : m ∈ divsList N :=
      (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_divisors.mpr ⟨hm_dvd_N, hN0⟩)
    obtain ⟨j, hj, hmj⟩ := List.mem_iff_getElem.mp hm_mem
    rcases (by omega : j ≤ i ∨ i + 1 ≤ j) with hj_le | hj_ge
    · have hle := divsList_mono N hj_le hi0
      rw [hmj] at hle
      exact absurd hle (not_le.mpr hd₀_lt_m)
    · have hge := divsList_mono N hj_ge hj
      rw [hmj] at hge
      exact absurd hge (not_le.mpr hm_lt_d₁)

private def jumpSet (N : ℕ) : Finset ℕ :=
  (Finset.range ((divsList N).length - 1)).filter (fun i =>
    2 * divGet N i < divGet N (i + 1))

private lemma a_eq_one_add_card_jumpSet (N : ℕ) :
    a N = 1 + (jumpSet N).card := by
  dsimp only [a, jumpSet]
  congr 1
  rw [countP_eq_card_range_filter]
  set L := divsList N
  set P := List.zip L L.tail
  have hlen : P.length = L.length - 1 := by
    simp only [P, List.length_zip, List.length_tail]
    omega
  rw [hlen]
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  have _hi_sub : i < L.length - 1 := Finset.mem_range.mp hi
  have hi_P : i < P.length := by omega
  have hi1 : i + 1 < L.length := by omega
  have hi0 : i < L.length := by omega
  have hP_get : P[i]? = some (L[i]'hi0, L[i + 1]'hi1) := by
    rw [List.getElem?_eq_getElem hi_P]
    simp only [P, List.getElem_zip, List.getElem_tail]
  rw [hP_get, divGet_eq_getElem N hi0, divGet_eq_getElem N hi1]
  simp only [Option.any_some, decide_eq_true_eq]
  exact consecutive_pred_iff_jump N hi1

private lemma mem_jumpSet_symm {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i ∈ jumpSet N) :
    (divsList N).length - 2 - i ∈ jumpSet N := by
  have hi_mem := Finset.mem_filter.mp hi
  have _hi_lt : i < (divsList N).length - 1 := Finset.mem_range.mp hi_mem.1
  have hi1 : i + 1 < (divsList N).length := by omega
  have hi0 : i < (divsList N).length := by omega
  have hjump : 2 * (divsList N)[i]'hi0 < (divsList N)[i + 1]'hi1 := by
    have h := hi_mem.2
    rwa [divGet_eq_getElem N hi0, divGet_eq_getElem N hi1] at h
  set j := (divsList N).length - 2 - i
  have hj_lt : j < (divsList N).length - 1 := by omega
  have hj1 : j + 1 < (divsList N).length := by omega
  have hj0 : j < (divsList N).length := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ?_⟩
  rw [divGet_eq_getElem N hj0, divGet_eq_getElem N hj1]
  have hmul₀ : (divsList N)[i]'hi0 * (divsList N)[j + 1]'hj1 = N :=
    divsList_mul_of_idx_sum hN hi0 hj1 (by omega)
  have hmul₁ : (divsList N)[i + 1]'hi1 * (divsList N)[j]'hj0 = N :=
    divsList_mul_of_idx_sum hN hi1 hj0 (by omega)
  have hpos_i : 0 < (divsList N)[i]'hi0 := divsList_pos hN hi0
  have hpos_j : 0 < (divsList N)[j]'hj0 := divsList_pos hN hj0
  by_contra hnot
  have hle : (divsList N)[j + 1]'hj1 ≤ 2 * (divsList N)[j]'hj0 := Nat.le_of_not_lt hnot
  nlinarith

private lemma even_card_of_fpf_involution (S : Finset ℕ) (σ : ℕ → ℕ)
    (hclosed : ∀ x ∈ S, σ x ∈ S)
    (hinv : ∀ x ∈ S, σ (σ x) = x)
    (hfpf : ∀ x ∈ S, σ x ≠ x) :
    Even S.card := by
  let S_lt := S.filter (fun x => x < σ x)
  let S_gt := S.filter (fun x => σ x < x)
  have hsplit : S = S_lt ∪ S_gt := by
    ext x
    simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      have hne := hfpf x hx
      rcases Nat.lt_trichotomy x (σ x) with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact absurd h.symm hne
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have _h₁ := (Finset.mem_filter.mp hx₁).2
    have _h₂ := (Finset.mem_filter.mp hx₂).2
    omega
  have himg : S_lt.image σ = S_gt := by
    ext y
    simp only [S_lt, S_gt, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      refine ⟨hclosed x hx, ?_⟩
      rw [hinv x hx]
      exact hlt
    · rintro ⟨hy, hgt⟩
      refine ⟨σ y, ⟨hclosed y hy, ?_⟩, hinv y hy⟩
      rw [hinv y hy]
      exact hgt
  have hinj : ∀ x ∈ S_lt, ∀ y ∈ S_lt, σ x = σ y → x = y := by
    intro x hx y hy hxy
    have hxS := (Finset.mem_filter.mp hx).1
    have hyS := (Finset.mem_filter.mp hy).1
    calc
      x = σ (σ x) := (hinv x hxS).symm
      _ = σ (σ y) := by rw [hxy]
      _ = y := hinv y hyS
  have hcard_eq : S_gt.card = S_lt.card := by
    rw [← himg, Finset.card_image_of_injOn]
    intro x hx y hy hxy
    exact hinj x hx y hy hxy
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_eq]
  exact ⟨S_lt.card, rfl⟩

private lemma odd_a_of_no_central_jump {N : ℕ} (hN : 0 < N)
    (hno_fix : ∀ (i : ℕ) (hi : i + 1 < (divsList N).length),
      (divsList N)[i]'(by omega) * (divsList N)[i + 1]'hi = N →
      ¬ (2 * (divsList N)[i]'(by omega) < (divsList N)[i + 1]'hi)) :
    Odd (a N) := by
  rw [a_eq_one_add_card_jumpSet]
  have heven : Even (jumpSet N).card := by
    refine even_card_of_fpf_involution (jumpSet N) (fun i => (divsList N).length - 2 - i)
      (fun i hi => mem_jumpSet_symm hN hi) ?_ ?_
    · intro i hi
      have _hi_lt : i < (divsList N).length - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega
    · intro i hi _heq
      have hi_mem := Finset.mem_filter.mp hi
      have _hi_lt : i < (divsList N).length - 1 := Finset.mem_range.mp hi_mem.1
      have hi1 : i + 1 < (divsList N).length := by omega
      have hi0 : i < (divsList N).length := by omega
      have hjump : 2 * (divsList N)[i]'hi0 < (divsList N)[i + 1]'hi1 := by
        have h := hi_mem.2
        rwa [divGet_eq_getElem N hi0, divGet_eq_getElem N hi1] at h
      have hmul : (divsList N)[i]'hi0 * (divsList N)[i + 1]'hi1 = N :=
        divsList_mul_of_idx_sum hN hi0 hi1 (by omega)
      exact hno_fix i hi1 hmul hjump
  rcases heven with ⟨t, _ht⟩
  exact ⟨t, by omega⟩

end HelpersPart2

theorem conjecture_4 (n : ℕ) (hn : 0 < n) : Odd (a (n ^ 2)) := by
  have hN : 0 < n ^ 2 := Nat.pow_pos hn
  refine odd_a_of_no_central_jump hN (fun i hi hmul _ => ?_)
  have hn_dvd : n ∣ n ^ 2 := ⟨n, sq n⟩
  have hn_mem : n ∈ divsList (n ^ 2) :=
    (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_divisors.mpr ⟨hn_dvd, Nat.ne_of_gt hN⟩)
  obtain ⟨j, hj, hnj⟩ := List.mem_iff_getElem.mp hn_mem
  have hi0 : i < (divsList (n ^ 2)).length := by omega
  have hlt_adj : (divsList (n ^ 2))[i]'hi0 < (divsList (n ^ 2))[i + 1]'hi :=
    divsList_strictMono (n ^ 2) (by omega) hi
  rcases (by omega : j ≤ i ∨ i + 1 ≤ j) with hj_le | hj_ge
  · have hle := divsList_mono (n ^ 2) hj_le hi0
    rw [hnj] at hle
    nlinarith
  · have hge := divsList_mono (n ^ 2) hj_ge hj
    rw [hnj] at hge
    nlinarith

theorem conjecture_5 (n : ℕ) (hn : 0 < n) : Odd (a (n * (2 * n - 1))) := by
  set N := n * (2 * n - 1)
  have h2n1_pos : 0 < 2 * n - 1 := by omega
  have hN : 0 < N := Nat.mul_pos hn h2n1_pos
  refine odd_a_of_no_central_jump hN (fun i hi hmul _hjump => ?_)
  have hi0 : i < (divsList N).length := by omega
  set d₀ := (divsList N)[i]'hi0
  set d₁ := (divsList N)[i + 1]'hi
  have _hlt_adj : d₀ < d₁ := divsList_strictMono N (by omega) hi
  have _hmul' : d₀ * d₁ = n * (2 * n - 1) := hmul
  have h2n1_mem : 2 * n - 1 ∈ divsList N :=
    (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_divisors.mpr ⟨⟨n, mul_comm _ _⟩, Nat.ne_of_gt hN⟩)
  obtain ⟨j, hj, h2n1_j⟩ := List.mem_iff_getElem.mp h2n1_mem
  rcases (by omega : j ≤ i ∨ i + 1 ≤ j) with hj_le | hj_ge
  · have _hle : 2 * n - 1 ≤ d₀ := by
      have h := divsList_mono N hj_le hi0
      rwa [h2n1_j] at h
    have hd₀_ge : n ≤ d₀ := by omega
    have hd₁_ge : 2 * n ≤ d₁ := by omega
    have _hprod : n * (2 * n) ≤ d₀ * d₁ := Nat.mul_le_mul hd₀_ge hd₁_ge
    have _hrhs : n * (2 * n - 1) + n = n * (2 * n) := by
      have h1 : (2 * n - 1) + 1 = 2 * n := by omega
      calc
        n * (2 * n - 1) + n = n * ((2 * n - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = n * (2 * n) := by rw [h1]
    omega
  · have hge : d₁ ≤ 2 * n - 1 := by
      have h := divsList_mono N hj_ge hj
      rwa [h2n1_j] at h
    have hn_mem : n ∈ divsList N :=
      (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_divisors.mpr ⟨⟨2 * n - 1, rfl⟩, Nat.ne_of_gt hN⟩)
    obtain ⟨r, hr, hn_r⟩ := List.mem_iff_getElem.mp hn_mem
    rcases (by omega : r ≤ i ∨ i + 1 ≤ r) with hr_le | hr_ge
    · have _hr_le_val : n ≤ d₀ := by
        have h := divsList_mono N hr_le hi0
        rwa [hn_r] at h
      omega
    · have _hr_ge_val : d₁ ≤ n := by
        have h := divsList_mono N hr_ge hr
        rwa [hn_r] at h
      have hd₀_lt_n : d₀ + 1 ≤ n := by omega
      have _hprod : (d₀ + 1) * (2 * n - 1) ≤ n * (2 * n - 1) :=
        Nat.mul_le_mul_right (2 * n - 1) hd₀_lt_n
      have _hlhs : d₀ * d₁ + d₁ ≤ (d₀ + 1) * (2 * n - 1) := by
        calc
          d₀ * d₁ + d₁ = (d₀ + 1) * d₁ := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ (d₀ + 1) * (2 * n - 1) := Nat.mul_le_mul_left (d₀ + 1) hge
      omega

theorem observation_carmichael (k : ℕ) (hk : IsCarmichael k) : 3 ≤ a k := by
  have hpsp1 : k.FermatPsp 1 := hk 1 le_rfl (Nat.coprime_one_right k)
  have hnot_prime : ¬ k.Prime := hpsp1.2.1
  have _hk_gt1 : 1 < k := hpsp1.2.2
  have _hk_ne2 : k ≠ 2 := fun h => hnot_prime (h ▸ Nat.prime_two)
  have _hk_ge3 : 3 ≤ k := by omega
  have hk_odd : Odd k := by
    by_contra hnot_odd
    have hk_even : Even k := Nat.not_odd_iff_even.mp hnot_odd
    rcases hk_even with ⟨t, _ht⟩
    have _ht2 : 2 ≤ t := by omega
    have hcop : k.Coprime (k - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd k (k - 1) ∣ k := Nat.gcd_dvd_left k (k - 1)
      have hd2 : Nat.gcd k (k - 1) ∣ k - 1 := Nat.gcd_dvd_right k (k - 1)
      have hd_sub : Nat.gcd k (k - 1) ∣ k - (k - 1) := Nat.dvd_sub hd1 hd2
      have hsub1 : k - (k - 1) = 1 := by omega
      rw [hsub1] at hd_sub
      exact Nat.dvd_one.mp hd_sub
    have hminus : k ∣ (k - 1) ^ (k - 1) - 1 := (hk (k - 1) (by omega) hcop).1
    have he_odd : Odd (k - 1) := ⟨t - 1, by omega⟩
    have hplus : k ∣ (k - 1) ^ (k - 1) + 1 := by
      have h := he_odd.nat_add_dvd_pow_add_pow (k - 1) 1
      have hbase : k - 1 + 1 = k := by omega
      rwa [hbase, one_pow] at h
    have _hpow_ge1 : 1 ≤ (k - 1) ^ (k - 1) := Nat.one_le_pow (k - 1) (k - 1) (by omega)
    have hdvd2 : k ∣ ((k - 1) ^ (k - 1) + 1) - ((k - 1) ^ (k - 1) - 1) :=
      Nat.dvd_sub hplus hminus
    have hdiff2 : ((k - 1) ^ (k - 1) + 1) - ((k - 1) ^ (k - 1) - 1) = 2 := by omega
    rw [hdiff2] at hdvd2
    have _hle2 : k ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    omega
  set p := k.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ k := Nat.minFac_dvd k
  have _hp_ne2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hp_dvd
    rcases hk_odd with ⟨_u, _hu⟩
    rcases hp_dvd with ⟨_v, _hv⟩
    omega
  have _hp_ge3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hp_le_k : p ≤ k := Nat.le_of_dvd (by omega) hp_dvd
  have hp_ne_k : p ≠ k := fun hpk => hnot_prime (hpk ▸ hp_prime)
  have _hp_lt_k : p < k := Nat.lt_of_le_of_ne hp_le_k hp_ne_k
  have _hcard3 : 3 ≤ (divsList k).length := by
    rw [divsList, Finset.length_sort]
    have hsub : ({1, p, k} : Finset ℕ) ⊆ k.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors.mpr ⟨hp_dvd, by omega⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hcard_triple : ({1, p, k} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [← hcard_triple]
    exact Finset.card_le_card hsub
  have h0_lt : 0 < (divsList k).length := by omega
  have h1_lt : 1 < (divsList k).length := by omega
  have _hL0_eq1 : (divsList k)[0]'h0_lt = 1 := by
    have h1_mem : 1 ∈ divsList k :=
      (Finset.mem_sort (· ≤ ·)).mpr (Nat.one_mem_divisors.mpr (by omega))
    obtain ⟨j, hj, h1j⟩ := List.mem_iff_getElem.mp h1_mem
    have _hle1 : (divsList k)[0]'h0_lt ≤ 1 := by
      have h := divsList_mono k (Nat.zero_le j) hj
      rwa [h1j] at h
    have _hpos0 : 0 < (divsList k)[0]'h0_lt := divsList_pos (by omega) h0_lt
    omega
  have _hL1_ge_p : p ≤ (divsList k)[1]'h1_lt := by
    have _h01 : (divsList k)[0]'h0_lt < (divsList k)[1]'h1_lt :=
      divsList_strictMono k (by omega) h1_lt
    have hL1_ge2 : 2 ≤ (divsList k)[1]'h1_lt := by omega
    have hL1_dvd : ((divsList k)[1]'h1_lt) ∣ k :=
      (Nat.mem_divisors.mp (divsList_mem_divisors k h1_lt)).1
    exact Nat.minFac_le_of_dvd hL1_ge2 hL1_dvd
  have h0_jump : 0 ∈ jumpSet k := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.zero_add, divGet_eq_getElem k h0_lt, divGet_eq_getElem k h1_lt]
    omega
  have hlast_jump : (divsList k).length - 2 - 0 ∈ jumpSet k :=
    mem_jumpSet_symm (by omega) h0_jump
  have htwo_sub : ({0, (divsList k).length - 2} : Finset ℕ) ⊆ jumpSet k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0_jump
    · simpa using hlast_jump
  have htwo_card : ({0, (divsList k).length - 2} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp only [Finset.mem_singleton]
    omega
  have _hjump_ge2 : 2 ≤ (jumpSet k).card := by
    rw [← htwo_card]
    exact Finset.card_le_card htwo_sub
  rw [a_eq_one_add_card_jumpSet]
  omega

end OeisA237271

#print axioms OeisA237271.conjecture_1
#print axioms OeisA237271.conjecture_2
#print axioms OeisA237271.conjecture_3
#print axioms OeisA237271.conjecture_4
#print axioms OeisA237271.conjecture_5
#print axioms OeisA237271.a_odd_prime_pow
#print axioms OeisA237271.observation_carmichael
