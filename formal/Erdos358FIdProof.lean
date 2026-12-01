import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdos Problem 358 — `Erdos358.f_id` (Sylvester's Theorem)

Upstream target: `google-deepmind/formal-conjectures`
`FormalConjectures/ErdosProblems/358.lean` (sha `4e1a746085287f417a5ad26f299a354f92af33a3`).
Proves that when `A = id`, `f id n` (the number of representations of `n` as a sum of
consecutive positive integers) equals `#{d ∈ n.divisors | Odd d}`.
-/

namespace Erdos358

open Finset

def intervalRepresentations (A : ℕ → ℕ) (n : ℕ) : Set (ℕ × ℕ) :=
  {(u, v) | 0 < u ∧ 0 < v ∧ n = ∑ i ∈ Icc u v, A i}

noncomputable def f (A : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card (intervalRepresentations A n)

private lemma two_mul_sum_Icc (u v : ℕ) (huv : u ≤ v) :
    2 * ∑ i ∈ Icc u v, i = (v - u + 1) * (u + v) := by
  induction v, huv using Nat.le_induction with
  | base =>
    simp
    ring
  | succ k hk ih =>
    have hnotmem : k + 1 ∉ Icc u k := by simp
    have hIcc : Icc u (k + 1) = insert (k + 1) (Icc u k) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert hnotmem, mul_add, ih]
    have h1 : k + 1 - u = (k - u) + 1 := by omega
    have h2 : u + (k - u) = k := by omega
    rw [h1]
    nlinarith

private lemma intervalRepresentations_id_zero_infinite :
    Infinite (intervalRepresentations id 0) := by
  refine Infinite.of_injective
    (fun k : ℕ => (⟨(k + 2, 1), ?_⟩ : intervalRepresentations id 0)) ?_
  · refine ⟨by omega, by omega, ?_⟩
    simp
  · intro a b hab
    have := congrArg (fun p : intervalRepresentations id 0 => p.1.1) hab
    dsimp at this
    omega

private lemma f_id_zero : f id 0 = #{d ∈ (0 : ℕ).divisors | Odd d} := by
  have : Infinite (intervalRepresentations id 0) := intervalRepresentations_id_zero_infinite
  rw [f, Nat.card_eq_zero_of_infinite]
  simp

private lemma f_id_pos (n : ℕ) (hn : 0 < n) :
    f id n = #{d ∈ n.divisors | Odd d} := by
  classical
  let S := intervalRepresentations id n
  let T : Finset ℕ := {d ∈ n.divisors | Odd d}
  have h_le : ∀ {u v : ℕ}, (u, v) ∈ S → u ≤ v := by
    intro u v h
    by_contra hlt
    have hemp : Icc u v = ∅ := by
      ext x
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    have hsum := h.2.2
    simp [hemp] at hsum
    omega
  let toFun : S → T := fun ⟨⟨u, v⟩, h⟩ =>
    let a := v - u + 1
    let b := u + v
    have huv : u ≤ v := h_le h
    have hprod : a * b = 2 * n := by
      dsimp only [a, b]
      rw [← two_mul_sum_Icc u v huv]
      exact congrArg (2 * ·) h.2.2.symm
    have hpar : a + b = 2 * v + 1 := by omega
    if ha : Odd a then
      ⟨a, by
        rw [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨?_, by omega⟩, ha⟩
        obtain ⟨ka, hka⟩ := ha
        have hb_even : b % 2 = 0 := by omega
        refine ⟨b / 2, ?_⟩
        have : 2 * (a * (b / 2)) = 2 * n := by
          have hb2 : 2 * (b / 2) = b := by omega
          calc 2 * (a * (b / 2)) = a * (2 * (b / 2)) := by ring
            _ = a * b := by rw [hb2]
            _ = 2 * n := hprod
        omega⟩
    else
      ⟨b, by
        rw [Finset.mem_filter, Nat.mem_divisors]
        have ha_even : a % 2 = 0 := by
          rw [Nat.odd_iff] at ha
          omega
        have hb_odd : Odd b := by
          rw [Nat.odd_iff]
          omega
        refine ⟨⟨?_, by omega⟩, hb_odd⟩
        refine ⟨a / 2, ?_⟩
        have : 2 * (b * (a / 2)) = 2 * n := by
          have ha2 : 2 * (a / 2) = a := by omega
          calc 2 * (b * (a / 2)) = (2 * (a / 2)) * b := by ring
            _ = a * b := by rw [ha2]
            _ = 2 * n := hprod
        omega⟩
  let invFun : T → S := fun ⟨d, hd⟩ =>
    let q := n / d
    let a := min d (2 * q)
    let b := max d (2 * q)
    let u := (b - a + 1) / 2
    let v := (a + b - 1) / 2
    ⟨(u, v), by
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdvd, _⟩, hodd⟩ := hd
      have hdq : d * q = n := Nat.mul_div_cancel' hdvd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with hq0 | hqp
        · rw [hq0, mul_zero] at hdq; omega
        · exact hqp
      have hab_mul : a * b = 2 * n := by
        dsimp only [a, b]
        rcases le_total d (2 * q) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          nlinarith [hdq]
        · rw [min_eq_right hle, max_eq_left hle]
          nlinarith [hdq]
      have hab_add : a + b = d + 2 * q := by
        dsimp only [a, b]
        rcases le_total d (2 * q) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
        · rw [min_eq_right hle, max_eq_left hle]; omega
      have hd_mod : d % 2 = 1 := Nat.odd_iff.mp hodd
      have hab_lt : a < b := by
        dsimp only [a, b]
        have hne : d ≠ 2 * q := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hlt
        · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact hgt
      have hab_odd : (a + b) % 2 = 1 := by omega
      have hu_pos : 0 < u := by dsimp only [u]; omega
      have huv : u ≤ v := by dsimp only [u, v]; omega
      have hv_pos : 0 < v := by omega
      have hva : v - u + 1 = a := by dsimp only [u, v]; omega
      have hvb : u + v = b := by dsimp only [u, v]; omega
      refine ⟨hu_pos, hv_pos, ?_⟩
      have h2 := two_mul_sum_Icc u v huv
      rw [hva, hvb, hab_mul] at h2
      dsimp only [id]
      omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨⟨u, v⟩, h⟩
    apply Subtype.ext
    have huv : u ≤ v := h_le h
    have hu_pos : 0 < u := h.1
    have hprod : (v - u + 1) * (u + v) = 2 * n := by
      rw [← two_mul_sum_Icc u v huv]
      exact congrArg (2 * ·) h.2.2.symm
    have hlt : v - u + 1 < u + v := by omega
    dsimp only [invFun, toFun]
    split_ifs with ha
    · have hq : 2 * (n / (v - u + 1)) = u + v := by
        have ha_pos : 0 < v - u + 1 := by omega
        have hmod : (u + v) % 2 = 0 := by
          rw [Nat.odd_iff] at ha
          omega
        have hdiv : (v - u + 1) * ((u + v) / 2) = n := by
          have : 2 * ((v - u + 1) * ((u + v) / 2)) = 2 * n := by
            have h2 : 2 * ((u + v) / 2) = u + v := by omega
            calc 2 * ((v - u + 1) * ((u + v) / 2)) = (v - u + 1) * (2 * ((u + v) / 2)) := by ring
              _ = (v - u + 1) * (u + v) := by rw [h2]
              _ = 2 * n := hprod
          omega
        have : n / (v - u + 1) = (u + v) / 2 := by
          rw [← hdiv, Nat.mul_div_cancel_left _ ha_pos]
        omega
      rw [hq, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      ext <;> dsimp <;> omega
    · have hq : 2 * (n / (u + v)) = v - u + 1 := by
        have hb_pos : 0 < u + v := by omega
        have hmod : (v - u + 1) % 2 = 0 := by
          rw [Nat.odd_iff] at ha
          omega
        have hdiv : (u + v) * ((v - u + 1) / 2) = n := by
          have : 2 * ((u + v) * ((v - u + 1) / 2)) = 2 * n := by
            have h2 : 2 * ((v - u + 1) / 2) = v - u + 1 := by omega
            calc 2 * ((u + v) * ((v - u + 1) / 2)) = (2 * ((v - u + 1) / 2)) * (u + v) := by ring
              _ = (v - u + 1) * (u + v) := by rw [h2]
              _ = 2 * n := hprod
          omega
        have : n / (u + v) = (v - u + 1) / 2 := by
          rw [← hdiv, Nat.mul_div_cancel_left _ hb_pos]
        omega
      rw [hq, min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
      ext <;> dsimp <;> omega
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨d, hd⟩
    apply Subtype.ext
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hodd⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
    have hq_pos : 0 < n / d := by
      have hdq : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      rcases Nat.eq_zero_or_pos (n / d) with hq0 | hqp
      · rw [hq0, mul_zero] at hdq; omega
      · exact hqp
    have hd_mod : d % 2 = 1 := Nat.odd_iff.mp hodd
    dsimp only [toFun, invFun]
    have hne : d ≠ 2 * (n / d) := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : min d (2 * (n / d)) = d := min_eq_left (le_of_lt hlt)
      have hmax : max d (2 * (n / d)) = 2 * (n / d) := max_eq_right (le_of_lt hlt)
      have hva : (min d (2 * (n / d)) + max d (2 * (n / d)) - 1) / 2 -
          (max d (2 * (n / d)) - min d (2 * (n / d)) + 1) / 2 + 1 = d := by
        rw [hmin, hmax]; omega
      split_ifs with ha
      · exact hva
      · exfalso; rw [hva] at ha; exact ha hodd
    · have hmin : min d (2 * (n / d)) = 2 * (n / d) := min_eq_right (le_of_lt hgt)
      have hmax : max d (2 * (n / d)) = d := max_eq_left (le_of_lt hgt)
      have hva : (min d (2 * (n / d)) + max d (2 * (n / d)) - 1) / 2 -
          (max d (2 * (n / d)) - min d (2 * (n / d)) + 1) / 2 + 1 = 2 * (n / d) := by
        rw [hmin, hmax]; omega
      have hvb : (max d (2 * (n / d)) - min d (2 * (n / d)) + 1) / 2 +
          (min d (2 * (n / d)) + max d (2 * (n / d)) - 1) / 2 = d := by
        rw [hmin, hmax]; omega
      split_ifs with ha
      · exfalso; rw [hva, Nat.odd_iff] at ha; omega
      · exact hvb
  let e : S ≃ T := ⟨toFun, invFun, hleft, hright⟩
  rw [f]
  change Nat.card S = T.card
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem f_id : f id = fun n => #{d ∈ n.divisors | Odd d} := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact f_id_zero
  · exact f_id_pos n hn

#print axioms f_id

end Erdos358
