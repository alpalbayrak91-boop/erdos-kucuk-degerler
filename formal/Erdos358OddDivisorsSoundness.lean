/-!
# Erdos Problem 358 (`Erdos358.f_id`) — Universal Lean 4 Proof

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: SAAT-mahokardas1-202612040435 (KONU-3-LEAN4-META-DENETIM)
Upstream target: google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/358.lean
  (blob SHA: 4e1a746085287f417a5ad26f299a354f92af33a3)

## What this file proves
- Proves `Erdos358.f_id : f id = fun n ↦ #{d ∈ n.divisors | Odd d}` universally for all `n : ℕ`,
  using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`.
- Explicitly handles the `n = 0` boundary case where `intervalRepresentations id 0` is infinite
  (via `k ↦ (k + 2, 1)` giving empty `Finset.Icc`) and `Nat.card_eq_zero_of_infinite` matches
  `Nat.divisors_zero`.
- For `n > 0`, constructs an explicit equivalence `intervalRepresentations id n ≃ {d ∈ n.divisors | Odd d}`
  via `2 * ∑ i ∈ Icc u v, i = (v - u + 1) * (u + v)`.

## What this file does NOT prove
- Does NOT prove the open conjectures in `358.lean` (`erdos_358.variants.prime_set`,
  `erdos_358.variants.prime_set_density_representation`) or Tao's `erdos_358.parts.i/ii`.
- Uses narrow Mathlib imports (`Mathlib.NumberTheory.Divisors`, `Mathlib.SetTheory.Cardinal.Finite`)
  compatible with `import Mathlib` in upstream `358.lean`.
-/

import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite

open Finset

namespace Erdos358

def intervalRepresentations (A : ℕ → ℕ) (n : ℕ) : Set (ℕ × ℕ) :=
  {(u, v) | 0 < u ∧ 0 < v ∧ n = ∑ i ∈ Icc u v, A i}

noncomputable def f (A : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card (intervalRepresentations A n)

private lemma two_mul_sum_Icc (u v : ℕ) (h : u ≤ v) :
    2 * ∑ i ∈ Icc u v, i = (v - u + 1) * (u + v) := by
  induction v, h using Nat.le_induction with
  | base =>
    simp
    omega
  | succ k huk ih =>
    have hIcc : Icc u (k + 1) = insert (k + 1) (Icc u k) := by
      ext x
      simp
      omega
    have hmem : k + 1 ∉ Icc u k := by simp
    rw [hIcc, Finset.sum_insert hmem, mul_add, ih]
    have hsub : k + 1 - u = k - u + 1 := by omega
    rw [hsub]
    have h1 : (k - u + 1 + 1) * (u + (k + 1)) =
        (k - u + 1) * (u + k) + (k - u + 1) + (u + (k + 1)) := by
      rw [add_mul, one_mul, show u + (k + 1) = (u + k) + 1 by omega, mul_add, mul_one]
    rw [h1]
    omega

theorem f_id : f id = fun n ↦ #{d ∈ n.divisors | Odd d} := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Infinite (intervalRepresentations id 0) := by
      refine Infinite.of_injective (fun k : ℕ ↦ ⟨(k + 2, 1), ?_⟩) ?_
      · simp only [intervalRepresentations, Set.mem_ofPred_eq]
        refine ⟨by omega, by omega, ?_⟩
        simp
      · intro a b hab
        have h1 : a + 2 = b + 2 := congrArg (fun x ↦ x.1.1) hab
        omega
    rw [f, Nat.card_eq_zero_of_infinite]
    simp
  · have hodd_iff : ∀ x : ℕ, Odd x ↔ x % 2 = 1 :=
      fun x ↦ ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ ⟨x / 2, by omega⟩⟩
    have hrepr : ∀ {u v : ℕ}, (u, v) ∈ intervalRepresentations id n →
        0 < u ∧ u ≤ v ∧ 2 * n = (v - u + 1) * (u + v) := by
      intro u v hmem
      simp only [intervalRepresentations, Set.mem_ofPred_eq, id_eq] at hmem
      rcases hmem with ⟨hu, hv, hsum⟩
      have huv : u ≤ v := by
        by_contra hlt
        have hmt : Icc u v = ∅ := by
          ext x
          simp
          omega
        rw [hmt, Finset.sum_empty] at hsum
        omega
      refine ⟨hu, huv, ?_⟩
      rw [hsum]
      exact two_mul_sum_Icc u v huv
    let e : intervalRepresentations id n ≃ {d ∈ n.divisors | Odd d} :=
      { toFun := fun ⟨⟨u, v⟩, hx⟩ ↦
          ⟨if Odd (v - u + 1) then v - u + 1 else u + v, by
            rcases hrepr hx with ⟨hu, huv, hprod⟩
            rw [Finset.mem_filter, Nat.mem_divisors]
            split_ifs with hodd
            · refine ⟨⟨?_, by omega⟩, hodd⟩
              have hb_even : (u + v) % 2 = 0 := by
                have ha := (hodd_iff (v - u + 1)).mp hodd
                omega
              refine ⟨(u + v) / 2, ?_⟩
              have hb : u + v = 2 * ((u + v) / 2) := by omega
              have h2 : 2 * n = 2 * ((v - u + 1) * ((u + v) / 2)) := by
                calc 2 * n = (v - u + 1) * (u + v) := hprod
                  _ = (v - u + 1) * (2 * ((u + v) / 2)) := congrArg ((v - u + 1) * ·) hb
                  _ = 2 * ((v - u + 1) * ((u + v) / 2)) := by rw [mul_left_comm]
              omega
            · have ha_even : (v - u + 1) % 2 = 0 := by
                have := (hodd_iff (v - u + 1)).not.mp hodd
                omega
              have hb_odd : Odd (u + v) := (hodd_iff (u + v)).mpr (by omega)
              refine ⟨⟨?_, by omega⟩, hb_odd⟩
              refine ⟨(v - u + 1) / 2, ?_⟩
              have ha : v - u + 1 = 2 * ((v - u + 1) / 2) := by omega
              have h2 : 2 * n = 2 * ((u + v) * ((v - u + 1) / 2)) := by
                calc 2 * n = (v - u + 1) * (u + v) := hprod
                  _ = (2 * ((v - u + 1) / 2)) * (u + v) := congrArg (· * (u + v)) ha
                  _ = 2 * ((u + v) * ((v - u + 1) / 2)) := by rw [mul_assoc, mul_comm ((v - u + 1) / 2)]
              omega⟩
        invFun := fun ⟨d, hy⟩ ↦
          let q := 2 * n / d
          let k := min d q
          let m := max d q
          ⟨((m - k + 1) / 2, (m + k - 1) / 2), by
            rw [Finset.mem_filter, Nat.mem_divisors] at hy
            rcases hy with ⟨⟨⟨c, hc⟩, _⟩, hd_odd⟩
            have hd_pos : 0 < d := by
              by_contra h0
              have : d = 0 := by omega
              rw [this, zero_mul] at hc
              omega
            have hq_eq : 2 * n / d = 2 * c := by
              rw [hc, show 2 * (d * c) = d * (2 * c) by rw [mul_left_comm], Nat.mul_div_cancel_left _ hd_pos]
            have hc_pos : 0 < c := by
              by_contra h0
              have : c = 0 := by omega
              rw [this, mul_zero] at hc
              omega
            have hd_mod : d % 2 = 1 := (hodd_iff d).mp hd_odd
            dsimp only [q, k, m]
            rw [hq_eq]
            have hkm_par : (max d (2 * c) - min d (2 * c)) % 2 = 1 ∧
                0 < min d (2 * c) ∧ min d (2 * c) < max d (2 * c) := by
              rcases le_total d (2 * c) with hle | hle
              · rw [min_eq_left hle, max_eq_right hle]
                omega
              · rw [min_eq_right hle, max_eq_left hle]
                omega
            have hu_pos : 0 < (max d (2 * c) - min d (2 * c) + 1) / 2 := by omega
            have hv_pos : 0 < (max d (2 * c) + min d (2 * c) - 1) / 2 := by omega
            have huv : (max d (2 * c) - min d (2 * c) + 1) / 2 ≤
                (max d (2 * c) + min d (2 * c) - 1) / 2 := by omega
            simp only [intervalRepresentations, Set.mem_ofPred_eq, id_eq]
            refine ⟨hu_pos, hv_pos, ?_⟩
            have hsum2 := two_mul_sum_Icc _ _ huv
            have hdiff : (max d (2 * c) + min d (2 * c) - 1) / 2 -
                (max d (2 * c) - min d (2 * c) + 1) / 2 + 1 = min d (2 * c) := by omega
            have hadd : (max d (2 * c) - min d (2 * c) + 1) / 2 +
                (max d (2 * c) + min d (2 * c) - 1) / 2 = max d (2 * c) := by omega
            have hkm_mul : min d (2 * c) * max d (2 * c) = 2 * n := by
              rcases le_total d (2 * c) with hle | hle
              · rw [min_eq_left hle, max_eq_right hle, hc, mul_left_comm]
              · rw [min_eq_right hle, max_eq_left hle, hc, mul_comm (2 * c) d, mul_left_comm]
            rw [hdiff, hadd, hkm_mul] at hsum2
            omega⟩
        left_inv := fun ⟨⟨u, v⟩, hx⟩ ↦ by
          rcases hrepr hx with ⟨hu, huv, hprod⟩
          apply Subtype.ext
          dsimp only
          have ha_pos : 0 < v - u + 1 := by omega
          have hb_pos : 0 < u + v := by omega
          have hab_lt : v - u + 1 < u + v := by omega
          split_ifs with hodd
          · have hq : 2 * n / (v - u + 1) = u + v := by
              rw [hprod, Nat.mul_div_cancel_left _ ha_pos]
            rw [hq, min_eq_left (le_of_lt hab_lt), max_eq_right (le_of_lt hab_lt)]
            exact Prod.ext (by omega) (by omega)
          · have hq : 2 * n / (u + v) = v - u + 1 := by
              rw [hprod, Nat.mul_div_cancel _ hb_pos]
            rw [hq, min_eq_right (le_of_lt hab_lt), max_eq_left (le_of_lt hab_lt)]
            exact Prod.ext (by omega) (by omega)
        right_inv := fun ⟨d, hy⟩ ↦ by
          rw [Finset.mem_filter, Nat.mem_divisors] at hy
          rcases hy with ⟨⟨⟨c, hc⟩, _⟩, hd_odd⟩
          have hd_pos : 0 < d := by
            by_contra h0
            have : d = 0 := by omega
            rw [this, zero_mul] at hc
            omega
          have hc_pos : 0 < c := by
            by_contra h0
            have : c = 0 := by omega
            rw [this, mul_zero] at hc
            omega
          have hq_eq : 2 * n / d = 2 * c := by
            rw [hc, show 2 * (d * c) = d * (2 * c) by rw [mul_left_comm], Nat.mul_div_cancel_left _ hd_pos]
          have hd_mod : d % 2 = 1 := (hodd_iff d).mp hd_odd
          apply Subtype.ext
          dsimp only
          rw [hq_eq]
          rcases le_total d (2 * c) with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
            have hdiff : (2 * c + d - 1) / 2 - (2 * c - d + 1) / 2 + 1 = d := by omega
            simp [hdiff, hd_odd]
          · rw [min_eq_right hle, max_eq_left hle]
            have hdiff : (d + 2 * c - 1) / 2 - (d - 2 * c + 1) / 2 + 1 = 2 * c := by omega
            have hadd : (d - 2 * c + 1) / 2 + (d + 2 * c - 1) / 2 = d := by omega
            have hnot_odd : ¬ Odd (2 * c) := by
              rw [hodd_iff]
              omega
            simp [hdiff, hadd, hnot_odd] }
    rw [f, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end Erdos358

#print axioms Erdos358.f_id
