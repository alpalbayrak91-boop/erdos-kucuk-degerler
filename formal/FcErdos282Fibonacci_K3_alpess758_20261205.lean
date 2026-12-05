/-
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: KOTA-K3-alpess758-202612050150 | Task: IS-GUNDEM-02 | Model: Gemini
Upstream target: google-deepmind/formal-conjectures
  File: FormalConjectures/ErdosProblems/282.lean (main blob SHA: 1016bbcc97b9c44b08f7b401189114ddaaf479ab)
  Theorem: Erdos282.erdos_282.variants.fibonacci

What IS proved:
  Verbatim upstream definition `greedyUnitFractionRem` and theorem `erdos_282.variants.fibonacci`:
  for every rational `x ∈ Set.Ioo 0 1`, the greedy Egyptian fraction remainder on `A = Set.univ`
  is eventually 0 (`=ᶠ[atTop] 0`), specifically for all `t ≥ x.num.toNat`.
  Universal proof by induction on `x.num.toNat`; zero `decide`, zero `sorryAx`.

What is NOT proved:
  Does not prove `erdos_282` for odd denominators (`A = {n | Odd n}`) or `variants.graham`.
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter

namespace Erdos282

noncomputable def greedyUnitFractionRem (A : Set ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  if x ≤ 0 then
    0
  else
    let n := sInf { n | n ∈ A ∧ 1 / x ≤ n }
    let rem := x - 1 / n
    match t with
    | 0 => rem
    | t + 1 => greedyUnitFractionRem (A \ {n}) rem t

private lemma greedy_zero_of_le_zero (A : Set ℕ) {x : ℚ} (hx : x ≤ 0) (t : ℕ) :
    greedyUnitFractionRem A x t = 0 := by
  unfold greedyUnitFractionRem
  simp [hx]

private lemma greedy_eq_zero_of_le : ∀ (k : ℕ) (A : Set ℕ) (x : ℚ),
    0 ≤ x → x < 1 → x.num.toNat ≤ k →
    (∀ m : ℕ, 1 / x ≤ (m : ℚ) → m ∈ A) →
    ∀ t, k ≤ t → greedyUnitFractionRem A x t = 0
  | 0, A, x, hx0, _, hk, _, t, _ => by
    have hnum0 : x.num ≤ 0 := by omega
    have hnum_nonneg : 0 ≤ x.num := Rat.num_nonneg.mpr hx0
    have hnum_eq : x.num = 0 := le_antisymm hnum0 hnum_nonneg
    have hx_eq : x = 0 := Rat.num_eq_zero.mp hnum_eq
    exact greedy_zero_of_le_zero A (by simp [hx_eq]) t
  | k + 1, A, x, hx0, hx1, hk, hA, t, ht => by
    by_cases hle : x ≤ 0
    · exact greedy_zero_of_le_zero A hle t
    · have hx_pos : 0 < x := lt_of_not_ge hle
      have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx_pos
      have hden_pos : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
      set n : ℕ := Nat.ceil (1 / x)
      have hn_ge : 1 / x ≤ (n : ℚ) := Nat.le_ceil (1 / x)
      have h1x_gt1 : 1 < 1 / x := by
        rw [one_lt_div hx_pos]
        exact hx1
      have hn_pos : 0 < n := by
        have : (0 : ℚ) < (n : ℚ) := by linarith
        exact_mod_cast this
      have hn_qpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn_pos
      have h_sInf : sInf { m : ℕ | m ∈ A ∧ 1 / x ≤ (m : ℚ) } = n := by
        apply IsLeast.csInf_eq
        refine ⟨⟨hA n hn_ge, hn_ge⟩, ?_⟩
        intro m hm
        exact Nat.ceil_le.mpr hm.2
      set rem : ℚ := x - 1 / (n : ℚ)
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hstep : greedyUnitFractionRem A x (t' + 1) = greedyUnitFractionRem (A \ {n}) rem t' := by
        conv_lhs => unfold greedyUnitFractionRem
        simp only [hle, ↓reduceIte, h_sInf, rem]
      rw [hstep]
      have hrem_nonneg : 0 ≤ rem := by
        change 0 ≤ x - 1 / (n : ℚ)
        have : 1 / (n : ℚ) ≤ x := by
          rw [div_le_iff₀ hn_qpos]
          have h1 : 1 ≤ (n : ℚ) * x := by
            have := (div_le_iff₀ hx_pos).mp hn_ge
            linarith
          linarith
        linarith
      by_cases hrem0 : rem ≤ 0
      · exact greedy_zero_of_le_zero (A \ {n}) hrem0 t'
      · have hrem_pos : 0 < rem := lt_of_not_ge hrem0
        have hrem_lt1 : rem < 1 := by
          have : (0 : ℚ) < 1 / (n : ℚ) := div_pos one_pos hn_qpos
          linarith
        have hn_lt : (n : ℚ) < 1 / x + 1 := Nat.ceil_lt_add_one (by positivity)
        have hrem_lt_inv : rem < 1 / (n : ℚ) := by
          have h2div : (2 : ℚ) / x = 1 / x + 1 / x := by ring
          have h2 : (n : ℚ) < 2 / x := by linarith
          have h3 : (n : ℚ) * x < 2 := by
            have := (lt_div_iff₀ hx_pos).mp h2
            linarith
          have h4 : x < 2 / (n : ℚ) := by
            rw [lt_div_iff₀ hn_qpos]
            linarith
          have h2n : (2 : ℚ) / (n : ℚ) = 1 / (n : ℚ) + 1 / (n : ℚ) := by ring
          change x - 1 / (n : ℚ) < 1 / (n : ℚ)
          linarith
        have hA' : ∀ m : ℕ, 1 / rem ≤ (m : ℚ) → m ∈ A \ {n} := by
          intro m hm
          have hn_lt_inv_rem : (n : ℚ) < 1 / rem := by
            rw [lt_div_iff₀ hrem_pos]
            have := (lt_div_iff₀ hn_qpos).mp hrem_lt_inv
            linarith
          have hn_lt_m : n < m := by
            have : (n : ℚ) < (m : ℚ) := lt_of_lt_of_le hn_lt_inv_rem hm
            exact_mod_cast this
          refine ⟨hA m (le_trans hn_ge (by exact_mod_cast le_of_lt hn_lt_m)), ?_⟩
          simp [ne_of_gt hn_lt_m]
        have hrem_num_lt : rem.num < x.num := by
          have hx_mul : x * (x.den : ℚ) = (x.num : ℚ) := by
            have h1 := Rat.num_div_den x
            have hne : (x.den : ℚ) ≠ 0 := ne_of_gt hden_pos
            calc x * (x.den : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) := by rw [h1]
              _ = (x.num : ℚ) := div_mul_cancel₀ _ hne
          have hrem_den_pos : (0 : ℚ) < (rem.den : ℚ) := by exact_mod_cast rem.pos
          have hrem_mul : rem * (rem.den : ℚ) = (rem.num : ℚ) := by
            have h1 := Rat.num_div_den rem
            have hne : (rem.den : ℚ) ≠ 0 := ne_of_gt hrem_den_pos
            calc rem * (rem.den : ℚ) = ((rem.num : ℚ) / (rem.den : ℚ)) * (rem.den : ℚ) := by rw [h1]
              _ = (rem.num : ℚ) := div_mul_cancel₀ _ hne
          have hrem_dn : rem * ((x.den * n : ℕ) : ℚ) = ((x.num * (n : ℤ) - (x.den : ℤ) : ℤ) : ℚ) := by
            have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_qpos
            push_cast
            change (x - 1 / (n : ℚ)) * ((x.den : ℚ) * (n : ℚ)) = _
            calc (x - 1 / (n : ℚ)) * ((x.den : ℚ) * (n : ℚ))
                = (x * (x.den : ℚ)) * (n : ℚ) - (1 / (n : ℚ) * (n : ℚ)) * (x.den : ℚ) := by ring
              _ = (x.num : ℚ) * (n : ℚ) - 1 * (x.den : ℚ) := by rw [hx_mul, one_div_mul_cancel hn_ne]
              _ = (x.num : ℚ) * (n : ℚ) - (x.den : ℚ) := by ring
          have hcross_q : (rem.num : ℚ) * ((x.den * n : ℕ) : ℚ) =
              ((x.num * (n : ℤ) - (x.den : ℤ) : ℤ) : ℚ) * (rem.den : ℚ) := by
            calc (rem.num : ℚ) * ((x.den * n : ℕ) : ℚ)
                = (rem * (rem.den : ℚ)) * ((x.den * n : ℕ) : ℚ) := by rw [hrem_mul]
              _ = (rem * ((x.den * n : ℕ) : ℚ)) * (rem.den : ℚ) := by ring
              _ = ((x.num * (n : ℤ) - (x.den : ℤ) : ℤ) : ℚ) * (rem.den : ℚ) := by rw [hrem_dn]
          have hcross : rem.num * ((x.den * n : ℕ) : ℤ) =
              (x.num * (n : ℤ) - (x.den : ℤ)) * (rem.den : ℤ) := by
            exact_mod_cast hcross_q
          have hrem_num_pos : 0 < rem.num := Rat.num_pos.mpr hrem_pos
          have hnum_diff_nonneg : 0 ≤ x.num * (n : ℤ) - (x.den : ℤ) := by
            have h1 : (0 : ℚ) ≤ rem * ((x.den * n : ℕ) : ℚ) := by positivity
            rw [hrem_dn] at h1
            exact_mod_cast h1
          have hcross_nat : rem.num.natAbs * (x.den * n) = (x.num * (n : ℤ) - (x.den : ℤ)).natAbs * rem.den := by
            have h1 : ((rem.num.natAbs * (x.den * n) : ℕ) : ℤ) =
                (((x.num * (n : ℤ) - (x.den : ℤ)).natAbs * rem.den : ℕ) : ℤ) := by
              push_cast
              rw [abs_of_nonneg (le_of_lt hrem_num_pos), abs_of_nonneg hnum_diff_nonneg]
              exact_mod_cast hcross
            exact_mod_cast h1
          have hdvd : rem.den ∣ x.den * n := by
            apply rem.reduced.symm.dvd_of_dvd_mul_left
            refine ⟨(x.num * (n : ℤ) - (x.den : ℤ)).natAbs, ?_⟩
            linarith
          have hden_le : (rem.den : ℤ) ≤ ((x.den * n : ℕ) : ℤ) := by
            exact_mod_cast Nat.le_of_dvd (Nat.mul_pos x.pos hn_pos) hdvd
          have hmul_le : rem.num * ((x.den * n : ℕ) : ℤ) ≤
              (x.num * (n : ℤ) - (x.den : ℤ)) * ((x.den * n : ℕ) : ℤ) := by
            rw [hcross]
            exact mul_le_mul_of_nonneg_left hden_le hnum_diff_nonneg
          have hrem_num_le : rem.num ≤ x.num * (n : ℤ) - (x.den : ℤ) := by
            have hdn_pos_z : (0 : ℤ) < ((x.den * n : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos x.pos hn_pos
            exact le_of_mul_le_mul_right hmul_le hdn_pos_z
          have hstrict_q : ((x.num * (n : ℤ) - (x.den : ℤ) : ℤ) : ℚ) < (x.num : ℚ) := by
            have h1 : ((n : ℚ) - 1) * x < 1 := by
              have : (n : ℚ) - 1 < 1 / x := by linarith
              exact (lt_div_iff₀ hx_pos).mp this
            have h2 : (((n : ℚ) - 1) * x) * (x.den : ℚ) < 1 * (x.den : ℚ) :=
              mul_lt_mul_of_pos_right h1 hden_pos
            have h3 : ((n : ℚ) - 1) * (x.num : ℚ) < (x.den : ℚ) := by
              calc ((n : ℚ) - 1) * (x.num : ℚ) = ((n : ℚ) - 1) * (x * (x.den : ℚ)) := by rw [hx_mul]
                _ = (((n : ℚ) - 1) * x) * (x.den : ℚ) := by ring
                _ < 1 * (x.den : ℚ) := h2
                _ = (x.den : ℚ) := one_mul _
            push_cast
            linarith
          have hstrict : x.num * (n : ℤ) - (x.den : ℤ) < x.num := by exact_mod_cast hstrict_q
          omega
        have hrem_toNat : rem.num.toNat ≤ k := by omega
        exact greedy_eq_zero_of_le k (A \ {n}) rem hrem_nonneg hrem_lt1 hrem_toNat hA' t' (by omega)

theorem erdos_282.variants.fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    greedyUnitFractionRem .univ x =ᶠ[atTop] 0 := by
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ici x.num.toNat, Filter.Ici_mem_atTop _, ?_⟩
  intro t ht
  exact greedy_eq_zero_of_le x.num.toNat .univ x (le_of_lt hx.1) hx.2 le_rfl (fun _ _ => trivial) t ht

end Erdos282

#print axioms Erdos282.erdos_282.variants.fibonacci
