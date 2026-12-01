import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter

namespace Erdos282

noncomputable def greedyUnitFractionRem (A : Set ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  if x ≤ 0 then 0 else
    let n := sInf { n | n ∈ A ∧ 1 / x ≤ n }
    let rem := x - 1 / n
    match t with
    | 0 => rem
    | t + 1 => greedyUnitFractionRem (A \ {n}) rem t

theorem greedyUnitFractionRem_of_nonpos (A : Set ℕ) {x : ℚ} (hx : x ≤ 0) (t : ℕ) :
    greedyUnitFractionRem A x t = 0 := by
  unfold greedyUnitFractionRem
  simp [hx]

theorem greedyUnitFractionRem_eventually_zero :
    ∀ (m : ℕ) (p q K : ℕ) (A : Set ℕ) (x : ℚ),
      p ≤ m → 0 < q → 1 ≤ K → Set.Ici (K + 1) ⊆ A →
      x = (p : ℚ) / (q : ℚ) → x < 1 / (K : ℚ) →
      ∀ t : ℕ, m ≤ t → greedyUnitFractionRem A x t = 0 := by
  intro m
  induction m with
  | zero =>
    intro p q K A x hp _ _ _ hx _ t _
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [Nat.cast_zero, zero_div] at hx
    exact greedyUnitFractionRem_of_nonpos A (by linarith) t
  | succ m ih =>
    intro p q K A x hp hq hK hA hx hxK t ht
    by_cases hle : x ≤ 0
    · exact greedyUnitFractionRem_of_nonpos A hle t
    · have hx_pos : 0 < x := not_le.mp hle
      have hp_pos : 0 < p := by
        by_contra hp0
        have hpz : p = 0 := by omega
        rw [hpz, Nat.cast_zero, zero_div] at hx
        linarith
      let u : ℕ := ⌈1 / x⌉₊
      have h1x_pos : 0 < 1 / x := one_div_pos.mpr hx_pos
      have hu_ge_inv : 1 / x ≤ (u : ℚ) := Nat.le_ceil (1 / x)
      have hK_pos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK
      have hK_lt_inv : (K : ℚ) < 1 / x := (lt_one_div hK_pos hx_pos).mpr hxK
      have hKu : K + 1 ≤ u := by
        have hltQ : (K : ℚ) < (u : ℚ) := lt_of_lt_of_le hK_lt_inv hu_ge_inv
        have hltN : K < u := Nat.cast_lt.mp hltQ
        omega
      have hu_pos : 0 < u := by omega
      have hu_mem : u ∈ A := hA (show K + 1 ≤ u from hKu)
      have hsInf : sInf { n | n ∈ A ∧ 1 / x ≤ (n : ℚ) } = u :=
        IsLeast.csInf_eq ⟨⟨hu_mem, hu_ge_inv⟩, fun w hw => Nat.ceil_le.mpr hw.2⟩
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have ht' : m ≤ t' := by omega
      unfold greedyUnitFractionRem
      simp only [hle, ↓reduceIte, hsInf]
      let rem : ℚ := x - 1 / (u : ℚ)
      by_cases hrem : rem ≤ 0
      · exact greedyUnitFractionRem_of_nonpos (A \ {u}) hrem t'
      · have hrem_pos : 0 < rem := not_le.mp hrem
        have hu_lt : (u : ℚ) < 1 / x + 1 := Nat.ceil_lt_add_one (le_of_lt h1x_pos)
        have h1_lt_inv : 1 < 1 / x := lt_of_le_of_lt (by exact_mod_cast hK) hK_lt_inv
        have h2x : (2 : ℚ) / x = 1 / x + 1 / x := by ring
        have hu_lt_two_inv : (u : ℚ) < 2 / x := by linarith
        have huQ_pos : (0 : ℚ) < (u : ℚ) := Nat.cast_pos.mpr hu_pos
        have hrem_lt : rem < 1 / (u : ℚ) := by
          dsimp [rem]
          have hux : (u : ℚ) * x < 2 := (lt_div_iff₀ hx_pos).mp hu_lt_two_inv
          have hxu : x < 2 / (u : ℚ) := (lt_div_iff₀ huQ_pos).mpr (by linarith)
          have htwo : (2 : ℚ) / (u : ℚ) - 1 / (u : ℚ) = 1 / (u : ℚ) := by ring
          linarith
        have hpu_gt : q < p * u := by
          have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
          have hltQ : 1 / (u : ℚ) < (p : ℚ) / (q : ℚ) := by
            dsimp [rem] at hrem_pos
            linarith
          rw [div_lt_div_iff₀ huQ_pos hqQ, one_mul] at hltQ
          exact_mod_cast hltQ
        have hpu_lt : p * u < q + p := by
          have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
          have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
          have hinv_eq : 1 / x = (q : ℚ) / (p : ℚ) := by
            rw [hx, one_div_div]
          rw [hinv_eq] at hu_lt
          have hmul : (u : ℚ) * (p : ℚ) < ((q : ℚ) / (p : ℚ) + 1) * (p : ℚ) :=
            mul_lt_mul_of_pos_right hu_lt hpQ
          have hrhs : ((q : ℚ) / (p : ℚ) + 1) * (p : ℚ) = (q : ℚ) + (p : ℚ) := by
            field_simp
          rw [hrhs, mul_comm] at hmul
          exact_mod_cast hmul
        let p' : ℕ := p * u - q
        let q' : ℕ := q * u
        have hp'_le : p' ≤ m := by omega
        have hq'_pos : 0 < q' := Nat.mul_pos hq hu_pos
        have hrem_eq : rem = (p' : ℚ) / (q' : ℚ) := by
          dsimp [rem, p', q']
          rw [hx, Nat.cast_mul]
          have hp'Q : ((p * u - q : ℕ) : ℚ) = (p : ℚ) * (u : ℚ) - (q : ℚ) := by
            have hsub : (p * u - q) + q = p * u := by omega
            have hsubQ : ((p * u - q : ℕ) : ℚ) + (q : ℚ) = (p : ℚ) * (u : ℚ) := by
              exact_mod_cast hsub
            linarith
          rw [hp'Q]
          have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hq)
          have hu_ne : (u : ℚ) ≠ 0 := ne_of_gt huQ_pos
          field_simp
        have hA' : Set.Ici (u + 1) ⊆ A \ {u} := by
          intro z hz
          have hz_gt : u + 1 ≤ z := hz
          refine ⟨hA (show K + 1 ≤ z by omega), ?_⟩
          rw [Set.mem_singleton_iff]
          omega
        exact ih p' q' u (A \ {u}) rem hp'_le hq'_pos (by omega) hA' hrem_eq hrem_lt t' ht'

theorem erdos_282.variants.fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    greedyUnitFractionRem .univ x =ᶠ[atTop] 0 := by
  rcases hx with ⟨hx0, hx1⟩
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx0
  let p : ℕ := x.num.natAbs
  let q : ℕ := x.den
  have hq_pos : 0 < q := x.den_pos
  have hx_eq : x = (p : ℚ) / (q : ℚ) := by
    have hpZ : ((p : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    have hpQ : (p : ℚ) = (x.num : ℚ) := by exact_mod_cast hpZ
    rw [hpQ]
    exact (Rat.num_div_den x).symm
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ici p, Filter.mem_atTop p, fun t ht => ?_⟩
  exact greedyUnitFractionRem_eventually_zero p p q 1 Set.univ x le_rfl hq_pos le_rfl
    (Set.subset_univ _) hx_eq (by simpa using hx1) t ht

#print axioms greedyUnitFractionRem_of_nonpos
#print axioms greedyUnitFractionRem_eventually_zero
#print axioms erdos_282.variants.fibonacci

end Erdos282
