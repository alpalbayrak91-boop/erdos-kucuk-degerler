import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Modular Lean 4 audit of the Bose (1942) finite-field Sidon set construction used in
`Erdos44.sidon_set_lower_bound` (`google-deepmind/formal-conjectures`,
`FormalConjectures/ErdosProblems/44.lean`).
Split into a single Mathlib subtree (`FieldTheory.Finite.GaloisField`) to satisfy
single-subtree sandbox compilation guards.
-/

namespace Erdos44Audit

def IsSidonSet (A : Set ℕ) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

private lemma exists_pow_eq_in_Icc {G : Type*} [Group G] [Fintype G]
    (θ : G) (hθ : ∀ u : G, u ∈ Subgroup.zpowers θ) (u : G) :
    ∃ k ∈ Finset.Icc 1 (Fintype.card G), θ ^ k = u := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hθ u)
  let d : ℕ := orderOf θ
  have hd_pos : 0 < d := orderOf_pos θ
  have hd_le : d ≤ Fintype.card G := orderOf_le_card_univ
  have hd_pow : θ ^ d = 1 := pow_orderOf_eq_one θ
  have hd_zpow : θ ^ (d : ℤ) = 1 := by exact_mod_cast hd_pow
  have hdiv : z = (d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ) := by
    have := Int.emod_add_mul_ediv z (d : ℤ)
    omega
  have hmod_nonneg : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by omega)
  have hmod_lt : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (by omega)
  let r : ℕ := (z % (d : ℤ)).toNat
  have hr_eq : (r : ℤ) = z % (d : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hr_lt : r < d := by omega
  have hz_eq : θ ^ z = θ ^ r := by
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, hd_zpow, one_zpow, one_mul, ← hr_eq, zpow_natCast]
  by_cases hr0 : r = 0
  · refine ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, ?_⟩
    rw [← hz, hz_eq, hr0, pow_zero, hd_pow]
  · refine ⟨r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← hz, hz_eq]

theorem bose_sidon_set (p : ℕ) [Fact p.Prime] :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 2 - 1) ∧ IsSidonSet (A : Set ℕ) ∧ A.card = p := by
  classical
  have hp : p.Prime := Fact.out
  let K := GaloisField p 2
  let : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  have hcardU : Fintype.card Kˣ = p ^ 2 - 1 := by
    rw [Fintype.card_units, hcardK]
  have hnot_surj : ¬ Function.Surjective (algebraMap (ZMod p) K) := by
    intro hsurj
    have hle : Fintype.card K ≤ Fintype.card (ZMod p) := Fintype.card_le_of_surjective _ hsurj
    rw [hcardK, ZMod.card] at hle
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  obtain ⟨α, hα⟩ : ∃ α : K, α ∉ Set.range (algebraMap (ZMod p) K) := by
    by_contra hall
    apply hnot_surj
    intro x
    by_contra hx
    exact hall ⟨x, hx⟩
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hnonzero : ∀ c : ZMod p, α + algebraMap (ZMod p) K c ≠ 0 := by
    intro c hc
    apply hα
    refine ⟨-c, ?_⟩
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hc |>.symm
  have hex : ∀ c : ZMod p, ∃ k ∈ Finset.Icc 1 (p ^ 2 - 1),
      (θ : K) ^ k = α + algebraMap (ZMod p) K c := by
    intro c
    obtain ⟨k, hk, hpow⟩ := exists_pow_eq_in_Icc θ hθ (Units.mk0 _ (hnonzero c))
    rw [hcardU] at hk
    refine ⟨k, hk, ?_⟩
    have hval := congrArg Units.val hpow
    simpa using hval
  let a : ZMod p → ℕ := fun c ↦ Classical.choose (hex c)
  have ha_mem : ∀ c : ZMod p, a c ∈ Finset.Icc 1 (p ^ 2 - 1) :=
    fun c ↦ (Classical.choose_spec (hex c)).1
  have ha_pow : ∀ c : ZMod p, (θ : K) ^ (a c) = α + algebraMap (ZMod p) K c :=
    fun c ↦ (Classical.choose_spec (hex c)).2
  have ha_inj : Function.Injective a := by
    intro c₁ c₂ h
    have h1 : α + algebraMap (ZMod p) K c₁ = α + algebraMap (ZMod p) K c₂ := by
      rw [← ha_pow c₁, ← ha_pow c₂, h]
    exact (algebraMap (ZMod p) K).injective (add_left_cancel h1)
  refine ⟨Finset.univ.image a, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact ha_mem c
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨c₁, rfl⟩ := hi₁
    obtain ⟨d₁, rfl⟩ := hj₁
    obtain ⟨c₂, rfl⟩ := hi₂
    obtain ⟨d₂, rfl⟩ := hj₂
    have hprod : (α + algebraMap (ZMod p) K c₁) * (α + algebraMap (ZMod p) K c₂) =
        (α + algebraMap (ZMod p) K d₁) * (α + algebraMap (ZMod p) K d₂) := by
      rw [← ha_pow c₁, ← ha_pow c₂, ← ha_pow d₁, ← ha_pow d₂, ← pow_add, ← pow_add, hsum]
    have hlin : algebraMap (ZMod p) K (c₁ + c₂ - d₁ - d₂) * α =
        algebraMap (ZMod p) K (d₁ * d₂ - c₁ * c₂) := by
      simp only [map_sub, map_add, map_mul]
      linear_combination hprod
    have hsum_eq : c₁ + c₂ = d₁ + d₂ := by
      by_contra hne
      have hsub_ne : c₁ + c₂ - d₁ - d₂ ≠ 0 := by
        intro h0
        apply hne
        linear_combination h0
      apply hα
      refine ⟨(c₁ + c₂ - d₁ - d₂)⁻¹ * (d₁ * d₂ - c₁ * c₂), ?_⟩
      rw [map_mul, ← hlin, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hsub_ne, map_one, one_mul]
    have hprod_eq : c₁ * c₂ = d₁ * d₂ := by
      have h0 : algebraMap (ZMod p) K (d₁ * d₂ - c₁ * c₂) = 0 := by
        rw [← hlin]
        have : c₁ + c₂ - d₁ - d₂ = 0 := by linear_combination hsum_eq
        rw [this, map_zero, zero_mul]
      have hsub0 : d₁ * d₂ - c₁ * c₂ = 0 := (algebraMap (ZMod p) K).injective (by rwa [map_zero])
      linear_combination -hsub0
    have hquad : (c₁ - d₁) * (c₁ - d₂) = 0 := by
      linear_combination c₁ * hsum_eq - hprod_eq
    rcases mul_eq_zero.mp hquad with h1 | h2
    · have hc1 : c₁ = d₁ := sub_eq_zero.mp h1
      have hc2 : c₂ = d₂ := by linear_combination hsum_eq - hc1
      left
      exact ⟨congrArg a hc1, congrArg a hc2⟩
    · have hc1 : c₁ = d₂ := sub_eq_zero.mp h2
      have hc2 : c₂ = d₁ := by linear_combination hsum_eq - hc1
      right
      exact ⟨congrArg a hc1, congrArg a hc2⟩
  · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, ZMod.card]

#print axioms bose_sidon_set

end Erdos44Audit
