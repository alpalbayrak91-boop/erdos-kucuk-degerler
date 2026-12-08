import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Bitwise

/-!
# Erdos 272 G4: C++ (`g4_cc_helper.cpp`, `g4_rigid_spade_n12_exact.cpp`) -> Lean 4 (`Finset Nat`) Equivalence

Provides the formal translation rule `maskToFinset` (0-indexed bitmask `p` <-> 1-indexed element `p + 1`)
and proves exact equivalence lemmas connecting:
1. `is_ap32` (`g4_cc_helper.cpp`) <-> `IsNonemptyAP` (`Erdos272_G4_EndpointDeletion_Complete.lean`),
2. `tr = A ^ zmask` (`compute_spade_stats`) <-> `A.erase z`,
3. `nd[i] & nd[j] != 0` (`max_intersecting_clique`) <-> `(T1 ∩ T2).Nonempty`,
4. `max_intersecting_clique(nd)` <-> `iota_z F z`,
5. `st.L = st.deg - st.iota` (`compute_spade_stats`) <-> `L_z F z`.
-/

namespace Erdos272G4CppEquiv

def IsNonemptyAP (S : Finset ℕ) : Prop :=
  ∃ a d k : ℕ, 1 ≤ k ∧ 1 ≤ d ∧ S = (Finset.range k).image (fun i => a + i * d)

def degPt (F : Finset (Finset ℕ)) (z : ℕ) : ℕ :=
  (F.filter (fun A => z ∈ A)).card

def IsValidTraceSet (F : Finset (Finset ℕ)) (z : ℕ) (H : Finset (Finset ℕ)) : Prop :=
  (∀ T ∈ H, ∃ A ∈ F, z ∈ A ∧ T = A.erase z) ∧
  (∀ T ∈ H, T.Nonempty) ∧
  (∀ T ∈ H, T ∉ F) ∧
  (∀ T₁ ∈ H, ∀ T₂ ∈ H, T₁ ≠ T₂ → (T₁ ∩ T₂).Nonempty)

def ndTraceFinset (F : Finset (Finset ℕ)) (z : ℕ) : Finset (Finset ℕ) :=
  (F.filter (fun A => z ∈ A ∧ (A.erase z).Nonempty ∧ A.erase z ∉ F)).image (fun A => A.erase z)

def IsIntersectingClique (H : Finset (Finset ℕ)) : Prop :=
  ∀ T₁ ∈ H, ∀ T₂ ∈ H, T₁ ≠ T₂ → (T₁ ∩ T₂).Nonempty

noncomputable def validTraceSets (F : Finset (Finset ℕ)) (z : ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact (ndTraceFinset F z).powerset.filter (fun H => IsValidTraceSet F z H)

noncomputable def iota_z (F : Finset (Finset ℕ)) (z : ℕ) : ℕ :=
  (validTraceSets F z).sup Finset.card

noncomputable def L_z (F : Finset (Finset ℕ)) (z : ℕ) : ℕ :=
  degPt F z - iota_z F z

noncomputable def maxIntersectingClique (nd : Finset (Finset ℕ)) : ℕ := by
  classical
  exact (nd.powerset.filter (fun H => IsIntersectingClique H)).sup Finset.card

def maskToFinset (N m : ℕ) : Finset ℕ :=
  ((Finset.range N).filter (fun p => Nat.testBit m p)).image (fun p => p + 1)

def isApMask (N m : ℕ) : Prop :=
  ∃ f d k : ℕ, 1 ≤ k ∧ 1 ≤ d ∧ f + (k - 1) * d < N ∧
    ∀ p < N, Nat.testBit m p = true ↔ ∃ i < k, p = f + i * d

lemma mem_maskToFinset_iff {N m x : ℕ} :
    x ∈ maskToFinset N m ↔ 1 ≤ x ∧ x ≤ N ∧ Nat.testBit m (x - 1) = true := by
  unfold maskToFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨by omega, by omega, ?_⟩
    simpa using hp.2
  · rintro ⟨hx1, hxN, hbit⟩
    refine ⟨x - 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hbit⟩

lemma maskToFinset_subset_Icc (N m : ℕ) :
    maskToFinset N m ⊆ Finset.Icc 1 N := by
  intro x hx
  rw [mem_maskToFinset_iff] at hx
  rw [Finset.mem_Icc]
  exact ⟨hx.1, hx.2.1⟩

theorem maskToFinset_xor_bit {N m z_bit : ℕ}
    (hz : z_bit < N) (hmem : Nat.testBit m z_bit = true) :
    maskToFinset N (m ^^^ (1 <<< z_bit)) = (maskToFinset N m).erase (z_bit + 1) := by
  ext x
  rw [mem_maskToFinset_iff, Finset.mem_erase, mem_maskToFinset_iff]
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hx : x = z_bit + 1
  · subst hx
    simp [hmem]
  · constructor
    · rintro ⟨hx1, hxN, hbit⟩
      refine ⟨hx, hx1, hxN, ?_⟩
      have hzero : (decide (z_bit ≤ x - 1) && Nat.testBit 1 (x - 1 - z_bit)) = false := by
        by_cases hle : z_bit ≤ x - 1
        · have hpos : x - 1 - z_bit ≠ 0 := by omega
          have ht1 : Nat.testBit 1 (x - 1 - z_bit) = false :=
            Bool.eq_false_iff.mpr (by intro h; exact hpos (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
          simp [hle, ht1]
        · simp [hle]
      rw [hzero, Bool.xor_false] at hbit
      exact hbit
    · rintro ⟨_, hx1, hxN, hbit⟩
      refine ⟨hx1, hxN, ?_⟩
      have hzero : (decide (z_bit ≤ x - 1) && Nat.testBit 1 (x - 1 - z_bit)) = false := by
        by_cases hle : z_bit ≤ x - 1
        · have hpos : x - 1 - z_bit ≠ 0 := by omega
          have ht1 : Nat.testBit 1 (x - 1 - z_bit) = false :=
            Bool.eq_false_iff.mpr (by intro h; exact hpos (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
          simp [hle, ht1]
        · simp [hle]
      rw [hzero, Bool.xor_false]
      exact hbit

theorem maskToFinset_and_nonempty_iff (N m1 m2 : ℕ) :
    (maskToFinset N m1 ∩ maskToFinset N m2).Nonempty ↔
      ∃ p < N, Nat.testBit (m1 &&& m2) p = true := by
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter, mem_maskToFinset_iff, mem_maskToFinset_iff] at hx
    refine ⟨x - 1, by omega, ?_⟩
    rw [Nat.testBit_and, hx.1.2.2, hx.2.2.2]
    rfl
  · rintro ⟨p, hpN, hbit⟩
    rw [Nat.testBit_and, Bool.and_eq_true] at hbit
    refine ⟨p + 1, ?_⟩
    rw [Finset.mem_inter, mem_maskToFinset_iff, mem_maskToFinset_iff]
    exact ⟨⟨by omega, by omega, by simpa using hbit.1⟩, ⟨by omega, by omega, by simpa using hbit.2⟩⟩

theorem isApMask_iff_IsNonemptyAP (N m : ℕ) :
    isApMask N m ↔ IsNonemptyAP (maskToFinset N m) := by
  constructor
  · rintro ⟨f, d, k, hk, hd, hbound, hiff⟩
    refine ⟨f + 1, d, k, hk, hd, ?_⟩
    ext x
    rw [mem_maskToFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨hx1, hxN, hbit⟩
      obtain ⟨i, hi, heq⟩ := (hiff (x - 1) (by omega)).mp hbit
      refine ⟨i, Finset.mem_range.mpr hi, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have hik : i < k := Finset.mem_range.mp hi
      have hmul : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      have hpN : f + i * d < N := by omega
      refine ⟨by omega, by omega, ?_⟩
      have hsub : f + 1 + i * d - 1 = f + i * d := by omega
      rw [hsub]
      exact (hiff (f + i * d) hpN).mpr ⟨i, hik, rfl⟩
  · rintro ⟨a, d, k, hk, hd, hEq⟩
    have h0_mem : a ∈ maskToFinset N m := by
      rw [hEq, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have hlast_mem : a + (k - 1) * d ∈ maskToFinset N m := by
      rw [hEq, Finset.mem_image]
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
    rw [mem_maskToFinset_iff] at h0_mem hlast_mem
    refine ⟨a - 1, d, k, hk, hd, by omega, ?_⟩
    intro p hpN
    constructor
    · intro hbit
      have hp_mem : p + 1 ∈ maskToFinset N m := by
        rw [mem_maskToFinset_iff]
        exact ⟨by omega, by omega, by simpa using hbit⟩
      rw [hEq, Finset.mem_image] at hp_mem
      rcases hp_mem with ⟨i, hi, heq⟩
      exact ⟨i, Finset.mem_range.mp hi, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have hx_mem : a + i * d ∈ maskToFinset N m := by
        rw [hEq, Finset.mem_image]
        exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
      rw [mem_maskToFinset_iff] at hx_mem
      have hidx : a + i * d - 1 = a - 1 + i * d := by omega
      rw [← hidx]
      exact hx_mem.2.2

theorem isValidTraceSet_iff_clique_subset (F : Finset (Finset ℕ)) (z : ℕ) (H : Finset (Finset ℕ)) :
    IsValidTraceSet F z H ↔ H ⊆ ndTraceFinset F z ∧ IsIntersectingClique H := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h4⟩
    intro T hTH
    obtain ⟨A, hAF, hzA, rfl⟩ := h1 T hTH
    unfold ndTraceFinset
    rw [Finset.mem_image]
    exact ⟨A, Finset.mem_filter.mpr ⟨hAF, hzA, h2 _ hTH, h3 _ hTH⟩, rfl⟩
  · rintro ⟨hsub, hclique⟩
    refine ⟨?_, ?_, ?_, hclique⟩
    · intro T hTH
      have hnd := hsub hTH
      unfold ndTraceFinset at hnd
      rw [Finset.mem_image] at hnd
      rcases hnd with ⟨A, hA, rfl⟩
      rw [Finset.mem_filter] at hA
      exact ⟨A, hA.1, hA.2.1, rfl⟩
    · intro T hTH
      have hnd := hsub hTH
      unfold ndTraceFinset at hnd
      rw [Finset.mem_image] at hnd
      rcases hnd with ⟨A, hA, rfl⟩
      exact (Finset.mem_filter.mp hA).2.2.1
    · intro T hTH
      have hnd := hsub hTH
      unfold ndTraceFinset at hnd
      rw [Finset.mem_image] at hnd
      rcases hnd with ⟨A, hA, rfl⟩
      exact (Finset.mem_filter.mp hA).2.2.2

theorem maxIntersectingClique_eq_iota_z (F : Finset (Finset ℕ)) (z : ℕ) :
    maxIntersectingClique (ndTraceFinset F z) = iota_z F z := by
  classical
  unfold maxIntersectingClique iota_z validTraceSets
  congr 1
  ext H
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hsub, hcl⟩
    exact ⟨hsub, (isValidTraceSet_iff_clique_subset F z H).mpr ⟨hsub, hcl⟩⟩
  · rintro ⟨hsub, hval⟩
    exact ⟨hsub, ((isValidTraceSet_iff_clique_subset F z H).mp hval).2⟩

theorem compute_spade_stats_L_eq_L_z (F : Finset (Finset ℕ)) (z : ℕ) :
    degPt F z - maxIntersectingClique (ndTraceFinset F z) = L_z F z := by
  unfold L_z
  rw [maxIntersectingClique_eq_iota_z]

theorem compute_spade_stats_deg_partition (F : Finset (Finset ℕ)) (z c : ℕ) :
    (F.filter (fun A => z ∈ A ∧ c ∈ A)).card + (F.filter (fun A => z ∈ A ∧ c ∉ A)).card =
      degPt F z := by
  unfold degPt
  have hunion : F.filter (fun A => z ∈ A ∧ c ∈ A) ∪ F.filter (fun A => z ∈ A ∧ c ∉ A) =
      F.filter (fun A => z ∈ A) := by
    ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hc : c ∈ A <;> simp [hc]
  have hdisj : Disjoint (F.filter (fun A => z ∈ A ∧ c ∈ A))
      (F.filter (fun A => z ∈ A ∧ c ∉ A)) := by
    rw [Finset.disjoint_left]
    intro A h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

end Erdos272G4CppEquiv
