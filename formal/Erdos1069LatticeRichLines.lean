import FormalConjecturesUtil

/-!
# Erdos Problem 1069 — Lattice Rich Lines (`erdos_1069.variants.lattice`)

## Neyi Kanitlar
- `google-deepmind/formal-conjectures` deposundaki
  `FormalConjectures/ErdosProblems/1069.lean` dosyasindaki
  `Erdos1069.erdos_1069.variants.lattice` teoremini tum `m : Nat` (`2 <= m`)
  icin evrensel olarak kanitlar.
- `m x m` tamsayi kafesi `s = {(i, j) | 0 <= i, j < m} subset R^2`
  icin `s.card = m ^ 2` ve en az `2 * m` ayrik `m`-zengin dogru
  (`m` yatay + `m` dusey) bulundugunu (`2 * m <= (richLines s m).ncard`)
  `sorry`, `decide` veya `native_decide` kullanmadan kanitlar.

## Neyi Kanitlamaz
- Ana Szemeredi-Trotter teoremi `Erdos1069.erdos_1069`
  (`(richLines s k).ncard <= C * n^2 / k^3`) ve Sah'in `(3 + o(1)) * n^(1/2)`
  insasi bu dosyada kanitlanmamistir.
- Upstream `1069.lean` icinde `richLines_finite` halihazirda `Erdos211` uzerinden
  kanitlidir; bu bagimsiz derlenebilir dosya kendi `richLines_finite` yardimcisini
  dogrudan `affineSpan` uzerinden verir (upstream'e aktarilirken o yardimci atlanir).
-/

open EuclideanGeometry

namespace Erdos1069

def richLines (s : Finset ℝ²) (k : ℕ) : Set (AffineSubspace ℝ ℝ²) :=
  {L | IsLine L ∧ k ≤ ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard}

private theorem richLines_finite_self (s : Finset ℝ²) {k : ℕ} (hk : 2 ≤ k) :
    (richLines s k).Finite := by
  classical
  let P : Finset (AffineSubspace ℝ ℝ²) :=
    (s ×ˢ s).image (fun pq => affineSpan ℝ ({pq.1, pq.2} : Set ℝ²))
  refine P.finite_toSet.subset ?_
  rintro L ⟨hL, hcard⟩
  have htwo : 1 < ((s : Set ℝ²) ∩ (L : Set ℝ²)).ncard := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard (hs := s.finite_toSet.inter_of_left _)).mp htwo
  have hspan_le : affineSpan ℝ ({p, q} : Set ℝ²) ≤ L := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact hp.2
    · exact hq.2
  have hdir_le : (affineSpan ℝ ({p, q} : Set ℝ²)).direction ≤ L.direction :=
    AffineSubspace.direction_le hspan_le
  have hdir_pos : 0 < Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction := by
    have hv_ne : q -ᵥ p ≠ 0 := vsub_ne_zero.mpr hpq.symm
    have hv_mem : q -ᵥ p ∈ (affineSpan ℝ ({p, q} : Set ℝ²)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp))
        (subset_affineSpan ℝ _ (by simp))
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨q -ᵥ p, hv_mem⟩, fun h => hv_ne (congrArg Subtype.val h)⟩
  have hdir_fin :
      Module.finrank ℝ (affineSpan ℝ ({p, q} : Set ℝ²)).direction = Module.finrank ℝ L.direction := by
    have hle := Submodule.finrank_mono hdir_le
    rw [IsLine] at hL
    omega
  have hdir_eq : (affineSpan ℝ ({p, q} : Set ℝ²)).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le hdir_fin
  have hLeq : affineSpan ℝ ({p, q} : Set ℝ²) = L :=
    AffineSubspace.ext_of_direction_eq hdir_eq ⟨p, subset_affineSpan ℝ _ (by simp), hp.2⟩
  rw [← hLeq]
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp.1, hq.1⟩, rfl⟩)

private def pt (i j : ℕ) : ℝ² := WithLp.toLp 2 ![(i : ℝ), (j : ℝ)]
private def e0 : ℝ² := WithLp.toLp 2 ![1, 0]
private def e1 : ℝ² := WithLp.toLp 2 ![0, 1]

private lemma pt_inj : Function.Injective (fun p : ℕ × ℕ => pt p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have h0 : (pt i₁ j₁) 0 = (pt i₂ j₂) 0 := congrArg (fun v => v 0) h
  have h1 : (pt i₁ j₁) 1 = (pt i₂ j₂) 1 := congrArg (fun v => v 1) h
  simp [pt] at h0 h1
  exact Prod.ext h0 h1

private lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have h0 : e0 0 = (0 : ℝ²) 0 := congrArg (fun v => v 0) h
  simp [e0] at h0

private lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have h1 : e1 1 = (0 : ℝ²) 1 := congrArg (fun v => v 1) h
  simp [e1] at h1

theorem erdos_1069.variants.lattice (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Finset ℝ², s.card = m ^ 2 ∧ 2 * m ≤ (richLines s m).ncard := by
  classical
  let s : Finset ℝ² := ((Finset.range m) ×ˢ (Finset.range m)).image (fun p => pt p.1 p.2)
  have hs_card : s.card = m ^ 2 := by
    rw [Finset.card_image_of_injective _ pt_inj, Finset.card_product, Finset.card_range, sq]
  let H : ℕ → AffineSubspace ℝ ℝ² := fun j => AffineSubspace.mk' (pt 0 j) (Submodule.span ℝ {e0})
  let V : ℕ → AffineSubspace ℝ ℝ² := fun i => AffineSubspace.mk' (pt i 0) (Submodule.span ℝ {e1})
  have hH_dir : ∀ j, (H j).direction = Submodule.span ℝ {e0} := fun _ => AffineSubspace.direction_mk' _ _
  have hV_dir : ∀ i, (V i).direction = Submodule.span ℝ {e1} := fun _ => AffineSubspace.direction_mk' _ _
  have hH_line : ∀ j, IsLine (H j) := by
    intro j; rw [IsLine, hH_dir, finrank_span_singleton e0_ne_zero]
  have hV_line : ∀ i, IsLine (V i) := by
    intro i; rw [IsLine, hV_dir, finrank_span_singleton e1_ne_zero]
  have hpt_H : ∀ i j, pt i j ∈ H j := by
    intro i j
    rw [AffineSubspace.mem_mk']
    have hv : pt i j -ᵥ pt 0 j = (i : ℝ) • e0 := by
      ext k; fin_cases k <;> simp [pt, e0]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e0))
  have hpt_V : ∀ i j, pt i j ∈ V i := by
    intro i j
    rw [AffineSubspace.mem_mk']
    have hv : pt i j -ᵥ pt i 0 = (j : ℝ) • e1 := by
      ext k; fin_cases k <;> simp [pt, e1]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e1))
  have hH_rich : ∀ j ∈ Finset.range m, H j ∈ richLines s m := by
    intro j hj
    refine ⟨hH_line j, ?_⟩
    let row : Finset ℝ² := (Finset.range m).image (fun i => pt i j)
    have hrow_card : row.card = m := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro i₁ i₂ h
      have := pt_inj (a₁ := (i₁, j)) (a₂ := (i₂, j)) h
      exact congrArg Prod.fst this
    have hrow_sub : (row : Set ℝ²) ⊆ (s : Set ℝ²) ∩ (H j : Set ℝ²) := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, hi, rfl⟩
      refine ⟨Finset.mem_coe.mpr ?_, hpt_H i j⟩
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
    have hfin : ((s : Set ℝ²) ∩ (H j : Set ℝ²)).Finite := s.finite_toSet.inter_of_left _
    calc m = row.card := hrow_card.symm
      _ = (row : Set ℝ²).ncard := (Set.ncard_coe_finset row).symm
      _ ≤ ((s : Set ℝ²) ∩ (H j : Set ℝ²)).ncard := Set.ncard_le_ncard hrow_sub hfin
  have hV_rich : ∀ i ∈ Finset.range m, V i ∈ richLines s m := by
    intro i hi
    refine ⟨hV_line i, ?_⟩
    let col : Finset ℝ² := (Finset.range m).image (fun j => pt i j)
    have hcol_card : col.card = m := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro j₁ j₂ h
      have := pt_inj (a₁ := (i, j₁)) (a₂ := (i, j₂)) h
      exact congrArg Prod.snd this
    have hcol_sub : (col : Set ℝ²) ⊆ (s : Set ℝ²) ∩ (V i : Set ℝ²) := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, hj, rfl⟩
      refine ⟨Finset.mem_coe.mpr ?_, hpt_V i j⟩
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩
    have hfin : ((s : Set ℝ²) ∩ (V i : Set ℝ²)).Finite := s.finite_toSet.inter_of_left _
    calc m = col.card := hcol_card.symm
      _ = (col : Set ℝ²).ncard := (Set.ncard_coe_finset col).symm
      _ ≤ ((s : Set ℝ²) ∩ (V i : Set ℝ²)).ncard := Set.ncard_le_ncard hcol_sub hfin
  have hH_inj : Function.Injective H := by
    intro j₁ j₂ h
    have hmem : pt 0 j₁ ∈ H j₂ := by rw [← h]; exact hpt_H 0 j₁
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have h1 : (r • e0) 1 = (pt 0 j₁ -ᵥ pt 0 j₂) 1 := congrArg (fun v => v 1) hr
    simp [pt, e0] at h1
    exact Nat.cast_injective (sub_eq_zero.mp h1.symm)
  have hV_inj : Function.Injective V := by
    intro i₁ i₂ h
    have hmem : pt i₁ 0 ∈ V i₂ := by rw [← h]; exact hpt_V i₁ 0
    rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨r, hr⟩
    have h0 : (r • e1) 0 = (pt i₁ 0 -ᵥ pt i₂ 0) 0 := congrArg (fun v => v 0) hr
    simp [pt, e1] at h0
    exact Nat.cast_injective (sub_eq_zero.mp h0.symm)
  have hHV_ne : ∀ j i, H j ≠ V i := by
    intro j i h
    have hdir : Submodule.span ℝ {e0} = Submodule.span ℝ {e1} := by
      rw [← hH_dir j, ← hV_dir i, h]
    have he0 : e0 ∈ Submodule.span ℝ {e1} := hdir ▸ Submodule.subset_span (Set.mem_singleton e0)
    rw [Submodule.mem_span_singleton] at he0
    rcases he0 with ⟨r, hr⟩
    have h0 : (r • e1) 0 = e0 0 := congrArg (fun v => v 0) hr
    simp [e0, e1] at h0
  let Hs : Finset (AffineSubspace ℝ ℝ²) := (Finset.range m).image H
  let Vs : Finset (AffineSubspace ℝ ℝ²) := (Finset.range m).image V
  have hdisj : Disjoint Hs Vs := by
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    rcases Finset.mem_image.mp hL1 with ⟨j, -, rfl⟩
    rcases Finset.mem_image.mp hL2 with ⟨i, -, hi⟩
    exact hHV_ne j i hi.symm
  have hU_card : (Hs ∪ Vs).card = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hH_inj,
      Finset.card_image_of_injective _ hV_inj, Finset.card_range, two_mul]
  have hU_sub : ((Hs ∪ Vs : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) ⊆ richLines s m := by
    intro L hL
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hL) with hL1 | hL2
    · rcases Finset.mem_image.mp hL1 with ⟨j, hj, rfl⟩; exact hH_rich j hj
    · rcases Finset.mem_image.mp hL2 with ⟨i, hi, rfl⟩; exact hV_rich i hi
  refine ⟨s, hs_card, ?_⟩
  calc 2 * m = (Hs ∪ Vs).card := hU_card.symm
    _ = ((Hs ∪ Vs : Finset _) : Set _).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ (richLines s m).ncard := Set.ncard_le_ncard hU_sub (richLines_finite_self s hm)

#print axioms erdos_1069.variants.lattice

end Erdos1069
