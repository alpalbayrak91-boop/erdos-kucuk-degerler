import FormalConjecturesUtil

/-!
# Erdos Problem 1114 — Rolle Variant (`erdos_1114.variants.rolle`)

## Neyi Kanitlar
- `google-deepmind/formal-conjectures` deposundaki
  `FormalConjectures/ErdosProblems/1114.lean` dosyasindaki
  `Erdos1114.erdos_1114.variants.rolle` teoremini tum `N : Nat`, `a d : Real`
  (`0 < d`) ve `f : Real[X]` (`f.natDegree = N + 1`, `a + d * j` kokleri,
  `0 <= j <= N`) icin evrensel olarak kanitlar.
- Her `(a + d * k, a + d * (k + 1))` (`k < N`) acik araliginda `f.derivative`
  polinomunun benzersiz bir koku vardir ve `f.derivative`'in tum gercek kokleri
  bu araliklardadir.
- Kanit yalnizca Rolle teoremi (`exists_deriv_eq_zero`), `Polynomial.card_roots'`
  ve sonlu kume kardinalite esitligi (`Finset.eq_of_subset_of_card_le`) kullanir;
  `sorry`, `decide` veya `native_decide` kullanilmaz.

## Neyi Kanitlamaz
- Ana acik/cozulmus arastirma teoremi `Erdos1114.erdos_1114` (Balint 1960:
  `RightGapMonotone N b ∧ GapSymmetric N b`) bu dosyada kanitlanmamistir.
- Bu dosya upstream `FormalConjectures/ErdosProblems/1114.lean` dosyasinin
  `erdos_1114.variants.rolle` bolumu icin bagimsiz derlenebilir ispat ekidir.
-/

open scoped Polynomial

namespace Erdos1114

theorem erdos_1114.variants.rolle {N : ℕ} {a d : ℝ} (hd : 0 < d) {f : ℝ[X]}
    (hdegree : f.natDegree = N + 1)
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0) :
    (∀ k : ℕ, k < N →
      ∃! x : ℝ, x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧ f.derivative.eval x = 0) ∧
    (∀ x : ℝ, f.derivative.eval x = 0 →
      ∃ k : ℕ, k < N ∧ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1))) := by
  classical
  have hf_ne : f ≠ 0 := by
    intro h; simp [h] at hdegree
  have hf'_coeff_ne : f.derivative.coeff N ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hlc : f.coeff (N + 1) ≠ 0 := by
      rw [← hdegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    have hnat : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    exact mul_ne_zero hlc (by simpa using hnat)
  have hf'_ne : f.derivative ≠ 0 := fun h => hf'_coeff_ne (by simp [h])
  have hf'_deg : f.derivative.natDegree ≤ N := by
    have h := Polynomial.natDegree_derivative_le f
    omega
  have hex : ∀ k : Fin N,
      ∃ c : ℝ, c ∈ Set.Ioo (a + d * (k : ℕ)) (a + d * ((k : ℕ) + 1)) ∧ f.derivative.eval c = 0 := by
    intro k
    have hab : a + d * (k.1 : ℝ) < a + d * ((k.1 : ℝ) + 1) := by linarith
    have hcont : ContinuousOn (fun x => f.eval x) (Set.Icc (a + d * (k.1 : ℝ)) (a + d * ((k.1 : ℝ) + 1))) :=
      f.continuous.continuousOn
    have h1 : f.eval (a + d * (k.1 : ℝ)) = 0 := hroots k.1 (by omega)
    have h2 : f.eval (a + d * ((k.1 : ℝ) + 1)) = 0 := by
      have := hroots (k.1 + 1) (by omega)
      push_cast at this
      exact this
    obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hab hcont (h1.trans h2.symm)
    rw [Polynomial.deriv] at hc_deriv
    exact ⟨c, hc_mem, hc_deriv⟩
  choose c hc using hex
  have hc_inj : Function.Injective c := by
    intro k₁ k₂ heq
    have h1 := (hc k₁).1
    have h2 := (hc k₂).1
    have hlt1 : a + d * (k₁.1 : ℝ) < a + d * ((k₂.1 : ℝ) + 1) := lt_trans h1.1 (heq ▸ h2.2)
    have hlt2 : a + d * (k₂.1 : ℝ) < a + d * ((k₁.1 : ℝ) + 1) := lt_trans h2.1 (heq.symm ▸ h1.2)
    have hk12 : (k₁.1 : ℝ) < (k₂.1 : ℝ) + 1 := by nlinarith
    have hk21 : (k₂.1 : ℝ) < (k₁.1 : ℝ) + 1 := by nlinarith
    have hk12' : k₁.1 < k₂.1 + 1 := by exact_mod_cast hk12
    have hk21' : k₂.1 < k₁.1 + 1 := by exact_mod_cast hk21
    exact Fin.ext (by omega)
  let S : Finset ℝ := (Finset.univ : Finset (Fin N)).image c
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hSsub : S ⊆ f.derivative.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, -, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf'_ne, Polynomial.IsRoot.def]
    exact (hc k).2
  have hRcard : f.derivative.roots.toFinset.card ≤ S.card := by
    calc f.derivative.roots.toFinset.card
        ≤ f.derivative.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.derivative.natDegree := Polynomial.card_roots' _
      _ ≤ N := hf'_deg
      _ = S.card := hScard.symm
  have hSeq : S = f.derivative.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSsub hRcard
  have hroot_mem : ∀ x : ℝ, f.derivative.eval x = 0 → ∃ k : Fin N, c k = x := by
    intro x hx
    have hxR : x ∈ f.derivative.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf'_ne, Polynomial.IsRoot.def]
      exact hx
    rw [← hSeq] at hxR
    rcases Finset.mem_image.mp hxR with ⟨k, -, hk⟩
    exact ⟨k, hk⟩
  refine ⟨?_, ?_⟩
  · intro k hk
    refine ⟨c ⟨k, hk⟩, hc ⟨k, hk⟩, ?_⟩
    rintro x ⟨hx_mem, hx_eval⟩
    obtain ⟨k', rfl⟩ := hroot_mem x hx_eval
    have hlt1 : a + d * (k : ℝ) < a + d * ((k'.1 : ℝ) + 1) := lt_trans hx_mem.1 (hc k').1.2
    have hlt2 : a + d * (k'.1 : ℝ) < a + d * ((k : ℝ) + 1) := lt_trans (hc k').1.1 hx_mem.2
    have hk12 : (k : ℝ) < (k'.1 : ℝ) + 1 := by nlinarith
    have hk21 : (k'.1 : ℝ) < (k : ℝ) + 1 := by nlinarith
    have hk12' : k < k'.1 + 1 := by exact_mod_cast hk12
    have hk21' : k'.1 < k + 1 := by exact_mod_cast hk21
    have hkk' : k' = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
    rw [hkk']
  · intro x hx
    obtain ⟨k, rfl⟩ := hroot_mem x hx
    exact ⟨k.1, k.2, (hc k).1⟩

#print axioms erdos_1114.variants.rolle

end Erdos1114
