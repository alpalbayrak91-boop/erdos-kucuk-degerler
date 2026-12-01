import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat

namespace Erdos954

/-- `pairCount a m n` is the number of pairs `(i, j)` with `0 ≤ i ≤ j ≤ m`, `1 ≤ j` and
`a i + a j ≤ n`. -/
def pairCount (a : ℕ → ℕ) (m n : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n).card

/-- Stage `k` of the construction of Rosen's sequence: `rosenAux k i = a_i` for `i ≤ k + 1`. -/
noncomputable def rosenAux : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 0 then 0 else 1
  | k + 1 => fun i =>
      if i = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} else rosenAux k i

/-- Rosen's sequence a_0=0, a_1=1, a_{k+1}=min{n : pairCount a k n < n}. -/
noncomputable def rosen (k : ℕ) : ℕ := rosenAux k k

/-- The number of solutions of a_i+a_j <= x with 0 <= i <= j and j >= 1, over `rosen`. -/
noncomputable def solutionCount (x : ℕ) : ℕ := pairCount rosen x x

private lemma rosenAux_eq_of_le {k m i : ℕ} (hkm : k ≤ m) (hi : i ≤ k + 1) :
    rosenAux m i = rosenAux k i := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hne : i ≠ m + 2 := by omega
    simp [rosenAux, hne, ih]

private lemma rosen_eq_rosenAux {k i : ℕ} (hi : i ≤ k + 1) :
    rosen i = rosenAux k i := by
  by_cases hik : i ≤ k
  · exact (rosenAux_eq_of_le hik (by omega)).symm
  · have heq : i = k + 1 := by omega
    subst heq
    simp [rosen, rosenAux]

private lemma rosen_zero_eq : rosen 0 = 0 := by
  decide

private lemma rosen_one_eq : rosen 1 = 1 := by
  decide

private lemma pairCount_congr {a b : ℕ → ℕ} {m n : ℕ}
    (h : ∀ i ≤ m, a i = b i) : pairCount a m n = pairCount b m n := by
  unfold pairCount
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

private lemma pairCount_rosenAux_eq (k n : ℕ) :
    pairCount (rosenAux k) (k + 1) n = pairCount rosen (k + 1) n :=
  pairCount_congr fun _ hi => (rosen_eq_rosenAux hi).symm

private lemma rosen_succ_succ_eq_sInf (k : ℕ) :
    rosen (k + 2) = sInf {n : ℕ | pairCount rosen (k + 1) n < n} := by
  have h1 : rosen (k + 2) = rosenAux (k + 1) (k + 2) := by
    simp [rosen, rosenAux]
  rw [h1]
  simp only [rosenAux, ↓reduceIte, pairCount_rosenAux_eq]

private lemma pairCount_le_sq (a : ℕ → ℕ) (m n : ℕ) :
    pairCount a m n ≤ (m + 1) * (m + 1) := by
  unfold pairCount
  calc
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter _).card
      ≤ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).card := Finset.card_filter_le _ _
    _ = (m + 1) * (m + 1) := by simp

private lemma set_nonempty (k : ℕ) :
    {n : ℕ | pairCount rosen (k + 1) n < n}.Nonempty := by
  refine ⟨(k + 1 + 1) * (k + 1 + 1) + 1, ?_⟩
  exact Nat.lt_succ_of_le (pairCount_le_sq rosen (k + 1) _)

private lemma pairCount_lt_rosen_succ_succ (k : ℕ) :
    pairCount rosen (k + 1) (rosen (k + 2)) < rosen (k + 2) := by
  rw [rosen_succ_succ_eq_sInf]
  exact Nat.sInf_mem (set_nonempty k)

private lemma le_pairCount_of_lt_rosen {k n : ℕ} (hn : n < rosen (k + 2)) :
    n ≤ pairCount rosen (k + 1) n := by
  rw [rosen_succ_succ_eq_sInf] at hn
  by_contra h
  have hmem : n ∈ {m : ℕ | pairCount rosen (k + 1) m < m} := Nat.lt_of_not_ge h
  have hle : sInf {m : ℕ | pairCount rosen (k + 1) m < m} ≤ n := Nat.sInf_le hmem
  omega

private lemma pairCount_mono_m (a : ℕ → ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (n : ℕ) :
    pairCount a m₁ n ≤ pairCount a m₂ n := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

private lemma pairCount_mono_n (a : ℕ → ℕ) (m : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    pairCount a m n₁ ≤ pairCount a m n₂ := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.1, by omega⟩

private lemma pairCount_succ_step (k : ℕ) :
    pairCount rosen (k + 1) (rosen (k + 2)) + 1 ≤ pairCount rosen (k + 2) (rosen (k + 2)) := by
  unfold pairCount
  set S₁ := (Finset.range (k + 1 + 1) ×ˢ Finset.range (k + 1 + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen (k + 2)
  set S₂ := (Finset.range (k + 2 + 1) ×ˢ Finset.range (k + 2 + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen (k + 2)
  have hsub : insert (0, k + 2) S₁ ⊆ S₂ := by
    intro p hp
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · simp only [S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range, rosen_zero_eq]
      exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
    · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hnotmem : (0, k + 2) ∉ S₁ := by
    simp [S₁]
  calc
    S₁.card + 1 = (insert (0, k + 2) S₁).card := (Finset.card_insert_of_notMem hnotmem).symm
    _ ≤ S₂.card := Finset.card_le_card hsub

private lemma rosen_pos_of_succ_succ (k : ℕ) : 0 < rosen (k + 2) := by
  have h := pairCount_lt_rosen_succ_succ k
  omega

private lemma rosen_le_pairCount_self (k : ℕ) :
    rosen (k + 2) ≤ pairCount rosen (k + 2) (rosen (k + 2)) := by
  have hpos := rosen_pos_of_succ_succ k
  have hprev : rosen (k + 2) - 1 ≤ pairCount rosen (k + 1) (rosen (k + 2) - 1) :=
    le_pairCount_of_lt_rosen (by omega)
  have hmono : pairCount rosen (k + 1) (rosen (k + 2) - 1) ≤ pairCount rosen (k + 1) (rosen (k + 2)) :=
    pairCount_mono_n rosen (k + 1) (by omega)
  have hstep := pairCount_succ_step k
  omega

private lemma rosen_lt_succ (k : ℕ) : rosen k < rosen (k + 1) := by
  match k with
  | 0 =>
    rw [rosen_zero_eq, rosen_one_eq]
    omega
  | 1 =>
    have h2 : rosen 2 = 3 := by
      show sInf {n : ℕ | pairCount (rosenAux 0) 1 n < n} = 3
      exact IsLeast.csInf_eq (by decide)
    rw [rosen_one_eq, h2]
    omega
  | m + 2 =>
    show rosen (m + 2) < rosen (m + 3)
    by_contra h
    have hle_m : rosen (m + 3) ≤ rosen (m + 2) := Nat.le_of_not_lt h
    have hlt : pairCount rosen (m + 2) (rosen (m + 3)) < rosen (m + 3) :=
      pairCount_lt_rosen_succ_succ (m + 1)
    rcases eq_or_lt_of_le hle_m with heq | hstrict
    · have hself := rosen_le_pairCount_self m
      rw [heq] at hlt
      omega
    · have hle := le_pairCount_of_lt_rosen hstrict
      have hmono := pairCount_mono_m rosen (by omega : m + 1 ≤ m + 2) (rosen (m + 3))
      omega

private lemma le_rosen (k : ℕ) : k ≤ rosen k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := rosen_lt_succ k
    omega

/--
The number of solutions to a_i+a_j <= x is always at least x by construction
[Er77c, p. 71].
-/
theorem erdos_954.variants.lower : ∀ x : ℕ, x ≤ solutionCount x := by
  intro x
  cases x with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hlt : k + 1 < rosen (k + 2) := by
      have hge := le_rosen (k + 2)
      omega
    exact le_pairCount_of_lt_rosen hlt

end Erdos954
