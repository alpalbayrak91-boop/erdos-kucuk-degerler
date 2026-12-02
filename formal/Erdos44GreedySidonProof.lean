import Mathlib.Order.Interval.Finset.Nat

namespace Erdos44

def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

theorem IsSidon.insert {α : Type*} [AddCommMonoid α] {A : Set α} {m : α}
    [IsRightCancelAdd α] [IsLeftCancelAdd α] (hA : IsSidon A) :
    IsSidon (A ∪ {m}) ↔ (m ∈ A ∨ ∀ a ∈ A, ∀ b ∈ A, m + m ≠ a + b ∧ ∀ c ∈ A, m + a ≠ b + c) := by
  by_cases h_mem : m ∈ A
  · exact ⟨fun _ ↦ .inl h_mem, fun _ ↦ by rwa [Set.union_singleton, Set.insert_eq_of_mem h_mem]⟩
  refine ⟨fun h ↦ .inr fun a ha b hb ↦ ⟨fun hc ↦ ?_, fun c hc h_contr ↦ ?_⟩, fun hm ↦ ?_⟩
  · exact h m (by simp) a (by simp [ha]) m (by simp) b (by simp [hb]) hc
      |>.elim (fun _ ↦ by simp_all) (fun _ ↦ by simp_all)
  · exact h m (by simp) b (by simp [hb]) a (by simp [ha]) c (by simp [hc]) h_contr
      |>.elim (fun _ ↦ by simp_all) (fun _ ↦ by simp_all)
  · intro i₁ hi₁
    rcases hi₁ with (hi₁ | hi₁)
    · intro j₁ hj₁
      rcases hj₁ with (hj₁ | hj₁)
      · intro i₂ hi₂
        rcases hi₂ with (hi₂ | hi₂)
        · intro j₂ hj₂
          rcases hj₂ with (hj₂ | hj₂)
          · exact fun h ↦ hA i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
          · simp_all
            exact fun h ↦ by cases (hm j₁ hj₁ i₁ hi₁).2 i₂ hi₂ (add_comm j₁ m ▸ h.symm)
        · simp_all
          exact fun a ha h ↦ by cases (hm i₁ hi₁ j₁ hj₁).2 a ha (add_comm i₁ m ▸ h)
      · simp_all
        refine ⟨fun b hb h ↦ .inr <| by simp_all [add_comm], fun b hb ↦ ⟨fun h ↦ ?_, ?_⟩⟩
        · cases (hm i₁ hi₁ b hb).1 h.symm
        · exact fun c hc h ↦ by cases ((hm c hc i₁ hi₁).2 b hb) h.symm
    · simp_all
      exact fun _ _ _ _ _ ↦ by simp_all [add_comm]

def forbidden (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A) ×ˢ A).image (fun t =>
    if t.1.1 = t.2 then (t.1.1 + t.1.2) / 2 else t.1.1 + t.1.2 - t.2)

lemma card_forbidden_le (A : Finset ℕ) : (forbidden A).card ≤ A.card ^ 3 := by
  unfold forbidden
  calc (((A ×ˢ A) ×ˢ A).image _).card
    _ ≤ ((A ×ˢ A) ×ˢ A).card := Finset.card_image_le
    _ = A.card ^ 3 := by
      simp [Finset.card_product, Nat.pow_succ]

lemma isSidon_insert_of_not_mem_forbidden {A : Finset ℕ} {x : ℕ}
    (hA : IsSidon (A : Set ℕ)) (hx : x ∉ forbidden A) :
    IsSidon (↑(insert x A) : Set ℕ) := by
  have hset : (↑(insert x A) : Set ℕ) = (A : Set ℕ) ∪ {x} := by ext; simp
  rw [hset, IsSidon.insert hA]
  right
  intro a ha b hb
  simp only [Finset.mem_coe] at ha hb
  refine ⟨?_, ?_⟩
  · intro hsum
    apply hx
    unfold forbidden
    rw [Finset.mem_image]
    refine ⟨((a, b), a), ?_, ?_⟩
    · simp [ha, hb]
    · simp
      omega
  · intro c hc hsum
    simp only [Finset.mem_coe] at hc
    apply hx
    unfold forbidden
    rw [Finset.mem_image]
    by_cases hbc : b = a
    · refine ⟨((c, c), c), ?_, ?_⟩
      · simp [hc]
      · simp
        omega
    · refine ⟨((b, c), a), ?_, ?_⟩
      · simp [ha, hb, hc]
      · simp [hbc]
        omega

lemma exists_maximal_sidon (N : ℕ) :
    ∀ k ≤ N, ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧
      (k ≤ A.card ∨ Finset.Icc 1 N ⊆ forbidden A) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, Finset.empty_subset _, ?_, Or.inl (by simp)⟩
    intro i₁ hi₁
    simp at hi₁
  | succ k ih =>
    intro hk
    obtain ⟨A, hA_sub, hA_sidon, hA_cond⟩ := ih (Nat.le_of_succ_le hk)
    by_cases hsub : Finset.Icc 1 N ⊆ forbidden A
    · exact ⟨A, hA_sub, hA_sidon, Or.inr hsub⟩
    · obtain ⟨x, hx_Icc, hx_not_forb⟩ := Finset.not_subset.mp hsub
      have hx_not_A : x ∉ A := by
        intro hxA
        apply hx_not_forb
        unfold forbidden
        rw [Finset.mem_image]
        refine ⟨((x, x), x), by simp [hxA], ?_⟩
        simp
        omega
      refine ⟨insert x A, Finset.insert_subset hx_Icc hA_sub, isSidon_insert_of_not_mem_forbidden hA_sidon hx_not_forb, ?_⟩
      rcases hA_cond with hcard | hforb
      · left
        rw [Finset.card_insert_of_notMem hx_not_A]
        omega
      · exact False.elim (hsub hforb)

theorem greedy_sidon_construction (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ N ≤ A.card ^ 3 := by
  obtain ⟨A, hA_sub, hA_sidon, hA_cond⟩ := exists_maximal_sidon N N le_rfl
  refine ⟨A, hA_sub, hA_sidon, ?_⟩
  have h_forb_sub : Finset.Icc 1 N ⊆ forbidden A := by
    rcases hA_cond with hcard | hforb
    · intro x hx
      have hcard_eq : A.card = N := by
        have hle : A.card ≤ N := by
          have := Finset.card_le_card hA_sub
          simpa using this
        omega
      have hA_eq : A = Finset.Icc 1 N := by
        apply Finset.eq_of_subset_of_card_le hA_sub
        simp [hcard_eq]
      have hxA : x ∈ A := hA_eq ▸ hx
      unfold forbidden
      rw [Finset.mem_image]
      refine ⟨((x, x), x), by simp [hxA], ?_⟩
      simp
      omega
    · exact hforb
  calc N = (Finset.Icc 1 N).card := by simp
    _ ≤ (forbidden A).card := Finset.card_le_card h_forb_sub
    _ ≤ A.card ^ 3 := card_forbidden_le A

end Erdos44
