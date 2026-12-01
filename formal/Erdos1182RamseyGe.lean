import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos1182

private theorem ramsey_K3_complete_upper : ∀ (k : ℕ) (V : Type*) [Fintype V] (C : SimpleGraph V),
    k ^ 2 ≤ Fintype.card V →
    (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ := by
  intro k
  induction k with
  | zero =>
    intro V _ C _
    exact Or.inr ⟨⟨⟨Fin.elim0, fun {a} => a.elim0⟩, fun a => a.elim0⟩⟩
  | succ k ih =>
    intro V _ C hcard
    classical
    have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by
      rw [pow_two, pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have hVpos : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hVpos
    let S1 : Finset V := Finset.univ.filter (fun u => C.Adj v u)
    let S2 : Finset V := Finset.univ.filter (fun u => u ≠ v ∧ ¬ C.Adj v u)
    have hsplit : S1.card + S2.card + 1 = Fintype.card V := by
      have hcomp : S1.card + (Finset.univ.filter (fun u => ¬ C.Adj v u)).card = Fintype.card V := by
        simpa [S1] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun u => C.Adj v u)
      have hv_mem : v ∈ Finset.univ.filter (fun u => ¬ C.Adj v u) := by
        simp
      have hS2_eq : S2 = (Finset.univ.filter (fun u => ¬ C.Adj v u)).erase v := by
        ext u
        simp [S2]
      have hS2_card : S2.card + 1 = (Finset.univ.filter (fun u => ¬ C.Adj v u)).card := by
        rw [hS2_eq, Finset.card_erase_add_one hv_mem]
      omega
    by_cases hS1 : k + 1 ≤ S1.card
    · by_cases hadj : ∃ x ∈ S1, ∃ y ∈ S1, C.Adj x y
      · rcases hadj with ⟨x, hx, y, hy, hxy⟩
        have hvx : C.Adj v x := (Finset.mem_filter.mp hx).2
        have hvy : C.Adj v y := (Finset.mem_filter.mp hy).2
        let f : Fin 3 → V := fun i =>
          match i with
          | ⟨0, _⟩ => v
          | ⟨1, _⟩ => x
          | ⟨2, _⟩ => y
        have hfinj : Function.Injective f := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
          · exact absurd hab (C.ne_of_adj hvx)
          · exact absurd hab (C.ne_of_adj hvy)
          · exact absurd hab.symm (C.ne_of_adj hvx)
          · exact absurd hab (C.ne_of_adj hxy)
          · exact absurd hab.symm (C.ne_of_adj hvy)
          · exact absurd hab.symm (C.ne_of_adj hxy)
        refine Or.inl ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
        · exact hvx
        · exact hvy
        · exact hvx.symm
        · exact hxy
        · exact hvy.symm
        · exact hxy.symm
      · have hno : ∀ x ∈ S1, ∀ y ∈ S1, ¬ C.Adj x y := fun x hx y hy hxy =>
          hadj ⟨x, hx, y, hy, hxy⟩
        let e := S1.equivFin.symm
        let g : Fin (k + 1) → V := fun i => (e (Fin.castLE hS1 i)).val
        have hginj : Function.Injective g := by
          intro a b hab
          have h1 : e (Fin.castLE hS1 a) = e (Fin.castLE hS1 b) := Subtype.ext hab
          have h2 : Fin.castLE hS1 a = Fin.castLE hS1 b := e.injective h1
          exact Fin.ext (by simpa using congrArg Fin.val h2)
        refine Or.inr ⟨⟨⟨g, ?_⟩, hginj⟩⟩
        intro a b hab
        have hne : g a ≠ g b := fun h => hab (hginj h)
        have hna : ¬ C.Adj (g a) (g b) := hno (g a) (e (Fin.castLE hS1 a)).property (g b) (e (Fin.castLE hS1 b)).property
        exact ⟨hne, hna⟩
    · have hS2_ge : k ^ 2 ≤ S2.card := by omega
      let Csub : SimpleGraph {u : V // u ∈ S2} := C.comap Subtype.val
      have hcard_sub : k ^ 2 ≤ Fintype.card {u : V // u ∈ S2} := by
        simpa [Fintype.card_coe] using hS2_ge
      rcases ih {u : V // u ∈ S2} Csub hcard_sub with h3 | hkk
      · obtain ⟨φ⟩ := h3
        refine Or.inl ⟨⟨⟨fun i => (φ i).val, ?_⟩, ?_⟩⟩
        · intro a b hab
          exact φ.toHom.map_rel hab
        · intro a b hab
          exact φ.injective (Subtype.ext hab)
      · obtain ⟨φ⟩ := hkk
        let ψ : Fin (k + 1) → V := Fin.lastCases v (fun i => (φ i).val)
        have hψinj : Function.Injective ψ := by
          intro a b
          refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
          · intro _; rfl
          · intro j h
            simp only [ψ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
            have hne : (φ j).val ≠ v := (Finset.mem_filter.mp (φ j).property).2.1
            exact False.elim (hne h.symm)
          · intro i h
            simp only [ψ, Fin.lastCases_last, Fin.lastCases_castSucc] at h
            have hne : (φ i).val ≠ v := (Finset.mem_filter.mp (φ i).property).2.1
            exact False.elim (hne h)
          · intro i j h
            simp only [ψ, Fin.lastCases_castSucc] at h
            congr 1
            exact φ.injective (Subtype.ext h)
        refine Or.inr ⟨⟨⟨ψ, ?_⟩, hψinj⟩⟩
        intro a b
        change a ≠ b → Cᶜ.Adj (ψ a) (ψ b)
        refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
        · intro h; exact False.elim (h rfl)
        · intro j _
          simp only [ψ, Fin.lastCases_last, Fin.lastCases_castSucc]
          have hmem := (Finset.mem_filter.mp (φ j).property).2
          exact ⟨hmem.1.symm, hmem.2⟩
        · intro i _
          simp only [ψ, Fin.lastCases_last, Fin.lastCases_castSucc]
          have hmem := (Finset.mem_filter.mp (φ i).property).2
          exact ⟨hmem.1, fun h => hmem.2 h.symm⟩
        · intro j i h
          simp only [ψ, Fin.lastCases_castSucc]
          have hij : i ≠ j := fun h' => h (by rw [h'])
          have hadj_sub : Csubᶜ.Adj (φ i) (φ j) := φ.toHom.map_rel hij
          exact ⟨fun heq => hadj_sub.1 (Subtype.ext heq), hadj_sub.2⟩

private theorem ramsey_set_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) :
    { m : ℕ | ∀ (C : SimpleGraph (Fin m)), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ }.Nonempty := by
  refine ⟨n ^ 2, fun C => ?_⟩
  have hcard : n ^ 2 ≤ Fintype.card (Fin (n ^ 2)) := by simp
  rcases ramsey_K3_complete_upper n (Fin (n ^ 2)) C hcard with h3 | hkk
  · exact Or.inl h3
  · obtain ⟨φ⟩ := hkk
    refine Or.inr ⟨⟨⟨φ, ?_⟩, φ.injective⟩⟩
    intro u v huv
    exact φ.toHom.map_rel (G.ne_of_adj huv)

private theorem ramsey_counterexample {n m : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hm : m < 2 * n - 1) :
    ∃ C : SimpleGraph (Fin m), ¬ (⊤ : SimpleGraph (Fin 3)).IsContained C ∧ ¬ G.IsContained Cᶜ := by
  have hn_pos : 0 < n := by
    obtain ⟨v⟩ := hG.nonempty
    exact Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 v)
  let C : SimpleGraph (Fin m) :=
    { Adj := fun u v => (u.val < n - 1) ≠ (v.val < n - 1)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  refine ⟨C, ?_, ?_⟩
  · intro h3
    obtain ⟨φ⟩ := h3
    have h01 : ((φ 0).val < n - 1) ≠ ((φ 1).val < n - 1) := φ.toHom.map_rel (by decide)
    have h12 : ((φ 1).val < n - 1) ≠ ((φ 2).val < n - 1) := φ.toHom.map_rel (by decide)
    have h02 : ((φ 0).val < n - 1) ≠ ((φ 2).val < n - 1) := φ.toHom.map_rel (by decide)
    by_cases hp0 : (φ 0).val < n - 1 <;> by_cases hp1 : (φ 1).val < n - 1 <;> by_cases hp2 : (φ 2).val < n - 1 <;> simp_all
  · intro hGc
    obtain ⟨φ⟩ := hGc
    have hadj_iff : ∀ u v : Fin n, G.Adj u v → ((φ u).val < n - 1 ↔ (φ v).val < n - 1) := by
      intro u v huv
      have hnc : ¬ C.Adj (φ u) (φ v) := (φ.toHom.map_rel huv).2
      change ¬ (((φ u).val < n - 1) ≠ ((φ v).val < n - 1)) at hnc
      by_cases hu : (φ u).val < n - 1 <;> by_cases hv : (φ v).val < n - 1
      · exact ⟨fun _ => hv, fun _ => hu⟩
      · exfalso; exact hnc (fun heq => hv (heq ▸ hu))
      · exfalso; exact hnc (fun heq => hu (heq.symm ▸ hv))
      · exact ⟨fun h => False.elim (hu h), fun h => False.elim (hv h)⟩
    have hreach_iff : ∀ u v : Fin n, G.Reachable u v → ((φ u).val < n - 1 ↔ (φ v).val < n - 1) := by
      intro u v ⟨w⟩
      induction w with
      | nil => exact Iff.rfl
      | cons huv _ ih => exact (hadj_iff _ _ huv).trans ih
    let v0 : Fin n := ⟨0, hn_pos⟩
    have hall : ∀ u : Fin n, (φ u).val < n - 1 ↔ (φ v0).val < n - 1 := fun u =>
      hreach_iff u v0 (hG u v0)
    by_cases hv0 : (φ v0).val < n - 1
    · let g : Fin n → Fin (n - 1) := fun u => ⟨(φ u).val, (hall u).mpr hv0⟩
      have hginj : Function.Injective g := fun a b hab =>
        φ.injective (Fin.ext (by simpa [g] using congrArg Fin.val hab))
      have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin (n - 1)) :=
        Fintype.card_le_of_injective g hginj
      simp only [Fintype.card_fin] at hle
      omega
    · let g : Fin n → Fin (n - 1) := fun u =>
        ⟨(φ u).val - (n - 1), by
          have hge : ¬ ((φ u).val < n - 1) := fun h => hv0 ((hall u).mp h)
          have hlt : (φ u).val < m := (φ u).isLt
          omega⟩
      have hginj : Function.Injective g := by
        intro a b hab
        have ha_ge : n - 1 ≤ (φ a).val := Nat.not_lt.mp (fun h => hv0 ((hall a).mp h))
        have hb_ge : n - 1 ≤ (φ b).val := Nat.not_lt.mp (fun h => hv0 ((hall b).mp h))
        have hval : (φ a).val - (n - 1) = (φ b).val - (n - 1) := by
          simpa [g] using congrArg Fin.val hab
        have hval_eq : (φ a).val = (φ b).val := by omega
        exact φ.injective (Fin.ext hval_eq)
      have hle : Fintype.card (Fin n) ≤ Fintype.card (Fin (n - 1)) :=
        Fintype.card_le_of_injective g hginj
      simp only [Fintype.card_fin] at hle
      omega

theorem erdos_1182.variants.ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  unfold SimpleGraph.graphRamsey
  refine le_csInf (ramsey_set_nonempty G) ?_
  intro m hm
  by_contra hlt
  have hlt' : m < 2 * n - 1 := Nat.lt_of_not_ge hlt
  obtain ⟨C, h3, hG'⟩ := ramsey_counterexample G hG hlt'
  rcases hm C with h1 | h2
  · exact h3 h1
  · exact hG' h2

end Erdos1182
