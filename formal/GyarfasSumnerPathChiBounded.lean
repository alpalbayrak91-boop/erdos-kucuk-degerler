/-
Copyright 2026 Alp Albayrak (Independent researcher, Istanbul, Turkiye,
ORCID 0009-0008-9737-4477). Adapted from FormalConjectures/Wikipedia/GyarfasSumnerConjecture.lean
(Apache-2.0, The Formal Conjectures Authors).

What this file proves:
- `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.path`:
  For every natural number `n`, the class of `P_n`-free finite graphs is `χ`-bounded
  (Gyárfás 1987). The proof proceeds by induction on the clique number `ω(G)` using
  Gyárfás's connected-component peeling argument to construct an induced `P_n` whenever
  `G` is not `n * (f(n, ω - 1) + 1)`-colorable.

What this file does NOT prove:
- It does not prove the open general Gyárfás-Sumner conjecture `gyarfas_sumner_conjecture`
  for arbitrary trees or the Kierstead-Penrice radius-two variant
  `gyarfas_sumner_conjecture.variants.radius_two`.
-/

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph

namespace GyarfasSumnerConjecture

/-- A class of graphs given by a forbidden induced subgraph `T` is **χ-bounded by `f`** if every
finite graph `G` with no induced copy of `T` satisfies `χ(G) ≤ f(ω(G))`. -/
def IsChiBoundedBy {W : Type} (T : SimpleGraph W) (f : ℕ → ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum

private def gyarfasBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => n * (gyarfasBound n w + 1)

private lemma colorable_induce_mono {V : Type} {G : SimpleGraph V} {A B : Set V} {c : ℕ}
    (hAB : A ⊆ B) (hcol : (G.induce B).Colorable c) : (G.induce A).Colorable c := by
  obtain ⟨f⟩ := hcol
  refine ⟨⟨fun a => f ⟨a.1, hAB a.2⟩, ?_⟩⟩
  intro a1 a2 hadj
  exact f.valid hadj

private lemma colorable_induce_union {V : Type} {G : SimpleGraph V} {A B : Set V} {c1 c2 : ℕ}
    (hA : (G.induce A).Colorable c1) (hB : (G.induce B).Colorable c2) :
    (G.induce (A ∪ B)).Colorable (c1 + c2) := by
  classical
  obtain ⟨fA⟩ := hA
  obtain ⟨fB⟩ := hB
  have memB : ∀ x : (A ∪ B : Set V), x.1 ∉ A → x.1 ∈ B := fun x hx =>
    match x.2 with
    | Or.inl h => absurd h hx
    | Or.inr h => h
  refine ⟨⟨fun x =>
    if hx : x.1 ∈ A then ⟨(fA ⟨x.1, hx⟩).val, Nat.lt_add_right c2 (fA ⟨x.1, hx⟩).isLt⟩
    else ⟨c1 + (fB ⟨x.1, memB x hx⟩).val,
      Nat.add_lt_add_left (fB ⟨x.1, memB x hx⟩).isLt c1⟩, ?_⟩⟩
  intro x y hxy
  split_ifs with hx hy hy
  · intro heq
    have hval := congrArg Fin.val heq
    exact fA.valid (v := ⟨x.1, hx⟩) (w := ⟨y.1, hy⟩) hxy (Fin.ext hval)
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hlt := (fA ⟨x.1, hx⟩).isLt
    omega
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hlt := (fA ⟨y.1, hy⟩).isLt
    omega
  · intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have hval' : (fB ⟨x.1, memB x hx⟩).val = (fB ⟨y.1, memB y hy⟩).val := by omega
    exact fB.valid (v := ⟨x.1, memB x hx⟩) (w := ⟨y.1, memB y hy⟩) hxy (Fin.ext hval')

private lemma colorable_induce_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Colorable 1 := by
  refine ⟨⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ?_⟩⟩
  intro a b hab
  have ha : a.1 = v := a.2
  have hb : b.1 = v := b.2
  have hvv : G.Adj v v := by
    change G.Adj a.1 b.1 at hab
    rwa [ha, hb] at hab
  exact absurd hvv (G.loopless.irrefl v)

private lemma exists_connected_component_not_colorable {V : Type} (G : SimpleGraph V)
    (S : Set V) (c : ℕ) (hnot : ¬ (G.induce S).Colorable c) :
    ∃ K : Set V, K ⊆ S ∧ (G.induce K).Connected ∧
      (∀ u ∈ K, ∀ v ∈ S, v ∉ K → ¬ G.Adj u v) ∧ ¬ (G.induce K).Colorable c := by
  classical
  by_contra hall
  have hcomp : ∀ C : (G.induce S).ConnectedComponent,
      (G.induce (Subtype.val '' C.supp)).Colorable c := by
    intro C
    let K : Set V := Subtype.val '' C.supp
    have hKS : K ⊆ S := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hconn : (G.induce K).Connected := by
      obtain ⟨x0, hx0⟩ := C.nonempty_supp
      refine { preconnected := ?_, nonempty := ⟨⟨x0.1, ⟨x0, hx0, rfl⟩⟩⟩ }
      rintro ⟨u, ⟨a, ha, rfl⟩⟩ ⟨v, ⟨b, hb, rfl⟩⟩
      have hreach : (G.induce S).Reachable a b := by
        have h1 : (G.induce S).connectedComponentMk a = C := ha
        have h2 : (G.induce S).connectedComponentMk b = C := hb
        exact ConnectedComponent.exact (h1.trans h2.symm)
      obtain ⟨w⟩ := hreach
      have liftWalk : ∀ {x y : S} (p : (G.induce S).Walk x y),
          (hx : x ∈ C.supp) → (G.induce K).Reachable ⟨x.1, ⟨x, hx, rfl⟩⟩
            ⟨y.1, ⟨y, by
              have hxy : (G.induce S).connectedComponentMk x = (G.induce S).connectedComponentMk y :=
                ConnectedComponent.sound ⟨p⟩
              simpa [ConnectedComponent.mem_supp_iff, ← hxy] using hx, rfl⟩⟩ := by
        intro x y p
        induction p with
        | nil => intro hx; exact Reachable.refl _
        | @cons x y z hxy p ih =>
          intro hx
          have hy : y ∈ C.supp := by
            have h1 : (G.induce S).connectedComponentMk x = (G.induce S).connectedComponentMk y :=
              ConnectedComponent.sound (Adj.reachable hxy)
            simpa [ConnectedComponent.mem_supp_iff, ← h1] using hx
          exact (Adj.reachable (show (G.induce K).Adj ⟨x.1, ⟨x, hx, rfl⟩⟩ ⟨y.1, ⟨y, hy, rfl⟩⟩ from hxy)).trans (ih hy)
      exact liftWalk w ha
    have hisol : ∀ u ∈ K, ∀ v ∈ S, v ∉ K → ¬ G.Adj u v := by
      rintro _ ⟨a, ha, rfl⟩ v hv hvK hadj
      have hreach : (G.induce S).Reachable a ⟨v, hv⟩ := Adj.reachable hadj
      have hvC : (⟨v, hv⟩ : S) ∈ C.supp := by
        have h1 : (G.induce S).connectedComponentMk a = (G.induce S).connectedComponentMk ⟨v, hv⟩ :=
          ConnectedComponent.sound hreach
        simpa [ConnectedComponent.mem_supp_iff, ← h1] using ha
      exact hvK ⟨⟨v, hv⟩, hvC, rfl⟩
    by_contra hKnot
    exact hall ⟨K, hKS, hconn, hisol, hKnot⟩
  let f : ∀ C : (G.induce S).ConnectedComponent,
      (G.induce (Subtype.val '' C.supp)).Coloring (Fin c) := fun C => Classical.choice (hcomp C)
  apply hnot
  refine ⟨⟨fun x => f ((G.induce S).connectedComponentMk x)
    ⟨x.1, ⟨x, rfl, rfl⟩⟩, ?_⟩⟩
  intro x y hxy
  have heqC : (G.induce S).connectedComponentMk x = (G.induce S).connectedComponentMk y :=
    ConnectedComponent.sound (Adj.reachable hxy)
  have hvalid := (f ((G.induce S).connectedComponentMk x)).valid
    (v := ⟨x.1, ⟨x, rfl, rfl⟩⟩) (w := ⟨y.1, ⟨y, heqC.symm, rfl⟩⟩) hxy
  have hfy : ∀ (C1 C2 : (G.induce S).ConnectedComponent) (h : C1 = C2)
      (hy1 : y ∈ C1.supp) (hy2 : y ∈ C2.supp),
      f C2 ⟨y.1, ⟨y, hy2, rfl⟩⟩ = f C1 ⟨y.1, ⟨y, hy1, rfl⟩⟩ := by
    intro C1 C2 h hy1 hy2
    subst h
    rfl
  rw [hfy ((G.induce S).connectedComponentMk x) ((G.induce S).connectedComponentMk y) heqC heqC.symm rfl]
  exact hvalid

private lemma walk_exit_set {V : Type} {G : SimpleGraph V} {S K : Set V} {a b : S}
    (p : (G.induce S).Walk a b) (ha : a.1 ∉ K) (hb : b.1 ∈ K) :
    ∃ u v : S, u.1 ∉ K ∧ v.1 ∈ K ∧ G.Adj u.1 v.1 := by
  induction p with
  | nil => exact absurd hb ha
  | @cons x y z hxy p ih =>
    by_cases hy : y.1 ∈ K
    · exact ⟨x, y, ha, hy, hxy⟩
    · exact ih hy hb

private lemma cliqueNum_induce_nbhd_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (N : Set V)
    (hN : ∀ u ∈ N, G.Adj v u) (w : ℕ) (hw : G.cliqueNum ≤ w + 1) :
    (G.induce N).cliqueNum ≤ w := by
  classical
  have hbdd : ∀ k, (∃ s : Finset N, (G.induce N).IsNClique k s) → k ≤ w := by
    rintro k ⟨s, hs⟩
    have hv_not_mem : v ∉ s.image Subtype.val := by
      intro hv
      rw [Finset.mem_image] at hv
      obtain ⟨u, _, rfl⟩ := hv
      exact G.loopless.irrefl u.1 (hN u.1 u.2)
    have hclique : G.IsNClique (k + 1) (insert v (s.image Subtype.val)) := by
      constructor
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image] at ha hb
        rcases ha with rfl | ⟨u1, hu1, rfl⟩ <;> rcases hb with rfl | ⟨u2, hu2, rfl⟩
        · exact absurd rfl hab
        · exact hN u2.1 u2.2
        · exact (hN u1.1 u1.2).symm
        · have hne : u1 ≠ u2 := fun h => hab (congrArg Subtype.val h)
          exact hs.1 hu1 hu2 hne
      · rw [Finset.card_insert_of_notMem hv_not_mem,
          Finset.card_image_of_injective s Subtype.val_injective, hs.2]
    have hle : k + 1 ≤ G.cliqueNum := by
      have hcard := hclique.1.card_le_cliqueNum
      rwa [hclique.2] at hcard
    omega
  unfold SimpleGraph.cliqueNum
  by_cases hne : ({k | ∃ s, (G.induce N).IsNClique k s} : Set ℕ).Nonempty
  · exact csSup_le hne hbdd
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le w

private lemma not_indContained_induce {W V : Type} {T : SimpleGraph W} {G : SimpleGraph V}
    (S : Set V) (h : ¬ SimpleGraph.IsIndContained T G) :
    ¬ SimpleGraph.IsIndContained T (G.induce S) := by
  rintro ⟨e⟩
  exact h ⟨(Embedding.induce S).comp e⟩

private lemma gyarfas_path_step {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n C : ℕ) (_hn : 1 ≤ n)
    (hnbhd : ∀ v : V, ∀ N : Set V, (∀ u ∈ N, G.Adj v u) → (G.induce N).Colorable C)
    (hnot : ¬ G.Colorable (n * (C + 1))) :
    ∀ k : ℕ, k < n →
      ∃ (p : Fin (k + 1) → V) (S : Set V),
        Function.Injective p ∧
        (∀ a b : Fin (k + 1), G.Adj (p a) (p b) ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧
        p ⟨k, Nat.lt_succ_self k⟩ ∈ S ∧
        (G.induce S).Connected ∧
        (∀ j : Fin (k + 1), j.val < k →
          p j ∉ S ∧ ∀ u ∈ S, u ≠ p ⟨k, Nat.lt_succ_self k⟩ → ¬ G.Adj (p j) u) ∧
        ¬ (G.induce S).Colorable ((n - k) * (C + 1)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hnot_univ : ¬ (G.induce (Set.univ : Set V)).Colorable (n * (C + 1)) := by
      intro ⟨f⟩
      exact hnot ⟨⟨fun v => f ⟨v, Set.mem_univ v⟩, fun h => f.valid h⟩⟩
    obtain ⟨S, _, hconn, _, hSnot⟩ :=
      exists_connected_component_not_colorable G Set.univ (n * (C + 1)) hnot_univ
    obtain ⟨⟨v0, hv0⟩⟩ := hconn.nonempty
    refine ⟨fun _ => v0, S, ?_, ?_, hv0, hconn, ?_, ?_⟩
    · intro a b _
      exact Fin.ext (show a.val = b.val by have := a.isLt; have := b.isLt; omega)
    · intro a b
      have ha : a.val = 0 := Nat.lt_one_iff.mp a.isLt
      have hb : b.val = 0 := Nat.lt_one_iff.mp b.isLt
      constructor
      · intro hadj; exact absurd hadj (G.loopless.irrefl v0)
      · intro h; omega
    · intro j hj; omega
    · simpa using hSnot
  | succ k ih =>
    intro hkn
    obtain ⟨p, S, hinj, hadj, hvS, hconn, hisol, hSnot⟩ := ih (by omega)
    let v : V := p ⟨k, Nat.lt_succ_self k⟩
    let N : Set V := {u ∈ S | G.Adj v u}
    let R : Set V := S \ ({v} ∪ N)
    have hN_col : (G.induce N).Colorable C := hnbhd v N (fun _ hu => hu.2)
    have hvN_col : (G.induce ({v} ∪ N)).Colorable (C + 1) := by
      have h1 := colorable_induce_union hN_col (colorable_induce_singleton G v)
      rwa [Set.union_comm] at h1
    have hS_eq : S = ({v} ∪ N) ∪ R := by
      ext x
      constructor
      · intro hx
        by_cases h1 : x ∈ ({v} ∪ N)
        · exact Or.inl h1
        · exact Or.inr ⟨hx, h1⟩
      · rintro (h1 | ⟨hx, _⟩)
        · rcases h1 with rfl | ⟨hx, _⟩
          · exact hvS
          · exact hx
        · exact hx
    have hRnot : ¬ (G.induce R).Colorable ((n - (k + 1)) * (C + 1)) := by
      intro hRcol
      have hcolS : (G.induce S).Colorable ((C + 1) + (n - (k + 1)) * (C + 1)) := by
        rw [hS_eq]
        exact colorable_induce_union hvN_col hRcol
      have hmul : (C + 1) + (n - (k + 1)) * (C + 1) = (n - k) * (C + 1) := by
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hmul] at hcolS
      exact hSnot hcolS
    obtain ⟨K, hKR, hKconn, hKisol, hKnot⟩ :=
      exists_connected_component_not_colorable G R ((n - (k + 1)) * (C + 1)) hRnot
    obtain ⟨⟨z0, hz0⟩⟩ := hKconn.nonempty
    have hz0S : z0 ∈ S := (hKR hz0).1
    have hv_notK : v ∉ K := fun hvK => (hKR hvK).2 (Or.inl rfl)
    obtain ⟨w⟩ := hconn.preconnected ⟨v, hvS⟩ ⟨z0, hz0S⟩
    obtain ⟨uS, yS, hu_notK, hy_K, huy⟩ := walk_exit_set w hv_notK hz0
    have huN : uS.1 ∈ N := by
      by_contra hu_notN
      have hu_ne_v : uS.1 ≠ v := by
        intro heq
        rw [heq] at huy
        exact (hKR hy_K).2 (Or.inr ⟨(hKR hy_K).1, huy⟩)
      have huR : uS.1 ∈ R := ⟨uS.2, fun h => h.elim hu_ne_v hu_notN⟩
      exact hKisol yS.1 hy_K uS.1 huR hu_notK huy.symm
    let u : V := uS.1
    let S' : Set V := insert u K
    have hS'_sub : S' ⊆ S := by
      intro x hx
      rcases hx with rfl | hxK
      · exact huN.1
      · exact (hKR hxK).1
    have hv_notS' : v ∉ S' := by
      rintro (hvu | hvK)
      · exact G.loopless.irrefl v (hvu ▸ huN.2)
      · exact hv_notK hvK
    have hS'conn : (G.induce S').Connected := by
      refine { preconnected := ?_, nonempty := ⟨⟨u, Or.inl rfl⟩⟩ }
      have hreach_y : ∀ x : S', (G.induce S').Reachable x ⟨yS.1, Or.inr hy_K⟩ := by
        rintro ⟨x, rfl | hxK⟩
        · exact Adj.reachable huy
        · obtain ⟨wx⟩ := hKconn.preconnected ⟨x, hxK⟩ ⟨yS.1, hy_K⟩
          let incl : G.induce K →g G.induce S' :=
            { toFun := fun t => ⟨t.1, Or.inr t.2⟩, map_rel' := fun h => h }
          exact ⟨wx.map incl⟩
      intro a b
      exact (hreach_y a).trans (hreach_y b).symm
    let p' : Fin (k + 2) → V := Fin.snoc p u
    have hp'_last : p' (Fin.last (k + 1)) = u := Fin.snoc_last (α := fun _ => V) u p
    have hp'_cast : ∀ j : Fin (k + 1), p' j.castSucc = p j := fun j =>
      Fin.snoc_castSucc (α := fun _ => V) u p j
    have hu_not_prev : ∀ j : Fin (k + 1), p j ≠ u := by
      intro j heq
      by_cases hjk : j.val < k
      · exact (hisol j hjk).1 (heq ▸ huN.1)
      · have hjlt := j.isLt
        have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show j.val = k by omega)
        rw [hj] at heq
        have hvu : v = u := heq
        exact G.loopless.irrefl v (hvu ▸ huN.2)
    refine ⟨p', S', ?_, ?_, ?_, hS'conn, ?_, ?_⟩
    · -- Injective p'
      intro a b
      refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
      · intro _; rfl
      · intro b' hab'
        rw [hp'_last, hp'_cast] at hab'
        exact absurd hab'.symm (hu_not_prev b')
      · intro a' hab'
        rw [hp'_last, hp'_cast] at hab'
        exact absurd hab' (hu_not_prev a')
      · intro a' b' hab'
        rw [hp'_cast, hp'_cast] at hab'
        exact congrArg Fin.castSucc (hinj hab')
    · -- Adjacency of p'
      intro a b
      refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
      · simp [hp'_last]
      · intro b'
        rw [hp'_last, hp'_cast]
        by_cases hbk : b'.val = k
        · have hb' : b' = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hbk
          rw [hb']
          constructor
          · intro _; exact Or.inr (by simp)
          · intro _; exact huN.2.symm
        · have hblt := b'.isLt
          have hlt : b'.val < k := by omega
          have hne_uv : u ≠ v := fun h => G.loopless.irrefl v (h ▸ huN.2)
          have hnotadj : ¬ G.Adj (p b') u := (hisol b' hlt).2 u huN.1 hne_uv
          constructor
          · intro h; exact absurd h.symm hnotadj
          · intro h; simp at h; omega
      · intro a'
        rw [hp'_last, hp'_cast]
        by_cases hak : a'.val = k
        · have ha' : a' = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hak
          rw [ha']
          constructor
          · intro _; exact Or.inl (by simp)
          · intro _; exact huN.2
        · have halt := a'.isLt
          have hlt : a'.val < k := by omega
          have hne_uv : u ≠ v := fun h => G.loopless.irrefl v (h ▸ huN.2)
          have hnotadj : ¬ G.Adj (p a') u := (hisol a' hlt).2 u huN.1 hne_uv
          constructor
          · intro h; exact absurd h hnotadj
          · intro h; simp at h; omega
      · intro a' b'
        rw [hp'_cast, hp'_cast]
        exact hadj b' a'
    · -- p' (k + 1) ∈ S'
      change p' (Fin.last (k + 1)) ∈ S'
      rw [hp'_last]; exact Or.inl rfl
    · -- Isolation of previous vertices from S' \ {u}
      intro j hj
      have hj_eq : j = (⟨j.val, hj⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
      change p' j ∉ S' ∧ ∀ w ∈ S', w ≠ p' (Fin.last (k + 1)) → ¬ G.Adj (p' j) w
      rw [hj_eq, hp'_cast, hp'_last]
      by_cases hjk : j.val < k
      · refine ⟨fun hx => (hisol ⟨j.val, hj⟩ hjk).1 (hS'_sub hx), ?_⟩
        intro w hw _
        have hwv : w ≠ v := fun h => hv_notS' (h ▸ hw)
        exact (hisol ⟨j.val, hj⟩ hjk).2 w (hS'_sub hw) hwv
      · have hjval : j.val = k := by omega
        have hjeq : (⟨j.val, hj⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjval
        rw [hjeq]
        refine ⟨hv_notS', ?_⟩
        intro w hw hwu
        have hwK : w ∈ K := hw.resolve_left hwu
        exact fun hadjv => (hKR hwK).2 (Or.inr ⟨(hKR hwK).1, hadjv⟩)
    · -- ¬ (G.induce S').Colorable ((n - (k + 1)) * (C + 1))
      intro hcol
      exact hKnot (colorable_induce_mono (fun x hx => Or.inr hx) hcol)

private lemma colorable_of_not_indContained_path (n : ℕ) :
    ∀ (w : ℕ) {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ SimpleGraph.IsIndContained (pathGraph n) G →
      G.cliqueNum ≤ w →
      G.Colorable (gyarfasBound n w) := by
  intro w
  induction w with
  | zero =>
    intro V _ _ G _ _ hw
    have hV : IsEmpty V := by
      by_contra hne
      rw [not_isEmpty_iff] at hne
      have hpos : G.cliqueNum ≠ 0 := G.cliqueNum_ne_zero_of_finite
      omega
    exact ⟨⟨fun v => hV.elim v, fun {v} => hV.elim v⟩⟩
  | succ w ih =>
    intro V _ _ G _ hfree hw
    by_cases hn0 : n = 0
    · subst hn0
      exfalso
      exact hfree ⟨⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun {a} => Fin.elim0 a⟩⟩
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      by_contra hnot
      have hnbhd : ∀ v : V, ∀ N : Set V, (∀ u ∈ N, G.Adj v u) →
          (G.induce N).Colorable (gyarfasBound n w) := by
        intro v N hN
        classical
        have hfreeN := not_indContained_induce N hfree
        have hclN := cliqueNum_induce_nbhd_le G v N hN w hw
        exact ih (G.induce N) hfreeN hclN
      obtain ⟨p, _, hinj, hadj, _, _, _, _⟩ :=
        gyarfas_path_step G n (gyarfasBound n w) hn hnbhd hnot (n - 1) (by omega)
      let p' : Fin n → V := fun i => p ⟨i.val, by omega⟩
      apply hfree
      refine ⟨⟨⟨p', ?_⟩, ?_⟩⟩
      · intro a b hab
        have heq : (⟨a.val, by omega⟩ : Fin (n - 1 + 1)) = ⟨b.val, by omega⟩ := hinj hab
        exact Fin.ext (congrArg (fun t : Fin (n - 1 + 1) => t.val) heq)
      · intro a b
        rw [pathGraph_adj]
        exact hadj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩

/--
**Paths (Gyárfás 1987).**

For every $n$, the class of $P_n$-free graphs is $\chi$-bounded. For $n \ge 2$ and
nonempty $G$, Gyárfás's argument gives $\chi(G) \le (n-1)^{\omega(G) - 1}$.

*Reference:* [Gy87].
-/
theorem gyarfas_sumner_conjecture.variants.path (n : ℕ) :
    ∃ f : ℕ → ℕ, IsChiBoundedBy (pathGraph n) f := by
  refine ⟨gyarfasBound n, ?_⟩
  intro V _ _ G _ hfree
  exact (colorable_of_not_indContained_path n G.cliqueNum G hfree le_rfl).chromaticNumber_le

end GyarfasSumnerConjecture
