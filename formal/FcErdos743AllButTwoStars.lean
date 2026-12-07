import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

open SimpleGraph

namespace Erdos743

def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

section Helpers

private lemma disjoint_edgeSet_of_forall_not_adj {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : ∀ u v, G₁.Adj u v → ¬ G₂.Adj u v) : Disjoint G₁.edgeSet G₂.edgeSet := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  induction e with
  | h u v => exact h u v he₁ he₂

private lemma not_adj_of_disjoint_edgeSet {V : Type*} {G₁ G₂ : SimpleGraph V}
    (h : Disjoint G₁.edgeSet G₂.edgeSet) {u v : V} (h₁ : G₁.Adj u v) (h₂ : G₂.Adj u v) : False :=
  Set.disjoint_left.mp h (show s(u, v) ∈ G₁.edgeSet from h₁) (show s(u, v) ∈ G₂.edgeSet from h₂)

private lemma map_adj_iff_of_injective {V W : Type*} {f : V → W} (hf : Function.Injective f)
    {G : SimpleGraph V} {u v : W} :
    (G.map f).Adj u v ↔ ∃ u' v' : V, G.Adj u' v' ∧ f u' = u ∧ f v' = v :=
  SimpleGraph.map_adj ⟨f, hf⟩ G u v

private lemma card_compl_singleton_fin {n : ℕ} (x : Fin n) :
    Fintype.card ({x}ᶜ : Set (Fin n)) = n - 1 := by
  classical
  rw [Fintype.card_compl_set, Fintype.card_fin]
  simp

private lemma card_compl_pair_fin {n : ℕ} {x₁ x₂ : Fin n} (h : x₁ ≠ x₂) :
    Fintype.card ({x₁, x₂}ᶜ : Set (Fin n)) = n - 2 := by
  classical
  rw [Fintype.card_compl_set, Fintype.card_fin]
  have h2 : Fintype.card ({x₁, x₂} : Set (Fin n)) = 2 := by
    rw [← Set.toFinset_card]
    simp [Finset.card_pair h]
  omega

private lemma isTree_induce_compl_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {v : V} (hv : G.degree v = 1) :
    (G.induce ({v}ᶜ : Set V)).IsTree :=
  ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce _⟩

private lemma isTree_induce_compl_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree)
    {x₁ x₂ y₁ y₂ : V} (h12 : x₁ ≠ x₂) (h14 : x₁ ≠ y₂)
    (hx₁ : ∀ w, G.Adj x₁ w ↔ w = y₁) (hx₂ : ∀ w, G.Adj x₂ w ↔ w = y₂) :
    (G.induce ({x₁, x₂}ᶜ : Set V)).IsTree := by
  have hdeg₁ : G.degree x₁ = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr ⟨y₁, (hx₁ y₁).mpr rfl, fun w hw => (hx₁ w).mp hw⟩
  have hT₁ : (G.induce ({x₁}ᶜ : Set V)).IsTree := isTree_induce_compl_singleton hG hdeg₁
  let x₂' : ({x₁}ᶜ : Set V) := ⟨x₂, by simp [h12.symm]⟩
  let y₂' : ({x₁}ᶜ : Set V) := ⟨y₂, by simp [h14.symm]⟩
  have hdeg₂ : (G.induce ({x₁}ᶜ : Set V)).degree x₂' = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨y₂', (hx₂ y₂).mpr rfl, fun w hw => ?_⟩
    exact Subtype.ext ((hx₂ w.1).mp hw)
  have hT₂ : ((G.induce ({x₁}ᶜ : Set V)).induce ({x₂'}ᶜ : Set ({x₁}ᶜ : Set V))).IsTree :=
    isTree_induce_compl_singleton hT₁ hdeg₂
  let iso : G.induce ({x₁, x₂}ᶜ : Set V) ≃g
      (G.induce ({x₁}ᶜ : Set V)).induce ({x₂'}ᶜ : Set ({x₁}ᶜ : Set V)) :=
    { toFun := fun v =>
        ⟨⟨v.1, by
            have hv := v.2
            rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
            exact hv.1⟩,
          by
            have hv := v.2
            rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
            intro h
            exact hv.2 (congrArg Subtype.val h)⟩
      invFun := fun v =>
        ⟨v.1.1, by
          have h1 : v.1.1 ≠ x₁ := v.1.2
          have h2 : v.1 ≠ x₂' := v.2
          rw [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨h1, fun h => h2 (Subtype.ext h)⟩⟩
      left_inv := fun v => by ext; rfl
      right_inv := fun v => by ext; rfl
      map_rel_iff' := Iff.rfl }
  exact (Iso.isTree_iff iso).mpr hT₂

/-- If `G` is a finite tree that is not a star, then `G` has two distinct leaves `x₁ ≠ x₂`
with distinct unique neighbors `y₁ ≠ y₂`, and all four vertices `x₁, x₂, y₁, y₂` are distinct. -/
private lemma exists_two_leaves_ne_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hns : ∀ c : V, G ≠ starGraph c) :
    ∃ x₁ x₂ y₁ y₂ : V,
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ x₁ ≠ y₁ ∧ x₂ ≠ y₂ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧
      (∀ w, G.Adj x₁ w ↔ w = y₁) ∧ (∀ w, G.Adj x₂ w ↔ w = y₂) := by
  have : Nonempty V := hG.connected.nonempty
  have ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hlen3 : 3 ≤ p.length := by
    by_contra hlt
    push Not at hlt
    have hcases : p.length = 0 ∨ p.length = 1 ∨ p.length = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · apply hns u
      ext a b
      have ha : a = u := by
        obtain ⟨q, hq⟩ := hG.connected.exists_isPath u a
        have hq0 : q.length = 0 := by have := hmax _ _ q hq; omega
        exact (Walk.eq_of_length_eq_zero hq0).symm
      have hb : b = u := by
        obtain ⟨q, hq⟩ := hG.connected.exists_isPath u b
        have hq0 : q.length = 0 := by have := hmax _ _ q hq; omega
        exact (Walk.eq_of_length_eq_zero hq0).symm
      subst ha; subst hb
      simp
    · apply hns u
      ext a b
      have hadj_uv : G.Adj u v := by
        cases p with
        | nil => simp at h1
        | cons h p' =>
          cases p' with
          | nil => exact h
          | cons _ _ => simp at h1
      have h_all : ∀ w : V, w = u ∨ w = v := by
        intro w
        by_contra hw
        push Not at hw
        obtain ⟨q, hq⟩ := hG.connected.exists_isPath u w
        have hq1 : q.length ≤ 1 := by have := hmax _ _ q hq; omega
        have hq_ne0 : q.length ≠ 0 := fun hz => hw.1 (Walk.eq_of_length_eq_zero hz).symm
        have hadj_uw : G.Adj u w := by
          cases q with
          | nil => simp at hq_ne0
          | cons h q' =>
            cases q' with
            | nil => exact h
            | cons _ _ => simp at hq1
        let p2 : G.Walk w v := Walk.cons hadj_uw.symm (Walk.cons hadj_uv Walk.nil)
        have hp2 : p2.IsPath := by
          rw [Walk.isPath_def]
          simp [p2, hw.1, hw.2, hadj_uv.ne]
        have := hmax _ _ p2 hp2
        simp [p2] at this
        omega
      rcases h_all a with rfl | rfl <;> rcases h_all b with rfl | rfl <;>
        simp [starGraph_adj, hadj_uv, hadj_uv.symm, hadj_uv.ne, hadj_uv.ne.symm]
    · cases p with
      | nil => simp at h2
      | cons huc p1 =>
        cases p1 with
        | nil => simp at h2
        | cons hcv p2 =>
          cases p2 with
          | cons _ _ => simp at h2
          | nil =>
            rename_i c
            have huv : u ≠ v := by
              rw [Walk.isPath_def] at hp
              simp at hp
              exact hp.1.2
            apply hns c
            have hadj_c : ∀ w : V, w ≠ c → G.Adj c w := by
              intro w hwc
              obtain ⟨q, hq⟩ := hG.connected.exists_isPath c w
              have hq2 : q.length ≤ 2 := by have := hmax _ _ q hq; omega
              cases q with
              | nil => exact absurd rfl hwc
              | cons hcx q1 =>
                cases q1 with
                | nil => exact hcx
                | cons hxw q2 =>
                  cases q2 with
                  | cons _ _ => simp at hq2
                  | nil =>
                    rename_i x
                    have hxc : x ≠ c := hcx.ne.symm
                    have hwx : w ≠ x := hxw.ne.symm
                    by_cases hxu : x = u
                    · subst hxu
                      have hwv : w ≠ v := by
                        intro h; subst w
                        let cyc : G.Walk v v :=
                          Walk.cons hcv.symm (Walk.cons huc.symm (Walk.cons hxw Walk.nil))
                        have hcyc : cyc.IsCycle := by
                          rw [Walk.isCycle_def]
                          refine ⟨?_, by simp [cyc], ?_⟩
                          · rw [Walk.isTrail_def]
                            simp [cyc, hcv.ne, hxc.symm, huv, huv.symm]
                          · simp [cyc, huc.ne.symm, hcv.ne, huv]
                        exact hG.isAcyclic cyc hcyc
                      let p3 : G.Walk v w :=
                        Walk.cons hcv.symm (Walk.cons hcx (Walk.cons hxw Walk.nil))
                      have hp3 : p3.IsPath := by
                        rw [Walk.isPath_def]
                        simp [p3, hcv.ne.symm, huv.symm, hwv.symm, hcx.ne, hwc.symm, hwx.symm]
                      have := hmax _ _ p3 hp3
                      simp [p3] at this
                    · have hwu : w ≠ u := by
                        intro h; subst w
                        let cyc : G.Walk u u :=
                          Walk.cons huc (Walk.cons hcx (Walk.cons hxw Walk.nil))
                        have hcyc : cyc.IsCycle := by
                          rw [Walk.isCycle_def]
                          refine ⟨?_, by simp [cyc], ?_⟩
                          · rw [Walk.isTrail_def]
                            simp [cyc, huc.ne, huc.ne.symm, hcx.ne, hxu, Ne.symm hxu]
                          · simp [cyc, hcx.ne, huc.ne.symm, hxu]
                        exact hG.isAcyclic cyc hcyc
                      let p3 : G.Walk u w :=
                        Walk.cons huc (Walk.cons hcx (Walk.cons hxw Walk.nil))
                      have hp3 : p3.IsPath := by
                        rw [Walk.isPath_def]
                        simp [p3, huc.ne, Ne.symm hxu, hwu.symm, hcx.ne, hwc.symm, hwx.symm]
                      have := hmax _ _ p3 hp3
                      simp [p3] at this
            ext a b
            rw [starGraph_adj]
            constructor
            · intro hab
              refine ⟨hab.ne, ?_⟩
              by_contra hne
              push Not at hne
              have hac : G.Adj c a := hadj_c a hne.1
              have hbc : G.Adj c b := hadj_c b hne.2
              let cyc : G.Walk c c := Walk.cons hac (Walk.cons hab (Walk.cons hbc.symm Walk.nil))
              have hcyc : cyc.IsCycle := by
                rw [Walk.isCycle_def]
                refine ⟨?_, by simp [cyc], ?_⟩
                · rw [Walk.isTrail_def]
                  simp [cyc, hac.ne, hab.ne, hbc.ne, hne.1, hne.2]
                · simp [cyc, hab.ne, hne.1, hne.2]
              exact hG.isAcyclic cyc hcyc
            · rintro ⟨hne, rfl | rfl⟩
              · exact hadj_c b hne.symm
              · exact (hadj_c a hne).symm
  have hnil : ¬p.Nil := by
    intro h
    rw [Walk.length_eq_zero_iff.mpr h] at hlen3
    omega
  have hu_adj : ∀ w, G.Adj u w ↔ w = p.snd := by
    intro w
    constructor
    · intro hadj
      apply hG.isAcyclic.eq_snd_of_adj_start hp hadj
      have hnp : ¬(p.cons hadj.symm).IsPath := by
        intro hcp
        have := hmax _ _ (p.cons hadj.symm) hcp
        rw [Walk.length_cons] at this
        omega
      rw [Walk.cons_isPath_iff] at hnp
      push Not at hnp
      exact hnp hp
    · rintro rfl; exact p.adj_snd hnil
  have hv_adj : ∀ w, G.Adj v w ↔ w = p.penultimate := by
    intro w
    constructor
    · intro hadj
      apply hG.isAcyclic.eq_penultimate_of_adj_end hp hadj
      have hnp : ¬(p.concat hadj).IsPath := by
        intro hcp
        have := hmax _ _ (p.concat hadj) hcp
        rw [Walk.length_concat] at this
        omega
      rw [Walk.isPath_concat] at hnp
      push Not at hnp
      exact hnp hp
    · rintro rfl; exact (p.adj_penultimate hnil).symm
  have hnodup := hp.support_nodup
  have hget_inj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j := by
    intro i j hi hj heq
    have hlen_sup : p.support.length = p.length + 1 := Walk.length_support p
    have hi' : i < p.support.length := by omega
    have hj' : j < p.support.length := by omega
    have h1 : p.support[i]'hi' = p.getVert i := (Walk.getVert_eq_support_getElem p hi).symm
    have h2 : p.support[j]'hj' = p.getVert j := (Walk.getVert_eq_support_getElem p hj).symm
    exact (List.Nodup.getElem_inj_iff hnodup).mp (by rw [h1, h2, heq])
  have hu_eq : u = p.getVert 0 := by simp
  have hv_eq : v = p.getVert p.length := by simp
  have hy1_eq : p.snd = p.getVert 1 := by cases p <;> rfl
  have hy2_eq : p.penultimate = p.getVert (p.length - 1) := rfl
  refine ⟨u, v, p.snd, p.penultimate, ?_, ?_, ?_, ?_, ?_, ?_, hu_adj, hv_adj⟩
  · intro h
    have := hget_inj 0 p.length (by omega) le_rfl (hu_eq.symm.trans (h.trans hv_eq))
    omega
  · intro h
    have := hget_inj 1 (p.length - 1) (by omega) (by omega) (hy1_eq.symm.trans (h.trans hy2_eq))
    omega
  · exact (p.adj_snd hnil).ne
  · exact (p.adj_penultimate hnil).ne.symm
  · intro h
    have := hget_inj 0 (p.length - 1) (by omega) (by omega) (hu_eq.symm.trans (h.trans hy2_eq))
    omega
  · intro h
    have := hget_inj p.length 1 le_rfl (by omega) (hv_eq.symm.trans (h.trans hy1_eq))
    omega

private lemma four_le_of_isTree_not_star {k : ℕ} {G : SimpleGraph (Fin k)}
    (hG : G.IsTree) (hns : ∀ c : Fin k, G ≠ starGraph c) : 4 ≤ k := by
  classical
  obtain ⟨x₁, x₂, y₁, y₂, h12, h34, h13, h24, h14, h23, _, _⟩ :=
    exists_two_leaves_ne_neighbors hG hns
  have hcard : ({x₁, x₂, y₁, y₂} : Finset (Fin k)).card = 4 := by
    simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]
  have hle := Finset.card_le_univ ({x₁, x₂, y₁, y₂} : Finset (Fin k))
  rw [hcard, Fintype.card_fin] at hle
  exact hle

/-- Case A: `T n` is a star; pack `T 2, ..., T (n - 1)` into `Fin (n - 1)` and place `T n` at `n - 1`. -/
private lemma packing_step_caseA {n : ℕ} (hn3 : 3 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (c : Fin n) (hc : T n = starGraph c)
    (hpack : IsPacking (n - 1) (Set.Icc 2 (n - 1)) T) :
    IsPacking n (Set.Icc 2 n) T := by
  classical
  obtain ⟨f', hf'_inj, hf'_disj⟩ := hpack
  let cast1 : Fin (n - 1) → Fin n := fun i => ⟨i.1, by omega⟩
  let v₀ : Fin n := ⟨n - 1, by omega⟩
  have hcast1_inj : Function.Injective cast1 := fun i j h =>
    Fin.ext (by simpa [cast1] using congrArg Fin.val h)
  have hcast1_ne : ∀ i, cast1 i ≠ v₀ := fun i h => by
    have := congrArg Fin.val h; simp [cast1, v₀] at this; omega
  have hcard_c : Fintype.card {i : Fin n // i ≠ c} = Fintype.card (Fin (n - 1)) := by
    simp [Fintype.card_subtype_compl]
  let e_c : {i : Fin n // i ≠ c} ≃ Fin (n - 1) := Fintype.equivOfCardEq hcard_c
  let fn : Fin n → Fin n := fun i => if h : i = c then v₀ else cast1 (e_c ⟨i, h⟩)
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    dsimp [fn] at hij
    split_ifs at hij with hi hj hj
    · exact hi.trans hj.symm
    · exact absurd hij.symm (hcast1_ne _)
    · exact absurd hij (hcast1_ne _)
    · have := e_c.injective (hcast1_inj hij)
      exact congrArg Subtype.val this
  let f : (k : Set.Icc 2 n) → Fin k → Fin n := fun k =>
    if hk : (k : ℕ) = n then
      fun i => fn (Fin.cast hk i)
    else
      fun i => cast1 (f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ i)
  have hf_inj : ∀ k : Set.Icc 2 n, Function.Injective (f k) := by
    intro k
    dsimp [f]
    split_ifs with hk
    · exact hfn_inj.comp (Fin.cast_injective hk)
    · exact hcast1_inj.comp (hf'_inj ⟨k.1, k.2.1, by have := k.2.2; omega⟩)
  refine ⟨f, hf_inj, ?_⟩
  intro k l hkl
  have hk_ne : (k : ℕ) ≠ n := by have := l.2.2; omega
  by_cases hl_eq : (l : ℕ) = n
  · apply disjoint_edgeSet_of_forall_not_adj
    intro u v huv_k huv_l
    rw [map_adj_iff_of_injective (hf_inj k)] at huv_k
    rw [map_adj_iff_of_injective (hf_inj l)] at huv_l
    obtain ⟨u₁, v₁, _, hu₁, hv₁⟩ := huv_k
    obtain ⟨u₂, v₂, hadj₂, hu₂, hv₂⟩ := huv_l
    dsimp [f] at hu₁ hv₁ hu₂ hv₂
    rw [dite_eq_right hk_ne] at hu₁ hv₁
    rw [dite_eq_left hl_eq] at hu₂ hv₂
    have hadj_star : (starGraph c).Adj (Fin.cast hl_eq u₂) (Fin.cast hl_eq v₂) := by
      cases l with | mk lv hlv =>
        dsimp at hl_eq; subst hl_eq
        simpa [hc] using hadj₂
    rw [starGraph_adj] at hadj_star
    rcases hadj_star.2 with huc | hvc
    · rw [huc] at hu₂; simp [fn] at hu₂
      exact hcast1_ne _ (hu₁.trans hu₂.symm)
    · rw [hvc] at hv₂; simp [fn] at hv₂
      exact hcast1_ne _ (hv₁.trans hv₂.symm)
  · apply disjoint_edgeSet_of_forall_not_adj
    intro u v huv_k huv_l
    rw [map_adj_iff_of_injective (hf_inj k)] at huv_k
    rw [map_adj_iff_of_injective (hf_inj l)] at huv_l
    obtain ⟨u₁, v₁, hadj₁, hu₁, hv₁⟩ := huv_k
    obtain ⟨u₂, v₂, hadj₂, hu₂, hv₂⟩ := huv_l
    dsimp [f] at hu₁ hv₁ hu₂ hv₂
    rw [dite_eq_right hk_ne] at hu₁ hv₁
    rw [dite_eq_right hl_eq] at hu₂ hv₂
    have hu' : f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ u₁ =
        f' ⟨l.1, l.2.1, by have := l.2.2; omega⟩ u₂ := hcast1_inj (hu₁.trans hu₂.symm)
    have hv' : f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ v₁ =
        f' ⟨l.1, l.2.1, by have := l.2.2; omega⟩ v₂ := hcast1_inj (hv₁.trans hv₂.symm)
    have hdisj := hf'_disj ⟨k.1, k.2.1, by have := k.2.2; omega⟩
      ⟨l.1, l.2.1, by have := l.2.2; omega⟩ hkl
    refine not_adj_of_disjoint_edgeSet hdisj
      (u := f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ u₁)
      (v := f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ v₁) ?_ ?_
    · rw [map_adj_iff_of_injective (hf'_inj _)]
      exact ⟨u₁, v₁, hadj₁, rfl, rfl⟩
    · rw [map_adj_iff_of_injective (hf'_inj _)]
      exact ⟨u₂, v₂, hadj₂, hu'.symm, hv'.symm⟩

/-- Case B: `T (n - 1)` is a star and `T n` has a leaf `x` with unique neighbor `y`. -/
private lemma packing_step_caseB {n : ℕ} (hn3 : 3 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (c : Fin (n - 1)) (hc : T (n - 1) = starGraph c)
    (x y : Fin n) (hxy_adj : (T n).Adj x y) (hx_adj : ∀ w, (T n).Adj x w ↔ w = y)
    (e_x : Fin (n - 1) ≃ ({x}ᶜ : Set (Fin n)))
    (T' : (k : ℕ) → SimpleGraph (Fin k))
    (hT'_eq : ∀ k, T' k = if h : k = n - 1 then h ▸ (T n).comap (Subtype.val ∘ e_x) else T k)
    (hpack : IsPacking (n - 1) (Set.Icc 2 (n - 1)) T') :
    IsPacking n (Set.Icc 2 n) T := by
  classical
  obtain ⟨f', hf'_inj, hf'_disj⟩ := hpack
  let cast1 : Fin (n - 1) → Fin n := fun i => ⟨i.1, by omega⟩
  let v₀ : Fin n := ⟨n - 1, by omega⟩
  have hcast1_inj : Function.Injective cast1 := fun i j h =>
    Fin.ext (by simpa [cast1] using congrArg Fin.val h)
  have hcast1_ne : ∀ i, cast1 i ≠ v₀ := fun i h => by
    have := congrArg Fin.val h; simp [cast1, v₀] at this; omega
  let fn1_raw : Fin (n - 1) → Fin (n - 1) := f' ⟨n - 1, by omega, le_rfl⟩
  have hfn1_raw_inj : Function.Injective fn1_raw := hf'_inj ⟨n - 1, by omega, le_rfl⟩
  let fn : Fin n → Fin n := fun i =>
    if h : i = x then v₀ else cast1 (fn1_raw (e_x.symm ⟨i, by simp [h]⟩))
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    dsimp [fn] at hij
    split_ifs at hij with hi hj hj
    · exact hi.trans hj.symm
    · exact absurd hij.symm (hcast1_ne _)
    · exact absurd hij (hcast1_ne _)
    · have := e_x.symm.injective (hfn1_raw_inj (hcast1_inj hij))
      exact congrArg Subtype.val this
  let y_sub : ({x}ᶜ : Set (Fin n)) := ⟨y, by simp [hxy_adj.ne.symm]⟩
  let p₀ : Fin (n - 1) := fn1_raw (e_x.symm y_sub)
  have hcard_cp : Fintype.card {i : Fin (n - 1) // i ≠ c} =
      Fintype.card {j : Fin (n - 1) // j ≠ p₀} := by
    simp [Fintype.card_subtype_compl]
  let e_cp : {i : Fin (n - 1) // i ≠ c} ≃ {j : Fin (n - 1) // j ≠ p₀} :=
    Fintype.equivOfCardEq hcard_cp
  let fn1 : Fin (n - 1) → Fin n := fun i =>
    if h : i = c then v₀ else cast1 (e_cp ⟨i, h⟩).1
  have hfn1_inj : Function.Injective fn1 := by
    intro i j hij
    dsimp [fn1] at hij
    split_ifs at hij with hi hj hj
    · exact hi.trans hj.symm
    · exact absurd hij.symm (hcast1_ne _)
    · exact absurd hij (hcast1_ne _)
    · have := e_cp.injective (Subtype.ext (hcast1_inj hij))
      exact congrArg Subtype.val this
  let f : (k : Set.Icc 2 n) → Fin k → Fin n := fun k =>
    if hkn : (k : ℕ) = n then
      fun i => fn (Fin.cast hkn i)
    else if hkn1 : (k : ℕ) = n - 1 then
      fun i => fn1 (Fin.cast hkn1 i)
    else
      fun i => cast1 (f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ i)
  have hf_inj : ∀ k : Set.Icc 2 n, Function.Injective (f k) := by
    intro k; dsimp [f]
    split_ifs with hkn hkn1
    · exact hfn_inj.comp (Fin.cast_injective hkn)
    · exact hfn1_inj.comp (Fin.cast_injective hkn1)
    · exact hcast1_inj.comp (hf'_inj ⟨k.1, k.2.1, by have := k.2.2; omega⟩)
  refine ⟨f, hf_inj, ?_⟩
  intro k l hkl
  have hk_ne_n : (k : ℕ) ≠ n := by have := l.2.2; omega
  by_cases hl_n : (l : ℕ) = n
  · by_cases hk_n1 : (k : ℕ) = n - 1
    · apply disjoint_edgeSet_of_forall_not_adj
      intro u v huv_k huv_l
      rw [map_adj_iff_of_injective (hf_inj k)] at huv_k
      rw [map_adj_iff_of_injective (hf_inj l)] at huv_l
      obtain ⟨u₁, v₁, hadj₁, hu₁, hv₁⟩ := huv_k
      obtain ⟨u₂, v₂, hadj₂, hu₂, hv₂⟩ := huv_l
      dsimp [f] at hu₁ hv₁ hu₂ hv₂
      rw [dite_eq_right hk_ne_n, dite_eq_left hk_n1] at hu₁ hv₁
      rw [dite_eq_left hl_n] at hu₂ hv₂
      have hadj_star : (starGraph c).Adj (Fin.cast hk_n1 u₁) (Fin.cast hk_n1 v₁) := by
        cases k with | mk kv hkv =>
          dsimp at hk_n1; subst hk_n1; simpa [hc] using hadj₁
      have hadj_Tn : (T n).Adj (Fin.cast hl_n u₂) (Fin.cast hl_n v₂) := by
        cases l with | mk lv hlv =>
          dsimp at hl_n; subst hl_n; simpa using hadj₂
      rw [starGraph_adj] at hadj_star
      set a₁ := Fin.cast hk_n1 u₁
      set b₁ := Fin.cast hk_n1 v₁
      set a₂ := Fin.cast hl_n u₂
      set b₂ := Fin.cast hl_n v₂
      rcases hadj_star.2 with ha₁c | hb₁c
      · have hb₁ : b₁ ≠ c := by rw [← ha₁c]; exact hadj_star.1.symm
        rw [ha₁c] at hu₁
        simp [fn1, hb₁] at hu₁ hv₁
        have ha₂ : a₂ = x := by
          by_contra hne
          simp [fn, hne] at hu₂
          exact hcast1_ne _ (hu₂.trans hu₁.symm)
        rw [ha₂] at hadj_Tn
        have hb₂ : b₂ = y := (hx_adj b₂).mp hadj_Tn
        rw [hb₂] at hv₂
        simp [fn, hxy_adj.ne.symm] at hv₂
        have heq : (e_cp ⟨b₁, hb₁⟩).1 = p₀ := hcast1_inj (hv₁.trans hv₂.symm)
        exact (e_cp ⟨b₁, hb₁⟩).2 heq
      · have ha₁ : a₁ ≠ c := by rw [← hb₁c]; exact hadj_star.1
        rw [hb₁c] at hv₁
        simp [fn1, ha₁] at hu₁ hv₁
        have hb₂ : b₂ = x := by
          by_contra hne
          simp [fn, hne] at hv₂
          exact hcast1_ne _ (hv₂.trans hv₁.symm)
        rw [hb₂] at hadj_Tn
        have ha₂ : a₂ = y := (hx_adj a₂).mp hadj_Tn.symm
        rw [ha₂] at hu₂
        simp [fn, hxy_adj.ne.symm] at hu₂
        have heq : (e_cp ⟨a₁, ha₁⟩).1 = p₀ := hcast1_inj (hu₁.trans hu₂.symm)
        exact (e_cp ⟨a₁, ha₁⟩).2 heq
    · apply disjoint_edgeSet_of_forall_not_adj
      intro u v huv_k huv_l
      rw [map_adj_iff_of_injective (hf_inj k)] at huv_k
      rw [map_adj_iff_of_injective (hf_inj l)] at huv_l
      obtain ⟨u₁, v₁, hadj₁, hu₁, hv₁⟩ := huv_k
      obtain ⟨u₂, v₂, hadj₂, hu₂, hv₂⟩ := huv_l
      dsimp [f] at hu₁ hv₁ hu₂ hv₂
      rw [dite_eq_right hk_ne_n, dite_eq_right hk_n1] at hu₁ hv₁
      rw [dite_eq_left hl_n] at hu₂ hv₂
      have hadj_Tn : (T n).Adj (Fin.cast hl_n u₂) (Fin.cast hl_n v₂) := by
        cases l with | mk lv hlv =>
          dsimp at hl_n; subst hl_n; simpa using hadj₂
      set a₂ := Fin.cast hl_n u₂
      set b₂ := Fin.cast hl_n v₂
      have ha₂_ne : a₂ ≠ x := by
        intro h; rw [h] at hu₂; simp [fn] at hu₂; exact hcast1_ne _ (hu₁.trans hu₂.symm)
      have hb₂_ne : b₂ ≠ x := by
        intro h; rw [h] at hv₂; simp [fn] at hv₂; exact hcast1_ne _ (hv₁.trans hv₂.symm)
      simp [fn, ha₂_ne] at hu₂
      simp [fn, hb₂_ne] at hv₂
      have hu' := hcast1_inj (hu₁.trans hu₂.symm)
      have hv' := hcast1_inj (hv₁.trans hv₂.symm)
      have hk_lt : (k : ℕ) < n - 1 := by have := k.2.2; omega
      have hdisj := hf'_disj ⟨k.1, k.2.1, by omega⟩ ⟨n - 1, by omega, le_rfl⟩ hk_lt
      refine not_adj_of_disjoint_edgeSet hdisj
        (u := f' ⟨k.1, k.2.1, by omega⟩ u₁)
        (v := f' ⟨k.1, k.2.1, by omega⟩ v₁) ?_ ?_
      · rw [map_adj_iff_of_injective (hf'_inj _)]
        refine ⟨u₁, v₁, ?_, rfl, rfl⟩
        rw [hT'_eq k.1, dite_eq_right hk_n1]; exact hadj₁
      · rw [map_adj_iff_of_injective (hf'_inj _)]
        refine ⟨e_x.symm ⟨a₂, by simp [ha₂_ne]⟩, e_x.symm ⟨b₂, by simp [hb₂_ne]⟩, ?_,
          hu'.symm, hv'.symm⟩
        rw [hT'_eq (n - 1), dite_eq_left rfl]
        simpa using hadj_Tn
  · by_cases hl_n1 : (l : ℕ) = n - 1
    · have hk_n1 : (k : ℕ) ≠ n - 1 := by omega
      apply disjoint_edgeSet_of_forall_not_adj
      intro u v huv_k huv_l
      rw [map_adj_iff_of_injective (hf_inj k)] at huv_k
      rw [map_adj_iff_of_injective (hf_inj l)] at huv_l
      obtain ⟨u₁, v₁, _, hu₁, hv₁⟩ := huv_k
      obtain ⟨u₂, v₂, hadj₂, hu₂, hv₂⟩ := huv_l
      dsimp [f] at hu₁ hv₁ hu₂ hv₂
      rw [dite_eq_right hk_ne_n, dite_eq_right hk_n1] at hu₁ hv₁
      rw [dite_eq_right hl_n, dite_eq_left hl_n1] at hu₂ hv₂
      have hadj_star : (starGraph c).Adj (Fin.cast hl_n1 u₂) (Fin.cast hl_n1 v₂) := by
        cases l with | mk lv hlv =>
          dsimp at hl_n1; subst hl_n1; simpa [hc] using hadj₂
      rw [starGraph_adj] at hadj_star
      rcases hadj_star.2 with huc | hvc
      · rw [huc] at hu₂; simp [fn1] at hu₂
        exact hcast1_ne _ (hu₁.trans hu₂.symm)
      · rw [hvc] at hv₂; simp [fn1] at hv₂
        exact hcast1_ne _ (hv₁.trans hv₂.symm)
    · have hk_n1 : (k : ℕ) ≠ n - 1 := by have := l.2.2; omega
      apply disjoint_edgeSet_of_forall_not_adj
      intro u v huv_k huv_l
      rw [map_adj_iff_of_injective (hf_inj k)] at huv_k
      rw [map_adj_iff_of_injective (hf_inj l)] at huv_l
      obtain ⟨u₁, v₁, hadj₁, hu₁, hv₁⟩ := huv_k
      obtain ⟨u₂, v₂, hadj₂, hu₂, hv₂⟩ := huv_l
      dsimp [f] at hu₁ hv₁ hu₂ hv₂
      rw [dite_eq_right hk_ne_n, dite_eq_right hk_n1] at hu₁ hv₁
      rw [dite_eq_right hl_n, dite_eq_right hl_n1] at hu₂ hv₂
      have hu' := hcast1_inj (hu₁.trans hu₂.symm)
      have hv' := hcast1_inj (hv₁.trans hv₂.symm)
      have hdisj := hf'_disj ⟨k.1, k.2.1, by have := k.2.2; omega⟩
        ⟨l.1, l.2.1, by have := l.2.2; omega⟩ hkl
      refine not_adj_of_disjoint_edgeSet hdisj
        (u := f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ u₁)
        (v := f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ v₁) ?_ ?_
      · rw [map_adj_iff_of_injective (hf'_inj _)]
        refine ⟨u₁, v₁, ?_, rfl, rfl⟩
        rw [hT'_eq k.1, dite_eq_right hk_n1]; exact hadj₁
      · rw [map_adj_iff_of_injective (hf'_inj _)]
        refine ⟨u₂, v₂, ?_, hu'.symm, hv'.symm⟩
        rw [hT'_eq l.1, dite_eq_right hl_n1]; exact hadj₂

/-- Case C: Neither `T n` nor `T (n - 1)` is a star (`n ≥ 5`), and `T (n - 2)`, `T (n - 3)` are stars. -/
private lemma packing_step_caseC {n : ℕ} (hn5 : 5 ≤ n) (T : (k : ℕ) → SimpleGraph (Fin k))
    (c₁ : Fin (n - 2)) (hc₁ : T (n - 2) = starGraph c₁)
    (c₂ : Fin (n - 3)) (hc₂ : T (n - 3) = starGraph c₂)
    (x₁ x₂ y₁ y₂ : Fin n)
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (hx1y1 : x₁ ≠ y₁) (hx2y2 : x₂ ≠ y₂)
    (hx1y2 : x₁ ≠ y₂) (hx2y1 : x₂ ≠ y₁)
    (hx₁_adj : ∀ w, (T n).Adj x₁ w ↔ w = y₁) (hx₂_adj : ∀ w, (T n).Adj x₂ w ↔ w = y₂)
    (w₁ w₂ z₁ z₂ : Fin (n - 1))
    (hw12 : w₁ ≠ w₂) (hz12 : z₁ ≠ z₂) (hw1z1 : w₁ ≠ z₁) (hw2z2 : w₂ ≠ z₂)
    (hw1z2 : w₁ ≠ z₂) (hw2z1 : w₂ ≠ z₁)
    (hw₁_adj : ∀ w, (T (n - 1)).Adj w₁ w ↔ w = z₁)
    (hw₂_adj : ∀ w, (T (n - 1)).Adj w₂ w ↔ w = z₂)
    (e₁ : Fin (n - 2) ≃ ({x₁, x₂}ᶜ : Set (Fin n)))
    (e₂ : Fin (n - 3) ≃ ({w₁, w₂}ᶜ : Set (Fin (n - 1))))
    (T' : (k : ℕ) → SimpleGraph (Fin k))
    (hT'_n2 : T' (n - 2) = (T n).comap (Subtype.val ∘ e₁))
    (hT'_n3 : T' (n - 3) = (T (n - 1)).comap (Subtype.val ∘ e₂))
    (hT'_small : ∀ k ≤ n - 4, T' k = T k)
    (hpack : IsPacking (n - 2) (Set.Icc 2 (n - 2)) T') :
    IsPacking n (Set.Icc 2 n) T := by
  classical
  obtain ⟨f', hf'_inj, hf'_disj⟩ := hpack
  let cast2 : Fin (n - 2) → Fin n := fun i => ⟨i.1, by omega⟩
  let v₁ : Fin n := ⟨n - 2, by omega⟩
  let v₂ : Fin n := ⟨n - 1, by omega⟩
  have hcast2_inj : Function.Injective cast2 := fun i j h =>
    Fin.ext (by simpa [cast2] using congrArg Fin.val h)
  have hcast2_ne1 : ∀ i, cast2 i ≠ v₁ := fun i h => by
    have := congrArg Fin.val h; simp [cast2, v₁] at this; omega
  have hcast2_ne2 : ∀ i, cast2 i ≠ v₂ := fun i h => by
    have := congrArg Fin.val h; simp [cast2, v₂] at this; omega
  have hv12 : v₁ ≠ v₂ := fun h => by
    have := congrArg Fin.val h; simp [v₁, v₂] at this; omega
  set fn2_raw : Fin (n - 2) → Fin (n - 2) := f' ⟨n - 2, by omega, le_rfl⟩
  set fn3_raw : Fin (n - 3) → Fin (n - 2) := f' ⟨n - 3, by omega, by omega⟩
  have hfn2_raw_inj : Function.Injective fn2_raw := hf'_inj ⟨n - 2, by omega, le_rfl⟩
  have hfn3_raw_inj : Function.Injective fn3_raw := hf'_inj ⟨n - 3, by omega, by omega⟩
  let y₁_sub : ({x₁, x₂}ᶜ : Set (Fin n)) := ⟨y₁, by simp [hx1y1.symm, hx2y1.symm]⟩
  let y₂_sub : ({x₁, x₂}ᶜ : Set (Fin n)) := ⟨y₂, by simp [hx1y2.symm, hx2y2.symm]⟩
  let z₁_sub : ({w₁, w₂}ᶜ : Set (Fin (n - 1))) := ⟨z₁, by simp [hw1z1.symm, hw2z1.symm]⟩
  let z₂_sub : ({w₁, w₂}ᶜ : Set (Fin (n - 1))) := ⟨z₂, by simp [hw1z2.symm, hw2z2.symm]⟩
  let a₁ : Fin (n - 2) := fn2_raw (e₁.symm y₁_sub)
  let a₂ : Fin (n - 2) := fn2_raw (e₁.symm y₂_sub)
  let b₁ : Fin (n - 2) := fn3_raw (e₂.symm z₁_sub)
  let b₂ : Fin (n - 2) := fn3_raw (e₂.symm z₂_sub)
  have ha12 : a₁ ≠ a₂ := fun h => hy12 (congrArg Subtype.val (e₁.symm.injective (hfn2_raw_inj h)))
  have hb12 : b₁ ≠ b₂ := fun h => hz12 (congrArg Subtype.val (e₂.symm.injective (hfn3_raw_inj h)))
  let sw : Bool := !(decide (b₁ ≠ a₁ ∧ b₂ ≠ a₂))
  let p₁ : Fin (n - 2) := if sw then b₂ else b₁
  let p₂ : Fin (n - 2) := if sw then b₁ else b₂
  have hp1_ne : p₁ ≠ a₁ := by
    dsimp [p₁, sw]
    by_cases h : b₁ ≠ a₁ ∧ b₂ ≠ a₂
    · simp [h]
    · simp [h]
      intro h2; apply h
      exact ⟨fun h1 => hb12 (h1.trans h2.symm), fun h2' => ha12 (h2.symm.trans h2')⟩
  have hp2_ne : p₂ ≠ a₂ := by
    dsimp [p₂, sw]
    by_cases h : b₁ ≠ a₁ ∧ b₂ ≠ a₂
    · simp [h]
    · simp [h]
      intro h1; apply h
      exact ⟨fun h1' => ha12 (h1'.symm.trans h1), fun h2 => hb12 (h1.trans h2.symm)⟩
  let fn : Fin n → Fin n := fun i =>
    if h1 : i = x₁ then v₁
    else if h2 : i = x₂ then v₂
    else cast2 (fn2_raw (e₁.symm ⟨i, by simp [h1, h2]⟩))
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    by_cases hi1 : i = x₁ <;> by_cases hi2 : i = x₂ <;>
      by_cases hj1 : j = x₁ <;> by_cases hj2 : j = x₂ <;>
      simp [fn, hi1, hi2, hj1, hj2, hx12.symm, hv12, hv12.symm] at hij
    all_goals first
      | exact hi1.trans hj1.symm
      | exact hi2.trans hj2.symm
      | exact absurd hij (hcast2_ne1 _)
      | exact absurd hij.symm (hcast2_ne1 _)
      | exact absurd hij (hcast2_ne2 _)
      | exact absurd hij.symm (hcast2_ne2 _)
      | exact congrArg Subtype.val (e₁.symm.injective (hfn2_raw_inj (hcast2_inj hij)))
  let fn1 : Fin (n - 1) → Fin n := fun i =>
    if h1 : i = w₁ then (if sw then v₂ else v₁)
    else if h2 : i = w₂ then (if sw then v₁ else v₂)
    else cast2 (fn3_raw (e₂.symm ⟨i, by simp [h1, h2]⟩))
  have hfn1_inj : Function.Injective fn1 := by
    intro i j hij
    cases hsw : sw <;>
      by_cases hi1 : i = w₁ <;> by_cases hi2 : i = w₂ <;>
      by_cases hj1 : j = w₁ <;> by_cases hj2 : j = w₂ <;>
      simp [fn1, hsw, hi1, hi2, hj1, hj2, hw12.symm, hv12, hv12.symm] at hij
    all_goals first
      | exact hi1.trans hj1.symm
      | exact hi2.trans hj2.symm
      | exact absurd hij (hcast2_ne1 _)
      | exact absurd hij.symm (hcast2_ne1 _)
      | exact absurd hij (hcast2_ne2 _)
      | exact absurd hij.symm (hcast2_ne2 _)
      | exact congrArg Subtype.val (e₂.symm.injective (hfn3_raw_inj (hcast2_inj hij)))
  let S₁ : Finset (Fin n) := {v₁, cast2 a₁, cast2 p₁}
  have hS₁_card : S₁.card = 3 := by
    have hne : cast2 a₁ ≠ cast2 p₁ := fun h => hp1_ne (hcast2_inj h).symm
    have hpair : ({cast2 a₁, cast2 p₁} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    have hnot : v₁ ∉ ({cast2 a₁, cast2 p₁} : Finset (Fin n)) := by
      simp [(hcast2_ne1 a₁).symm, (hcast2_ne1 p₁).symm]
    change (insert v₁ ({cast2 a₁, cast2 p₁} : Finset (Fin n))).card = 3
    rw [Finset.card_insert_of_notMem hnot, hpair]
  have hcard_s1 : Fintype.card {i : Fin (n - 2) // i ≠ c₁} =
      Fintype.card {q : Fin n // q ∉ S₁} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_fin]
    simp [hS₁_card]; omega
  let e_s1 : {i : Fin (n - 2) // i ≠ c₁} ≃ {q : Fin n // q ∉ S₁} :=
    Fintype.equivOfCardEq hcard_s1
  let fn2 : Fin (n - 2) → Fin n := fun i =>
    if h : i = c₁ then v₁ else (e_s1 ⟨i, h⟩).1
  have hfn2_inj : Function.Injective fn2 := by
    intro i j hij
    dsimp [fn2] at hij
    split_ifs at hij with hi hj hj
    · exact hi.trans hj.symm
    · exfalso; exact (e_s1 ⟨j, hj⟩).2 (by rw [← hij]; simp [S₁])
    · exfalso; exact (e_s1 ⟨i, hi⟩).2 (by rw [hij]; simp [S₁])
    · exact congrArg Subtype.val (e_s1.injective (Subtype.ext hij))
  let S₂ : Finset (Fin n) := {v₁, v₂, cast2 a₂, cast2 p₂}
  have hS₂_card : S₂.card = 4 := by
    have hne : cast2 a₂ ≠ cast2 p₂ := fun h => hp2_ne (hcast2_inj h).symm
    have hpair : ({cast2 a₂, cast2 p₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    have hnot2 : v₂ ∉ ({cast2 a₂, cast2 p₂} : Finset (Fin n)) := by
      simp [(hcast2_ne2 a₂).symm, (hcast2_ne2 p₂).symm]
    have hnot1 : v₁ ∉ (insert v₂ ({cast2 a₂, cast2 p₂} : Finset (Fin n))) := by
      simp [hv12, (hcast2_ne1 a₂).symm, (hcast2_ne1 p₂).symm]
    change (insert v₁ (insert v₂ ({cast2 a₂, cast2 p₂} : Finset (Fin n)))).card = 4
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2, hpair]
  have hcard_s2 : Fintype.card {i : Fin (n - 3) // i ≠ c₂} =
      Fintype.card {q : Fin n // q ∉ S₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_fin]
    simp [hS₂_card]; omega
  let e_s2 : {i : Fin (n - 3) // i ≠ c₂} ≃ {q : Fin n // q ∉ S₂} :=
    Fintype.equivOfCardEq hcard_s2
  let fn3 : Fin (n - 3) → Fin n := fun i =>
    if h : i = c₂ then v₂ else (e_s2 ⟨i, h⟩).1
  have hfn3_inj : Function.Injective fn3 := by
    intro i j hij
    dsimp [fn3] at hij
    split_ifs at hij with hi hj hj
    · exact hi.trans hj.symm
    · exfalso; exact (e_s2 ⟨j, hj⟩).2 (by rw [← hij]; simp [S₂])
    · exfalso; exact (e_s2 ⟨i, hi⟩).2 (by rw [hij]; simp [S₂])
    · exact congrArg Subtype.val (e_s2.injective (Subtype.ext hij))
  let f : (k : Set.Icc 2 n) → Fin k → Fin n := fun k =>
    if hkn : (k : ℕ) = n then fun i => fn (Fin.cast hkn i)
    else if hkn1 : (k : ℕ) = n - 1 then fun i => fn1 (Fin.cast hkn1 i)
    else if hkn2 : (k : ℕ) = n - 2 then fun i => fn2 (Fin.cast hkn2 i)
    else if hkn3 : (k : ℕ) = n - 3 then fun i => fn3 (Fin.cast hkn3 i)
    else fun i => cast2 (f' ⟨k.1, k.2.1, by have := k.2.2; omega⟩ i)
  have hf_inj : ∀ k : Set.Icc 2 n, Function.Injective (f k) := by
    intro k; dsimp [f]
    split_ifs with hkn hkn1 hkn2 hkn3
    · exact hfn_inj.comp (Fin.cast_injective hkn)
    · exact hfn1_inj.comp (Fin.cast_injective hkn1)
    · exact hfn2_inj.comp (Fin.cast_injective hkn2)
    · exact hfn3_inj.comp (Fin.cast_injective hkn3)
    · exact hcast2_inj.comp (hf'_inj ⟨k.1, k.2.1, by have := k.2.2; omega⟩)
  have h_fn_edge : ∀ u v, ((T n).map fn).Adj u v →
      (u = v₁ ∧ v = cast2 a₁) ∨ (v = v₁ ∧ u = cast2 a₁) ∨
      (u = v₂ ∧ v = cast2 a₂) ∨ (v = v₂ ∧ u = cast2 a₂) ∨
      (∃ u' v', ((T' (n - 2)).map fn2_raw).Adj u' v' ∧ u = cast2 u' ∧ v = cast2 v') := by
    intro u v huv
    rw [map_adj_iff_of_injective hfn_inj] at huv
    obtain ⟨u', v', hadj, hu, hv⟩ := huv
    by_cases hu1 : u' = x₁
    · subst hu1
      have hv' := (hx₁_adj v').mp hadj; subst hv'
      left; refine ⟨?_, ?_⟩
      · simp [fn] at hu; exact hu.symm
      · simp [fn, hx1y1.symm, hx2y1.symm] at hv; exact hv.symm
    · by_cases hv1 : v' = x₁
      · subst hv1
        have hu' := (hx₁_adj u').mp hadj.symm; subst hu'
        right; left; refine ⟨?_, ?_⟩
        · simp [fn] at hv; exact hv.symm
        · simp [fn, hx1y1.symm, hx2y1.symm] at hu; exact hu.symm
      · by_cases hu2 : u' = x₂
        · subst hu2
          have hv' := (hx₂_adj v').mp hadj; subst hv'
          right; right; left; refine ⟨?_, ?_⟩
          · simp [fn, hx12.symm] at hu; exact hu.symm
          · simp [fn, hx1y2.symm, hx2y2.symm] at hv; exact hv.symm
        · by_cases hv2 : v' = x₂
          · subst hv2
            have hu' := (hx₂_adj u').mp hadj.symm; subst hu'
            right; right; right; left; refine ⟨?_, ?_⟩
            · simp [fn, hx12.symm] at hv; exact hv.symm
            · simp [fn, hx1y2.symm, hx2y2.symm] at hu; exact hu.symm
          · right; right; right; right
            simp [fn, hu1, hu2] at hu
            simp [fn, hv1, hv2] at hv
            refine ⟨fn2_raw (e₁.symm ⟨u', by simp [hu1, hu2]⟩),
              fn2_raw (e₁.symm ⟨v', by simp [hv1, hv2]⟩), ?_, hu.symm, hv.symm⟩
            rw [map_adj_iff_of_injective hfn2_raw_inj]
            refine ⟨e₁.symm ⟨u', by simp [hu1, hu2]⟩, e₁.symm ⟨v', by simp [hv1, hv2]⟩, ?_,
              rfl, rfl⟩
            rw [hT'_n2]
            simpa using hadj
  have h_fn1_edge : ∀ u v, ((T (n - 1)).map fn1).Adj u v →
      (u = v₁ ∧ v = cast2 p₁) ∨ (v = v₁ ∧ u = cast2 p₁) ∨
      (u = v₂ ∧ v = cast2 p₂) ∨ (v = v₂ ∧ u = cast2 p₂) ∨
      (∃ u' v', ((T' (n - 3)).map fn3_raw).Adj u' v' ∧ u = cast2 u' ∧ v = cast2 v') := by
    intro u v huv
    rw [map_adj_iff_of_injective hfn1_inj] at huv
    obtain ⟨u', v', hadj, hu, hv⟩ := huv
    by_cases hu1 : u' = w₁
    · subst hu1
      have hv' := (hw₁_adj v').mp hadj; subst hv'
      cases hsw : sw
      · left; refine ⟨?_, ?_⟩
        · simp [fn1, hsw] at hu; exact hu.symm
        · simp [fn1, hw1z1.symm, hw2z1.symm] at hv; simp [p₁, b₁, z₁_sub, hsw, hv.symm]
      · right; right; left; refine ⟨?_, ?_⟩
        · simp [fn1, hsw] at hu; exact hu.symm
        · simp [fn1, hw1z1.symm, hw2z1.symm] at hv; simp [p₂, b₁, z₁_sub, hsw, hv.symm]
    · by_cases hv1 : v' = w₁
      · subst hv1
        have hu' := (hw₁_adj u').mp hadj.symm; subst hu'
        cases hsw : sw
        · right; left; refine ⟨?_, ?_⟩
          · simp [fn1, hsw] at hv; exact hv.symm
          · simp [fn1, hw1z1.symm, hw2z1.symm] at hu; simp [p₁, b₁, z₁_sub, hsw, hu.symm]
        · right; right; right; left; refine ⟨?_, ?_⟩
          · simp [fn1, hsw] at hv; exact hv.symm
          · simp [fn1, hw1z1.symm, hw2z1.symm] at hu; simp [p₂, b₁, z₁_sub, hsw, hu.symm]
      · by_cases hu2 : u' = w₂
        · subst hu2
          have hv' := (hw₂_adj v').mp hadj; subst hv'
          cases hsw : sw
          · right; right; left; refine ⟨?_, ?_⟩
            · simp [fn1, hw12.symm, hsw] at hu; exact hu.symm
            · simp [fn1, hw1z2.symm, hw2z2.symm] at hv; simp [p₂, b₂, z₂_sub, hsw, hv.symm]
          · left; refine ⟨?_, ?_⟩
            · simp [fn1, hw12.symm, hsw] at hu; exact hu.symm
            · simp [fn1, hw1z2.symm, hw2z2.symm] at hv; simp [p₁, b₂, z₂_sub, hsw, hv.symm]
        · by_cases hv2 : v' = w₂
          · subst hv2
            have hu' := (hw₂_adj u').mp hadj.symm; subst hu'
            cases hsw : sw
            · right; right; right; left; refine ⟨?_, ?_⟩
              · simp [fn1, hw12.symm, hsw] at hv; exact hv.symm
              · simp [fn1, hw1z2.symm, hw2z2.symm] at hu; simp [p₂, b₂, z₂_sub, hsw, hu.symm]
            · right; left; refine ⟨?_, ?_⟩
              · simp [fn1, hw12.symm, hsw] at hv; exact hv.symm
              · simp [fn1, hw1z2.symm, hw2z2.symm] at hu; simp [p₁, b₂, z₂_sub, hsw, hu.symm]
          · right; right; right; right
            simp [fn1, hu1, hu2] at hu
            simp [fn1, hv1, hv2] at hv
            refine ⟨fn3_raw (e₂.symm ⟨u', by simp [hu1, hu2]⟩),
              fn3_raw (e₂.symm ⟨v', by simp [hv1, hv2]⟩), ?_, hu.symm, hv.symm⟩
            rw [map_adj_iff_of_injective hfn3_raw_inj]
            refine ⟨e₂.symm ⟨u', by simp [hu1, hu2]⟩, e₂.symm ⟨v', by simp [hv1, hv2]⟩, ?_,
              rfl, rfl⟩
            rw [hT'_n3]
            simpa using hadj
  have h_fn2_edge : ∀ u v, ((T (n - 2)).map fn2).Adj u v →
      (u = v₁ ∧ v ∉ S₁) ∨ (v = v₁ ∧ u ∉ S₁) := by
    intro u v huv
    rw [map_adj_iff_of_injective hfn2_inj] at huv
    obtain ⟨u', v', hadj, hu, hv⟩ := huv
    rw [hc₁, starGraph_adj] at hadj
    rcases hadj.2 with hu'c | hv'c
    · left
      have hv'ne : v' ≠ c₁ := by rw [← hu'c]; exact hadj.1.symm
      rw [hu'c] at hu
      simp [fn2, hv'ne] at hu hv
      exact ⟨hu.symm, hv ▸ (e_s1 ⟨v', hv'ne⟩).2⟩
    · right
      have hu'ne : u' ≠ c₁ := by rw [← hv'c]; exact hadj.1
      rw [hv'c] at hv
      simp [fn2, hu'ne] at hu hv
      exact ⟨hv.symm, hu ▸ (e_s1 ⟨u', hu'ne⟩).2⟩
  have h_fn3_edge : ∀ u v, ((T (n - 3)).map fn3).Adj u v →
      (u = v₂ ∧ v ∉ S₂) ∨ (v = v₂ ∧ u ∉ S₂) := by
    intro u v huv
    rw [map_adj_iff_of_injective hfn3_inj] at huv
    obtain ⟨u', v', hadj, hu, hv⟩ := huv
    rw [hc₂, starGraph_adj] at hadj
    rcases hadj.2 with hu'c | hv'c
    · left
      have hv'ne : v' ≠ c₂ := by rw [← hu'c]; exact hadj.1.symm
      rw [hu'c] at hu
      simp [fn3, hv'ne] at hu hv
      exact ⟨hu.symm, hv ▸ (e_s2 ⟨v', hv'ne⟩).2⟩
    · right
      have hu'ne : u' ≠ c₂ := by rw [← hv'c]; exact hadj.1
      rw [hv'c] at hv
      simp [fn3, hu'ne] at hu hv
      exact ⟨hv.symm, hu ▸ (e_s2 ⟨u', hu'ne⟩).2⟩
  have h_small_edge : ∀ (k : Set.Icc 2 n) (hk : (k : ℕ) ≤ n - 4) u v,
      ((T k).map (f k)).Adj u v →
      ∃ u' v', ((T' k).map (f' ⟨k.1, k.2.1, by omega⟩)).Adj u' v' ∧
        u = cast2 u' ∧ v = cast2 v' := by
    intro k hk u v huv
    rw [map_adj_iff_of_injective (hf_inj k)] at huv
    obtain ⟨u₁, v₁', hadj, hu, hv⟩ := huv
    dsimp [f] at hu hv
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)] at hu hv
    refine ⟨f' ⟨k.1, k.2.1, by omega⟩ u₁, f' ⟨k.1, k.2.1, by omega⟩ v₁', ?_, hu.symm, hv.symm⟩
    rw [map_adj_iff_of_injective (hf'_inj _)]
    refine ⟨u₁, v₁', ?_, rfl, rfl⟩
    rw [hT'_small k.1 hk]; exact hadj
  have h_cast_map : ∀ {m : ℕ} {k : Set.Icc 2 n} (hkm : (k : ℕ) = m)
      {g : Fin m → Fin n} {u v : Fin n},
      ((T k).map (fun i => g (Fin.cast hkm i))).Adj u v → ((T m).map g).Adj u v := by
    intro m k hkm g u v huv
    cases k with | mk kv hkv =>
      dsimp at hkm; subst hkm; simpa using huv
  refine ⟨f, hf_inj, ?_⟩
  intro k l hkl
  apply disjoint_edgeSet_of_forall_not_adj
  intro u v huv_k huv_l
  have h_eq_fn : ∀ {m : Set.Icc 2 n} (hm : (m : ℕ) = n),
      ((T m).map (f m)).Adj u v → ((T n).map fn).Adj u v := by
    intro m hm h
    have hf_m : f m = fun i => fn (Fin.cast hm i) := by dsimp [f]; rw [dite_eq_left hm]
    rw [hf_m] at h; exact h_cast_map hm h
  have h_eq_fn1 : ∀ {m : Set.Icc 2 n} (hm : (m : ℕ) = n - 1),
      ((T m).map (f m)).Adj u v → ((T (n - 1)).map fn1).Adj u v := by
    intro m hm h
    have hf_m : f m = fun i => fn1 (Fin.cast hm i) := by
      dsimp [f]; rw [dite_eq_right (by omega), dite_eq_left hm]
    rw [hf_m] at h; exact h_cast_map hm h
  have h_eq_fn2 : ∀ {m : Set.Icc 2 n} (hm : (m : ℕ) = n - 2),
      ((T m).map (f m)).Adj u v → ((T (n - 2)).map fn2).Adj u v := by
    intro m hm h
    have hf_m : f m = fun i => fn2 (Fin.cast hm i) := by
      dsimp [f]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hm]
    rw [hf_m] at h; exact h_cast_map hm h
  have h_eq_fn3 : ∀ {m : Set.Icc 2 n} (hm : (m : ℕ) = n - 3),
      ((T m).map (f m)).Adj u v → ((T (n - 3)).map fn3).Adj u v := by
    intro m hm h
    have hf_m : f m = fun i => fn3 (Fin.cast hm i) := by
      dsimp [f]; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hm]
    rw [hf_m] at h; exact h_cast_map hm h
  by_cases hl_n : (l : ℕ) = n
  · have hL := h_fn_edge u v (h_eq_fn hl_n huv_l)
    by_cases hk_n1 : (k : ℕ) = n - 1
    · have hK := h_fn1_edge u v (h_eq_fn1 hk_n1 huv_k)
      rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u₁, v₁', hL', rfl, rfl⟩
      · rcases hK with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩
        · exact hp1_ne (hcast2_inj h).symm
        · exact hcast2_ne1 _ h
        · exact hv12 h
        · exact hcast2_ne2 _ h
        · exact hcast2_ne1 _ h.symm
      · rcases hK with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h⟩
        · exact hcast2_ne1 _ h
        · exact hp1_ne (hcast2_inj h).symm
        · exact hcast2_ne2 _ h
        · exact hv12 h
        · exact hcast2_ne1 _ h.symm
      · rcases hK with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩
        · exact hv12.symm h
        · exact hcast2_ne1 _ h
        · exact hp2_ne (hcast2_inj h).symm
        · exact hcast2_ne2 _ h
        · exact hcast2_ne2 _ h.symm
      · rcases hK with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, _, h⟩
        · exact hcast2_ne1 _ h
        · exact hv12.symm h
        · exact hcast2_ne2 _ h
        · exact hp2_ne (hcast2_inj h).symm
        · exact hcast2_ne2 _ h.symm
      · rcases hK with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨u₂, v₂', hK', hu, hv⟩
        · exact hcast2_ne1 _ h
        · exact hcast2_ne1 _ h
        · exact hcast2_ne2 _ h
        · exact hcast2_ne2 _ h
        · have hu' := hcast2_inj hu; have hv' := hcast2_inj hv
          subst hu'; subst hv'
          exact not_adj_of_disjoint_edgeSet
            (hf'_disj ⟨n - 3, by omega, by omega⟩ ⟨n - 2, by omega, le_rfl⟩
              (show n - 3 < n - 2 by omega))
            hK' hL'
    · by_cases hk_n2 : (k : ℕ) = n - 2
      · have hK := h_fn2_edge u v (h_eq_fn2 hk_n2 huv_k)
        rcases hK with ⟨rfl, hv_not⟩ | ⟨rfl, hu_not⟩
        · rcases hL with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩
          · exact hv_not (by simp [S₁])
          · exact hv_not (by rw [h]; simp [S₁])
          · exact hv12 h
          · exact hcast2_ne1 _ h.symm
          · exact hcast2_ne1 _ h.symm
        · rcases hL with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h⟩
          · exact hu_not (by rw [h]; simp [S₁])
          · exact hu_not (by simp [S₁])
          · exact hcast2_ne1 _ h.symm
          · exact hv12 h
          · exact hcast2_ne1 _ h.symm
      · by_cases hk_n3 : (k : ℕ) = n - 3
        · have hK := h_fn3_edge u v (h_eq_fn3 hk_n3 huv_k)
          rcases hK with ⟨rfl, hv_not⟩ | ⟨rfl, hu_not⟩
          · rcases hL with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩
            · exact hv12.symm h
            · exact hcast2_ne2 _ h.symm
            · exact hv_not (by simp [S₂])
            · exact hv_not (by rw [h]; simp [S₂])
            · exact hcast2_ne2 _ h.symm
          · rcases hL with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, h⟩
            · exact hcast2_ne2 _ h.symm
            · exact hv12.symm h
            · exact hu_not (by rw [h]; simp [S₂])
            · exact hu_not (by simp [S₂])
            · exact hcast2_ne2 _ h.symm
        · have hk_le : (k : ℕ) ≤ n - 4 := by have := k.2.2; omega
          obtain ⟨u₁, v₁', hK', rfl, rfl⟩ := h_small_edge k hk_le u v huv_k
          rcases hL with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨u₂, v₂', hL', hu, hv⟩
          · exact hcast2_ne1 _ h
          · exact hcast2_ne1 _ h
          · exact hcast2_ne2 _ h
          · exact hcast2_ne2 _ h
          · have hu' := hcast2_inj hu; have hv' := hcast2_inj hv
            subst hu'; subst hv'
            exact not_adj_of_disjoint_edgeSet
              (hf'_disj ⟨k.1, k.2.1, by omega⟩ ⟨n - 2, by omega, le_rfl⟩
                (show k.1 < n - 2 by omega))
              hK' hL'
  · by_cases hl_n1 : (l : ℕ) = n - 1
    · have hL := h_fn1_edge u v (h_eq_fn1 hl_n1 huv_l)
      by_cases hk_n2 : (k : ℕ) = n - 2
      · have hK := h_fn2_edge u v (h_eq_fn2 hk_n2 huv_k)
        rcases hK with ⟨rfl, hv_not⟩ | ⟨rfl, hu_not⟩
        · rcases hL with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩
          · exact hv_not (by simp [S₁])
          · exact hv_not (by rw [h]; simp [S₁])
          · exact hv12 h
          · exact hcast2_ne1 _ h.symm
          · exact hcast2_ne1 _ h.symm
        · rcases hL with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, _, h⟩
          · exact hu_not (by rw [h]; simp [S₁])
          · exact hu_not (by simp [S₁])
          · exact hcast2_ne1 _ h.symm
          · exact hv12 h
          · exact hcast2_ne1 _ h.symm
      · by_cases hk_n3 : (k : ℕ) = n - 3
        · have hK := h_fn3_edge u v (h_eq_fn3 hk_n3 huv_k)
          rcases hK with ⟨rfl, hv_not⟩ | ⟨rfl, hu_not⟩
          · rcases hL with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, _, _, h, _⟩
            · exact hv12.symm h
            · exact hcast2_ne2 _ h.symm
            · exact hv_not (by simp [S₂])
            · exact hv_not (by rw [h]; simp [S₂])
            · exact hcast2_ne2 _ h.symm
          · rcases hL with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, h⟩
            · exact hcast2_ne2 _ h.symm
            · exact hv12.symm h
            · exact hu_not (by rw [h]; simp [S₂])
            · exact hu_not (by simp [S₂])
            · exact hcast2_ne2 _ h.symm
        · have hk_le : (k : ℕ) ≤ n - 4 := by have := k.2.2; omega
          obtain ⟨u₁, v₁', hK', rfl, rfl⟩ := h_small_edge k hk_le u v huv_k
          rcases hL with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨u₂, v₂', hL', hu, hv⟩
          · exact hcast2_ne1 _ h
          · exact hcast2_ne1 _ h
          · exact hcast2_ne2 _ h
          · exact hcast2_ne2 _ h
          · have hu' := hcast2_inj hu; have hv' := hcast2_inj hv
            subst hu'; subst hv'
            exact not_adj_of_disjoint_edgeSet
              (hf'_disj ⟨k.1, k.2.1, by omega⟩ ⟨n - 3, by omega, by omega⟩
                (show k.1 < n - 3 by omega))
              hK' hL'
    · by_cases hl_n2 : (l : ℕ) = n - 2
      · have hL := h_fn2_edge u v (h_eq_fn2 hl_n2 huv_l)
        by_cases hk_n3 : (k : ℕ) = n - 3
        · have hK := h_fn3_edge u v (h_eq_fn3 hk_n3 huv_k)
          rcases hK with ⟨rfl, hv_not⟩ | ⟨rfl, hu_not⟩
          · rcases hL with ⟨h, _⟩ | ⟨rfl, _⟩
            · exact hv12.symm h
            · exact hv_not (by simp [S₂])
          · rcases hL with ⟨rfl, _⟩ | ⟨h, _⟩
            · exact hu_not (by simp [S₂])
            · exact hv12.symm h
        · have hk_le : (k : ℕ) ≤ n - 4 := by omega
          obtain ⟨u₁, v₁', _, rfl, rfl⟩ := h_small_edge k hk_le u v huv_k
          rcases hL with ⟨h, _⟩ | ⟨h, _⟩
          · exact hcast2_ne1 _ h
          · exact hcast2_ne1 _ h
      · by_cases hl_n3 : (l : ℕ) = n - 3
        · have hL := h_fn3_edge u v (h_eq_fn3 hl_n3 huv_l)
          have hk_le : (k : ℕ) ≤ n - 4 := by omega
          obtain ⟨u₁, v₁', _, rfl, rfl⟩ := h_small_edge k hk_le u v huv_k
          rcases hL with ⟨h, _⟩ | ⟨h, _⟩
          · exact hcast2_ne2 _ h
          · exact hcast2_ne2 _ h
        · have hl_le : (l : ℕ) ≤ n - 4 := by have := l.2.2; omega
          have hk_le : (k : ℕ) ≤ n - 4 := by omega
          obtain ⟨u₁, v₁', hK', rfl, rfl⟩ := h_small_edge k hk_le u v huv_k
          obtain ⟨u₂, v₂', hL', hu, hv⟩ := h_small_edge l hl_le _ _ huv_l
          have hu' := hcast2_inj hu; have hv' := hcast2_inj hv
          subst hu'; subst hv'
          exact not_adj_of_disjoint_edgeSet
            (hf'_disj ⟨k.1, k.2.1, by omega⟩ ⟨l.1, l.2.1, by omega⟩ hkl)
            hK' hL'

end Helpers

theorem erdos_743.variants.all_but_two_stars (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree)
    (hstar : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 n, k ≠ a → k ≠ b → ∃ c : Fin k, T k = starGraph c) :
    IsPacking n (Set.Icc 2 n) T := by
  classical
  induction n using Nat.strongRecOn generalizing T with
  | ind n ih =>
    by_cases hn2 : n < 2
    · refine ⟨fun k => absurd k.2 (by intro hk; have := hk.1; have := hk.2; omega),
        fun k => absurd k.2 (by intro hk; have := hk.1; have := hk.2; omega),
        fun k => absurd k.2 (by intro hk; have := hk.1; have := hk.2; omega)⟩
    push Not at hn2
    by_cases hn_eq2 : n = 2
    · subst hn_eq2
      refine ⟨fun k i => ⟨i.1, by have := k.2.2; omega⟩, ?_, ?_⟩
      · intro k i j hij
        exact Fin.ext (by simpa using congrArg Fin.val hij)
      · intro k l hkl
        have := k.2.1; have := l.2.2; omega
    have hn3 : 3 ≤ n := by omega
    by_cases hTn_star : ∃ c : Fin n, T n = starGraph c
    · obtain ⟨c, hc⟩ := hTn_star
      have hT' : ∀ k ∈ Set.Icc 2 (n - 1), (T k).IsTree :=
        fun k hk => hT k ⟨hk.1, by have := hk.2; omega⟩
      have hstar' : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 (n - 1), k ≠ a → k ≠ b →
          ∃ c : Fin k, T k = starGraph c := by
        obtain ⟨a, b, hab⟩ := hstar
        exact ⟨a, b, fun k hk => hab k ⟨hk.1, by have := hk.2; omega⟩⟩
      exact packing_step_caseA hn3 T c hc (ih (n - 1) (by omega) T hT' hstar')
    by_cases hTn1_star : ∃ c : Fin (n - 1), T (n - 1) = starGraph c
    · obtain ⟨c, hc⟩ := hTn1_star
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hTn_tree : (T n).IsTree := hT n ⟨by omega, le_rfl⟩
      obtain ⟨x, hx_deg⟩ := hTn_tree.exists_vert_degree_one_of_nontrivial
      obtain ⟨y, hxy_adj, hy_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx_deg
      have hx_adj : ∀ w, (T n).Adj x w ↔ w = y := fun w =>
        ⟨fun h => hy_uniq w h, fun h => h ▸ hxy_adj⟩
      have hcard_x : Fintype.card (Fin (n - 1)) = Fintype.card ({x}ᶜ : Set (Fin n)) := by
        rw [Fintype.card_fin, card_compl_singleton_fin]
      let e_x : Fin (n - 1) ≃ ({x}ᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcard_x
      let Tn' : SimpleGraph (Fin (n - 1)) := (T n).comap (Subtype.val ∘ e_x)
      have hTn'_tree : Tn'.IsTree := by
        let iso : Tn' ≃g (T n).induce ({x}ᶜ : Set (Fin n)) :=
          { toEquiv := e_x, map_rel_iff' := Iff.rfl }
        exact (Iso.isTree_iff iso).mpr (isTree_induce_compl_singleton hTn_tree hx_deg)
      let T' : (k : ℕ) → SimpleGraph (Fin k) := fun k =>
        if h : k = n - 1 then h ▸ Tn' else T k
      have hT'_tree : ∀ k ∈ Set.Icc 2 (n - 1), (T' k).IsTree := by
        intro k hk
        dsimp [T']
        split_ifs with h
        · subst h; exact hTn'_tree
        · exact hT k ⟨hk.1, by have := hk.2; omega⟩
      have hstar' : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 (n - 1), k ≠ a → k ≠ b →
          ∃ c' : Fin k, T' k = starGraph c' := by
        obtain ⟨a, b, hab⟩ := hstar
        have hn_ab : n = a ∨ n = b := by
          by_contra hne; push Not at hne
          exact hTn_star (hab n ⟨by omega, le_rfl⟩ hne.1 hne.2)
        rcases hn_ab with rfl | rfl
        · refine ⟨n - 1, b, fun k hk hka hkb => ?_⟩
          have := hk.2
          dsimp [T']; rw [dite_eq_right hka]
          exact hab k ⟨hk.1, by omega⟩ (by omega) hkb
        · refine ⟨a, n - 1, fun k hk hka hkb => ?_⟩
          have := hk.2
          dsimp [T']; rw [dite_eq_right hkb]
          exact hab k ⟨hk.1, by omega⟩ hka (by omega)
      exact packing_step_caseB hn3 T c hc x y hxy_adj hx_adj e_x T' (fun _ => rfl)
        (ih (n - 1) (by omega) T' hT'_tree hstar')
    · have hTn_tree : (T n).IsTree := hT n ⟨by omega, le_rfl⟩
      have hTn1_tree : (T (n - 1)).IsTree := hT (n - 1) ⟨by omega, by omega⟩
      have hTn_ns : ∀ c : Fin n, T n ≠ starGraph c := fun c h => hTn_star ⟨c, h⟩
      have hTn1_ns : ∀ c : Fin (n - 1), T (n - 1) ≠ starGraph c := fun c h => hTn1_star ⟨c, h⟩
      have hn1_ge4 : 4 ≤ n - 1 := four_le_of_isTree_not_star hTn1_tree hTn1_ns
      have hn5 : 5 ≤ n := by omega
      have h_all_star : ∀ k ∈ Set.Icc 2 (n - 2), ∃ c : Fin k, T k = starGraph c := by
        obtain ⟨a, b, hab⟩ := hstar
        have hn_ab : n = a ∨ n = b := by
          by_contra hne; push Not at hne
          exact hTn_star (hab n ⟨by omega, le_rfl⟩ hne.1 hne.2)
        have hn1_ab : n - 1 = a ∨ n - 1 = b := by
          by_contra hne; push Not at hne
          exact hTn1_star (hab (n - 1) ⟨by omega, by omega⟩ hne.1 hne.2)
        intro k hk
        have hk2 := hk.2
        have hka : k ≠ a := by omega
        have hkb : k ≠ b := by omega
        exact hab k ⟨hk.1, by omega⟩ hka hkb
      obtain ⟨c₁, hc₁⟩ := h_all_star (n - 2) ⟨by omega, le_rfl⟩
      obtain ⟨c₂, hc₂⟩ := h_all_star (n - 3) ⟨by omega, by omega⟩
      obtain ⟨x₁, x₂, y₁, y₂, hx12, hy12, hx1y1, hx2y2, hx1y2, hx2y1, hx₁_adj, hx₂_adj⟩ :=
        exists_two_leaves_ne_neighbors hTn_tree hTn_ns
      obtain ⟨w₁, w₂, z₁, z₂, hw12, hz12, hw1z1, hw2z2, hw1z2, hw2z1, hw₁_adj, hw₂_adj⟩ :=
        exists_two_leaves_ne_neighbors hTn1_tree hTn1_ns
      have hcard_x : Fintype.card (Fin (n - 2)) = Fintype.card ({x₁, x₂}ᶜ : Set (Fin n)) := by
        rw [Fintype.card_fin, card_compl_pair_fin hx12]
      let e₁ : Fin (n - 2) ≃ ({x₁, x₂}ᶜ : Set (Fin n)) := Fintype.equivOfCardEq hcard_x
      let Tn' : SimpleGraph (Fin (n - 2)) := (T n).comap (Subtype.val ∘ e₁)
      have hTn'_tree : Tn'.IsTree := by
        let iso : Tn' ≃g (T n).induce ({x₁, x₂}ᶜ : Set (Fin n)) :=
          { toEquiv := e₁, map_rel_iff' := Iff.rfl }
        exact (Iso.isTree_iff iso).mpr (isTree_induce_compl_pair hTn_tree hx12 hx1y2 hx₁_adj hx₂_adj)
      have hcard_w : Fintype.card (Fin (n - 3)) =
          Fintype.card ({w₁, w₂}ᶜ : Set (Fin (n - 1))) := by
        rw [Fintype.card_fin, card_compl_pair_fin hw12]; omega
      let e₂ : Fin (n - 3) ≃ ({w₁, w₂}ᶜ : Set (Fin (n - 1))) := Fintype.equivOfCardEq hcard_w
      let Tn1' : SimpleGraph (Fin (n - 3)) := (T (n - 1)).comap (Subtype.val ∘ e₂)
      have hTn1'_tree : Tn1'.IsTree := by
        let iso : Tn1' ≃g (T (n - 1)).induce ({w₁, w₂}ᶜ : Set (Fin (n - 1))) :=
          { toEquiv := e₂, map_rel_iff' := Iff.rfl }
        exact (Iso.isTree_iff iso).mpr
          (isTree_induce_compl_pair hTn1_tree hw12 hw1z2 hw₁_adj hw₂_adj)
      let T' : (k : ℕ) → SimpleGraph (Fin k) := fun k =>
        if h1 : k = n - 2 then h1 ▸ Tn'
        else if h2 : k = n - 3 then h2 ▸ Tn1'
        else T k
      have hT'_tree : ∀ k ∈ Set.Icc 2 (n - 2), (T' k).IsTree := by
        intro k hk; dsimp [T']
        split_ifs with h1 h2
        · subst h1; exact hTn'_tree
        · subst h2; exact hTn1'_tree
        · exact hT k ⟨hk.1, by have := hk.2; omega⟩
      have hstar' : ∃ a b : ℕ, ∀ k ∈ Set.Icc 2 (n - 2), k ≠ a → k ≠ b →
          ∃ c : Fin k, T' k = starGraph c := by
        refine ⟨n - 2, n - 3, fun k hk h1 h2 => ?_⟩
        dsimp [T']; rw [dite_eq_right h1, dite_eq_right h2]
        exact h_all_star k hk
      exact packing_step_caseC hn5 T c₁ hc₁ c₂ hc₂
        x₁ x₂ y₁ y₂ hx12 hy12 hx1y1 hx2y2 hx1y2 hx2y1 hx₁_adj hx₂_adj
        w₁ w₂ z₁ z₂ hw12 hz12 hw1z1 hw2z2 hw1z2 hw2z1 hw₁_adj hw₂_adj
        e₁ e₂ T'
        (by simp [T', Tn'])
        (by simp [T', Tn1', show n - 3 ≠ n - 2 by omega])
        (fun k hk => by dsimp [T']; rw [dite_eq_right (by omega), dite_eq_right (by omega)])
        (ih (n - 2) (by omega) T' hT'_tree hstar')

end Erdos743

#print axioms Erdos743.erdos_743.variants.all_but_two_stars
