import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Logic.Equiv.Basic

open SimpleGraph

namespace Erdos743

def IsPacking (n : ℕ) (S : Set ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)) : Prop :=
  ∃ f : (k : S) → Fin k → Fin n, (∀ k : S, Function.Injective (f k)) ∧
    ∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet

private def edgeSumBelow {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v → u.val + v.val < s

private def edgeSumAbove {n : ℕ} (G : SimpleGraph (Fin n)) (s : ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v → s ≤ u.val + v.val

/-- Explicit injective zigzag embedding of `pathGraph n` into `Fin n` whose edges all have
endpoint sum in `{n - 2, n - 1}` (when `high = false`) or `{n - 1, n}` (when `high = true`). -/
private def pathEmb (n : ℕ) (high : Bool) (i : Fin n) : Fin n :=
  if high then
    if i.val % 2 = 0 then
      ⟨i.val / 2, by omega⟩
    else
      ⟨n - 1 - i.val / 2, by omega⟩
  else
    if i.val % 2 = 0 then
      ⟨n - 1 - i.val / 2, by omega⟩
    else
      ⟨i.val / 2, by omega⟩

private lemma pathEmb_injective (n : ℕ) (high : Bool) :
    Function.Injective (pathEmb n high) := by
  intro i j hij
  apply Fin.ext
  have hval := congrArg Fin.val hij
  unfold pathEmb at hval
  cases high <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval
  · split_ifs at hval <;> dsimp only at hval <;> omega
  · split_ifs at hval <;> dsimp only at hval <;> omega

private lemma pathEmb_adj_sum_low {n : ℕ} {i j : Fin n}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    n - 2 ≤ (pathEmb n false i).val + (pathEmb n false j).val ∧
      (pathEmb n false i).val + (pathEmb n false j).val ≤ n - 1 := by
  unfold pathEmb
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases h with hij | hji
  · split_ifs <;> dsimp only <;> omega
  · split_ifs <;> dsimp only <;> omega

private lemma pathEmb_adj_sum_high {n : ℕ} {i j : Fin n}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    n - 1 ≤ (pathEmb n true i).val + (pathEmb n true j).val ∧
      (pathEmb n true i).val + (pathEmb n true j).val ≤ n := by
  unfold pathEmb
  simp only [↓reduceIte]
  rcases h with hij | hji
  · split_ifs <;> dsimp only <;> omega
  · split_ifs <;> dsimp only <;> omega

private lemma disjoint_of_edgeSum_sep {n : ℕ} {G H : SimpleGraph (Fin n)} {t : ℕ}
    (hG : edgeSumBelow G t) (hH : edgeSumAbove H t) :
    Disjoint G.edgeSet H.edgeSet := by
  rw [Set.disjoint_left]
  intro e heG heH
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at heG heH
    have h1 := hG u v heG
    have h2 := hH u v heH
    omega

private lemma map_adj_of_inj {α β : Type*} {G : SimpleGraph α} {f : α → β}
    (hf : Function.Injective f) {x y : β} :
    (G.map f).Adj x y ↔ ∃ u v, G.Adj u v ∧ f u = x ∧ f v = y :=
  SimpleGraph.map_adj ⟨f, hf⟩ G x y

private lemma map_adj_imp {α β : Type*} {G : SimpleGraph α} {f : α → β} {x y : β}
    (h : (G.map f).Adj x y) : ∃ u v, G.Adj u v ∧ f u = x ∧ f v = y := by
  obtain ⟨_, u, v, huv, hx, hy⟩ := h
  exact ⟨u, v, huv, hx, hy⟩

private lemma map_castSucc_disjoint {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Disjoint G.edgeSet H.edgeSet) :
    Disjoint (G.map Fin.castSucc).edgeSet (H.map Fin.castSucc).edgeSet := by
  rw [Set.disjoint_left] at h ⊢
  intro e heG heH
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at heG heH
    rcases map_adj_imp heG with ⟨u, v, huv, hx, hy⟩
    rcases map_adj_imp heH with ⟨u', v', huv', hx', hy'⟩
    have hu : u = u' := Fin.castSucc_injective n (hx.trans hx'.symm)
    have hv : v = v' := Fin.castSucc_injective n (hy.trans hy'.symm)
    subst hu; subst hv
    exact @h s(u, v) huv huv'

private lemma map_succ_disjoint {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : Disjoint G.edgeSet H.edgeSet) :
    Disjoint (G.map Fin.succ).edgeSet (H.map Fin.succ).edgeSet := by
  rw [Set.disjoint_left] at h ⊢
  intro e heG heH
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at heG heH
    rcases map_adj_imp heG with ⟨u, v, huv, hx, hy⟩
    rcases map_adj_imp heH with ⟨u', v', huv', hx', hy'⟩
    have hu : u = u' := Fin.succ_injective n (hx.trans hx'.symm)
    have hv : v = v' := Fin.succ_injective n (hy.trans hy'.symm)
    subst hu; subst hv
    exact @h s(u, v) huv huv'

private lemma map_comp_eq {α β γ : Type*} (G : SimpleGraph α) {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (G.map f).map g = G.map (g ∘ f) := by
  ext x y
  rw [map_adj_of_inj hg, map_adj_of_inj (hg.comp hf)]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    rcases (map_adj_of_inj hf).mp hab with ⟨u, v, huv, rfl, rfl⟩
    exact ⟨u, v, huv, rfl, rfl⟩
  · rintro ⟨u, v, huv, rfl, rfl⟩
    exact ⟨f u, f v, (map_adj_of_inj hf).mpr ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩

private lemma adj_cast {T : (k : ℕ) → SimpleGraph (Fin k)} {k n : ℕ} (h : k = n)
    {u v : Fin k} (huv : (T k).Adj u v) : (T n).Adj (Fin.cast h u) (Fin.cast h v) := by
  subst h; exact huv

/-- Stronger inductive invariant (Zaks–Liu 1977 diagonal-cut packing):
for every `n ≥ 2` and every family `T` of stars and paths on `2..n`, there exists a packing
`f` into `Fin n` and a threshold `s ∈ {n - 1, n}` such that every embedded tree `T k` lies
entirely in the region `u + v < s` or entirely in the region `u + v ≥ s`. -/
private lemma stars_or_paths_strong (n : ℕ) (hn : 2 ≤ n)
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n,
      (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k)) :
    ∃ (s : ℕ) (f : (k : Set.Icc 2 n) → Fin k → Fin n),
      (s = n - 1 ∨ s = n) ∧
      (∀ k : Set.Icc 2 n, Function.Injective (f k)) ∧
      (∀ k l : Set.Icc 2 n, (k : ℕ) < (l : ℕ) →
        Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
      (∀ k : Set.Icc 2 n,
        edgeSumBelow ((T k).map (f k)) s ∨ edgeSumAbove ((T k).map (f k)) s) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · -- Base case: n = 2 (m = 1)
      have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨2, fun k => ?_, Or.inr rfl, ?_, ?_, ?_⟩
      · intro x
        exact Fin.cast (by have := k.2; simp only [Set.mem_Icc] at this; omega) x
      · intro k x y hxy
        exact Fin.ext (by simpa using congrArg Fin.val hxy)
      · intro k l hkl
        have hk := k.2; have hl := l.2
        simp only [Set.mem_Icc] at hk hl
        omega
      · intro k
        left
        intro u v huv
        have hne : u ≠ v := SimpleGraph.ne_of_adj _ huv
        omega
    · -- Inductive step: m ≥ 2, going from m to m + 1
      have hm2 : 2 ≤ m := by omega
      have hTm : ∀ k ∈ Set.Icc 2 m,
          (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k) :=
        fun k hk => hT k ⟨hk.1, hk.2.trans (Nat.le_succ m)⟩
      rcases ih hm2 hTm with ⟨s, fprev, hs, hfinj, hfdisj, hfcut⟩
      have hTop := hT (m + 1) ⟨by omega, le_rfl⟩
      -- Helper to view k ∈ Icc 2 (m+1) with k ≤ m as an element of Icc 2 m
      rcases hTop with ⟨c, hstar⟩ | hiso
      · -- Case A: T (m + 1) is a star
        rcases hs with hs_eq | hs_eq <;> rw [hs_eq] at hfcut
        · -- Subcase A1: s = m - 1. Shift old trees by Fin.succ; put star at vertex 0.
          let fnew : (k : Set.Icc 2 (m + 1)) → Fin k → Fin (m + 1) := fun k =>
            if hk : (k : ℕ) ≤ m then
              Fin.succ ∘ fprev ⟨k, k.2.1, hk⟩
            else
              fun x => Equiv.swap c ⟨0, by omega⟩ (Fin.cast (by have := k.2; simp only [Set.mem_Icc] at this; omega) x)
          refine ⟨m + 1, fnew, Or.inr rfl, ?_, ?_, ?_⟩
          · intro k
            dsimp only [fnew]
            split_ifs with hk
            · exact (Fin.succ_injective m).comp (hfinj ⟨k, k.2.1, hk⟩)
            · intro x y hxy
              have := (Equiv.swap c ⟨0, by omega⟩).injective hxy
              exact Fin.ext (by simpa using congrArg Fin.val this)
          · intro k l hkl
            have hk : (k : ℕ) ≤ m := by have := l.2.2; omega
            dsimp only [fnew]
            rw [dite_eq_left hk]
            split_ifs with hl
            · rw [← map_comp_eq _ (hfinj _) (Fin.succ_injective m), ← map_comp_eq _ (hfinj _) (Fin.succ_injective m)]
              exact map_succ_disjoint (hfdisj ⟨k, k.2.1, hk⟩ ⟨l, l.2.1, hl⟩ hkl)
            · -- k ≤ m (shifted by succ, so all edge endpoints ≥ 1) vs l = m + 1 (star at 0, so one endpoint = 0)
              rw [Set.disjoint_left]
              intro e hek hel
              induction e using Sym2.ind with
              | _ x y =>
                rw [SimpleGraph.mem_edgeSet] at hek hel
                rcases map_adj_imp hek with ⟨u, v, _, hx, hy⟩
                rcases map_adj_imp hel with ⟨u', v', huv', hx', hy'⟩
                have hl_eq : (l : ℕ) = m + 1 := by have := l.2.2; omega
                have hx0 : 0 < x.val := by rw [← hx]; simp
                have hy0 : 0 < y.val := by rw [← hy]; simp
                -- In starGraph c, either u' = c or v' = c after cast, so x = 0 or y = 0
                have hstar_l : ∀ a b : Fin l, (T l).Adj a b →
                    (Fin.cast hl_eq a = c ∨ Fin.cast hl_eq b = c) := by
                  intro a b hab
                  have hab' : (T (m + 1)).Adj (Fin.cast hl_eq a) (Fin.cast hl_eq b) := adj_cast hl_eq hab
                  rw [hstar] at hab'
                  exact hab'.2
                rcases hstar_l u' v' huv' with hu' | hv'
                · have : x = ⟨0, by omega⟩ := by rw [← hx', hu']; simp
                  rw [this] at hx0; exact lt_irrefl 0 hx0
                · have : y = ⟨0, by omega⟩ := by rw [← hy', hv']; simp
                  rw [this] at hy0; exact lt_irrefl 0 hy0
          · intro k
            dsimp only [fnew]
            split_ifs with hk
            · rcases hfcut ⟨k, k.2.1, hk⟩ with hlt | hge
              · left
                intro x y hxy
                rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                have := hlt (fprev ⟨k, k.2.1, hk⟩ u) (fprev ⟨k, k.2.1, hk⟩ v)
                  ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                simp only [Function.comp_apply, Fin.val_succ]
                omega
              · right
                intro x y hxy
                rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                have := hge (fprev ⟨k, k.2.1, hk⟩ u) (fprev ⟨k, k.2.1, hk⟩ v)
                  ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                simp only [Function.comp_apply, Fin.val_succ]
                omega
            · left
              intro x y hxy
              rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
              have hk_eq : (k : ℕ) = m + 1 := by have := k.2.2; omega
              have hab' : (T (m + 1)).Adj (Fin.cast hk_eq u) (Fin.cast hk_eq v) := adj_cast hk_eq huv
              rw [hstar] at hab'
              rcases hab'.2 with hu | hv
              · simp [hu]; omega
              · simp [hv]; omega
        · -- Subcase A2: s = m. Keep old trees via Fin.castSucc; put star at vertex m.
          let fnew : (k : Set.Icc 2 (m + 1)) → Fin k → Fin (m + 1) := fun k =>
            if hk : (k : ℕ) ≤ m then
              Fin.castSucc ∘ fprev ⟨k, k.2.1, hk⟩
            else
              fun x => Equiv.swap c ⟨m, by omega⟩ (Fin.cast (by have := k.2; simp only [Set.mem_Icc] at this; omega) x)
          refine ⟨m, fnew, Or.inl rfl, ?_, ?_, ?_⟩
          · intro k
            dsimp only [fnew]
            split_ifs with hk
            · exact (Fin.castSucc_injective m).comp (hfinj ⟨k, k.2.1, hk⟩)
            · intro x y hxy
              have := (Equiv.swap c ⟨m, by omega⟩).injective hxy
              exact Fin.ext (by simpa using congrArg Fin.val this)
          · intro k l hkl
            have hk : (k : ℕ) ≤ m := by have := l.2.2; omega
            dsimp only [fnew]
            rw [dite_eq_left hk]
            split_ifs with hl
            · rw [← map_comp_eq _ (hfinj _) (Fin.castSucc_injective m), ← map_comp_eq _ (hfinj _) (Fin.castSucc_injective m)]
              exact map_castSucc_disjoint (hfdisj ⟨k, k.2.1, hk⟩ ⟨l, l.2.1, hl⟩ hkl)
            · rw [Set.disjoint_left]
              intro e hek hel
              induction e using Sym2.ind with
              | _ x y =>
                rw [SimpleGraph.mem_edgeSet] at hek hel
                rcases map_adj_imp hek with ⟨u, v, _, hx, hy⟩
                rcases map_adj_imp hel with ⟨u', v', huv', hx', hy'⟩
                have hl_eq : (l : ℕ) = m + 1 := by have := l.2.2; omega
                have hxm : x.val < m := by rw [← hx]; exact (fprev ⟨k, k.2.1, hk⟩ u).isLt
                have hym : y.val < m := by rw [← hy]; exact (fprev ⟨k, k.2.1, hk⟩ v).isLt
                have hab' : (T (m + 1)).Adj (Fin.cast hl_eq u') (Fin.cast hl_eq v') := adj_cast hl_eq huv'
                rw [hstar] at hab'
                rcases hab'.2 with hu' | hv'
                · have : x = ⟨m, by omega⟩ := by rw [← hx', hu']; simp
                  rw [this] at hxm; exact lt_irrefl m hxm
                · have : y = ⟨m, by omega⟩ := by rw [← hy', hv']; simp
                  rw [this] at hym; exact lt_irrefl m hym
          · intro k
            dsimp only [fnew]
            split_ifs with hk
            · rcases hfcut ⟨k, k.2.1, hk⟩ with hlt | hge
              · left
                intro x y hxy
                rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                exact hlt (fprev ⟨k, k.2.1, hk⟩ u) (fprev ⟨k, k.2.1, hk⟩ v)
                  ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
              · right
                intro x y hxy
                rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                exact hge (fprev ⟨k, k.2.1, hk⟩ u) (fprev ⟨k, k.2.1, hk⟩ v)
                  ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
            · right
              intro x y hxy
              rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
              have hk_eq : (k : ℕ) = m + 1 := by have := k.2.2; omega
              have hab' : (T (m + 1)).Adj (Fin.cast hk_eq u) (Fin.cast hk_eq v) := adj_cast hk_eq huv
              rw [hstar] at hab'
              rcases hab'.2 with hu | hv
              · simp [hu]
              · simp [hv]
      · -- Case B: T (m + 1) is isomorphic to pathGraph (m + 1)
        rcases hiso with ⟨iso⟩
        classical
        rcases hs with hs_eq | hs_eq
        · rw [hs_eq] at hfcut
          let isLeft (k : Set.Icc 2 m) : Prop := edgeSumBelow ((T k).map (fprev k)) (m - 1)
          -- Subcase B1: s = m - 1.
          -- Old left (< m - 1) stay via castSucc; old right (>= m - 1) shift via succ (>= m + 1).
          -- New path uses pathEmb (m + 1) false (edge sums in {m - 1, m}).
          -- New threshold s' = m + 1.
          let fnew : (k : Set.Icc 2 (m + 1)) → Fin k → Fin (m + 1) := fun k =>
            if hk : (k : ℕ) ≤ m then
              if isLeft ⟨k, k.2.1, hk⟩ then
                Fin.castSucc ∘ fprev ⟨k, k.2.1, hk⟩
              else
                Fin.succ ∘ fprev ⟨k, k.2.1, hk⟩
            else
              fun x => pathEmb (m + 1) false (iso (Fin.cast (by have := k.2; simp only [Set.mem_Icc] at this; omega) x))
          have hpath_bounds : ∀ (k : Set.Icc 2 (m + 1)) (hk : ¬ (k : ℕ) ≤ m) (x y : Fin (m + 1)),
              ((T k).map (fnew k)).Adj x y → m - 1 ≤ x.val + y.val ∧ x.val + y.val ≤ m := by
            intro k hk x y hxy
            dsimp only [fnew] at hxy
            rw [dite_eq_right hk] at hxy
            rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
            have hk_eq : (k : ℕ) = m + 1 := by have := k.2.2; omega
            have hab' : (T (m + 1)).Adj (Fin.cast hk_eq u) (Fin.cast hk_eq v) := adj_cast hk_eq huv
            have hp : (pathGraph (m + 1)).Adj (iso (Fin.cast hk_eq u)) (iso (Fin.cast hk_eq v)) :=
              iso.map_rel_iff.mpr hab'
            rw [SimpleGraph.pathGraph_adj] at hp
            have hsum := pathEmb_adj_sum_low hp
            omega
          refine ⟨m + 1, fnew, Or.inr rfl, ?_, ?_, ?_⟩
          · intro k
            dsimp only [fnew]
            split_ifs with hk hL
            · exact (Fin.castSucc_injective m).comp (hfinj ⟨k, k.2.1, hk⟩)
            · exact (Fin.succ_injective m).comp (hfinj ⟨k, k.2.1, hk⟩)
            · intro x y hxy
              have := iso.injective (pathEmb_injective (m + 1) false hxy)
              exact Fin.ext (by simpa using congrArg Fin.val this)
          · intro k l hkl
            have hk : (k : ℕ) ≤ m := by have := l.2.2; omega
            by_cases hl : (l : ℕ) ≤ m
            · dsimp only [fnew]
              rw [dite_eq_left hk, dite_eq_left hl]
              by_cases hLk : isLeft ⟨k, k.2.1, hk⟩ <;> by_cases hLl : isLeft ⟨l, l.2.1, hl⟩
              · rw [ite_eq_left hLk, ite_eq_left hLl, ← map_comp_eq _ (hfinj _) (Fin.castSucc_injective m), ← map_comp_eq _ (hfinj _) (Fin.castSucc_injective m)]
                exact map_castSucc_disjoint (hfdisj ⟨k, k.2.1, hk⟩ ⟨l, l.2.1, hl⟩ hkl)
              · rw [ite_eq_left hLk, ite_eq_right hLl]
                apply disjoint_of_edgeSum_sep (t := m - 1)
                · intro x y hxy
                  rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                  exact hLk _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                · intro x y hxy
                  rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                  have hR : edgeSumAbove ((T l).map (fprev ⟨l, l.2.1, hl⟩)) (m - 1) :=
                    (hfcut ⟨l, l.2.1, hl⟩).resolve_left hLl
                  have := hR _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                  simp only [Function.comp_apply, Fin.val_succ]; omega
              · rw [ite_eq_right hLk, ite_eq_left hLl]
                exact (disjoint_of_edgeSum_sep (t := m - 1)
                  (fun x y hxy => by
                    rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                    exact hLl _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩))
                  (fun x y hxy => by
                    rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                    have hR : edgeSumAbove ((T k).map (fprev ⟨k, k.2.1, hk⟩)) (m - 1) :=
                      (hfcut ⟨k, k.2.1, hk⟩).resolve_left hLk
                    have := hR _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                    simp only [Function.comp_apply, Fin.val_succ]; omega)).symm
              · rw [ite_eq_right hLk, ite_eq_right hLl, ← map_comp_eq _ (hfinj _) (Fin.succ_injective m), ← map_comp_eq _ (hfinj _) (Fin.succ_injective m)]
                exact map_succ_disjoint (hfdisj ⟨k, k.2.1, hk⟩ ⟨l, l.2.1, hl⟩ hkl)
            · -- k ≤ m vs l = m + 1
              by_cases hLk : isLeft ⟨k, k.2.1, hk⟩
              · apply disjoint_of_edgeSum_sep (t := m - 1)
                · intro x y hxy
                  dsimp only [fnew] at hxy
                  rw [dite_eq_left hk, ite_eq_left hLk] at hxy
                  rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                  exact hLk _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                · intro x y hxy
                  exact (hpath_bounds l hl x y hxy).1
              · exact (disjoint_of_edgeSum_sep (t := m + 1)
                  (fun x y hxy => by have := (hpath_bounds l hl x y hxy).2; omega)
                  (fun x y hxy => by
                    dsimp only [fnew] at hxy
                    rw [dite_eq_left hk, ite_eq_right hLk] at hxy
                    rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                    have hR := (hfcut ⟨k, k.2.1, hk⟩).resolve_left hLk
                    have := hR _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                    simp only [Function.comp_apply, Fin.val_succ]; omega)).symm
          · intro k
            by_cases hk : (k : ℕ) ≤ m
            · by_cases hLk : isLeft ⟨k, k.2.1, hk⟩
              · left
                intro x y hxy
                dsimp only [fnew] at hxy
                rw [dite_eq_left hk, ite_eq_left hLk] at hxy
                rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                have := hLk _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                simp only [Function.comp_apply, Fin.val_castSucc]; omega
              · right
                intro x y hxy
                dsimp only [fnew] at hxy
                rw [dite_eq_left hk, ite_eq_right hLk] at hxy
                rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                have hR := (hfcut ⟨k, k.2.1, hk⟩).resolve_left hLk
                have := hR _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                simp only [Function.comp_apply, Fin.val_succ]; omega
            · left
              intro x y hxy
              have := (hpath_bounds k hk x y hxy).2
              omega
        · rw [hs_eq] at hfcut
          let isLeft (k : Set.Icc 2 m) : Prop := edgeSumBelow ((T k).map (fprev k)) m
          -- Subcase B2: s = m.
          -- Old left (< m) stay via castSucc; old right (>= m) shift via succ (>= m + 2).
          -- New path uses pathEmb (m + 1) true (edge sums in {m, m + 1}).
          -- New threshold s' = m.
          let fnew : (k : Set.Icc 2 (m + 1)) → Fin k → Fin (m + 1) := fun k =>
            if hk : (k : ℕ) ≤ m then
              if isLeft ⟨k, k.2.1, hk⟩ then
                Fin.castSucc ∘ fprev ⟨k, k.2.1, hk⟩
              else
                Fin.succ ∘ fprev ⟨k, k.2.1, hk⟩
            else
              fun x => pathEmb (m + 1) true (iso (Fin.cast (by have := k.2; simp only [Set.mem_Icc] at this; omega) x))
          have hpath_bounds : ∀ (k : Set.Icc 2 (m + 1)) (hk : ¬ (k : ℕ) ≤ m) (x y : Fin (m + 1)),
              ((T k).map (fnew k)).Adj x y → m ≤ x.val + y.val ∧ x.val + y.val ≤ m + 1 := by
            intro k hk x y hxy
            dsimp only [fnew] at hxy
            rw [dite_eq_right hk] at hxy
            rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
            have hk_eq : (k : ℕ) = m + 1 := by have := k.2.2; omega
            have hab' : (T (m + 1)).Adj (Fin.cast hk_eq u) (Fin.cast hk_eq v) := adj_cast hk_eq huv
            have hp : (pathGraph (m + 1)).Adj (iso (Fin.cast hk_eq u)) (iso (Fin.cast hk_eq v)) :=
              iso.map_rel_iff.mpr hab'
            rw [SimpleGraph.pathGraph_adj] at hp
            have hsum := pathEmb_adj_sum_high hp
            omega
          refine ⟨m, fnew, Or.inl rfl, ?_, ?_, ?_⟩
          · intro k
            dsimp only [fnew]
            split_ifs with hk hL
            · exact (Fin.castSucc_injective m).comp (hfinj ⟨k, k.2.1, hk⟩)
            · exact (Fin.succ_injective m).comp (hfinj ⟨k, k.2.1, hk⟩)
            · intro x y hxy
              have := iso.injective (pathEmb_injective (m + 1) true hxy)
              exact Fin.ext (by simpa using congrArg Fin.val this)
          · intro k l hkl
            have hk : (k : ℕ) ≤ m := by have := l.2.2; omega
            by_cases hl : (l : ℕ) ≤ m
            · dsimp only [fnew]
              rw [dite_eq_left hk, dite_eq_left hl]
              by_cases hLk : isLeft ⟨k, k.2.1, hk⟩ <;> by_cases hLl : isLeft ⟨l, l.2.1, hl⟩
              · rw [ite_eq_left hLk, ite_eq_left hLl, ← map_comp_eq _ (hfinj _) (Fin.castSucc_injective m), ← map_comp_eq _ (hfinj _) (Fin.castSucc_injective m)]
                exact map_castSucc_disjoint (hfdisj ⟨k, k.2.1, hk⟩ ⟨l, l.2.1, hl⟩ hkl)
              · rw [ite_eq_left hLk, ite_eq_right hLl]
                apply disjoint_of_edgeSum_sep (t := m)
                · intro x y hxy
                  rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                  exact hLk _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                · intro x y hxy
                  rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                  have hR := (hfcut ⟨l, l.2.1, hl⟩).resolve_left hLl
                  have := hR _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                  simp only [Function.comp_apply, Fin.val_succ]; omega
              · rw [ite_eq_right hLk, ite_eq_left hLl]
                exact (disjoint_of_edgeSum_sep (t := m)
                  (fun x y hxy => by
                    rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                    exact hLl _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩))
                  (fun x y hxy => by
                    rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                    have hR := (hfcut ⟨k, k.2.1, hk⟩).resolve_left hLk
                    have := hR _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                    simp only [Function.comp_apply, Fin.val_succ]; omega)).symm
              · rw [ite_eq_right hLk, ite_eq_right hLl, ← map_comp_eq _ (hfinj _) (Fin.succ_injective m), ← map_comp_eq _ (hfinj _) (Fin.succ_injective m)]
                exact map_succ_disjoint (hfdisj ⟨k, k.2.1, hk⟩ ⟨l, l.2.1, hl⟩ hkl)
            · by_cases hLk : isLeft ⟨k, k.2.1, hk⟩
              · apply disjoint_of_edgeSum_sep (t := m)
                · intro x y hxy
                  dsimp only [fnew] at hxy
                  rw [dite_eq_left hk, ite_eq_left hLk] at hxy
                  rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                  exact hLk _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                · intro x y hxy
                  exact (hpath_bounds l hl x y hxy).1
              · exact (disjoint_of_edgeSum_sep (t := m + 2)
                  (fun x y hxy => by have := (hpath_bounds l hl x y hxy).2; omega)
                  (fun x y hxy => by
                    dsimp only [fnew] at hxy
                    rw [dite_eq_left hk, ite_eq_right hLk] at hxy
                    rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                    have hR := (hfcut ⟨k, k.2.1, hk⟩).resolve_left hLk
                    have := hR _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                    simp only [Function.comp_apply, Fin.val_succ]; omega)).symm
          · intro k
            by_cases hk : (k : ℕ) ≤ m
            · by_cases hLk : isLeft ⟨k, k.2.1, hk⟩
              · left
                intro x y hxy
                dsimp only [fnew] at hxy
                rw [dite_eq_left hk, ite_eq_left hLk] at hxy
                rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                exact hLk _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
              · right
                intro x y hxy
                dsimp only [fnew] at hxy
                rw [dite_eq_left hk, ite_eq_right hLk] at hxy
                rcases map_adj_imp hxy with ⟨u, v, huv, rfl, rfl⟩
                have hR := (hfcut ⟨k, k.2.1, hk⟩).resolve_left hLk
                have := hR _ _ ((map_adj_of_inj (hfinj _)).mpr ⟨u, v, huv, rfl, rfl⟩)
                simp only [Function.comp_apply, Fin.val_succ]; omega
            · right
              intro x y hxy
              exact (hpath_bounds k hk x y hxy).1

theorem erdos_743.variants.stars_or_paths (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hT : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) :
    IsPacking n (Set.Icc 2 n) T := by
  by_cases hn : 2 ≤ n
  · rcases stars_or_paths_strong n hn T (fun k hk => (hT k hk).2) with
      ⟨_, f, _, hfinj, hfdisj, _⟩
    exact ⟨f, hfinj, hfdisj⟩
  · refine ⟨fun k => absurd k.2 (by simp only [Set.mem_Icc]; omega), ?_, ?_⟩
    · intro k; exfalso; have := k.2; simp only [Set.mem_Icc] at this; omega
    · intro k; exfalso; have := k.2; simp only [Set.mem_Icc] at this; omega

end Erdos743

#print axioms Erdos743.erdos_743.variants.stars_or_paths
