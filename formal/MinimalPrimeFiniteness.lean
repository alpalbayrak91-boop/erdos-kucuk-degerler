import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Push

namespace MinimalPrime

/-- Prime `p` is minimal in base `b ≥ 2` when no prime `q ≠ p` has `Nat.digits b q` as a
sublist of `Nat.digits b p`. -/
def IsMinimalPrimeInBase (b p : ℕ) : Prop :=
  2 ≤ b ∧ p.Prime ∧ ¬∃ q : ℕ, q.Prime ∧ q ≠ p ∧ (Nat.digits b q).Sublist (Nat.digits b p)

section Higman

private def IsBad {b : ℕ} (f : ℕ → List (Fin b)) : Prop :=
  ∀ i j : ℕ, i < j → ¬ (f i).Sublist (f j)

private def ExtendsToBad {b : ℕ} (pref : List (List (Fin b))) : Prop :=
  ∃ g : ℕ → List (Fin b), IsBad g ∧ ∀ k (hk : k < pref.length), g k = pref[k]

private noncomputable def minBadStep {b : ℕ} (pref : List (List (Fin b))) : List (Fin b) :=
  open scoped Classical in
  if h : ExtendsToBad pref then
    have hex : ∃ len : ℕ, ∃ w : List (Fin b), w.length = len ∧ ExtendsToBad (pref ++ [w]) := by
      rcases h with ⟨g, hg, hpref⟩
      refine ⟨(g pref.length).length, g pref.length, rfl, g, hg, ?_⟩
      intro k hk
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < pref.length
      · rw [List.getElem_append_left hlt]
        exact hpref k hlt
      · have heq : k = pref.length := by omega
        subst heq
        simp
    (Nat.find_spec hex).choose
  else
    []

private lemma minBadStep_spec {b : ℕ} {pref : List (List (Fin b))} (h : ExtendsToBad pref) :
    ExtendsToBad (pref ++ [minBadStep pref]) ∧
    ∀ w : List (Fin b), ExtendsToBad (pref ++ [w]) → (minBadStep pref).length ≤ w.length := by
  classical
  have hex : ∃ len : ℕ, ∃ w : List (Fin b), w.length = len ∧ ExtendsToBad (pref ++ [w]) := by
    rcases h with ⟨g, hg, hpref⟩
    refine ⟨(g pref.length).length, g pref.length, rfl, g, hg, ?_⟩
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < pref.length
    · rw [List.getElem_append_left hlt]
      exact hpref k hlt
    · have heq : k = pref.length := by omega
      subst heq
      simp
  have hdef : minBadStep pref = (Nat.find_spec hex).choose := by
    simp only [minBadStep, h, ↓reduceDIte]
  rw [hdef]
  have hspec := (Nat.find_spec hex).choose_spec
  refine ⟨hspec.2, fun w hw => ?_⟩
  rw [hspec.1]
  exact Nat.find_min' hex ⟨w, rfl, hw⟩

private noncomputable def minBadPref {b : ℕ} : ℕ → List (List (Fin b))
  | 0 => []
  | n + 1 => minBadPref n ++ [minBadStep (minBadPref n)]

private lemma minBadPref_length {b : ℕ} (n : ℕ) : (minBadPref (b := b) n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [minBadPref, ih]

private lemma minBadPref_extends {b : ℕ} (h0 : ∃ f : ℕ → List (Fin b), IsBad f) (n : ℕ) :
    ExtendsToBad (minBadPref (b := b) n) := by
  induction n with
  | zero =>
    rcases h0 with ⟨f, hf⟩
    exact ⟨f, hf, fun k hk => by simp [minBadPref] at hk⟩
  | succ n ih =>
    exact (minBadStep_spec ih).1

private lemma minBadPref_getElem {b : ℕ} {n k : ℕ} (hk : k < n) :
    (minBadPref (b := b) n)[k]'(by rw [minBadPref_length]; exact hk) =
      minBadStep (minBadPref (b := b) k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hlt : k < n
    · simp only [minBadPref]
      rw [List.getElem_append_left (by rw [minBadPref_length]; exact hlt)]
      exact ih hlt
    · have heq : k = n := by omega
      subst heq
      simp [minBadPref, minBadPref_length]

private theorem higman_fin (b : ℕ) (f : ℕ → List (Fin b)) :
    ∃ i j : ℕ, i < j ∧ (f i).Sublist (f j) := by
  by_contra hno
  push Not at hno
  have h0 : ∃ f : ℕ → List (Fin b), IsBad f := ⟨f, hno⟩
  let m : ℕ → List (Fin b) := fun n => minBadStep (minBadPref n)
  have hm_bad : IsBad m := by
    intro i j hij
    rcases minBadPref_extends h0 (j + 1) with ⟨g, hg, hpref⟩
    have hgi : g i = m i := by
      have h1 := hpref i (by rw [minBadPref_length]; omega)
      rwa [minBadPref_getElem (by omega)] at h1
    have hgj : g j = m j := by
      have h2 := hpref j (by rw [minBadPref_length]; omega)
      rwa [minBadPref_getElem (by omega)] at h2
    rw [← hgi, ← hgj]
    exact hg i j hij
  have hm_ne : ∀ n : ℕ, m n ≠ [] := by
    intro n hnil
    have hsub : (m n).Sublist (m (n + 1)) := by rw [hnil]; exact List.nil_sublist _
    exact hm_bad n (n + 1) (Nat.lt_succ_self n) hsub
  obtain ⟨a, ha_inf_type⟩ := Finite.exists_infinite_fiber (fun n => (m n).head (hm_ne n))
  have ha_inf : Set.Infinite {n : ℕ | (m n).head (hm_ne n) = a} := by
    simpa [Set.preimage] using Set.infinite_coe_iff.mp ha_inf_type
  let idx : ℕ → ℕ := Nat.nth (fun n => (m n).head (hm_ne n) = a)
  have hidx_mono : StrictMono idx := Nat.nth_strictMono ha_inf
  have hidx_head : ∀ r : ℕ, (m (idx r)).head (hm_ne (idx r)) = a :=
    fun r => Nat.nth_mem_of_infinite ha_inf r
  have hidx_cons : ∀ r : ℕ, m (idx r) = a :: (m (idx r)).tail := by
    intro r
    exact (List.cons_head_tail (hm_ne (idx r))).symm.trans (by rw [hidx_head r])
  let g' : ℕ → List (Fin b) := fun k =>
    if k < idx 0 then m k else (m (idx (k - idx 0))).tail
  have hg'_bad : IsBad g' := by
    intro p q hpq
    dsimp only [g']
    split_ifs with hp hq hq
    · exact hm_bad p q hpq
    · intro hsub
      have hsub' : (m p).Sublist (m (idx (q - idx 0))) := by
        rw [hidx_cons (q - idx 0)]
        exact hsub.cons a
      have hlt : p < idx (q - idx 0) := lt_of_lt_of_le hp (hidx_mono.monotone (Nat.zero_le _))
      exact hm_bad p (idx (q - idx 0)) hlt hsub'
    · omega
    · intro hsub
      have hsub' : (m (idx (p - idx 0))).Sublist (m (idx (q - idx 0))) := by
        rw [hidx_cons (p - idx 0), hidx_cons (q - idx 0)]
        exact hsub.cons_cons a
      have hlt : idx (p - idx 0) < idx (q - idx 0) := hidx_mono (by omega)
      exact hm_bad _ _ hlt hsub'
  have hg'_ext : ExtendsToBad (minBadPref (idx 0) ++ [(m (idx 0)).tail]) := by
    refine ⟨g', hg'_bad, ?_⟩
    intro k hk
    rw [List.length_append, minBadPref_length, List.length_singleton] at hk
    by_cases hlt : k < idx 0
    · rw [List.getElem_append_left (by rw [minBadPref_length]; exact hlt)]
      rw [minBadPref_getElem hlt]
      simp only [g', hlt, ↓reduceIte, m]
    · have heq : k = idx 0 := by omega
      subst heq
      simp [g', minBadPref_length]
  have hle := (minBadStep_spec (minBadPref_extends h0 (idx 0))).2 ((m (idx 0)).tail) hg'_ext
  have hlt : ((m (idx 0)).tail).length < (m (idx 0)).length := by
    rw [hidx_cons 0]
    simp
  exact absurd hle (not_le_of_gt hlt)

end Higman

/-- Finiteness of minimal primes (empty for `b < 2`, and finite by Higman's lemma for `b ≥ 2`):
for every `b : ℕ`, the set of primes satisfying `IsMinimalPrimeInBase b p` is finite. -/
theorem minimal_primes_finite_in_every_base (b : ℕ) :
    {p : ℕ | IsMinimalPrimeInBase b p}.Finite := by
  by_cases hb : b < 2
  · have hempty : {p : ℕ | IsMinimalPrimeInBase b p} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact absurd h.1 (not_le_of_gt hb)
    rw [hempty]
    exact Set.finite_empty
  · push Not at hb
    by_contra hinf
    have hS : Set.Infinite {p : ℕ | IsMinimalPrimeInBase b p} := hinf
    let e := Set.Infinite.natEmbedding _ hS
    let p : ℕ → ℕ := fun n => (e n).1
    have hp_mem : ∀ n, IsMinimalPrimeInBase b (p n) := fun n => (e n).2
    have hp_inj : Function.Injective p := fun i j h =>
      e.injective (Subtype.ext h)
    let f : ℕ → List (Fin b) := fun n =>
      (Nat.digits b (p n)).pmap (fun d hd => ⟨d, hd⟩)
        (fun d hd => Nat.digits_lt_base hb hd)
    obtain ⟨i, j, hij, hsub⟩ := higman_fin b f
    have hmap : ∀ n, (f n).map Fin.val = Nat.digits b (p n) := by
      intro n
      simp only [f, List.map_pmap]
      exact (List.pmap_eq_map (p := fun d => d < b) (f := fun d => d) _).trans (List.map_id _)
    have hdig : (Nat.digits b (p i)).Sublist (Nat.digits b (p j)) := by
      rw [← hmap i, ← hmap j]
      exact hsub.map Fin.val
    have hne : p i ≠ p j := fun h => absurd (hp_inj h) (ne_of_lt hij)
    exact (hp_mem j).2.2 ⟨p i, (hp_mem i).2.1, hne, hdig⟩

end MinimalPrime
