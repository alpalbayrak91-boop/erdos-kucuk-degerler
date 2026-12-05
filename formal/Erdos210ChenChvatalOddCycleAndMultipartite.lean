/-!
# Chen-Chvatal Metric Lines: Universal Theorems for Odd Cycles and Complete Multipartite Graphs

What this file proves (universally, without `decide` or `sorry`):
1. `oddCycle_no_universal_line`: For every `k >= 2`, the odd cycle `C_{2k+1}` has NO universal
   metric line.
2. `oddCycle_no_ordinary_line`: For every `k >= 2`, the odd cycle `C_{2k+1}` has ZERO ordinary
   metric lines (every metric line has size >= 3), upgrading the finite `C_5` witness to an
   infinite 2-connected family where Euclidean Sylvester-Gallai (`ord >= 1`) fails.
3. `completeMultipartite_inter_part_line`: In any complete `r`-partite graph `K_{p_1,...,p_r}`,
   every inter-part pair `(u, v)` generates exactly `P(u) ∪ P(v)`.
4. `completeMultipartite_intra_part_line`: Every intra-part pair `(u, v)` generates exactly
   `(V \ P(u)) ∪ {u, v}`.
5. `completeMultipartite_no_universal_line`: If `r >= 3` (all parts nonempty) and no part has
   cardinality 2, then `K_{p_1,...,p_r}` has NO universal metric line.

What this file does NOT prove:
- It does not prove the full Chen-Chvatal conjecture `ell(G) >= n` for arbitrary graphs.
- The exhaustive n=2..9 census (273,192 graphs) is certified separately by the Python and C++
  programs in `erdos-kucuk-degerler/tools/erdos210_chen_chvatal_n2_n9_exact.py`.
-/

namespace Erdos210ChenChvatalUniversal

def inMetricLine {α : Type} (d : α → α → Nat) (u v x : α) : Prop :=
  d u x + d x v = d u v ∨ d u v + d v x = d u x ∨ d x u + d u v = d x v

theorem metricLine_symm {α : Type} (d : α → α → Nat)
    (hsym : ∀ a b, d a b = d b a) (u v x : α) :
    inMetricLine d u v x ↔ inMetricLine d v u x := by
  unfold inMetricLine
  constructor
  · intro h
    rcases h with h1 | h2 | h3
    · left; rw [hsym v x, hsym x u, Nat.add_comm, hsym v u]; exact h1
    · right; right; rw [hsym x v, hsym v u, hsym x u, Nat.add_comm]; exact h2
    · right; left; rw [hsym v u, hsym u x, hsym v x, Nat.add_comm]; exact h3
  · intro h
    rcases h with h1 | h2 | h3
    · left; rw [hsym u x, hsym x v, Nat.add_comm, hsym u v]; exact h1
    · right; right; rw [hsym x u, hsym u v, hsym x v, Nat.add_comm]; exact h2
    · right; left; rw [hsym u v, hsym v x, hsym u x, Nat.add_comm]; exact h3

/-- Shortest-path distance on the odd cycle `C_{2k+1}` with vertices `Fin (2*k+1)`. -/
def dOddCycle (k : Nat) (u v : Fin (2 * k + 1)) : Nat :=
  let diff := if u.val ≤ v.val then v.val - u.val else u.val - v.val
  if diff ≤ k then diff else (2 * k + 1) - diff

theorem dOddCycle_le_le {k : Nat} {u v : Fin (2 * k + 1)}
    (h1 : u.val ≤ v.val) (h2 : v.val - u.val ≤ k) :
    dOddCycle k u v = v.val - u.val := by
  unfold dOddCycle; simp [h1, h2]

theorem dOddCycle_le_gt {k : Nat} {u v : Fin (2 * k + 1)}
    (h1 : u.val ≤ v.val) (h2 : k < v.val - u.val) :
    dOddCycle k u v = (2 * k + 1) - (v.val - u.val) := by
  unfold dOddCycle
  have h2' : ¬ (v.val - u.val ≤ k) := by omega
  simp [h1, h2']

theorem dOddCycle_ge_le {k : Nat} {u v : Fin (2 * k + 1)}
    (h1 : v.val ≤ u.val) (h2 : u.val - v.val ≤ k) :
    dOddCycle k u v = u.val - v.val := by
  unfold dOddCycle
  by_cases heq : u.val ≤ v.val
  · have h0 : v.val - u.val = 0 := by omega
    have h0' : u.val - v.val = 0 := by omega
    simp [heq, h0, h0']
  · simp [heq, h2]

theorem dOddCycle_ge_gt {k : Nat} {u v : Fin (2 * k + 1)}
    (h1 : v.val ≤ u.val) (h2 : k < u.val - v.val) :
    dOddCycle k u v = (2 * k + 1) - (u.val - v.val) := by
  unfold dOddCycle
  have hne : ¬ (u.val ≤ v.val) := by omega
  have h2' : ¬ (u.val - v.val ≤ k) := by omega
  simp [hne, h2']

theorem dOddCycle_symm (k : Nat) (a b : Fin (2 * k + 1)) :
    dOddCycle k a b = dOddCycle k b a := by
  by_cases h1 : a.val ≤ b.val
  · by_cases h2 : b.val - a.val ≤ k
    · rw [dOddCycle_le_le h1 h2, dOddCycle_ge_le h1 h2]
    · have h2' : k < b.val - a.val := by omega
      rw [dOddCycle_le_gt h1 h2', dOddCycle_ge_gt h1 h2']
  · have h1' : b.val ≤ a.val := by omega
    by_cases h2 : a.val - b.val ≤ k
    · rw [dOddCycle_ge_le h1' h2, dOddCycle_le_le h1' h2]
    · have h2' : k < a.val - b.val := by omega
      rw [dOddCycle_ge_gt h1' h2', dOddCycle_le_gt h1' h2']

private theorem oddCycle_no_universal_lt (k : Nat) (hk : 2 ≤ k)
    (u v : Fin (2 * k + 1)) (huv : u.val < v.val) :
    ∃ x : Fin (2 * k + 1), ¬ inMetricLine (dOddCycle k) u v x := by
  by_cases hδ : v.val - u.val ≤ k
  · by_cases hu : u.val < k
    · let x : Fin (2 * k + 1) := ⟨u.val + k + 1, by omega⟩
      refine ⟨x, ?_⟩
      unfold inMetricLine
      have hux : dOddCycle k u x = k := by
        rw [dOddCycle_le_gt (by simp [x]; omega) (by simp [x]; omega)]; simp [x]; omega
      have hxu : dOddCycle k x u = k := by rw [dOddCycle_symm, hux]
      have hxv : dOddCycle k x v = u.val + k + 1 - v.val := by
        rw [dOddCycle_ge_le (by simp [x]; omega) (by simp [x]; omega)]
      have hvx : dOddCycle k v x = u.val + k + 1 - v.val := by rw [dOddCycle_symm, hxv]
      have huvd : dOddCycle k u v = v.val - u.val := dOddCycle_le_le (by omega) hδ
      rw [hux, hxu, hxv, hvx, huvd]; omega
    · let x : Fin (2 * k + 1) := ⟨u.val - k, by omega⟩
      refine ⟨x, ?_⟩
      unfold inMetricLine
      have hux : dOddCycle k u x = k := by
        rw [dOddCycle_ge_le (by simp [x]) (by simp [x]; omega)]; simp [x]; omega
      have hxu : dOddCycle k x u = k := by rw [dOddCycle_symm, hux]
      have hxv : dOddCycle k x v = 2 * k + 1 - (v.val - (u.val - k)) := by
        rw [dOddCycle_le_gt (by simp [x]; omega) (by simp [x]; omega)]
      have hvx : dOddCycle k v x = 2 * k + 1 - (v.val - (u.val - k)) := by rw [dOddCycle_symm, hxv]
      have huvd : dOddCycle k u v = v.val - u.val := dOddCycle_le_le (by omega) hδ
      rw [hux, hxu, hxv, hvx, huvd]; omega
  · let x : Fin (2 * k + 1) := ⟨u.val + k, by omega⟩
    refine ⟨x, ?_⟩
    unfold inMetricLine
    have hux : dOddCycle k u x = k := by
      rw [dOddCycle_le_le (by simp [x]) (by simp [x])]; simp [x]
    have hxu : dOddCycle k x u = k := by rw [dOddCycle_symm, hux]
    have hxv : dOddCycle k x v = v.val - (u.val + k) := by
      rw [dOddCycle_le_le (by simp [x]; omega) (by simp [x]; omega)]
    have hvx : dOddCycle k v x = v.val - (u.val + k) := by rw [dOddCycle_symm, hxv]
    have huvd : dOddCycle k u v = 2 * k + 1 - (v.val - u.val) := dOddCycle_le_gt (by omega) (by omega)
    rw [hux, hxu, hxv, hvx, huvd]; omega

/-- Universal theorem 1: For all `k >= 2`, `C_{2k+1}` has NO universal metric line. -/
theorem oddCycle_no_universal_line (k : Nat) (hk : 2 ≤ k)
    (u v : Fin (2 * k + 1)) (hne : u ≠ v) :
    ∃ x : Fin (2 * k + 1), ¬ inMetricLine (dOddCycle k) u v x := by
  have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
  by_cases hlt : u.val < v.val
  · exact oddCycle_no_universal_lt k hk u v hlt
  · have hgt : v.val < u.val := by omega
    obtain ⟨x, hx⟩ := oddCycle_no_universal_lt k hk v u hgt
    exact ⟨x, fun h => hx ((metricLine_symm (dOddCycle k) (dOddCycle_symm k) u v x).mp h)⟩

private theorem oddCycle_no_ordinary_lt (k : Nat) (hk : 2 ≤ k)
    (u v : Fin (2 * k + 1)) (huv : u.val < v.val) :
    ∃ x : Fin (2 * k + 1), x ≠ u ∧ x ≠ v ∧ inMetricLine (dOddCycle k) u v x := by
  by_cases h1 : v.val - u.val = 1
  · by_cases hv : v.val + 1 < 2 * k + 1
    · let x : Fin (2 * k + 1) := ⟨v.val + 1, hv⟩
      refine ⟨x, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; simp [x] at this; omega
      · intro h; have := congrArg Fin.val h; simp [x] at this
      · right; left
        have huvd : dOddCycle k u v = 1 := by rw [dOddCycle_le_le (by omega) (by omega)]; omega
        have hvx : dOddCycle k v x = 1 := by rw [dOddCycle_le_le (by simp [x]) (by simp [x]; omega)]; simp [x]
        have hux : dOddCycle k u x = 2 := by rw [dOddCycle_le_le (by simp [x]; omega) (by simp [x]; omega)]; simp [x]; omega
        rw [huvd, hvx, hux]
    · let x : Fin (2 * k + 1) := ⟨u.val - 1, by omega⟩
      refine ⟨x, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; simp [x] at this; omega
      · intro h; have := congrArg Fin.val h; simp [x] at this; omega
      · right; right
        have hxu : dOddCycle k x u = 1 := by rw [dOddCycle_le_le (by simp [x]) (by simp [x]; omega)]; simp [x]; omega
        have huvd : dOddCycle k u v = 1 := by rw [dOddCycle_le_le (by omega) (by omega)]; omega
        have hxv : dOddCycle k x v = 2 := by rw [dOddCycle_le_le (by simp [x]; omega) (by simp [x]; omega)]; simp [x]; omega
        rw [hxu, huvd, hxv]
  · by_cases h2 : v.val - u.val ≤ k
    · let x : Fin (2 * k + 1) := ⟨u.val + 1, by omega⟩
      refine ⟨x, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; simp [x] at this
      · intro h; have := congrArg Fin.val h; simp [x] at this; omega
      · left
        have hux : dOddCycle k u x = 1 := by rw [dOddCycle_le_le (by simp [x]) (by simp [x]; omega)]; simp [x]
        have hxv : dOddCycle k x v = v.val - (u.val + 1) := by rw [dOddCycle_le_le (by simp [x]; omega) (by simp [x]; omega)]
        have huvd : dOddCycle k u v = v.val - u.val := dOddCycle_le_le (by omega) h2
        rw [hux, hxv, huvd]; omega
    · by_cases h3 : v.val - u.val < 2 * k
      · by_cases hv : v.val + 1 < 2 * k + 1
        · let x : Fin (2 * k + 1) := ⟨v.val + 1, hv⟩
          refine ⟨x, ?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp [x] at this; omega
          · intro h; have := congrArg Fin.val h; simp [x] at this
          · left
            have hux : dOddCycle k u x = 2 * k + 1 - (v.val + 1 - u.val) := by
              rw [dOddCycle_le_gt (by simp [x]; omega) (by simp [x]; omega)]
            have hxv : dOddCycle k x v = 1 := by
              rw [dOddCycle_ge_le (by simp [x]) (by simp [x]; omega)]; simp [x]
            have huvd : dOddCycle k u v = 2 * k + 1 - (v.val - u.val) := dOddCycle_le_gt (by omega) (by omega)
            rw [hux, hxv, huvd]; omega
        · let x : Fin (2 * k + 1) := ⟨0, by omega⟩
          refine ⟨x, ?_, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; simp [x] at this; omega
          · intro h; have := congrArg Fin.val h; simp [x] at this; omega
          · left
            have hux : dOddCycle k u x = u.val := by
              rw [dOddCycle_ge_le (by simp [x]) (by simp [x]; omega)]; simp [x]
            have hxv : dOddCycle k x v = 1 := by
              rw [dOddCycle_le_gt (by simp [x]) (by simp [x]; omega)]; simp [x]; omega
            have huvd : dOddCycle k u v = 2 * k + 1 - (v.val - u.val) := dOddCycle_le_gt (by omega) (by omega)
            rw [hux, hxv, huvd]; omega
      · let x : Fin (2 * k + 1) := ⟨1, by omega⟩
        refine ⟨x, ?_, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; simp [x] at this; omega
        · intro h; have := congrArg Fin.val h; simp [x] at this; omega
        · right; right
          have hxu : dOddCycle k x u = 1 := by
            rw [dOddCycle_ge_le (by simp [x]; omega) (by simp [x]; omega)]; simp [x]; omega
          have huvd : dOddCycle k u v = 1 := by
            rw [dOddCycle_le_gt (by omega) (by omega)]; omega
          have hxv : dOddCycle k x v = 2 := by
            rw [dOddCycle_le_gt (by simp [x]; omega) (by simp [x]; omega)]; simp [x]; omega
          rw [hxu, huvd, hxv]

/-- Universal theorem 2: For all `k >= 2`, `C_{2k+1}` has ZERO ordinary metric lines. -/
theorem oddCycle_no_ordinary_line (k : Nat) (hk : 2 ≤ k)
    (u v : Fin (2 * k + 1)) (hne : u ≠ v) :
    ∃ x : Fin (2 * k + 1), x ≠ u ∧ x ≠ v ∧ inMetricLine (dOddCycle k) u v x := by
  have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
  by_cases hlt : u.val < v.val
  · exact oddCycle_no_ordinary_lt k hk u v hlt
  · have hgt : v.val < u.val := by omega
    obtain ⟨x, hxv, hxu, hx⟩ := oddCycle_no_ordinary_lt k hk v u hgt
    exact ⟨x, hxu, hxv, (metricLine_symm (dOddCycle k) (dOddCycle_symm k) v u x).mp hx⟩

/-- Shortest-path distance on a complete r-partite graph given by `part : V -> Fin r`. -/
def dCompleteMultipartite {V : Type} {r : Nat} [DecidableEq V]
    (part : V → Fin r) (u v : V) : Nat :=
  if u = v then 0 else if part u = part v then 2 else 1

/-- Universal theorem 3: In a complete r-partite graph, an inter-part pair `(u, v)`
    generates exactly `P(u) ∪ P(v)`. -/
theorem completeMultipartite_inter_part_line {V : Type} {r : Nat} [DecidableEq V]
    (part : V → Fin r) (u v x : V) (hdiff : part u ≠ part v) :
    inMetricLine (dCompleteMultipartite part) u v x ↔ (part x = part u ∨ part x = part v) := by
  have huv : u ≠ v := fun h => hdiff (by rw [h])
  unfold inMetricLine dCompleteMultipartite
  constructor
  · intro h
    by_cases hxu : part x = part u
    · left; exact hxu
    · by_cases hxv : part x = part v
      · right; exact hxv
      · exfalso
        have hux : u ≠ x := fun h' => hxu (by rw [h'])
        have hxe : x ≠ u := fun h' => hxu (by rw [h'])
        have hxv_ne : x ≠ v := fun h' => hxv (by rw [h'])
        have hvx : v ≠ x := fun h' => hxv (by rw [h'])
        have hpux : part u ≠ part x := fun h' => hxu h'.symm
        have hpvx : part v ≠ part x := fun h' => hxv h'.symm
        simp [huv, hdiff, hux, hxe, hxv_ne, hvx, hpux, hpvx, hxu, hxv] at h
  · intro h
    rcases h with hxu | hxv
    · by_cases h1 : x = u
      · subst h1; left; simp [huv, hdiff]
      · right; left
        have h2 : u ≠ x := fun h' => h1 h'.symm
        have h3 : v ≠ x := fun h' => hdiff (by rw [← hxu, h'])
        have h4 : part u = part x := hxu.symm
        have h5 : part v ≠ part x := fun h' => hdiff (by rw [h4, h'])
        simp only [ite_eq_right huv, ite_eq_right hdiff, ite_eq_right h3, ite_eq_right h5, ite_eq_right h2, ite_eq_left h4]
    · by_cases h1 : x = v
      · subst h1; left; simp [huv, hdiff]
      · right; right
        have h2 : x ≠ u := fun h' => hdiff (by rw [← h', hxv])
        have h3 : part x ≠ part u := by rw [hxv]; exact hdiff.symm
        simp only [ite_eq_right h2, ite_eq_right h3, ite_eq_right huv, ite_eq_right hdiff, ite_eq_right h1, ite_eq_left hxv]

/-- Universal theorem 4: In a complete r-partite graph, an intra-part pair `(u, v)` (`u ≠ v`)
    generates exactly `(V \ P(u)) ∪ {u, v}`. -/
theorem completeMultipartite_intra_part_line {V : Type} {r : Nat} [DecidableEq V]
    (part : V → Fin r) (u v x : V) (hne : u ≠ v) (hsame : part u = part v) :
    inMetricLine (dCompleteMultipartite part) u v x ↔ (part x ≠ part u ∨ x = u ∨ x = v) := by
  unfold inMetricLine dCompleteMultipartite
  constructor
  · intro h
    by_cases hpx : part x ≠ part u
    · left; exact hpx
    · right
      have hpx' : part x = part u := Classical.not_not.mp hpx
      by_cases hxu : x = u
      · left; exact hxu
      · by_cases hxv : x = v
        · right; exact hxv
        · exfalso
          have hux : u ≠ x := fun h' => hxu h'.symm
          have hvx : v ≠ x := fun h' => hxv h'.symm
          have hpux : part u = part x := hpx'.symm
          have hpxv : part x = part v := by rw [hpx', hsame]
          have hpvx : part v = part x := hpxv.symm
          simp only [ite_eq_right hne, ite_eq_left hsame, ite_eq_right hux, ite_eq_right hxu,
            ite_eq_right hxv, ite_eq_right hvx, ite_eq_left hpux, ite_eq_left hpx',
            ite_eq_left hpxv, ite_eq_left hpvx] at h
          omega
  · intro h
    rcases h with hpx | rfl | rfl
    · left
      have hux : u ≠ x := fun h' => hpx (by rw [h'])
      have hxv : x ≠ v := fun h' => hpx (by rw [h', ← hsame])
      have hpux : part u ≠ part x := fun h' => hpx h'.symm
      have hpxv : part x ≠ part v := by rw [← hsame]; exact hpx
      simp only [ite_eq_right hux, ite_eq_right hpux, ite_eq_right hxv, ite_eq_right hpxv,
        ite_eq_right hne, ite_eq_left hsame]
    · left; simp [hne, hsame]
    · left; simp [hne, hsame]

/-- Universal theorem 5: If a complete r-partite graph has >= 3 nonempty parts and no part
    of size 2 (i.e., any two distinct vertices in the same part have a third vertex in that part),
    then it has NO universal metric line. -/
theorem completeMultipartite_no_universal_line {V : Type} {r : Nat} [DecidableEq V]
    (part : V → Fin r)
    (h3 : ∀ a b : Fin r, a ≠ b → ∃ x : V, part x ≠ a ∧ part x ≠ b)
    (hno2 : ∀ u v : V, u ≠ v → part u = part v → ∃ x : V, part x = part u ∧ x ≠ u ∧ x ≠ v)
    (u v : V) (hne : u ≠ v) :
    ∃ x : V, ¬ inMetricLine (dCompleteMultipartite part) u v x := by
  by_cases hsame : part u = part v
  · obtain ⟨x, hpx, hxu, hxv⟩ := hno2 u v hne hsame
    refine ⟨x, ?_⟩
    rw [completeMultipartite_intra_part_line part u v x hne hsame]
    intro h
    rcases h with h1 | h2 | h3'
    · exact h1 hpx
    · exact hxu h2
    · exact hxv h3'
  · obtain ⟨x, h1, h2⟩ := h3 (part u) (part v) hsame
    refine ⟨x, ?_⟩
    rw [completeMultipartite_inter_part_line part u v x hsame]
    intro h
    rcases h with ha | hb
    · exact h1 ha
    · exact h2 hb

#print axioms oddCycle_no_universal_line
#print axioms oddCycle_no_ordinary_line
#print axioms completeMultipartite_inter_part_line
#print axioms completeMultipartite_intra_part_line
#print axioms completeMultipartite_no_universal_line

end Erdos210ChenChvatalUniversal
