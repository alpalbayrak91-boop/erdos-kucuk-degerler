set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.MetricDimDichotomy

/-- Sedlar-Skrekovski (2021) Theorem 11 formula for unicyclic metric dimension:
    dim(G) = L_G + max(0, 2 - b_G) + delta. -/
def unicyclicDim (L_G b_G delta : Nat) : Nat :=
  L_G + (2 - b_G) + delta

/-- Universal Single-Chord Upper Bound: dim(T + e) <= dim(T) + 1.
    Derived from the three structural invariants of G = T + e:
    (1) L_G <= L_T (adding one chord destroys at most 2 threads and creates no new off-cycle threads);
    (2) b_G = 0 implies L_G = 0, and if L_T = 1 (T = P_n) then delta = 0;
    (3) b_G = 1 and L_G = L_T implies delta = 0 (at most one cycle vertex off v_0 has a thread, so G is ABC-negative). -/
theorem unicyclic_single_chord_upper_bound (L_T L_G b_G delta : Nat)
    (hLT : L_T >= 1)
    (hDelta : delta <= 1)
    (hLe : L_G <= L_T)
    (hb0_L : b_G = 0 -> L_G = 0)
    (hb0_path : b_G = 0 -> L_T = 1 -> delta = 0)
    (hb1_tight : b_G = 1 -> L_G = L_T -> delta = 0) :
    unicyclicDim L_G b_G delta <= L_T + 1 := by
  unfold unicyclicDim
  by_cases hb0 : b_G = 0
  · have hLG0 := hb0_L hb0
    by_cases h1 : L_T = 1
    · have hd0 := hb0_path hb0 h1
      omega
    · omega
  · by_cases hb1 : b_G = 1
    · by_cases heq : L_G = L_T
      · have hd0 := hb1_tight hb1 heq
        omega
      · omega
    · omega

/-- Universal Single-Chord Lower Bound: dim(T) <= dim(T + e) + 2.
    Adding one chord e = (u, v) destroys at most 2 threads of T, so L_T <= L_G + 2. -/
theorem unicyclic_single_chord_lower_bound (L_T L_G b_G delta : Nat)
    (hDrop : L_T <= L_G + 2) :
    L_T <= unicyclicDim L_G b_G delta + 2 := by
  unfold unicyclicDim
  omega

/-- Metric resolving predicate on Fin n. -/
def MetricResolving {n : Nat} (dist : Fin n -> Fin n -> Nat) (S : List (Fin n)) : Prop :=
  forall u v : Fin n, u ≠ v -> exists s, s ∈ S ∧ dist s u ≠ dist s v

/-- A twin triple {a, b, c} (all three pairwise equidistant from every outside vertex)
    forces at least two of {a, b, c} to belong to any resolving set S. -/
theorem twin_triple_misses_at_most_one {n : Nat} (dist : Fin n -> Fin n -> Nat)
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htwin_ab : forall w : Fin n, w ≠ a -> w ≠ b -> dist w a = dist w b)
    (htwin_ac : forall w : Fin n, w ≠ a -> w ≠ c -> dist w a = dist w c)
    (htwin_bc : forall w : Fin n, w ≠ b -> w ≠ c -> dist w b = dist w c)
    (S : List (Fin n)) (hres : MetricResolving dist S) :
    (a ∈ S ∧ b ∈ S) ∨ (a ∈ S ∧ c ∈ S) ∨ (b ∈ S ∧ c ∈ S) := by
  have h_ab : a ∈ S ∨ b ∈ S := by
    rcases hres a b hab with ⟨s, hs, hneq⟩
    by_cases hsa : s = a
    · left; simpa [hsa] using hs
    · by_cases hsb : s = b
      · right; simpa [hsb] using hs
      · exact False.elim (hneq (htwin_ab s hsa hsb))
  have h_ac : a ∈ S ∨ c ∈ S := by
    rcases hres a c hac with ⟨s, hs, hneq⟩
    by_cases hsa : s = a
    · left; simpa [hsa] using hs
    · by_cases hsc : s = c
      · right; simpa [hsc] using hs
      · exact False.elim (hneq (htwin_ac s hsa hsc))
  have h_bc : b ∈ S ∨ c ∈ S := by
    rcases hres b c hbc with ⟨s, hs, hneq⟩
    by_cases hsb : s = b
    · left; simpa [hsb] using hs
    · by_cases hsc : s = c
      · right; simpa [hsc] using hs
      · exact False.elim (hneq (htwin_bc s hsb hsc))
  rcases h_ab with ha | hb
  · rcases h_ac with _ | hc
    · rcases h_bc with hb | hc
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
    · exact Or.inr (Or.inl ⟨ha, hc⟩)
  · rcases h_ac with ha | hc
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inr ⟨hb, hc⟩)

/-- Concrete Sharpness Witness for dim(T + e) = dim(T) - 2 at n = 9:
    T = DS_sub(3, 3) with edges (0,1),(0,2),(0,3),(0,4),(1,5),(5,6),(5,7),(5,8),
    G = T + (2, 6). Here dim(T) = 4 and S = [3, 7] resolves G so dim(G) <= 2. -/
def g9Dist : Fin 9 -> Fin 9 -> Nat
  | 3, 0 => 1 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 2 | 3, 5 => 3 | 3, 6 => 3 | 3, 7 => 4 | 3, 8 => 4
  | 7, 0 => 3 | 7, 1 => 2 | 7, 2 => 3 | 7, 3 => 4 | 7, 4 => 4 | 7, 5 => 1 | 7, 6 => 2 | 7, 7 => 0 | 7, 8 => 2
  | _, _ => 0

theorem g9_resolved_by_pair_3_7 : MetricResolving g9Dist [3, 7] := by
  intro u v huv
  have hcheck : ∀ i j : Fin 9, i ≠ j -> (g9Dist 3 i ≠ g9Dist 3 j ∨ g9Dist 7 i ≠ g9Dist 7 j) := by
    decide
  rcases hcheck u v huv with h3 | h7
  · exact ⟨3, by simp, h3⟩
  · exact ⟨7, by simp, h7⟩

#print axioms unicyclic_single_chord_upper_bound
#print axioms unicyclic_single_chord_lower_bound
#print axioms twin_triple_misses_at_most_one
#print axioms g9_resolved_by_pair_3_7

end AlpLab.MetricDimDichotomy
