set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.MetricDimBraess

def MetricResolving {n : Nat} (dist : Fin n -> Fin n -> Nat) (S : List (Fin n)) : Prop :=
  forall u v : Fin n, u ≠ v -> exists s, s ∈ S ∧ dist s u ≠ dist s v

theorem twin_pair_requires_member {n : Nat} (dist : Fin n -> Fin n -> Nat)
    (u v : Fin n) (huv : u ≠ v)
    (htwin : forall w : Fin n, w ≠ u -> w ≠ v -> dist w u = dist w v)
    (S : List (Fin n)) (hres : MetricResolving dist S) :
    u ∈ S ∨ v ∈ S := by
  rcases hres u v huv with ⟨s, hs, hneq⟩
  by_cases hsu : s = u
  · left; simpa [hsu] using hs
  · by_cases hsv : s = v
    · right; simpa [hsv] using hs
    · exfalso
      exact hneq (htwin s hsu hsv)

theorem singleton_not_resolving_of_pair {n : Nat} (dist : Fin n -> Fin n -> Nat)
    (a b : Fin n -> Fin n)
    (hf : forall s : Fin n, a s ≠ b s ∧ dist s (a s) = dist s (b s))
    (s : Fin n) : ¬ MetricResolving dist [s] := by
  intro hres
  rcases hres (a s) (b s) (hf s).1 with ⟨t, ht, hneq⟩
  simp only [List.mem_singleton] at ht
  subst ht
  exact hneq (hf t).2

-- Path P_n distance: |i - j|
def pathDist (n : Nat) (s u : Fin n) : Nat :=
  if s.val <= u.val then u.val - s.val else s.val - u.val

theorem path_singleton_zero_resolving (n : Nat) (hn : n >= 1) :
    MetricResolving (pathDist n) [⟨0, hn⟩] := by
  intro u v huv
  refine ⟨⟨0, hn⟩, by simp, ?_⟩
  simp only [pathDist, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  intro heq
  apply huv
  exact Fin.ext heq

-- Cycle C_n distance: min(|u - s|, n - |u - s|)
def cycleDist (n : Nat) (s u : Fin n) : Nat :=
  let d := if s.val <= u.val then u.val - s.val else s.val - u.val
  min d (n - d)

-- For every cycle C_n (n >= 3), no singleton is resolving
theorem cycle_no_singleton_resolving (n : Nat) (hn : n >= 3) (s : Fin n) :
    ¬ MetricResolving (cycleDist n) [s] := by
  intro hres
  let u : Fin n := ⟨(s.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let v : Fin n := ⟨(s.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hs : s.val < n := s.isLt
  have huv : u ≠ v := by
    intro heq
    have hv : (s.val + 1) % n = (s.val + (n - 1)) % n := by
      simpa [u, v] using congrArg Fin.val heq
    by_cases h0 : s.val = 0
    · simp [h0, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv
      omega
    · by_cases hlast : s.val = n - 1
      · have h1 : s.val + 1 = n := by omega
        have h2 : s.val + (n - 1) = n + (n - 2) := by omega
        rw [h1, h2, Nat.mod_self, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n - 2 < n)] at hv
        omega
      · rw [Nat.mod_eq_of_lt (by omega : s.val + 1 < n)] at hv
        have h2 : s.val + (n - 1) = n + (s.val - 1) := by omega
        rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : s.val - 1 < n)] at hv
        omega
  rcases hres u v huv with ⟨t, ht, hneq⟩
  simp only [List.mem_singleton] at ht
  subst ht
  apply hneq
  simp only [cycleDist, u, v]
  by_cases h0 : t.val = 0
  · simp only [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    omega
  · by_cases hlast : t.val = n - 1
    · have h1 : t.val + 1 = n := by omega
      have h2 : t.val + (n - 1) = n + (n - 2) := by omega
      rw [h1, h2, Nat.mod_self, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n - 2 < n)]
      split <;> split <;> omega
    · have h1 : t.val + 1 < n := by omega
      have h2 : t.val + (n - 1) = n + (t.val - 1) := by omega
      rw [Nat.mod_eq_of_lt h1, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : t.val - 1 < n)]
      split <;> split <;> omega

-- Concrete P_3 -> K_3 Metric-Dimension Braess Witness
def k3Dist : Fin 3 -> Fin 3 -> Nat
  | i, j => if i = j then 0 else 1

theorem p3_dim_le_1 : MetricResolving (pathDist 3) [0] := by
  exact path_singleton_zero_resolving 3 (by omega)

theorem k3_no_singleton (s : Fin 3) : ¬ MetricResolving k3Dist [s] := by
  intro hres
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hs_lt : s.val < 3 := s.isLt
  rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2) with h | h | h
  · have hs : s = 0 := Fin.ext h; subst hs
    rcases hres 1 2 h12 with ⟨t, ht, hneq⟩
    simp only [List.mem_singleton] at ht; subst ht; exact hneq (by decide)
  · have hs : s = 1 := Fin.ext h; subst hs
    rcases hres 0 2 h02 with ⟨t, ht, hneq⟩
    simp only [List.mem_singleton] at ht; subst ht; exact hneq (by decide)
  · have hs : s = 2 := Fin.ext h; subst hs
    rcases hres 0 1 h01 with ⟨t, ht, hneq⟩
    simp only [List.mem_singleton] at ht; subst ht; exact hneq (by decide)

-- Concrete P_4 -> C_4 Metric-Dimension Braess Witness
def c4Dist : Fin 4 -> Fin 4 -> Nat
  | i, j => cycleDist 4 i j

theorem p4_dim_le_1 : MetricResolving (pathDist 4) [0] := by
  exact path_singleton_zero_resolving 4 (by omega)

theorem c4_no_singleton (s : Fin 4) : ¬ MetricResolving c4Dist [s] := by
  exact cycle_no_singleton_resolving 4 (by omega) s

#print axioms twin_pair_requires_member
#print axioms singleton_not_resolving_of_pair
#print axioms path_singleton_zero_resolving
#print axioms cycle_no_singleton_resolving
#print axioms p3_dim_le_1
#print axioms k3_no_singleton
#print axioms c4_no_singleton

end AlpLab.MetricDimBraess
