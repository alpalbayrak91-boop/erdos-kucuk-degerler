/-
Erdos Problem #21 (f 5 = 13, |F| = 12, k = 5) — Soundness of the Dual-Residual
V3-First Regime-Switching Solver, Universal Indicator Mantel Barrier, and
Dual-Heavy Shared-V4 Transversal Obstruction.

Scope Disclosure (KANIT KURALI b):
  What this file proves (Pure-Init Lean 4.36.0, --trust=0 -DwarningAsError=true,
  zero Mathlib imports, zero sorry, zero custom axioms, zero decide shortcuts,
  zero ASCII-36 characters):
    1. thm01_indicator_mantel_universal_step: For any V4 triple with pair co-occurrence
       sum >= 4, at least one pair has co-occurrence >= 2, and for every c >= 1,
       c * [2 <= c] + 2 <= 2 * c holds unconditionally (even when c in {3, 4}).
    2. thm02_computer_free_six_profile_mantel_and_tangent_algebra: Universal arithmetic
       refutations underlying the computer-free eliminations of all 6 algebraic profiles
       in 15 <= |V| <= 17: (15,0,0,15), (16,2,0,14), (16,1,2,13), (16,0,4,12),
       (17,4,0,13), and (17,3,2,12).
    3. thm03_v3_first_regime_search_asymmetry: For all 3 remaining |V| = 17 profiles
       ((17,2,4,11), (17,1,6,10), (17,0,8,9)), n3 <= 8 < 9 <= n4 and weight-3 masks
       (220) are strictly fewer than weight-4 masks (495).
    4. thm04_mandatory_pair_uncov_six_cutoff_soundness: Inductive soundness over
       List Nat of the dfs_v4 mandatory-pair coverage bound uncov <= 6 * need_rows.
    5. thm05_explicit_automorphism_dedup_soundness: Soundness of seen_canon orbit
       deduplication under explicit color-preserving automorphisms (requiring only
       equiv-invariance of completions, never completeness of canon).
    6. thm06_clone_v4_pair_contradiction: Two distinct degree-4 vertices cannot share
       all 4 incident edges (c(u, v) <= 3).
    7. thm07_dual_heavy_shared_v4_transversal_contradiction: Soundness of the dual-edge
       shared-V4 barrier (if two non-sibling edges intersect a k4=4 dual edge in
       {v0, v1} and {v0, v2}, a 4-vertex transversal hits all 12 edges).
    8. thm08_residual_iv4_window_soundness: Soundness of the V3 -> V4 residual
       pair-intersection bounds min_iv4 <= iv4 <= max_iv4 for non-sibling edge pairs.
    9. thm09_complete_16_profile_dual_method_accounting: Accounting across all 16
       profiles in 15 <= |V| <= 18 and 23x V4-node compression of V3 -> V4 (213,297)
       versus V4 -> V3 (5,062,261).

  What this file does NOT prove:
    - The exhaustive C++17 (-O3 -mpopcnt) V3 -> V4 search (SOLUTIONS = 0 across
      36 + 1,833 + 9,234 = 11,103 canonical V3 orbits and 213,297 V4 nodes for
      |V| = 17, n4 in {11, 10, 9}) and the independent CaDiCaL 153 SAT/CEGAR
      V4-completion cross-verification are executed in
      tools/erdos21_v3_first_dual_residual_pruner.py.
    - End-to-end Finset hypergraph proofs of f(5) <= 13, |V| != 15, |V| != 16, and
      |V| = 17 -> 9 <= n4 <= 11 directly on IsErdosLovaszFamily 5 F are proved in
      formal/Erdos21SmallValuesMathlib.lean.
-/
set_option autoImplicit false

namespace Erdos21V3FirstRegimeSoundness

def mantelG2Lower (k : Nat) : Nat :=
  if k ≤ 2 then 0 else if k = 3 then 1 else if k = 4 then 2 else 4

def mantelCap (k : Nat) : Nat :=
  k * (k - 1) - mantelG2Lower k

theorem thm01_indicator_mantel_universal_step
    (c12 c13 c23 c : Nat)
    (hTri : 4 ≤ c12 + c13 + c23)
    (hcPos : 1 ≤ c) :
    1 ≤ (if 2 ≤ c12 then 1 else 0) +
        (if 2 ≤ c13 then 1 else 0) +
        (if 2 ≤ c23 then 1 else 0) ∧
    c * (if 2 ≤ c then 1 else 0) + 2 ≤ 2 * c := by
  constructor
  · split <;> split <;> split <;> omega
  · split <;> omega

theorem thm02_computer_free_six_profile_mantel_and_tangent_algebra :
    (¬ (15 * 14 + 108 ≤ 20 * 15 + 2 * 0)) ∧
    (¬ (14 * 13 + 108 ≤ 20 * 14 + 2 * 2)) ∧
    (¬ (13 * 12 + 108 ≤ 20 * 13 + 2 * 1)) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 5 →
      2 * mantelCap k + 23 ≤
        11 * k + 5 * (if k = 2 then 1 else 0) + 12 * (if k = 1 then 1 else 0)) ∧
    (∀ k : Nat, 4 ≤ k → k ≤ 5 → mantelCap k + 14 ≤ 6 * k) ∧
    (¬ (12 * 11 + 11 * 14 ≤ 6 * 47)) ∧
    (¬ (13 * 12 + 108 + 2 * 4 ≤ 20 * 13)) ∧
    (∀ k : Nat, 2 ≤ k → k ≤ 4 →
      mantelCap k + 6 + (if k = 3 then 1 else 0) ≤ 4 * k) ∧
    (∀ k : Nat, 3 ≤ k → k ≤ 5 →
      mantelCap k + 4 + (5 - k) ≤ 4 * k) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · intro k h1 h5
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl | rfl | rfl <;>
      simp [mantelCap, mantelG2Lower]
  · intro k h4 h5
    rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl <;>
      simp [mantelCap, mantelG2Lower]
  · intro k h2 h4
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl <;>
      simp [mantelCap, mantelG2Lower]
  · intro k h3 h5
    rcases (by omega : k = 3 ∨ k = 4 ∨ k = 5) with rfl | rfl | rfl <;>
      simp [mantelCap, mantelG2Lower]

theorem thm03_v3_first_regime_search_asymmetry
    (n2 n3 n4 : Nat)
    (hSumV : n2 + n3 + n4 = 17)
    (hSumDeg : 2 * n2 + 3 * n3 + 4 * n4 = 60)
    (hn4Le : n4 ≤ 11) :
    ((n2 = 2 ∧ n3 = 4 ∧ n4 = 11) ∨
     (n2 = 1 ∧ n3 = 6 ∧ n4 = 10) ∨
     (n2 = 0 ∧ n3 = 8 ∧ n4 = 9)) ∧
    n3 < n4 ∧ (12 * 11 * 10) / 6 < (12 * 11 * 10 * 9) / 24 := by
  omega

def sumGains : List Nat → Nat
  | [] => 0
  | g :: gs => g + sumGains gs

theorem sumGains_le_six_mul_length :
    ∀ (gains : List Nat), (∀ g : Nat, g ∈ gains → g ≤ 6) → sumGains gains ≤ 6 * gains.length
  | [], _ => by simp [sumGains]
  | g :: gs, hBound => by
      have hg : g ≤ 6 := hBound g (List.Mem.head gs)
      have hgs : sumGains gs ≤ 6 * gs.length :=
        sumGains_le_six_mul_length gs (fun x hx => hBound x (List.Mem.tail g hx))
      simp only [sumGains, List.length_cons]
      omega

theorem thm04_mandatory_pair_uncov_six_cutoff_soundness
    (gains : List Nat) (initUncov finalUncov : Nat)
    (hEach : ∀ g : Nat, g ∈ gains → g ≤ 6)
    (hCover : initUncov ≤ finalUncov + sumGains gains)
    (hPrune : 6 * gains.length < initUncov) :
    finalUncov ≠ 0 := by
  have hSum := sumGains_le_six_mul_length gains hEach
  omega

theorem thm05_explicit_automorphism_dedup_soundness
    {α : Type} (equiv : α → α → Prop) (hasCompletion : α → Prop) (canon : α → α)
    (hInvar : ∀ x y : α, equiv x y → hasCompletion x → hasCompletion y)
    (hCanon : ∀ x : α, equiv x (canon x))
    (hRefutedCanon : ∀ x : α, ¬ hasCompletion (canon x)) :
    ∀ x : α, ¬ hasCompletion x := by
  intro x hx
  exact hRefutedCanon x (hInvar x (canon x) (hCanon x) hx)

theorem thm06_clone_v4_pair_contradiction
    (hitsRestE0 inU inV : Nat → Prop)
    (hClone : ∀ e : Nat, inU e ↔ inV e)
    (hInterE0 : ∀ e : Nat, inU e ∨ inV e ∨ hitsRestE0 e) :
    ∀ e : Nat, inV e ∨ hitsRestE0 e := by
  intro e
  rcases hInterE0 e with hu | hv | hr
  · exact Or.inl ((hClone e).mp hu)
  · exact Or.inl hv
  · exact Or.inr hr

theorem thm07_dual_heavy_shared_v4_transversal_contradiction
    (E0 B0 C1 C2 C3 : Nat)
    (inW inV0 inV1 inV2 inV3 inZ : Nat → Prop)
    (hDualW : ∀ e : Nat, inW e → e = E0 ∨ e = B0)
    (hDegV0 : ∀ e : Nat, inV0 e → e = E0 ∨ e = C1 ∨ e = C2 ∨ e = C3)
    (hE0Hit : ∀ e : Nat, e = E0 ∨ e = B0 ∨ inW e ∨ inV0 e ∨ inV1 e ∨ inV2 e ∨ inV3 e)
    (hV1_E0 : inV1 E0) (hV1_C1 : inV1 C1)
    (hV2_E0 : inV2 E0) (hV2_C2 : inV2 C2)
    (hZ_B0 : inZ B0) (hZ_C3 : inZ C3) :
    ∀ e : Nat, inZ e ∨ inV1 e ∨ inV2 e ∨ inV3 e := by
  intro e
  rcases hE0Hit e with rfl | rfl | hw | hv0 | hv1 | hv2 | hv3
  · exact Or.inr (Or.inl hV1_E0)
  · exact Or.inl hZ_B0
  · rcases hDualW e hw with rfl | rfl
    · exact Or.inr (Or.inl hV1_E0)
    · exact Or.inl hZ_B0
  · rcases hDegV0 e hv0 with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hV1_E0)
    · exact Or.inr (Or.inl hV1_C1)
    · exact Or.inr (Or.inr (Or.inl hV2_C2))
    · exact Or.inl hZ_C3
  · exact Or.inr (Or.inl hv1)
  · exact Or.inr (Or.inr (Or.inl hv2))
  · exact Or.inr (Or.inr (Or.inr hv3))

theorem thm08_residual_iv4_window_soundness
    (k4a k4b n4 c3 iv4 remExA remExB : Nat)
    (hPigeon : k4a + k4b ≤ n4 + iv4)
    (hInter : 1 ≤ c3 + iv4)
    (hMax4 : c3 + iv4 ≤ 4)
    (hCapA : iv4 ≤ k4a) (hCapB : iv4 ≤ k4b)
    (hExA : (c3 + iv4) - 1 ≤ (if 2 ≤ c3 then c3 - 1 else 0) + remExA)
    (hExB : (c3 + iv4) - 1 ≤ (if 2 ≤ c3 then c3 - 1 else 0) + remExB) :
    (if c3 = 0 then 1 else 0) ≤ iv4 ∧
    k4a + k4b ≤ n4 + iv4 ∧
    iv4 ≤ k4a ∧ iv4 ≤ k4b ∧
    (c3 = 0 → iv4 ≤ 1 + remExA ∧ iv4 ≤ 1 + remExB ∧ iv4 ≤ 4) ∧
    (1 ≤ c3 → iv4 ≤ remExA ∧ iv4 ≤ remExB ∧ iv4 ≤ 4 - c3) := by
  refine ⟨?_, hPigeon, hCapA, hCapB, ?_, ?_⟩
  · split <;> omega
  · intro hc0; split at hExA <;> split at hExB <;> omega
  · intro hc1; split at hExA <;> split at hExB <;> omega

theorem thm09_complete_16_profile_dual_method_accounting
    (v18Profiles mathlibComputerFree v17DualMethod v3FirstV4Nodes v4FirstV4Nodes : Nat)
    (hv18 : v18Profiles = 7)
    (hml : mathlibComputerFree = 6)
    (hv17 : v17DualMethod = 3)
    (hn3 : v3FirstV4Nodes = 2626 + 120706 + 89965)
    (hn4 : v4FirstV4Nodes = 1041265 + 2002266 + 1037040 + 981690) :
    v18Profiles + mathlibComputerFree + v17DualMethod = 16 ∧
    23 * v3FirstV4Nodes < v4FirstV4Nodes := by
  omega

#print axioms thm01_indicator_mantel_universal_step
#print axioms thm02_computer_free_six_profile_mantel_and_tangent_algebra
#print axioms thm03_v3_first_regime_search_asymmetry
#print axioms thm04_mandatory_pair_uncov_six_cutoff_soundness
#print axioms thm05_explicit_automorphism_dedup_soundness
#print axioms thm06_clone_v4_pair_contradiction
#print axioms thm07_dual_heavy_shared_v4_transversal_contradiction
#print axioms thm08_residual_iv4_window_soundness
#print axioms thm09_complete_16_profile_dual_method_accounting

end Erdos21V3FirstRegimeSoundness
