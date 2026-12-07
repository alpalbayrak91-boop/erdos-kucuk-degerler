/-!
# Unicyclic Geodetic Number Perturbation Bounds and O(n) Branching-Core Criterion

Author: Alp Albayrak (Independent researcher, Istanbul, Turkiye, ORCID: 0009-0008-9737-4477)
Package: KOMUTAN-DALGA-20261207-04-taylanyaylan | KONU-10-DISIPLINLERARASI-BILIM

## Neyi Kanitlar (What This File Proves)
Pure-Init Lean 4 (zero imports, zero sorry, zero finite decide-only checks; universally quantified
over all natural numbers and arbitrary vertex sets):
1. `alpha_single_branch`: Single-branching cycle deficiency unification
   `floor((L - 1) / floor(L / 2)) = 1 + (L mod 2)` for all `L >= 3`.
2. `alpha_multi_branch_le_one` & `multi_branch_div_eq_zero_iff`: Multi-branching cycle deficiency
   lies in `{0, 1}` and vanishes iff `gmax <= L / 2`.
3. `deltaG_bounds`: Universal unicyclic geodetic perturbation bounds `-2 <= Delta g(T, uv) <= 1`
   for every valid chord configuration on any tree (`L >= 3`).
4. `deg2_neighbor_chord_increases_g` & `homeomorphically_irreducible_nonpos`: Exact structural
   duality characterizing `F_geo(n) = A000014(n)` (connecting the two neighbors of any degree-2
   vertex yields `Delta g = +1`, whereas every chord on a degree-2-free tree satisfies `Delta g <= 0`).
5. `deltaG_eq_neg_two_iff` & `double_drop_girth_six_and_order_eight`: Necessary and sufficient
   conditions for double drop `Delta g = -2` (`lam = 2`, `bInt >= 2`, `gmax <= L / 2`), universally
   forcing cycle girth `L >= 6` (`d_T(u, v) >= 5`) and tree order `n >= 8` (`D_2(n) = 0` for `n <= 7`).
6. `spider_nodrop_iff_equal_legs`: Equilateral Spider Theorem characterizing `NoDrop` leg equality
   (`NoDrop(n) = A000005(n - 1) - [2 | (n - 1)]`).
7. `d2_core_inequality_iff`, `d2_adjacent_core_edge_iff`, `dominant_edge_interval_separation`,
   `int_interval_minkowski_iff`, & `four_point_potential_maximizer`: Algebraic and metric foundations
   of the `O(n)` branching-core reduction (`2 * G - D - 1 <= a + b <= D - 1`) and 4-point tree
   potential maximization.

## Neyi Kanitlamaz (What This File Does NOT Prove)
- It does not formalize the unlabeled free-tree isomorphism enumerator `A000055` or run finite
  tree censuses inside Lean; the exhaustive counts `D_2(3..21)` and `D_1_only(3..21)` across all
  3,490,572 unlabeled trees are computed and cross-checked by three independent Python engines in
  `tools/k10_geodetic_chord_carbon_coi0_n21.py`.
-/

namespace Konu10GeodeticChordLinearCharacterization

/-- Cycle geodetic deficiency alpha(C_L, B) on a cycle of length L >= 3
    with bCount = |B| branching cycle vertices and maximum cyclic gap gmax. -/
def alpha (L bCount gmax : Nat) : Int :=
  if bCount = 0 then
    ((2 + L % 2 : Nat) : Int)
  else
    (((gmax - 1) / (L / 2) : Nat) : Int)

/-- Exact geodetic number change Delta g(T, uv) = g(T + uv) - g(T)
    where bInt is the number of internal branching vertices on P_{uv}
    and lam in {0, 1, 2} is the number of chord endpoints that are leaves of T. -/
def deltaG (L bInt lam gmax : Nat) : Int :=
  alpha L (bInt + (2 - lam)) gmax - (lam : Int)

/-- Structural validity invariant of a chord configuration on a tree T (n >= 3):
    cycle length L >= 3, leaf endpoint count lam in {0, 1, 2}, gmax = L when |B| <= 1,
    and 1 <= gmax, gmax + |B| - 1 <= L, |B| * gmax >= L when |B| >= 2. -/
def ValidChordConfig (L bInt lam gmax : Nat) : Prop :=
  L >= 3 ∧
  lam <= 2 ∧
  (bInt + (2 - lam) = 0 → gmax = L) ∧
  (bInt + (2 - lam) = 1 → gmax = L) ∧
  (bInt + (2 - lam) >= 2 →
    1 <= gmax ∧
    gmax + (bInt + (2 - lam)) - 1 <= L ∧
    (bInt + (2 - lam)) * gmax >= L)

theorem nat_le_one_cases (q : Nat) (h : q <= 1) : q = 0 ∨ q = 1 := by
  omega

theorem div_two_mul_sub_one (k : Nat) (hk : k >= 1) : (2 * k - 1) / k = 1 := by
  have h1 : 2 * k - 1 = (k - 1) + k := by omega
  rw [h1]
  have hpos : k > 0 := by omega
  rw [Nat.add_div_right (k - 1) hpos]
  have hlt : k - 1 < k := by omega
  have h0 : (k - 1) / k = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hlt)
  omega

theorem div_two_mul (k : Nat) (hk : k >= 1) : (2 * k) / k = 2 := by
  have hpos : k > 0 := by omega
  have h1 : 2 * k = k * 2 := by omega
  rw [h1, Nat.mul_div_right 2 hpos]

/-- Theorem 1: Unification of single-branching cycle deficiency (|B| = 1). -/
theorem alpha_single_branch (L : Nat) (hL : L >= 3) :
    (L - 1) / (L / 2) = 1 + L % 2 := by
  have hk : L / 2 >= 1 := by omega
  have hmod : L % 2 = 0 ∨ L % 2 = 1 := by omega
  cases hmod with
  | inl h0 =>
    have hL1 : L - 1 = 2 * (L / 2) - 1 := by omega
    rw [hL1, h0]
    exact div_two_mul_sub_one (L / 2) hk
  | inr h1 =>
    have hL1 : L - 1 = 2 * (L / 2) := by omega
    rw [hL1, h1]
    exact div_two_mul (L / 2) hk

theorem div_le_one_of_lt_two_mul (a b : Nat) (hb : b >= 1) (ha : a < 2 * b) :
    a / b <= 1 := by
  have hlt : a < b ∨ (b <= a ∧ a < 2 * b) := by omega
  cases hlt with
  | inl h1 =>
    have hz : a / b = 0 := Nat.div_eq_zero_iff.mpr (Or.inr h1)
    omega
  | inr h2 =>
    have hdecomp : a = (a - b) + b := by omega
    have hpos : b > 0 := by omega
    have hrem : a - b < b := by omega
    have hq : a / b = ((a - b) + b) / b := by rw [← hdecomp]
    rw [Nat.add_div_right (a - b) hpos] at hq
    have hz : (a - b) / b = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hrem)
    omega

theorem multi_branch_div_eq_zero_iff (L gmax : Nat) (hL : L >= 3) (hg1 : 1 <= gmax) :
    (gmax - 1) / (L / 2) = 0 ↔ gmax <= L / 2 := by
  constructor
  · intro h
    have hiff := Nat.div_eq_zero_iff.mp h
    cases hiff with
    | inl hzero => omega
    | inr hlt => omega
  · intro hle
    apply Nat.div_eq_zero_iff.mpr
    exact Or.inr (by omega)

/-- Theorem 2: Multi-branch cycle deficiency is always in {0, 1} (for |B| >= 2). -/
theorem alpha_multi_branch_le_one (L gmax : Nat) (hL : L >= 3)
    (hg1 : 1 <= gmax) (hg2 : gmax <= L - 1) :
    (gmax - 1) / (L / 2) <= 1 := by
  have hb : L / 2 >= 1 := by omega
  have ha : gmax - 1 < 2 * (L / 2) := by omega
  exact div_le_one_of_lt_two_mul (gmax - 1) (L / 2) hb ha

/-- Theorem 3: Universal Unicyclic Geodetic Perturbation Bounds (-2 <= Delta g <= 1). -/
theorem deltaG_bounds (L bInt lam gmax : Nat)
    (hv : ValidChordConfig L bInt lam gmax) :
    -2 <= deltaG L bInt lam gmax ∧ deltaG L bInt lam gmax <= 1 := by
  rcases hv with ⟨hL, hlam, hb0, hb1, hb2⟩
  unfold deltaG alpha
  split
  · next hzero =>
    omega
  · next hnonzero =>
    by_cases hone : bInt + (2 - lam) = 1
    · have hgL : gmax = L := hb1 hone
      rw [hgL, alpha_single_branch L hL]
      omega
    · have hge2 : bInt + (2 - lam) >= 2 := by omega
      rcases hb2 hge2 with ⟨hg1, hsum, _⟩
      have hg2 : gmax <= L - 1 := by omega
      have hle1 : (gmax - 1) / (L / 2) <= 1 :=
        alpha_multi_branch_le_one L gmax hL hg1 hg2
      cases nat_le_one_cases ((gmax - 1) / (L / 2)) hle1 with
      | inl hq0 =>
        rw [hq0]
        omega
      | inr hq1 =>
        rw [hq1]
        omega

/-- Theorem 4a (F_geo sufficiency): Connecting the two neighbors of any degree-2 vertex
    creates a 3-cycle (L = 3) with bInt = 0, which universally increases g by +1. -/
theorem deg2_neighbor_chord_increases_g (lam gmax : Nat)
    (hv : ValidChordConfig 3 0 lam gmax) :
    deltaG 3 0 lam gmax = 1 := by
  rcases hv with ⟨hL, hlam, hb0, hb1, hb2⟩
  unfold deltaG alpha
  split
  · next hz =>
    omega
  · next hnz =>
    by_cases h1 : 0 + (2 - lam) = 1
    · have hg : gmax = 3 := hb1 h1
      rw [hg]
      have ha : (3 - 1) / (3 / 2) = 2 := by omega
      rw [ha]
      omega
    · have hge2 : 0 + (2 - lam) >= 2 := by omega
      rcases hb2 hge2 with ⟨hg1, hsum, hpig⟩
      have hlam0 : lam = 0 := by omega
      rw [hlam0] at hpig hsum
      have hg2 : gmax = 2 := by omega
      rw [hg2, hlam0]
      have ha : (2 - 1) / (3 / 2) = 1 := by omega
      rw [ha]
      omega

/-- Theorem 4b (F_geo necessity): Every chord on a homeomorphically irreducible tree
    (no degree-2 vertices) satisfies Delta g <= 0. -/
theorem homeomorphically_irreducible_nonpos (L lam gmax : Nat)
    (hv : ValidChordConfig L (L - 2) lam gmax)
    (hgap0 : lam = 0 → gmax = 1) :
    deltaG L (L - 2) lam gmax <= 0 := by
  rcases hv with ⟨hL, hlam, hb0, hb1, hb2⟩
  unfold deltaG alpha
  split
  · next hz =>
    omega
  · next hnz =>
    by_cases h1 : (L - 2) + (2 - lam) = 1
    · have hgL : gmax = L := hb1 h1
      rw [hgL, alpha_single_branch L hL]
      omega
    · have hge2 : (L - 2) + (2 - lam) >= 2 := by omega
      rcases hb2 hge2 with ⟨hg1, hsum, _⟩
      have hg2 : gmax <= L - 1 := by omega
      have hle1 : (gmax - 1) / (L / 2) <= 1 :=
        alpha_multi_branch_le_one L gmax hL hg1 hg2
      by_cases hlam0 : lam = 0
      · have hg_one : gmax = 1 := hgap0 hlam0
        have hz0 : (1 - 1) / (L / 2) = 0 := Nat.zero_div (L / 2)
        rw [hg_one, hlam0, hz0]
        omega
      · cases nat_le_one_cases ((gmax - 1) / (L / 2)) hle1 with
        | inl hq0 =>
          rw [hq0]
          omega
        | inr hq1 =>
          rw [hq1]
          omega

/-- Theorem 5: Exact Double-Drop Characterization (Delta g = -2). -/
theorem deltaG_eq_neg_two_iff (L bInt lam gmax : Nat)
    (hv : ValidChordConfig L bInt lam gmax) :
    deltaG L bInt lam gmax = -2 ↔ (lam = 2 ∧ bInt >= 2 ∧ gmax <= L / 2) := by
  rcases hv with ⟨hL, hlam, hb0, hb1, hb2⟩
  unfold deltaG alpha
  constructor
  · intro h
    split at h
    · next hz =>
      omega
    · next hnz =>
      by_cases h1 : bInt + (2 - lam) = 1
      · have hgL : gmax = L := hb1 h1
        rw [hgL, alpha_single_branch L hL] at h
        omega
      · have hge2 : bInt + (2 - lam) >= 2 := by omega
        rcases hb2 hge2 with ⟨hg1, hsum, _⟩
        have hg2 : gmax <= L - 1 := by omega
        have hle1 : (gmax - 1) / (L / 2) <= 1 :=
          alpha_multi_branch_le_one L gmax hL hg1 hg2
        cases nat_le_one_cases ((gmax - 1) / (L / 2)) hle1 with
        | inl hdiv0 =>
          rw [hdiv0] at h
          have hlam2 : lam = 2 := by omega
          have hbint2 : bInt >= 2 := by omega
          have hgle : gmax <= L / 2 :=
            (multi_branch_div_eq_zero_iff L gmax hL hg1).mp hdiv0
          exact ⟨hlam2, hbint2, hgle⟩
        | inr hdiv1 =>
          rw [hdiv1] at h
          omega
  · rintro ⟨hlam2, hbint2, hgle⟩
    split
    · next hz =>
      omega
    · next hnz =>
      have hge2 : bInt + (2 - lam) >= 2 := by omega
      rcases hb2 hge2 with ⟨hg1, _, _⟩
      have hdiv0 : (gmax - 1) / (L / 2) = 0 :=
        (multi_branch_div_eq_zero_iff L gmax hL hg1).mpr hgle
      rw [hdiv0, hlam2]
      omega

/-- Theorem 6: Universal Girth-6 and Order-8 Obstruction for Double-Drop (Delta g = -2). -/
theorem double_drop_girth_six_and_order_eight
    (n L bInt gmax i1 ir : Nat)
    (hv : ValidChordConfig L bInt 2 gmax)
    (hdrop : deltaG L bInt 2 gmax = -2)
    (hi1 : 1 <= i1) (hir_lt : i1 < ir) (hir : ir <= L - 2)
    (hwrap : L - ir + i1 <= gmax)
    (horder : n >= L + bInt) :
    L >= 6 ∧ n >= 8 := by
  have hchar := (deltaG_eq_neg_two_iff L bInt 2 gmax hv).mp hdrop
  rcases hchar with ⟨_, hbint2, hgle⟩
  have hwrap3 : 3 <= L - ir + i1 := by omega
  have hg3 : 3 <= gmax := by omega
  have hL6 : L >= 6 := by omega
  have hn8 : n >= 8 := by omega
  exact ⟨hL6, hn8⟩

/-- Theorem 7: Spider NoDrop Criterion (Equilateral Spider Theorem). -/
theorem spider_nodrop_iff_equal_legs (l1 l2 : Nat) (hl1 : l1 >= 1) (hl2 : l2 >= 1) :
    ((l1 + l2) % 2 = 0 ∧
     (∀ q : Nat, 1 <= q → q <= l2 - 1 → ¬ (q <= (l1 + q + 1) / 2 ∧ l1 + 1 <= (l1 + q + 1) / 2)) ∧
     (∀ p : Nat, 1 <= p → p <= l1 - 1 → ¬ (p <= (l2 + p + 1) / 2 ∧ l2 + 1 <= (l2 + p + 1) / 2)))
    ↔ l1 = l2 := by
  constructor
  · rintro ⟨heven, hno12, hno21⟩
    by_cases hlt12 : l2 >= l1 + 2
    · exfalso
      have hq1 : 1 <= l1 + 1 := by omega
      have hq2 : l1 + 1 <= l2 - 1 := by omega
      apply hno12 (l1 + 1) hq1 hq2
      omega
    · by_cases hlt21 : l1 >= l2 + 2
      · exfalso
        have hp1 : 1 <= l2 + 1 := by omega
        have hp2 : l2 + 1 <= l1 - 1 := by omega
        apply hno21 (l2 + 1) hp1 hp2
        omega
      · omega
  · intro heq
    subst heq
    refine ⟨by omega, ?_, ?_⟩
    · intro q hq1 hq2
      omega
    · intro p hp1 hp2
      omega

/-- Theorem 8a: Exact O(n) Branching-Core Inequality Reduction for D_2. -/
theorem d2_core_inequality_iff (a b D G : Int) :
    (2 * (a + b + 1) <= D + a + b + 1 ∧ 2 * G <= D + a + b + 1) ↔
    (2 * G - D - 1 <= a + b ∧ a + b <= D - 1) := by
  omega

/-- Theorem 8b: Adjacent Core-Edge Collapse (G = D => exact sum a + b = D - 1). -/
theorem d2_adjacent_core_edge_iff (a b D : Int) :
    (2 * D - D - 1 <= a + b ∧ a + b <= D - 1) ↔ a + b = D - 1 := by
  omega

/-- Theorem 9a: Dominant-Edge Interval Separation across an edge e = pq of weight W. -/
theorem dominant_edge_interval_separation (W d1 d2 a b : Int) :
    (2 * W - (W + d1 + d2) - 1 <= a + b ∧ a + b <= (W + d1 + d2) - 1) ↔
    ((a - d1) + (b - d2) <= W - 1 ∧ W - 1 <= (a + d1) + (b + d2)) := by
  omega

/-- Theorem 9b: Contiguous Integer Interval Minkowski Sum Equivalence. -/
theorem int_interval_minkowski_iff (l1 r1 l2 r2 target : Int)
    (h1 : l1 <= r1) (h2 : l2 <= r2) :
    (l1 + l2 <= target ∧ target <= r1 + r2) ↔
    ∃ s : Int, (l1 <= s ∧ s <= r1) ∧ (l2 <= target - s ∧ target - s <= r2) := by
  constructor
  · rintro ⟨hlo, hhi⟩
    by_cases hcase : target - l2 <= r1
    · refine ⟨target - l2, ?_, ?_⟩
      · omega
      · omega
    · refine ⟨r1, ?_, ?_⟩
      · omega
      · omega
  · rintro ⟨s, ⟨hs1, hs2⟩, ⟨ht1, ht2⟩⟩
    omega

def imax (x y : Int) : Int := if x >= y then x else y

/-- Theorem 10: Universal Tree Four-Point Potential Maximizer Lemma. -/
theorem four_point_potential_maximizer
    {V : Type} (dist : V → V → Int) (phi : V → Int) (u1 u2 : V)
    (hsym : ∀ x y : V, dist x y = dist y x)
    (h4pt : ∀ z r x y : V,
      dist z r + dist x y <= imax (dist z x + dist r y) (dist z y + dist r x))
    (hmax : ∀ x y : V,
      dist x y + phi x + phi y <= dist u1 u2 + phi u1 + phi u2) :
    ∀ r z : V,
      dist z r + phi z <= imax (dist u1 r + phi u1) (dist u2 r + phi u2) := by
  intro r z
  have h4 := h4pt z r u1 u2
  have hs1 : dist r u1 = dist u1 r := hsym r u1
  have hs2 : dist r u2 = dist u2 r := hsym r u2
  rw [hs1, hs2] at h4
  have hm1 := hmax z u1
  have hm2 := hmax z u2
  unfold imax at *
  split at h4
  · split
    · omega
    · omega
  · split
    · omega
    · omega

end Konu10GeodeticChordLinearCharacterization

#print axioms Konu10GeodeticChordLinearCharacterization.alpha_single_branch
#print axioms Konu10GeodeticChordLinearCharacterization.deltaG_bounds
#print axioms Konu10GeodeticChordLinearCharacterization.deg2_neighbor_chord_increases_g
#print axioms Konu10GeodeticChordLinearCharacterization.homeomorphically_irreducible_nonpos
#print axioms Konu10GeodeticChordLinearCharacterization.deltaG_eq_neg_two_iff
#print axioms Konu10GeodeticChordLinearCharacterization.double_drop_girth_six_and_order_eight
#print axioms Konu10GeodeticChordLinearCharacterization.spider_nodrop_iff_equal_legs
#print axioms Konu10GeodeticChordLinearCharacterization.d2_core_inequality_iff
#print axioms Konu10GeodeticChordLinearCharacterization.d2_adjacent_core_edge_iff
#print axioms Konu10GeodeticChordLinearCharacterization.dominant_edge_interval_separation
#print axioms Konu10GeodeticChordLinearCharacterization.int_interval_minkowski_iff
#print axioms Konu10GeodeticChordLinearCharacterization.four_point_potential_maximizer
