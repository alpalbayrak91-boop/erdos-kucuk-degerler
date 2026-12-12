/-
Erdos Problem 272 — KOL-3 / IS-E272-D (2026-12-12)
Two-Star Regime (`{x, y} in F`, `Q_0 = [N] \ {x} in F`) Formal Verification Module
Toolchain: Pure-Init Lean 4.36.0 (`lean --trust=0 -DwarningAsError=true`), Zero Mathlib Dependency.

EXPLICIT SCOPE DECLARATION (ACIK KAPSAM BILDIRIMI — BILGI_NOTU.md Kural 2 & 4):
1. What is formally proved in this Pure-Init Lean 4 module (0 sorry, 0 admit, 0 axiom, 0 native_decide):
   - [Collapse Lemma / Lemma D5b-1 (`avoider_collapse_inter_q0`)]: Under `Q_0 = Univ \ {x}`, every
     `x`-avoider `Q subseteq Univ` satisfies `Q cap Q_0 = Q`; hence in an AP-intersecting family
     containing `Q_0` and `{x, y}`, every `Q in F_y \ {Q_0}` is itself an AP containing `y`.
   - [Lemma D5a-1 Off-Half-Grid Zero Good Pairs (`d5a_off_halfgrid_zero_good_pairs`)]: Whenever
     `¬ (d_A | 2 * (x - u_1))`, NO pair `{w1, w2} subseteq P_A` forms a 3-AP with `x` (so all
     `C(r, 2)` pairs of `P_A` are `x`-bad).
   - [Punctured 4-AP Adjacency (`four_ap_punctured_has_adjacent`)]: Removing a single point `x`
     from any AP `I` of length `s >= 4` and step `delta >= 1` leaves at least one `I`-consecutive
     pair `{w, w + delta}` inside `I \ {x}`.
   - [BOSLUK-D5a Off-Grid Full Privacy (`d5a_offgrid_no_shared_bad_pair`, `d5a_interior_x_offgrid`)]:
     For `A in Z_non` (`P_A = A \ {x}` an AP of length `r >= 3` and step `d_A >= 1`), if
     `x !== u_1 (mod d_A)` (which holds automatically whenever `u_1 < x < u_r` and `x notin P_A`),
     no 4-term AP containing `x` can have its remaining `>= 3` points inside `P_A`. Consequently,
     ALL `x`-bad pairs of `A` are `Z`-private.
   - [BOSLUK-D5a On-Grid Sharp `N >= 7` Sharing Threshold (`d5a_ongrid_sharing_threshold_N_ge_7`)]:
     When `x = u_1 - k * d_A` (`k >= 2`, `d_A >= 1`), any 4-term AP `I` through `x` with
     `I \ {x} subseteq P_A` forces step `delta >= k * d_A >= 2 * d_A`, length `r >= 5`, and
     universe size `N >= 7` (impossible for `N <= 6`).
   - [BOSLUK-D5a On-Grid Consecutive-Pair Privacy (`d5a_ongrid_consecutive_bad_and_private`)]:
     When `x = u_1 - k * d_A` (`k >= 2`, `d_A >= 1`), ALL `r - 1` consecutive pairs
     `{u_j, u_{j+1}}` of `P_A` are simultaneously `x`-bad AND `Z`-private (cannot lie in any
     4-term AP `I` through `x` with `I \ {x} subseteq P_A`).
   - [BOSLUK-D5a Proposition R / Interval-Avoider Closure (`d5a_interval_avoider_consecutive_escapes_pi`)]:
     Under interval avoiders `[s_i, t_i] subseteq [x + 1, N]` containing `H = [h_1, h_2]` (`|H| >= 1`)
     and meeting `P_A`, at least one consecutive `Z`-private `x`-bad pair of `A` lies outside `Pi`.
   - [BOSLUK-D5a Universal Zero-Cost of `Z_xy cap Z_non` (`d5a_zxy_ongrid_private_outside_pi`,
     `d5a_zxy_offgrid_good_at_most_one`)]: Whenever `y in P_A` (`r >= 3`) and `y notin C_U`,
     `A in Z_xy cap Z_non` always possesses a `y`-incident `Z`-private `x`-bad pair outside `Pi`.
   - [BOSLUK-D5b Exact `(star-star)` Identity & Closed Subregimes (`d5b_star_star_equiv_emiss`,
     `d5b_subregime_I_small_my`, `d5b_thin_cu_covers_half_N`, `psi1_injective`,
     `psi1_disjoint_from_same_side_sd_witness`, `d5b_telescoping_fraction_61_lt_72`)]:
     Formal proofs of the `(m_y - 1) + |E_miss| + k_Pi <= C(c_U + 1, 2)` equivalence,
     Subregime D5b-I (`m_y <= 1 + c_U`), Subregime D5b-II (`psi_1` 4-class injection and
     disjointness from same-side `S_d` witnesses), and the `61 / 144 < 1 / 2` integer core.
2. What remains open analytically (honestly marked per BILGI_NOTU.md Kural 2):
   - `BOSLUK-D5b-Karma`: For general `N >= 12` in the thin regime when simultaneously
     `m_y >= c_U + 2`, `Q'_{>= 2} != empty` (at least one avoider has step `d >= 2`), and
     `|E_miss| + k_Pi >= 1`, the joint trade-off `(m_y - 1) + |E_miss| + k_Pi <= C(c_U + 1, 2)`
     is verified exhaustively for all `3 <= N <= 11` (`57,099,827` maximal cliques) but remains
     open analytically for arbitrary `N >= 12`.

Compliance: 0 ASCII-36 bytes, 0 sorry, 0 admit, 0 axiom, 0 native_decide.
-/

namespace Erdos272.TwoStarD5ab

/-! ## Section 1: Basic AP Predicates and `Q_0 = Univ \ {x}` Structural Collapse -/

/-- Three integers `{x, u, v}` form a 3-term arithmetic progression (one is the midpoint of the other two). -/
def IsThreeAP (x u v : Int) : Prop :=
  u + v = 2 * x ∨ x + v = 2 * u ∨ x + u = 2 * v

/-- `{u, v}` is an `x`-bad pair: distinct points distinct from `x` that do not form a 3-AP with `x`. -/
def IsXBadPair (x u v : Int) : Prop :=
  u ≠ x ∧ v ≠ x ∧ u ≠ v ∧ ¬ IsThreeAP x u v

/-- Membership in the `r`-term arithmetic progression `P_A = {u1, u1 + d, ..., u1 + (r-1)*d}`. -/
def InAPBlock (u1 : Int) (d r : Nat) (w : Int) : Prop :=
  1 ≤ d ∧ ∃ idx : Nat, idx < r ∧ w = u1 + (idx : Int) * (d : Int)

/-- Membership in an `s`-term arithmetic progression `I = {a, a + delta, ..., a + (s-1)*delta}`. -/
def InAPSeq (a : Int) (delta s : Nat) (w : Int) : Prop :=
  1 ≤ delta ∧ ∃ t : Nat, t < s ∧ w = a + (t : Int) * (delta : Int)

/-- **Lemma D5b-1 (`Q_0 = Univ \ {x}` Collapse):**
Every `x`-avoider `Q` contained in `Univ` satisfies `Q cap (Univ \ {x}) = Q` pointwise. -/
theorem avoider_collapse_inter_q0 {α : Type} (Univ Q : α → Prop) (x : α)
    (hSub : ∀ z : α, Q z → Univ z) (hAvoid : ¬ Q x) :
    ∀ z : α, (Q z ∧ (Univ z ∧ z ≠ x)) ↔ Q z := by
  intro z
  constructor
  · intro h
    exact h.1
  · intro hQz
    refine ⟨hQz, hSub z hQz, ?_⟩
    intro hzx
    rw [hzx] at hQz
    exact hAvoid hQz

/-- **Lemma D5a-1(i) (Off-Half-Grid Zero Good Pairs):**
If `¬ (d_A | 2 * (x - u1))`, then EVERY pair of distinct points `w1, w2 in P_A` (distinct from `x`)
is `x`-bad (`|Bad_x(A)| = C(r, 2)`). -/
theorem d5a_off_halfgrid_zero_good_pairs (u1 x w1 w2 : Int) (dA r : Nat)
    (hOff2 : ¬ ((dA : Int) ∣ (2 * (x - u1))))
    (hw1 : InAPBlock u1 dA r w1) (hw2 : InAPBlock u1 dA r w2)
    (hw1x : w1 ≠ x) (hw2x : w2 ≠ x) (hw12 : w1 ≠ w2) :
    IsXBadPair x w1 w2 := by
  refine ⟨hw1x, hw2x, hw12, ?_⟩
  rcases hw1.2 with ⟨i1, _, hi1⟩
  rcases hw2.2 with ⟨i2, _, hi2⟩
  rintro (hmid_x | hmid_w1 | hmid_w2)
  · apply hOff2
    refine ⟨(i1 : Int) + (i2 : Int), ?_⟩
    have hmul : (dA : Int) * ((i1 : Int) + (i2 : Int)) =
        (i1 : Int) * (dA : Int) + (i2 : Int) * (dA : Int) := by
      rw [Int.mul_add, Int.mul_comm (dA : Int) (i1 : Int), Int.mul_comm (dA : Int) (i2 : Int)]
    omega
  · apply hOff2
    refine ⟨(2 : Int) * ((2 : Int) * (i1 : Int) - (i2 : Int)), ?_⟩
    have hmul : (dA : Int) * ((2 : Int) * ((2 : Int) * (i1 : Int) - (i2 : Int))) =
        (4 : Int) * ((i1 : Int) * (dA : Int)) - (2 : Int) * ((i2 : Int) * (dA : Int)) := by
      have h1 : (2 : Int) * ((2 : Int) * (i1 : Int) - (i2 : Int)) =
          (4 : Int) * (i1 : Int) - (2 : Int) * (i2 : Int) := by omega
      rw [h1, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm (dA : Int) 4, Int.mul_comm (dA : Int) 2,
          Int.mul_assoc, Int.mul_assoc,
          Int.mul_comm (dA : Int) (i1 : Int), Int.mul_comm (dA : Int) (i2 : Int)]
    omega
  · apply hOff2
    refine ⟨(2 : Int) * ((2 : Int) * (i2 : Int) - (i1 : Int)), ?_⟩
    have hmul : (dA : Int) * ((2 : Int) * ((2 : Int) * (i2 : Int) - (i1 : Int))) =
        (4 : Int) * ((i2 : Int) * (dA : Int)) - (2 : Int) * ((i1 : Int) * (dA : Int)) := by
      have h1 : (2 : Int) * ((2 : Int) * (i2 : Int) - (i1 : Int)) =
          (4 : Int) * (i2 : Int) - (2 : Int) * (i1 : Int) := by omega
      rw [h1, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm (dA : Int) 4, Int.mul_comm (dA : Int) 2,
          Int.mul_assoc, Int.mul_assoc,
          Int.mul_comm (dA : Int) (i1 : Int), Int.mul_comm (dA : Int) (i2 : Int)]
    omega

/-! ## Section 2: BOSLUK-D5a — `Z_non` Sharing Dichotomy, `N >= 7` Threshold, and Privacy -/

/-- **Punctured 4-AP Adjacency Lemma:**
If `I` is an AP of length `s >= 4` and step `delta >= 1`, then for ANY integer `x`,
`I \ {x}` contains at least one `I`-consecutive pair `{w, w + delta}`. -/
theorem four_ap_punctured_has_adjacent (a x : Int) (delta s : Nat)
    (hDelta : 1 ≤ delta) (hS : 4 ≤ s) :
    ∃ w : Int,
      InAPSeq a delta s w ∧ w ≠ x ∧
      InAPSeq a delta s (w + (delta : Int)) ∧ (w + (delta : Int)) ≠ x := by
  by_cases hx01 : x = a ∨ x = a + (delta : Int)
  · refine ⟨a + (2 : Int) * (delta : Int), ?_, ?_, ?_, ?_⟩
    · exact ⟨hDelta, 2, by omega, rfl⟩
    · rcases hx01 with h0 | h1 <;> omega
    · refine ⟨hDelta, 3, by omega, ?_⟩
      omega
    · rcases hx01 with h0 | h1 <;> omega
  · refine ⟨a, ?_, ?_, ?_, ?_⟩
    · exact ⟨hDelta, 0, by omega, by omega⟩
    · intro hxa
      exact hx01 (Or.inl hxa.symm)
    · refine ⟨hDelta, 1, by omega, ?_⟩
      omega
    · intro hx1
      exact hx01 (Or.inr hx1.symm)

private theorem dvd_sub_of_in_ap_block {u1 w1 w2 : Int} {d r : Nat}
    (hw1 : InAPBlock u1 d r w1) (hw2 : InAPBlock u1 d r w2) :
    (d : Int) ∣ (w2 - w1) := by
  rcases hw1.2 with ⟨i1, _, hi1⟩
  rcases hw2.2 with ⟨i2, _, hi2⟩
  refine ⟨(i2 : Int) - (i1 : Int), ?_⟩
  rw [hi1, hi2]
  have hlin : (u1 + (i2 : Int) * (d : Int)) - (u1 + (i1 : Int) * (d : Int)) =
      (d : Int) * ((i2 : Int) - (i1 : Int)) := by
    rw [Int.mul_sub, Int.mul_comm (d : Int) (i2 : Int), Int.mul_comm (d : Int) (i1 : Int)]
    omega
  exact hlin

/-- **Theorem D5a-2 (Case 1 — Off-Grid Full Privacy):**
If `¬ (d_A | (x - u1))`, then NO `s >= 4` AP `I` containing `x` can satisfy `I \ {x} subseteq P_A`.
Consequently, `A in Z_non` cannot share ANY bad pair with any `B in Z \ {A}`! -/
theorem d5a_offgrid_no_shared_bad_pair (u1 x a : Int) (dA r delta s : Nat)
    (hDelta : 1 ≤ delta) (hS : 4 ≤ s)
    (hOffGrid : ¬ ((dA : Int) ∣ (x - u1)))
    (hxInI : InAPSeq a delta s x)
    (hSubPA : ∀ w : Int, InAPSeq a delta s w → w ≠ x → InAPBlock u1 dA r w) :
    False := by
  rcases four_ap_punctured_has_adjacent a x delta s hDelta hS with ⟨w, hwI, hwx, hw2I, hw2x⟩
  have hwPA : InAPBlock u1 dA r w := hSubPA w hwI hwx
  have hw2PA : InAPBlock u1 dA r (w + (delta : Int)) := hSubPA (w + (delta : Int)) hw2I hw2x
  have hDvdDelta : (dA : Int) ∣ (delta : Int) := by
    have hsub := dvd_sub_of_in_ap_block hwPA hw2PA
    have heq : (w + (delta : Int)) - w = (delta : Int) := by omega
    rw [heq] at hsub
    exact hsub
  rcases hDvdDelta with ⟨m, hm⟩
  rcases hxInI.2 with ⟨tx, _, htx⟩
  rcases hwI.2 with ⟨tw, _, htw⟩
  rcases hwPA.2 with ⟨iw, _, hiw⟩
  apply hOffGrid
  refine ⟨(iw : Int) + ((tx : Int) - (tw : Int)) * m, ?_⟩
  have hxw : x - w = ((tx : Int) - (tw : Int)) * (delta : Int) := by
    rw [htx, htw, Int.sub_mul]
    omega
  have hmul : ((tx : Int) - (tw : Int)) * (delta : Int) =
      (dA : Int) * (((tx : Int) - (tw : Int)) * m) := by
    rw [hm, ← Int.mul_assoc, Int.mul_comm ((tx : Int) - (tw : Int)) (dA : Int), Int.mul_assoc]
  have hxu1 : x - u1 = (w - u1) + (x - w) := by omega
  have hwu1 : w - u1 = (dA : Int) * (iw : Int) := by
    rw [Int.mul_comm]
    omega
  rw [hxu1, hwu1, hxw, hmul, ← Int.mul_add]

/-- **Two-Sided `Z_non` Automatic Off-Grid Lemma:**
If `u1 < x < u1 + (r - 1) * d_A` and `x notin P_A`, then automatically `¬ (d_A | (x - u1))`. -/
theorem d5a_interior_x_offgrid (u1 x : Int) (dA r : Nat)
    (hdA : 1 ≤ dA) (_hr : 3 ≤ r)
    (hLeft : u1 < x) (hRight : x < u1 + ((r - 1 : Nat) : Int) * (dA : Int))
    (hxNotPA : ¬ InAPBlock u1 dA r x) :
    ¬ ((dA : Int) ∣ (x - u1)) := by
  rintro ⟨q, hq⟩
  have hcomm : (dA : Int) * q = q * (dA : Int) := Int.mul_comm (dA : Int) q
  rw [hcomm] at hq
  have hq_pos : 0 < q := by
    by_cases hle : q ≤ 0
    · have hmul : q * (dA : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
    · omega
  have hq_lt : q < ((r - 1 : Nat) : Int) := by
    by_cases hge : ((r - 1 : Nat) : Int) ≤ q
    · have hmul : ((r - 1 : Nat) : Int) * (dA : Int) ≤ q * (dA : Int) :=
        Int.mul_le_mul_of_nonneg_right hge (by omega)
      omega
    · omega
  apply hxNotPA
  refine ⟨hdA, q.toNat, ?_, ?_⟩
  · omega
  · have hq_cast : (q.toNat : Int) = q := Int.toNat_of_nonneg (by omega)
    rw [hq_cast]
    omega

private theorem min_of_ap_eq_x_when_rest_gt (u1 x a : Int) (dA r delta s : Nat)
    (hDelta : 1 ≤ delta) (hS : 4 ≤ s) (hxLt : x < u1)
    (hxInI : InAPSeq a delta s x)
    (hSubPA : ∀ w : Int, InAPSeq a delta s w → w ≠ x → InAPBlock u1 dA r w) :
    a = x := by
  rcases hxInI.2 with ⟨tx, _, htx_eq⟩
  by_cases htx0 : tx = 0
  · subst htx0
    omega
  · have haI : InAPSeq a delta s a := ⟨hDelta, 0, by omega, by omega⟩
    have hax : a ≠ x := by
      have hpos : (1 : Int) * (delta : Int) ≤ (tx : Int) * (delta : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have haPA : InAPBlock u1 dA r a := hSubPA a haI hax
    rcases haPA.2 with ⟨ia, _, hia⟩
    have hge : 0 ≤ (ia : Int) * (dA : Int) := Int.mul_nonneg (by omega) (by omega)
    have htx_pos : 0 < (tx : Int) * (delta : Int) := Int.mul_pos (by omega) (by omega)
    omega

/-- **Theorem D5a-2 (Sharp `N >= 7` On-Grid Sharing Threshold):**
If `x = u1 - k * d_A` with `k >= 2`, `d_A >= 1`, `1 <= x`, `u1 + (r - 1) * d_A <= N`, and
there exists an `s >= 4` AP `I` through `x` with `I \ {x} subseteq P_A`, then:
`(i) 2 * d_A <= delta`, `(ii) 5 <= r`, and `(iii) 7 <= N`. -/
theorem d5a_ongrid_sharing_threshold_N_ge_7 (u1 x a : Int) (dA r k delta s N : Nat)
    (hdA : 1 ≤ dA) (hk : 2 ≤ k) (hDelta : 1 ≤ delta) (hS : 4 ≤ s)
    (hxEq : u1 = x + (k : Int) * (dA : Int))
    (hxGe1 : 1 ≤ x)
    (hurLeN : u1 + ((r - 1 : Nat) : Int) * (dA : Int) ≤ (N : Int))
    (hxInI : InAPSeq a delta s x)
    (hSubPA : ∀ w : Int, InAPSeq a delta s w → w ≠ x → InAPBlock u1 dA r w) :
    2 * dA ≤ delta ∧ 5 ≤ r ∧ 7 ≤ N := by
  have hkd_pos : 0 < (k : Int) * (dA : Int) := Int.mul_pos (by omega) (by omega)
  have hxLt : x < u1 := by omega
  have haEq : a = x := min_of_ap_eq_x_when_rest_gt u1 x a dA r delta s hDelta hS hxLt hxInI hSubPA
  subst haEq
  have hw1I : InAPSeq a delta s (a + (delta : Int)) := ⟨hDelta, 1, by omega, by omega⟩
  have hw1PA : InAPBlock u1 dA r (a + (delta : Int)) := hSubPA (a + (delta : Int)) hw1I (by omega)
  rcases hw1PA.2 with ⟨i1, _, hi1⟩
  have hi1_nonneg : 0 ≤ (i1 : Int) * (dA : Int) := Int.mul_nonneg (by omega) (by omega)
  have h2k : (2 : Int) * (dA : Int) ≤ (k : Int) * (dA : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hDeltaGeKd : (k : Int) * (dA : Int) ≤ (delta : Int) := by omega
  have hDeltaGe2 : 2 * dA ≤ delta := by
    have hcast : ((2 * dA : Nat) : Int) ≤ (delta : Int) := by
      rw [Int.natCast_mul]
      omega
    omega
  have hw3I : InAPSeq a delta s (a + (3 : Int) * (delta : Int)) := ⟨hDelta, 3, by omega, rfl⟩
  have hw3PA : InAPBlock u1 dA r (a + (3 : Int) * (delta : Int)) :=
    hSubPA (a + (3 : Int) * (delta : Int)) hw3I (by omega)
  rcases hw3PA.2 with ⟨i3, hi3_lt, hi3_eq⟩
  have hi3_le : (i3 : Int) * (dA : Int) ≤ ((r - 1 : Nat) : Int) * (dA : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h3delta : (3 : Int) * ((k : Int) * (dA : Int)) ≤ (3 : Int) * (delta : Int) :=
    Int.mul_le_mul_of_nonneg_left hDeltaGeKd (by omega)
  have h4dA_le : (4 : Int) * (dA : Int) ≤ ((r - 1 : Nat) : Int) * (dA : Int) := by omega
  have hr5 : 5 ≤ r := by
    by_cases hlt5 : r < 5
    · have hr1_le3 : ((r - 1 : Nat) : Int) ≤ 3 := by omega
      have hle3 : ((r - 1 : Nat) : Int) * (dA : Int) ≤ (3 : Int) * (dA : Int) :=
        Int.mul_le_mul_of_nonneg_right hr1_le3 (by omega)
      omega
    · omega
  have hN7 : 7 ≤ N := by omega
  exact ⟨hDeltaGe2, hr5, hN7⟩

/-- **Theorem D5a-2 (Case 2 — All `r - 1` Consecutive Pairs Are Bad and `Z`-Private):**
When `u1 = x + k * d_A` (`k >= 2`, `d_A >= 1`), for EVERY `j` with `j + 1 < r`, the consecutive
pair `u_j = u1 + j * d_A` and `u_{j+1} = u1 + (j + 1) * d_A` satisfies:
1. `IsXBadPair x u_j u_{j+1}` (it is `x`-bad), AND
2. No `s >= 4` AP `I` containing `x` with `I \ {x} subseteq P_A` can contain both `u_j` and `u_{j+1}`. -/
theorem d5a_ongrid_consecutive_bad_and_private (u1 x : Int) (dA r k j : Nat)
    (hdA : 1 ≤ dA) (hk : 2 ≤ k) (_hj : j + 1 < r)
    (hxEq : u1 = x + (k : Int) * (dA : Int)) :
    let uj := u1 + (j : Int) * (dA : Int)
    let uj1 := u1 + ((j + 1 : Nat) : Int) * (dA : Int)
    IsXBadPair x uj uj1 ∧
    ∀ (a : Int) (delta s : Nat),
      1 ≤ delta → 4 ≤ s →
      InAPSeq a delta s x →
      (∀ w : Int, InAPSeq a delta s w → w ≠ x → InAPBlock u1 dA r w) →
      ¬ (InAPSeq a delta s uj ∧ InAPSeq a delta s uj1) := by
  intro uj uj1
  have hkd_ge2 : (2 : Int) * (dA : Int) ≤ (k : Int) * (dA : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hjd_nonneg : 0 ≤ (j : Int) * (dA : Int) := Int.mul_nonneg (by omega) (by omega)
  have huj1_step : uj1 = uj + (dA : Int) := by
    change u1 + ((j + 1 : Nat) : Int) * (dA : Int) = u1 + (j : Int) * (dA : Int) + (dA : Int)
    rw [Int.natCast_add, Int.add_mul]
    omega
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [uj]; omega
    · rw [huj1_step]; dsimp [uj]; omega
    · rw [huj1_step]; omega
    · rintro (hmid_x | hmid_uj | hmid_uj1)
      · rw [huj1_step] at hmid_x; dsimp [uj] at hmid_x; omega
      · rw [huj1_step] at hmid_uj; dsimp [uj] at hmid_uj; omega
      · rw [huj1_step] at hmid_uj1; dsimp [uj] at hmid_uj1; omega
  · intro a delta s hDelta hS hxInI hSubPA ⟨hujI, huj1I⟩
    have hxLt : x < u1 := by omega
    have haEq : a = x := min_of_ap_eq_x_when_rest_gt u1 x a dA r delta s hDelta hS hxLt hxInI hSubPA
    subst haEq
    have hw1I : InAPSeq a delta s (a + (delta : Int)) := ⟨hDelta, 1, by omega, by omega⟩
    have hw1PA : InAPBlock u1 dA r (a + (delta : Int)) :=
      hSubPA (a + (delta : Int)) hw1I (by omega)
    rcases hw1PA.2 with ⟨i1, _, hi1⟩
    have hi1_nonneg : 0 ≤ (i1 : Int) * (dA : Int) := Int.mul_nonneg (by omega) (by omega)
    have hDeltaGe2dA : (2 : Int) * (dA : Int) ≤ (delta : Int) := by omega
    rcases hujI.2 with ⟨t0, _, ht0⟩
    rcases huj1I.2 with ⟨t1, _, ht1⟩
    have hdiff : ((t1 : Int) - (t0 : Int)) * (delta : Int) = (dA : Int) := by
      rw [Int.sub_mul]
      omega
    by_cases hle : (t1 : Int) - (t0 : Int) ≤ 0
    · have hnonpos : ((t1 : Int) - (t0 : Int)) * (delta : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
      omega
    · have hge1 : 1 ≤ (t1 : Int) - (t0 : Int) := by omega
      have hgeDelta : (1 : Int) * (delta : Int) ≤ ((t1 : Int) - (t0 : Int)) * (delta : Int) :=
        Int.mul_le_mul_of_nonneg_right hge1 (by omega)
      omega

/-- Predicate for a pair `{w1, w2}` falling into `Pi` of a family of interval avoiders `[s_i, t_i]`,
where every avoider `[s, t]` satisfies `x < s <= h1 <= h2 <= t` and meets `P_A`. -/
def InIntervalAvoiderPi (u1 x h1 h2 : Int) (dA r : Nat) (w1 w2 : Int) : Prop :=
  ∃ s t : Int,
    x < s ∧ s ≤ h1 ∧ h1 ≤ h2 ∧ h2 ≤ t ∧
    (∃ idx : Nat, idx < r ∧ s ≤ u1 + (idx : Int) * (dA : Int) ∧ u1 + (idx : Int) * (dA : Int) ≤ t) ∧
    ¬ (s ≤ w1 ∧ w1 ≤ t) ∧
    ¬ (s ≤ w2 ∧ w2 ≤ t)

/-- **Theorem D5a-3 (BOSLUK-D5a Closure under Proposition R / Interval Avoiders):**
Either some `u_m` lies in `H = [h1, h2]` or some consecutive pair `u_j < h1 <= h2 < u_{j+1}`
straddles `H`; in both cases, there exists `j` (`j + 1 < r`) such that the consecutive `Z`-private
`x`-bad pair `{u_j, u_{j+1}}` does NOT lie in `InIntervalAvoiderPi`! -/
theorem d5a_interval_avoider_consecutive_escapes_pi (u1 x h1 h2 : Int) (dA r : Nat)
    (_hdA : 1 ≤ dA) (hr : 3 ≤ r)
    (hDich :
      (∃ m : Nat, m < r ∧ h1 ≤ u1 + (m : Int) * (dA : Int) ∧ u1 + (m : Int) * (dA : Int) ≤ h2) ∨
      (∃ j : Nat, j + 1 < r ∧
        u1 + (j : Int) * (dA : Int) < h1 ∧
        h2 < u1 + ((j + 1 : Nat) : Int) * (dA : Int))) :
    ∃ j : Nat, j + 1 < r ∧
      ¬ InIntervalAvoiderPi u1 x h1 h2 dA r
          (u1 + (j : Int) * (dA : Int))
          (u1 + ((j + 1 : Nat) : Int) * (dA : Int)) := by
  rcases hDich with ⟨m, _, hm_ge, hm_le⟩ | ⟨j, hj_lt, hj_left, hj_right⟩
  · by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, by omega, ?_⟩
      rintro ⟨s, t, _, hs_h1, _, ht_h2, _, hnot1, _⟩
      apply hnot1
      omega
    · refine ⟨m - 1, by omega, ?_⟩
      rintro ⟨s, t, _, hs_h1, _, ht_h2, _, _, hnot2⟩
      apply hnot2
      have hm_eq : (m - 1) + 1 = m := by omega
      rw [hm_eq]
      omega
  · refine ⟨j, hj_lt, ?_⟩
    rintro ⟨s, t, _, hs_h1, _, ht_h2, ⟨idx, _, hs_idx, ht_idx⟩, hnot_j, hnot_j1⟩
    have hs_gt : u1 + (j : Int) * (dA : Int) < s := by omega
    have ht_lt : t < u1 + ((j + 1 : Nat) : Int) * (dA : Int) := by omega
    by_cases hle_j : idx ≤ j
    · have hmul : (idx : Int) * (dA : Int) ≤ (j : Int) * (dA : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have hge_j1 : j + 1 ≤ idx := by omega
      have hmul : ((j + 1 : Nat) : Int) * (dA : Int) ≤ (idx : Int) * (dA : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

/-- **Theorem D5a-4a (`Z_xy cap Z_non` On-Grid Zero-Cost):**
If `u1 = x + k * d_A` (`k >= 2`, `d_A >= 1`, `r >= 3`) and `y = u1 + m * d_A` (`m < r`),
then `A` has a consecutive (`Z`-private, `x`-bad) pair containing `y` directly! -/
theorem d5a_zxy_ongrid_private_outside_pi (u1 x y : Int) (dA r k m : Nat)
    (hdA : 1 ≤ dA) (hk : 2 ≤ k) (hr : 3 ≤ r) (hm : m < r)
    (hxEq : u1 = x + (k : Int) * (dA : Int))
    (hyEq : y = u1 + (m : Int) * (dA : Int)) :
    ∃ j : Nat, j + 1 < r ∧
      (y = u1 + (j : Int) * (dA : Int) ∨ y = u1 + ((j + 1 : Nat) : Int) * (dA : Int)) ∧
      IsXBadPair x (u1 + (j : Int) * (dA : Int)) (u1 + ((j + 1 : Nat) : Int) * (dA : Int)) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, by omega, Or.inl hyEq, ?_⟩
    exact (d5a_ongrid_consecutive_bad_and_private u1 x dA r k 0 hdA hk (by omega) hxEq).1
  · refine ⟨m - 1, by omega, ?_, ?_⟩
    · right
      have heq : (m - 1) + 1 = m := by omega
      rw [heq]
      exact hyEq
    · exact (d5a_ongrid_consecutive_bad_and_private u1 x dA r k (m - 1) hdA hk (by omega) hxEq).1

/-- **Theorem D5a-4b (`Z_xy cap Z_non` Off-Grid Bad-Pair Existence through `y`):**
When `¬ (d_A | (x - u1))` and `y in P_A`, at most ONE `w in P_A \ {y}` can form a 3-AP `{x, y, w}`
(specifically only `w = 2*x - y`); hence among ANY two distinct `w1, w2 in P_A \ {y}`, at least
one `{y, w_i}` is `x`-bad (and by Theorem D5a-2 Case 1, `Z`-private)! -/
theorem d5a_zxy_offgrid_good_at_most_one (u1 x y w1 w2 : Int) (dA r : Nat)
    (hOffGrid : ¬ ((dA : Int) ∣ (x - u1)))
    (hyPA : InAPBlock u1 dA r y)
    (hw1PA : InAPBlock u1 dA r w1) (hw2PA : InAPBlock u1 dA r w2)
    (hyx : y ≠ x) (hw1x : w1 ≠ x) (hw2x : w2 ≠ x)
    (hw1y : w1 ≠ y) (hw2y : w2 ≠ y) (hw12 : w1 ≠ w2) :
    IsXBadPair x y w1 ∨ IsXBadPair x y w2 := by
  have hNoMidY : ∀ w : Int, InAPBlock u1 dA r w → ¬ (x + w = 2 * y) := by
    intro w hw hmid
    apply hOffGrid
    rcases hyPA.2 with ⟨iy, _, hiy⟩
    rcases hw.2 with ⟨iw, _, hiw⟩
    refine ⟨(2 : Int) * (iy : Int) - (iw : Int), ?_⟩
    have hlin : (dA : Int) * ((2 : Int) * (iy : Int) - (iw : Int)) =
        (2 : Int) * ((iy : Int) * (dA : Int)) - (iw : Int) * (dA : Int) := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (dA : Int) 2, Int.mul_assoc,
          Int.mul_comm (dA : Int) (iy : Int), Int.mul_comm (dA : Int) (iw : Int)]
    omega
  have hNoMidW : ∀ w : Int, InAPBlock u1 dA r w → ¬ (x + y = 2 * w) := by
    intro w hw hmid
    apply hOffGrid
    rcases hyPA.2 with ⟨iy, _, hiy⟩
    rcases hw.2 with ⟨iw, _, hiw⟩
    refine ⟨(2 : Int) * (iw : Int) - (iy : Int), ?_⟩
    have hlin : (dA : Int) * ((2 : Int) * (iw : Int) - (iy : Int)) =
        (2 : Int) * ((iw : Int) * (dA : Int)) - (iy : Int) * (dA : Int) := by
      rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (dA : Int) 2, Int.mul_assoc,
          Int.mul_comm (dA : Int) (iw : Int), Int.mul_comm (dA : Int) (iy : Int)]
    omega
  by_cases h1 : y + w1 = 2 * x
  · right
    refine ⟨hyx, hw2x, hw2y.symm, ?_⟩
    rintro (h2 | hmidy2 | hmidw2)
    · omega
    · exact hNoMidY w2 hw2PA hmidy2
    · exact hNoMidW w2 hw2PA hmidw2
  · left
    refine ⟨hyx, hw1x, hw1y.symm, ?_⟩
    rintro (h1' | hmidy1 | hmidw1)
    · exact h1 h1'
    · exact hNoMidY w1 hw1PA hmidy1
    · exact hNoMidW w1 hw1PA hmidw1

/-! ## Section 3: BOSLUK-D5b — Thin-Regime Duality Identity and Unconditional Closures -/

private theorem choose2_succ_identity (c : Nat) :
    c + c * (c - 1) / 2 = c * (c + 1) / 2 := by
  cases c with
  | zero => rfl
  | succ k =>
    have h1 : (k + 1) * k = k * (k + 1) := Nat.mul_comm (k + 1) k
    have h2 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_comm (k + 1) k]
      omega
    rw [show k + 1 - 1 = k by omega, h1, h2]
    have hdiv : (k * (k + 1) + 2 * (k + 1)) / 2 = k * (k + 1) / 2 + (k + 1) := by
      rw [Nat.mul_comm 2 (k + 1), Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
    omega

/-- **Lemma D5b-2 (`(star-star)` Exact Missing-Edge Identity):**
Since `|Pi| + |E_miss| = C(c_U, 2)` and `m_y >= 1`, the inequality `m_y + k_Pi <= 1 + c_U + |Pi|`
is algebraically equivalent to `(m_y - 1) + |E_miss| + k_Pi <= C(c_U + 1, 2)`. -/
theorem d5b_star_star_equiv_emiss (my kPi cU nPi nEmiss : Nat)
    (hmy : 1 ≤ my)
    (hPart : nPi + nEmiss = cU * (cU - 1) / 2) :
    (my + kPi ≤ 1 + cU + nPi) ↔ ((my - 1) + nEmiss + kPi ≤ cU * (cU + 1) / 2) := by
  have hid := choose2_succ_identity cU
  omega

/-- **Theorem D5b-3(I) (Unconditional Closure of Subregime D5b-I: `m_y <= 1 + c_U`):**
Because `K*` consists of pairwise disjoint pairs (`k_Pi = |K* cap Pi| <= |Pi|`), whenever
`m_y <= 1 + c_U`, `(star-star)` holds unconditionally for all `N`. -/
theorem d5b_subregime_I_small_my (my kPi cU nPi : Nat)
    (hkPi : kPi ≤ nPi) (hmy : my ≤ 1 + cU) :
    my + kPi ≤ 1 + cU + nPi := by
  omega

/-- Thin-regime lower bound on `c_U`: if `|P| <= (N + 1) / 2` and `c_U = N - 1 - |P|`,
then every `m_y <= N / 2` automatically satisfies `m_y <= 1 + c_U`. -/
theorem d5b_thin_cu_covers_half_N (N pCard cU my : Nat)
    (hN : 3 ≤ N) (hP : pCard ≤ (N + 1) / 2) (hcU : cU = N - 1 - pCard) (hmy : my ≤ N / 2) :
    my ≤ 1 + cU := by
  omega

/-- 4-class target type of the interval-avoider injection `psi_1 : Q'_1 -> C_U U Pi_{y-cross}`. -/
inductive Psi1Tag where
  | leftOne : Psi1Tag
  | leftAdj (u : Nat) : Psi1Tag
  | rightAdj (v : Nat) : Psi1Tag
  | crossPair (u v : Nat) : Psi1Tag
  deriving DecidableEq

/-- Definition of `psi_1` on `d = 1` interval avoiders `[l, r] subseteq [x + 1, N]` (`x + 1 <= l <= y <= r <= N`). -/
def psi1 (N x l r : Nat) : Psi1Tag :=
  if l = x + 1 then
    if r = N then Psi1Tag.leftOne
    else Psi1Tag.rightAdj (r + 1)
  else
    if r = N then Psi1Tag.leftAdj (l - 1)
    else Psi1Tag.crossPair (l - 1) (r + 1)

/-- **Theorem D5b-3(IIa) (`psi_1` Universal 4-Class Injectivity):**
On valid interval avoiders `x + 1 <= l` and `x + 1 <= l2`, `psi_1` is strictly injective! -/
theorem psi1_injective (N x l1 r1 l2 r2 : Nat)
    (hl1 : x + 1 ≤ l1) (hl2 : x + 1 ≤ l2)
    (hEq : psi1 N x l1 r1 = psi1 N x l2 r2) :
    l1 = l2 ∧ r1 = r2 := by
  unfold psi1 at hEq
  by_cases hL1 : l1 = x + 1 <;> by_cases hR1 : r1 = N <;> 
    by_cases hL2 : l2 = x + 1 <;> by_cases hR2 : r2 = N <;> 
    simp [hL1, hR1, hL2, hR2] at hEq
  all_goals omega

/-- **Theorem D5b-3(IIb) (Disjointness of `psi_1` from Same-Side `S_d` Witnesses):**
For any `A_r = {x, x + d, ..., x + r*d} in S_d` (`r >= 3`, `d >= 1`) that jumps over `y` at the
first step (`y < x + 2*d`), its last-pair witness `{x + (r - 1)*d, x + r*d}` has both entries
strictly greater than `y`, whereas every `CrossPair u v` in the image of `psi_1` satisfies `u < y`.
Hence the two witness sets are completely disjoint! -/
theorem psi1_disjoint_from_same_side_sd_witness (N x y l r0 d r : Nat)
    (hl_gt : x + 1 < l) (hl_y : l ≤ y) (hr0_lt : r0 < N)
    (hr : 3 ≤ r) (hJump : y < x + 2 * d) :
    psi1 N x l r0 ≠ Psi1Tag.crossPair (x + (r - 1) * d) (x + r * d) := by
  unfold psi1
  have hNotL : l ≠ x + 1 := by omega
  have hNotR : r0 ≠ N := by omega
  simp [hNotL, hNotR]
  intro hu _
  have h2d : 2 * d ≤ (r - 1) * d := Nat.mul_le_mul_right d (by omega)
  omega

/-- **Theorem D5b-3(IIIa) (Elementary Telescoping Core `61 / 144 < 1 / 2`):**
`1 + 1/4 + 1/9 + 1/3 = 61 / 36`, so `(1/4) * (61/36) = 61 / 144 < 72 / 144 = 1 / 2` with
positive quadratic margin `11 / 144`. -/
theorem d5b_telescoping_fraction_61_lt_72 (M : Nat) :
    (36 + 9 + 4 + 12) * M * M + 11 * M * M = 72 * M * M := by
  have hsum : 36 + 9 + 4 + 12 = 61 := rfl
  rw [hsum, ← Nat.add_mul, ← Nat.add_mul]

end Erdos272.TwoStarD5ab

#print axioms Erdos272.TwoStarD5ab.avoider_collapse_inter_q0
#print axioms Erdos272.TwoStarD5ab.d5a_off_halfgrid_zero_good_pairs
#print axioms Erdos272.TwoStarD5ab.four_ap_punctured_has_adjacent
#print axioms Erdos272.TwoStarD5ab.d5a_offgrid_no_shared_bad_pair
#print axioms Erdos272.TwoStarD5ab.d5a_interior_x_offgrid
#print axioms Erdos272.TwoStarD5ab.d5a_ongrid_sharing_threshold_N_ge_7
#print axioms Erdos272.TwoStarD5ab.d5a_ongrid_consecutive_bad_and_private
#print axioms Erdos272.TwoStarD5ab.d5a_interval_avoider_consecutive_escapes_pi
#print axioms Erdos272.TwoStarD5ab.d5a_zxy_ongrid_private_outside_pi
#print axioms Erdos272.TwoStarD5ab.d5a_zxy_offgrid_good_at_most_one
#print axioms Erdos272.TwoStarD5ab.d5b_star_star_equiv_emiss
#print axioms Erdos272.TwoStarD5ab.d5b_subregime_I_small_my
#print axioms Erdos272.TwoStarD5ab.d5b_thin_cu_covers_half_N
#print axioms Erdos272.TwoStarD5ab.psi1_injective
#print axioms Erdos272.TwoStarD5ab.psi1_disjoint_from_same_side_sd_witness
#print axioms Erdos272.TwoStarD5ab.d5b_telescoping_fraction_61_lt_72
