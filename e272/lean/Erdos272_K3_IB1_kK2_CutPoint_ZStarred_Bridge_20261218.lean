import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdos 272 K3 IB-1 Dal B (kK_2) Forensic Repair, CRT Closure & Z-Starred Master Bridge

Package: FLEX-OM-DERIN-0A12364F (2026-12-18)
Target Audit: V15-TUR-20261213015348-D28318 (Erdos272_K3_IB1_kK2_MultiDiv_Pro1.lean)

This module formalizes eight concrete, zero-shell theorems (0 sorry, 0 custom axiom, 0 decide,
chr(36) = 0) bridging and repairing the concrete-to-abstract gap in Module 16:
  1. `single_M_bridge_counterexample_300_299_300`: Explicit refutation of simultaneous single-M
     hypotheses `M.choose 2 <= U_ZZ` and `4*(L*G + G*R) <= (M - 1)^2` on the mutually-walled
     2K_2 configuration `(L, G, R, C1, C2) = (300, 299, 300, 11, 11)` (`U_ZZ = 326939`).
  2. `concrete_interval_cross_inter_iff_gap_sum`: Exact equivalence between nonempty intersection
     of mutually-walled step-`d` `IsAPInterval` slices across gap `u2 - v1 = (G + 1)*d` and
     the coordinate threshold `G + 1 <= r1 + l2`.
  3. `mutual_wall_gap_zero_collapses_to_mult_one`: At inter-edge gap `G = 0`, cross-intersection
     forces `S1 = empty` or `S2 = empty` (step multiplicity 2 collapses to <= 1).
  4. `cut_point_cross_intersecting_collapse`: Concrete `Finset (Nat x Nat)` Cut-Point Collapse
     proving that cross-intersecting mutually-walled families satisfy BOTH single-wing linear
     collapse `|S1| + |S2| <= (L*(G - c) + c*R) + (L + G + 1)` AND single-wing quadratic collapse
     `4 * (L*(G - c) + c*R) <= (max (L + G) (G + R))^2`.
  5. `apInterval_inter_closed_crt`: Concrete CRT closure of `IsAPInterval` under arbitrary
     nonempty intersection of step-`d1` and step-`d2` AP intervals (`step = Nat.lcm d1 d2`).
  6. `ib1_two_trace_coveredPairs_partition`: Exact `Finset (Finset Int)` identity
     `H2_edges W F_out = F_out.image (· cap W)` and 3-way disjoint cardinality partition
     `|coveredPairs F_out| = |H2_edges| + |U_WZ_pairs| + |U_ZZ_pairs|`.
  7. `z_starred_ib1_h2_general_bound`: Unconditional general-`H_2` Z-starred IB-1 inequality
     `2 * |F_out| + |V_H2| + (|Z_ext| - 1) <= 2 * |H2_edges| + 2 * (|U_ZZ| + |U_WZ|)`.
  8. `z_starred_ib1_kk2_unconditional_closure`: Unconditional matching `H_2 = kK_2` closure
     `2 * |F_out| + (|Z_ext| - 1) <= 2 * (|U_ZZ| + |U_WZ|)` and `|F_out| <= |U_ZZ| + |U_WZ|`
     for ALL matching sizes `k >= 0`, arbitrary divisor sets, and mixed AP + non-AP members.
-/

namespace Erdos272K3IB1kK2CutPointZStarredBridge

/-- Same arithmetic-progression interval predicate as `Erdos272K3IB1kK2MultiDiv.IsAPInterval`. -/
def IsAPInterval (u lo hi : ℤ) (d : ℕ) (x : ℤ) : Prop :=
  lo ≤ x ∧ x ≤ hi ∧ ((d : ℤ) ∣ (x - u))

private lemma int_dvd_sub {d x y : ℤ} (hx : d ∣ x) (hy : d ∣ y) : d ∣ (x - y) := by
  rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩; exact ⟨a - b, by rw [ha, hb]; ring⟩

private lemma int_dvd_add {d x y : ℤ} (hx : d ∣ x) (hy : d ∣ y) : d ∣ (x + y) := by
  rcases hx with ⟨a, ha⟩; rcases hy with ⟨b, hb⟩; exact ⟨a + b, by rw [ha, hb]; ring⟩

private lemma four_choose_two_eq (M : ℕ) : 4 * M.choose 2 = 2 * M * (M - 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases k with
    | zero => simp
    | succ j =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      nlinarith

private lemma four_mul_le_sq_nat (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have hz : (4 : ℤ) * ((a : ℤ) * (b : ℤ)) ≤ ((a : ℤ) + (b : ℤ)) ^ 2 := by
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  exact_mod_cast hz

/-- **Theorem 1 (Forensic Single-M Bridge Counterexample & Single-Wing Repair Witness)**:
    For `e1 = {0, 12}`, `e2 = {312, 324}` (`L = 300, G = 299, R = 300, C1 = C2 = 11`),
    the two-wing Z-union covers at most `2 * C(610, 2) - C(299, 2) = 326939` pairs in `U_ZZ`.
    No single parameter `M : Nat` can satisfy both `M.choose 2 <= 326939` (`hUzz`) and raw
    `K3-AB2(b)`'s `4 * (300*299 + 299*300) <= (M - 1)^2` (`hQ_step` at `d = 1`), whereas
    single-wing `M_wing = 610` satisfies `M_wing.choose 2 <= 326939` and the repaired
    cut-point quadratic bound `4 * (300*(299 - c) + c*300) <= (610 - 1)^2` for all `c in [1, 299]`. -/
theorem single_M_bridge_counterexample_300_299_300 :
    (2 * (610 : ℕ).choose 2 - (299 : ℕ).choose 2 = 326939) ∧
    (¬ ∃ M : ℕ,
      M.choose 2 ≤ 2 * (610 : ℕ).choose 2 - (299 : ℕ).choose 2 ∧
      4 * (300 * 299 + 299 * 300) ≤ (M - 1) ^ 2) ∧
    (∀ c ∈ Finset.Icc (1 : ℕ) 299,
      (610 : ℕ).choose 2 ≤ 2 * (610 : ℕ).choose 2 - (299 : ℕ).choose 2 ∧
      4 * (300 * (299 - c) + c * 300) ≤ (610 - 1) ^ 2) := by
  have h610 := four_choose_two_eq 610
  have h299 := four_choose_two_eq 299
  have hval : 2 * (610 : ℕ).choose 2 - (299 : ℕ).choose 2 = 326939 := by omega
  refine ⟨hval, ?_, ?_⟩
  · rintro ⟨M, hU, hQ⟩
    have hM := four_choose_two_eq M
    by_cases hge : 810 ≤ M
    · have hmul : 2 * 810 * 809 ≤ 2 * M * (M - 1) := by nlinarith
      omega
    · have hle : M - 1 ≤ 808 := by omega
      have hsq : (M - 1) ^ 2 ≤ 808 ^ 2 := Nat.pow_le_pow_left hle 2
      omega
  · intro c hc
    have hcBounds := Finset.mem_Icc.mp hc
    omega

/-- **Theorem 2 (Concrete `IsAPInterval` Cross-Intersection Equivalence Across Mutually-Walled Gap)**:
    For two disjoint edges `u1 < v1 < u2 < v2` on the same step-`d` coset separated by
    `u2 - v1 = (G + 1)*d` (`G` strict inter-edge step-`d` Z-points), two mutually-walled
    step-`d` AP intervals `[u1 - l1*d, v1 + r1*d]` (`r1 <= G`) and `[u2 - l2*d, v2 + r2*d]`
    (`l2 <= G`) intersect if and only if `G + 1 <= r1 + l2`. -/
theorem concrete_interval_cross_inter_iff_gap_sum
    {u1 v1 u2 v2 : ℤ} {d l1 r1 l2 r2 G : ℕ}
    (hd : 1 ≤ d) (huv1 : u1 < v1) (huv2 : u2 < v2)
    (hgap : u2 - v1 = ((G + 1 : ℕ) : ℤ) * (d : ℤ))
    (hd1 : (d : ℤ) ∣ (v1 - u1))
    (hr1 : r1 ≤ G) :
    (∃ z : ℤ,
      IsAPInterval u1 (u1 - (l1 : ℤ) * (d : ℤ)) (v1 + (r1 : ℤ) * (d : ℤ)) d z ∧
      IsAPInterval u2 (u2 - (l2 : ℤ) * (d : ℤ)) (v2 + (r2 : ℤ) * (d : ℤ)) d z) ↔
    G + 1 ≤ r1 + l2 := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  constructor
  · rintro ⟨z, hz1, hz2⟩
    have hlo2 : u2 - (l2 : ℤ) * (d : ℤ) ≤ z := hz2.1
    have hhi1 : z ≤ v1 + (r1 : ℤ) * (d : ℤ) := hz1.2.1
    have hdiff : ((G + 1 : ℕ) : ℤ) * (d : ℤ) ≤ ((r1 + l2 : ℕ) : ℤ) * (d : ℤ) := by
      push_cast at hgap ⊢
      linarith
    have hcast : ((G + 1 : ℕ) : ℤ) ≤ ((r1 + l2 : ℕ) : ℤ) := by nlinarith
    exact_mod_cast hcast
  · intro hsum
    refine ⟨v1 + (r1 : ℤ) * (d : ℤ), ?_, ?_⟩
    · refine ⟨?_, le_rfl, ?_⟩
      · have hl1_nn : (0 : ℤ) ≤ (l1 : ℤ) * (d : ℤ) := Int.mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hr1_nn : (0 : ℤ) ≤ (r1 : ℤ) * (d : ℤ) := Int.mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      · have heq : (v1 + (r1 : ℤ) * (d : ℤ)) - u1 = (v1 - u1) + (d : ℤ) * (r1 : ℤ) := by ring
        rw [heq]
        exact int_dvd_add hd1 ⟨(r1 : ℤ), rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · have hsumZ : ((G + 1 : ℕ) : ℤ) ≤ ((r1 + l2 : ℕ) : ℤ) := by exact_mod_cast hsum
        have hmul : ((G + 1 : ℕ) : ℤ) * (d : ℤ) ≤ ((r1 + l2 : ℕ) : ℤ) * (d : ℤ) := by
          nlinarith
        push_cast at hmul hgap
        linarith
      · have hr1Z : (r1 : ℤ) ≤ (G : ℤ) := by exact_mod_cast hr1
        have hmul : (r1 : ℤ) * (d : ℤ) ≤ (G : ℤ) * (d : ℤ) := by nlinarith
        have hr2_nn : (0 : ℤ) ≤ (r2 : ℤ) * (d : ℤ) := Int.mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        push_cast at hgap
        linarith
      · refine ⟨(r1 : ℤ) - ((G + 1 : ℕ) : ℤ), ?_⟩
        push_cast at hgap ⊢
        nlinarith

/-- **Theorem 3 (Zero-Gap Multiplicity Collapse 2 -> 1)**:
    When `G = 0` (no step-`d` Z-point lies strictly between the two mutually-walled edges),
    cross-intersection `1 <= p.2 + q.1` forces at least one of `S1, S2` to be empty. -/
theorem mutual_wall_gap_zero_collapses_to_mult_one
    {L R : ℕ} (S1 S2 : Finset (ℕ × ℕ))
    (hS1 : S1 ⊆ Finset.Icc 0 L ×ˢ Finset.Icc 0 0)
    (hS2 : S2 ⊆ Finset.Icc 0 0 ×ˢ Finset.Icc 0 R)
    (hCross : ∀ p ∈ S1, ∀ q ∈ S2, 1 ≤ p.2 + q.1) :
    S1 = ∅ ∨ S2 = ∅ := by
  by_cases h1 : S1.Nonempty
  · right
    rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    rcases h1 with ⟨p, hp⟩
    have hp0 : p.2 ≤ 0 := (Finset.mem_Icc.mp (Finset.mem_product.mp (hS1 hp)).2).2
    have hq0 : q.1 ≤ 0 := (Finset.mem_Icc.mp (Finset.mem_product.mp (hS2 hq)).1).2
    have hcr := hCross p hp q hq
    omega
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp h1)

/-- **Theorem 4 (Concrete Finset Cut-Point Single-Wing Quadratic & Linear Collapse)**:
    For ANY nonempty `S1 <= [0, L] x [0, G]` and `S2 <= [0, G] x [0, R]` satisfying
    pairwise cross-intersection `G + 1 <= p.2 + q.1`, there exists a cut-point
    `c in [1, G]` (`c = min_{p in S1} p.2`) such that:
      (1) `|S1| <= (L + 1)*(G + 1 - c)` and `|S2| <= c*(R + 1)`,
      (2) `|S1| + |S2| <= (L*(G - c) + c*R) + (L + G + 1)`,
      (3) `4 * (L*(G - c) + c*R) <= (max (L + G) (G + R))^2` (bounded by ONE wing!). -/
theorem cut_point_cross_intersecting_collapse
    {L G R : ℕ} (S1 S2 : Finset (ℕ × ℕ))
    (hS1 : S1 ⊆ Finset.Icc 0 L ×ˢ Finset.Icc 0 G)
    (hS2 : S2 ⊆ Finset.Icc 0 G ×ˢ Finset.Icc 0 R)
    (hNe1 : S1.Nonempty) (hNe2 : S2.Nonempty)
    (hCross : ∀ p ∈ S1, ∀ q ∈ S2, G + 1 ≤ p.2 + q.1) :
    ∃ c ∈ Finset.Icc 1 G,
      S1.card ≤ (L + 1) * (G + 1 - c) ∧
      S2.card ≤ c * (R + 1) ∧
      S1.card + S2.card ≤ (L * (G - c) + c * R) + (L + G + 1) ∧
      4 * (L * (G - c) + c * R) ≤ (max (L + G) (G + R)) ^ 2 := by
  let img1 := S1.image Prod.snd
  have himg1 : img1.Nonempty := hNe1.image Prod.snd
  let c := img1.min' himg1
  have hc_mem : c ∈ img1 := Finset.min'_mem img1 himg1
  rcases Finset.mem_image.mp hc_mem with ⟨p0, hp0, hp0_eq⟩
  have hc_le_G : c ≤ G := by
    rw [← hp0_eq]
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp (hS1 hp0)).2).2
  rcases hNe2 with ⟨q0, hq0⟩
  have hq0_le_G : q0.1 ≤ G := (Finset.mem_Icc.mp (Finset.mem_product.mp (hS2 hq0)).1).2
  have hc_ge_1 : 1 ≤ c := by
    have hcr0 := hCross p0 hp0 q0 hq0
    omega
  have hSub1 : S1 ⊆ Finset.Icc 0 L ×ˢ Finset.Icc c G := by
    intro p hp
    rcases Finset.mem_product.mp (hS1 hp) with ⟨hpL, hpG⟩
    have hmin : c ≤ p.2 := Finset.min'_le img1 p.2 (Finset.mem_image_of_mem Prod.snd hp)
    exact Finset.mem_product.mpr ⟨hpL, Finset.mem_Icc.mpr ⟨hmin, (Finset.mem_Icc.mp hpG).2⟩⟩
  have hSub2 : S2 ⊆ Finset.Icc (G + 1 - c) G ×ˢ Finset.Icc 0 R := by
    intro q hq
    rcases Finset.mem_product.mp (hS2 hq) with ⟨hqG, hqR⟩
    have hcr := hCross p0 hp0 q hq
    have hq_lo : G + 1 - c ≤ q.1 := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq_lo, (Finset.mem_Icc.mp hqG).2⟩, hqR⟩
  have hCard1 : S1.card ≤ (L + 1) * (G + 1 - c) := by
    calc S1.card
        ≤ (Finset.Icc 0 L ×ˢ Finset.Icc c G).card := Finset.card_le_card hSub1
      _ = (Finset.Icc 0 L).card * (Finset.Icc c G).card := Finset.card_product _ _
      _ = (L + 1) * (G + 1 - c) := by
          rw [Nat.card_Icc, Nat.card_Icc]
          simp
  have hCard2 : S2.card ≤ c * (R + 1) := by
    calc S2.card
        ≤ (Finset.Icc (G + 1 - c) G ×ˢ Finset.Icc 0 R).card := Finset.card_le_card hSub2
      _ = (Finset.Icc (G + 1 - c) G).card * (Finset.Icc 0 R).card := Finset.card_product _ _
      _ = c * (R + 1) := by
          rw [Nat.card_Icc, Nat.card_Icc]
          have hleft : G + 1 - (G + 1 - c) = c := by omega
          rw [hleft]
          simp
  have hAlgSum : (L + 1) * (G + 1 - c) + c * (R + 1) = (L * (G - c) + c * R) + (L + G + 1) := by
    let d := G - c
    have hd_eq : G - c = d := rfl
    have hG1 : G + 1 - c = d + 1 := by omega
    have hG : G = c + d := by omega
    rw [hG1, hd_eq, hG]
    ring
  have hQuad : 4 * (L * (G - c) + c * R) ≤ (max (L + G) (G + R)) ^ 2 := by
    let M_LR := max L R
    have hL_le : L ≤ M_LR := le_max_left L R
    have hR_le : R ≤ M_LR := le_max_right L R
    have h1 : L * (G - c) ≤ M_LR * (G - c) := Nat.mul_le_mul_right (G - c) hL_le
    have h2 : c * R ≤ c * M_LR := Nat.mul_le_mul_left c hR_le
    have hcomb : M_LR * (G - c) + c * M_LR = M_LR * G := by
      let d := G - c
      have hd_eq : G - c = d := rfl
      have hG : G = c + d := by omega
      rw [hd_eq, hG]
      ring
    have hsq0 : 4 * (L * (G - c) + c * R) ≤ (M_LR + G) ^ 2 := by
      have hle_prod : L * (G - c) + c * R ≤ M_LR * G := by omega
      calc 4 * (L * (G - c) + c * R)
          ≤ 4 * (M_LR * G) := Nat.mul_le_mul_left 4 hle_prod
        _ ≤ (M_LR + G) ^ 2 := four_mul_le_sq_nat M_LR G
    have hmax_le : M_LR + G ≤ max (L + G) (G + R) := by
      by_cases hLR : L ≤ R
      · have hM : M_LR = R := max_eq_right hLR
        have hr : G + R ≤ max (L + G) (G + R) := le_max_right (L + G) (G + R)
        omega
      · have hM : M_LR = L := max_eq_left (by omega)
        have hl : L + G ≤ max (L + G) (G + R) := le_max_left (L + G) (G + R)
        omega
    exact le_trans hsq0 (Nat.pow_le_pow_left hmax_le 2)
  exact ⟨c, Finset.mem_Icc.mpr ⟨hc_ge_1, hc_le_G⟩, hCard1, hCard2, by omega, hQuad⟩

/-! ### Bolum 2: Somut CRT AP-Araligi Kesisim Kapaliligi -/

private lemma int_dvd_of_natAbs_dvd {d : ℕ} {x : ℤ} (h : d ∣ x.natAbs) : (d : ℤ) ∣ x := by
  rcases h with ⟨k, hk⟩
  by_cases hx : 0 ≤ x
  · refine ⟨(k : ℤ), ?_⟩
    have h1 : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
    have h2 : (x.natAbs : ℤ) = (d : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linarith
  · refine ⟨-(k : ℤ), ?_⟩
    have h1 : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos (by omega)
    have h2 : (x.natAbs : ℤ) = (d : ℤ) * (k : ℤ) := by exact_mod_cast hk
    linarith

private lemma nat_dvd_natAbs_of_int_dvd {d : ℕ} {x : ℤ} (h : (d : ℤ) ∣ x) : d ∣ x.natAbs := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  have h1 : x.natAbs = ((d : ℤ) * k).natAbs := by rw [← hk]
  rw [h1, Int.natAbs_mul, Int.natAbs_natCast]

/-- **Theorem 5 (CRT AP-Interval Intersection Closure)**:
    Whenever two AP intervals of arbitrary steps `d1, d2` share at least one integer `x0`,
    their intersection is an exact AP interval anchored at `x0` with bounds
    `[max lo1 lo2, min hi1 hi2]` and step `Nat.lcm d1 d2`. -/
theorem apInterval_inter_closed_crt
    {u1 lo1 hi1 u2 lo2 hi2 x0 : ℤ} {d1 d2 : ℕ}
    (hx0_1 : IsAPInterval u1 lo1 hi1 d1 x0)
    (hx0_2 : IsAPInterval u2 lo2 hi2 d2 x0)
    (x : ℤ) :
    (IsAPInterval u1 lo1 hi1 d1 x ∧ IsAPInterval u2 lo2 hi2 d2 x) ↔
      IsAPInterval x0 (max lo1 lo2) (min hi1 hi2) (Nat.lcm d1 d2) x := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨max_le h1.1 h2.1, le_min h1.2.1 h2.2.1, ?_⟩
    have hd1_diff : (d1 : ℤ) ∣ (x - x0) := by
      have heq : x - x0 = (x - u1) - (x0 - u1) := by ring
      rw [heq]
      exact int_dvd_sub h1.2.2 hx0_1.2.2
    have hd2_diff : (d2 : ℤ) ∣ (x - x0) := by
      have heq : x - x0 = (x - u2) - (x0 - u2) := by ring
      rw [heq]
      exact int_dvd_sub h2.2.2 hx0_2.2.2
    have hlcm_nat : Nat.lcm d1 d2 ∣ (x - x0).natAbs :=
      Nat.lcm_dvd (nat_dvd_natAbs_of_int_dvd hd1_diff) (nat_dvd_natAbs_of_int_dvd hd2_diff)
    exact int_dvd_of_natAbs_dvd hlcm_nat
  · rintro ⟨hlo, hhi, hlcm⟩
    have hlcm_nat : Nat.lcm d1 d2 ∣ (x - x0).natAbs := nat_dvd_natAbs_of_int_dvd hlcm
    have hd1_diff : (d1 : ℤ) ∣ (x - x0) :=
      int_dvd_of_natAbs_dvd (Nat.dvd_trans (Nat.dvd_lcm_left d1 d2) hlcm_nat)
    have hd2_diff : (d2 : ℤ) ∣ (x - x0) :=
      int_dvd_of_natAbs_dvd (Nat.dvd_trans (Nat.dvd_lcm_right d1 d2) hlcm_nat)
    constructor
    · refine ⟨le_trans (le_max_left lo1 lo2) hlo, le_trans hhi (min_le_left hi1 hi2), ?_⟩
      have heq : x - u1 = (x - x0) + (x0 - u1) := by ring
      rw [heq]
      exact int_dvd_add hd1_diff hx0_1.2.2
    · refine ⟨le_trans (le_max_right lo1 lo2) hlo, le_trans hhi (min_le_right hi1 hi2), ?_⟩
      have heq : x - u2 = (x - x0) + (x0 - u2) := by ring
      rw [heq]
      exact int_dvd_add hd2_diff hx0_2.2.2

/-! ### Bolum 3: Somut Finset IB-1 Cift Ayrisimi ve Z-Yildizli H_2 / kK_2 Ana Kapanisi -/

/-- Exact match to `Erdos272.K3.StarredHppPro1.coveredPairs`. -/
def coveredPairs (F : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  F.biUnion (fun A => A.powersetCard 2)

/-- Exact match to `Erdos272.K3.StarredHppPro1.X_star`. -/
def X_star (F : Finset (Finset ℤ)) (c : ℤ) : Finset ℤ :=
  (F.biUnion id).erase c

/-- Exact match to `Erdos272.K3.StarredHppPro1.def_F`. -/
def def_F (F : Finset (Finset ℤ)) : ℤ :=
  (F.card : ℤ) - ((coveredPairs F).card : ℤ)

def H2_edges (W : Finset ℤ) (F_out : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  (coveredPairs F_out).filter (fun p => (p ∩ W).card = 2)

def U_WZ_pairs (W : Finset ℤ) (F_out : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  (coveredPairs F_out).filter (fun p => (p ∩ W).card = 1)

def U_ZZ_pairs (W : Finset ℤ) (F_out : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  (coveredPairs F_out).filter (fun p => (p ∩ W).card = 0)

def V_H2 (W : Finset ℤ) (F_out : Finset (Finset ℤ)) : Finset ℤ :=
  (F_out.biUnion id) ∩ W

def Z_ext (W : Finset ℤ) (F_out : Finset (Finset ℤ)) : Finset ℤ :=
  (F_out.biUnion id) \ W

/-- **Theorem 6 (Concrete IB-1 2-Hitting-Trace Pair-Budget Partition)**:
    For any outer family `F_out` with `|A cap W| = 2` for all `A in F_out`,
    `H2_edges W F_out` equals the 2-trace hypergraph `F_out.image (· cap W)` and
    `coveredPairs F_out` partitions disjointly into `H2_edges`, `U_WZ_pairs`, and `U_ZZ_pairs`. -/
theorem ib1_two_trace_coveredPairs_partition
    (W : Finset ℤ) (F_out : Finset (Finset ℤ))
    (hTrace : ∀ A ∈ F_out, (A ∩ W).card = 2) :
    H2_edges W F_out = F_out.image (fun A => A ∩ W) ∧
    (coveredPairs F_out).card =
      (H2_edges W F_out).card + (U_WZ_pairs W F_out).card + (U_ZZ_pairs W F_out).card := by
  have hH2_eq : H2_edges W F_out = F_out.image (fun A => A ∩ W) := by
    ext p
    simp only [H2_edges, coveredPairs, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hAF, hpA, hp2⟩, hpW2⟩
      have hpW_eq_p : p ∩ W = p := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hp_sub_AW : p ⊆ A ∩ W := by
        intro x hx
        have hxW : x ∈ p ∩ W := by rwa [hpW_eq_p]
        exact Finset.mem_inter.mpr ⟨hpA hx, (Finset.mem_inter.mp hxW).2⟩
      have hAW2 : (A ∩ W).card = 2 := hTrace A hAF
      have hEq : A ∩ W = p := (Finset.eq_of_subset_of_card_le hp_sub_AW (by omega)).symm
      exact ⟨A, hAF, hEq⟩
    · rintro ⟨A, hAF, rfl⟩
      have hAW2 : (A ∩ W).card = 2 := hTrace A hAF
      have hidem : (A ∩ W) ∩ W = A ∩ W := by
        ext x; simp only [Finset.mem_inter]; tauto
      exact ⟨⟨A, hAF, Finset.inter_subset_left, hAW2⟩, by rw [hidem, hAW2]⟩
  have hUnion : coveredPairs F_out =
      (H2_edges W F_out ∪ U_WZ_pairs W F_out) ∪ U_ZZ_pairs W F_out := by
    ext p
    simp only [H2_edges, U_WZ_pairs, U_ZZ_pairs, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      rcases Finset.mem_biUnion.mp hp with ⟨A, _, hpA⟩
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hpA).2
      have hle2 : (p ∩ W).card ≤ 2 := by
        have := Finset.card_le_card (Finset.inter_subset_left (s₁ := p) (s₂ := W))
        omega
      have hcases : (p ∩ W).card = 2 ∨ (p ∩ W).card = 1 ∨ (p ∩ W).card = 0 := by omega
      rcases hcases with h2 | h1 | h0
      · exact Or.inl (Or.inl ⟨hp, h2⟩)
      · exact Or.inl (Or.inr ⟨hp, h1⟩)
      · exact Or.inr ⟨hp, h0⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hDisj1 : Disjoint (H2_edges W F_out) (U_WZ_pairs W F_out) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have c1 := (Finset.mem_filter.mp h1).2
    have c2 := (Finset.mem_filter.mp h2).2
    omega
  have hDisj2 : Disjoint (H2_edges W F_out ∪ U_WZ_pairs W F_out) (U_ZZ_pairs W F_out) := by
    rw [Finset.disjoint_left]
    intro p h12 h0
    have c0 := (Finset.mem_filter.mp h0).2
    rcases Finset.mem_union.mp h12 with h2 | h1
    · have c2 := (Finset.mem_filter.mp h2).2; omega
    · have c1 := (Finset.mem_filter.mp h1).2; omega
  have hCard : (coveredPairs F_out).card =
      (H2_edges W F_out).card + (U_WZ_pairs W F_out).card + (U_ZZ_pairs W F_out).card := by
    conv_lhs => rw [hUnion]
    rw [Finset.card_union_of_disjoint hDisj2, Finset.card_union_of_disjoint hDisj1]
  exact ⟨hH2_eq, hCard⟩

private lemma card_biUnion_id_eq_two_mul {E : Finset (Finset ℤ)}
    (hcard2 : ∀ e ∈ E, e.card = 2)
    (hdisj : ∀ e1 ∈ E, ∀ e2 ∈ E, e1 ≠ e2 → Disjoint e1 e2) :
    (E.biUnion id).card = 2 * E.card := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e0 E he0 ih =>
    rw [Finset.biUnion_insert, id_eq]
    have hd : Disjoint e0 (E.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro e he
      exact hdisj e0 (Finset.mem_insert_self e0 E) e (Finset.mem_insert_of_mem he)
        (fun h => he0 (h ▸ he))
    have he0_card : e0.card = 2 := hcard2 e0 (Finset.mem_insert_self e0 E)
    have hih := ih (fun e he => hcard2 e (Finset.mem_insert_of_mem he))
      (fun e1 h1 e2 h2 hne => hdisj e1 (Finset.mem_insert_of_mem h1)
        e2 (Finset.mem_insert_of_mem h2) hne)
    rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem he0]
    omega

/-- **Theorem 7 (Unconditional Z-Starred IB-1 General-H_2 Master Bound)**:
    For ANY nonempty 2-trace outer family `F_out` starred at an exterior vertex `c notin W`,
    combining the exact 3-way `coveredPairs` partition with Module 1's
    `starred_hpp_two_mul_def_le_neg_X` (`2 * def_F F_out <= -|X_star F_out c|`) proves:
    `3 <= A.card` for every `A in F_out`, `1 <= |Z_ext|`, and
    `2 * |F_out| + |V_H2| + (|Z_ext| - 1) <= 2 * |H2_edges| + 2 * (|U_ZZ| + |U_WZ|)`
    without any AP-only, divisor, or span assumptions. -/
theorem z_starred_ib1_h2_general_bound
    (W : Finset ℤ) (F_out : Finset (Finset ℤ)) (c : ℤ)
    (hcW : c ∉ W)
    (hTrace : ∀ A ∈ F_out, (A ∩ W).card = 2)
    (hStarC : ∀ A ∈ F_out, c ∈ A)
    (hNe : F_out.Nonempty)
    (hStarHpp : (∀ A ∈ F_out, c ∈ A ∧ 3 ≤ A.card) →
      2 * def_F F_out ≤ -((X_star F_out c).card : ℤ)) :
    (∀ A ∈ F_out, 3 ≤ A.card) ∧
    1 ≤ (Z_ext W F_out).card ∧
    2 * F_out.card + (V_H2 W F_out).card + ((Z_ext W F_out).card - 1) ≤
      2 * (H2_edges W F_out).card +
      2 * ((U_ZZ_pairs W F_out).card + (U_WZ_pairs W F_out).card) := by
  have hCard3 : ∀ A ∈ F_out, 3 ≤ A.card := by
    intro A hAF
    have hcA : c ∈ A := hStarC A hAF
    have hsub : A ∩ W ⊆ A.erase c := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxW⟩
      exact Finset.mem_erase.mpr ⟨fun hxc => hcW (hxc ▸ hxW), hxA⟩
    have h2 : 2 ≤ (A.erase c).card := by
      rw [← hTrace A hAF]
      exact Finset.card_le_card hsub
    have her : (A.erase c).card + 1 = A.card := Finset.card_erase_add_one hcA
    omega
  have hDef := hStarHpp (fun A hA => ⟨hStarC A hA, hCard3 A hA⟩)
  have hPart := (ib1_two_trace_coveredPairs_partition W F_out hTrace).2
  rcases hNe with ⟨A0, hA0⟩
  have hcUnion : c ∈ F_out.biUnion id := Finset.mem_biUnion.mpr ⟨A0, hA0, hStarC A0 hA0⟩
  have hcZ : c ∈ Z_ext W F_out := Finset.mem_sdiff.mpr ⟨hcUnion, hcW⟩
  have hZpos : 1 ≤ (Z_ext W F_out).card := Finset.card_pos.mpr ⟨c, hcZ⟩
  have hVZ_union : V_H2 W F_out ∪ Z_ext W F_out = F_out.biUnion id := by
    ext x
    simp only [V_H2, Z_ext, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hxW : x ∈ W <;> simp [hxW]
  have hVZ_disj : Disjoint (V_H2 W F_out) (Z_ext W F_out) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hUnionCard : (F_out.biUnion id).card = (V_H2 W F_out).card + (Z_ext W F_out).card := by
    rw [← hVZ_union, Finset.card_union_of_disjoint hVZ_disj]
  have hXCard : (X_star F_out c).card + 1 = (F_out.biUnion id).card :=
    Finset.card_erase_add_one hcUnion
  unfold def_F at hDef
  refine ⟨hCard3, hZpos, ?_⟩
  omega

/-- **Theorem 8 (Unconditional Z-Starred kK_2 IB-1 Closure for ALL k >= 0)**:
    Whenever the 2-trace hypergraph `H2_edges W F_out` is a matching (`kK_2`: pairwise
    disjoint 2-edges in `W`), `|V_H2| = 2 * |H2_edges|` cancels `2 * |H2_edges|` identically,
    yielding BOTH the sharpened excess bound
    `F_out.Nonempty -> 2 * |F_out| + (|Z_ext| - 1) <= 2 * (|U_ZZ| + |U_WZ|)`
    AND the unconditional IB-1 budget inequality
    `|F_out| <= |U_ZZ_pairs W F_out| + |U_WZ_pairs W F_out|`
    for ALL matching sizes `k >= 0`, arbitrary steps, and arbitrary AP + non-AP members. -/
theorem z_starred_ib1_kk2_unconditional_closure
    (W : Finset ℤ) (F_out : Finset (Finset ℤ)) (c : ℤ)
    (hcW : c ∉ W)
    (hTrace : ∀ A ∈ F_out, (A ∩ W).card = 2)
    (hMatching : ∀ e1 ∈ H2_edges W F_out, ∀ e2 ∈ H2_edges W F_out, e1 ≠ e2 → Disjoint e1 e2)
    (hStarC : ∀ A ∈ F_out, c ∈ A)
    (hStarHpp : (∀ A ∈ F_out, c ∈ A ∧ 3 ≤ A.card) →
      2 * def_F F_out ≤ -((X_star F_out c).card : ℤ)) :
    (V_H2 W F_out).card = 2 * (H2_edges W F_out).card ∧
    (F_out.Nonempty →
      2 * F_out.card + ((Z_ext W F_out).card - 1) ≤
        2 * ((U_ZZ_pairs W F_out).card + (U_WZ_pairs W F_out).card)) ∧
    F_out.card ≤ (U_ZZ_pairs W F_out).card + (U_WZ_pairs W F_out).card := by
  have hH2_img := (ib1_two_trace_coveredPairs_partition W F_out hTrace).1
  have hVH2_eq : V_H2 W F_out = (H2_edges W F_out).biUnion id := by
    ext x
    rw [hH2_img]
    simp only [V_H2, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨⟨A, hAF, hxA⟩, hxW⟩
      exact ⟨A ∩ W, ⟨A, hAF, rfl⟩, Finset.mem_inter.mpr ⟨hxA, hxW⟩⟩
    · rintro ⟨e, ⟨A, hAF, rfl⟩, hxe⟩
      rcases Finset.mem_inter.mp hxe with ⟨hxA, hxW⟩
      exact ⟨⟨A, hAF, hxA⟩, hxW⟩
  have hEdgeCard2 : ∀ e ∈ H2_edges W F_out, e.card = 2 := by
    intro e he
    rw [hH2_img] at he
    rcases Finset.mem_image.mp he with ⟨A, hAF, rfl⟩
    exact hTrace A hAF
  have hV_two_H2 : (V_H2 W F_out).card = 2 * (H2_edges W F_out).card := by
    rw [hVH2_eq]
    exact card_biUnion_id_eq_two_mul hEdgeCard2 hMatching
  refine ⟨hV_two_H2, ?_, ?_⟩
  · intro hNe
    have hGen := (z_starred_ib1_h2_general_bound W F_out c hcW hTrace hStarC hNe hStarHpp).2.2
    omega
  · by_cases hNe : F_out.Nonempty
    · have hGen := (z_starred_ib1_h2_general_bound W F_out c hcW hTrace hStarC hNe hStarHpp).2.2
      omega
    · have hEmpty : F_out = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
      rw [hEmpty, Finset.card_empty]
      exact Nat.zero_le _

#print axioms single_M_bridge_counterexample_300_299_300
#print axioms concrete_interval_cross_inter_iff_gap_sum
#print axioms mutual_wall_gap_zero_collapses_to_mult_one
#print axioms cut_point_cross_intersecting_collapse
#print axioms apInterval_inter_closed_crt
#print axioms ib1_two_trace_coveredPairs_partition
#print axioms z_starred_ib1_h2_general_bound
#print axioms z_starred_ib1_kk2_unconditional_closure

end Erdos272K3IB1kK2CutPointZStarredBridge
