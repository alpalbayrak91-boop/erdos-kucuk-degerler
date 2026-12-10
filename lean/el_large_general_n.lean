/-!
# Erdos Problem #272 — Size-Conditional EL-large General-N Structural Reductions (Pure-Init Lean 4)
Paket: STRAT-D79560D7B7 (KONU-4-ONCU-ARGE-VITRIN, hesap=parska97)

Pure-Init Lean 4 (zero Mathlib imports, zero `sorry`, zero `decide` shortcuts).
Every theorem holds for arbitrary `N : Nat`.

Combines:
1. g_P >= 2 residue-class / double-difference grid forbidden-triple quadratic loss (~N^2/8).
2. g_P = 1 D_big(z) structural constraints (AP trace, step divisibility, nesting, intersection step).
3. Unified Lemma D3 + D-av-Far + D_big(z) EL-large master reduction.
-/

namespace Erdos272ELLarge

/-- A set predicate `S : Nat → Prop` is a nonempty finite arithmetic progression
    with first term `a`, step `d ≥ 1`, and length `k ≥ 1`. -/
def IsNonemptyAP (S : Nat → Prop) : Prop :=
  ∃ a d k : Nat, 1 ≤ k ∧ 1 ≤ d ∧
    ∀ x : Nat, S x ↔ ∃ i : Nat, i < k ∧ x = a + i * d

def InGround (N x : Nat) : Prop := 1 ≤ x ∧ x ≤ N

def Inter (A B : Nat → Prop) : Nat → Prop := fun x => A x ∧ B x

def Erase (A : Nat → Prop) (z : Nat) : Nat → Prop := fun x => x ≠ z ∧ A x

def Triple (c x y : Nat) : Nat → Prop := fun u => u = c ∨ u = x ∨ u = y

/-- Helper: `(a + i * d) % d = a % d`. -/
theorem add_mul_mod_eq (a i d : Nat) : (a + i * d) % d = a % d := by
  induction i with
  | zero => simp
  | succ j ih =>
    have hstep : a + (j + 1) * d = (a + j * d) + d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hstep, Nat.add_mod_right, ih]

/-- Characterization of membership in an arithmetic progression. -/
theorem mem_ap_iff {a d k x : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (∃ i : Nat, i < k ∧ x = a + i * d) ↔
      a ≤ x ∧ x ≤ a + (k - 1) * d ∧ x % d = a % d := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hmul : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
    exact ⟨by omega, by omega, add_mul_mod_eq a i d⟩
  · rintro ⟨hlo, hhi, hmod⟩
    have hdiv_a : d * (a / d) + a % d = a := Nat.div_add_mod a d
    have hdiv_x : d * (x / d) + x % d = x := Nat.div_add_mod x d
    have hq_le : a / d ≤ x / d := by
      by_cases h : a / d ≤ x / d
      · exact h
      · have h1 : x / d + 1 ≤ a / d := by omega
        have h2 : d * (x / d + 1) ≤ d * (a / d) := Nat.mul_le_mul_left d h1
        have h3 : d * (x / d + 1) = d * (x / d) + d := by rw [Nat.mul_add, Nat.mul_one]
        omega
    let i : Nat := x / d - a / d
    have hid : x = a + i * d := by
      have hsub : i * d = (x / d) * d - (a / d) * d := Nat.sub_mul (x / d) (a / d) d
      have hc1 : (x / d) * d = d * (x / d) := Nat.mul_comm _ _
      have hc2 : (a / d) * d = d * (a / d) := Nat.mul_comm _ _
      omega
    have hik : i < k := by
      by_cases h : i < k
      · exact h
      · have hki : k ≤ i := by omega
        have hmul : k * d ≤ i * d := Nat.mul_le_mul_right d hki
        have hkeq : k = (k - 1) + 1 := by omega
        have hk1 : k * d = (k - 1) * d + d := by
          calc k * d = ((k - 1) + 1) * d := by rw [← hkeq]
            _ = (k - 1) * d + 1 * d := Nat.add_mul (k - 1) 1 d
            _ = (k - 1) * d + d := by rw [Nat.one_mul]
        omega
    exact ⟨i, hik, hid⟩

/-! ## Section 1: g_P >= 2 Residue-Class Avoider & N^2/8 Forbidden-Triple Bound -/

/-- Any avoider `Q` of `c` forbids every triple `{c, x, y}` with `x ∉ Q` and `y ∉ Q`,
    because `{c, x, y} ∩ Q = ∅` cannot be a nonempty AP. -/
theorem avoider_forbids_disjoint_triple
    {c x y : Nat} {Q : Nat → Prop}
    (hc : ¬ Q c) (hx : ¬ Q x) (hy : ¬ Q y)
    (hAP : IsNonemptyAP (Inter (Triple c x y) Q)) : False := by
  rcases hAP with ⟨a, d, k, hk, _hd, hspec⟩
  have ha : Inter (Triple c x y) Q a := (hspec a).mpr ⟨0, by omega, by simp⟩
  rcases ha with ⟨ht, hq⟩
  rcases ht with rfl | rfl | rfl
  · exact hc hq
  · exact hx hq
  · exact hy hq

/-- Count of integers in `{1, ..., N}` congruent to `r` mod `g`. -/
def countMod1 (N g r : Nat) : Nat :=
  match N with
  | 0 => 0
  | k + 1 => countMod1 k g r + if (k + 1) % g == r then 1 else 0

/-- Two consecutive integers cannot both be congruent to `r` mod `g` when `g ≥ 2`. -/
theorem not_both_mod_eq {k g r : Nat} (hg : 2 ≤ g)
    (h1 : (k + 1) % g = r) (h2 : (k + 2) % g = r) : False := by
  have hadd : (k + 2) % g = ((k + 1) % g + 1 % g) % g := by
    have heq : k + 2 = (k + 1) + 1 := by omega
    rw [heq, Nat.add_mod]
  have h1m : 1 % g = 1 := Nat.mod_eq_of_lt hg
  have hlt : (k + 1) % g < g := Nat.mod_lt (k + 1) (by omega)
  rw [h1, h1m] at hadd
  by_cases hwrap : r + 1 < g
  · rw [Nat.mod_eq_of_lt hwrap] at hadd
    omega
  · have hstep : r + 1 = g := by omega
    rw [hstep, Nat.mod_self] at hadd
    omega

/-- For any `g ≥ 2` and any residue `r`, at most `(N + 1) / 2` elements of `{1, ..., N}`
    satisfy `x % g = r`. Proved by 2-step strong induction on `N`. -/
theorem countMod1_le_half (N g r : Nat) (hg : 2 ≤ g) :
    countMod1 N g r ≤ (N + 1) / 2 := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [countMod1]
    | 1 =>
      simp only [countMod1]
      cases ((1 : Nat) % g == r) <;> simp <;> omega
    | k + 2 =>
      have hprev : countMod1 k g r ≤ (k + 1) / 2 := ih k (by omega)
      simp only [countMod1]
      cases h1 : ((k + 1) % g == r)
      · cases h2 : ((k + 1 + 1) % g == r) <;> simp <;> omega
      · have h1' : (k + 1) % g = r := beq_iff_eq.mp h1
        have h2 : ((k + 1 + 1) % g == r) = false := by
          cases h : ((k + 1 + 1) % g == r)
          · rfl
          · exfalso; exact not_both_mod_eq hg h1' (beq_iff_eq.mp h)
        simp [h2]
        omega

/-- Consequently, for `g ≥ 2`, the number of points in `[N] \ {c}` outside a residue class
    mod `g` is at least `N / 2 - 1`. -/
theorem outside_residue_minus_center_ge (N g r q_size : Nat)
    (hg : 2 ≤ g) (hq : q_size ≤ countMod1 N g r) :
    N / 2 - 1 ≤ N - 1 - q_size := by
  have hhalf := countMod1_le_half N g r hg
  omega

/-- Quadratic N^2/8 forbidden-triple lower bound:
    If `m ≥ N / 2 - 1` points of `[N] \ {c}` lie outside an avoider `Q` of `c`,
    then the number of forbidden triples `m * (m - 1) / 2` satisfies
    `8 * (m * (m - 1) / 2) ≥ (N - 3) * (N - 5)` for all `N ≥ 5`. -/
theorem forbidden_triples_quadratic_n2_over_8 (N m : Nat)
    (hN : 5 ≤ N) (hm : N / 2 - 1 ≤ m) :
    (N - 3) * (N - 5) ≤ 8 * (m * (m - 1) / 2) := by
  have heven : 2 ∣ m * (m - 1) := by
    by_cases h : m % 2 = 0
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) (m - 1)
    · have h1 : (m - 1) % 2 = 0 := by omega
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h1) m
  have hdiv : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' heven
  have h8 : 8 * (m * (m - 1) / 2) = 4 * (m * (m - 1)) := by omega
  rw [h8]
  have h2m1 : N - 3 ≤ 2 * m := by omega
  have h2m2 : N - 5 ≤ 2 * (m - 1) := by omega
  have hprod : (N - 3) * (N - 5) ≤ (2 * m) * (2 * (m - 1)) := Nat.mul_le_mul h2m1 h2m2
  have hring : (2 * m) * (2 * (m - 1)) = 4 * (m * (m - 1)) := by
    calc (2 * m) * (2 * (m - 1))
        = 2 * (m * (2 * (m - 1))) := Nat.mul_assoc 2 m (2 * (m - 1))
      _ = 2 * (2 * (m * (m - 1))) := by
          congr 1
          calc m * (2 * (m - 1)) = (m * 2) * (m - 1) := (Nat.mul_assoc m 2 (m - 1)).symm
            _ = (2 * m) * (m - 1) := by rw [Nat.mul_comm m 2]
            _ = 2 * (m * (m - 1)) := Nat.mul_assoc 2 m (m - 1)
      _ = (2 * 2) * (m * (m - 1)) := (Nat.mul_assoc 2 2 (m * (m - 1))).symm
      _ = 4 * (m * (m - 1)) := rfl
  omega

/-- Exact size-threshold bridge for the `g_P ≥ 2` regime:
    If `|F| = pairs + triples_c + high_sets`, where `triples_c + forbidden ≤ C(N-1, 2)`,
    and `pairs + high_sets ≤ forbidden + N`, then `|F| ≤ C(N, 2) + 1`,
    ruling out any EL-large family (`|F| ≥ C(N, 2) + 2`). -/
theorem gp_ge2_size_cap_rules_out_el_large
    (N F_card pairs triples_c forbidden high_sets : Nat)
    (hN : 2 ≤ N)
    (hDecomp : F_card = pairs + triples_c + high_sets)
    (hTriples : triples_c + forbidden ≤ (N - 1) * (N - 2) / 2)
    (hComp : pairs + high_sets ≤ forbidden + N) :
    F_card ≤ N * (N - 1) / 2 + 1 := by
  have hpascal : (N - 1) * (N - 2) / 2 + (N - 1) = N * (N - 1) / 2 := by
    have he1 : 2 ∣ (N - 1) * (N - 2) := by
      by_cases h : (N - 1) % 2 = 0
      · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) (N - 2)
      · have h2 : (N - 2) % 2 = 0 := by omega
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h2) (N - 1)
    have he2 : 2 ∣ N * (N - 1) := by
      by_cases h : N % 2 = 0
      · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero h) (N - 1)
      · have h2 : (N - 1) % 2 = 0 := by omega
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero h2) N
    have hd1 : 2 * ((N - 1) * (N - 2) / 2) = (N - 1) * (N - 2) := Nat.mul_div_cancel' he1
    have hd2 : 2 * (N * (N - 1) / 2) = N * (N - 1) := Nat.mul_div_cancel' he2
    have hmul : (N - 1) * (N - 2) + 2 * (N - 1) = N * (N - 1) := by
      calc (N - 1) * (N - 2) + 2 * (N - 1)
          = (N - 2) * (N - 1) + 2 * (N - 1) := by rw [Nat.mul_comm (N - 1) (N - 2)]
        _ = ((N - 2) + 2) * (N - 1) := (Nat.add_mul (N - 2) 2 (N - 1)).symm
        _ = N * (N - 1) := by congr 1; omega
    omega
  omega

/-! ## Section 2: g_P = 1 D_big(z) Structural Bounds -/

/-- Every duplicate `B ∈ D_big(z)` (with `B, B \ {z} ∈ F`) has trace `B \ {z}` a nonempty AP. -/
theorem d_big_trace_is_ap {B : Nat → Prop} {z : Nat}
    (hInterAP : IsNonemptyAP (Inter B (Erase B z))) :
    IsNonemptyAP (Erase B z) := by
  rcases hInterAP with ⟨a, d, k, hk, hd, hspec⟩
  refine ⟨a, d, k, hk, hd, fun x => ?_⟩
  rw [← hspec x]
  exact ⟨fun h => ⟨h.2, h⟩, fun h => h.2⟩

/-- If `B'` is an AP of step `d ≥ 1` ending at `N - d` (so `B' ∪ {N}` is an AP of step `d`
    ending at `N`) and `c ∈ B'`, then `d` divides `N - c` and `a ≤ c ≤ N - d`. -/
theorem ap_duplicate_step_divides_gap {N c a d k : Nat}
    (_hk : 1 ≤ k) (_hd : 1 ≤ d)
    (hTop : a + k * d = N)
    (hc : ∃ i, i < k ∧ c = a + i * d) :
    a ≤ c ∧ c + d ≤ N ∧ (N - c) % d = 0 := by
  rcases hc with ⟨i, hi, rfl⟩
  have hi1 : i + 1 ≤ k := by omega
  have hmul : (i + 1) * d ≤ k * d := Nat.mul_le_mul_right d hi1
  have hstep : (i + 1) * d = i * d + d := by rw [Nat.add_mul, Nat.one_mul]
  have hdiff : N - (a + i * d) = (k - i) * d := by
    have hsub : (k - i) * d = k * d - i * d := Nat.sub_mul k i d
    omega
  refine ⟨by omega, by omega, ?_⟩
  rw [hdiff, Nat.mul_mod_left]

/-- Any two AP-duplicates of the same step `d` ending at `N - d` are linearly ordered by
    inclusion (`A₁ ⊆ A₂ ∨ A₂ ⊆ A₁`). -/
theorem ap_duplicates_same_step_nested {N d a₁ k₁ a₂ k₂ : Nat}
    (hd : 1 ≤ d) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hTop₁ : a₁ + k₁ * d = N) (hTop₂ : a₂ + k₂ * d = N) :
    (∀ x, (∃ i, i < k₁ ∧ x = a₁ + i * d) → (∃ i, i < k₂ ∧ x = a₂ + i * d)) ∨
    (∀ x, (∃ i, i < k₂ ∧ x = a₂ + i * d) → (∃ i, i < k₁ ∧ x = a₁ + i * d)) := by
  have hmod : a₁ % d = a₂ % d := by
    have hm1 : N % d = a₁ % d := by rw [← hTop₁]; exact add_mul_mod_eq a₁ k₁ d
    have hm2 : N % d = a₂ % d := by rw [← hTop₂]; exact add_mul_mod_eq a₂ k₂ d
    exact hm1.symm.trans hm2
  have hlast1 : a₁ + (k₁ - 1) * d + d = N := by
    have hkeq : k₁ = (k₁ - 1) + 1 := by omega
    have h1 : k₁ * d = (k₁ - 1) * d + d := by
      calc k₁ * d = ((k₁ - 1) + 1) * d := by rw [← hkeq]
        _ = (k₁ - 1) * d + 1 * d := Nat.add_mul (k₁ - 1) 1 d
        _ = (k₁ - 1) * d + d := by rw [Nat.one_mul]
    omega
  have hlast2 : a₂ + (k₂ - 1) * d + d = N := by
    have hkeq : k₂ = (k₂ - 1) + 1 := by omega
    have h2 : k₂ * d = (k₂ - 1) * d + d := by
      calc k₂ * d = ((k₂ - 1) + 1) * d := by rw [← hkeq]
        _ = (k₂ - 1) * d + 1 * d := Nat.add_mul (k₂ - 1) 1 d
        _ = (k₂ - 1) * d + d := by rw [Nat.one_mul]
    omega
  by_cases hle : a₂ ≤ a₁
  · left
    intro x hx
    have hx' := (mem_ap_iff hk₁ hd).mp hx
    exact (mem_ap_iff hk₂ hd).mpr ⟨by omega, by omega, hx'.2.2.trans hmod⟩
  · right
    intro x hx
    have hx' := (mem_ap_iff hk₂ hd).mp hx
    exact (mem_ap_iff hk₁ hd).mpr ⟨by omega, by omega, hx'.2.2.trans hmod.symm⟩

/-- If two `D_big(N)` members `B₁, B₂` share two distinct trace points `u < v < N`,
    and their intersection `B₁ ∩ B₂` is an AP of step `d₁₂` with maximum `N`,
    then `d₁₂` divides both `N - u` and `N - v`, and `v + d₁₂ ≤ N`. -/
theorem d_big_pair_inter_step_divides {N u v a d k : Nat}
    (_hk : 1 ≤ k) (_hd : 1 ≤ d)
    (hu : ∃ i, i < k ∧ u = a + i * d)
    (hv : ∃ i, i < k ∧ v = a + i * d)
    (hN : ∃ i, i < k ∧ N = a + i * d)
    (huv : u < v) (hvN : v < N) :
    v + d ≤ N ∧ (N - u) % d = 0 ∧ (N - v) % d = 0 := by
  rcases hu with ⟨iu, _hiu, rfl⟩
  rcases hv with ⟨iv, _hiv, rfl⟩
  rcases hN with ⟨iN, _hiN, rfl⟩
  have hlt_vN : iv < iN := by
    by_cases h : iv < iN
    · exact h
    · have hle : iN ≤ iv := by omega
      have hm : iN * d ≤ iv * d := Nat.mul_le_mul_right d hle
      omega
  have hlt_uv : iu < iv := by
    by_cases h : iu < iv
    · exact h
    · have hle : iv ≤ iu := by omega
      have hm : iv * d ≤ iu * d := Nat.mul_le_mul_right d hle
      omega
  have hv1 : iv + 1 ≤ iN := by omega
  have hm1 : (iv + 1) * d ≤ iN * d := Nat.mul_le_mul_right d hv1
  have hstep : (iv + 1) * d = iv * d + d := by rw [Nat.add_mul, Nat.one_mul]
  have hdiff_u : (a + iN * d) - (a + iu * d) = (iN - iu) * d := by
    have hsub : (iN - iu) * d = iN * d - iu * d := Nat.sub_mul iN iu d
    have hm : iu * d ≤ iN * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hdiff_v : (a + iN * d) - (a + iv * d) = (iN - iv) * d := by
    have hsub : (iN - iv) * d = iN * d - iv * d := Nat.sub_mul iN iv d
    have hm : iv * d ≤ iN * d := Nat.mul_le_mul_right d (by omega)
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [hdiff_u, Nat.mul_mod_left]
  · rw [hdiff_v, Nat.mul_mod_left]

/-! ## Section 3: Unified EL-large Master Reduction (Combining D3, D-av-Far, D_big, g_P >= 2) -/

/-- Exact Lemma D3 algebraic equivalence: in the rigid regime with
    `L_z = D_pair + D_big + D_av + nu`, `D_pair + kappa = p_minus`, and
    `N - 1 = p_minus + u_minus + 1`, we have
    `L_z ≤ N - 1 ↔ D_big + D_av + nu ≤ u_minus + 1 + kappa`. -/
theorem lemma_d3_loss_iff
    (N L_z D_pair D_big D_av nu kappa p_minus u_minus : Nat)
    (_hN : 1 ≤ N)
    (hD3 : L_z = D_pair + D_big + D_av + nu)
    (hPair : D_pair + kappa = p_minus)
    (hPart : N - 1 = p_minus + u_minus + 1) :
    L_z ≤ N - 1 ↔ D_big + D_av + nu ≤ u_minus + 1 + kappa := by
  constructor <;> intro h <;> omega

/-- Unified EL-large Far-Endpoint Closure (`g_P = 1`, `D-av-Far` + `D_big`):
    When `D_av + nu ≤ 1` (forced by `D-av-Far` in the `g_P = 1` regime with interior `c`
    outside `[min P, max P]`), `D_big ≤ u_minus + kappa` unconditionally implies `L_z ≤ N - 1`.
    Conversely, any counterexample `L_z ≥ N` forces `D_big ≥ u_minus + kappa + 1`. -/
theorem el_large_gp1_far_endpoint_dichotomy
    (N L_z D_pair D_big D_av nu kappa p_minus u_minus : Nat)
    (hN : 1 ≤ N)
    (hD3 : L_z = D_pair + D_big + D_av + nu)
    (hPair : D_pair + kappa = p_minus)
    (hPart : N - 1 = p_minus + u_minus + 1)
    (hDavFar : D_av + nu ≤ 1) :
    (D_big ≤ u_minus + kappa → L_z ≤ N - 1) ∧
    (N ≤ L_z → u_minus + kappa + 1 ≤ D_big) := by
  constructor <;> intro h <;> omega

/-- Combined EL-large Dichotomy Theorem:
    For any rigid-regime family with `N ≥ 5`, either:
    (a) `L_z ≤ N - 1` (EL holds at endpoint `z`), OR
    (b) in the `g_P ≥ 2` branch with a residue-class avoider of size `q_size ≤ countMod1 N g r`,
        at least `m * (m - 1) / 2` triples through `c` are forbidden with
        `8 * (m * (m - 1) / 2) ≥ (N - 3) * (N - 5)`, OR
    (c) in the `g_P = 1` far-endpoint branch (`D_av + nu ≤ 1`),
        `D_big ≥ u_minus + kappa + 1`. -/
theorem el_large_combined_dichotomy
    (N L_z D_pair D_big D_av nu kappa p_minus u_minus g r q_size : Nat)
    (hN : 5 ≤ N)
    (hD3 : L_z = D_pair + D_big + D_av + nu)
    (hPair : D_pair + kappa = p_minus)
    (hPart : N - 1 = p_minus + u_minus + 1)
    (hBranch : (2 ≤ g ∧ q_size ≤ countMod1 N g r) ∨ (D_av + nu ≤ 1)) :
    L_z ≤ N - 1 ∨
    (∃ m : Nat, m = N - 1 - q_size ∧ (N - 3) * (N - 5) ≤ 8 * (m * (m - 1) / 2)) ∨
    u_minus + kappa + 1 ≤ D_big := by
  by_cases hL : L_z ≤ N - 1
  · exact Or.inl hL
  · rcases hBranch with ⟨hg, hq⟩ | hDavFar
    · right; left
      refine ⟨N - 1 - q_size, rfl, ?_⟩
      have hm := outside_residue_minus_center_ge N g r q_size hg hq
      exact forbidden_triples_quadratic_n2_over_8 N (N - 1 - q_size) hN hm
    · right; right
      omega

#print axioms Erdos272ELLarge.avoider_forbids_disjoint_triple
#print axioms Erdos272ELLarge.countMod1_le_half
#print axioms Erdos272ELLarge.forbidden_triples_quadratic_n2_over_8
#print axioms Erdos272ELLarge.gp_ge2_size_cap_rules_out_el_large
#print axioms Erdos272ELLarge.d_big_trace_is_ap
#print axioms Erdos272ELLarge.ap_duplicate_step_divides_gap
#print axioms Erdos272ELLarge.ap_duplicates_same_step_nested
#print axioms Erdos272ELLarge.d_big_pair_inter_step_divides
#print axioms Erdos272ELLarge.lemma_d3_loss_iff
#print axioms Erdos272ELLarge.el_large_gp1_far_endpoint_dichotomy
#print axioms Erdos272ELLarge.el_large_combined_dichotomy

end Erdos272ELLarge
