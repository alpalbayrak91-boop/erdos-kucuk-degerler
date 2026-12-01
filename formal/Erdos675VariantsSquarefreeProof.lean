import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos675

def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

theorem dvd_sub_of_dvd {m x y : ℕ} (hx : m ∣ x) (hy : m ∣ y) : m ∣ x - y := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a - b, (Nat.mul_sub_left_distrib m a b).symm⟩

theorem not_dvd_factorial_of_lt {p : ℕ} (hp : Nat.Prime p) :
    ∀ k : ℕ, k < p → ¬ p ∣ k.factorial
  | 0, _, hdvd => by
    have h1 : p ≤ 1 := Nat.le_of_dvd (by omega) hdvd
    have h2 : 2 ≤ p := hp.two_le
    omega
  | k + 1, hlt, hdvd => by
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have hle : p ≤ k + 1 := Nat.le_of_dvd (by omega) h1
      omega
    · exact not_dvd_factorial_of_lt hp k (by omega) h2

theorem div_mul_pred_le_div_sub_div (K m : ℕ) (hm : 2 ≤ m) :
    K / ((m - 1) * m) ≤ K / (m - 1) - K / m := by
  have hm1 : 0 < m - 1 := by omega
  have hm0 : 0 < m := by omega
  have h_le : K / m ≤ K / (m - 1) := Nat.div_le_div_left (by omega) hm1
  suffices h : (K / ((m - 1) * m) + K / m) * (m - 1) ≤ K by
    have hdiv := (Nat.le_div_iff_mul_le hm1).mpr h
    omega
  have h_mul : (K / ((m - 1) * m) + K / m) * (m - 1) * m ≤ K * m := by
    have h1 : K / ((m - 1) * m) * ((m - 1) * m) ≤ K := Nat.div_mul_le_self K ((m - 1) * m)
    have h2 : K / m * m ≤ K := Nat.div_mul_le_self K m
    have h3 : (K / m * m) * (m - 1) ≤ K * (m - 1) := Nat.mul_le_mul_right (m - 1) h2
    calc
      (K / ((m - 1) * m) + K / m) * (m - 1) * m
          = K / ((m - 1) * m) * ((m - 1) * m) + (K / m * m) * (m - 1) := by ring
      _ ≤ K + K * (m - 1) := Nat.add_le_add h1 h3
      _ = K * m := by
        have h_one : 1 + (m - 1) = m := by omega
        calc K + K * (m - 1) = K * (1 + (m - 1)) := by ring
        _ = K * m := by rw [h_one]
  exact Nat.le_of_mul_le_mul_right h_mul hm0

theorem sum_telesc_div (K N : ℕ) (hN : 2 ≤ N) :
    ∀ r : ℕ, ∑ i ∈ Finset.range r, (K / (N + i) - K / (N + i + 1)) = K / N - K / (N + r)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, sum_telesc_div K N hN r]
    have heq : N + (r + 1) = N + r + 1 := by omega
    rw [heq]
    have h1 : K / (N + r) ≤ K / N := Nat.div_le_div_left (by omega) (by omega)
    have h2 : K / (N + r + 1) ≤ K / (N + r) := Nat.div_le_div_left (by omega) (by omega)
    omega

theorem sum_div_sq_le_div_add (K N : ℕ) (hN : 2 ≤ N) (d : ℕ) :
    ∑ i ∈ Finset.range d, (K / ((N + 1 + i) * (N + 1 + i)) + 1) ≤ K / N + d := by
  have h_term : ∀ i : ℕ, K / ((N + 1 + i) * (N + 1 + i)) ≤ K / (N + i) - K / (N + i + 1) := by
    intro i
    have hm : 2 ≤ N + 1 + i := by omega
    have hpos : 0 < (N + i) * (N + 1 + i) := Nat.mul_pos (by omega) (by omega)
    have h1 : K / ((N + 1 + i) * (N + 1 + i)) ≤ K / ((N + i) * (N + 1 + i)) :=
      Nat.div_le_div_left (Nat.mul_le_mul_right _ (by omega)) hpos
    have h2 := div_mul_pred_le_div_sub_div K (N + 1 + i) hm
    have hsub : N + 1 + i - 1 = N + i := by omega
    have hadd : N + 1 + i = N + i + 1 := by omega
    rw [hsub] at h2
    have h2' : K / ((N + i) * (N + 1 + i)) ≤ K / (N + i) - K / (N + i + 1) := by
      simpa [hadd] using h2
    exact le_trans h1 h2'
  have h_split :
      ∑ i ∈ Finset.range d, (K / ((N + 1 + i) * (N + 1 + i)) + 1)
        ≤ (∑ i ∈ Finset.range d, (K / (N + i) - K / (N + i + 1))) + d := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦ h_term i) d
  rw [sum_telesc_div K N hN d] at h_split
  exact le_trans h_split (Nat.add_le_add_right (Nat.sub_le (K / N) (K / (N + d))) d)

theorem card_badK_le (K M a m : ℕ) (hm : 0 < m) (hcop : Nat.Coprime m M) :
    ((Finset.Icc 1 K).filter (fun k ↦ m ∣ a + k * M)).card ≤ K / m + 1 := by
  have h_sub :
      ((Finset.Icc 1 K).filter (fun k ↦ m ∣ a + k * M)).image (fun k ↦ k / m)
        ⊆ Finset.range (K / m + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    have hkK : k ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkK))
  have h_symm :
      ∀ u v : ℕ, (m ∣ a + u * M) → (m ∣ a + v * M) → u / m = v / m → u ≤ v → u = v := by
    intro u v hu hv huv hle
    have hsub_dvd : m ∣ (v - u) * M := by
      have h_eq : a + v * M - (a + u * M) = (v - u) * M := by
        have : u * M ≤ v * M := Nat.mul_le_mul_right M hle
        calc
          a + v * M - (a + u * M) = v * M - u * M := by omega
          _ = (v - u) * M := (Nat.sub_mul v u M).symm
      rw [← h_eq]
      exact dvd_sub_of_dvd hv hu
    have hm_dvd : m ∣ v - u := hcop.dvd_of_dvd_mul_right hsub_dvd
    have hlt : v - u < m := by
      have e1 : m * (u / m) + u % m = u := Nat.div_add_mod u m
      have e2 : m * (v / m) + v % m = v := Nat.div_add_mod v m
      rw [huv] at e1
      have r1 : u % m < m := Nat.mod_lt u hm
      have r2 : v % m < m := Nat.mod_lt v hm
      omega
    have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hm_dvd hlt
    omega
  have h_inj : Set.InjOn (fun k ↦ k / m)
      (((Finset.Icc 1 K).filter (fun k ↦ m ∣ a + k * M) : Finset ℕ) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hdiv
    have h₁ : m ∣ a + k₁ * M := (Finset.mem_filter.mp hk₁).2
    have h₂ : m ∣ a + k₂ * M := (Finset.mem_filter.mp hk₂).2
    rcases le_total k₁ k₂ with hle | hge
    · exact h_symm k₁ k₂ h₁ h₂ hdiv hle
    · exact (h_symm k₂ k₁ h₂ h₁ hdiv.symm hge).symm
  calc
    ((Finset.Icc 1 K).filter (fun k ↦ m ∣ a + k * M)).card
        = (((Finset.Icc 1 K).filter (fun k ↦ m ∣ a + k * M)).image (fun k ↦ k / m)).card :=
      (Finset.card_image_of_injOn h_inj).symm
    _ ≤ (Finset.range (K / m + 1)).card := Finset.card_le_card h_sub
    _ = K / m + 1 := Finset.card_range _

theorem exists_good_multiplier (n N M K B : ℕ)
    (hn : 1 ≤ n) (hN : N = n + 2) (hn_le_M : n ≤ M)
    (hfac_sq : ∀ p : ℕ, Nat.Prime p → p ≤ N → p * p ∣ M)
    (hcop_gt : ∀ p : ℕ, Nat.Prime p → N < p → Nat.Coprime (p * p) M)
    (hB_sq : (K + 1) * M ≤ B * B)
    (hK_gt : n * N * B < 2 * K) :
    ∃ k ∈ Finset.Icc 1 K, ∀ a ∈ Finset.Icc 1 n, Squarefree a → Squarefree (a + k * M) := by
  classical
  by_contra h_none
  have h_all_bad : ∀ k ∈ Finset.Icc 1 K,
      ∃ a ∈ Finset.Icc 1 n, Squarefree a ∧ ¬ Squarefree (a + k * M) := by
    intro k hk
    by_contra hk_good
    apply h_none
    refine ⟨k, hk, fun a ha hsq ↦ ?_⟩
    by_contra hnsq
    exact hk_good ⟨a, ha, hsq, hnsq⟩
  have h_cover : Finset.Icc 1 K ⊆
      (Finset.Icc 1 n).biUnion (fun a ↦ (Finset.Icc (N + 1) B).biUnion (fun p ↦
        (Finset.Icc 1 K).filter (fun k ↦ Nat.Coprime (p * p) M ∧ p * p ∣ a + k * M))) := by
    intro k hk
    rcases h_all_bad k hk with ⟨a, haIcc, ha_sqf, ha_not_sqf⟩
    have hex_p : ∃ p : ℕ, Nat.Prime p ∧ p * p ∣ a + k * M := by
      by_contra hno_p
      apply ha_not_sqf
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      exact hno_p ⟨p, hp, hp2⟩
    rcases hex_p with ⟨p, hp, hp2_dvd⟩
    have hp_gt_N : N < p := by
      by_contra hp_le_not
      have hp_le : p ≤ N := by omega
      have hp2_M : p * p ∣ M := hfac_sq p hp hp_le
      have hp2_kM : p * p ∣ k * M := dvd_mul_of_dvd_right hp2_M k
      have hp2_a : p * p ∣ a := by
        have heq : a + k * M - k * M = a := Nat.add_sub_cancel a (k * M)
        rw [← heq]
        exact dvd_sub_of_dvd hp2_dvd hp2_kM
      exact (Nat.squarefree_iff_prime_squarefree.mp ha_sqf) p hp hp2_a
    have hp_le_B : p ≤ B := by
      have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haIcc).1
      have han : a ≤ n := (Finset.mem_Icc.mp haIcc).2
      have ha_le_M : a ≤ M := le_trans han hn_le_M
      have hsum_le : a + k * M ≤ (K + 1) * M := by
        calc
          a + k * M ≤ M + K * M := Nat.add_le_add ha_le_M (Nat.mul_le_mul_right M hkK)
          _ = (K + 1) * M := by ring
      have hsum_pos : 0 < a + k * M := by omega
      have hp2_le_BB : p * p ≤ B * B :=
        le_trans (le_trans (Nat.le_of_dvd hsum_pos hp2_dvd) hsum_le) hB_sq
      by_contra hpB_not
      have hBp : B < p := by omega
      have hBB_lt : B * B < p * p := Nat.mul_lt_mul_of_le_of_lt (by omega) hBp hp.pos
      omega
    have hcop : Nat.Coprime (p * p) M := hcop_gt p hp hp_gt_N
    refine Finset.mem_biUnion.mpr ⟨a, haIcc, Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨by omega, hp_le_B⟩, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨hk, hcop, hp2_dvd⟩
  have h_card_K : K ≤ ∑ a ∈ Finset.Icc 1 n, ∑ p ∈ Finset.Icc (N + 1) B, (K / (p * p) + 1) := by
    have h1 : (Finset.Icc 1 K).card = K := by simp
    have h2 : (Finset.Icc 1 K).card ≤
        ∑ a ∈ Finset.Icc 1 n, ∑ p ∈ Finset.Icc (N + 1) B, (K / (p * p) + 1) := by
      refine le_trans (Finset.card_le_card h_cover) ?_
      refine le_trans (Finset.card_biUnion_le) (Finset.sum_le_sum fun a _ ↦ ?_)
      refine le_trans (Finset.card_biUnion_le) (Finset.sum_le_sum fun p hpP ↦ ?_)
      have hp_ge : N + 1 ≤ p := (Finset.mem_Icc.mp hpP).1
      have hp_pos : 0 < p * p := Nat.mul_pos (by omega) (by omega)
      by_cases hcop : Nat.Coprime (p * p) M
      · have hsub : (Finset.Icc 1 K).filter (fun k ↦ Nat.Coprime (p * p) M ∧ p * p ∣ a + k * M) ⊆
            (Finset.Icc 1 K).filter (fun k ↦ p * p ∣ a + k * M) := by
          intro k hk
          simp only [Finset.mem_filter] at hk ⊢
          exact ⟨hk.1, hk.2.2⟩
        exact le_trans (Finset.card_le_card hsub) (card_badK_le K M a (p * p) hp_pos hcop)
      · have hemp : (Finset.Icc 1 K).filter (fun k ↦ Nat.Coprime (p * p) M ∧ p * p ∣ a + k * M) = ∅ := by
          ext k
          simp [hcop]
        rw [hemp]
        simp
    exact le_trans (le_of_eq h1.symm) h2
  have h_pset_sum : ∑ p ∈ Finset.Icc (N + 1) B, (K / (p * p) + 1) ≤ K / N + B := by
    have h_sub_img : Finset.Icc (N + 1) B ⊆ (Finset.range B).image (fun i ↦ N + 1 + i) := by
      intro p hp
      rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
      refine Finset.mem_image.mpr ⟨p - (N + 1), Finset.mem_range.mpr (by omega), by omega⟩
    have h_le_img :
        ∑ p ∈ Finset.Icc (N + 1) B, (K / (p * p) + 1) ≤
          ∑ p ∈ (Finset.range B).image (fun i ↦ N + 1 + i), (K / (p * p) + 1) :=
      Finset.sum_le_sum_of_subset h_sub_img
    have h_eq_img :
        ∑ p ∈ (Finset.range B).image (fun i ↦ N + 1 + i), (K / (p * p) + 1) =
          ∑ i ∈ Finset.range B, (K / ((N + 1 + i) * (N + 1 + i)) + 1) :=
      Finset.sum_image (fun i _ j _ hij ↦ by omega)
    rw [h_eq_img] at h_le_img
    exact le_trans h_le_img (sum_div_sq_le_div_add K N (by omega) B)
  have h_total : K ≤ n * (K / N + B) := by
    have h_card_n : (Finset.Icc 1 n).card = n := by simp
    calc
      K ≤ ∑ a ∈ Finset.Icc 1 n, ∑ p ∈ Finset.Icc (N + 1) B, (K / (p * p) + 1) := h_card_K
      _ ≤ ∑ _a ∈ Finset.Icc 1 n, (K / N + B) := Finset.sum_le_sum fun _ _ ↦ h_pset_sum
      _ = (Finset.Icc 1 n).card * (K / N + B) := by rw [Finset.sum_const, smul_eq_mul]
      _ = n * (K / N + B) := by rw [h_card_n]
  have h_mulN : K * N ≤ n * K + n * N * B := by
    have h1 : K * N ≤ n * (K / N + B) * N := Nat.mul_le_mul_right N h_total
    have h2 : (K / N) * N ≤ K := Nat.div_mul_le_self K N
    have h3 : n * ((K / N) * N) ≤ n * K := Nat.mul_le_mul_left n h2
    calc
      K * N ≤ n * (K / N + B) * N := h1
      _ = n * ((K / N) * N) + n * N * B := by ring
      _ ≤ n * K + n * N * B := Nat.add_le_add_right h3 (n * N * B)
  have h_2K : 2 * K ≤ n * N * B := by
    have hKN : K * N = n * K + 2 * K := by rw [hN]; ring
    omega
  omega

theorem erdos_675.variants.squarefree : HasTranslationProperty {m : ℕ | Squarefree m} := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, le_rfl, fun a ha1 ha0 ↦ by omega⟩
  let N := n + 2
  let M := N.factorial * N.factorial
  have hfac_pos : 0 < N.factorial := Nat.factorial_pos N
  have hM_pos : 0 < M := Nat.mul_pos hfac_pos hfac_pos
  have hN_le_M : N ≤ M :=
    le_trans (Nat.self_le_factorial N) (Nat.le_mul_of_pos_right N.factorial hfac_pos)
  have hn_le_M : n ≤ M := le_trans (by dsimp [N]; omega) hN_le_M
  have hfac_sq : ∀ p : ℕ, Nat.Prime p → p ≤ N → p * p ∣ M := by
    intro p hp hpN
    have hp_fac : p ∣ N.factorial := Nat.dvd_factorial hp.pos hpN
    exact mul_dvd_mul hp_fac hp_fac
  have hcop_gt : ∀ p : ℕ, Nat.Prime p → N < p → Nat.Coprime (p * p) M := by
    intro p hp hpN
    have hnot_dvd : ¬ p ∣ N.factorial := not_dvd_factorial_of_lt hp N hpN
    have hc1 : p.Coprime N.factorial := hp.coprime_iff_not_dvd.mpr hnot_dvd
    exact (hc1.mul_left hc1).mul_right (hc1.mul_left hc1)
  let K := 2 * N ^ 4 * M
  let B := 2 * N ^ 2 * M
  have hK_pos : 0 < K := by
    have hN4 : 0 < N ^ 4 := by dsimp [N]; positivity
    dsimp [K]
    positivity
  have hB_sq : (K + 1) * M ≤ B * B := by
    have hK1 : K + 1 ≤ 2 * K := by omega
    calc
      (K + 1) * M ≤ (2 * K) * M := Nat.mul_le_mul_right M hK1
      _ = B * B := by dsimp [K, B]; ring
  have hK_gt : n * N * B < 2 * K := by
    have hn_lt_N : n < N := by dsimp [N]; omega
    have hNB_pos : 0 < N * B := by
      have hN_pos : 0 < N := by dsimp [N]; omega
      have hB_pos : 0 < B := by dsimp [B]; positivity
      exact Nat.mul_pos hN_pos hB_pos
    have h_eq : N * (N * B) = K := by dsimp [K, B]; ring
    have h_lt1 : n * (N * B) < N * (N * B) := Nat.mul_lt_mul_of_pos_right hn_lt_N hNB_pos
    have h_lt2 : n * N * B < K := by
      calc
        n * N * B = n * (N * B) := by ring
        _ < N * (N * B) := h_lt1
        _ = K := h_eq
    omega
  rcases exists_good_multiplier n N M K B hn rfl hn_le_M hfac_sq hcop_gt hB_sq hK_gt with
    ⟨k, hkIcc, hk⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkIcc).1
  refine ⟨k * M, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  intro a ha1 han
  change Squarefree a ↔ Squarefree (a + k * M)
  refine ⟨fun hsq ↦ hk a (Finset.mem_Icc.mpr ⟨ha1, han⟩) hsq, fun hsq_shift ↦ ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree] at hsq_shift ⊢
  intro p hp hp2a
  have ha_pos : 0 < a := by omega
  have hp_le_a : p ≤ a := le_trans (Nat.le_mul_of_pos_left p hp.pos) (Nat.le_of_dvd ha_pos hp2a)
  have hp_le_N : p ≤ N := by dsimp [N]; omega
  have hp2_M : p * p ∣ M := hfac_sq p hp hp_le_N
  have hp2_kM : p * p ∣ k * M := dvd_mul_of_dvd_right hp2_M k
  exact hsq_shift p hp (dvd_add hp2a hp2_kM)

#print axioms dvd_sub_of_dvd
#print axioms not_dvd_factorial_of_lt
#print axioms div_mul_pred_le_div_sub_div
#print axioms sum_telesc_div
#print axioms sum_div_sq_le_div_add
#print axioms card_badK_le
#print axioms exists_good_multiplier
#print axioms erdos_675.variants.squarefree

end Erdos675
