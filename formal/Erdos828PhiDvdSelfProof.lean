import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

namespace Erdos828

open scoped Nat

private lemma odd_totient_dvd_two_mul {m : ℕ} (hm_odd : Odd m) (hdvd : φ m ∣ 2 * m) :
    ∃ b : ℕ, m = 3 ^ b := by
  rcases le_or_gt m 1 with hm1 | hm_gt1
  · rcases hm_odd with ⟨k, hk⟩
    have hm_eq : m = 1 := by omega
    exact ⟨0, by simp [hm_eq]⟩
  · have hm_ne0 : m ≠ 0 := by omega
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases hm_odd with ⟨k, hk⟩
      rcases hp_dvd with ⟨t, ht⟩
      omega
    have hp_ge3 : 3 ≤ p := by
      have hp2 := hp_prime.two_le
      omega
    let b : ℕ := m.factorization p
    have hb_pos : 0 < b := Nat.Prime.factorization_pos_of_dvd hp_prime hm_ne0 hp_dvd
    have hpb_dvd : p ^ b ∣ m := Nat.ordProj_dvd m p
    let r : ℕ := m / p ^ b
    have hm_split : p ^ b * r = m := Nat.mul_div_cancel' hpb_dvd
    have hcop_p_r : Nat.Coprime p r := Nat.coprime_ordCompl hp_prime hm_ne0
    have hcop_pr : Nat.Coprime (p ^ b) r := hcop_p_r.pow_left b
    have hr_odd : Odd r := by
      have hm_odd' : Odd (p ^ b * r) := hm_split.symm ▸ hm_odd
      exact (Nat.odd_mul.mp hm_odd').2
    have hr_eq1 : r = 1 := by
      by_contra hr_ne1
      have hr_gt2 : 2 < r := by
        rcases hr_odd with ⟨t, ht⟩
        omega
      have hp_even : 2 ∣ φ (p ^ b) := by
        rw [Nat.totient_prime_pow hp_prime hb_pos]
        have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
        rcases hp_odd with ⟨u, hu⟩
        refine ⟨p ^ (b - 1) * u, ?_⟩
        have hsub : p - 1 = 2 * u := by omega
        rw [hsub]
        ring
      have hq_even : 2 ∣ φ r := even_iff_two_dvd.mp (Nat.totient_even hr_gt2)
      have h4_dvd_phi : 4 ∣ φ m := by
        rw [← hm_split, Nat.totient_mul hcop_pr]
        rcases hp_even with ⟨u, hu⟩
        rcases hq_even with ⟨v, hv⟩
        refine ⟨u * v, ?_⟩
        rw [hu, hv]
        ring
      have h4_dvd_2m : 4 ∣ 2 * m := dvd_trans h4_dvd_phi hdvd
      rcases h4_dvd_2m with ⟨w, hw⟩
      rcases hm_odd with ⟨k, hk⟩
      omega
    have hm_eq_pb : m = p ^ b := by
      rw [← hm_split, hr_eq1, mul_one]
    have hphi_m : φ m = p ^ (b - 1) * (p - 1) := by
      rw [hm_eq_pb, Nat.totient_prime_pow hp_prime hb_pos]
    have h_mul : p ^ (b - 1) * p = p ^ b := by
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb_pos) with ⟨b', hb'⟩
      rw [hb', Nat.succ_sub_one, pow_succ]
    have hdvd' : p ^ (b - 1) * (p - 1) ∣ p ^ (b - 1) * (2 * p) := by
      have h2m : 2 * m = p ^ (b - 1) * (2 * p) := by
        calc 2 * m = 2 * p ^ b := by rw [hm_eq_pb]
          _ = 2 * (p ^ (b - 1) * p) := by rw [← h_mul]
          _ = p ^ (b - 1) * (2 * p) := by ring
      rwa [hphi_m, h2m] at hdvd
    have hp_pow_pos : 0 < p ^ (b - 1) := pow_pos hp_prime.pos _
    have hdvd_p1 : p - 1 ∣ 2 * p := (Nat.mul_dvd_mul_iff_left hp_pow_pos).mp hdvd'
    have hcop_p1 : Nat.Coprime (p - 1) p := by
      have hp1 : 1 ≤ p := hp_prime.pos
      simp [Nat.coprime_self_sub_left hp1]
    have hdvd_2 : p - 1 ∣ 2 := hcop_p1.dvd_of_dvd_mul_right hdvd_p1
    have hp1_le2 : p - 1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd_2
    have hp3 : p = 3 := by omega
    exact ⟨b, by rw [hm_eq_pb, hp3]⟩

theorem erdos_828.variants.phi_dvd_self_iff_pow2_pow3 {n : ℕ} :
    φ n ∣ n ↔ n ≤ 1 ∨ ∃ᵉ (a > 0) (b), n = 2 ^ a * 3 ^ b := by
  constructor
  · intro hdvd
    rcases le_or_gt n 1 with hn1 | hn_gt1
    · exact Or.inl hn1
    · right
      have hn_ne0 : n ≠ 0 := by omega
      have hn_even : 2 ∣ n := by
        rcases eq_or_ne n 2 with rfl | hn_ne2
        · exact dvd_rfl
        · have hn_gt2 : 2 < n := by omega
          have h2_phi : 2 ∣ φ n := even_iff_two_dvd.mp (Nat.totient_even hn_gt2)
          exact dvd_trans h2_phi hdvd
      let a : ℕ := n.factorization 2
      have ha_pos : 0 < a := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn_ne0 hn_even
      have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
      let m : ℕ := n / 2 ^ a
      have hn_split : 2 ^ a * m = n := Nat.mul_div_cancel' h2a_dvd
      have hcop2 : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hn_ne0
      have hcop_2m : Nat.Coprime (2 ^ a) m := hcop2.pow_left a
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]
        by_contra hm_even
        have h2m : 2 ∣ m := ⟨m / 2, by omega⟩
        have h21 : 2 ∣ 1 := by
          rw [← hcop2.gcd_eq_one]
          exact Nat.dvd_gcd dvd_rfl h2m
        rcases h21 with ⟨u, hu⟩
        omega
      have hphi_n : φ n = 2 ^ (a - 1) * φ m := by
        rw [← hn_split, Nat.totient_mul hcop_2m, Nat.totient_prime_pow Nat.prime_two ha_pos]
        ring
      have hdvd_2m : φ m ∣ 2 * m := by
        have h_pow : 2 ^ (a - 1) * (2 * m) = 2 ^ a * m := by
          rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha_pos) with ⟨a', ha'⟩
          rw [ha', Nat.succ_sub_one, pow_succ]
          ring
        have hdvd' : 2 ^ (a - 1) * φ m ∣ 2 ^ (a - 1) * (2 * m) := by
          rwa [hphi_n, ← hn_split, ← h_pow] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (pow_pos (by omega) _)).mp hdvd'
      obtain ⟨b, hb⟩ := odd_totient_dvd_two_mul hm_odd hdvd_2m
      exact ⟨a, ha_pos, b, by rw [← hn_split, hb]⟩
  · rintro (hn1 | ⟨a, ha, b, rfl⟩)
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        simp
    · have hcop23 : Nat.Coprime 2 3 := by
        rw [Nat.coprime_iff_gcd_eq_one]
        rfl
      have hcop : Nat.Coprime (2 ^ a) (3 ^ b) := (hcop23.pow_left a).pow_right b
      rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two ha]
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha) with ⟨a', rfl⟩
      cases b with
      | zero =>
        refine ⟨2, ?_⟩
        simp [pow_succ]
      | succ b' =>
        rw [Nat.totient_prime_pow Nat.prime_three (Nat.succ_pos b')]
        refine ⟨3, ?_⟩
        simp [pow_succ]
        ring

end Erdos828
