module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Erdos418

private lemma prime_509203 : Nat.Prime 509203 := by norm_num

private lemma prime_127301 : Nat.Prime 127301 := by norm_num

private def rieselCoverPrime (rem : ℕ) : ℕ :=
  match rem with
  | 0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 => 3
  | 1 | 5 | 9 | 13 | 17 | 21 => 5
  | 11 | 23 => 7
  | 7 | 19 => 13
  | 15 => 17
  | _ => 241

private lemma rieselCoverPrime_props (rem : ℕ) (hrem : rem < 24) :
    let p := rieselCoverPrime rem
    1 < p ∧ p ≤ 241 ∧ (2 ^ 24) % p = 1 ∧ (2 ^ rem * 509203) % p = 1 := by
  interval_cases rem <;> decide

private lemma pow_mod_24 (p r : ℕ) (h24 : (2 ^ 24) % p = 1) :
    (2 ^ r) % p = (2 ^ (r % 24)) % p := by
  have hdiv : r = 24 * (r / 24) + r % 24 := (Nat.div_add_mod r 24).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h24, one_pow, ← Nat.mul_mod, one_mul]

private lemma riesel_509203_not_prime (r : ℕ) (hr : 1 ≤ r) :
    ¬ Nat.Prime (2 ^ r * 509203 - 1) := by
  set rem := r % 24
  have hrem : rem < 24 := Nat.mod_lt r (by decide)
  obtain ⟨hp1, hp241, h24, hmod⟩ := rieselCoverPrime_props rem hrem
  set p := rieselCoverPrime rem
  have hpow : (2 ^ r) % p = (2 ^ rem) % p := pow_mod_24 p r h24
  have hmul : (2 ^ r * 509203) % p = 1 := by
    rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
    exact hmod
  have hge : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hbig : 1018405 ≤ 2 ^ r * 509203 - 1 := by omega
  have hdvd : p ∣ (2 ^ r * 509203 - 1) := by
    have hdiv := Nat.div_add_mod (2 ^ r * 509203) p
    rw [hmul] at hdiv
    exact ⟨(2 ^ r * 509203) / p, by omega⟩
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hdvd with hp_eq_one | hp_eq_self
  · omega
  · omega

private lemma odd_totient_even_of_ge_three (m : ℕ) (hm : 3 ≤ m) : Even m.totient :=
  Nat.totient_even (by omega)

private lemma eq_pow_two_mul_prime_of_mul {a b k : ℕ}
    (h : 2 ^ a * b = 2 ^ k * 509203) (hb_even : Even b) :
    ∃ r : ℕ, 1 ≤ r ∧ b = 2 ^ r * 509203 := by
  have h509 : Nat.Prime 509203 := prime_509203
  have hcop : Nat.Coprime (2 ^ a) 509203 := by
    apply Nat.Coprime.pow_left
    exact (h509.coprime_iff_not_dvd.mpr (by decide)).symm
  have hdvd : 509203 ∣ b :=
    hcop.symm.dvd_of_dvd_mul_left ⟨2 ^ k, by rw [h, mul_comm]⟩
  obtain ⟨c, rfl⟩ := hdvd
  have hc_mul : 2 ^ a * c = 2 ^ k := by
    have : (2 ^ a * c) * 509203 = (2 ^ k) * 509203 := by
      calc (2 ^ a * c) * 509203 = 2 ^ a * (509203 * c) := by ring
        _ = 2 ^ k * 509203 := h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 509203) this
  have hc_dvd : c ∣ 2 ^ k := ⟨2 ^ a, by rw [← hc_mul, mul_comm]⟩
  obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc_dvd
  subst hr
  refine ⟨r, ?_, by ring⟩
  by_contra hr0
  have hr_eq : r = 0 := by omega
  subst hr_eq
  rcases hb_even with ⟨t, ht⟩
  omega

private lemma pow_two_ne_509204 (r : ℕ) : 2 ^ r ≠ 509204 := by
  intro h
  have hdvd : 127301 ∣ 2 ^ r := ⟨4, by omega⟩
  have h2 : 127301 ∣ 2 := prime_127301.dvd_of_dvd_pow hdvd
  have := Nat.le_of_dvd (by decide) h2
  omega

private lemma no_509203_sq_sol {b t r : ℕ} (hb_odd : Odd b) (hb3 : 3 ≤ b)
    (ht_even : Even t) (ht_le : t ≤ b)
    (hrem : 2 * 509203 * b - 509202 * t = 2 ^ r) : False := by
  have hle_mul : 509202 * t ≤ 509202 * b := Nat.mul_le_mul_left 509202 ht_le
  have hsum : 2 ^ r + 509202 * t = 2 * 509203 * b := by
    have hle2 : 509202 * t ≤ 2 * 509203 * b := le_trans hle_mul (Nat.mul_le_mul_right b (by decide))
    rw [← hrem, Nat.sub_add_cancel hle2]
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero] at hsum
    have hmod := congrArg (· % 2) hsum
    have h1 : (1 + 509202 * t) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod]; norm_num
    have h2 : (2 * 509203 * b) % 2 = 0 := by
      rw [mul_assoc, Nat.mul_mod_right]
    rw [h1, h2] at hmod
    exact absurd hmod (by decide)
  · by_cases hr1 : r = 1
    · rw [hr1, pow_one] at hsum
      have : 2 + 509202 * b < 2 * 509203 * b := by
        have h3 : 2 < 509204 * b := lt_of_lt_of_le (by decide : 2 < 509204 * 3) (Nat.mul_le_mul_left 509204 hb3)
        linarith
      linarith
    · have hr2 : 2 ≤ r := by omega
      have h4pow : 4 ∣ 2 ^ r := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.pow_dvd_pow 2 hr2
      rcases ht_even with ⟨u, hu⟩
      rcases hb_odd with ⟨v, hv⟩
      rcases h4pow with ⟨w, hw⟩
      rw [hu, hv, hw] at hsum
      have hmod := congrArg (· % 4) hsum
      have h1 : (4 * w + 509202 * (u + u)) % 4 = 0 := by
        have : 4 * w + 509202 * (u + u) = 4 * (w + 254601 * u) := by ring
        rw [this, Nat.mul_mod_right]
      have h2 : (2 * 509203 * (2 * v + 1)) % 4 = 2 := by
        have : 2 * 509203 * (2 * v + 1) = 4 * (509203 * v + 254601) + 2 := by ring
        rw [this, Nat.mul_add_mod]
      rw [h1, h2] at hmod
      exact absurd hmod (by decide)

private lemma m_squarefree_of_eq {m r : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (heq : 2 * m - m.totient = 2 ^ r * 509203) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have hp_odd : p ≠ 2 := by
    intro h2
    subst h2
    have h2m : 2 ∣ m := dvd_trans ⟨2, rfl⟩ hp2
    rcases hm_odd with ⟨t, ht⟩
    rcases h2m with ⟨s, hs⟩
    omega
  set e := m.factorization p
  have hm0 : m ≠ 0 := by omega
  have he2 : 2 ≤ e := by
    have hpe : p ^ 2 ∣ m := by simpa [sq] using hp2
    exact (hp.pow_dvd_iff_le_factorization hm0).mp hpe
  set b := m / p ^ e
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hm_eq : m = p ^ e * b := (Nat.mul_div_cancel' hpe_dvd).symm
  have hcop : Nat.Coprime (p ^ e) b := by
    apply Nat.Coprime.pow_left
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm0)
  have hphi : m.totient = p ^ (e - 1) * (p - 1) * b.totient := by
    rw [hm_eq, Nat.totient_mul hcop, Nat.totient_prime_pow hp (by omega)]
  have hsub : 2 * m - m.totient = p ^ (e - 1) * (2 * p * b - (p - 1) * b.totient) := by
    have hpe_split : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
    rw [hphi, hm_eq, hpe_split]
    have h1 : 2 * (p ^ (e - 1) * p * b) = p ^ (e - 1) * (2 * p * b) := by ring
    have h2 : p ^ (e - 1) * (p - 1) * b.totient = p ^ (e - 1) * ((p - 1) * b.totient) := by ring
    rw [h1, h2, ← Nat.mul_sub_left_distrib]
  have hpe1_dvd : p ^ (e - 1) ∣ 2 ^ r * 509203 := by
    rw [← heq, hsub]
    exact dvd_mul_right _ _
  have hp_dvd : p ∣ 2 ^ r * 509203 := dvd_trans (dvd_pow_self p (by omega)) hpe1_dvd
  have hp_eq : p = 509203 := by
    rcases hp.dvd_mul.mp hp_dvd with h2 | h509
    · exfalso
      have h2' := hp.dvd_of_dvd_pow h2
      have hle2 := Nat.le_of_dvd (by decide) h2'
      have hp2' := hp.two_le
      omega
    · exact (prime_509203.eq_one_or_self_of_dvd p h509).resolve_left hp.ne_one
  subst hp_eq
  have he_eq : e = 2 := by
    by_contra hne
    have he3 : 2 ≤ e - 1 := by omega
    have hsq : 509203 ^ 2 ∣ 2 ^ r * 509203 :=
      dvd_trans (Nat.pow_dvd_pow 509203 he3) hpe1_dvd
    have hd : 509203 ∣ 2 ^ r := by
      rcases hsq with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have : 509203 * (509203 * t) = 509203 * 2 ^ r := by
        calc 509203 * (509203 * t) = 509203 ^ 2 * t := by rw [← mul_assoc, ← sq]
          _ = 2 ^ r * 509203 := ht.symm
          _ = 509203 * 2 ^ r := mul_comm _ _
      exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 509203) this).symm
    have h509_2 := prime_509203.dvd_of_dvd_pow hd
    have := Nat.le_of_dvd (by decide) h509_2
    omega
  have hrem : 2 * 509203 * b - 509202 * b.totient = 2 ^ r := by
    have hcancel : 509203 * (2 * 509203 * b - 509202 * b.totient) = 509203 * 2 ^ r := by
      rw [he_eq] at hsub
      have hpow1 : (509203 : ℕ) ^ (2 - 1) = 509203 := by norm_num
      rw [hpow1] at hsub
      calc 509203 * (2 * 509203 * b - 509202 * b.totient)
          = 509203 * (2 * 509203 * b - (509203 - 1) * b.totient) := rfl
        _ = 2 * m - m.totient := hsub.symm
        _ = 2 ^ r * 509203 := heq
        _ = 509203 * 2 ^ r := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 509203) hcancel
  have hb_odd : Odd b := by
    by_contra hbe
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hbe
    have h2m : 2 ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hbe _
    exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr h2m)
  by_cases hb1 : b = 1
  · rw [hb1] at hrem
    simp only [Nat.totient_one, mul_one] at hrem
    norm_num at hrem
    exact pow_two_ne_509204 r hrem.symm
  · have hb3 : 3 ≤ b := by
      rcases hb_odd with ⟨t, ht⟩
      cases t with
      | zero => exact absurd (by simpa using ht) hb1
      | succ k => rw [ht]; exact Nat.le_add_left 3 (2 * k)
    exact no_509203_sq_sol hb_odd hb3 (odd_totient_even_of_ge_three b hb3) (Nat.totient_le b) hrem

private lemma four_dvd_totient_of_two_odd_primes {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp_odd : p ≠ 2) (hq_odd : q ≠ 2) (hpq : p ≠ q)
    (hpm : p ∣ m) (hqm : q ∣ m) (hsq : Squarefree m) : 4 ∣ m.totient := by
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hpqm : p * q ∣ m := hpq_cop.mul_dvd_of_dvd_of_dvd hpm hqm
  obtain ⟨c, hc⟩ := hpqm
  have hcop_pc : Nat.Coprime (p * q) c := by
    rw [Nat.coprime_mul_iff_left]
    constructor
    · refine hp.coprime_iff_not_dvd.mpr fun hpc => ?_
      have : p * p ∣ m := by
        rcases hpc with ⟨t, ht⟩
        exact ⟨q * t, by rw [hc, ht]; ring⟩
      exact hp.not_isUnit (hsq p this)
    · refine hq.coprime_iff_not_dvd.mpr fun hqc => ?_
      have : q * q ∣ m := by
        rcases hqc with ⟨t, ht⟩
        exact ⟨p * t, by rw [hc, ht]; ring⟩
      exact hq.not_isUnit (hsq q this)
  rw [hc, Nat.totient_mul hcop_pc, Nat.totient_mul hpq_cop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp2 : 2 ∣ p - 1 := by
    have hmod := hp.eq_two_or_odd.resolve_left hp_odd
    exact ⟨(p - 1) / 2, by omega⟩
  have hq2 : 2 ∣ q - 1 := by
    have hmod := hq.eq_two_or_odd.resolve_left hq_odd
    exact ⟨(q - 1) / 2, by omega⟩
  rcases hp2 with ⟨a, ha⟩
  rcases hq2 with ⟨b, hb⟩
  refine ⟨a * b * c.totient, ?_⟩
  rw [ha, hb]
  ring

private lemma no_two_primes_sol {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (heq : 2 * (p * q) - (p - 1) * (q - 1) = 1018406) : False := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 1 ≤ 2) hp2)
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 1 ≤ 2) hq2)
  simp only [Nat.add_sub_cancel] at heq
  have h1 : 2 * ((p' + 1) * (q' + 1)) = p' * q' + (p' * q' + 2 * p' + 2 * q' + 2) := by ring
  rw [h1, Nat.add_sub_cancel_left] at heq
  have hprod : (p' + 1 + 1) * (q' + 1 + 1) = 1018408 := by
    calc (p' + 1 + 1) * (q' + 1 + 1) = (p' * q' + 2 * p' + 2 * q' + 2) + 2 := by ring
      _ = 1018406 + 2 := by rw [heq]
      _ = 1018408 := rfl
  have hdvd : (p' + 1 + 1) ∣ 8 * 127301 := ⟨q' + 1 + 1, hprod.symm⟩
  have hp_odd : Odd (p' + 1) := by
    by_contra he
    rw [Nat.not_odd_iff_even] at he
    have hp_eq : p' + 1 = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp he)).symm
    rw [hp_eq] at hprod
    omega
  have hp1_even : 2 ∣ p' + 1 + 1 := by
    rcases hp_odd with ⟨t, ht⟩
    exact ⟨t + 1, by omega⟩
  have hlt : (p' + 1 + 1) * (p' + 1 + 1) < 1018408 :=
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hpq 1) (Nat.succ_pos _)) hprod
  have hle : p' + 1 + 1 ≤ 1009 := by
    by_contra hgt
    have hsq : 1010 * 1010 ≤ (p' + 1 + 1) * (p' + 1 + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcop : Nat.Coprime (p' + 1 + 1) 127301 := by
    refine (prime_127301.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hle127 := Nat.le_of_dvd (Nat.succ_pos _) h
    exact absurd (le_trans hle127 hle) (by decide)
  have hdvd8 : (p' + 1 + 1) ∣ 8 := hcop.dvd_of_dvd_mul_right hdvd
  have hp1_cases : p' + 1 + 1 = 2 ∨ p' + 1 + 1 = 4 ∨ p' + 1 + 1 = 8 := by
    have hle8 : p' + 1 + 1 ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
    rcases hp1_even with ⟨t, ht⟩
    rcases hdvd8 with ⟨k, hk⟩
    have ht4 : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht4 with rfl | rfl | rfl | rfl
    · left; omega
    · right; left; omega
    · exfalso; rw [ht] at hk; omega
    · right; right; omega
  rcases hp1_cases with h2 | h4 | h8
  · have : p' + 1 = 1 := by omega
    rw [this] at hp
    exact hp.ne_one rfl
  · rw [h4] at hprod
    have hq_val : q' + 1 = 254601 := by omega
    rw [hq_val] at hq
    rw [show (254601 : ℕ) = 3 * 84867 by rfl] at hq
    exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 84867 ≠ 1) hq
  · rw [h8] at hprod
    have hq_val : q' + 1 = 127300 := by omega
    rw [hq_val] at hq
    rw [show (127300 : ℕ) = 2 * 63650 by rfl] at hq
    exact Nat.not_prime_mul (by decide : 2 ≠ 1) (by decide : 63650 ≠ 1) hq

private def oddPrimesUpTo577 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577]

private def checkPrefixOk (M P : ℕ) : Bool :=
  let num := 1018406 - P
  let den := 2 * M - P
  if den == 0 then false
  else if num % den != 0 then true
  else
    let q := num / den
    (q == 12419) || (q == 9607)

private def checkTree : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], M, P, k => if k < 2 then true else checkPrefixOk M P
  | p :: rest, M, P, k =>
    if M * p * (p + 2) ≥ 1018406 then
      if k < 2 then true else checkPrefixOk M P
    else
      checkTree rest (M * p) (P * (p - 1)) (k + 1) && checkTree rest M P k

private lemma checkTree_root_true : checkTree oddPrimesUpTo577 1 1 0 = true := by decide

private lemma list_prod_ge_one : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod
  | [], _ => le_refl 1
  | x :: xs, h => by
    have hx : 1 ≤ x := h x (by simp)
    have hxs : 1 ≤ xs.prod := list_prod_ge_one xs (fun y hy => h y (by simp [hy]))
    simp only [List.prod_cons]
    exact Nat.mul_pos hx hxs

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, Nat.Coprime a x) → Nat.Coprime a l.prod
  | [], _ => Nat.coprime_one_right a
  | x :: xs, h =>
    (h x (by simp)).mul_right (coprime_list_prod_right fun y hy => h y (by simp [hy]))

private lemma checkTree_sound :
    ∀ (avail ps : List ℕ) (M P k : ℕ),
      checkTree avail M P k = true →
      ps.Sublist avail →
      avail.Pairwise (· < ·) →
      (∀ x ∈ ps, x ≥ 3) →
      (k + ps.length ≥ 2) →
      (M * ps.prod) * (ps.foldl max 0 + 2) < 1018406 →
      checkPrefixOk (M * ps.prod) (P * (ps.map (· - 1)).prod) = true := by
  intro avail
  induction avail with
  | nil =>
    intro ps M P k htree hsub _ _ hlen _
    cases hsub
    simp only [List.length_nil, add_zero, List.prod_nil, List.map_nil, mul_one] at hlen ⊢
    simp only [checkTree, show ¬(k < 2) by omega, ite_false] at htree
    exact htree
  | cons p rest ih =>
    intro ps M P k htree hsub hpw hge hlen hbound
    have hrest_pw : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    cases hsub with
    | cons _ hsub' =>
      by_cases hcut : M * p * (p + 2) ≥ 1018406
      · cases ps with
        | nil =>
          simp only [List.length_nil, add_zero, List.prod_nil, List.map_nil, mul_one] at hlen ⊢
          simp only [checkTree, hcut, ite_true, show ¬(k < 2) by omega, ite_false] at htree
          exact htree
        | cons x xs =>
          exfalso
          have hx_in : x ∈ rest := hsub'.subset (by simp)
          have hpx : p < x := (List.pairwise_cons.mp hpw).1 x hx_in
          have hle_max : x ≤ (x :: xs).foldl max 0 := by
            have hstep : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc := by
              intro l
              induction l with
              | nil => intro acc; exact le_refl _
              | cons y ys ihy =>
                intro acc
                exact le_trans (le_max_left acc y) (ihy (max acc y))
            simpa [List.foldl] using hstep xs (max 0 x)
          have hprod_ge : x ≤ (x :: xs).prod := by
            have hxs_pos : 1 ≤ xs.prod := list_prod_ge_one xs (fun y hy => le_trans (by decide : 1 ≤ 3) (hge y (by simp [hy])))
            simp only [List.prod_cons]
            exact Nat.le_mul_of_pos_right x hxs_pos
          have h1 : M * p ≤ M * (x :: xs).prod := Nat.mul_le_mul_left M (le_trans (le_of_lt hpx) hprod_ge)
          have h2 : p + 2 ≤ (x :: xs).foldl max 0 + 2 := Nat.add_le_add_right (le_trans (le_of_lt hpx) hle_max) 2
          have h3 : M * p * (p + 2) ≤ M * (x :: xs).prod * ((x :: xs).foldl max 0 + 2) := Nat.mul_le_mul h1 h2
          omega
      · simp only [checkTree, hcut, ite_false, Bool.and_eq_true] at htree
        exact ih ps M P k htree.2 hsub' hrest_pw hge hlen hbound
    | cons_cons _ hsub' =>
      rename_i ps'
      have hge_p : p ≤ (p :: ps').foldl max 0 := by
        have hstep : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl max acc := by
          intro l
          induction l with
          | nil => intro acc; exact le_refl _
          | cons y ys ihy =>
            intro acc
            exact le_trans (le_max_left acc y) (ihy (max acc y))
        simpa [List.foldl] using hstep ps' (max 0 p)
      have hps'_pos : 1 ≤ ps'.prod :=
        list_prod_ge_one ps' (fun y hy => le_trans (by decide : 1 ≤ 3) (hge y (by simp [hy])))
      have hcut : ¬ (M * p * (p + 2) ≥ 1018406) := by
        simp only [List.prod_cons] at hbound
        have h1 : M * p ≤ M * (p * ps'.prod) := by
          rw [← mul_assoc]; exact Nat.le_mul_of_pos_right (M * p) hps'_pos
        have h2 : p + 2 ≤ (p :: ps').foldl max 0 + 2 := Nat.add_le_add_right hge_p 2
        have h3 : M * p * (p + 2) ≤ M * (p * ps'.prod) * ((p :: ps').foldl max 0 + 2) := Nat.mul_le_mul h1 h2
        omega
      simp only [checkTree, hcut, ite_false, Bool.and_eq_true] at htree
      have hbound' : (M * p * ps'.prod) * (ps'.foldl max 0 + 2) < 1018406 := by
        have hle_fold : ps'.foldl max 0 ≤ (p :: ps').foldl max 0 := by
          have hmono : ∀ (l : List ℕ) (a b : ℕ), a ≤ b → l.foldl max a ≤ l.foldl max b := by
            intro l
            induction l with
            | nil => intro a b h; exact h
            | cons y ys ihy =>
              intro a b h
              exact ihy (max a y) (max b y) (max_le_max_right y h)
          simpa [List.foldl] using hmono ps' 0 (max 0 p) (Nat.zero_le _)
        simp only [List.prod_cons] at hbound
        have hle_mul : (M * p * ps'.prod) * (ps'.foldl max 0 + 2) ≤ M * (p * ps'.prod) * ((p :: ps').foldl max 0 + 2) := by
          rw [mul_assoc M p ps'.prod]
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hle_fold 2)
        exact lt_of_le_of_lt hle_mul hbound
      have hres := ih ps' (M * p) (P * (p - 1)) (k + 1) htree.1 hsub' hrest_pw
        (fun x hx => hge x (by simp [hx])) (by simp at hlen; omega) hbound'
      simpa [List.prod_cons, List.map_cons, mul_assoc] using hres

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma pairwise_of_isStrictSorted :
    ∀ l : List ℕ, isStrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_isStrictSorted (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hrest)

private lemma oddPrimesUpTo577_pairwise : oddPrimesUpTo577.Pairwise (· < ·) :=
  pairwise_of_isStrictSorted oddPrimesUpTo577 (by decide)

private def hasSmallDiv (n : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23].any fun d => (d < n) && (n % d == 0)

private lemma not_prime_of_hasSmallDiv {n : ℕ} (h : hasSmallDiv n = true) : ¬ Nat.Prime n := by
  simp only [hasSmallDiv, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨d, hd_mem, hd_lt, hd_mod⟩
  intro hpr
  have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hd_mod
  have hd_gt1 : 1 < d := by
    rcases (by simpa using hd_mem : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 ∨ d = 23) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hpr.eq_one_or_self_of_dvd d hd_dvd with h1 | h2 <;> omega

private def isCoveredBelow583 (m : ℕ) : Bool :=
  (m < 3) || (m % 2 == 0) || hasSmallDiv m || (m ∈ oddPrimesUpTo577)

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => isCoveredBelow583 lo && checkRange (lo + 1) n

private lemma checkRange_sound :
    ∀ (n lo m : ℕ), checkRange lo n = true → lo ≤ m → m < lo + n → isCoveredBelow583 m = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, lo, m, h, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hm : m = lo
    · subst hm; exact h.1
    · exact checkRange_sound n (lo + 1) m h.2 (by omega) (by omega)

private lemma checkRange_0 : checkRange 0 200 = true := by decide
private lemma checkRange_200 : checkRange 200 200 = true := by decide
private lemma checkRange_400 : checkRange 400 183 = true := by decide

private lemma mem_oddPrimesUpTo577 {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hle : p ≤ 582) :
    p ∈ oddPrimesUpTo577 := by
  have hcov : isCoveredBelow583 p = true := by
    by_cases h1 : p < 200
    · exact checkRange_sound 200 0 p checkRange_0 (Nat.zero_le _) h1
    · by_cases h2 : p < 400
      · exact checkRange_sound 200 200 p checkRange_200 (by omega) h2
      · exact checkRange_sound 183 400 p checkRange_400 (by omega) (by omega)
  simp only [isCoveredBelow583, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcov
  rcases hcov with (((hlt3 | heven) | hdiv) | hin)
  · have := hp.two_le; omega
  · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero heven
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2eq <;> omega
  · exact (not_prime_of_hasSmallDiv hdiv hp).elim
  · exact hin

private lemma sublist_of_pairwise_subset :
    ∀ (l₁ l₂ : List ℕ), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x ∈ l₁, x ∈ l₂) → l₁.Sublist l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _ _ _; exact List.nil_sublist l₂
  | cons a as ih =>
    intro l₂ hpw1 hpw2 hsub
    induction l₂ with
    | nil =>
      exfalso
      exact List.not_mem_nil (hsub a (by simp))
    | cons b bs ih2 =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exfalso
        have ha_mem : a ∈ b :: bs := hsub a (by simp)
        rcases List.mem_cons.mp ha_mem with rfl | ha_bs
        · omega
        · have hba' : b < a := (List.pairwise_cons.mp hpw2).1 a ha_bs
          omega
      · apply List.Sublist.cons_cons
        apply ih bs (List.pairwise_cons.mp hpw1).2 (List.pairwise_cons.mp hpw2).2
        intro x hx
        have hx_in : x ∈ a :: bs := hsub x (by simp [hx])
        rcases List.mem_cons.mp hx_in with rfl | hx_bs
        · exfalso
          have := (List.pairwise_cons.mp hpw1).1 x hx
          omega
        · exact hx_bs
      · apply List.Sublist.cons
        apply ih2 (List.pairwise_cons.mp hpw2).2
        intro x hx
        have hx_in : x ∈ b :: bs := hsub x hx
        rcases List.mem_cons.mp hx_in with hxb | hx_bs
        · exfalso
          subst hxb
          rcases List.mem_cons.mp hx with hxa | hx_as
          · omega
          · have := (List.pairwise_cons.mp hpw1).1 x hx_as
            omega
        · exact hx_bs

private lemma totient_prod_of_pairwise_prime :
    ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ p ∈ l, p.Prime) →
      l.prod.totient = (l.map (· - 1)).prod := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p ps ih =>
    intro hpw hpr
    have hp : p.Prime := hpr p (by simp)
    have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (by simp [hq])
    have hcop : Nat.Coprime p ps.prod := by
      refine coprime_list_prod_right fun q hq => ?_
      have hq_pr : q.Prime := hps_pr q hq
      have hpq : p ≠ q := ne_of_lt ((List.pairwise_cons.mp hpw).1 q hq)
      exact (Nat.coprime_primes hp hq_pr).mpr hpq
    rw [List.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hp,
        ih (List.pairwise_cons.mp hpw).2 hps_pr, List.map_cons, List.prod_cons]

private lemma no_squarefree_odd_sol {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hsq : Squarefree m) (hm_not_prime : ¬ m.Prime)
    (heq : 2 * m - m.totient = 1018406) : False := by
  have hm0 : m ≠ 0 := by omega
  set S : Finset ℕ := m.primeFactors
  set L : List ℕ := S.sort (· ≤ ·)
  have hL_nodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem ?_ (hL_sorted.and hL_nodup)
    intro a b _ _ ⟨hle, hne⟩
    exact lt_of_le_of_ne hle hne
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ m.primeFactors := fun p => S.mem_sort (· ≤ ·)
  have hL_prime : ∀ p ∈ L, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors ((hL_mem p).mp hp)
  have hL_odd : ∀ p ∈ L, p ≠ 2 := by
    intro p hp h2
    subst h2
    have hdvd : 2 ∣ m := Nat.dvd_of_mem_primeFactors ((hL_mem 2).mp hp)
    rcases hm_odd with ⟨t, ht⟩
    rcases hdvd with ⟨s, hs⟩
    omega
  have hL_prod : L.prod = m := by
    have hprod_fin : ∏ p ∈ m.primeFactors, p = m :=
      Nat.prod_primeFactors_of_squarefree hsq
    calc L.prod = (L : Multiset ℕ).prod := rfl
      _ = S.val.prod := congrArg Multiset.prod (S.sort_eq (· ≤ ·))
      _ = ∏ p ∈ S, p := by rw [Finset.prod_eq_multiset_prod]; simp only [Multiset.map_id']
      _ = m := hprod_fin
  have hL_len : 2 ≤ L.length := by
    by_contra hlt
    have : L.length = 0 ∨ L.length = 1 := by omega
    rcases this with h0 | h1
    · have : L = [] := List.eq_nil_of_length_eq_zero h0
      rw [this] at hL_prod
      simp at hL_prod
      omega
    · obtain ⟨p, hp_eq⟩ := List.length_eq_one_iff.mp h1
      rw [hp_eq] at hL_prod
      simp at hL_prod
      subst hL_prod
      exact hm_not_prime (hL_prime p (by simp [hp_eq]))
  by_cases hlen2 : L.length = 2
  · obtain ⟨p, q, hpq_eq⟩ := List.length_eq_two.mp hlen2
    rw [hpq_eq] at hL_lt hL_prod hL_prime
    have hpq_lt : p < q := by simpa using hL_lt
    have hp : p.Prime := hL_prime p (by simp)
    have hq : q.Prime := hL_prime q (by simp)
    have hm_pq : p * q = m := by simpa using hL_prod
    have hphi : m.totient = (p - 1) * (q - 1) := by
      rw [← hm_pq, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq_lt)),
          Nat.totient_prime hp, Nat.totient_prime hq]
    rw [hphi, ← hm_pq] at heq
    exact no_two_primes_sol hp hq hpq_lt heq
  · have hlen3 : 3 ≤ L.length := by omega
    have hL_ne : L ≠ [] := by intro h; rw [h] at hlen3; simp at hlen3
    set ps := L.dropLast
    set q := L.getLast hL_ne
    have hL_split : L = ps ++ [q] := (List.dropLast_append_getLast hL_ne).symm
    have hps_len : 2 ≤ ps.length := by
      have := congrArg List.length hL_split
      simp at this
      omega
    have hps_lt : ps.Pairwise (· < ·) := by
      rw [hL_split, List.pairwise_append] at hL_lt
      exact hL_lt.1
    have hps_lt_q : ∀ p ∈ ps, p < q := by
      rw [hL_split, List.pairwise_append] at hL_lt
      intro p hp
      exact hL_lt.2.2 p hp q (by simp)
    have hq_pr : q.Prime := hL_prime q (by rw [hL_split]; simp)
    have hq_odd : q ≠ 2 := hL_odd q (by rw [hL_split]; simp)
    have hps_pr : ∀ p ∈ ps, p.Prime := fun p hp => hL_prime p (by rw [hL_split]; simp [hp])
    have hps_odd : ∀ p ∈ ps, p ≠ 2 := fun p hp => hL_odd p (by rw [hL_split]; simp [hp])
    have hps_ge3 : ∀ p ∈ ps, 3 ≤ p := by
      intro p hp
      have := (hps_pr p hp).two_le
      have := hps_odd p hp
      omega
    set M := ps.prod
    set P := (ps.map (· - 1)).prod
    have hm_Mq : m = M * q := by
      rw [← hL_prod, hL_split, List.prod_append]
      simp [M]
    have hM_phi : M.totient = P := totient_prod_of_pairwise_prime ps hps_lt hps_pr
    have hq_cop : Nat.Coprime M q := by
      refine (coprime_list_prod_right fun p hp => ?_).symm
      exact (Nat.coprime_primes hq_pr (hps_pr p hp)).mpr (ne_of_gt (hps_lt_q p hp))
    have hm_phi : m.totient = P * (q - 1) := by
      rw [hm_Mq, Nat.totient_mul hq_cop, hM_phi, Nat.totient_prime hq_pr]
    have hm_lt : m < 1018406 := by
      have hphi_lt : m.totient < m := Nat.totient_lt m (by omega)
      omega
    have hmax_lt_q : ps.foldl max 0 + 2 ≤ q := by
      have hfold_in : ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, x < q) → acc ≤ q - 2 →
          (∀ x ∈ l, x ≠ 2) → (∀ x ∈ l, x.Prime) → l.foldl max acc ≤ q - 2 := by
        intro l
        induction l with
        | nil => intro acc _ hacc _ _; exact hacc
        | cons x xs ihx =>
          intro acc hall hacc hodd hpr
          have hx_q : x < q := hall x (by simp)
          have hx_odd : x % 2 = 1 := (hpr x (by simp)).eq_two_or_odd.resolve_left (hodd x (by simp))
          have hq_odd' : q % 2 = 1 := hq_pr.eq_two_or_odd.resolve_left hq_odd
          have hx_le : x ≤ q - 2 := by omega
          exact ihx (max acc x) (fun y hy => hall y (by simp [hy]))
            (max_le hacc hx_le) (fun y hy => hodd y (by simp [hy]))
            (fun y hy => hpr y (by simp [hy]))
      have hq3 : 3 ≤ q := by have := hq_pr.two_le; omega
      have hle := hfold_in ps 0 hps_lt_q (by omega) hps_odd hps_pr
      omega
    have hbound : M * (ps.foldl max 0 + 2) < 1018406 := by
      have hM_le : M * (ps.foldl max 0 + 2) ≤ M * q := Nat.mul_le_mul_left M hmax_lt_q
      omega
    have hps_le582 : ∀ p ∈ ps, p ≤ 582 := by
      intro p hp
      have h3p : 3 * p ≤ M := by
        obtain ⟨a, ha_in, ha_ne⟩ : ∃ a ∈ ps, a ≠ p := by
          cases hps_eq : ps with
          | nil => rw [hps_eq] at hps_len; simp at hps_len
          | cons x xs =>
            cases xs with
            | nil => rw [hps_eq] at hps_len; simp at hps_len
            | cons y ys =>
              by_cases hxp : x = p
              · refine ⟨y, by simp, ?_⟩
                intro hyp
                rw [hps_eq] at hps_lt
                have := (List.pairwise_cons.mp hps_lt).1 y (by simp)
                omega
              · exact ⟨x, by simp, hxp⟩
        have hpa_dvd : a * p ∣ M := by
          have ha_pr := hps_pr a ha_in
          have hp_pr := hps_pr p hp
          exact ((Nat.coprime_primes ha_pr hp_pr).mpr ha_ne).mul_dvd_of_dvd_of_dvd
            (List.dvd_prod ha_in) (List.dvd_prod hp)
        have hM_pos : 0 < M := by
          refine Nat.pos_of_ne_zero (List.prod_ne_zero ?_)
          intro h0
          have := hps_ge3 0 h0
          omega
        have hap_le : a * p ≤ M := Nat.le_of_dvd hM_pos hpa_dvd
        have ha3 : 3 ≤ a := hps_ge3 a ha_in
        nlinarith
      have hp_lt_q : p < q := hps_lt_q p hp
      nlinarith
    have hsub : ps.Sublist oddPrimesUpTo577 :=
      sublist_of_pairwise_subset ps oddPrimesUpTo577 hps_lt oddPrimesUpTo577_pairwise
        (fun p hp => mem_oddPrimesUpTo577 (hps_pr p hp) (hps_odd p hp) (hps_le582 p hp))
    have hok : checkPrefixOk M P = true := by
      simpa [M, P] using checkTree_sound oddPrimesUpTo577 ps 1 1 0 checkTree_root_true hsub
        oddPrimesUpTo577_pairwise hps_ge3 (by omega) (by simpa [M] using hbound)
    have hP_lt_M : P < M := by
      rw [← hM_phi]
      have hM_ge2 : 1 < M := by
        cases hps_eq : ps with
        | nil => rw [hps_eq] at hps_len; simp at hps_len
        | cons x xs =>
          have hx3 : 3 ≤ x := hps_ge3 x (by simp [hps_eq])
          have hxs_pos : 1 ≤ xs.prod :=
            list_prod_ge_one xs (fun y hy => le_trans (by decide : 1 ≤ 3) (hps_ge3 y (by simp [hps_eq, hy])))
          simp only [M, hps_eq, List.prod_cons]
          nlinarith
      exact Nat.totient_lt M hM_ge2
    have hlin : (2 * M - P) * q = 1018406 - P := by
      have hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 2) hq_pr.two_le
      obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le' hq1
      rw [hm_phi, hm_Mq, hq', Nat.add_sub_cancel] at heq
      have hle1 : P * q' ≤ 2 * (M * (q' + 1)) :=
        le_trans (Nat.mul_le_mul (le_of_lt hP_lt_M) (Nat.le_succ q')) (Nat.le_mul_of_pos_left _ (by decide))
      have hsum : 1018406 + P * q' = 2 * (M * (q' + 1)) := by
        rw [← heq, Nat.sub_add_cancel hle1]
      have hP_mul : P * (q' + 1) ≤ 2 * M * (q' + 1) :=
        Nat.mul_le_mul_right (q' + 1) (le_trans (le_of_lt hP_lt_M) (Nat.le_mul_of_pos_left M (by decide)))
      have hadd : (2 * M - P) * q + P = 1018406 := by
        rw [hq', Nat.mul_sub_right_distrib]
        have hsub_add : 2 * M * (q' + 1) - P * (q' + 1) + P = 2 * M * (q' + 1) - P * q' := by
          have h1 : P * (q' + 1) = P * q' + P := by ring
          rw [h1]
          omega
        rw [hsub_add]
        have h2 : 2 * M * (q' + 1) = 2 * (M * (q' + 1)) := by ring
        rw [h2, ← hsum, Nat.add_sub_cancel]
      omega
    have hden_pos : 0 < 2 * M - P := by omega
    have hdiv_eq : (1018406 - P) % (2 * M - P) = 0 := by
      rw [← hlin, Nat.mul_mod_right]
    have hq_eq : (1018406 - P) / (2 * M - P) = q := by
      rw [← hlin, Nat.mul_div_cancel_left q hden_pos]
    have hden_f : (2 * M - P == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hmod_f : ((1018406 - P) % (2 * M - P) != 0) = false := by simp [hdiv_eq]
    unfold checkPrefixOk at hok
    simp only [hden_f, hmod_f, hq_eq, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with hq1 | hq2
    · rw [hq1, show (12419 : ℕ) = 11 * 1129 by rfl] at hq_pr
      exact Nat.not_prime_mul (by decide : 11 ≠ 1) (by decide : 1129 ≠ 1) hq_pr
    · rw [hq2, show (9607 : ℕ) = 13 * 739 by rfl] at hq_pr
      exact Nat.not_prime_mul (by decide : 13 ≠ 1) (by decide : 739 ≠ 1) hq_pr

theorem erdos_418.variants.soln :
    { 2 ^ (k + 1) * 509203 | k } ⊆ { (n - n.totient : ℕ) | n }ᶜ := by
  rintro x ⟨k, rfl⟩ ⟨n, hn⟩
  by_cases hn0 : n = 0
  · subst hn0; simp at hn
  by_cases hn1 : n = 1
  · subst hn1; simp at hn
  have hn_even : Even n := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hn3 : 3 ≤ n := by
      rcases hodd with ⟨t, ht⟩
      omega
    have hphi_even : Even n.totient := odd_totient_even_of_ge_three n hn3
    have hphi_le : n.totient ≤ n := Nat.totient_le n
    have hrhs_even : Even (2 ^ (k + 1) * 509203) := by
      rw [pow_succ']
      exact ⟨2 ^ k * 509203, by ring⟩
    rcases hodd with ⟨u, hu⟩
    rcases hphi_even with ⟨v, hv⟩
    rcases hrhs_even with ⟨w, hw⟩
    omega
  set a := n.factorization 2
  have ha1 : 1 ≤ a := by
    have h2n : 2 ^ 1 ∣ n := by simpa using even_iff_two_dvd.mp hn_even
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2n
  set m := n / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ a * m := (Nat.mul_div_cancel' h2a_dvd).symm
  have hm_odd : Odd m := by
    by_contra hme
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hme
    exact Nat.not_dvd_ordCompl Nat.prime_two hn0 hme
  by_cases hm1 : m = 1
  · rw [hm1, mul_one] at hn_eq
    rw [hn_eq, Nat.totient_prime_pow Nat.prime_two ha1] at hn
    have hsub : 2 ^ a - 2 ^ (a - 1) * (2 - 1) = 2 ^ (a - 1) := by
      have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      rw [h2a]
      omega
    rw [hsub] at hn
    have hdvd : 509203 ∣ 2 ^ (a - 1) := ⟨2 ^ (k + 1), by rw [hn, mul_comm]⟩
    have h509_2 := prime_509203.dvd_of_dvd_pow hdvd
    have := Nat.le_of_dvd (by decide) h509_2
    omega
  have hm3 : 3 ≤ m := by
    rcases hm_odd with ⟨t, ht⟩
    omega
  have hcop : Nat.Coprime (2 ^ a) m := by
    apply Nat.Coprime.pow_left
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hn0)
  have hphi_n : n.totient = 2 ^ (a - 1) * m.totient := by
    rw [hn_eq, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two ha1]
    simp
  have hsub_n : n - n.totient = 2 ^ (a - 1) * (2 * m - m.totient) := by
    have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    rw [hphi_n, hn_eq, h2a]
    have h1 : 2 ^ (a - 1) * 2 * m = 2 ^ (a - 1) * (2 * m) := by ring
    rw [h1, ← Nat.mul_sub_left_distrib]
  rw [hsub_n] at hn
  have h2m_even : Even (2 * m - m.totient) := by
    have hmt := odd_totient_even_of_ge_three m hm3
    have hle := Nat.totient_le m
    rcases hmt with ⟨v, hv⟩
    exact ⟨m - v, by omega⟩
  obtain ⟨r, hr1, hr_eq⟩ := eq_pow_two_mul_prime_of_mul hn h2m_even
  by_cases hm_pr : m.Prime
  · rw [Nat.totient_prime hm_pr] at hr_eq
    have hm_eq : m = 2 ^ r * 509203 - 1 := by omega
    rw [hm_eq] at hm_pr
    exact riesel_509203_not_prime r hr1 hm_pr
  · have hsq : Squarefree m := m_squarefree_of_eq hm_odd hm3 hr_eq
    have htwo_pr : ∃ p q, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m := by
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hp_odd : p ≠ 2 := by
        intro h2
        rw [h2] at hpm
        rcases hm_odd with ⟨t, ht⟩
        rcases hpm with ⟨s, hs⟩
        omega
      set c := m / p
      have hm_pc : m = p * c := (Nat.mul_div_cancel' hpm).symm
      have hc_ne1 : c ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hm_pc
        rw [hm_pc] at hm_pr
        exact hm_pr hp
      have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hm_pc; omega
      set q := c.minFac
      have hq : q.Prime := Nat.minFac_prime hc_ne1
      have hqc : q ∣ c := Nat.minFac_dvd c
      have hqm : q ∣ m := dvd_trans hqc ⟨p, by rw [hm_pc, mul_comm]⟩
      have hq_odd : q ≠ 2 := by
        intro h2
        rw [h2] at hqm
        rcases hm_odd with ⟨t, ht⟩
        rcases hqm with ⟨s, hs⟩
        omega
      have hpq : p ≠ q := by
        intro heq_pq
        rw [← heq_pq] at hqc
        have : p * p ∣ m := by
          rcases hqc with ⟨t, ht⟩
          exact ⟨t, by rw [hm_pc, ht]; ring⟩
        exact hp.not_isUnit (hsq p this)
      exact ⟨p, q, hp, hq, hp_odd, hq_odd, hpq, hpm, hqm⟩
    obtain ⟨p, q, hp, hq, hp_odd, hq_odd, hpq, hpm, hqm⟩ := htwo_pr
    have h4phi : 4 ∣ m.totient := four_dvd_totient_of_two_odd_primes hp hq hp_odd hq_odd hpq hpm hqm hsq
    have hr_one : r = 1 := by
      by_contra hrne
      have hr2 : 2 ≤ r := by omega
      have h4rhs : 4 ∣ 2 ^ r * 509203 := by
        have h42 : 4 ∣ 2 ^ r := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
          exact Nat.pow_dvd_pow 2 hr2
        exact dvd_mul_of_dvd_left h42 509203
      have hle : m.totient ≤ 2 * m := le_trans (Nat.totient_le m) (Nat.le_mul_of_pos_left m (by decide))
      have hsum : 2 ^ r * 509203 + m.totient = 2 * m := by rw [← hr_eq, Nat.sub_add_cancel hle]
      rcases h4phi with ⟨u, hu⟩
      rcases h4rhs with ⟨w, hw⟩
      rcases hm_odd with ⟨v, hv⟩
      rw [hu, hw, hv] at hsum
      have hmod := congrArg (· % 4) hsum
      have h1 : (4 * w + 4 * u) % 4 = 0 := by
        have : 4 * w + 4 * u = 4 * (w + u) := by ring
        rw [this, Nat.mul_mod_right]
      have h2 : (2 * (2 * v + 1)) % 4 = 2 := by
        have : 2 * (2 * v + 1) = 4 * v + 2 := by ring
        rw [this, Nat.mul_add_mod]
      rw [h1, h2] at hmod
      exact absurd hmod (by decide)
    rw [hr_one] at hr_eq
    exact no_squarefree_odd_sol hm_odd hm3 hsq hm_pr (by simpa using hr_eq)

end Erdos418

end
