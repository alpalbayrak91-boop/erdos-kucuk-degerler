import Mathlib

/-!
# OEIS A189286: Complete Proofs of Conjecture 1 and Conjecture 2

Complete Mathlib4 formalization of conjecture_1, conjecture_2, and a_0..a_4
from FormalConjectures/OEIS/189286.lean (OeisA189286), verified with standard axioms only.
-/

namespace OeisA189286

def tTerm (k : ℕ) : ℚ := ((6 * k).choose (3 * k) * (3 * k).choose k : ℕ)

def a (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1), tTerm k * tTerm (n - k)) /
    (((2 * (n : ℚ)) - 1) * ((3 * n).choose n : ℚ))

theorem a_0 : a 0 = -1 := by norm_num [a, tTerm]
theorem a_1 : a 1 = 40 := by norm_num [a, tTerm, Finset.sum_range_succ, Nat.choose]
theorem a_2 : a 2 = 696 := by norm_num [a, tTerm, Finset.sum_range_succ, Nat.choose]
theorem a_3 : a 3 = 23408 := by norm_num [a, tTerm, Finset.sum_range_succ, Nat.choose]
theorem a_4 : a 4 = 969496 := by norm_num [a, tTerm, Finset.sum_range_succ, Nat.choose]

section HelpersConjecture1

private def tNat (k : ℕ) : ℕ := (6 * k).choose (3 * k) * (3 * k).choose k

private def vpAux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if 2 ≤ p ∧ 0 < n ∧ p ∣ n then 1 + vpAux p fuel (n / p) else 0

private def vp (p n : ℕ) : ℕ := vpAux p n n

private lemma lt_mul_of_two_le {p z : ℕ} (_hp2 : 2 ≤ p) (_hz : 0 < z) : z < p * z := by
  have _h : 2 * z ≤ p * z := Nat.mul_le_mul_right z _hp2
  omega

private lemma vpAux_eq_of_ge (p : ℕ) : ∀ {f₁ f₂ n : ℕ}, n ≤ f₁ → n ≤ f₂ →
    vpAux p f₁ n = vpAux p f₂ n
  | 0, f₂, n, _hf1, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; cases f₂ <;> simp [vpAux]
  | _f₁ + 1, 0, n, _, _hf2 => by
    have hn0 : n = 0 := by omega
    subst hn0; simp [vpAux]
  | f₁ + 1, f₂ + 1, n, _hf1, _hf2 => by
    simp only [vpAux]
    split_ifs with h
    · have _hdiv : n / p < n := Nat.div_lt_self h.2.1 h.1
      rw [vpAux_eq_of_ge p (by omega : n / p ≤ f₁) (by omega : n / p ≤ f₂)]
    · rfl

private lemma vp_of_not_dvd {p n : ℕ} (h : ¬ (2 ≤ p ∧ 0 < n ∧ p ∣ n)) : vp p n = 0 := by
  unfold vp
  cases n with
  | zero => simp [vpAux]
  | succ m =>
    simp only [vpAux, ite_eq_right_iff]
    rintro ⟨hp2, _, hd⟩
    exact False.elim (h ⟨hp2, Nat.succ_pos m, hd⟩)

private lemma vp_one (p : ℕ) : vp p 1 = 0 := by
  apply vp_of_not_dvd
  rintro ⟨_, _, hdvd⟩
  have _h := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma vp_eq_succ_of_dvd {p n : ℕ} (hp2 : 2 ≤ p) (hn : 0 < n) (hd : p ∣ n) :
    vp p n = 1 + vp p (n / p) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  unfold vp
  have hcond : 2 ≤ p ∧ 0 < f + 1 ∧ p ∣ f + 1 := ⟨hp2, hn, hd⟩
  have _hdiv : (f + 1) / p < f + 1 := Nat.div_lt_self hn hp2
  simp only [vpAux, hcond, and_self, ↓reduceIte]
  rw [vpAux_eq_of_ge p (by omega : (f + 1) / p ≤ f) le_rfl]

private lemma vp_mul {p : ℕ} (hp : p.Prime) : ∀ {x y : ℕ}, 0 < x → 0 < y →
    vp p (x * y) = vp p x + vp p y :=
  fun {x y} hx hy => by
    have hp2 : 2 ≤ p := hp.two_le
    induction hxy : x * y using Nat.strongRecOn generalizing x y with
    | ind m ih =>
      subst hxy
      by_cases hpx : p ∣ x
      · rcases hpx with ⟨x', rfl⟩
        have hx'_pos : 0 < x' := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hx
        have hdiv1 : (p * x') / p = x' := Nat.mul_div_cancel_left x' (by omega)
        have hdiv2 : (p * x' * y) / p = x' * y := by
          rw [mul_assoc]; exact Nat.mul_div_cancel_left (x' * y) (by omega)
        have hlt : x' * y < p * x' * y := by
          rw [mul_assoc]; exact lt_mul_of_two_le hp2 (Nat.mul_pos hx'_pos hy)
        rw [vp_eq_succ_of_dvd hp2 (Nat.mul_pos hx hy) ⟨x' * y, by ring⟩,
          vp_eq_succ_of_dvd hp2 hx ⟨x', rfl⟩, hdiv1, hdiv2,
          ih (x' * y) hlt hx'_pos hy rfl]
        omega
      · have hvx : vp p x = 0 := vp_of_not_dvd (fun h => hpx h.2.2)
        by_cases hpy : p ∣ y
        · rcases hpy with ⟨y', rfl⟩
          have hy'_pos : 0 < y' := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hy
          have hdiv1 : (p * y') / p = y' := Nat.mul_div_cancel_left y' (by omega)
          have hdiv2 : (x * (p * y')) / p = x * y' := by
            have heq : x * (p * y') = p * (x * y') := by ring
            rw [heq]; exact Nat.mul_div_cancel_left (x * y') (by omega)
          have hlt : x * y' < x * (p * y') := by
            have heq : x * (p * y') = p * (x * y') := by ring
            rw [heq]; exact lt_mul_of_two_le hp2 (Nat.mul_pos hx hy'_pos)
          rw [vp_eq_succ_of_dvd hp2 (Nat.mul_pos hx hy) ⟨x * y', by ring⟩,
            hvx, vp_eq_succ_of_dvd hp2 hy ⟨y', rfl⟩, hdiv1, hdiv2,
            ih (x * y') hlt hx hy'_pos rfl]
          omega
        · have hnot : ¬ (p ∣ x * y) := fun hd => (hp.dvd_mul.mp hd).elim hpx hpy
          rw [vp_of_not_dvd (fun h => hnot h.2.2), hvx, vp_of_not_dvd (fun h => hpy h.2.2)]

private lemma dvd_of_forall_prime_vp_le :
    ∀ x y : ℕ, 0 < x → 0 < y → (∀ p : ℕ, p.Prime → vp p x ≤ vp p y) → x ∣ y := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y hx hy hle
    by_cases hx1 : x = 1
    · subst hx1; exact one_dvd y
    · have _hx2 : 2 ≤ x := by omega
      set p := x.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpx : p ∣ x := Nat.minFac_dvd x
      clear_value p
      have hvp_pos : 1 ≤ vp p x := by rw [vp_eq_succ_of_dvd hp.two_le hx hpx]; omega
      have hvp_y : 1 ≤ vp p y := le_trans hvp_pos (hle p hp)
      have hpy : p ∣ y := by
        by_contra hnd
        rw [vp_of_not_dvd (fun h => hnd h.2.2)] at hvp_y; omega
      rcases hpx with ⟨x', rfl⟩
      rcases hpy with ⟨y', rfl⟩
      have hx'_pos : 0 < x' := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hx
      have hy'_pos : 0 < y' := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hy
      have hlt : x' < p * x' := lt_mul_of_two_le hp.two_le hx'_pos
      have hle' : ∀ q : ℕ, q.Prime → vp q x' ≤ vp q y' := by
        intro q hq
        have hq1 := hle q hq
        rw [vp_mul hq hp.pos hx'_pos, vp_mul hq hp.pos hy'_pos] at hq1
        omega
      exact mul_dvd_mul_left p (ih x' hlt y' hx'_pos hy'_pos hle')

private lemma pow_vp_dvd_and_not_succ {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ n : ℕ, 0 < n → p ^ (vp p n) ∣ n ∧ ¬ (p ^ (vp p n + 1) ∣ n) :=
  fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hpn : p ∣ n
      · rcases hpn with ⟨m, rfl⟩
        have hm_pos : 0 < m := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn
        have hlt : m < p * m := lt_mul_of_two_le hp2 hm_pos
        obtain ⟨hd, hnd⟩ := ih m hlt hm_pos
        have hdiv : (p * m) / p = m := Nat.mul_div_cancel_left m (by omega)
        rw [vp_eq_succ_of_dvd hp2 hn ⟨m, rfl⟩, hdiv]
        refine ⟨?_, ?_⟩
        · rw [show 1 + vp p m = vp p m + 1 by omega, pow_succ']
          exact mul_dvd_mul_left p hd
        · intro hbad
          rw [show 1 + vp p m + 1 = (vp p m + 1) + 1 by omega, pow_succ'] at hbad
          exact hnd (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) hbad)
      · rw [vp_of_not_dvd (fun h => hpn h.2.2)]
        simp [hpn]

private lemma vp_lt_pow_two : ∀ r : ℕ, r < 2 ^ r
  | 0 => by simp
  | r + 1 => by
    have _ih := vp_lt_pow_two r
    have _h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    rw [pow_succ]; omega

private lemma vp_le_of_le {p n M : ℕ} (hp2 : 2 ≤ p) (hn : 0 < n) (_hM : n ≤ M) :
    vp p n ≤ M := by
  obtain ⟨hd, _⟩ := pow_vp_dvd_and_not_succ hp2 n hn
  have _h1 : p ^ (vp p n) ≤ n := Nat.le_of_dvd hn hd
  have _h2 : 2 ^ (vp p n) ≤ p ^ (vp p n) := Nat.pow_le_pow_left hp2 (vp p n)
  have _h3 := vp_lt_pow_two (vp p n)
  omega

private lemma vp_eq_sum_range_dvd {p n M : ℕ} (hp2 : 2 ≤ p) (hn : 0 < n) (hM : n ≤ M) :
    vp p n = ∑ s ∈ Finset.range M, if p ^ (s + 1) ∣ n then 1 else 0 := by
  obtain ⟨hd, hnd⟩ := pow_vp_dvd_and_not_succ hp2 n hn
  have _hrM : vp p n ≤ M := vp_le_of_le hp2 hn hM
  have hcongr : ∀ s ∈ Finset.range M,
      (if p ^ (s + 1) ∣ n then 1 else 0) = (if s < vp p n then 1 else 0) := by
    intro s _
    by_cases hlt : s < vp p n
    · have hd_s : p ^ (s + 1) ∣ n :=
        dvd_trans (pow_dvd_pow p (by omega : s + 1 ≤ vp p n)) hd
      simp [hlt, hd_s]
    · have hnd_s : ¬ (p ^ (s + 1) ∣ n) := fun hbad =>
        hnd (dvd_trans (pow_dvd_pow p (by omega : vp p n + 1 ≤ s + 1)) hbad)
      simp [hlt, hnd_s]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
  have hfilt : (Finset.range M).filter (· < vp p n) = Finset.range (vp p n) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]
  simp

private lemma div_succ_eq {x q : ℕ} (hq : 0 < q) :
    (x + 1) / q = x / q + (if q ∣ (x + 1) then 1 else 0) := by
  have _hmod : q * (x / q) + x % q = x := Nat.div_add_mod x q
  have _hlt : x % q < q := Nat.mod_lt x hq
  by_cases heq : x % q + 1 = q
  · have hx1 : x + 1 = q * (x / q + 1) := by
      calc x + 1 = q * (x / q) + (x % q + 1) := by omega
        _ = q * (x / q + 1) := by rw [heq]; ring
    have hdvd : q ∣ (x + 1) := ⟨x / q + 1, hx1⟩
    simp only [hdvd, ↓reduceIte]
    rw [hx1, Nat.mul_div_right _ hq]
  · have hlt' : x % q + 1 < q := by omega
    have hx1 : x + 1 = (x % q + 1) + q * (x / q) := by omega
    have hrem : (x + 1) % q = x % q + 1 := by
      rw [hx1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
    have hndvd : ¬ (q ∣ (x + 1)) := by
      rw [Nat.dvd_iff_mod_eq_zero, hrem]; omega
    simp only [hndvd, ↓reduceIte, add_zero]
    rw [hx1, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hlt', zero_add]

private lemma vp_factorial_eq_sum_range {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∀ x : ℕ, x ≤ M → vp p x.factorial = ∑ s ∈ Finset.range M, x / (p ^ (s + 1))
  | 0, _ => by simp [vp_one]
  | x + 1, hxM => by
    rw [Nat.factorial_succ,
      vp_mul hp (Nat.succ_pos x) (Nat.factorial_pos x),
      vp_eq_sum_range_dvd hp.two_le (Nat.succ_pos x) hxM,
      vp_factorial_eq_sum_range hp M x (by omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hq : 0 < p ^ (s + 1) := Nat.pow_pos hp.pos
    simp only [Nat.succ_eq_add_one]
    rw [div_succ_eq hq, add_comm]

private lemma tNat_factorial_id (k : ℕ) :
    tNat k * ((3 * k).factorial * (2 * k).factorial * k.factorial) = (6 * k).factorial := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 * k ≤ 6 * k by omega)
  rw [show 6 * k - 3 * k = 3 * k by omega] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
  rw [show 3 * k - k = 2 * k by omega] at h2
  unfold tNat
  calc (6 * k).choose (3 * k) * (3 * k).choose k *
        ((3 * k).factorial * (2 * k).factorial * k.factorial)
      = (6 * k).choose (3 * k) * (3 * k).factorial *
        ((3 * k).choose k * k.factorial * (2 * k).factorial) := by ring
    _ = (6 * k).choose (3 * k) * (3 * k).factorial * (3 * k).factorial := by rw [h2]
    _ = (6 * k).factorial := h1

private lemma choose_3n_n_factorial_id (n : ℕ) :
    (3 * n).choose n * (n.factorial * (2 * n).factorial) = (3 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
  rw [show 3 * n - n = 2 * n by omega] at h
  calc (3 * n).choose n * (n.factorial * (2 * n).factorial)
      = (3 * n).choose n * n.factorial * (2 * n).factorial := by ring
    _ = (3 * n).factorial := h

private lemma vp_three_mul_three_fact : ∀ x : ℕ,
    vp 3 (3 * x).factorial = x + vp 3 x.factorial
  | 0 => by simp [vp_one]
  | x + 1 => by
    have hp3 : Nat.Prime 3 := by decide
    have hfact : (3 * (x + 1)).factorial =
        (3 * (x + 1)) * ((3 * x + 2) * ((3 * x + 1) * (3 * x).factorial)) := by
      rw [show 3 * (x + 1) = (3 * x + 2) + 1 by omega, Nat.factorial_succ,
        show 3 * x + 2 = (3 * x + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
    have hnd1 : vp 3 (3 * x + 1) = 0 := vp_of_not_dvd (fun ⟨_, _, hd⟩ => by omega)
    have hnd2 : vp 3 (3 * x + 2) = 0 := vp_of_not_dvd (fun ⟨_, _, hd⟩ => by omega)
    have hd3 : vp 3 (3 * (x + 1)) = 1 + vp 3 (x + 1) := by
      rw [vp_eq_succ_of_dvd (by omega) (by omega) ⟨x + 1, rfl⟩,
        Nat.mul_div_cancel_left (x + 1) (by omega)]
    have hp_a := Nat.mul_pos (by omega : 0 < 3 * x + 1) (Nat.factorial_pos (3 * x))
    have hp_b := Nat.mul_pos (by omega : 0 < 3 * x + 2) hp_a
    rw [hfact, vp_mul hp3 (by omega) hp_b, vp_mul hp3 (by omega) hp_a,
      vp_mul hp3 (by omega) (Nat.factorial_pos _), hd3, hnd2, hnd1,
      vp_three_mul_three_fact x, Nat.factorial_succ,
      vp_mul hp3 (by omega) (Nat.factorial_pos x)]
    omega

private lemma vp_three_case {n k m : ℕ} (hn : 1 ≤ n) (_hkm : k + m = n) :
    vp 3 ((2 * n - 1) * (3 * n).choose n) ≤ vp 3 (tNat k * tNat m) := by
  have hp3 : Nat.Prime 3 := by decide
  have ht_pos : ∀ j, 0 < tNat j := fun j =>
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have h_tk : ∀ j, vp 3 (tNat j) + 2 * vp 3 j.factorial = j := by
    intro j
    have hid := congrArg (vp 3) (tNat_factorial_id j)
    have hp_f := Nat.mul_pos (Nat.factorial_pos (3 * j)) (Nat.factorial_pos (2 * j))
    rw [vp_mul hp3 (ht_pos j) (Nat.mul_pos hp_f (Nat.factorial_pos j)),
      vp_mul hp3 hp_f (Nat.factorial_pos j),
      vp_mul hp3 (Nat.factorial_pos _) (Nat.factorial_pos _),
      show 6 * j = 3 * (2 * j) by omega,
      vp_three_mul_three_fact (2 * j), vp_three_mul_three_fact j] at hid
    omega
  have _h_ch3n : vp 3 ((3 * n).choose n) + vp 3 (2 * n).factorial = n := by
    have hid := congrArg (vp 3) (choose_3n_n_factorial_id n)
    rw [vp_mul hp3 (Nat.choose_pos (by omega))
          (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos (2 * n))),
      vp_mul hp3 (Nat.factorial_pos n) (Nat.factorial_pos (2 * n)),
      vp_three_mul_three_fact n] at hid
    omega
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hcat_id : (d + 1) * (2 * (d + 1)).choose (d + 1) =
      (2 * d + 1) * (2 * (2 * d).choose d) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show d + 1 ≤ 2 * (d + 1) by omega)
    rw [show 2 * (d + 1) - (d + 1) = d + 1 by omega] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2 * d by omega)
    rw [show 2 * d - d = d by omega] at h2
    have hfac2 : (2 * (d + 1)).factorial = 2 * (d + 1) * (2 * d + 1) * (2 * d).factorial := by
      rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      ring
    have hfac1 : (d + 1).factorial = (d + 1) * d.factorial := Nat.factorial_succ d
    have hm_eq :
        ((d + 1) * (2 * (d + 1)).choose (d + 1)) * ((d + 1) * d.factorial * d.factorial) =
        ((2 * d + 1) * (2 * (2 * d).choose d)) * ((d + 1) * d.factorial * d.factorial) := by
      calc ((d + 1) * (2 * (d + 1)).choose (d + 1)) * ((d + 1) * d.factorial * d.factorial)
          = (2 * (d + 1)).choose (d + 1) *
            ((d + 1) * d.factorial) * ((d + 1) * d.factorial) := by ring
        _ = (2 * (d + 1)).factorial := by rw [← hfac1]; exact h1
        _ = 2 * (d + 1) * (2 * d + 1) * ((2 * d).choose d * d.factorial * d.factorial) := by
            rw [hfac2, ← h2]
        _ = ((2 * d + 1) * (2 * (2 * d).choose d)) *
            ((d + 1) * d.factorial * d.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos d)) (Nat.factorial_pos d)) hm_eq
  have _hvp_2d1 : vp 3 (2 * (d + 1) - 1) ≤ vp 3 ((2 * (d + 1)).choose (d + 1)) := by
    rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega]
    by_cases hd3 : 3 ∣ (2 * d + 1)
    · have hnd_d1 : vp 3 (d + 1) = 0 := vp_of_not_dvd (fun ⟨_, _, hd⟩ => by omega)
      have hnd_2 : vp 3 2 = 0 := vp_of_not_dvd (fun ⟨_, _, hd⟩ => by omega)
      have hid := congrArg (vp 3) hcat_id
      rw [vp_mul hp3 (by omega) (Nat.choose_pos (by omega)),
        vp_mul hp3 (by omega) (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))),
        vp_mul hp3 (by omega) (Nat.choose_pos (by omega)), hnd_d1, hnd_2] at hid
      omega
    · rw [vp_of_not_dvd (fun h => hd3 h.2.2)]; omega
  have hmult_id :
      (2 * (d + 1)).choose (d + 1) * ((d + 1).choose k * (d + 1).choose k) *
        (k.factorial * k.factorial * (m.factorial * m.factorial)) =
      (2 * (d + 1)).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show d + 1 ≤ 2 * (d + 1) by omega)
    rw [show 2 * (d + 1) - (d + 1) = d + 1 by omega] at h1
    have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ d + 1 by omega)
    rw [show d + 1 - k = m by omega] at h2
    calc (2 * (d + 1)).choose (d + 1) * ((d + 1).choose k * (d + 1).choose k) *
          (k.factorial * k.factorial * (m.factorial * m.factorial))
        = (2 * (d + 1)).choose (d + 1) *
          ((d + 1).choose k * k.factorial * m.factorial) *
          ((d + 1).choose k * k.factorial * m.factorial) := by ring
      _ = (2 * (d + 1)).choose (d + 1) * (d + 1).factorial * (d + 1).factorial := by rw [h2]
      _ = (2 * (d + 1)).factorial := h1
  have _hvp_mult : vp 3 ((2 * (d + 1)).choose (d + 1)) + 2 * vp 3 k.factorial +
      2 * vp 3 m.factorial ≤ vp 3 (2 * (d + 1)).factorial := by
    have hid := congrArg (vp 3) hmult_id
    have hck_pos : 0 < (d + 1).choose k := Nat.choose_pos (by omega)
    have hkk_pos := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k)
    have hmm_pos := Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)
    rw [vp_mul hp3 (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.mul_pos hck_pos hck_pos))
          (Nat.mul_pos hkk_pos hmm_pos),
      vp_mul hp3 (Nat.choose_pos (by omega)) (Nat.mul_pos hck_pos hck_pos),
      vp_mul hp3 hkk_pos hmm_pos,
      vp_mul hp3 (Nat.factorial_pos k) (Nat.factorial_pos k),
      vp_mul hp3 (Nat.factorial_pos m) (Nat.factorial_pos m)] at hid
    omega
  have _htk := h_tk k
  have _htm := h_tk m
  rw [vp_mul hp3 (by omega) (Nat.choose_pos (by omega)),
    vp_mul hp3 (ht_pos k) (ht_pos m)]
  omega

private lemma div_eq_of_bounds {X q c : ℕ} (_hlo : q * c ≤ X) (hhi : X < q * (c + 1)) :
    X / q = c := by
  have hq : 0 < q := by by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hhi
  have _hdiv : q * (X / q) + X % q = X := Nat.div_add_mod X q
  have _hmod : X % q < q := Nat.mod_lt X hq
  have _hle : X / q ≤ c := by
    by_contra hgt
    have _h1 : q * (c + 1) ≤ q * (X / q) := Nat.mul_le_mul_left q (by omega)
    omega
  have _hge : c ≤ X / q := by
    by_contra hlt
    have _h1 : q * (X / q + 1) ≤ q * c := Nat.mul_le_mul_left q (by omega)
    have _h2 : q * (X / q) + q ≤ q * c := by linarith
    omega
  omega

private lemma u_step_ge_zero {u q : ℕ} (_hq : 0 < q) (_hu : u < q) :
    (3 * u) / q + (2 * u) / q ≤ (6 * u) / q := by
  by_cases h1 : 6 * u < q
  · rw [div_eq_of_bounds (c := 0) (by omega) (by omega),
      div_eq_of_bounds (c := 0) (by omega) (by omega),
      div_eq_of_bounds (c := 0) (by omega) (by omega)]
  · by_cases h2 : 6 * u < 2 * q
    · rw [div_eq_of_bounds (c := 0) (by omega) (by omega),
        div_eq_of_bounds (c := 0) (by omega) (by omega),
        div_eq_of_bounds (c := 1) (by omega) (by omega)]; omega
    · by_cases h3 : 6 * u < 3 * q
      · rw [div_eq_of_bounds (c := 1) (by omega) (by omega),
          div_eq_of_bounds (c := 0) (by omega) (by omega),
          div_eq_of_bounds (c := 2) (by omega) (by omega)]; omega
      · by_cases h4 : 6 * u < 4 * q
        · rw [div_eq_of_bounds (c := 1) (by omega) (by omega),
            div_eq_of_bounds (c := 1) (by omega) (by omega),
            div_eq_of_bounds (c := 3) (by omega) (by omega)]; omega
        · by_cases h5 : 6 * u < 5 * q
          · rw [div_eq_of_bounds (c := 2) (by omega) (by omega),
              div_eq_of_bounds (c := 1) (by omega) (by omega),
              div_eq_of_bounds (c := 4) (by omega) (by omega)]; omega
          · rw [div_eq_of_bounds (c := 2) (by omega) (by omega),
              div_eq_of_bounds (c := 1) (by omega) (by omega),
              div_eq_of_bounds (c := 5) (by omega) (by omega)]; omega

private lemma u_step_ge_one {u q : ℕ} (_hq : 0 < q) (_hu : u < q) (_hge : q ≤ 6 * u) :
    (3 * u) / q + (2 * u) / q + 1 ≤ (6 * u) / q := by
  by_cases h2 : 6 * u < 2 * q
  · rw [div_eq_of_bounds (c := 0) (by omega) (by omega),
      div_eq_of_bounds (c := 0) (by omega) (by omega),
      div_eq_of_bounds (c := 1) (by omega) (by omega)]
  · by_cases h3 : 6 * u < 3 * q
    · rw [div_eq_of_bounds (c := 1) (by omega) (by omega),
        div_eq_of_bounds (c := 0) (by omega) (by omega),
        div_eq_of_bounds (c := 2) (by omega) (by omega)]
    · by_cases h4 : 6 * u < 4 * q
      · rw [div_eq_of_bounds (c := 1) (by omega) (by omega),
          div_eq_of_bounds (c := 1) (by omega) (by omega),
          div_eq_of_bounds (c := 3) (by omega) (by omega)]
      · by_cases h5 : 6 * u < 5 * q
        · rw [div_eq_of_bounds (c := 2) (by omega) (by omega),
            div_eq_of_bounds (c := 1) (by omega) (by omega),
            div_eq_of_bounds (c := 4) (by omega) (by omega)]
        · rw [div_eq_of_bounds (c := 2) (by omega) (by omega),
            div_eq_of_bounds (c := 1) (by omega) (by omega),
            div_eq_of_bounds (c := 5) (by omega) (by omega)]; omega

private lemma w_step_le_one (w q : ℕ) (hq : 0 < q) :
    (3 * w) / q ≤ (2 * w) / q + w / q + 1 := by
  have _h3 : q * ((3 * w) / q) + (3 * w) % q = 3 * w := Nat.div_add_mod (3 * w) q
  have _h2 : q * ((2 * w) / q) + (2 * w) % q = 2 * w := Nat.div_add_mod (2 * w) q
  have _h1 : q * (w / q) + w % q = w := Nat.div_add_mod w q
  have _hm2 : (2 * w) % q < q := Nat.mod_lt (2 * w) hq
  have _hm1 : w % q < q := Nat.mod_lt w hq
  by_contra hgt
  have hge2 : (2 * w) / q + w / q + 2 ≤ (3 * w) / q := by omega
  have _hmul : q * ((2 * w) / q + w / q + 2) ≤ q * ((3 * w) / q) :=
    Nat.mul_le_mul_left q hge2
  have _hexp : q * ((2 * w) / q + w / q + 2) =
    q * ((2 * w) / q) + q * (w / q) + 2 * q := by ring
  omega

private lemma dvd_2n_sub_one_iff {a_sum w q : ℕ} (_hq2 : 2 ≤ q)
    (_hn1 : 1 ≤ q * a_sum + w) (_hw : w < 2 * q)
    (hdvd : q ∣ (2 * (q * a_sum + w) - 1)) :
    2 * w = q + 1 ∨ 2 * w = 3 * q + 1 := by
  rcases hdvd with ⟨t, _ht⟩
  have _hlin : 2 * (q * a_sum) + 2 * w = q * t + 1 := by omega
  have _ht_ge : 2 * a_sum ≤ t := by
    by_contra hlt
    have hmul : q * (t + 1) ≤ q * (2 * a_sum) := Nat.mul_le_mul_left q (by omega)
    have _hmul' : q * t + q ≤ 2 * (q * a_sum) := by linarith
    omega
  let r := t - 2 * a_sum
  have _hr_eq : q * t = 2 * (q * a_sum) + q * r := by
    have ht_eq : t = 2 * a_sum + r := by omega
    rw [ht_eq]; ring
  have h2w : 2 * w = q * r + 1 := by omega
  have _hr_lt4 : r < 4 := by
    by_contra hge4
    have _h1 : q * 4 ≤ q * r := Nat.mul_le_mul_left q (by omega)
    omega
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with hr | hr | hr | hr <;>
    rw [hr] at h2w <;> omega

private lemma pointwise_q_step {n k m q : ℕ} (hq2 : 2 ≤ q) (_hq3 : q ≠ 3)
    (_hn1 : 1 ≤ n) (hkm : k + m = n) :
    (if q ∣ (2 * n - 1) then 1 else 0) + (3 * n) / q +
      (3 * k) / q + (2 * k) / q + k / q + (3 * m) / q + (2 * m) / q + m / q ≤
      (6 * k) / q + (6 * m) / q + (2 * n) / q + n / q := by
  have hq : 0 < q := by omega
  let ak := k / q; let u := k % q
  let am := m / q; let v := m % q
  have hk_eq : k = u + q * ak := (Nat.mod_add_div k q).symm
  have hm_eq : m = v + q * am := (Nat.mod_add_div m q).symm
  have hu_lt : u < q := Nat.mod_lt k hq
  have hv_lt : v < q := Nat.mod_lt m hq
  let w := u + v
  have hn_eq : n = w + q * (ak + am) := by
    calc n = k + m := hkm.symm
      _ = (u + q * ak) + (v + q * am) := by rw [hk_eq, hm_eq]
      _ = w + q * (ak + am) := by dsimp [w]; ring
  have hmul_div : ∀ c x a r : ℕ, x = r + q * a → (c * x) / q = (c * r) / q + c * a := by
    intro c x a r hx
    rw [hx, show c * (r + q * a) = c * r + q * (c * a) by ring,
      Nat.add_mul_div_left _ _ hq]
  rw [hmul_div 3 n (ak + am) w hn_eq, hmul_div 2 n (ak + am) w hn_eq,
    show n / q = w / q + (ak + am) by rw [hn_eq, Nat.add_mul_div_left _ _ hq],
    hmul_div 6 k ak u hk_eq, hmul_div 3 k ak u hk_eq, hmul_div 2 k ak u hk_eq,
    show k / q = ak from rfl,
    hmul_div 6 m am v hm_eq, hmul_div 3 m am v hm_eq, hmul_div 2 m am v hm_eq,
    show m / q = am from rfl]
  have _hu0 := u_step_ge_zero hq hu_lt
  have _hv0 := u_step_ge_zero hq hv_lt
  by_cases hdvd : q ∣ (2 * n - 1)
  · simp only [hdvd, ↓reduceIte]
    have hn_eq' : n = q * (ak + am) + w := by linarith
    have hdvd' : q ∣ (2 * (q * (ak + am) + w) - 1) := by rwa [← hn_eq']
    have hcases := dvd_2n_sub_one_iff hq2 (by omega) (by omega) hdvd'
    have _hq5 : 5 ≤ q := by omega
    have _hw_zero : (3 * w) / q = (2 * w) / q + w / q := by
      rcases hcases with _h1 | _h3
      · rw [div_eq_of_bounds (X := 3 * w) (q := q) (c := 1) (by omega) (by omega),
          div_eq_of_bounds (X := 2 * w) (q := q) (c := 1) (by omega) (by omega),
          div_eq_of_bounds (X := w) (q := q) (c := 0) (by omega) (by omega)]
      · rw [div_eq_of_bounds (X := 3 * w) (q := q) (c := 4) (by omega) (by omega),
          div_eq_of_bounds (X := 2 * w) (q := q) (c := 3) (by omega) (by omega),
          div_eq_of_bounds (X := w) (q := q) (c := 1) (by omega) (by omega)]
    have huv_ge : q ≤ 6 * u ∨ q ≤ 6 * v := by
      have _h6w : 6 * w = 6 * u + 6 * v := by dsimp [w]; omega
      omega
    rcases huv_ge with hu1 | hv1
    · have _hu1 := u_step_ge_one hq hu_lt hu1; omega
    · have _hv1 := u_step_ge_one hq hv_lt hv1; omega
  · simp only [hdvd, ↓reduceIte]
    by_cases huv_lt : 6 * u < q ∧ 6 * v < q
    · have _h3w : 3 * w < q := by dsimp [w]; omega
      have _hw0 : (3 * w) / q = (2 * w) / q + w / q := by
        rw [div_eq_of_bounds (X := 3 * w) (q := q) (c := 0) (by omega) (by omega),
          div_eq_of_bounds (X := 2 * w) (q := q) (c := 0) (by omega) (by omega),
          div_eq_of_bounds (X := w) (q := q) (c := 0) (by omega) (by omega)]
      omega
    · have huv_ge : q ≤ 6 * u ∨ q ≤ 6 * v := by omega
      have _hw_le := w_step_le_one w q hq
      rcases huv_ge with hu1 | hv1
      · have _hu1 := u_step_ge_one hq hu_lt hu1; omega
      · have _hv1 := u_step_ge_one hq hv_lt hv1; omega

private lemma vp_ne_three_case {p n k m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hn : 1 ≤ n) (hkm : k + m = n) :
    vp p ((2 * n - 1) * (3 * n).choose n) ≤ vp p (tNat k * tNat m) := by
  let M := 6 * n
  have ht_pos : ∀ j, 0 < tNat j := fun j =>
    Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have h_tk : ∀ j, j ≤ n →
      vp p (tNat j) + vp p (3 * j).factorial + vp p (2 * j).factorial + vp p j.factorial =
        vp p (6 * j).factorial := by
    intro j _
    have hid := congrArg (vp p) (tNat_factorial_id j)
    have hp_f := Nat.mul_pos (Nat.factorial_pos (3 * j)) (Nat.factorial_pos (2 * j))
    rw [vp_mul hp (ht_pos j) (Nat.mul_pos hp_f (Nat.factorial_pos j)),
      vp_mul hp hp_f (Nat.factorial_pos j),
      vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _)] at hid
    omega
  have h_ch3n : vp p ((3 * n).choose n) + vp p n.factorial + vp p (2 * n).factorial =
      vp p (3 * n).factorial := by
    have hid := congrArg (vp p) (choose_3n_n_factorial_id n)
    rw [vp_mul hp (Nat.choose_pos (by omega))
          (Nat.mul_pos (Nat.factorial_pos n) (Nat.factorial_pos (2 * n))),
      vp_mul hp (Nat.factorial_pos n) (Nat.factorial_pos (2 * n))] at hid
    omega
  have htk := h_tk k (by omega)
  have htm := h_tk m (by omega)
  rw [vp_factorial_eq_sum_range hp M (6 * k) (by omega),
    vp_factorial_eq_sum_range hp M (3 * k) (by omega),
    vp_factorial_eq_sum_range hp M (2 * k) (by omega),
    vp_factorial_eq_sum_range hp M k (by omega)] at htk
  rw [vp_factorial_eq_sum_range hp M (6 * m) (by omega),
    vp_factorial_eq_sum_range hp M (3 * m) (by omega),
    vp_factorial_eq_sum_range hp M (2 * m) (by omega),
    vp_factorial_eq_sum_range hp M m (by omega)] at htm
  rw [vp_factorial_eq_sum_range hp M (3 * n) (by omega),
    vp_factorial_eq_sum_range hp M (2 * n) (by omega),
    vp_factorial_eq_sum_range hp M n (by omega)] at h_ch3n
  have _hvp_2n1 := vp_eq_sum_range_dvd hp.two_le
    (by omega : 0 < 2 * n - 1) (show 2 * n - 1 ≤ M by omega)
  have hsum_le :
      (∑ s ∈ Finset.range M, ((if p ^ (s + 1) ∣ (2 * n - 1) then 1 else 0) +
        (3 * n) / p ^ (s + 1) + (3 * k) / p ^ (s + 1) + (2 * k) / p ^ (s + 1) +
        k / p ^ (s + 1) + (3 * m) / p ^ (s + 1) + (2 * m) / p ^ (s + 1) +
        m / p ^ (s + 1))) ≤
      ∑ s ∈ Finset.range M, ((6 * k) / p ^ (s + 1) + (6 * m) / p ^ (s + 1) +
        (2 * n) / p ^ (s + 1) + n / p ^ (s + 1)) := by
    refine Finset.sum_le_sum fun s _ => ?_
    have hq2 : 2 ≤ p ^ (s + 1) := by
      calc 2 ≤ p ^ 1 := by simp [hp.two_le]
        _ ≤ p ^ (s + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hq3 : p ^ (s + 1) ≠ 3 := by
      intro heq
      rcases (by omega : s = 0 ∨ 1 ≤ s) with rfl | _hs1
      · simp at heq; exact hp3 heq
      · have _hge4 : 4 ≤ p ^ (s + 1) := by
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ p ^ (s + 1) := Nat.pow_le_pow_left hp.two_le (s + 1)
        omega
    exact pointwise_q_step hq2 hq3 hn hkm
  simp only [Finset.sum_add_distrib] at hsum_le
  rw [vp_mul hp (by omega) (Nat.choose_pos (by omega)),
    vp_mul hp (ht_pos k) (ht_pos m)]
  omega

private lemma term_dvd {n k m : ℕ} (hn : 1 ≤ n) (hkm : k + m = n) :
    ((2 * n - 1) * (3 * n).choose n) ∣ (tNat k * tNat m) := by
  refine dvd_of_forall_prime_vp_le _ _
    (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
    (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
      (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))))
    fun p hp => ?_
  by_cases hp3 : p = 3
  · subst hp3; exact vp_three_case hn hkm
  · exact vp_ne_three_case hp hp3 hn hkm

end HelpersConjecture1

theorem conjecture_1 (n : ℕ) : (a n).den = 1 := by
  by_cases hn0 : n = 0
  · subst hn0; norm_num [a, tTerm]
  · have hn : 1 ≤ n := by omega
    let D : ℕ := (2 * n - 1) * (3 * n).choose n
    let S : ℕ := ∑ k ∈ Finset.range (n + 1), tNat k * tNat (n - k)
    have hD_dvd_S : D ∣ S := by
      refine Finset.dvd_sum fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact term_dvd hn (Nat.add_sub_cancel' hk_le)
    rcases hD_dvd_S with ⟨q, hS_eq⟩
    have _hD_pos : 0 < D := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
    have hD_q_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_eq : ((2 * (n : ℚ)) - 1) * ((3 * n).choose n : ℚ) = (D : ℚ) := by
      dsimp [D]
      rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2 * n by omega)]
      norm_num
    have hnum_eq : (∑ k ∈ Finset.range (n + 1), tTerm k * tTerm (n - k)) = (S : ℚ) := by
      dsimp [S, tTerm, tNat]
      push_cast
      rfl
    have ha_eq_q : a n = (q : ℚ) := by
      unfold a
      rw [hnum_eq, hden_eq, hS_eq, Nat.cast_mul, mul_div_cancel_left₀ (q : ℚ) hD_q_ne]
    rw [ha_eq_q]
    exact Rat.den_natCast q

section HelpersConjecture2

private lemma choose_6k_3k_le (k : ℕ) : (6 * k).choose (3 * k) ≤ 64 ^ k := by
  have h1 : (6 * k).choose (3 * k) ≤ ∑ j ∈ Finset.range (6 * k + 1), (6 * k).choose j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose] at h1
  have h2 : (2 : ℕ) ^ (6 * k) = 64 ^ k := by rw [pow_mul]; norm_num
  omega

private lemma pow_64_le_choose_6k_3k (k : ℕ) : 64 ^ k ≤ (6 * k + 1) * (6 * k).choose (3 * k) := by
  have h1 : (2 : ℕ) ^ (6 * k) = ∑ j ∈ Finset.range (6 * k + 1), (6 * k).choose j :=
    (Nat.sum_range_choose (6 * k)).symm
  have h2 : ∑ j ∈ Finset.range (6 * k + 1), (6 * k).choose j ≤
      ∑ _j ∈ Finset.range (6 * k + 1), (6 * k).choose (3 * k) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hmid : 6 * k / 2 = 3 * k := by omega
    simpa [hmid] using Nat.choose_le_middle j (6 * k)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  have h3 : (2 : ℕ) ^ (6 * k) = 64 ^ k := by rw [pow_mul]; norm_num
  omega

private lemma four_pow_mul_choose_3k_k_le (k : ℕ) : 4 ^ k * (3 * k).choose k ≤ 27 ^ k := by
  have hbin : (1 + 2 : ℕ) ^ (3 * k) =
      ∑ m ∈ Finset.range (3 * k + 1), 1 ^ m * 2 ^ (3 * k - m) * (3 * k).choose m :=
    add_pow 1 2 (3 * k)
  have h1 : 1 ^ k * 2 ^ (3 * k - k) * (3 * k).choose k ≤ (1 + 2 : ℕ) ^ (3 * k) := by
    rw [hbin]
    exact Finset.single_le_sum
      (f := fun m => 1 ^ m * 2 ^ (3 * k - m) * (3 * k).choose m)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  have h2 : 1 ^ k * 2 ^ (3 * k - k) = 4 ^ k := by
    rw [one_pow, one_mul, show 3 * k - k = 2 * k by omega, pow_mul]; norm_num
  have h3 : (1 + 2 : ℕ) ^ (3 * k) = 27 ^ k := by
    rw [show (1 + 2 : ℕ) = 3 by rfl, pow_mul]; norm_num
  rw [h2, h3] at h1
  exact h1

private lemma term_3k_le_peak (k m : ℕ) (hm : m ≤ 3 * k) :
    2 ^ (3 * k - m) * (3 * k).choose m ≤ 2 ^ (2 * k) * (3 * k).choose k := by
  have hstep_inc : ∀ j < k,
      2 ^ (3 * k - j) * (3 * k).choose j ≤ 2 ^ (3 * k - (j + 1)) * (3 * k).choose (j + 1) := by
    intro j hj
    have hmul := Nat.choose_succ_right_eq (3 * k) j
    have hpow : 2 ^ (3 * k - j) = 2 * 2 ^ (3 * k - (j + 1)) := by
      rw [show 3 * k - j = (3 * k - (j + 1)) + 1 by omega, pow_succ']
    have hle : (2 ^ (3 * k - j) * (3 * k).choose j) * (j + 1) ≤
        (2 ^ (3 * k - (j + 1)) * (3 * k).choose (j + 1)) * (j + 1) := by
      rw [hpow, mul_assoc (2 ^ (3 * k - (j + 1))), hmul]
      have : 2 * (j + 1) ≤ 3 * k - j := by omega
      calc 2 * 2 ^ (3 * k - (j + 1)) * (3 * k).choose j * (j + 1)
          = 2 ^ (3 * k - (j + 1)) * ((3 * k).choose j * (2 * (j + 1))) := by ring
        _ ≤ 2 ^ (3 * k - (j + 1)) * ((3 * k).choose j * (3 * k - j)) := by gcongr
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos j)
  have hstep_dec : ∀ j, k ≤ j → j < 3 * k →
      2 ^ (3 * k - (j + 1)) * (3 * k).choose (j + 1) ≤ 2 ^ (3 * k - j) * (3 * k).choose j := by
    intro j hkj hj
    have hmul := Nat.choose_succ_right_eq (3 * k) j
    have hpow : 2 ^ (3 * k - j) = 2 * 2 ^ (3 * k - (j + 1)) := by
      rw [show 3 * k - j = (3 * k - (j + 1)) + 1 by omega, pow_succ']
    have hle : (2 ^ (3 * k - (j + 1)) * (3 * k).choose (j + 1)) * (j + 1) ≤
        (2 ^ (3 * k - j) * (3 * k).choose j) * (j + 1) := by
      rw [hpow, mul_assoc (2 ^ (3 * k - (j + 1))), hmul]
      have : 3 * k - j ≤ 2 * (j + 1) := by omega
      calc 2 ^ (3 * k - (j + 1)) * ((3 * k).choose j * (3 * k - j))
          ≤ 2 ^ (3 * k - (j + 1)) * ((3 * k).choose j * (2 * (j + 1))) := by gcongr
        _ = 2 * 2 ^ (3 * k - (j + 1)) * (3 * k).choose j * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos j)
  by_cases hmk : m ≤ k
  · have : ∀ d, m + d ≤ k →
        2 ^ (3 * k - m) * (3 * k).choose m ≤ 2 ^ (3 * k - (m + d)) * (3 * k).choose (m + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hstep_inc (m + d) (by omega))
    simpa [Nat.add_sub_cancel' hmk, show 3 * k - k = 2 * k by omega] using this (k - m) (by omega)
  · have hkm : k ≤ m := by omega
    have : ∀ d, k + d ≤ 3 * k →
        2 ^ (3 * k - (k + d)) * (3 * k).choose (k + d) ≤ 2 ^ (3 * k - k) * (3 * k).choose k := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (hstep_dec (k + d) (by omega) (by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_cancel' hkm, show 3 * k - k = 2 * k by omega] using this (m - k) (by omega)

private lemma pow_27_le_choose_3k_k (k : ℕ) :
    27 ^ k ≤ (3 * k + 1) * (4 ^ k * (3 * k).choose k) := by
  have hbin : (1 + 2 : ℕ) ^ (3 * k) =
      ∑ m ∈ Finset.range (3 * k + 1), 1 ^ m * 2 ^ (3 * k - m) * (3 * k).choose m :=
    add_pow 1 2 (3 * k)
  have hsum : ∑ m ∈ Finset.range (3 * k + 1), 1 ^ m * 2 ^ (3 * k - m) * (3 * k).choose m ≤
      ∑ _m ∈ Finset.range (3 * k + 1), (2 ^ (2 * k) * (3 * k).choose k) := by
    refine Finset.sum_le_sum fun m hm => ?_
    rw [one_pow, one_mul]
    exact term_3k_le_peak k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have h2 : (2 : ℕ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  have h3 : (1 + 2 : ℕ) ^ (3 * k) = 27 ^ k := by
    rw [show (1 + 2 : ℕ) = 3 by rfl, pow_mul]; norm_num
  rw [h2] at hsum
  rw [h3] at hbin
  omega

private lemma tTerm_nat_le (k : ℕ) : (6 * k).choose (3 * k) * (3 * k).choose k ≤ 432 ^ k := by
  have h1 := choose_6k_3k_le k
  have h2 := four_pow_mul_choose_3k_k_le k
  have h3 : 4 ^ k * ((6 * k).choose (3 * k) * (3 * k).choose k) ≤ 4 ^ k * 432 ^ k := by
    calc 4 ^ k * ((6 * k).choose (3 * k) * (3 * k).choose k)
        = (6 * k).choose (3 * k) * (4 ^ k * (3 * k).choose k) := by ring
      _ ≤ 64 ^ k * 27 ^ k := Nat.mul_le_mul h1 h2
      _ = (64 * 27) ^ k := (Nat.mul_pow 64 27 k).symm
      _ = (4 * 432) ^ k := by norm_num
      _ = 4 ^ k * 432 ^ k := Nat.mul_pow 4 432 k
  exact Nat.le_of_mul_le_mul_left h3 (by positivity)

private lemma a_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    (64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2) ≤ (a n : ℝ) := by
  have hpos_den1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpos_ch : (0 : ℝ) < ((3 * n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 3 * n)
  have hsum : (tTerm n : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ) := by
    have h0 := Finset.single_le_sum
      (f := fun k => (tTerm k : ℝ) * (tTerm (n - k) : ℝ))
      (fun k _ => by
        have hk1 : (0 : ℝ) ≤ (tTerm k : ℝ) := by unfold tTerm; positivity
        have hk2 : (0 : ℝ) ≤ (tTerm (n - k) : ℝ) := by unfold tTerm; positivity
        exact mul_nonneg hk1 hk2)
      (Finset.mem_range.mpr (Nat.succ_pos n))
    have ht0 : (tTerm 0 : ℝ) = 1 := by simp [tTerm]
    simpa [ht0] using h0
  have ha_eq : (a n : ℝ) =
      (∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)) /
        ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
    unfold a
    push_cast
    rfl
  rw [ha_eq]
  have hstep1 : ((6 * n).choose (3 * n) : ℝ) / (2 * (n : ℝ) - 1) ≤
      (∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)) /
        ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
    rw [div_le_div_iff₀ hpos_den1 (mul_pos hpos_den1 hpos_ch)]
    have ht_eq : (tTerm n : ℝ) = ((6 * n).choose (3 * n) : ℝ) * ((3 * n).choose n : ℝ) := by
      unfold tTerm; push_cast; rfl
    calc ((6 * n).choose (3 * n) : ℝ) * ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ))
        = (tTerm n : ℝ) * (2 * (n : ℝ) - 1) := by rw [ht_eq]; ring
      _ ≤ (∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)) *
            (2 * (n : ℝ) - 1) := by gcongr
  have hch_lb : (64 : ℝ) ^ n ≤ (6 * (n : ℝ) + 1) * ((6 * n).choose (3 * n) : ℝ) := by
    exact_mod_cast pow_64_le_choose_6k_3k n
  have hpoly : (6 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1) ≤ 12 * (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hstep2 : (64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2) ≤
      ((6 * n).choose (3 * n) : ℝ) / (2 * (n : ℝ) - 1) := by
    have hpos12 : (0 : ℝ) < 12 * (n : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos12 hpos_den1]
    have hmul1 : (64 : ℝ) ^ n * (2 * (n : ℝ) - 1) ≤
        ((6 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1)) * ((6 * n).choose (3 * n) : ℝ) := by
      calc (64 : ℝ) ^ n * (2 * (n : ℝ) - 1)
          ≤ ((6 * (n : ℝ) + 1) * ((6 * n).choose (3 * n) : ℝ)) * (2 * (n : ℝ) - 1) := by gcongr
        _ = ((6 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1)) * ((6 * n).choose (3 * n) : ℝ) := by ring
    calc (64 : ℝ) ^ n * (2 * (n : ℝ) - 1)
        ≤ ((6 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1)) * ((6 * n).choose (3 * n) : ℝ) := hmul1
      _ ≤ (12 * (n : ℝ) ^ 2) * ((6 * n).choose (3 * n) : ℝ) := by gcongr
      _ = ((6 * n).choose (3 * n) : ℝ) * (12 * (n : ℝ) ^ 2) := by ring
  exact hstep2.trans hstep1

private lemma a_upper_bound (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) ≤ (8 * (n : ℝ)) * (64 : ℝ) ^ n := by
  have hpos_den1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpos_ch : (0 : ℝ) < ((3 * n).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n ≤ 3 * n)
  have ha_eq : (a n : ℝ) =
      (∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)) /
        ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
    unfold a; push_cast; rfl
  rw [ha_eq, div_le_iff₀ (mul_pos hpos_den1 hpos_ch)]
  have hsum : ∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ) ≤
      ((n : ℝ) + 1) * (432 : ℝ) ^ n := by
    calc ∑ k ∈ Finset.range (n + 1), (tTerm k : ℝ) * (tTerm (n - k) : ℝ)
        ≤ ∑ _k ∈ Finset.range (n + 1), (432 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have ht1 : (tTerm k : ℝ) ≤ (432 : ℝ) ^ k := by
            unfold tTerm; exact_mod_cast tTerm_nat_le k
          have ht2 : (tTerm (n - k) : ℝ) ≤ (432 : ℝ) ^ (n - k) := by
            unfold tTerm; exact_mod_cast tTerm_nat_le (n - k)
          calc (tTerm k : ℝ) * (tTerm (n - k) : ℝ)
              ≤ (432 : ℝ) ^ k * (432 : ℝ) ^ (n - k) :=
                mul_le_mul ht1 ht2 (by unfold tTerm; positivity) (by positivity)
            _ = (432 : ℝ) ^ (k + (n - k)) := (pow_add 432 k (n - k)).symm
            _ = (432 : ℝ) ^ n := by rw [Nat.add_sub_cancel' hk_le]
      _ = ((n : ℝ) + 1) * (432 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h27 : (27 : ℝ) ^ n ≤ (3 * (n : ℝ) + 1) * ((4 : ℝ) ^ n * ((3 * n).choose n : ℝ)) := by
    exact_mod_cast pow_27_le_choose_3k_k n
  have hpoly : ((n : ℝ) + 1) * (3 * (n : ℝ) + 1) ≤ (8 * (n : ℝ)) * (2 * (n : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hmul : ((n : ℝ) + 1) * (432 : ℝ) ^ n * (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n ≤
      (8 * (n : ℝ)) * (64 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) *
        (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n := by
    have h432 : (432 : ℝ) ^ n * (4 : ℝ) ^ n = (64 : ℝ) ^ n * (27 : ℝ) ^ n := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc ((n : ℝ) + 1) * (432 : ℝ) ^ n * (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n
        = (((n : ℝ) + 1) * (3 * (n : ℝ) + 1)) * ((432 : ℝ) ^ n * (4 : ℝ) ^ n) := by ring
      _ = (((n : ℝ) + 1) * (3 * (n : ℝ) + 1)) * ((64 : ℝ) ^ n * (27 : ℝ) ^ n) := by rw [h432]
      _ ≤ ((8 * (n : ℝ)) * (2 * (n : ℝ) - 1)) * ((64 : ℝ) ^ n *
            ((3 * (n : ℝ) + 1) * ((4 : ℝ) ^ n * ((3 * n).choose n : ℝ)))) := by gcongr
      _ = (8 * (n : ℝ)) * (64 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) *
            (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n := by ring
  have hpos_fac : (0 : ℝ) < (3 * (n : ℝ) + 1) * (4 : ℝ) ^ n := by positivity
  have hstep : ((n : ℝ) + 1) * (432 : ℝ) ^ n ≤
      (8 * (n : ℝ)) * (64 : ℝ) ^ n * ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
    nlinarith [hmul, hpos_fac]
  exact hsum.trans hstep

private lemma tendsto_const_mul_pow_rpow_inv (C : ℝ) (hC : 0 < C) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ => (C * (n : ℝ) ^ d) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto (fun n : ℕ => (Real.log C + (d : ℝ) * Real.log (n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (Real.log C)
    have h2 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
    have h3 : Filter.Tendsto (fun n : ℕ => (d : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using h2.const_mul (d : ℝ)
    have h4 := h1.add h3
    simp only [add_zero] at h4
    refine h4.congr fun n => ?_
    ring
  have hexp : Filter.Tendsto
      (fun n : ℕ => Real.exp ((Real.log C + (d : ℝ) * Real.log (n : ℝ)) / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have _hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos (by positivity)]
  congr 1
  rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]
  ring

end HelpersConjecture2

theorem conjecture_2 :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 64) := by
  have hlb : Filter.Tendsto (fun n : ℕ => (64 : ℝ) / (12 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds 64) := by
    simpa [Pi.div_def] using
      (tendsto_const_nhds (x := (64 : ℝ))).div
        (tendsto_const_mul_pow_rpow_inv 12 (by norm_num) 2) one_ne_zero
  have hub : Filter.Tendsto (fun n : ℕ => (8 * (n : ℝ) ^ 1) ^ (1 / (n : ℝ)) * (64 : ℝ))
      Filter.atTop (nhds 64) := by
    simpa using (tendsto_const_mul_pow_rpow_inv 8 (by norm_num) 1).mul_const (64 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hub ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h64 : ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hn_ne, Real.rpow_one]
    calc (64 : ℝ) / (12 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ))
        = ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) / (12 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ)) := by rw [h64]
      _ = ((64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2)) ^ (1 / (n : ℝ)) :=
          (Real.div_rpow (by positivity) (by positivity) _).symm
      _ ≤ (a n : ℝ) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (a_lower_bound n hn) (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h64 : ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hn_ne, Real.rpow_one]
    have ha_nn : (0 : ℝ) ≤ (a n : ℝ) :=
      (by positivity : (0 : ℝ) ≤ (64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2)).trans (a_lower_bound n hn)
    calc (a n : ℝ) ^ (1 / (n : ℝ))
        ≤ ((8 * (n : ℝ)) * (64 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow ha_nn (a_upper_bound n hn) (by positivity)
      _ = (8 * (n : ℝ) ^ 1) ^ (1 / (n : ℝ)) * ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) := by
          rw [pow_one, Real.mul_rpow (by positivity) (by positivity)]
      _ = (8 * (n : ℝ) ^ 1) ^ (1 / (n : ℝ)) * 64 := by rw [h64]

end OeisA189286

#print axioms OeisA189286.a_0
#print axioms OeisA189286.a_1
#print axioms OeisA189286.a_2
#print axioms OeisA189286.a_3
#print axioms OeisA189286.a_4
#print axioms OeisA189286.conjecture_1
#print axioms OeisA189286.conjecture_2
