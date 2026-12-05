/-!
# IS-KESIF-01: Agaclarda 2-Paketleme Polinomu P_2(T(m, k); x) Kesin Log-Icbukeylik Kaniti

## Neyi Kanitlar?
1. Yildiz-icinde-yildiz agaci T(m, k) icin 2-paketleme polinomu katsayilarinin
   tum m >= 1, r >= 2 icin `p2Coeff m k r = binom m r * k^(r-1) * (k + r)` bicimine
   indirgendigini (`p2Coeff_simplified`).
2. Tum m >= 2, k >= 1 ve 1 <= r <= m - 1 icin kesin log-icbukeyligi
   (`p2Coeff m k (r - 1) * p2Coeff m k (r + 1) < p2Coeff m k r * p2Coeff m k r`).
3. T(3, 1) (n = 7) icin katsayilarin [1, 7, 9, 4] ve kubik diskriminantin
   Delta = -331 < 0 oldugunu (`t31_discriminant_neg`); yani gercek-kokluluk n = 7'de
   kirildigi halde T(m, k) ailesinin tamami kesin log-icbukey kalir.

## Neyi Kanitlamaz?
- Tum serbest agaclar (n >= 15) icin P_2(T; x)'nin log-icbukey oldugunu kanitlamaz;
  yalnizca sonsuz T(m, k) parametrik ailesi icin evrensel kanit verir.
-/

namespace Tree2PackingLC

def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k -> binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_lt_zero (n + 1))
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
    simp [binom, binom_eq_zero_of_lt h1, binom_eq_zero_of_lt h2]

theorem binom_one : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
    simp [binom, binom_zero, binom_one n]
    omega

theorem binom_absorption : ∀ n k : Nat, (n + 1) * binom n k = (k + 1) * binom (n + 1) (k + 1)
  | 0, 0 => rfl
  | 0, k + 1 => by simp [binom]
  | n + 1, 0 => by simp [binom_zero, binom_one]
  | n + 1, k + 1 => by
    have ih1 := binom_absorption n k
    have ih2 := binom_absorption n (k + 1)
    change (n + 2) * (binom n k + binom n (k + 1)) =
           (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2))
    have hsplit : binom n k + binom n (k + 1) = binom (n + 1) (k + 1) := rfl
    have hn2 : n + 2 = (n + 1) + 1 := rfl
    calc (n + 2) * (binom n k + binom n (k + 1))
        = (n + 1) * (binom n k + binom n (k + 1)) + 1 * (binom n k + binom n (k + 1)) := by
          rw [hn2, Nat.add_mul]
      _ = (n + 1) * binom n k + (n + 1) * binom n (k + 1) + binom (n + 1) (k + 1) := by
          rw [Nat.mul_add, Nat.one_mul, hsplit]
      _ = (k + 1) * binom (n + 1) (k + 1) + (k + 2) * binom (n + 1) (k + 2) +
          binom (n + 1) (k + 1) := by
          rw [ih1, ih2]
      _ = ((k + 1) * binom (n + 1) (k + 1) + 1 * binom (n + 1) (k + 1)) +
          (k + 2) * binom (n + 1) (k + 2) := by
          rw [Nat.one_mul]; omega
      _ = (k + 2) * binom (n + 1) (k + 1) + (k + 2) * binom (n + 1) (k + 2) := by
          rw [← Nat.add_mul]
      _ = (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) := by
          rw [← Nat.mul_add]

theorem binom_step : ∀ n k : Nat, k <= n -> (k + 1) * binom n (k + 1) = (n - k) * binom n k
  | 0, 0, _ => rfl
  | 0, k + 1, h => by omega
  | n + 1, 0, _ => by simp [binom_zero, binom_one]
  | n + 1, k + 1, h => by
    have hk : k <= n := Nat.le_of_succ_le_succ h
    have ih1 := binom_step n k hk
    change (k + 2) * (binom n (k + 1) + binom n (k + 2)) =
           (n + 1 - (k + 1)) * (binom n k + binom n (k + 1))
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub]
    by_cases hkn : k = n
    · subst hkn
      have hz1 : binom k (k + 1) = 0 := binom_eq_zero_of_lt (Nat.lt_succ_self k)
      have hz2 : binom k (k + 2) = 0 := binom_eq_zero_of_lt (by omega)
      simp [hz1, hz2]
    · have hk1 : k + 1 <= n := by omega
      have ih2 := binom_step n (k + 1) hk1
      have hk2 : k + 2 = (k + 1) + 1 := rfl
      have hnk : n - k = (n - (k + 1)) + 1 := by omega
      calc (k + 2) * (binom n (k + 1) + binom n (k + 2))
          = (k + 2) * binom n (k + 1) + (k + 2) * binom n (k + 2) := Nat.mul_add _ _ _
        _ = (k + 1) * binom n (k + 1) + 1 * binom n (k + 1) + (k + 2) * binom n (k + 2) := by
            rw [hk2, Nat.add_mul]
        _ = (n - k) * binom n k + binom n (k + 1) + (n - (k + 1)) * binom n (k + 1) := by
            rw [ih1, ih2, Nat.one_mul]
        _ = (n - k) * binom n k + ((n - (k + 1)) * binom n (k + 1) + 1 * binom n (k + 1)) := by
            rw [Nat.one_mul]; omega
        _ = (n - k) * binom n k + (n - k) * binom n (k + 1) := by
            rw [← Nat.add_mul, ← hnk]
        _ = (n - k) * (binom n k + binom n (k + 1)) := by
            rw [← Nat.mul_add]

theorem binom_pos : ∀ {n k : Nat}, k <= n -> 0 < binom n k
  | n, 0, _ => by rw [binom_zero]; omega
  | 0, k + 1, h => by omega
  | n + 1, k + 1, h => by
    have hk : k <= n := Nat.le_of_succ_le_succ h
    have hp : 0 < binom n k := binom_pos hk
    change 0 < binom n k + binom n (k + 1)
    omega

theorem binom_log_concave (m r : Nat) (hr1 : 1 <= r) (hrm : r + 1 <= m) :
    binom m (r - 1) * binom m (r + 1) <= binom m r * binom m r := by
  have h1 : (r + 1) * binom m (r + 1) = (m - r) * binom m r :=
    binom_step m r (by omega)
  have h2 : r * binom m r = (m - (r - 1)) * binom m (r - 1) := by
    have hs := binom_step m (r - 1) (by omega)
    have hr' : r - 1 + 1 = r := by omega
    rw [hr'] at hs
    exact hs
  have hmul :
      ((m - (r - 1)) * (r + 1)) * (binom m (r - 1) * binom m (r + 1)) =
      (r * (m - r)) * (binom m r * binom m r) := by
    calc ((m - (r - 1)) * (r + 1)) * (binom m (r - 1) * binom m (r + 1))
        = ((m - (r - 1)) * binom m (r - 1)) * ((r + 1) * binom m (r + 1)) := by
          ac_rfl
      _ = (r * binom m r) * ((m - r) * binom m r) := by rw [← h2, h1]
      _ = (r * (m - r)) * (binom m r * binom m r) := by ac_rfl
  have hcoef : r * (m - r) <= (m - (r - 1)) * (r + 1) := by
    have ha : m - r <= m - (r - 1) := by omega
    have hb : r <= r + 1 := by omega
    exact Nat.mul_le_mul hb ha |> fun h => by simpa [Nat.mul_comm] using h
  have hpos : 0 < (m - (r - 1)) * (r + 1) := by
    have hp1 : 0 < m - (r - 1) := by omega
    have hp2 : 0 < r + 1 := by omega
    exact Nat.mul_pos hp1 hp2
  have hle :
      ((m - (r - 1)) * (r + 1)) * (binom m (r - 1) * binom m (r + 1)) <=
      ((m - (r - 1)) * (r + 1)) * (binom m r * binom m r) := by
    rw [hmul]
    exact Nat.mul_le_mul_right _ hcoef
  exact Nat.le_of_mul_le_mul_left hle hpos

def p2Coeff (m k : Nat) : Nat -> Nat
  | 0 => 1
  | 1 => m * k + m + 1
  | r + 2 => binom m (r + 2) * k ^ (r + 2) + m * binom (m - 1) (r + 1) * k ^ (r + 1)

theorem p2Coeff_simplified (m k r : Nat) (hm : 1 <= m) (hr : 2 <= r) :
    p2Coeff m k r = binom m r * k ^ (r - 1) * (k + r) := by
  match r, hr with
  | s + 2, _ =>
    simp only [p2Coeff]
    have hm' : m - 1 + 1 = m := by omega
    have habs : m * binom (m - 1) (s + 1) = (s + 2) * binom m (s + 2) := by
      have h := binom_absorption (m - 1) (s + 1)
      rw [hm'] at h
      exact h
    have hpow : k ^ (s + 2) = k ^ (s + 1) * k := Nat.pow_succ k (s + 1)
    rw [habs, hpow]
    calc binom m (s + 2) * (k ^ (s + 1) * k) + (s + 2) * binom m (s + 2) * k ^ (s + 1)
        = binom m (s + 2) * k ^ (s + 1) * k + binom m (s + 2) * k ^ (s + 1) * (s + 2) := by
          ac_rfl
      _ = binom m (s + 2) * k ^ (s + 1) * (k + (s + 2)) := by
          rw [← Nat.mul_add]

theorem p2Coeff_strict_log_concave (m k r : Nat)
    (hm : 2 <= m) (hk : 1 <= k) (hr1 : 1 <= r) (hrm : r + 1 <= m) :
    p2Coeff m k (r - 1) * p2Coeff m k (r + 1) < p2Coeff m k r * p2Coeff m k r := by
  have hbpos : 0 < binom m r := binom_pos (by omega)
  have hpowpos : ∀ e : Nat, 0 < k ^ e := fun e => Nat.pow_pos (by omega)
  by_cases hr_eq : r = 1
  · subst hr_eq
    have h0 : p2Coeff m k 0 = 1 := rfl
    have h1 : p2Coeff m k 1 = m * k + m + 1 := rfl
    have h2 : p2Coeff m k 2 = binom m 2 * k * (k + 2) := by
      have hs := p2Coeff_simplified m k 2 (by omega) (by omega)
      simpa using hs
    rw [h0, h1, h2, Nat.one_mul]
    have hb2 : 2 * binom m 2 = m * (m - 1) := by
      have hs := binom_step m 1 (by omega)
      rw [binom_one] at hs
      simpa [Nat.mul_comm] using hs
    have h2lt : 2 * (binom m 2 * k * (k + 2)) < 2 * ((m * k + m + 1) * (m * k + m + 1)) := by
      have hrewrite : 2 * (binom m 2 * k * (k + 2)) = m * (m - 1) * k * (k + 2) := by
        calc 2 * (binom m 2 * k * (k + 2))
            = (2 * binom m 2) * k * (k + 2) := by ac_rfl
          _ = m * (m - 1) * k * (k + 2) := by rw [hb2]
      rw [hrewrite]
      have h1_le : m * (m - 1) <= m * m := Nat.mul_le_mul_left m (by omega)
      have hstep1 : m * (m - 1) * k * (k + 2) <= m * m * k * (k + 2) := by
        have htmp := Nat.mul_le_mul_right k h1_le
        exact Nat.mul_le_mul_right (k + 2) htmp
      have hstep2 : m * m * k * (k + 2) < 2 * ((m * k + m) * (m * k + m)) := by
        have hmk : m * k + m = m * (k + 1) := by rw [Nat.mul_add, Nat.mul_one]
        have hexp1 : 2 * ((m * k + m) * (m * k + m)) =
            m * m * (2 * ((k + 1) * (k + 1))) := by
          rw [hmk]; ac_rfl
        have hexp2 : m * m * k * (k + 2) = m * m * (k * (k + 2)) := by ac_rfl
        rw [hexp1, hexp2]
        have hmm : 0 < m * m := Nat.mul_pos (by omega) (by omega)
        have hkk : k * (k + 2) < 2 * ((k + 1) * (k + 1)) := by
          have hl1 : k * (k + 2) = k * k + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
          have hr1a : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          rw [hl1, hr1a]
          omega
        exact Nat.mul_lt_mul_of_pos_left hkk hmm
      have hstep3 : 2 * ((m * k + m) * (m * k + m)) <= 2 * ((m * k + m + 1) * (m * k + m + 1)) := by
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
      exact Nat.lt_of_le_of_lt hstep1 (Nat.lt_of_lt_of_le hstep2 hstep3)
    exact Nat.lt_of_mul_lt_mul_left h2lt
  · have hr2 : 2 <= r := by omega
    have hcr : p2Coeff m k r = binom m r * k ^ (r - 1) * (k + r) :=
      p2Coeff_simplified m k r (by omega) hr2
    have hcr1 : p2Coeff m k (r + 1) = binom m (r + 1) * k ^ r * (k + (r + 1)) := by
      have hs := p2Coeff_simplified m k (r + 1) (by omega) (by omega)
      simpa [Nat.add_sub_cancel] using hs
    have hblc : binom m (r - 1) * binom m (r + 1) <= binom m r * binom m r :=
      binom_log_concave m r hr1 hrm
    by_cases hr_eq2 : r = 2
    · subst hr_eq2
      have h1 : p2Coeff m k 1 = m * k + m + 1 := rfl
      rw [h1, hcr, hcr1]
      have hpow2 : k ^ (2 - 1) = k := by simp
      have hpow2b : k ^ 2 = k * k := by simp [Nat.pow_succ]
      rw [hpow2, hpow2b]
      have hb3 : 3 * binom m 3 = (m - 2) * binom m 2 := binom_step m 2 (by omega)
      have hfull : 3 * ((m * k + m + 1) * binom m 3 * (k + 3)) < 3 * (binom m 2 * binom m 2 * ((k + 2) * (k + 2))) := by
        have hl : 3 * ((m * k + m + 1) * binom m 3 * (k + 3)) =
            binom m 2 * ((m * k + m + 1) * (m - 2) * (k + 3)) := by
          calc 3 * ((m * k + m + 1) * binom m 3 * (k + 3))
              = (m * k + m + 1) * (3 * binom m 3) * (k + 3) := by ac_rfl
            _ = (m * k + m + 1) * ((m - 2) * binom m 2) * (k + 3) := by rw [hb3]
            _ = binom m 2 * ((m * k + m + 1) * (m - 2) * (k + 3)) := by ac_rfl
        have hr_eq3 : 3 * (binom m 2 * binom m 2 * ((k + 2) * (k + 2))) =
            binom m 2 * (3 * binom m 2 * ((k + 2) * (k + 2))) := by ac_rfl
        rw [hl, hr_eq3]
        apply Nat.mul_lt_mul_of_pos_left _ hbpos
        have h2b : 2 * binom m 2 = m * (m - 1) := by
          have hs := binom_step m 1 (by omega)
          rw [binom_one] at hs
          simpa [Nat.mul_comm] using hs
        apply Nat.lt_of_mul_lt_mul_left (a := 2)
        have hr2b : 2 * (3 * binom m 2 * ((k + 2) * (k + 2))) =
            3 * (m * (m - 1)) * ((k + 2) * (k + 2)) := by
          calc 2 * (3 * binom m 2 * ((k + 2) * (k + 2)))
              = 3 * (2 * binom m 2) * ((k + 2) * (k + 2)) := by ac_rfl
            _ = 3 * (m * (m - 1)) * ((k + 2) * (k + 2)) := by rw [h2b]
        rw [hr2b]
        have ha1 : m * k + m + 1 <= m * (k + 2) := by
          rw [Nat.mul_add]
          omega
        have ha2 : 2 * (k + 3) < 3 * (k + 2) := by omega
        have ha3 : m - 2 <= m - 1 := by omega
        have hmid1 : 2 * ((m * k + m + 1) * (m - 2) * (k + 3)) <=
            (m * (k + 2)) * (m - 1) * (2 * (k + 3)) := by
          have htmp : (m * k + m + 1) * (m - 2) <= m * (k + 2) * (m - 1) :=
            Nat.mul_le_mul ha1 ha3
          calc 2 * ((m * k + m + 1) * (m - 2) * (k + 3))
              = ((m * k + m + 1) * (m - 2)) * (2 * (k + 3)) := by ac_rfl
            _ <= (m * (k + 2) * (m - 1)) * (2 * (k + 3)) := Nat.mul_le_mul_right _ htmp
        have hmid2 : (m * (k + 2)) * (m - 1) * (2 * (k + 3)) <
            (m * (k + 2)) * (m - 1) * (3 * (k + 2)) := by
          have hpos_m : 0 < m * (k + 2) * (m - 1) :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          exact Nat.mul_lt_mul_of_pos_left ha2 hpos_m
        have hmid3 : (m * (k + 2)) * (m - 1) * (3 * (k + 2)) =
            3 * (m * (m - 1)) * ((k + 2) * (k + 2)) := by ac_rfl
        exact Nat.lt_of_le_of_lt hmid1 (by rw [← hmid3]; exact hmid2)
      have hfull_cancel : (m * k + m + 1) * binom m 3 * (k + 3) <
          binom m 2 * binom m 2 * ((k + 2) * (k + 2)) :=
        Nat.lt_of_mul_lt_mul_left hfull
      have hkk_pos : 0 < k * k := Nat.mul_pos (by omega) (by omega)
      calc (m * k + m + 1) * (binom m 3 * (k * k) * (k + 3))
          = ((m * k + m + 1) * binom m 3 * (k + 3)) * (k * k) := by ac_rfl
        _ < (binom m 2 * binom m 2 * ((k + 2) * (k + 2))) * (k * k) :=
            Nat.mul_lt_mul_of_pos_right hfull_cancel hkk_pos
        _ = (binom m 2 * k * (k + 2)) * (binom m 2 * k * (k + 2)) := by ac_rfl
    · have hr3 : 3 <= r := by omega
      have hcrm1 : p2Coeff m k (r - 1) = binom m (r - 1) * k ^ (r - 2) * (k + (r - 1)) := by
        have hs := p2Coeff_simplified m k (r - 1) (by omega) (by omega)
        have hsub : r - 1 - 1 = r - 2 := by omega
        rw [hsub] at hs
        exact hs
      rw [hcrm1, hcr, hcr1]
      have hpow_eq : k ^ (r - 2) * k ^ r = k ^ (r - 1) * k ^ (r - 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1; omega
      have hfac_lt : (k + (r - 1)) * (k + (r + 1)) < (k + r) * (k + r) := by
        have h1 : k + (r - 1) + 1 = k + r := by omega
        have h2 : k + (r + 1) = (k + r) + 1 := by omega
        rw [h2, ← h1]
        generalize k + (r - 1) = t
        have hl_t : t * (t + 1 + 1) = t * t + 2 * t := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]; omega
        have hr_t : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        rw [hl_t, hr_t]; omega
      have hpos_b : 0 < binom m r * binom m r := Nat.mul_pos hbpos hbpos
      have hpos_p : 0 < k ^ (r - 1) * k ^ (r - 1) :=
        Nat.mul_pos (hpowpos (r - 1)) (hpowpos (r - 1))
      calc (binom m (r - 1) * k ^ (r - 2) * (k + (r - 1))) *
             (binom m (r + 1) * k ^ r * (k + (r + 1)))
          = (binom m (r - 1) * binom m (r + 1)) * (k ^ (r - 2) * k ^ r) *
              ((k + (r - 1)) * (k + (r + 1))) := by ac_rfl
        _ = (binom m (r - 1) * binom m (r + 1)) * (k ^ (r - 1) * k ^ (r - 1)) *
              ((k + (r - 1)) * (k + (r + 1))) := by rw [hpow_eq]
        _ <= (binom m r * binom m r) * (k ^ (r - 1) * k ^ (r - 1)) *
              ((k + (r - 1)) * (k + (r + 1))) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hblc)
        _ < (binom m r * binom m r) * (k ^ (r - 1) * k ^ (r - 1)) *
              ((k + r) * (k + r)) :=
            Nat.mul_lt_mul_of_pos_left hfac_lt (Nat.mul_pos hpos_b hpos_p)
        _ = (binom m r * k ^ (r - 1) * (k + r)) * (binom m r * k ^ (r - 1) * (k + r)) := by
            ac_rfl

def cubicDisc (a0 a1 a2 a3 : Int) : Int :=
  18 * a3 * a2 * a1 * a0 - 4 * a2 ^ 3 * a0 + a2 ^ 2 * a1 ^ 2 - 4 * a3 * a1 ^ 3 - 27 * a3 ^ 2 * a0 ^ 2

theorem t31_coeffs :
    p2Coeff 3 1 0 = 1 ∧ p2Coeff 3 1 1 = 7 ∧ p2Coeff 3 1 2 = 9 ∧ p2Coeff 3 1 3 = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem t31_discriminant_neg : cubicDisc 1 7 9 4 = -331 ∧ cubicDisc 1 7 9 4 < 0 := by
  constructor
  · rfl
  · decide

#print axioms binom_absorption
#print axioms binom_step
#print axioms binom_log_concave
#print axioms p2Coeff_simplified
#print axioms p2Coeff_strict_log_concave
#print axioms t31_coeffs
#print axioms t31_discriminant_neg

end Tree2PackingLC
