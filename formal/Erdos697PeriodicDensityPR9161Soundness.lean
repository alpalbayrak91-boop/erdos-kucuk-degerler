/-!
# Erdos697PeriodicDensityPR9161Soundness

Target: google-deepmind/formal-conjectures PR #9161 (FormalConjectures/ErdosProblems/697.lean):
discrete periodic counting, divisor-periodicity, union bound, and injective quotient map
underlying Erdos697.density_exists and Erdos697.erdos_697.variants.delta_lt.

What this file proves (universally, Pure-Init Lean 4, zero sorry):
1. countP_add_period, countP_blocks, countP_decompose: exact periodic block decomposition
   countP P n = (n / p) * countP P p + countP P (n % p) for any periodic decidable predicate.
2. countP_le and countP_sandwich: exact upper/lower integer sandwich around (n / p) * countP P p.
3. dvd_add_iff_left_nat: d | period -> (d | (n + period) <-> d | n).
4. countP_exists_mem_le: exact union bound countP (exists d in ds, d | n) <= sum_d countP (d | n).
5. kappa_repr, kappa_pos, kappa_inj, kappa_mul_lt_d: exact properties of kappa(d) = (d - 1) / m
   for d > 1 with d % m = 1 % m (integer cross-multiplied form of 1 / d < 1 / (kappa(d) * m)).

What this file does NOT prove:
- Real-valued Filter.Tendsto density convergence and Real.log_exp harmonic bound
  (Mathlib analytic steps in PR #9161).
-/

namespace Erdos697PR9161

def countP (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n + 1 => countP P n + if P n then 1 else 0

theorem countP_le (P : Nat → Prop) [DecidablePred P] : ∀ n : Nat, countP P n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    simp only [countP]
    have ih := countP_le P n
    split <;> omega

theorem countP_mono_pred {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ k, P k → Q k) : ∀ n : Nat, countP P n ≤ countP Q n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    simp only [countP]
    have ih := countP_mono_pred h n
    split
    · rename_i hp
      have hq : Q n := h n hp
      split
      · omega
      · rename_i hnq; exact absurd hq hnq
    · split <;> omega

theorem countP_or_le (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    ∀ n : Nat, countP (fun k => P k ∨ Q k) n ≤ countP P n + countP Q n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    simp only [countP]
    have ih := countP_or_le P Q n
    split
    · rename_i hpq
      split
      · split <;> omega
      · rename_i hnp
        split
        · omega
        · rename_i hnq
          cases hpq with
          | inl hp => exact absurd hp hnp
          | inr hq => exact absurd hq hnq
    · split <;> split <;> omega

theorem countP_add_period (P : Nat → Prop) [DecidablePred P] (p : Nat)
    (hP : ∀ k, P (k + p) ↔ P k) : ∀ n : Nat, countP P (n + p) = countP P n + countP P p
  | 0 => by simp [countP]
  | n + 1 => by
    have ih := countP_add_period P p hP n
    have hstep : n + 1 + p = (n + p) + 1 := by omega
    rw [hstep]
    simp only [countP]
    have hiff := hP n
    split
    · rename_i hp'
      have hp : P n := hiff.mp hp'
      split
      · omega
      · rename_i hnp; exact absurd hp hnp
    · rename_i hnp'
      split
      · rename_i hp; exact absurd (hiff.mpr hp) hnp'
      · omega

theorem countP_blocks (P : Nat → Prop) [DecidablePred P] (p : Nat)
    (hP : ∀ k, P (k + p) ↔ P k) : ∀ q r : Nat, countP P (q * p + r) = q * countP P p + countP P r
  | 0, r => by simp
  | q + 1, r => by
    have h1 : (q + 1) * p + r = (q * p + r) + p := by
      rw [Nat.succ_mul]; omega
    rw [h1, countP_add_period P p hP (q * p + r), countP_blocks P p hP q r, Nat.succ_mul]
    omega

theorem countP_decompose (P : Nat → Prop) [DecidablePred P] (p : Nat)
    (hP : ∀ k, P (k + p) ↔ P k) (n : Nat) :
    countP P n = (n / p) * countP P p + countP P (n % p) := by
  have hdiv : (n / p) * p + n % p = n := by
    have h := Nat.div_add_mod n p
    rw [Nat.mul_comm] at h
    exact h
  calc
    countP P n = countP P ((n / p) * p + n % p) := congrArg (countP P) hdiv.symm
    _ = (n / p) * countP P p + countP P (n % p) := countP_blocks P p hP (n / p) (n % p)

theorem countP_sandwich (P : Nat → Prop) [DecidablePred P] (p : Nat) (hp : 0 < p)
    (hP : ∀ k, P (k + p) ↔ P k) (n : Nat) :
    (n / p) * countP P p ≤ countP P n ∧ countP P n ≤ (n / p) * countP P p + p := by
  have hdec := countP_decompose P p hP n
  have hrem : countP P (n % p) ≤ n % p := countP_le P (n % p)
  have hmod : n % p < p := Nat.mod_lt n hp
  omega

theorem dvd_add_iff_left_nat {d period n : Nat} (hd : d ∣ period) :
    d ∣ (n + period) ↔ d ∣ n := by
  rcases hd with ⟨k, rfl⟩
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m - k, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨m + k, ?_⟩
    rw [Nat.mul_add]

def sumCounts (ds : List Nat) (period : Nat) : Nat :=
  match ds with
  | [] => 0
  | d :: rest => countP (fun k => d ∣ k) period + sumCounts rest period

theorem countP_exists_mem_le (ds : List Nat) (period : Nat) :
    countP (fun k => ∃ d ∈ ds, d ∣ k) period ≤ sumCounts ds period := by
  induction ds with
  | nil =>
    have hz : ∀ n, countP (fun k => ∃ d ∈ ([] : List Nat), d ∣ k) n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        simp only [countP, ih]
        split
        · rename_i h; rcases h with ⟨_, hmem, _⟩; cases hmem
        · rfl
    rw [hz]
    exact Nat.le_refl 0
  | cons d rest ih =>
    simp only [sumCounts]
    have hmono : countP (fun k => ∃ x ∈ d :: rest, x ∣ k) period ≤
        countP (fun k => d ∣ k ∨ ∃ x ∈ rest, x ∣ k) period := by
      apply countP_mono_pred
      intro k hk
      rcases hk with ⟨x, hx, hxk⟩
      cases hx with
      | head => exact Or.inl hxk
      | tail _ hmem => exact Or.inr ⟨x, hmem, hxk⟩
    have hor := countP_or_le (fun k => d ∣ k) (fun k => ∃ x ∈ rest, x ∣ k) period
    omega

def kappa (m d : Nat) : Nat := (d - 1) / m

theorem kappa_repr {m d : Nat} (hm : 0 < m) (hgt : 1 < d) (hmod : d % m = 1 % m) :
    d = kappa m d * m + 1 := by
  simp only [kappa]
  have h1 : d = (d - 1) + 1 := by omega
  have hadd : ((d - 1) % m + 1 % m) % m = 1 % m := by
    rw [← Nat.add_mod, ← h1]
    exact hmod
  have hlt1 : (d - 1) % m < m := Nat.mod_lt (d - 1) hm
  have hlt2 : 1 % m < m := Nat.mod_lt 1 hm
  have hdiv : (d - 1) % m = 0 := by
    if hsum : (d - 1) % m + 1 % m < m then
      rw [Nat.mod_eq_of_lt hsum] at hadd
      omega
    else
      have hge : m ≤ (d - 1) % m + 1 % m := by omega
      have hsublt : (d - 1) % m + 1 % m - m < m := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsublt] at hadd
      omega
  have hmul : (d - 1) / m * m = d - 1 := by
    have h := Nat.div_add_mod (d - 1) m
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at h
    exact h
  omega

theorem kappa_pos {m d : Nat} (hm : 0 < m) (hgt : 1 < d) (hmod : d % m = 1 % m) :
    0 < kappa m d := by
  have hr := kappa_repr hm hgt hmod
  if h0 : kappa m d = 0 then
    rw [h0] at hr; omega
  else
    omega

theorem kappa_inj {m a b : Nat} (hm : 0 < m)
    (ha : 1 < a) (hb : 1 < b)
    (hma : a % m = 1 % m) (hmb : b % m = 1 % m)
    (heq : kappa m a = kappa m b) : a = b := by
  have hra := kappa_repr hm ha hma
  have hrb := kappa_repr hm hb hmb
  rw [hra, hrb, heq]

theorem kappa_mul_lt_d {m d : Nat} (hm : 0 < m) (hgt : 1 < d) (hmod : d % m = 1 % m) :
    kappa m d * m < d := by
  have hr := kappa_repr hm hgt hmod
  omega

end Erdos697PR9161

#print axioms Erdos697PR9161.countP_decompose
#print axioms Erdos697PR9161.countP_sandwich
#print axioms Erdos697PR9161.dvd_add_iff_left_nat
#print axioms Erdos697PR9161.countP_exists_mem_le
#print axioms Erdos697PR9161.kappa_inj
#print axioms Erdos697PR9161.kappa_mul_lt_d
