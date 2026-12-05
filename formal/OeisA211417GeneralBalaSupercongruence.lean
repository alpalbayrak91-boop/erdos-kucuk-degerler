/-
Copyright 2026 Alp Albayrak.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Unconditional Proof of Peter Bala's General OEIS A211417 Supercongruence and p-adic Valuation Shift

For Chebyshev's integral factorial ratio sequence (OEIS A211417)
  `a(n) = (30 * n)! * n! / ((15 * n)! * (10 * n)! * (6 * n)!)`,
Peter Bala (OEIS A211417, Jan 24 2020; quoted in `FormalConjectures/OEIS/211417.lean`)
conjectured that for every prime `p >= 5` and all positive integers `n` and `k`:
  `a(n * p^k) == a(n * p^(k-1)) (mod p^(3 * k))`.

Naive reduction to binomial coefficients via `C(6m, m) * a(m) = C(30m, 15m) * C(15m, 5m)`
works at `n = 1` (since `C(6 * p^k, p^k) == 6 != 0 (mod p)`), but encounters non-unit
denominators whenever `p | C(6 * n, n)` (for example `p = 7, n = 4` or `p = 11, n = 2`).

We eliminate the binomial-denominator obstruction completely via the exact p-free factorial
unit balance `(15 + 10 + 6 = 31 = 30 + 1)`:
1. `a_den_dvd_num`: unconditional integrality `(15n)! (10n)! (6n)! | (30n)! n!` for all `n`.
2. `kazandzidis_supercongruence`: `C((r+s)*p^k, r*p^k) == C((r+s)*p^(k-1), r*p^(k-1)) (mod p^(3*k))`.
3. `nonMultProd_mul_pow_congr`: universal p-free factorial block power law
   `nonMultProd p (c * p^(k-1)) == (nonMultProd p (p^(k-1)))^c (mod p^(3*k))` for all `c : Nat`.
4. `bala_general_supercongruence`: unconditional proof of Peter Bala's general conjecture
   `p^(3*k) | (a(n * p^k) - a(n * p^(k-1)))` for all `n : Nat`, `p >= 5` prime, `k >= 1`.
5. `bala_padic_boost_supercongruence`: strengthened p-adic valuation shift
   `p^(3*(k + e)) | (a(m * p^e * p^k) - a(m * p^e * p^(k-1)))` for all `m, e, p, k`.
6. `supercongruence`: the upstream `n = 1` theorem `p^(3*k) | (a(p^k) - a(p^(k-1)))`.

Every theorem in this module is proved unconditionally from standard Lean 4 + Mathlib4 axioms
(`[propext, Classical.choice, Quot.sound]`), with zero `sorry`, zero `decide`, and zero `native_decide`.
-/

set_option autoImplicit false
set_option warningAsError true

open Finset BigOperators

namespace OeisA211417Bala

/-- Chebyshev integral factorial ratio sequence (OEIS A211417). -/
def a (n : ℕ) : ℕ :=
  (Nat.factorial (30 * n) * Nat.factorial n) /
  (Nat.factorial (15 * n) * Nat.factorial (10 * n) * Nat.factorial (6 * n))

/-! ### Part 1: Self-Contained Unconditional Integrality `a_den_dvd_num` -/

section Integrality

private lemma sum_le_sum_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  revert h
  refine Finset.induction_on s (by simp) fun i t hit ih h => ?_
  rw [Finset.sum_insert hit, Finset.sum_insert hit]
  exact Nat.add_le_add (h i (Finset.mem_insert_self i t))
    (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma sum_const_Ico (m L : ℕ) : ∑ _s ∈ Finset.Ico 1 (m + 1), L = L * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [heq, Finset.sum_insert hnot, ih]
    ring

private lemma nat_div_eq_of_bounds {x b q : ℕ} (hb : 0 < b)
    (h1 : q * b ≤ x) (h2 : x < (q + 1) * b) : x / b = q := by
  have hle : q ≤ x / b := (Nat.le_div_iff_mul_le hb).mpr h1
  have hlt : x / b < q + 1 := (Nat.div_lt_iff_lt_mul hb).mpr h2
  omega

private lemma div_eq_of_bounds {x q k : ℕ} (hlo : q * k ≤ x) (hhi : x < q * (k + 1)) :
    x / q = k := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hhi
    · exact hq
  exact nat_div_eq_of_bounds hq (by rw [Nat.mul_comm]; exact hlo) (by rw [Nat.mul_comm]; exact hhi)

private lemma mul_div_self_left {q m : ℕ} (_hq : 0 < q) : (q * m) / q = m :=
  div_eq_of_bounds (Nat.le_refl _) (by rw [Nat.mul_add, Nat.mul_one]; omega)

private lemma div_succ_eq {m q : ℕ} (hq : 0 < q) :
    (m + 1) / q = m / q + (if q ∣ m + 1 then 1 else 0) := by
  have _hdm := Nat.div_add_mod m q
  have _hlt := Nat.mod_lt m hq
  rcases (by omega : m % q + 1 < q ∨ m % q + 1 = q) with _hlt' | _heq
  · have hdiv : (m + 1) / q = m / q :=
      div_eq_of_bounds (by omega) (by rw [Nat.mul_add, Nat.mul_one]; omega)
    have hnd : ¬ q ∣ m + 1 := by
      rintro ⟨k, _hk⟩
      rcases (by omega : k ≤ m / q ∨ m / q + 1 ≤ k) with hk1 | hk2
      · have := Nat.mul_le_mul_left q hk1; omega
      · have := Nat.mul_le_mul_left q hk2; rw [Nat.mul_add, Nat.mul_one] at this; omega
    simp only [hdiv, hnd, ↓reduceIte, Nat.add_zero]
  · have hm1 : m + 1 = q * (m / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hd : q ∣ m + 1 := ⟨m / q + 1, hm1⟩
    simp only [hd, ↓reduceIte]
    rw [hm1, mul_div_self_left hq]

private def vp (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p ∧ p ∣ (n + 1) then
      1 + vp p ((n + 1) / p)
    else
      0
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) h.1

private lemma vp_of_pos {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    vp p n = if p ∣ n then 1 + vp p (n / p) else 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hp2 : 2 ≤ p := hp.two_le
    conv_lhs => rw [vp]
    by_cases hd : p ∣ (m + 1)
    · simp only [hp2, hd, and_self, ↓reduceDIte, ↓reduceIte]
    · simp only [hd, and_false, ↓reduceDIte, ↓reduceIte]

private lemma pow_vp_spec {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → p ^ vp p n ∣ n ∧ ¬ p ^ (vp p n + 1) ∣ n := by
  intro n
  refine Nat.strong_induction_on n fun n ih hn => ?_
  rw [vp_of_pos hp hn]
  by_cases hd : p ∣ n
  · simp only [hd, ↓reduceIte]
    rcases hd with ⟨m, rfl⟩
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp at hn
      · exact hm
    have hlt : m < p * m := by
      calc m = 1 * m := (one_mul m).symm
        _ < p * m := Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    rw [mul_div_self_left hp.pos]
    rcases ih m hlt hm with ⟨hdvd, hndvd⟩
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm 1 (vp p m), pow_succ']
      exact mul_dvd_mul_left p hdvd
    · intro hbad
      rw [Nat.add_assoc, Nat.add_comm 1 (vp p m + 1), pow_succ'] at hbad
      exact hndvd ((Nat.mul_dvd_mul_iff_left hp.pos).mp hbad)
  · simp only [hd, ↓reduceIte]
    exact ⟨one_dvd n, by simpa using hd⟩

private lemma pow_dvd_iff_le_vp {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (s : ℕ) :
    p ^ s ∣ n ↔ s ≤ vp p n := by
  rcases pow_vp_spec hp n hn with ⟨hdvd, hndvd⟩
  constructor
  · intro hs
    by_contra _hgt
    have hle : vp p n + 1 ≤ s := by omega
    exact hndvd (dvd_trans (pow_dvd_pow p hle) hs)
  · intro hle
    exact dvd_trans (pow_dvd_pow p hle) hdvd

private lemma vp_mul {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y) :
    vp p (x * y) = vp p x + vp p y := by
  set vx := vp p x
  set vy := vp p y
  rcases pow_vp_spec hp x hx with ⟨⟨x', hx_eq⟩, hnx⟩
  rcases pow_vp_spec hp y hy with ⟨⟨y', hy_eq⟩, hny⟩
  have hx'_nd : ¬ p ∣ x' := by
    rintro ⟨z, rfl⟩
    have hbad : p ^ (vx + 1) ∣ x := ⟨z, by rw [hx_eq, pow_succ]; ring⟩
    exact hnx hbad
  have hy'_nd : ¬ p ∣ y' := by
    rintro ⟨z, rfl⟩
    have hbad : p ^ (vy + 1) ∣ y := ⟨z, by rw [hy_eq, pow_succ]; ring⟩
    exact hny hbad
  have hxy_pos : 0 < x * y := Nat.mul_pos hx hy
  have hprod : x * y = p ^ (vx + vy) * (x' * y') := by
    rw [hx_eq, hy_eq, pow_add]
    ring
  have _hlo : vx + vy ≤ vp p (x * y) := by
    rw [← pow_dvd_iff_le_vp hp hxy_pos]
    exact ⟨x' * y', hprod⟩
  have _hhi : ¬ (vx + vy + 1 ≤ vp p (x * y)) := by
    rw [← pow_dvd_iff_le_vp hp hxy_pos, hprod, pow_succ]
    intro hbad
    have hdvd : p ∣ x' * y' := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp hbad
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact hx'_nd h1
    · exact hy'_nd h2
  omega

private lemma vp_one {p : ℕ} (hp : p.Prime) : vp p 1 = 0 := by
  have hnd : ¬ p ∣ 1 := by
    intro hd
    have := Nat.le_of_dvd Nat.zero_lt_one hd
    have := hp.two_le
    omega
  rw [vp_of_pos hp Nat.zero_lt_one]
  simp only [hnd, ↓reduceIte]

private lemma dvd_of_forall_vp_le :
    ∀ (x y : ℕ), 0 < x → 0 < y → (∀ p : ℕ, p.Prime → vp p x ≤ vp p y) → x ∣ y := by
  intro x
  refine Nat.strong_induction_on x fun x ih y hx hy h => ?_
  rcases (by omega : x = 1 ∨ 2 ≤ x) with rfl | _hx2
  · exact one_dvd y
  · obtain ⟨p, hp, hpx⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ x :=
      ⟨x.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd x⟩
    have h1le : 1 ≤ vp p y := by
      have h1x : 1 ≤ vp p x := (pow_dvd_iff_le_vp hp hx 1).mp (by simpa using hpx)
      exact le_trans h1x (h p hp)
    have hpy : p ∣ y := by simpa using (pow_dvd_iff_le_vp hp hy 1).mpr h1le
    rcases hpx with ⟨x', rfl⟩
    rcases hpy with ⟨y', rfl⟩
    have hx' : 0 < x' := by
      rcases Nat.eq_zero_or_pos x' with rfl | hpos
      · simp at hx
      · exact hpos
    have hy' : 0 < y' := by
      rcases Nat.eq_zero_or_pos y' with rfl | hpos
      · simp at hy
      · exact hpos
    have hlt : x' < p * x' := by
      calc x' = 1 * x' := (one_mul x').symm
        _ < p * x' := Nat.mul_lt_mul_of_pos_right hp.one_lt hx'
    have hdvd' : x' ∣ y' := by
      refine ih x' hlt y' hx' hy' fun q hq => ?_
      have hmul := h q hq
      rw [vp_mul hq hp.pos hx', vp_mul hq hp.pos hy'] at hmul
      omega
    exact mul_dvd_mul_left p hdvd'

private lemma vp_eq_sum_Ico {p x : ℕ} (b : ℕ) (hp : p.Prime) (hx : 0 < x) (_hxb : x < p ^ b) :
    vp p x = ∑ s ∈ Finset.Ico 1 b, (if p ^ s ∣ x then 1 else 0) := by
  set v := vp p x
  have _hv_le_x : p ^ v ≤ x := Nat.le_of_dvd hx (pow_vp_spec hp x hx).1
  have _hv_lt_b : v < b := by
    by_contra _hge
    have _hpow : p ^ b ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hsplit : Finset.Ico 1 b = Finset.Ico 1 (v + 1) ∪ Finset.Ico (v + 1) b := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 (v + 1)) (Finset.Ico (v + 1) b) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Ico] at hs1 hs2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have _h1 : ∑ s ∈ Finset.Ico 1 (v + 1), (if p ^ s ∣ x then 1 else 0) = v := by
    have hc : ∑ s ∈ Finset.Ico 1 (v + 1), (if p ^ s ∣ x then 1 else 0) =
        ∑ _s ∈ Finset.Ico 1 (v + 1), (1 : ℕ) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_le : s ≤ v := by simp only [Finset.mem_Ico] at hs; omega
      have hd : p ^ s ∣ x := (pow_dvd_iff_le_vp hp hx s).mpr hs_le
      simp only [hd, ↓reduceIte]
    rw [hc, sum_const_Ico, Nat.one_mul]
  have _h2 : ∑ s ∈ Finset.Ico (v + 1) b, (if p ^ s ∣ x then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs_gt : ¬ s ≤ v := by simp only [Finset.mem_Ico] at hs; omega
    have hnd : ¬ p ^ s ∣ x := fun hd => hs_gt ((pow_dvd_iff_le_vp hp hx s).mp hd)
    simp only [hnd, ↓reduceIte]
  omega

private lemma vp_factorial_eq_sum {p m : ℕ} (b : ℕ) (hp : p.Prime) (hmb : m < p ^ b) :
    vp p m.factorial = ∑ s ∈ Finset.Ico 1 b, m / p ^ s := by
  induction m with
  | zero =>
    simp only [Nat.factorial_zero, Nat.zero_div, Finset.sum_const_zero]
    exact vp_one hp
  | succ m ih =>
    rw [Nat.factorial_succ, vp_mul hp (Nat.succ_pos m) (Nat.factorial_pos m),
      ih (by omega), vp_eq_sum_Ico b hp (Nat.succ_pos m) hmb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [div_succ_eq (pow_pos hp.pos s), Nat.add_comm]

private lemma lt_two_pow_succ (m : ℕ) : m < 2 ^ (m + 1) := by
  induction m with
  | zero => omega
  | succ _m _ih => rw [pow_succ']; omega

private lemma lt_prime_pow_succ {p : ℕ} (hp : p.Prime) (m : ℕ) : m < p ^ (m + 1) :=
  lt_of_lt_of_le (lt_two_pow_succ m) (Nat.pow_le_pow_left hp.two_le (m + 1))

private lemma div_div_mul_cancel (m q u : ℕ) (hu : 0 < u) :
    ((u * m) / q) / u = m / q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [Nat.div_div_eq_div_mul]
    have _hdm : q * (m / q) + m % q = m := Nat.div_add_mod m q
    have _hlt : m % q < q := Nat.mod_lt m hq
    have hlo : (q * u) * (m / q) ≤ u * m := by
      have h1 : q * (m / q) ≤ m := by omega
      calc (q * u) * (m / q) = u * (q * (m / q)) := by ring
        _ ≤ u * m := Nat.mul_le_mul_left u h1
    have hhi : u * m < (q * u) * (m / q + 1) := by
      have h1 : m < q * (m / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      calc u * m < u * (q * (m / q + 1)) := Nat.mul_lt_mul_of_pos_left h1 hu
        _ = (q * u) * (m / q + 1) := by ring
    exact div_eq_of_bounds hlo hhi

private lemma denTerm_le_numTerm (n q : ℕ) :
    (15 * n) / q + (10 * n) / q + (6 * n) / q ≤ (30 * n) / q + n / q := by
  have h30 : ((30 * n) / q) / 30 = n / q := div_div_mul_cancel n q 30 (by omega)
  have h2 : ((30 * n) / q) / 2 = (15 * n) / q := by
    have h := div_div_mul_cancel (15 * n) q 2 (by omega)
    have hm : 2 * (15 * n) = 30 * n := by ring
    rwa [hm] at h
  have h3 : ((30 * n) / q) / 3 = (10 * n) / q := by
    have h := div_div_mul_cancel (10 * n) q 3 (by omega)
    have hm : 3 * (10 * n) = 30 * n := by ring
    rwa [hm] at h
  have h5 : ((30 * n) / q) / 5 = (6 * n) / q := by
    have h := div_div_mul_cancel (6 * n) q 5 (by omega)
    have hm : 5 * (6 * n) = 30 * n := by ring
    rwa [hm] at h
  rw [← h30, ← h2, ← h3, ← h5]
  omega

/-- Unconditional integrality of Chebyshev's factorial ratio `a(n)`. -/
theorem a_den_dvd_num (n : ℕ) :
    (15 * n).factorial * (10 * n).factorial * (6 * n).factorial ∣
      (30 * n).factorial * n.factorial := by
  have hnum_pos : 0 < (30 * n).factorial * n.factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hden_pos : 0 < (15 * n).factorial * (10 * n).factorial * (6 * n).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  refine dvd_of_forall_vp_le _ _ hden_pos hnum_pos fun p hp => ?_
  have hb : 30 * n < p ^ (30 * n + 1) := lt_prime_pow_succ hp (30 * n)
  rw [vp_mul hp (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _),
    vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _),
    vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _),
    vp_factorial_eq_sum (30 * n + 1) hp (by omega),
    vp_factorial_eq_sum (30 * n + 1) hp (by omega),
    vp_factorial_eq_sum (30 * n + 1) hp (by omega),
    vp_factorial_eq_sum (30 * n + 1) hp hb,
    vp_factorial_eq_sum (30 * n + 1) hp (by omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact sum_le_sum_nat _ _ _ fun s _ => denTerm_le_numTerm n (p ^ s)

end Integrality

/-! ### Part 2: p-Free Factorial Blocks, Wolstenholme-Harmonic Vanishing, and Kazandzidis -/

/-- Integers in `[0, N * p)` not divisible by `p`. -/
def nonMultSet (p N : ℕ) : Finset ℕ :=
  (Finset.range (N * p)).filter (fun x => ¬ p ∣ x)

/-- Product of all non-multiples of `p` in `[1, N * p]`. -/
def nonMultProd (p N : ℕ) : ℕ :=
  ∏ x ∈ nonMultSet p N, x

lemma nonMultProd_pos (p N : ℕ) : 0 < nonMultProd p N := by
  unfold nonMultProd nonMultSet
  have hpos : ∀ x ∈ (Finset.range (N * p)).filter (fun x => ¬ p ∣ x), 0 < x := by
    intro x hx
    have hnd : ¬ p ∣ x := (Finset.mem_filter.mp hx).2
    by_contra hle
    exact hnd ((by omega : x = 0) ▸ dvd_zero p)
  classical
  revert hpos
  refine Finset.induction_on ((Finset.range (N * p)).filter (fun x => ¬ p ∣ x)) (by simp) fun i t hit ih h => ?_
  rw [Finset.prod_insert hit]
  exact Nat.mul_pos (h i (Finset.mem_insert_self i t))
    (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma nonMultProd_coprime (p N : ℕ) (hp : p.Prime) : Nat.Coprime (nonMultProd p N) p := by
  unfold nonMultProd nonMultSet
  refine Nat.Coprime.prod_left (fun x hx => ?_)
  have hnd : ¬ p ∣ x := (Finset.mem_filter.mp hx).2
  exact (hp.coprime_iff_not_dvd.mpr hnd).symm

lemma factorial_mul_eq (p N : ℕ) (hp : 0 < p) :
    (N * p).factorial = p ^ N * N.factorial * nonMultProd p N := by
  induction N with
  | zero => simp [nonMultProd, nonMultSet]
  | succ N ih =>
    have hmul : (N + 1) * p = N * p + p := by ring
    rw [hmul]
    have hsplit : Finset.range (N * p + p) = Finset.range (N * p) ∪ Finset.Ico (N * p) (N * p + p) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N * p)) (Finset.Ico (N * p) (N * p + p)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    have hprod_split : nonMultProd p (N + 1) =
        nonMultProd p N * ∏ x ∈ (Finset.Ico (N * p) (N * p + p)).filter (fun x => ¬ p ∣ x), x := by
      unfold nonMultProd nonMultSet
      rw [hmul, hsplit, Finset.filter_union,
        Finset.prod_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    have hIco : (Finset.Ico (N * p) (N * p + p)).filter (fun x => ¬ p ∣ x) = Finset.Ico (N * p + 1) (N * p + p) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnd⟩
        refine ⟨?_, h2⟩
        by_contra hle
        have hxeq : x = N * p := by omega
        exact hnd (hxeq ▸ dvd_mul_left p N)
      · rintro ⟨h1, h2⟩
        refine ⟨⟨by omega, h2⟩, ?_⟩
        rintro ⟨t, rfl⟩
        have h1' : N * p < p * t := by omega
        have h2' : p * t < (N + 1) * p := by rw [Nat.add_mul, Nat.one_mul]; omega
        have ht1 : N < t := by
          by_contra hle
          have : p * t ≤ p * N := Nat.mul_le_mul_left p (by omega)
          have : p * N = N * p := Nat.mul_comm p N
          omega
        have ht2 : t < N + 1 := by
          by_contra hge
          have : p * (N + 1) ≤ p * t := Nat.mul_le_mul_left p (by omega)
          have : p * (N + 1) = (N + 1) * p := Nat.mul_comm p (N + 1)
          omega
        omega
    have hfac_step : (N * p + p).factorial = (N * p).factorial * (∏ x ∈ Finset.Ico (N * p + 1) (N * p + p), x) * ((N + 1) * p) := by
      have h1 : ∀ m : ℕ, (N * p + m).factorial = (N * p).factorial * ∏ x ∈ Finset.Ico (N * p + 1) (N * p + m + 1), x := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have h2 : N * p + (m + 1) = (N * p + m) + 1 := by ring
          rw [h2, Nat.factorial_succ, ihm]
          have hI : Finset.Ico (N * p + 1) (N * p + m + 1 + 1) = insert (N * p + m + 1) (Finset.Ico (N * p + 1) (N * p + m + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hI, Finset.prod_insert (by simp)]
          ring
      have hstep : N * p + p = (N * p + (p - 1)) + 1 := by omega
      rw [hstep, Nat.factorial_succ, h1 (p - 1)]
      have heq2 : N * p + (p - 1) + 1 = N * p + p := by omega
      rw [heq2]
      have heq3 : N * p + p = (N + 1) * p := by ring
      rw [heq3]
      ring
    rw [hfac_step, ih, hprod_split, hIco, pow_succ, Nat.factorial_succ]
    ring

lemma nonMultProd_add_eq (p R S : ℕ) :
    nonMultProd p (R + S) =
    nonMultProd p R * ∏ y ∈ nonMultSet p S, (R * p + y) := by
  unfold nonMultProd nonMultSet
  have hrange : Finset.range ((R + S) * p) = Finset.range (R * p) ∪ Finset.Ico (R * p) ((R + S) * p) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have : (R + S) * p = R * p + S * p := Nat.add_mul R S p
    omega
  have hdisj : Disjoint (Finset.range (R * p)) (Finset.Ico (R * p) ((R + S) * p)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hrange, Finset.filter_union,
    Finset.prod_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
  congr 1
  refine Finset.prod_bij (fun x _ => x - R * p) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
    have hmul : (R + S) * p = R * p + S * p := Nat.add_mul R S p
    refine ⟨by omega, fun hdvd => hx.2 ?_⟩
    have hsum : x = R * p + (x - R * p) := by omega
    rw [hsum]
    exact dvd_add (dvd_mul_left p R) hdvd
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    refine ⟨R * p + y, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hmul : (R + S) * p = R * p + S * p := Nat.add_mul R S p
    refine ⟨⟨by omega, by omega⟩, fun hdvd => hy.2 ?_⟩
    exact (Nat.dvd_add_right (dvd_mul_left p R)).mp hdvd
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    omega

private lemma choose_mul_nonMultProd (p R S : ℕ) (hp : 0 < p) :
    Nat.choose ((R + S) * p) (R * p) * nonMultProd p S =
    Nat.choose (R + S) R * ∏ y ∈ nonMultSet p S, (R * p + y) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_right p (Nat.le_add_right R S))
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right R S)
  have hsub1 : (R + S) * p - R * p = S * p := by
    rw [Nat.add_mul, Nat.add_sub_cancel_left]
  have hsub2 : R + S - R = S := Nat.add_sub_cancel_left R S
  rw [hsub1] at h1
  rw [hsub2] at h2
  rw [factorial_mul_eq p (R + S) hp, factorial_mul_eq p R hp, factorial_mul_eq p S hp,
    nonMultProd_add_eq p R S] at h1
  have hpos : 0 < p ^ (R + S) * R.factorial * S.factorial * nonMultProd p R := by
    positivity [nonMultProd_pos p R, Nat.factorial_pos R, Nat.factorial_pos S]
  have hkey : p ^ (R + S) * R.factorial * S.factorial * nonMultProd p R *
      (Nat.choose ((R + S) * p) (R * p) * nonMultProd p S) =
      p ^ (R + S) * R.factorial * S.factorial * nonMultProd p R *
      (Nat.choose (R + S) R * ∏ y ∈ nonMultSet p S, (R * p + y)) := by
    calc p ^ (R + S) * R.factorial * S.factorial * nonMultProd p R *
          (Nat.choose ((R + S) * p) (R * p) * nonMultProd p S)
        = Nat.choose ((R + S) * p) (R * p) * (p ^ R * R.factorial * nonMultProd p R) *
          (p ^ S * S.factorial * nonMultProd p S) := by rw [pow_add]; ring
      _ = p ^ (R + S) * (R + S).factorial * (nonMultProd p R * ∏ y ∈ nonMultSet p S, (R * p + y)) := h1
      _ = p ^ (R + S) * (Nat.choose (R + S) R * R.factorial * S.factorial) *
          (nonMultProd p R * ∏ y ∈ nonMultSet p S, (R * p + y)) := by rw [h2]
      _ = p ^ (R + S) * R.factorial * S.factorial * nonMultProd p R *
          (Nat.choose (R + S) R * ∏ y ∈ nonMultSet p S, (R * p + y)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos hkey

private lemma zmod_cancel_coprime {M : ℕ} {a b c : ZMod M} (hc : IsUnit c) (h : c * a = c * b) :
    a = b := hc.mul_left_cancel h

private lemma zmod_mul_zero_of_castHom_zero {p a b : ℕ} (hp : 0 < p) (hab : b ≤ a) {z : ZMod (p ^ a)}
    (hz : ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ b)) z = 0) :
    ((p ^ (a - b) : ℕ) : ZMod (p ^ a)) * z = 0 := by
  have : NeZero (p ^ a) := ⟨ne_of_gt (pow_pos hp a)⟩
  have hsub : a - b + b = a := Nat.sub_add_cancel hab
  have hval : (p ^ b) ∣ z.val := by
    have h1 : (z.val : ZMod (p ^ b)) = 0 := by
      rw [← ZMod.natCast_zmod_val z] at hz
      simpa only [map_natCast] using hz
    exact (ZMod.natCast_eq_zero_iff z.val (p ^ b)).mp h1
  obtain ⟨t, ht⟩ := hval
  have hz_eq : z = (z.val : ZMod (p ^ a)) := (ZMod.natCast_zmod_val z).symm
  rw [hz_eq, ht]
  push_cast
  have hmul : (p ^ (a - b) : ZMod (p ^ a)) * ((p ^ b : ZMod (p ^ a)) * (t : ZMod (p ^ a))) =
      ((p ^ a : ℕ) : ZMod (p ^ a)) * (t : ZMod (p ^ a)) := by
    rw [← mul_assoc, ← pow_add, hsub]
    push_cast; rfl
  rw [hmul, ZMod.natCast_self, zero_mul]

private lemma castHom_inv_of_coprime {p a b x : ℕ} (hab : b ≤ a) (hcop : Nat.Coprime x (p ^ a)) :
    ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ b)) ((x : ZMod (p ^ a))⁻¹) = (x : ZMod (p ^ b))⁻¹ := by
  have hu_a : IsUnit (x : ZMod (p ^ a)) := (ZMod.isUnit_iff_coprime x (p ^ a)).mpr hcop
  have hcop_b : Nat.Coprime x (p ^ b) := hcop.coprime_dvd_right (pow_dvd_pow p hab)
  have hu_b : IsUnit (x : ZMod (p ^ b)) := (ZMod.isUnit_iff_coprime x (p ^ b)).mpr hcop_b
  refine zmod_cancel_coprime hu_b ?_
  have h1 := ZMod.mul_inv_of_unit (x : ZMod (p ^ a)) hu_a
  have h2 := congrArg (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ b))) h1
  rw [map_mul, map_natCast, map_one] at h2
  rw [h2, ZMod.mul_inv_of_unit (x : ZMod (p ^ b)) hu_b]

private lemma zmod_inv_neg_of_isUnit {M : ℕ} {x : ZMod M} (hx : IsUnit x) :
    (-x)⁻¹ = -x⁻¹ := by
  have hnx : IsUnit (-x) := hx.neg
  refine zmod_cancel_coprime hnx ?_
  rw [ZMod.mul_inv_of_unit (-x) hnx, neg_mul_neg, ZMod.mul_inv_of_unit x hx]

private lemma sum_units_pow_eq_zero {p k m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (_hk : 0 < k)
    (hm : m = 1 ∨ m = 2) :
    haveI : NeZero (p ^ k) := ⟨ne_of_gt (pow_pos hp.pos k)⟩
    ∑ u : (ZMod (p ^ k))ˣ, (u : ZMod (p ^ k)) ^ m = 0 := by
  have : NeZero (p ^ k) := ⟨ne_of_gt (pow_pos hp.pos k)⟩
  have h2cop : Nat.Coprime 2 (p ^ k) := by
    refine Nat.Coprime.pow_right k ?_
    exact (hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by omega) h; omega)).symm
  let u2 : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime 2 h2cop
  have hshift : ∑ u : (ZMod (p ^ k))ˣ, ((u2 * u : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ m =
      ∑ u : (ZMod (p ^ k))ˣ, (u : ZMod (p ^ k)) ^ m := by
    refine Fintype.sum_equiv (Equiv.mulLeft u2) _ _ (fun u => rfl)
  have hmul : ((2 : ZMod (p ^ k)) ^ m) * ∑ u : (ZMod (p ^ k))ˣ, (u : ZMod (p ^ k)) ^ m =
      ∑ u : (ZMod (p ^ k))ˣ, (u : ZMod (p ^ k)) ^ m := by
    rw [Finset.mul_sum]
    simpa [u2, ZMod.coe_unitOfCoprime, mul_pow] using hshift
  have hdiff : (((2 : ZMod (p ^ k)) ^ m - 1)) * ∑ u : (ZMod (p ^ k))ˣ, (u : ZMod (p ^ k)) ^ m = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  rcases hm with rfl | rfl
  · have h1eq : (2 : ZMod (p ^ k)) ^ 1 - 1 = 1 := by norm_num
    rw [h1eq, one_mul] at hdiff
    exact hdiff
  · have h3cop : Nat.Coprime 3 (p ^ k) := by
      refine Nat.Coprime.pow_right k ?_
      exact (hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by omega) h; omega)).symm
    have hu3 : IsUnit (3 : ZMod (p ^ k)) := by
      simpa using (ZMod.isUnit_iff_coprime 3 (p ^ k)).mpr h3cop
    have h3eq : (2 : ZMod (p ^ k)) ^ 2 - 1 = 3 := by norm_num
    rw [h3eq] at hdiff
    exact zmod_cancel_coprime hu3 (by simpa using hdiff)

private lemma sum_nonMultSet_inv_pow_mod_pk {p k s m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k)
    (hm : m = 1 ∨ m = 2) :
    ∑ y ∈ nonMultSet p (s * p ^ (k - 1)), ((y : ZMod (p ^ k))⁻¹) ^ m = 0 := by
  have hq : s * p ^ (k - 1) * p = s * p ^ k := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hblocks : ∀ t : ℕ,
      ∑ y ∈ (Finset.range (t * p ^ k)).filter (fun x => ¬ p ∣ x), ((y : ZMod (p ^ k))⁻¹) ^ m =
      (t : ZMod (p ^ k)) * ∑ y ∈ (Finset.range (p ^ k)).filter (fun x => ¬ p ∣ x), ((y : ZMod (p ^ k))⁻¹) ^ m := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      have hsplit : Finset.range ((t + 1) * p ^ k) = Finset.range (t * p ^ k) ∪ Finset.Ico (t * p ^ k) (t * p ^ k + p ^ k) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have : (t + 1) * p ^ k = t * p ^ k + p ^ k := by ring
        omega
      have hdisj : Disjoint (Finset.range (t * p ^ k)) (Finset.Ico (t * p ^ k) (t * p ^ k + p ^ k)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      rw [hsplit, Finset.filter_union,
        Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj), iht]
      have hblock : ∑ y ∈ (Finset.Ico (t * p ^ k) (t * p ^ k + p ^ k)).filter (fun x => ¬ p ∣ x), ((y : ZMod (p ^ k))⁻¹) ^ m =
          ∑ y ∈ (Finset.range (p ^ k)).filter (fun x => ¬ p ∣ x), ((y : ZMod (p ^ k))⁻¹) ^ m := by
        refine Finset.sum_bij (fun y _ => y - t * p ^ k) ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hy ⊢
          refine ⟨by omega, fun hdvd => hy.2 ?_⟩
          have hsum : y = t * p ^ k + (y - t * p ^ k) := by omega
          rw [hsum]
          exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t) hdvd
        · intro y₁ hy₁ y₂ hy₂ heq
          simp only [Finset.mem_filter, Finset.mem_Ico] at hy₁ hy₂; omega
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_range] at hy
          refine ⟨t * p ^ k + y, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, fun hdvd => hy.2 ?_⟩
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t)).mp hdvd
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_Ico] at hy
          have hsum : y = t * p ^ k + (y - t * p ^ k) := by omega
          have hcast : (y : ZMod (p ^ k)) = ((y - t * p ^ k : ℕ) : ZMod (p ^ k)) := by
            conv_lhs => rw [hsum]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
          rw [hcast]
      rw [hblock]
      push_cast; ring
  unfold nonMultSet
  rw [hq, hblocks s]
  have hunit_sum : ∑ y ∈ (Finset.range (p ^ k)).filter (fun x => ¬ p ∣ x), ((y : ZMod (p ^ k))⁻¹) ^ m = 0 := by
    have : NeZero (p ^ k) := ⟨ne_of_gt (pow_pos hp.pos k)⟩
    have hbij : ∑ y ∈ (Finset.range (p ^ k)).filter (fun x => ¬ p ∣ x), ((y : ZMod (p ^ k))⁻¹) ^ m =
        ∑ u : (ZMod (p ^ k))ˣ, ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ m := by
      symm
      refine Finset.sum_bij (fun u _ => (u : ZMod (p ^ k)).val) ?_ ?_ ?_ ?_
      · intro u _
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt _, ?_⟩
        have hcop : Nat.Coprime (u : ZMod (p ^ k)).val (p ^ k) :=
          (ZMod.isUnit_iff_coprime _ _).mp (by simp)
        intro hdvd
        have hp1 : p ∣ Nat.gcd (u : ZMod (p ^ k)).val (p ^ k) :=
          Nat.dvd_gcd hdvd (dvd_pow_self p (by omega))
        rw [hcop.gcd_eq_one] at hp1
        exact hp.not_dvd_one hp1
      · intro u₁ _ u₂ _ hval
        ext
        exact (ZMod.val_injective (p ^ k)) hval
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_range] at hy
        have hcop : Nat.Coprime y (p ^ k) :=
          (hp.coprime_iff_not_dvd.mpr hy.2).symm.pow_right k
        refine ⟨ZMod.unitOfCoprime y hcop, Finset.mem_univ _, ?_⟩
        simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hy.1]
      · intro u _
        have hinv : ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = ((u : ZMod (p ^ k)).val : ZMod (p ^ k))⁻¹ := by
          rw [ZMod.natCast_zmod_val]
          exact zmod_cancel_coprime u.isUnit (by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            exact (ZMod.mul_inv_of_unit _ u.isUnit).symm)
        rw [hinv]
    rw [hbij]
    have hinv_sum : ∑ u : (ZMod (p ^ k))ˣ, ((u⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) ^ m =
        ∑ u : (ZMod (p ^ k))ˣ, (u : ZMod (p ^ k)) ^ m := by
      refine Fintype.sum_equiv (Equiv.inv (ZMod (p ^ k))ˣ) _ _ (fun u => rfl)
    rw [hinv_sum]
    exact sum_units_pow_eq_zero hp hp5 hk hm
  rw [hunit_sum, mul_zero]

private lemma sum_nonMultSet_inv_mod_p2k {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    ∑ y ∈ nonMultSet p (s * p ^ (k - 1)), (y : ZMod (p ^ (2 * k)))⁻¹ = 0 := by
  set S := s * p ^ (k - 1)
  set B := S * p
  have hB : B = s * p ^ k := by
    dsimp only [B, S]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hsymm : ∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (2 * k)))⁻¹ =
      ∑ y ∈ nonMultSet p S, ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹ := by
    refine Finset.sum_bij (fun y _ => B - y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [nonMultSet, Finset.mem_filter, Finset.mem_range] at hy ⊢
      have _hy_pos : 0 < y := by
        by_contra h0; exact hy.2 ((by omega : y = 0) ▸ dvd_zero p)
      refine ⟨by omega, fun hdvd => hy.2 ?_⟩
      have hsum : (B - y) + y = B := Nat.sub_add_cancel (le_of_lt hy.1)
      have hpB : p ∣ B := dvd_mul_left p S
      rw [← hsum] at hpB
      exact (Nat.dvd_add_right hdvd).mp hpB
    · intro y₁ hy₁ y₂ hy₂ heq
      simp only [nonMultSet, Finset.mem_filter, Finset.mem_range] at hy₁ hy₂; omega
    · intro y hy
      simp only [nonMultSet, Finset.mem_filter, Finset.mem_range] at hy
      have _hy_pos : 0 < y := by
        by_contra h0; exact hy.2 ((by omega : y = 0) ▸ dvd_zero p)
      refine ⟨B - y, ?_, by omega⟩
      simp only [nonMultSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun hdvd => hy.2 ?_⟩
      have hsum : (B - y) + y = B := Nat.sub_add_cancel (le_of_lt hy.1)
      have hpB : p ∣ B := dvd_mul_left p S
      rw [← hsum] at hpB
      exact (Nat.dvd_add_right hdvd).mp hpB
    · intro y hy
      simp only [nonMultSet, Finset.mem_filter, Finset.mem_range] at hy
      have hbb : B - (B - y) = y := by omega
      rw [hbb]
  have h2sum : (2 : ZMod (p ^ (2 * k))) * ∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (2 * k)))⁻¹ =
      (B : ZMod (p ^ (2 * k))) * ∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (2 * k)))⁻¹ * ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹ := by
    have h2 : (2 : ZMod (p ^ (2 * k))) * ∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (2 * k)))⁻¹ =
        ∑ y ∈ nonMultSet p S, ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹ +
        ∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (2 * k)))⁻¹ := by
      rw [← hsymm]; ring
    rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [nonMultSet, Finset.mem_filter, Finset.mem_range] at hy
    have hy_cop : Nat.Coprime y (p ^ (2 * k)) := (hp.coprime_iff_not_dvd.mpr hy.2).symm.pow_right (2 * k)
    have hBy_ndvd : ¬ p ∣ (B - y) := by
      intro hdvd; apply hy.2
      have hsum : (B - y) + y = B := Nat.sub_add_cancel (le_of_lt hy.1)
      have hpB : p ∣ B := dvd_mul_left p S
      rw [← hsum] at hpB; exact (Nat.dvd_add_right hdvd).mp hpB
    have hBy_cop : Nat.Coprime (B - y) (p ^ (2 * k)) := (hp.coprime_iff_not_dvd.mpr hBy_ndvd).symm.pow_right (2 * k)
    have huy : IsUnit (y : ZMod (p ^ (2 * k))) := (ZMod.isUnit_iff_coprime _ _).mpr hy_cop
    have huBy : IsUnit ((B - y : ℕ) : ZMod (p ^ (2 * k))) := (ZMod.isUnit_iff_coprime _ _).mpr hBy_cop
    have hmul_y := ZMod.mul_inv_of_unit (y : ZMod (p ^ (2 * k))) huy
    have hmul_By := ZMod.mul_inv_of_unit ((B - y : ℕ) : ZMod (p ^ (2 * k))) huBy
    have hB_eq : (B : ZMod (p ^ (2 * k))) = ((B - y : ℕ) : ZMod (p ^ (2 * k))) + (y : ZMod (p ^ (2 * k))) := by
      have hsum : (B - y) + y = B := Nat.sub_add_cancel (le_of_lt hy.1)
      conv_lhs => rw [← hsum]
      rw [Nat.cast_add]
    calc ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹ + (y : ZMod (p ^ (2 * k)))⁻¹
        = ((y : ZMod (p ^ (2 * k))) * (y : ZMod (p ^ (2 * k)))⁻¹) * ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹ +
          (((B - y : ℕ) : ZMod (p ^ (2 * k))) * ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹) * (y : ZMod (p ^ (2 * k)))⁻¹ := by
            rw [hmul_y, hmul_By, one_mul, one_mul]
      _ = (((B - y : ℕ) : ZMod (p ^ (2 * k))) + (y : ZMod (p ^ (2 * k)))) *
          ((y : ZMod (p ^ (2 * k)))⁻¹ * ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹) := by ring
      _ = (B : ZMod (p ^ (2 * k))) * ((y : ZMod (p ^ (2 * k)))⁻¹ * ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹) := by rw [← hB_eq]
  have hcast_zero : ZMod.castHom (pow_dvd_pow p (show k ≤ 2 * k by omega)) (ZMod (p ^ k))
      (∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (2 * k)))⁻¹ * ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹) = 0 := by
    rw [map_sum]
    have hterm : ∑ y ∈ nonMultSet p S,
        ZMod.castHom (pow_dvd_pow p (show k ≤ 2 * k by omega)) (ZMod (p ^ k))
          ((y : ZMod (p ^ (2 * k)))⁻¹ * ((B - y : ℕ) : ZMod (p ^ (2 * k)))⁻¹) =
        - ∑ y ∈ nonMultSet p S, ((y : ZMod (p ^ k))⁻¹) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [nonMultSet, Finset.mem_filter, Finset.mem_range] at hy
      have hy_cop : Nat.Coprime y (p ^ (2 * k)) := (hp.coprime_iff_not_dvd.mpr hy.2).symm.pow_right (2 * k)
      have hy_cop_k : Nat.Coprime y (p ^ k) := (hp.coprime_iff_not_dvd.mpr hy.2).symm.pow_right k
      have hBy_ndvd : ¬ p ∣ (B - y) := by
        intro hdvd; apply hy.2
        have hsum : (B - y) + y = B := Nat.sub_add_cancel (le_of_lt hy.1)
        have hpB : p ∣ B := dvd_mul_left p S
        rw [← hsum] at hpB; exact (Nat.dvd_add_right hdvd).mp hpB
      have hBy_cop : Nat.Coprime (B - y) (p ^ (2 * k)) := (hp.coprime_iff_not_dvd.mpr hBy_ndvd).symm.pow_right (2 * k)
      rw [map_mul, castHom_inv_of_coprime (by omega) hy_cop, castHom_inv_of_coprime (by omega) hBy_cop]
      have hBy_neg : ((B - y : ℕ) : ZMod (p ^ k)) = -(y : ZMod (p ^ k)) := by
        have hsum : (B - y) + y = B := Nat.sub_add_cancel (le_of_lt hy.1)
        have h1 : ((B - y : ℕ) : ZMod (p ^ k)) + (y : ZMod (p ^ k)) = 0 := by
          rw [← Nat.cast_add, hsum, hB, Nat.cast_mul, ZMod.natCast_self, mul_zero]
        exact eq_neg_of_add_eq_zero_left h1
      have huy_k : IsUnit (y : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime _ _).mpr hy_cop_k
      rw [hBy_neg, zmod_inv_neg_of_isUnit huy_k]; ring
    rw [hterm, sum_nonMultSet_inv_pow_mod_pk hp hp5 hk (Or.inr rfl), neg_zero]
  have hprod_zero := zmod_mul_zero_of_castHom_zero hp.pos (show k ≤ 2 * k by omega) hcast_zero
  have hsubk : 2 * k - k = k := by omega
  rw [hsubk] at hprod_zero
  have hB_cast : (B : ZMod (p ^ (2 * k))) = (s : ZMod (p ^ (2 * k))) * ((p ^ k : ℕ) : ZMod (p ^ (2 * k))) := by
    rw [hB, Nat.cast_mul]
  rw [hB_cast, mul_assoc, hprod_zero, mul_zero] at h2sum
  have h2cop : Nat.Coprime 2 (p ^ (2 * k)) := by
    refine Nat.Coprime.pow_right (2 * k) ?_
    exact (hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by omega) h; omega)).symm
  have hu2 : IsUnit (2 : ZMod (p ^ (2 * k))) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ (2 * k))).mpr h2cop
  exact zmod_cancel_coprime hu2 (by simpa using h2sum)

private lemma two_mul_sum_powersetCard_two {α R : Type*} [DecidableEq α] [CommRing R]
    (U : Finset α) (f : α → R) :
    2 * ∑ T ∈ U.powersetCard 2, ∏ y ∈ T, f y = (∑ y ∈ U, f y) ^ 2 - ∑ y ∈ U, (f y) ^ 2 := by
  induction U using Finset.induction_on with
  | empty =>
    have hpe : (∅ : Finset α).powersetCard 2 = ∅ := by
      ext T; simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp
    rw [hpe]; simp
  | @insert a U ha ih =>
    rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
    · rw [Finset.sum_image]
      · simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk]
        have hprod_ins : ∀ x ∈ U, ∏ y ∈ insert a {x}, f y = f a * f x := by
          intro x hx
          have hax : a ∉ ({x} : Finset α) := by simp [show a ≠ x from fun h => ha (h ▸ hx)]
          rw [Finset.prod_insert hax, Finset.prod_singleton]
        rw [Finset.sum_congr rfl hprod_ins, ← Finset.mul_sum]
        rw [mul_add, ih, Finset.sum_insert ha, Finset.sum_insert ha]
        ring
      · intro s₁ hs₁ s₂ hs₂ h
        have ha1 : a ∉ s₁ := fun hmem => ha ((Finset.mem_powersetCard.mp hs₁).1 hmem)
        have ha2 : a ∉ s₂ := fun hmem => ha ((Finset.mem_powersetCard.mp hs₂).1 hmem)
        exact (Finset.erase_insert ha1) ▸ (Finset.erase_insert ha2) ▸ congrArg (fun t => t.erase a) h
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hT2
      exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a s))

private lemma sum_powersetCard_two_inv_mod_pk {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    ∑ T ∈ (nonMultSet p (s * p ^ (k - 1))).powersetCard 2, ∏ y ∈ T, (y : ZMod (p ^ k))⁻¹ = 0 := by
  have h := two_mul_sum_powersetCard_two (nonMultSet p (s * p ^ (k - 1))) (fun y => (y : ZMod (p ^ k))⁻¹)
  have h1 := sum_nonMultSet_inv_pow_mod_pk (s := s) hp hp5 hk (Or.inl rfl)
  simp only [pow_one] at h1
  rw [h1, sum_nonMultSet_inv_pow_mod_pk hp hp5 hk (Or.inr rfl)] at h
  simp only [pow_two, mul_zero, sub_self] at h
  have h2cop : Nat.Coprime 2 (p ^ k) := by
    refine Nat.Coprime.pow_right k ?_
    exact (hp.coprime_iff_not_dvd.mpr (by intro h; have := Nat.le_of_dvd (by omega) h; omega)).symm
  have hu2 : IsUnit (2 : ZMod (p ^ k)) := by
    simpa using (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr h2cop
  exact zmod_cancel_coprime hu2 (by simpa using h)

/-- Shifted non-multiple block invariance modulo `p^(3*k)` (Mestrovic-Wolstenholme degree-2 cancellation). -/
lemma prod_shift_nonMultSet_eq (p k r s : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    (∏ y ∈ nonMultSet p (s * p ^ (k - 1)), ((r * p ^ k + y : ℕ) : ZMod (p ^ (3 * k)))) =
    (nonMultProd p (s * p ^ (k - 1)) : ZMod (p ^ (3 * k))) := by
  set S := s * p ^ (k - 1)
  set A : ZMod (p ^ (3 * k)) := ((r * p ^ k : ℕ) : ZMod (p ^ (3 * k)))
  have hprod_factor : ∏ y ∈ nonMultSet p S, ((r * p ^ k + y : ℕ) : ZMod (p ^ (3 * k))) =
      (nonMultProd p S : ZMod (p ^ (3 * k))) * ∏ y ∈ nonMultSet p S, (1 + A * (y : ZMod (p ^ (3 * k)))⁻¹) := by
    unfold nonMultProd
    rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y hy => ?_
    have hnd : ¬ p ∣ y := (Finset.mem_filter.mp hy).2
    have hy_cop : Nat.Coprime y (p ^ (3 * k)) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (3 * k)
    have huy : IsUnit (y : ZMod (p ^ (3 * k))) := (ZMod.isUnit_iff_coprime _ _).mpr hy_cop
    have hmul_y := ZMod.mul_inv_of_unit (y : ZMod (p ^ (3 * k))) huy
    rw [Nat.cast_add]
    calc A + (y : ZMod (p ^ (3 * k)))
        = (y : ZMod (p ^ (3 * k))) + A * ((y : ZMod (p ^ (3 * k))) * (y : ZMod (p ^ (3 * k)))⁻¹) := by
            rw [hmul_y, mul_one, add_comm]
      _ = (y : ZMod (p ^ (3 * k))) * (1 + A * (y : ZMod (p ^ (3 * k)))⁻¹) := by ring
  have hone_add : ∏ y ∈ nonMultSet p S, (1 + A * (y : ZMod (p ^ (3 * k)))⁻¹) = 1 := by
    rw [Finset.prod_one_add]
    have hpow : ∀ T ∈ (nonMultSet p S).powerset,
        ∏ y ∈ T, (A * (y : ZMod (p ^ (3 * k)))⁻¹) = A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ := by
      intro T _
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [Finset.sum_congr rfl hpow]
    have hA_cube : ∀ i, 3 ≤ i → A ^ i = 0 := by
      intro i hi
      have hA3 : A ^ 3 = 0 := by
        dsimp only [A]
        rw [← Nat.cast_pow]
        refine (ZMod.natCast_eq_zero_iff _ _).mpr ?_
        rw [mul_pow, ← pow_mul, mul_comm k 3]
        exact dvd_mul_left (p ^ (3 * k)) (r ^ 3)
      rw [← Nat.add_sub_of_le hi, pow_add, hA3, zero_mul]
    have h1_zero : A * ∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (3 * k)))⁻¹ = 0 := by
      have hcast2 : ZMod.castHom (pow_dvd_pow p (show 2 * k ≤ 3 * k by omega)) (ZMod (p ^ (2 * k)))
          (∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (3 * k)))⁻¹) = 0 := by
        rw [map_sum]
        have hcongr : ∑ y ∈ nonMultSet p S,
            ZMod.castHom (pow_dvd_pow p (show 2 * k ≤ 3 * k by omega)) (ZMod (p ^ (2 * k))) ((y : ZMod (p ^ (3 * k)))⁻¹) =
            ∑ y ∈ nonMultSet p S, (y : ZMod (p ^ (2 * k)))⁻¹ := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hnd : ¬ p ∣ y := (Finset.mem_filter.mp hy).2
          exact castHom_inv_of_coprime (by omega) ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (3 * k))
        rw [hcongr]
        exact sum_nonMultSet_inv_mod_p2k hp hp5 hk
      have hz := zmod_mul_zero_of_castHom_zero hp.pos (show 2 * k ≤ 3 * k by omega) hcast2
      have hsub : 3 * k - 2 * k = k := by omega
      rw [hsub] at hz
      dsimp only [A]
      rw [Nat.cast_mul, mul_assoc, hz, mul_zero]
    have h2_zero : A ^ 2 * ∑ T ∈ (nonMultSet p S).powersetCard 2, ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ = 0 := by
      have hcast1 : ZMod.castHom (pow_dvd_pow p (show k ≤ 3 * k by omega)) (ZMod (p ^ k))
          (∑ T ∈ (nonMultSet p S).powersetCard 2, ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹) = 0 := by
        rw [map_sum]
        have hcongr : ∑ T ∈ (nonMultSet p S).powersetCard 2,
            ZMod.castHom (pow_dvd_pow p (show k ≤ 3 * k by omega)) (ZMod (p ^ k)) (∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹) =
            ∑ T ∈ (nonMultSet p S).powersetCard 2, ∏ y ∈ T, (y : ZMod (p ^ k))⁻¹ := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [map_prod]
          refine Finset.prod_congr rfl fun y hy => ?_
          have hy' := (Finset.mem_powersetCard.mp hT).1 hy
          have hnd : ¬ p ∣ y := (Finset.mem_filter.mp hy').2
          exact castHom_inv_of_coprime (by omega) ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (3 * k))
        rw [hcongr]
        exact sum_powersetCard_two_inv_mod_pk hp hp5 hk
      have hz := zmod_mul_zero_of_castHom_zero hp.pos (show k ≤ 3 * k by omega) hcast1
      have hsub : 3 * k - k = 2 * k := by omega
      rw [hsub] at hz
      have hpk2 : ((p ^ k : ℕ) : ZMod (p ^ (3 * k))) ^ 2 = ((p ^ (2 * k) : ℕ) : ZMod (p ^ (3 * k))) := by
        rw [← Nat.cast_pow, ← pow_mul, mul_comm k 2]
      dsimp only [A]
      rw [Nat.cast_mul, mul_pow, hpk2, mul_assoc, hz, mul_zero]
    have hsum_parts : ∑ T ∈ (nonMultSet p S).powerset, A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ =
        ∑ T ∈ (nonMultSet p S).powersetCard 0, A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ +
        ∑ T ∈ (nonMultSet p S).powersetCard 1, A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ +
        ∑ T ∈ (nonMultSet p S).powersetCard 2, A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ := by
      have hzero_ge3 : ∀ T ∈ (nonMultSet p S).powerset,
          T ∉ ((nonMultSet p S).powersetCard 0 ∪ (nonMultSet p S).powersetCard 1 ∪ (nonMultSet p S).powersetCard 2) →
          A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ = 0 := by
        intro T hT hnot
        have hge3 : 3 ≤ T.card := by
          by_contra hlt
          apply hnot
          have hsub := Finset.mem_powerset.mp hT
          have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
          simp only [Finset.mem_union, Finset.mem_powersetCard]
          rcases hcases with h | h | h
          · exact Or.inl (Or.inl ⟨hsub, h⟩)
          · exact Or.inl (Or.inr ⟨hsub, h⟩)
          · exact Or.inr ⟨hsub, h⟩
        rw [hA_cube T.card hge3, zero_mul]
      have hsub_all : ((nonMultSet p S).powersetCard 0 ∪ (nonMultSet p S).powersetCard 1 ∪ (nonMultSet p S).powersetCard 2) ⊆ (nonMultSet p S).powerset := by
        intro T hT
        simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powerset] at hT ⊢
        rcases hT with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      rw [← Finset.sum_subset hsub_all hzero_ge3]
      rw [Finset.sum_union, Finset.sum_union]
      · rw [Finset.disjoint_left]; intro T h1 h2
        have := (Finset.mem_powersetCard.mp h1).2
        have := (Finset.mem_powersetCard.mp h2).2; omega
      · rw [Finset.disjoint_left]; intro T h1 h2
        simp only [Finset.mem_union, Finset.mem_powersetCard] at h1 h2
        omega
    rw [hsum_parts]
    have h0 : ∑ T ∈ (nonMultSet p S).powersetCard 0, A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ = 1 := by
      simp
    have h1 : ∑ T ∈ (nonMultSet p S).powersetCard 1, A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ = 0 := by
      simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.card_singleton, pow_one, Finset.prod_singleton, ← Finset.mul_sum]
      exact h1_zero
    have h2 : ∑ T ∈ (nonMultSet p S).powersetCard 2, A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ = 0 := by
      have hcongr : ∑ T ∈ (nonMultSet p S).powersetCard 2, A ^ T.card * ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ =
          A ^ 2 * ∑ T ∈ (nonMultSet p S).powersetCard 2, ∏ y ∈ T, (y : ZMod (p ^ (3 * k)))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [(Finset.mem_powersetCard.mp hT).2]
      rw [hcongr, h2_zero]
    rw [h0, h1, h2, add_zero, add_zero]
  rw [hprod_factor, hone_add, mul_one]

/-- Kazandzidis binomial supercongruence modulo `p^(3*k)` for `p >= 5` and `k >= 1`
(Mestrovic 2011, Eq. 39). -/
theorem kazandzidis_supercongruence (p k r s : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    ((Nat.choose ((r + s) * p ^ k) (r * p ^ k) : ℕ) : ZMod (p ^ (3 * k))) =
    ((Nat.choose ((r + s) * p ^ (k - 1)) (r * p ^ (k - 1)) : ℕ) : ZMod (p ^ (3 * k))) := by
  set R := r * p ^ (k - 1)
  set S := s * p ^ (k - 1)
  have hRp : R * p = r * p ^ k := by
    dsimp only [R]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hRSp : (R + S) * p = (r + s) * p ^ k := by
    rw [Nat.add_mul, hRp]; dsimp only [S]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]; ring
  have hRS : R + S = (r + s) * p ^ (k - 1) := by dsimp only [R, S]; ring
  have hbase := choose_mul_nonMultProd p R S hp.pos
  rw [hRSp, hRp, hRS] at hbase
  have hcast : ((Nat.choose ((r + s) * p ^ k) (r * p ^ k) : ℕ) : ZMod (p ^ (3 * k))) * (nonMultProd p S : ZMod (p ^ (3 * k))) =
      ((Nat.choose ((r + s) * p ^ (k - 1)) (r * p ^ (k - 1)) : ℕ) : ZMod (p ^ (3 * k))) *
      ∏ y ∈ nonMultSet p S, ((r * p ^ k + y : ℕ) : ZMod (p ^ (3 * k))) := by
    have := congrArg (fun n : ℕ => (n : ZMod (p ^ (3 * k)))) hbase
    simpa only [Nat.cast_mul, Nat.cast_prod] using this
  rw [prod_shift_nonMultSet_eq p k r s hp hp5 hk] at hcast
  have hu_prod : IsUnit (nonMultProd p S : ZMod (p ^ (3 * k))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((nonMultProd_coprime p S hp).pow_right (3 * k))
  exact zmod_cancel_coprime hu_prod (by simpa only [mul_comm] using hcast)

/-! ### Part 3: Universal p-Free Factorial Block Power Law & Peter Bala's General Supercongruence -/

/-- Universal block power congruence: the p-free factorial product up to `c * p^k`
equals the `c`-th power of the fundamental block `nonMultProd p (p^(k-1))` modulo `p^(3*k)`. -/
theorem nonMultProd_mul_pow_congr (p k c : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    ((nonMultProd p (c * p ^ (k - 1)) : ℕ) : ZMod (p ^ (3 * k))) =
    ((nonMultProd p (p ^ (k - 1)) : ℕ) : ZMod (p ^ (3 * k))) ^ c := by
  induction c with
  | zero =>
    simp [nonMultProd, nonMultSet]
  | succ c ih =>
    have hadd : (c + 1) * p ^ (k - 1) = c * p ^ (k - 1) + 1 * p ^ (k - 1) := by ring
    have hsplit := nonMultProd_add_eq p (c * p ^ (k - 1)) (1 * p ^ (k - 1))
    rw [← hadd] at hsplit
    have hcp : c * p ^ (k - 1) * p = c * p ^ k := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    have hcast : ((nonMultProd p ((c + 1) * p ^ (k - 1)) : ℕ) : ZMod (p ^ (3 * k))) =
        ((nonMultProd p (c * p ^ (k - 1)) : ℕ) : ZMod (p ^ (3 * k))) *
        ∏ y ∈ nonMultSet p (1 * p ^ (k - 1)), ((c * p ^ k + y : ℕ) : ZMod (p ^ (3 * k))) := by
      have := congrArg (fun x : ℕ => (x : ZMod (p ^ (3 * k)))) hsplit
      simpa only [Nat.cast_mul, Nat.cast_prod, hcp] using this
    rw [hcast, ih, prod_shift_nonMultSet_eq p k c 1 hp hp5 hk, one_mul]
    ring

/-- Exact coprime-factorial step identity for `a(m * p)` vs `a(m)`, completely avoiding
any binomial denominator `C(6m, m)`. -/
theorem a_mul_prime_nonMultProd_rel (p m : ℕ) (hp : p.Prime) :
    (nonMultProd p (15 * m) * nonMultProd p (10 * m) * nonMultProd p (6 * m)) * a (m * p) =
    (nonMultProd p (30 * m) * nonMultProd p m) * a m := by
  have hdiv1 : a (m * p) * ((15 * (m * p)).factorial * (10 * (m * p)).factorial * (6 * (m * p)).factorial) =
      (30 * (m * p)).factorial * (m * p).factorial := Nat.div_mul_cancel (a_den_dvd_num (m * p))
  have hdiv0 : a m * ((15 * m).factorial * (10 * m).factorial * (6 * m).factorial) =
      (30 * m).factorial * m.factorial := Nat.div_mul_cancel (a_den_dvd_num m)
  have hm15 : 15 * (m * p) = (15 * m) * p := by ring
  have hm10 : 10 * (m * p) = (10 * m) * p := by ring
  have hm6 : 6 * (m * p) = (6 * m) * p := by ring
  have hm30 : 30 * (m * p) = (30 * m) * p := by ring
  rw [hm15, hm10, hm6, hm30,
    factorial_mul_eq p (15 * m) hp.pos,
    factorial_mul_eq p (10 * m) hp.pos,
    factorial_mul_eq p (6 * m) hp.pos,
    factorial_mul_eq p (30 * m) hp.pos,
    factorial_mul_eq p m hp.pos] at hdiv1
  have hp31L : p ^ (31 * m) = p ^ (15 * m) * p ^ (10 * m) * p ^ (6 * m) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hp31R : p ^ (31 * m) = p ^ (30 * m) * p ^ m := by
    rw [← pow_add]; congr 1; omega
  set F := p ^ (31 * m) * ((15 * m).factorial * (10 * m).factorial * (6 * m).factorial)
  have hF_pos : 0 < F := by
    dsimp only [F]
    positivity [hp.pos, Nat.factorial_pos (15 * m), Nat.factorial_pos (10 * m), Nat.factorial_pos (6 * m)]
  refine Nat.eq_of_mul_eq_mul_left hF_pos ?_
  calc F * ((nonMultProd p (15 * m) * nonMultProd p (10 * m) * nonMultProd p (6 * m)) * a (m * p))
      = a (m * p) * ((p ^ (15 * m) * (15 * m).factorial * nonMultProd p (15 * m)) *
          (p ^ (10 * m) * (10 * m).factorial * nonMultProd p (10 * m)) *
          (p ^ (6 * m) * (6 * m).factorial * nonMultProd p (6 * m))) := by
            dsimp only [F]; rw [hp31L]; ring
    _ = (p ^ (30 * m) * (30 * m).factorial * nonMultProd p (30 * m)) *
          (p ^ m * m.factorial * nonMultProd p m) := hdiv1
    _ = (p ^ (30 * m) * p ^ m) * ((30 * m).factorial * m.factorial) *
          (nonMultProd p (30 * m) * nonMultProd p m) := by ring
    _ = p ^ (31 * m) * (a m * ((15 * m).factorial * (10 * m).factorial * (6 * m).factorial)) *
          (nonMultProd p (30 * m) * nonMultProd p m) := by rw [← hp31R, ← hdiv0]
    _ = F * ((nonMultProd p (30 * m) * nonMultProd p m) * a m) := by dsimp only [F]; ring

/-- Unconditional proof of Peter Bala's general supercongruence conjecture (Jan 24 2020):
`a(n * p^k) == a(n * p^(k-1)) (mod p^(3 * k))` for every prime `p >= 5`, every `k >= 1`,
and every natural number `n` (even when `p | C(6 * n, n)`). -/
theorem bala_general_supercongruence (n p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    (p : ℤ) ^ (3 * k) ∣ ((a (n * p ^ k) : ℤ) - (a (n * p ^ (k - 1)) : ℤ)) := by
  set m := n * p ^ (k - 1)
  have hmp : n * p ^ k = m * p := by
    dsimp only [m]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hrel := a_mul_prime_nonMultProd_rel p m hp
  rw [← hmp] at hrel
  have hcast := congrArg (fun x : ℕ => (x : ZMod (p ^ (3 * k)))) hrel
  simp only [Nat.cast_mul] at hcast
  set B₀ : ZMod (p ^ (3 * k)) := ((nonMultProd p (p ^ (k - 1)) : ℕ) : ZMod (p ^ (3 * k)))
  have hc15 : ((nonMultProd p (15 * m) : ℕ) : ZMod (p ^ (3 * k))) = B₀ ^ (15 * n) := by
    have : 15 * m = (15 * n) * p ^ (k - 1) := by dsimp only [m]; ring
    rw [this]; exact nonMultProd_mul_pow_congr p k (15 * n) hp hp5 hk
  have hc10 : ((nonMultProd p (10 * m) : ℕ) : ZMod (p ^ (3 * k))) = B₀ ^ (10 * n) := by
    have : 10 * m = (10 * n) * p ^ (k - 1) := by dsimp only [m]; ring
    rw [this]; exact nonMultProd_mul_pow_congr p k (10 * n) hp hp5 hk
  have hc6 : ((nonMultProd p (6 * m) : ℕ) : ZMod (p ^ (3 * k))) = B₀ ^ (6 * n) := by
    have : 6 * m = (6 * n) * p ^ (k - 1) := by dsimp only [m]; ring
    rw [this]; exact nonMultProd_mul_pow_congr p k (6 * n) hp hp5 hk
  have hc30 : ((nonMultProd p (30 * m) : ℕ) : ZMod (p ^ (3 * k))) = B₀ ^ (30 * n) := by
    have : 30 * m = (30 * n) * p ^ (k - 1) := by dsimp only [m]; ring
    rw [this]; exact nonMultProd_mul_pow_congr p k (30 * n) hp hp5 hk
  have hc1 : ((nonMultProd p m : ℕ) : ZMod (p ^ (3 * k))) = B₀ ^ n :=
    nonMultProd_mul_pow_congr p k n hp hp5 hk
  rw [hc15, hc10, hc6, hc30, hc1] at hcast
  have hbL : B₀ ^ (15 * n) * B₀ ^ (10 * n) * B₀ ^ (6 * n) = B₀ ^ (31 * n) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hbR : B₀ ^ (30 * n) * B₀ ^ n = B₀ ^ (31 * n) := by
    rw [← pow_add]; congr 1; omega
  rw [hbL, hbR] at hcast
  have huB0 : IsUnit B₀ :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((nonMultProd_coprime p (p ^ (k - 1)) hp).pow_right (3 * k))
  have huB31 : IsUnit (B₀ ^ (31 * n)) := huB0.pow (31 * n)
  have ha_eq : (a (n * p ^ k) : ZMod (p ^ (3 * k))) = (a (n * p ^ (k - 1)) : ZMod (p ^ (3 * k))) :=
    zmod_cancel_coprime huB31 hcast
  set diff : ℤ := (a (n * p ^ k) : ℤ) - (a (n * p ^ (k - 1)) : ℤ)
  have hsub0 : (diff : ZMod (p ^ (3 * k))) = 0 := by
    dsimp only [diff]
    push_cast
    exact sub_eq_zero.mpr ha_eq
  have hdvd_cast := (ZMod.intCast_zmod_eq_zero_iff_dvd diff (p ^ (3 * k))).mp hsub0
  simpa using hdvd_cast

/-- Strengthened p-adic valuation shift: when `p^e` divides the multiplier `n = m * p^e`,
the supercongruence modulus boosts automatically from `p^(3*k)` to `p^(3*(k + e))`. -/
theorem bala_padic_boost_supercongruence (m e p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    (p : ℤ) ^ (3 * (k + e)) ∣
      ((a (m * p ^ e * p ^ k) : ℤ) - (a (m * p ^ e * p ^ (k - 1)) : ℤ)) := by
  have h1 : m * p ^ e * p ^ k = m * p ^ (k + e) := by
    rw [mul_assoc, ← pow_add, add_comm e k]
  have h2 : m * p ^ e * p ^ (k - 1) = m * p ^ (k + e - 1) := by
    have hke : e + (k - 1) = k + e - 1 := by omega
    rw [mul_assoc, ← pow_add, hke]
  rw [h1, h2]
  exact bala_general_supercongruence m p (k + e) hp hp5 (by omega)

/-- Upstream `FormalConjectures/OEIS/211417.lean` `supercongruence` (`n = 1` specialization). -/
theorem supercongruence (p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    (p : ℤ) ^ (3 * k) ∣ ((a (p ^ k) : ℤ) - (a (p ^ (k - 1)) : ℤ)) := by
  simpa only [one_mul] using bala_general_supercongruence 1 p k hp hp5 hk

#print axioms a_den_dvd_num
#print axioms kazandzidis_supercongruence
#print axioms nonMultProd_mul_pow_congr
#print axioms a_mul_prime_nonMultProd_rel
#print axioms bala_general_supercongruence
#print axioms bala_padic_boost_supercongruence
#print axioms supercongruence

end OeisA211417Bala
