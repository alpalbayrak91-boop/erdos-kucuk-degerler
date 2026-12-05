/-
Copyright 2026 The Formal Conjectures Authors.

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
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Integrality and divisibility properties of OEIS A211417

Complete formal proofs of all six divisibility conjectures in `FormalConjectures/OEIS/211417.lean`
for the Chebyshev integral factorial ratio sequence:
  `a(n) = (30n)! n! / ((15n)! (10n)! (6n)!)`

Proved theorems:
1. `thirty_mul_sub_one_dvd_a`
2. `seven_mul_a_dvd_two_mul_add_one`
3. `a_dvd_three_mul_add_one`
4. `a_dvd_five_mul_add_one`
5. `forty_two_mul_a_dvd_product`
6. `general_divisibility`
-/

set_option autoImplicit false
set_option warningAsError true

namespace OeisA211417

/--
Integral factorial ratio sequence:
`a(n) = (30n)! n! / ((15n)! (10n)! (6n)!)`
-/
def a (n : ℕ) : ℕ :=
  (Nat.factorial (30 * n) * Nat.factorial n) /
  (Nat.factorial (15 * n) * Nat.factorial (10 * n) * Nat.factorial (6 * n))

open Nat Int Finset

def coprimeIndices (r : ℕ) : Finset ℕ :=
  (Finset.range (r + 1)).filter (fun i => 1 ≤ i ∧ Nat.gcd i 30 = 1)

/--
The product term in the denominator of the general conjecture:
product over `1 <= i <= r` with `gcd(i, 30) = 1` of `(30n - i)` in `ℤ`.
-/
def divisorProduct (n r : ℕ) : ℤ :=
  (coprimeIndices r).prod (fun i : ℕ => 30 * (n : ℤ) - (i : ℤ))

lemma a_0 : a 0 = 1 := by rfl

lemma a_1 : a 1 = 77636318760 := by rfl

lemma a_2 : a 2 = 53837289804317953893960 := by rfl

lemma a_3 : a 3 = 43880754270176401422739454033276880 := by rfl

lemma a_4 : a 4 = 38113558705192522309151157825210540422513019720 := by rfl

section Helpers

private lemma prod_pos_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  revert h
  refine Finset.induction_on s (by simp) fun i t hit ih h => ?_
  rw [Finset.prod_insert hit]
  exact Nat.mul_pos (h i (Finset.mem_insert_self i t))
    (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma sum_le_sum_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  classical
  revert h
  refine Finset.induction_on s (by simp) fun i t hit ih h => ?_
  rw [Finset.sum_insert hit, Finset.sum_insert hit]
  exact Nat.add_le_add (h i (Finset.mem_insert_self i t))
    (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma sum_le_sum_subset_nat {ι : Type*} {s t : Finset ι} (f : ι → ℕ)
    (hsub : s ⊆ t) : (∑ i ∈ s, f i) ≤ ∑ i ∈ t, f i := by
  classical
  have hfilter : s = t.filter (fun i => i ∈ s) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun hi => ⟨hsub hi, hi⟩, fun hi => hi.2⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not t (fun i => i ∈ s) f).symm
  rw [← hfilter] at hsplit
  omega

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

private lemma mul_div_self_left {q m : ℕ} (hq : 0 < q) : (q * m) / q = m :=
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

/-- Recursive p-adic valuation on natural numbers. -/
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

private lemma vp_pow {p x m : ℕ} (hp : p.Prime) (hx : 0 < x) :
    vp p (x ^ m) = m * vp p x := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.zero_mul]
    have hnd : ¬ p ∣ 1 := by
      intro hd
      have := Nat.le_of_dvd Nat.zero_lt_one hd
      have := hp.two_le
      omega
    rw [vp_of_pos hp Nat.zero_lt_one]
    simp only [hnd, ↓reduceIte]
  | succ m ih =>
    rw [pow_succ', vp_mul hp hx (pow_pos hx m), ih]
    ring

private lemma vp_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ} (hp : p.Prime)
    (hpos : ∀ i ∈ s, 0 < f i) :
    vp p (∏ i ∈ s, f i) = ∑ i ∈ s, vp p (f i) := by
  classical
  revert hpos
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.prod_empty, Finset.sum_empty]
    have h0 := vp_pow hp Nat.zero_lt_one (m := 0)
    simpa using h0
  · intro i t hit ih hpos
    have hi : 0 < f i := hpos i (Finset.mem_insert_self i t)
    have ht : ∀ j ∈ t, 0 < f j := fun j hj => hpos j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hit, Finset.sum_insert hit,
      vp_mul hp hi (prod_pos_nat t f ht), ih ht]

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

private lemma dvd_of_forall_exact_prime_pow {M X : ℕ} (hM : M ≠ 0)
    (h : ∀ p e : ℕ, p.Prime → 1 ≤ e → p ^ e ∣ M → ¬ p ^ (e + 1) ∣ M → p ^ e ∣ X) :
    M ∣ X := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · exact dvd_zero M
  · refine dvd_of_forall_vp_le M X (Nat.pos_of_ne_zero hM) hX fun p hp => ?_
    set e := vp p M
    rcases Nat.eq_zero_or_pos e with _he0 | he1
    · omega
    · rcases pow_vp_spec hp M (Nat.pos_of_ne_zero hM) with ⟨hdvd, hndvd⟩
      exact (pow_dvd_iff_le_vp hp hX e).mp (h p e hp he1 hdvd hndvd)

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

/-- Legendre's formula for factorials. -/
private lemma vp_factorial_eq_sum {p m : ℕ} (b : ℕ) (hp : p.Prime) (hmb : m < p ^ b) :
    vp p m.factorial = ∑ s ∈ Finset.Ico 1 b, m / p ^ s := by
  induction m with
  | zero =>
    simp only [Nat.factorial_zero, Nat.zero_div, Finset.sum_const_zero]
    have h0 := vp_pow hp Nat.zero_lt_one (m := 0)
    simpa using h0
  | succ m ih =>
    rw [Nat.factorial_succ, vp_mul hp (Nat.succ_pos m) (Nat.factorial_pos m),
      ih (by omega), vp_eq_sum_Ico b hp (Nat.succ_pos m) hmb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [div_succ_eq (pow_pos hp.pos s), Nat.add_comm]

private lemma lt_two_pow_succ (m : ℕ) : m < 2 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ _m _ih => rw [pow_succ']; omega

private lemma lt_prime_pow_succ {p : ℕ} (hp : p.Prime) (m : ℕ) : m < p ^ (m + 1) :=
  lt_of_lt_of_le (lt_two_pow_succ m) (Nat.pow_le_pow_left hp.two_le (m + 1))

private lemma lt_two_pow_self (s : ℕ) : s < 2 ^ s := by
  induction s with
  | zero => decide
  | succ _s _ih => rw [pow_succ']; omega

private lemma lt_prime_pow_self {p : ℕ} (hp : p.Prime) (s : ℕ) : s < p ^ s :=
  lt_of_lt_of_le (lt_two_pow_self s) (Nat.pow_le_pow_left hp.two_le s)

/-! ### Chebyshev-Landau Step Function for `(30, 1)` vs `(15, 10, 6)` -/

private def numTerm (n d : ℕ) : ℕ := (30 * n) / d + n / d

private def denTerm (n d : ℕ) : ℕ := (15 * n) / d + (10 * n) / d + (6 * n) / d

private def delta (n q : ℕ) : ℕ := numTerm n q - denTerm n q

private lemma div_div_mul_cancel (m q u : ℕ) (hu : 0 < u) :
    ((u * m) / q) / u = m / q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [Nat.div_div_eq_div_mul]
    have hdm : q * (m / q) + m % q = m := Nat.div_add_mod m q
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

private lemma numTerm_eq_K (n q : ℕ) :
    numTerm n q = (30 * n) / q + ((30 * n) / q) / 30 := by
  unfold numTerm
  have h30 : ((30 * n) / q) / 30 = n / q := div_div_mul_cancel n q 30 (by omega)
  rw [h30]

private lemma denTerm_eq_K (n q : ℕ) :
    denTerm n q = ((30 * n) / q) / 2 + ((30 * n) / q) / 3 + ((30 * n) / q) / 5 := by
  unfold denTerm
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
  rw [h2, h3, h5]

private lemma chebyshev_nonneg (K : ℕ) :
    K / 2 + K / 3 + K / 5 ≤ K + K / 30 := by
  omega

private lemma chebyshev_jump (K : ℕ)
    (h :
      (1 ≤ K % 30 ∧ K % 30 ≤ 5) ∨
      (7 ≤ K % 30 ∧ K % 30 ≤ 9) ∨
      K % 30 = 11 ∨
      (13 ≤ K % 30 ∧ K % 30 ≤ 14) ∨
      K % 30 = 17 ∨
      K % 30 = 19 ∨
      K % 30 = 23 ∨
      K % 30 = 29) :
    K / 2 + K / 3 + K / 5 + 1 ≤ K + K / 30 := by
  omega

private lemma denTerm_le_numTerm (n q : ℕ) : denTerm n q ≤ numTerm n q := by
  rw [denTerm_eq_K, numTerm_eq_K]
  exact chebyshev_nonneg ((30 * n) / q)

private lemma jump_of_K_eq {n d K : ℕ} (hK : (30 * n) / d = K)
    (h :
      (1 ≤ K % 30 ∧ K % 30 ≤ 5) ∨
      (7 ≤ K % 30 ∧ K % 30 ≤ 9) ∨
      K % 30 = 11 ∨
      (13 ≤ K % 30 ∧ K % 30 ≤ 14) ∨
      K % 30 = 17 ∨
      K % 30 = 19 ∨
      K % 30 = 23 ∨
      K % 30 = 29) :
    denTerm n d + 1 ≤ numTerm n d := by
  rw [denTerm_eq_K, numTerm_eq_K, hK]
  exact chebyshev_jump K h

private lemma a_pos_and_vp_eq (n : ℕ) :
    0 < a n ∧ ∀ (p b : ℕ), p.Prime → 30 * n < p ^ b →
      vp p (a n) = ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) := by
  set num := (30 * n).factorial * n.factorial
  set den := (15 * n).factorial * (10 * n).factorial * (6 * n).factorial
  have hnum_pos : 0 < num :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hden_pos : 0 < den :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hvp_num : ∀ (p b : ℕ), p.Prime → 30 * n < p ^ b →
      vp p num = ∑ s ∈ Finset.Ico 1 b, numTerm n (p ^ s) := by
    intro p b hp hb
    rw [vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _),
      vp_factorial_eq_sum b hp hb, vp_factorial_eq_sum b hp (by omega), ← Finset.sum_add_distrib]
    rfl
  have hvp_den : ∀ (p b : ℕ), p.Prime → 30 * n < p ^ b →
      vp p den = ∑ s ∈ Finset.Ico 1 b, denTerm n (p ^ s) := by
    intro p b hp _hb
    rw [vp_mul hp (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _),
      vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _),
      vp_factorial_eq_sum b hp (by omega), vp_factorial_eq_sum b hp (by omega),
      vp_factorial_eq_sum b hp (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rfl
  have hdvd : den ∣ num := by
    refine dvd_of_forall_vp_le _ _ hden_pos hnum_pos fun p hp => ?_
    have hb : 30 * n < p ^ (30 * n + 1) := lt_prime_pow_succ hp (30 * n)
    rw [hvp_den p (30 * n + 1) hp hb, hvp_num p (30 * n + 1) hp hb]
    exact sum_le_sum_nat _ _ _ fun s _ => denTerm_le_numTerm n (p ^ s)
  have ha_mul : a n * den = num := Nat.div_mul_cancel hdvd
  have ha_pos : 0 < a n := by
    rcases Nat.eq_zero_or_pos (a n) with ha0 | hpos
    · rw [ha0, Nat.zero_mul] at ha_mul; omega
    · exact hpos
  refine ⟨ha_pos, fun p b hp hb => ?_⟩
  have hmul_vp : vp p (a n) + vp p den = vp p num := by
    rw [← vp_mul hp ha_pos hden_pos, ha_mul]
  rw [hvp_den p b hp hb, hvp_num p b hp hb] at hmul_vp
  have _hsplit_sum :
      (∑ s ∈ Finset.Ico 1 b, numTerm n (p ^ s)) =
      (∑ s ∈ Finset.Ico 1 b, delta n (p ^ s)) +
      (∑ s ∈ Finset.Ico 1 b, denTerm n (p ^ s)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have _hle := denTerm_le_numTerm n (p ^ s)
    unfold delta
    omega
  omega

private lemma pow_card_dvd_a {p n : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS_pos : ∀ i ∈ S, 1 ≤ i)
    (hS_jump : ∀ i ∈ S, denTerm n (p ^ i) + 1 ≤ numTerm n (p ^ i)) :
    p ^ S.card ∣ a n := by
  rcases a_pos_and_vp_eq n with ⟨ha_pos, ha_vp⟩
  rw [pow_dvd_iff_le_vp hp ha_pos]
  let b := max (30 * n + 1) (S.sup id + 1)
  have hb_ge : 30 * n + 1 ≤ b := le_max_left _ _
  have hb_top : 30 * n < p ^ b :=
    lt_of_lt_of_le (lt_prime_pow_succ hp (30 * n)) (Nat.pow_le_pow_right hp.pos hb_ge)
  have hS_sub : S ⊆ Finset.Ico 1 b := by
    intro i hi
    rw [Finset.mem_Ico]
    refine ⟨hS_pos i hi, ?_⟩
    have hle : i ≤ S.sup id := Finset.le_sup (f := id) hi
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  rw [ha_vp p b hp hb_top]
  calc S.card = ∑ _i ∈ S, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ S, delta n (p ^ i) := by
        refine sum_le_sum_nat S _ _ fun i hi => ?_
        have _hj := hS_jump i hi
        unfold delta
        omega
    _ ≤ ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) := sum_le_sum_subset_nat _ hS_sub

/-! ### Specialized Jump Lemmas -/

private lemma coprime_thirty_mods {i : ℕ} (hg : Nat.gcd i 30 = 1) :
    i % 2 ≠ 0 ∧ i % 3 ≠ 0 ∧ i % 5 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h2
    have hd : 2 ∣ Nat.gcd i 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by decide)
    rw [hg] at hd; omega
  · intro h3
    have hd : 3 ∣ Nat.gcd i 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
    rw [hg] at hd; omega
  · intro h5
    have hd : 5 ∣ Nat.gcd i 30 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h5) (by decide)
    rw [hg] at hd; omega

private lemma unit_mod30_jump_cases :
    ∀ r ∈ Finset.range 30, r % 2 ≠ 0 → r % 3 ≠ 0 → r % 5 ≠ 0 →
      (1 ≤ r ∧ r ≤ 5) ∨
      (7 ≤ r ∧ r ≤ 9) ∨
      r = 11 ∨
      (13 ≤ r ∧ r ≤ 14) ∨
      r = 17 ∨
      r = 19 ∨
      r = 23 ∨
      r = 29 := by
  decide

private lemma jump_of_dvd_thirty_mul_sub {n d i : ℕ}
    (_hi_pos : 1 ≤ i) (_hi_lt : i < d) (_hi_le : i ≤ 30 * n)
    (hg : Nat.gcd i 30 = 1) (hdvd : d ∣ 30 * n - i) :
    denTerm n d + 1 ≤ numTerm n d := by
  rcases hdvd with ⟨m, hm⟩
  have h30n : 30 * n = d * m + i := by omega
  have hK : (30 * n) / d = m :=
    div_eq_of_bounds (by omega) (by rw [Nat.mul_add, Nat.mul_one]; omega)
  rcases coprime_thirty_mods hg with ⟨_hi2, _hi3, _hi5⟩
  have hm2 : m % 2 ≠ 0 := by
    intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, rfl⟩
    have _h1 : d * (2 * t) = 2 * (d * t) := by ring
    omega
  have hm3 : m % 3 ≠ 0 := by
    intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, rfl⟩
    have _h1 : d * (3 * t) = 3 * (d * t) := by ring
    omega
  have hm5 : m % 5 ≠ 0 := by
    intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, rfl⟩
    have _h1 : d * (5 * t) = 5 * (d * t) := by ring
    omega
  exact jump_of_K_eq hK (unit_mod30_jump_cases (m % 30)
    (Finset.mem_range.mpr (Nat.mod_lt m (by omega))) (by omega) (by omega) (by omega))

private lemma jump_of_window {n q : ℕ} (_hlt : 5 * n < q) (_hle : q ≤ 30 * n) :
    denTerm n q + 1 ≤ numTerm n q := by
  have hdm : q * ((30 * n) / q) + (30 * n) % q = 30 * n := Nat.div_add_mod (30 * n) q
  have hq_pos : 0 < q := by omega
  have _hm_lt : (30 * n) % q < q := Nat.mod_lt (30 * n) hq_pos
  generalize hK : (30 * n) / q = K at hdm
  have hK_ge : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · simp at hdm; omega
    · exact hpos
  have hK_le : K ≤ 5 := by
    by_contra _hnot
    have h6 : 6 ≤ K := by omega
    have _hmul : q * 6 ≤ q * K := Nat.mul_le_mul_left q h6
    omega
  exact jump_of_K_eq hK (Or.inl (by omega))

private lemma jump_of_dvd_two_mul_add_one {n d : ℕ} (_hd8 : 8 ≤ d) (hdvd : d ∣ 2 * n + 1) :
    denTerm n d + 1 ≤ numTerm n d := by
  rcases hdvd with ⟨m, hm⟩
  have _hm_odd : m % 2 = 1 := by
    rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
    · exfalso
      rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨t, rfl⟩
      have _h1 : d * (2 * t) = 2 * (d * t) := by ring
      omega
    · exact hm1
  have _h30n : 30 * n + 15 = d * (15 * m) := by
    calc 30 * n + 15 = 15 * (2 * n + 1) := by ring
      _ = 15 * (d * m) := by rw [hm]
      _ = d * (15 * m) := by ring
  rcases (by omega : 15 ≤ d ∨ d < 15) with _hd15 | _hd15
  · have hK : (30 * n) / d = 15 * m - 1 := by
      apply div_eq_of_bounds
      · have _h1 : d * (15 * m - 1) + d = d * (15 * m) := by
          rw [← Nat.mul_add_one, show 15 * m - 1 + 1 = 15 * m by omega]
        omega
      · rw [show 15 * m - 1 + 1 = 15 * m by omega]
        omega
    exact jump_of_K_eq hK (by omega)
  · have hK : (30 * n) / d = 15 * m - 2 := by
      apply div_eq_of_bounds
      · have _h1 : d * (15 * m - 2) + 2 * d = d * (15 * m) := by
          calc d * (15 * m - 2) + 2 * d = d * ((15 * m - 2) + 2) := by ring
            _ = d * (15 * m) := by rw [show 15 * m - 2 + 2 = 15 * m by omega]
        omega
      · have _h1 : d * (15 * m - 1) + d = d * (15 * m) := by
          rw [← Nat.mul_add_one, show 15 * m - 1 + 1 = 15 * m by omega]
        rw [show 15 * m - 2 + 1 = 15 * m - 1 by omega]
        omega
    exact jump_of_K_eq hK (by omega)

private lemma jump_of_dvd_three_mul_add_one {n d : ℕ}
    (hd_cond : 10 ≤ d ∨ d = 4 ∨ d = 7) (hdvd : d ∣ 3 * n + 1) :
    denTerm n d + 1 ≤ numTerm n d := by
  rcases hdvd with ⟨m, hm⟩
  have _hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm
    · exact hpos
  have _hm3_ne0 : m % 3 ≠ 0 := by
    intro hm0
    rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨t, rfl⟩
    have _h1 : d * (3 * t) = 3 * (d * t) := by ring
    omega
  have _h30n : 30 * n + 10 = d * (10 * m) := by
    calc 30 * n + 10 = 10 * (3 * n + 1) := by ring
      _ = 10 * (d * m) := by rw [hm]
      _ = d * (10 * m) := by ring
  rcases hd_cond with _hd10 | rfl | rfl
  · have hK : (30 * n) / d = 10 * m - 1 := by
      apply div_eq_of_bounds
      · have _h1 : d * (10 * m - 1) + d = d * (10 * m) := by
          rw [← Nat.mul_add_one, show 10 * m - 1 + 1 = 10 * m by omega]
        omega
      · rw [show 10 * m - 1 + 1 = 10 * m by omega]
        omega
    exact jump_of_K_eq hK (by omega)
  · have _hm3 : m % 3 = 1 := by omega
    have hK : (30 * n) / 4 = 10 * m - 3 :=
      div_eq_of_bounds (by omega) (by omega)
    exact jump_of_K_eq hK (by omega)
  · have _hm3 : m % 3 = 1 := by omega
    have hK : (30 * n) / 7 = 10 * m - 2 :=
      div_eq_of_bounds (by omega) (by omega)
    exact jump_of_K_eq hK (by omega)

private lemma jump_of_dvd_five_mul_add_one {n d : ℕ} (_hd6 : 6 ≤ d) (hdvd : d ∣ 5 * n + 1) :
    denTerm n d + 1 ≤ numTerm n d := by
  rcases hdvd with ⟨m, hm⟩
  have _hm5 : m % 5 ≠ 0 := by
    intro h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨t, rfl⟩
    have _h1 : d * (5 * t) = 5 * (d * t) := by ring
    omega
  have _h30n : 30 * n + 6 = d * (6 * m) := by
    calc 30 * n + 6 = 6 * (5 * n + 1) := by ring
      _ = 6 * (d * m) := by rw [hm]
      _ = d * (6 * m) := by ring
  have hK : (30 * n) / d = 6 * m - 1 := by
    apply div_eq_of_bounds
    · have _h1 : d * (6 * m - 1) + d = d * (6 * m) := by
        rw [← Nat.mul_add_one, show 6 * m - 1 + 1 = 6 * m by omega]
      omega
    · rw [show 6 * m - 1 + 1 = 6 * m by omega]
      omega
  exact jump_of_K_eq hK (by omega)

/-! ### Core Natural-Number Divisibility Lemmas -/

private lemma nat_thirty_mul_sub_one_dvd_a {n : ℕ} (_hn : 1 ≤ n) :
    (30 * n - 1) ∣ a n := by
  apply dvd_of_forall_exact_prime_pow (by omega : 30 * n - 1 ≠ 0)
  intro p e hp _he1 hdvd _
  let S : Finset ℕ := Finset.Icc 1 e
  have hS_card : S.card = e := by dsimp [S]; rw [Nat.card_Icc]; omega
  have ha := pow_card_dvd_a hp S
    (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
    (by
      intro i hi
      simp only [S, Finset.mem_Icc] at hi
      have _hpi_ge : 2 ≤ p ^ i := by
        calc 2 ≤ p ^ 1 := by simpa using hp.two_le
          _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
      exact jump_of_dvd_thirty_mul_sub (i := 1) le_rfl (by omega) (by omega)
        (by decide) (dvd_trans (Nat.pow_dvd_pow p hi.2) hdvd))
  rwa [hS_card] at ha

private lemma nat_two_mul_add_one_dvd_seven_mul_a (n : ℕ) :
    (2 * n + 1) ∣ 7 * a n := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · exact one_dvd _
  · apply dvd_of_forall_exact_prime_pow (by omega : 2 * n + 1 ≠ 0)
    intro p e hp he1 hdvd _
    have _hp_ne_2 : p ≠ 2 := by
      intro h2; subst h2
      have _h2d : 2 ∣ 2 * n + 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 he1) hdvd
      omega
    by_cases hp35 : p = 3 ∨ p = 5
    · have hp_le5 : p ≤ 5 := by rcases hp35 with rfl | rfl <;> omega
      have hp_ge3 : 3 ≤ p := by rcases hp35 with rfl | rfl <;> omega
      let k := Nat.log p (5 * n) + 1
      have h5n_lt : 5 * n < p ^ k := Nat.lt_pow_succ_log_self hp.one_lt (5 * n)
      have hpk_le : p ^ k ≤ 30 * n := by
        have hlog : p ^ Nat.log p (5 * n) ≤ 5 * n := Nat.pow_log_le_self p (by omega)
        calc p ^ k = p ^ Nat.log p (5 * n) * p := pow_succ p _
          _ ≤ (5 * n) * 5 := Nat.mul_le_mul hlog hp_le5
          _ ≤ 30 * n := by omega
      have _he_lt_k : e < k := by
        have _hpe_le : p ^ e ≤ 2 * n + 1 := Nat.le_of_dvd (by omega) hdvd
        exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by omega : p ^ e < p ^ k)
      let S : Finset ℕ := insert k (Finset.Icc 2 e)
      have hk_not : k ∉ Finset.Icc 2 e := by simp only [Finset.mem_Icc]; omega
      have hS_card : S.card = e := by
        dsimp [S]; rw [Finset.card_insert_of_notMem hk_not, Nat.card_Icc]; omega
      have ha := pow_card_dvd_a hp S
        (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi; omega)
        (by
          intro i hi
          simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
          rcases hi with rfl | ⟨hi2, hie⟩
          · exact jump_of_window h5n_lt hpk_le
          · apply jump_of_dvd_two_mul_add_one
            · calc 8 ≤ 9 := by omega
                _ = 3 ^ 2 := rfl
                _ ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge3 2
                _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi2
            · exact dvd_trans (Nat.pow_dvd_pow p hie) hdvd)
      rw [hS_card] at ha
      exact dvd_mul_of_dvd_right ha 7
    · by_cases hp7 : p = 7
      · subst hp7
        let S : Finset ℕ := Finset.Icc 2 e
        have hS_card : S.card = e - 1 := by dsimp [S]; rw [Nat.card_Icc]; omega
        have ha := pow_card_dvd_a (by decide : Nat.Prime 7) S
          (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_Icc] at hi
            apply jump_of_dvd_two_mul_add_one
            · calc 8 ≤ 49 := by omega
                _ = 7 ^ 2 := rfl
                _ ≤ 7 ^ i := Nat.pow_le_pow_right (by omega) hi.1
            · exact dvd_trans (Nat.pow_dvd_pow 7 hi.2) hdvd)
        rw [hS_card] at ha
        rcases ha with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hexp : 7 ^ e = 7 * 7 ^ (e - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ]
          ring
        rw [hc, hexp]
        ring
      · have _hp_ne3 : p ≠ 3 := fun h => hp35 (Or.inl h)
        have _hp_ne5 : p ≠ 5 := fun h => hp35 (Or.inr h)
        have hp11 : 11 ≤ p := by
          have := hp.two_le
          have _hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          have _hp6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
          have _hp8 : p ≠ 8 := fun h => by subst h; exact absurd hp (by decide)
          have _hp9 : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
          have _hp10 : p ≠ 10 := fun h => by subst h; exact absurd hp (by decide)
          omega
        let S : Finset ℕ := Finset.Icc 1 e
        have hS_card : S.card = e := by dsimp [S]; rw [Nat.card_Icc]; omega
        have ha := pow_card_dvd_a hp S
          (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_Icc] at hi
            apply jump_of_dvd_two_mul_add_one
            · calc 8 ≤ 11 := by omega
                _ ≤ p ^ 1 := by simpa using hp11
                _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
            · exact dvd_trans (Nat.pow_dvd_pow p hi.2) hdvd)
        rw [hS_card] at ha
        exact dvd_mul_of_dvd_right ha 7

private lemma nat_three_mul_add_one_dvd_a (n : ℕ) :
    (3 * n + 1) ∣ a n := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · exact one_dvd _
  · apply dvd_of_forall_exact_prime_pow (by omega : 3 * n + 1 ≠ 0)
    intro p e hp he1 hdvd _
    have _hp_ne_3 : p ≠ 3 := by
      intro h3; subst h3
      have _h3d : 3 ∣ 3 * n + 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 he1) hdvd
      omega
    by_cases hp2 : p = 2
    · subst hp2
      let m₀ := Nat.log 2 (5 * n)
      let k₁ := m₀ + 1
      let k₂ := m₀ + 2
      have h5n_lt1 : 5 * n < 2 ^ k₁ := Nat.lt_pow_succ_log_self (by omega) (5 * n)
      have hlog : 2 ^ m₀ ≤ 5 * n := Nat.pow_log_le_self 2 (by omega)
      have hk1_le : 2 ^ k₁ ≤ 30 * n := by
        calc 2 ^ k₁ = 2 ^ m₀ * 2 := pow_succ 2 m₀
          _ ≤ (5 * n) * 2 := Nat.mul_le_mul_right 2 hlog
          _ ≤ 30 * n := by omega
      have h5n_lt2 : 5 * n < 2 ^ k₂ := by
        calc 5 * n < 2 ^ k₁ := h5n_lt1
          _ < 2 ^ k₁ * 2 := by have := pow_pos (by omega : 0 < 2) k₁; omega
          _ = 2 ^ k₂ := (pow_succ 2 k₁).symm
      have hk2_le : 2 ^ k₂ ≤ 30 * n := by
        calc 2 ^ k₂ = 2 ^ k₁ * 2 := pow_succ 2 k₁
          _ = 2 ^ m₀ * 4 := by rw [pow_succ 2 m₀]; ring
          _ ≤ (5 * n) * 4 := Nat.mul_le_mul_right 4 hlog
          _ ≤ 30 * n := by omega
      have _he_lt_k1 : e < k₁ := by
        have _h2e_le : 2 ^ e ≤ 3 * n + 1 := Nat.le_of_dvd (by omega) hdvd
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega : 2 ^ e < 2 ^ k₁)
      rcases (by omega : e = 1 ∨ e = 2 ∨ 3 ≤ e) with rfl | rfl | _he3
      · have hcard : ({k₁} : Finset ℕ).card = 1 := rfl
        have ha := pow_card_dvd_a Nat.prime_two {k₁}
          (by intro i hi; simp at hi; omega)
          (by intro i hi; simp at hi; subst hi; exact jump_of_window h5n_lt1 hk1_le)
        rwa [hcard] at ha
      · let S : Finset ℕ := insert k₁ {2}
        have hk1_not : k₁ ∉ ({2} : Finset ℕ) := by simp; omega
        have hS_card : S.card = 2 := by
          dsimp [S]; rw [Finset.card_insert_of_notMem hk1_not]; rfl
        have ha := pow_card_dvd_a Nat.prime_two S
          (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · exact jump_of_window h5n_lt1 hk1_le
            · exact jump_of_dvd_three_mul_add_one (Or.inr (Or.inl rfl)) hdvd)
        rwa [hS_card] at ha
      · let S : Finset ℕ := insert k₂ (insert k₁ (insert 2 (Finset.Icc 4 e)))
        have hk2_not : k₂ ∉ insert k₁ (insert 2 (Finset.Icc 4 e)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hk1_not : k₁ ∉ insert 2 (Finset.Icc 4 e) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have h2_not : 2 ∉ Finset.Icc 4 e := by simp only [Finset.mem_Icc]; omega
        have hS_card : S.card = e := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem hk2_not,
              Finset.card_insert_of_notMem hk1_not,
              Finset.card_insert_of_notMem h2_not, Nat.card_Icc]
          omega
        have ha := pow_card_dvd_a Nat.prime_two S
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            rcases hi with rfl | rfl | rfl | ⟨hi4, hie⟩
            · exact jump_of_window h5n_lt2 hk2_le
            · exact jump_of_window h5n_lt1 hk1_le
            · exact jump_of_dvd_three_mul_add_one (Or.inr (Or.inl rfl))
                (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ e)) hdvd)
            · apply jump_of_dvd_three_mul_add_one
              · left
                calc 10 ≤ 16 := by omega
                  _ = 2 ^ 4 := rfl
                  _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi4
              · exact dvd_trans (Nat.pow_dvd_pow 2 hie) hdvd)
        rwa [hS_card] at ha
    · by_cases hp5 : p = 5
      · subst hp5
        let k := Nat.log 5 (5 * n) + 1
        have h5n_lt : 5 * n < 5 ^ k := Nat.lt_pow_succ_log_self (by omega) (5 * n)
        have h5k_le : 5 ^ k ≤ 30 * n := by
          have hlog : 5 ^ Nat.log 5 (5 * n) ≤ 5 * n := Nat.pow_log_le_self 5 (by omega)
          calc 5 ^ k = 5 ^ Nat.log 5 (5 * n) * 5 := pow_succ 5 _
            _ ≤ (5 * n) * 5 := Nat.mul_le_mul_right 5 hlog
            _ ≤ 30 * n := by omega
        have _he_lt_k : e < k := by
          have _h5e_le : 5 ^ e ≤ 3 * n + 1 := Nat.le_of_dvd (by omega) hdvd
          exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 5)).mp (by omega : 5 ^ e < 5 ^ k)
        let S : Finset ℕ := insert k (Finset.Icc 2 e)
        have hk_not : k ∉ Finset.Icc 2 e := by simp only [Finset.mem_Icc]; omega
        have hS_card : S.card = e := by
          dsimp [S]; rw [Finset.card_insert_of_notMem hk_not, Nat.card_Icc]; omega
        have ha := pow_card_dvd_a (by decide : Nat.Prime 5) S
          (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            rcases hi with rfl | ⟨hi2, hie⟩
            · exact jump_of_window h5n_lt h5k_le
            · apply jump_of_dvd_three_mul_add_one
              · left
                calc 10 ≤ 25 := by omega
                  _ = 5 ^ 2 := rfl
                  _ ≤ 5 ^ i := Nat.pow_le_pow_right (by omega) hi2
              · exact dvd_trans (Nat.pow_dvd_pow 5 hie) hdvd)
        rwa [hS_card] at ha
      · have hp7 : 7 ≤ p := by
          have := hp.two_le
          have _hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          have _hp6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
          omega
        let S : Finset ℕ := Finset.Icc 1 e
        have hS_card : S.card = e := by dsimp [S]; rw [Nat.card_Icc]; omega
        have ha := pow_card_dvd_a hp S
          (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_Icc] at hi
            apply jump_of_dvd_three_mul_add_one
            · by_cases hpi7 : p ^ i = 7
              · exact Or.inr (Or.inr hpi7)
              · left
                by_cases hp_eq7 : p = 7
                · subst hp_eq7
                  have hi2 : 2 ≤ i := by
                    by_contra _hlt2
                    have hi1 : i = 1 := by omega
                    rw [hi1] at hpi7; omega
                  calc 10 ≤ 49 := by omega
                    _ = 7 ^ 2 := rfl
                    _ ≤ 7 ^ i := Nat.pow_le_pow_right (by omega) hi2
                · have hp11 : 11 ≤ p := by
                    have _hp8 : p ≠ 8 := fun h => by subst h; exact absurd hp (by decide)
                    have _hp9 : p ≠ 9 := fun h => by subst h; exact absurd hp (by decide)
                    have _hp10 : p ≠ 10 := fun h => by subst h; exact absurd hp (by decide)
                    omega
                  calc 10 ≤ 11 := by omega
                    _ ≤ p ^ 1 := by simpa using hp11
                    _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
            · exact dvd_trans (Nat.pow_dvd_pow p hi.2) hdvd)
        rwa [hS_card] at ha

private lemma nat_five_mul_add_one_dvd_a (n : ℕ) :
    (5 * n + 1) ∣ a n := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · exact one_dvd _
  · apply dvd_of_forall_exact_prime_pow (by omega : 5 * n + 1 ≠ 0)
    intro p e hp he1 hdvd _
    have _hp_ne_5 : p ≠ 5 := by
      intro h5; subst h5
      have _h5d : 5 ∣ 5 * n + 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 5 he1) hdvd
      omega
    by_cases hp2 : p = 2
    · subst hp2
      have _h2e_le_5n1 : 2 ^ e ≤ 5 * n + 1 := Nat.le_of_dvd (by omega) hdvd
      have hex_pair : ∃ k₁ k₂ : ℕ, e < k₁ ∧ k₁ < k₂ ∧
          5 * n < 2 ^ k₁ ∧ 2 ^ k₁ ≤ 30 * n ∧
          5 * n < 2 ^ k₂ ∧ 2 ^ k₂ ≤ 30 * n := by
        rcases (by omega : 2 ^ e ≤ 5 * n ∨ 2 ^ e = 5 * n + 1) with _hle5n | heq5n1
        · let m₀ := Nat.log 2 (5 * n)
          let k₁ := m₀ + 1
          let k₂ := m₀ + 2
          have hlt1 : 5 * n < 2 ^ k₁ := Nat.lt_pow_succ_log_self (by omega) (5 * n)
          have hlog : 2 ^ m₀ ≤ 5 * n := Nat.pow_log_le_self 2 (by omega)
          have hle1 : 2 ^ k₁ ≤ 30 * n := by
            calc 2 ^ k₁ = 2 ^ m₀ * 2 := pow_succ 2 m₀
              _ ≤ (5 * n) * 2 := Nat.mul_le_mul_right 2 hlog
              _ ≤ 30 * n := by omega
          have hlt2 : 5 * n < 2 ^ k₂ := by
            calc 5 * n < 2 ^ k₁ := hlt1
              _ < 2 ^ k₁ * 2 := by have := pow_pos (by omega : 0 < 2) k₁; omega
              _ = 2 ^ k₂ := (pow_succ 2 k₁).symm
          have hle2 : 2 ^ k₂ ≤ 30 * n := by
            calc 2 ^ k₂ = 2 ^ m₀ * 4 := by dsimp [k₂]; rw [pow_succ, pow_succ]; ring
              _ ≤ (5 * n) * 4 := Nat.mul_le_mul_right 4 hlog
              _ ≤ 30 * n := by omega
          have he_lt : e < k₁ :=
            (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega : 2 ^ e < 2 ^ k₁)
          exact ⟨k₁, k₂, he_lt, by omega, hlt1, hle1, hlt2, hle2⟩
        · refine ⟨e + 1, e + 2, by omega, by omega, ?_, ?_, ?_, ?_⟩
          · rw [pow_succ, heq5n1]; omega
          · rw [pow_succ, heq5n1]; omega
          · rw [show e + 2 = e + 1 + 1 by omega, pow_succ, pow_succ, heq5n1]; omega
          · rw [show e + 2 = e + 1 + 1 by omega, pow_succ, pow_succ, heq5n1]; omega
      obtain ⟨k₁, k₂, _he_lt1, _hk1_lt2, h5n_lt1, hk1_le, h5n_lt2, hk2_le⟩ := hex_pair
      rcases (by omega : e = 1 ∨ 2 ≤ e) with rfl | _he2
      · have hcard : ({k₁} : Finset ℕ).card = 1 := rfl
        have ha := pow_card_dvd_a Nat.prime_two {k₁}
          (by intro i hi; simp at hi; omega)
          (by intro i hi; simp at hi; subst hi; exact jump_of_window h5n_lt1 hk1_le)
        rwa [hcard] at ha
      · let S : Finset ℕ := insert k₂ (insert k₁ (Finset.Icc 3 e))
        have hk2_not : k₂ ∉ insert k₁ (Finset.Icc 3 e) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hk1_not : k₁ ∉ Finset.Icc 3 e := by simp only [Finset.mem_Icc]; omega
        have hS_card : S.card = e := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem hk2_not,
              Finset.card_insert_of_notMem hk1_not, Nat.card_Icc]
          omega
        have ha := pow_card_dvd_a Nat.prime_two S
          (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            rcases hi with rfl | rfl | ⟨hi3, hie⟩
            · exact jump_of_window h5n_lt2 hk2_le
            · exact jump_of_window h5n_lt1 hk1_le
            · apply jump_of_dvd_five_mul_add_one
              · calc 6 ≤ 8 := by omega
                  _ = 2 ^ 3 := rfl
                  _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi3
              · exact dvd_trans (Nat.pow_dvd_pow 2 hie) hdvd)
        rwa [hS_card] at ha
    · by_cases hp3 : p = 3
      · subst hp3
        have _h3e_le_5n1 : 3 ^ e ≤ 5 * n + 1 := Nat.le_of_dvd (by omega) hdvd
        have hex_k : ∃ k : ℕ, e < k ∧ 5 * n < 3 ^ k ∧ 3 ^ k ≤ 30 * n := by
          rcases (by omega : 3 ^ e ≤ 5 * n ∨ 3 ^ e = 5 * n + 1) with _hle5n | heq5n1
          · let k := Nat.log 3 (5 * n) + 1
            have hlt : 5 * n < 3 ^ k := Nat.lt_pow_succ_log_self (by omega) (5 * n)
            have hlog : 3 ^ Nat.log 3 (5 * n) ≤ 5 * n := Nat.pow_log_le_self 3 (by omega)
            have hle : 3 ^ k ≤ 30 * n := by
              calc 3 ^ k = 3 ^ Nat.log 3 (5 * n) * 3 := pow_succ 3 _
                _ ≤ (5 * n) * 3 := Nat.mul_le_mul_right 3 hlog
                _ ≤ 30 * n := by omega
            have he_lt : e < k :=
              (Nat.pow_lt_pow_iff_right (by omega : 1 < 3)).mp (by omega : 3 ^ e < 3 ^ k)
            exact ⟨k, he_lt, hlt, hle⟩
          · refine ⟨e + 1, by omega, ?_, ?_⟩
            · rw [pow_succ, heq5n1]; omega
            · rw [pow_succ, heq5n1]; omega
        obtain ⟨k, _he_lt, h5n_lt, hk_le⟩ := hex_k
        let S : Finset ℕ := insert k (Finset.Icc 2 e)
        have hk_not : k ∉ Finset.Icc 2 e := by simp only [Finset.mem_Icc]; omega
        have hS_card : S.card = e := by
          dsimp [S]; rw [Finset.card_insert_of_notMem hk_not, Nat.card_Icc]; omega
        have ha := pow_card_dvd_a Nat.prime_three S
          (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            rcases hi with rfl | ⟨hi2, hie⟩
            · exact jump_of_window h5n_lt hk_le
            · apply jump_of_dvd_five_mul_add_one
              · calc 6 ≤ 9 := by omega
                  _ = 3 ^ 2 := rfl
                  _ ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) hi2
              · exact dvd_trans (Nat.pow_dvd_pow 3 hie) hdvd)
        rwa [hS_card] at ha
      · have hp7 : 7 ≤ p := by
          have := hp.two_le
          have _hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          have _hp6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
          omega
        let S : Finset ℕ := Finset.Icc 1 e
        have hS_card : S.card = e := by dsimp [S]; rw [Nat.card_Icc]; omega
        have ha := pow_card_dvd_a hp S
          (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_Icc] at hi
            apply jump_of_dvd_five_mul_add_one
            · calc 6 ≤ 7 := by omega
                _ ≤ p ^ 1 := by simpa using hp7
                _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
            · exact dvd_trans (Nat.pow_dvd_pow p hi.2) hdvd)
        rwa [hS_card] at ha

/-! ### Helpers for `general_divisibility` -/

private lemma sum_ite_le_of_subsingleton {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] {d : ℕ}
    (huniq : ∀ x ∈ S, ∀ y ∈ S, P x → P y → x = y)
    (hjump : ∀ x ∈ S, P x → 1 ≤ d) :
    (∑ x ∈ S, if P x then 1 else 0) ≤ d := by
  by_cases hex : ∃ x ∈ S, P x
  · rcases hex with ⟨x₀, hx₀S, hx₀P⟩
    have hsum : (∑ x ∈ S, if P x then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single x₀]
      · simp only [hx₀P, ↓reduceIte]
      · intro x hxS hne
        have hnx : ¬ P x := fun hxP => hne (huniq x hxS x₀ hx₀S hxP hx₀P)
        simp only [hnx, ↓reduceIte]
      · intro hnot; exact absurd hx₀S hnot
    rw [hsum]
    exact hjump x₀ hx₀S hx₀P
  · simp only [not_exists, not_and] at hex
    have hsum : (∑ x ∈ S, if P x then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hxS => ?_
      have hnx : ¬ P x := hex x hxS
      simp only [hnx, ↓reduceIte]
    rw [hsum]
    exact Nat.zero_le d

private lemma small_prime_powers_le_vp_const {p M L b : ℕ} (hp : p.Prime)
    (c : ℕ → ℕ) (hc : ∀ s, c s ≤ L) :
    (∑ s ∈ (Finset.Ico 1 b).filter (fun s => p ^ s ≤ M), c s) ≤
      vp p (M.factorial ^ (L * M)) := by
  by_cases hpM : p ≤ M
  · have hsub : (Finset.Ico 1 b).filter (fun s => p ^ s ≤ M) ⊆ Finset.Ico 1 (M + 1) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
      have _hslt : s < p ^ s := lt_prime_pow_self hp s
      omega
    have hsum1 : (∑ s ∈ (Finset.Ico 1 b).filter (fun s => p ^ s ≤ M), c s) ≤
        ∑ s ∈ Finset.Ico 1 (M + 1), c s :=
      sum_le_sum_subset_nat c hsub
    have hsum2 : (∑ s ∈ Finset.Ico 1 (M + 1), c s) ≤ L * M := by
      calc (∑ s ∈ Finset.Ico 1 (M + 1), c s)
          ≤ ∑ _s ∈ Finset.Ico 1 (M + 1), L := sum_le_sum_nat _ _ _ fun s _ => hc s
        _ = L * M := sum_const_Ico M L
    have hdvd_fac : p ∣ M.factorial := Nat.dvd_factorial hp.pos hpM
    have hvp1 : 1 ≤ vp p M.factorial :=
      (pow_dvd_iff_le_vp hp (Nat.factorial_pos M) 1).mp (by simpa using hdvd_fac)
    rw [vp_pow hp (Nat.factorial_pos M)]
    calc (∑ s ∈ (Finset.Ico 1 b).filter (fun s => p ^ s ≤ M), c s)
        ≤ L * M := le_trans hsum1 hsum2
      _ = (L * M) * 1 := (Nat.mul_one _).symm
      _ ≤ (L * M) * vp p M.factorial := Nat.mul_le_mul_left (L * M) hvp1
  · have hemp : (Finset.Ico 1 b).filter (fun s => p ^ s ≤ M) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs _hle
      have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have _hpow : p ≤ p ^ s := by
        simpa using Nat.pow_le_pow_right hp.pos hs1
      omega
    rw [hemp, Finset.sum_empty]
    exact Nat.zero_le _

private lemma natCast_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∏ i ∈ s, f i : ℕ) : ℤ) = ∏ i ∈ s, (f i : ℤ) := by
  classical
  refine Finset.induction_on s (by simp) fun i t hit ih => ?_
  rw [Finset.prod_insert hit, Finset.prod_insert hit, Int.natCast_mul, ih]

private lemma divisorProduct_ne_zero (m r : ℕ) : divisorProduct m r ≠ 0 := by
  classical
  unfold divisorProduct
  have hmem_ne : ∀ i ∈ coprimeIndices r, (30 * (m : ℤ) - (i : ℤ)) ≠ 0 := by
    intro i hi _hzero
    have hg : Nat.gcd i 30 = 1 := (Finset.mem_filter.mp hi).2.2
    have _hi_eq : i = 30 * m := by omega
    rcases coprime_thirty_mods hg with ⟨_hi2, _, _⟩
    omega
  revert hmem_ne
  refine Finset.induction_on (coprimeIndices r) (by simp) fun i t hit ih h => ?_
  rw [Finset.prod_insert hit]
  exact mul_ne_zero (h i (Finset.mem_insert_self i t))
    (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma dvd_prod_of_mem_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) {x : ι} (hx : x ∈ s) :
    f x ∣ ∏ i ∈ s, f i := by
  classical
  revert hx
  refine Finset.induction_on s (by simp) fun i t hit ih hx => ?_
  rw [Finset.prod_insert hit]
  rcases Finset.mem_insert.mp hx with rfl | hxt
  · exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right (ih hxt) _

private lemma sum_comm_nat {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℕ) :
    (∑ x ∈ s, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  classical
  refine Finset.induction_on s (by simp) fun i u hiu ih => ?_
  rw [Finset.sum_insert hiu, ih, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_insert hiu]

end Helpers

/-- `(30n - 1)` divides `a(n)` for every natural number `n`. -/
theorem thirty_mul_sub_one_dvd_a (n : ℕ) : (30 * (n : ℤ) - 1) ∣ (a n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨-(a 0 : ℤ), ?_⟩
    ring
  · have hcast : (30 * (n : ℤ) - 1) = ((30 * n - 1 : ℕ) : ℤ) := by omega
    rw [hcast]
    exact Int.ofNat_dvd.mpr (nat_thirty_mul_sub_one_dvd_a hn)

/-- `(2n + 1)` divides `7 * a(n)` for every natural number `n`. -/
theorem seven_mul_a_dvd_two_mul_add_one (n : ℕ) :
    (2 * (n : ℤ) + 1) ∣ 7 * (a n : ℤ) := by
  have hlhs : (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  have hrhs : (7 * (a n : ℤ)) = ((7 * a n : ℕ) : ℤ) := by push_cast; ring
  rw [hlhs, hrhs]
  exact Int.ofNat_dvd.mpr (nat_two_mul_add_one_dvd_seven_mul_a n)

/-- `(3n + 1)` divides `a(n)` for every natural number `n`. -/
theorem a_dvd_three_mul_add_one (n : ℕ) :
    (3 * (n : ℤ) + 1) ∣ (a n : ℤ) := by
  have hlhs : (3 * (n : ℤ) + 1) = ((3 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hlhs]
  exact Int.ofNat_dvd.mpr (nat_three_mul_add_one_dvd_a n)

/-- `(5n + 1)` divides `a(n)` for every natural number `n`. -/
theorem a_dvd_five_mul_add_one (n : ℕ) :
    (5 * (n : ℤ) + 1) ∣ (a n : ℤ) := by
  have hlhs : (5 * (n : ℤ) + 1) = ((5 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hlhs]
  exact Int.ofNat_dvd.mpr (nat_five_mul_add_one_dvd_a n)

/-- `(2n + 1)(3n + 1)(5n + 1)` divides `42 * a(n)` for every natural number `n`. -/
theorem forty_two_mul_a_dvd_product (n : ℕ) :
    ((2 * (n : ℤ) + 1) * (3 * (n : ℤ) + 1) * (5 * (n : ℤ) + 1)) ∣
      42 * (a n : ℤ) := by
  have hlhs :
      ((2 * (n : ℤ) + 1) * (3 * (n : ℤ) + 1) * (5 * (n : ℤ) + 1)) =
      (((2 * n + 1) * (3 * n + 1) * (5 * n + 1) : ℕ) : ℤ) := by push_cast; ring
  have hrhs : (42 * (a n : ℤ)) = ((42 * a n : ℕ) : ℤ) := by push_cast; ring
  rw [hlhs, hrhs]
  apply Int.ofNat_dvd.mpr
  rcases a_pos_and_vp_eq n with ⟨ha_pos, _⟩
  set A := 2 * n + 1
  set B := 3 * n + 1
  set C := 5 * n + 1
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  have hC_pos : 0 < C := by omega
  have hAB_pos : 0 < A * B := Nat.mul_pos hA_pos hB_pos
  have hABC_pos : 0 < A * B * C := Nat.mul_pos hAB_pos hC_pos
  have h42a_pos : 0 < 42 * a n := Nat.mul_pos (by omega) ha_pos
  have hdvdA : A ∣ 7 * a n := nat_two_mul_add_one_dvd_seven_mul_a n
  have hdvdB : B ∣ a n := nat_three_mul_add_one_dvd_a n
  have hdvdC : C ∣ a n := nat_five_mul_add_one_dvd_a n
  refine dvd_of_forall_vp_le _ _ hABC_pos h42a_pos fun p hp => ?_
  have _hvpA : vp p A ≤ vp p (7 * a n) :=
    (pow_dvd_iff_le_vp hp (Nat.mul_pos (by omega) ha_pos) (vp p A)).mp
      (dvd_trans (pow_vp_spec hp A hA_pos).1 hdvdA)
  have _hvpB : vp p B ≤ vp p (a n) :=
    (pow_dvd_iff_le_vp hp ha_pos (vp p B)).mp
      (dvd_trans (pow_vp_spec hp B hB_pos).1 hdvdB)
  have _hvpC : vp p C ≤ vp p (a n) :=
    (pow_dvd_iff_le_vp hp ha_pos (vp p C)).mp
      (dvd_trans (pow_vp_spec hp C hC_pos).1 hdvdC)
  rw [vp_mul hp hAB_pos hC_pos, vp_mul hp hA_pos hB_pos, vp_mul hp (by omega) ha_pos]
  rw [vp_mul hp (by omega) ha_pos] at _hvpA
  have hAB_disj : vp p A = 0 ∨ vp p B = 0 := by
    rcases Nat.eq_zero_or_pos (vp p A) with hA0 | hA_vp
    · exact Or.inl hA0
    · rcases Nat.eq_zero_or_pos (vp p B) with hB0 | hB_vp
      · exact Or.inr hB0
      · exfalso
        have hpA : p ∣ A := by
          simpa using (pow_dvd_iff_le_vp hp hA_pos 1).mpr hA_vp
        have hpB : p ∣ B := by
          simpa using (pow_dvd_iff_le_vp hp hB_pos 1).mpr hB_vp
        rcases hpA with ⟨u, hu⟩
        rcases hpB with ⟨v, hv⟩
        have _h1 : 3 * A - 2 * B = 1 := by omega
        have hdiv1 : p ∣ 1 := ⟨3 * u - 2 * v, by
          have hsub : p * (3 * u - 2 * v) = p * (3 * u) - p * (2 * v) :=
            Nat.mul_sub_left_distrib _ _ _
          have h3u : p * (3 * u) = 3 * A := by rw [hu]; ring
          have h2v : p * (2 * v) = 2 * B := by rw [hv]; ring
          omega⟩
        have := Nat.le_of_dvd (by omega) hdiv1
        have := hp.two_le
        omega
  by_cases hp2 : p = 2
  · subst hp2
    have hvpA0 : vp 2 A = 0 := by
      rw [vp_of_pos Nat.prime_two hA_pos]
      have hnd : ¬ 2 ∣ A := by dsimp [A]; omega
      simp only [hnd, ↓reduceIte]
    have h42_2 : vp 2 42 = 1 := by
      rw [vp_of_pos Nat.prime_two (by omega)]
      have hd1 : 2 ∣ 42 := by omega
      simp only [hd1, ↓reduceIte, show 42 / 2 = 21 by rfl]
      rw [vp_of_pos Nat.prime_two (by omega)]
      have hd2 : ¬ 2 ∣ 21 := by omega
      simp only [hd2, ↓reduceIte]
    have hBC_2 : vp 2 B ≤ 1 ∨ vp 2 C ≤ 1 := by
      rcases (by omega : vp 2 B ≤ 1 ∨ vp 2 C ≤ 1 ∨ (2 ≤ vp 2 B ∧ 2 ≤ vp 2 C)) with
        h | h | ⟨hB2, hC2⟩
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have h4B : 4 ∣ B :=
          (pow_dvd_iff_le_vp Nat.prime_two hB_pos 2).mpr hB2
        have h4C : 4 ∣ C :=
          (pow_dvd_iff_le_vp Nat.prime_two hC_pos 2).mpr hC2
        dsimp [B, C] at h4B h4C
        omega
    rw [hvpA0, h42_2]
    rcases hBC_2 with _hB1 | _hC1 <;> omega
  · by_cases hp3 : p = 3
    · subst hp3
      have hvpB0 : vp 3 B = 0 := by
        rw [vp_of_pos Nat.prime_three hB_pos]
        have hnd : ¬ 3 ∣ B := by dsimp [B]; omega
        simp only [hnd, ↓reduceIte]
      have h42_3 : vp 3 42 = 1 := by
        rw [vp_of_pos Nat.prime_three (by omega)]
        have hd1 : 3 ∣ 42 := by omega
        simp only [hd1, ↓reduceIte, show 42 / 3 = 14 by rfl]
        rw [vp_of_pos Nat.prime_three (by omega)]
        have hd2 : ¬ 3 ∣ 14 := by omega
        simp only [hd2, ↓reduceIte]
      have h7_3 : vp 3 7 = 0 := by
        rw [vp_of_pos Nat.prime_three (by omega)]
        have hd3 : ¬ 3 ∣ 7 := by omega
        simp only [hd3, ↓reduceIte]
      rw [h7_3] at _hvpA
      have hAC_3 : vp 3 A ≤ 1 ∨ vp 3 C ≤ 1 := by
        rcases (by omega : vp 3 A ≤ 1 ∨ vp 3 C ≤ 1 ∨ (2 ≤ vp 3 A ∧ 2 ≤ vp 3 C)) with
          h | h | ⟨hA2, hC2⟩
        · exact Or.inl h
        · exact Or.inr h
        · exfalso
          have h9A : 9 ∣ A :=
            (pow_dvd_iff_le_vp Nat.prime_three hA_pos 2).mpr hA2
          have h9C : 9 ∣ C :=
            (pow_dvd_iff_le_vp Nat.prime_three hC_pos 2).mpr hC2
          dsimp [A, C] at h9A h9C
          omega
      rw [hvpB0, h42_3]
      rcases hAC_3 with _hA1 | _hC1 <;> omega
    · have hAC_disj : vp p A = 0 ∨ vp p C = 0 := by
        rcases Nat.eq_zero_or_pos (vp p A) with hA0 | hA_vp
        · exact Or.inl hA0
        · rcases Nat.eq_zero_or_pos (vp p C) with hC0 | hC_vp
          · exact Or.inr hC0
          · exfalso
            have hpA : p ∣ A := by
              simpa using (pow_dvd_iff_le_vp hp hA_pos 1).mpr hA_vp
            have hpC : p ∣ C := by
              simpa using (pow_dvd_iff_le_vp hp hC_pos 1).mpr hC_vp
            rcases hpA with ⟨u, hu⟩
            rcases hpC with ⟨v, hv⟩
            have _h3 : 5 * A - 2 * C = 3 := by omega
            have hp3_dvd : p ∣ 3 := ⟨5 * u - 2 * v, by
              have hsub : p * (5 * u - 2 * v) = p * (5 * u) - p * (2 * v) :=
                Nat.mul_sub_left_distrib _ _ _
              have h5u : p * (5 * u) = 5 * A := by rw [hu]; ring
              have h2v : p * (2 * v) = 2 * C := by rw [hv]; ring
              omega⟩
            exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3_dvd)
      have hBC_disj : vp p B = 0 ∨ vp p C = 0 := by
        rcases Nat.eq_zero_or_pos (vp p B) with hB0 | hB_vp
        · exact Or.inl hB0
        · rcases Nat.eq_zero_or_pos (vp p C) with hC0 | hC_vp
          · exact Or.inr hC0
          · exfalso
            have hpB : p ∣ B := by
              simpa using (pow_dvd_iff_le_vp hp hB_pos 1).mpr hB_vp
            have hpC : p ∣ C := by
              simpa using (pow_dvd_iff_le_vp hp hC_pos 1).mpr hC_vp
            rcases hpB with ⟨u, hu⟩
            rcases hpC with ⟨v, hv⟩
            have _h2 : 5 * B - 3 * C = 2 := by omega
            have hp2_dvd : p ∣ 2 := ⟨5 * u - 3 * v, by
              have hsub : p * (5 * u - 3 * v) = p * (5 * u) - p * (3 * v) :=
                Nat.mul_sub_left_distrib _ _ _
              have h5u : p * (5 * u) = 5 * B := by rw [hu]; ring
              have h3v : p * (3 * v) = 3 * C := by rw [hv]; ring
              omega⟩
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2_dvd)
      have _h7_le_42 : vp p 7 ≤ vp p 42 := by
        have h42_eq : (42 : ℕ) = 6 * 7 := rfl
        rw [h42_eq, vp_mul hp (by omega) (by omega)]
        omega
      rcases hAB_disj with _hA0 | _hB0
      · rcases hBC_disj with _hB0 | _hC0 <;> omega
      · rcases hAC_disj with _hA0 | _hC0 <;> omega

/-- General bounded divisibility of `a(n)` by `divisorProduct n r`. -/
theorem general_divisibility (r : ℕ) (hr : 1 ≤ r) :
    ∃ D : ℤ, 0 < D ∧ ∀ n : ℕ, (divisorProduct n r) ∣ (D * (a n : ℤ)) := by
  classical
  let D₁ : ℕ := r.factorial ^ (r * r)
  let D₂ : ℕ := ∏ m ∈ Finset.range (r + 1), (divisorProduct m r).natAbs
  let D_nat : ℕ := D₁ * D₂
  have hD₁_pos : 0 < D₁ := pow_pos (Nat.factorial_pos r) (r * r)
  have hD₂_pos : 0 < D₂ :=
    prod_pos_nat _ _ fun m _ => Int.natAbs_pos.mpr (divisorProduct_ne_zero m r)
  have hD_pos : 0 < D_nat := Nat.mul_pos hD₁_pos hD₂_pos
  refine ⟨(D_nat : ℤ), Int.natCast_pos.mpr hD_pos, fun n => ?_⟩
  by_cases hsmall_n : n < r + 1
  · have hdvd_D₂ : (divisorProduct n r).natAbs ∣ D₂ :=
      dvd_prod_of_mem_nat _ _ (Finset.mem_range.mpr hsmall_n)
    have hdvd_Dnat : (divisorProduct n r).natAbs ∣ D_nat :=
      dvd_mul_of_dvd_right hdvd_D₂ D₁
    have hdvd_int : ((divisorProduct n r).natAbs : ℤ) ∣ (D_nat : ℤ) :=
      Int.ofNat_dvd.mpr hdvd_Dnat
    have hself_dvd : divisorProduct n r ∣ ((divisorProduct n r).natAbs : ℤ) := by
      rcases Int.natAbs_eq (divisorProduct n r) with _h | _h
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
    exact dvd_mul_of_dvd_left (dvd_trans hself_dvd hdvd_int) (a n : ℤ)
  · have _hn_ge : r + 1 ≤ n := by omega
    let S_idx := coprimeIndices r
    set P_nat : ℕ := ∏ i ∈ S_idx, (30 * n - i)
    have hP_cast : divisorProduct n r = (P_nat : ℤ) := by
      unfold divisorProduct P_nat
      rw [natCast_prod_finset]
      refine Finset.prod_congr rfl fun i hi => ?_
      have _hi_lt : i < r + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hle : i ≤ 30 * n := by omega
      rw [Nat.cast_sub hle]
      push_cast
      ring
    suffices hdvd_nat : P_nat ∣ D₁ * a n by
      have hdvd_full : P_nat ∣ D_nat * a n := by
        rcases hdvd_nat with ⟨u, hu⟩
        refine ⟨u * D₂, ?_⟩
        calc D_nat * a n = (D₁ * a n) * D₂ := by dsimp [D_nat]; ring
          _ = (P_nat * u) * D₂ := by rw [hu]
          _ = P_nat * (u * D₂) := by ring
      rw [hP_cast, ← Int.natCast_mul]
      exact Int.ofNat_dvd.mpr hdvd_full
    rcases a_pos_and_vp_eq n with ⟨ha_pos, ha_vp⟩
    have hP_pos : 0 < P_nat := by
      refine prod_pos_nat _ _ fun i hi => ?_
      have _hi_lt : i < r + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      omega
    refine dvd_of_forall_vp_le _ _ hP_pos (Nat.mul_pos hD₁_pos ha_pos) fun p hp => ?_
    set b : ℕ := 30 * n + 1
    have hb_top : 30 * n < p ^ b := lt_prime_pow_succ hp (30 * n)
    rw [vp_mul hp hD₁_pos ha_pos, ha_vp p b hp hb_top,
      vp_prod S_idx (fun i => 30 * n - i) hp
        (fun i hi => by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          omega)]
    have hlhs_sum :
        (∑ i ∈ S_idx, vp p (30 * n - i)) =
        ∑ s ∈ Finset.Ico 1 b,
          (∑ i ∈ S_idx, if p ^ s ∣ 30 * n - i then 1 else 0) := by
      have hterm : ∀ i ∈ S_idx,
          vp p (30 * n - i) =
          ∑ s ∈ Finset.Ico 1 b, (if p ^ s ∣ 30 * n - i then 1 else 0) := by
        intro i hi
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact vp_eq_sum_Ico b hp (by omega) (by omega)
      rw [Finset.sum_congr rfl hterm, sum_comm_nat]
    rw [hlhs_sum]
    set c : ℕ → ℕ := fun s => ∑ i ∈ S_idx, if p ^ s ∣ 30 * n - i then 1 else 0
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 b) (fun s => p ^ s ≤ r) c).symm
    rw [hsplit]
    have hS_card_le : S_idx.card ≤ r := by
      have hsub : S_idx ⊆ Finset.Icc 1 r := by
        intro i hi
        have hmem := Finset.mem_filter.mp hi
        have _hlt := Finset.mem_range.mp hmem.1
        have _h1 := hmem.2.1
        rw [Finset.mem_Icc]
        omega
      calc S_idx.card ≤ (Finset.Icc 1 r).card := Finset.card_le_card hsub
        _ = r := by rw [Nat.card_Icc]; omega
    have hsmall : (∑ s ∈ (Finset.Ico 1 b).filter (fun s => p ^ s ≤ r), c s) ≤ vp p D₁ := by
      refine small_prime_powers_le_vp_const hp c fun s => ?_
      calc c s ≤ ∑ _i ∈ S_idx, (1 : ℕ) := by
            refine sum_le_sum_nat _ _ _ fun i _ => ?_
            by_cases hd : p ^ s ∣ 30 * n - i <;> simp [hd]
        _ = S_idx.card := by simp
        _ ≤ r := hS_card_le
    have hlarge : (∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ r), c s) ≤
        ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) := by
      calc (∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ r), c s)
          ≤ ∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ r), delta n (p ^ s) := by
            refine sum_le_sum_nat _ _ _ fun s hs => ?_
            have _hqr : r < p ^ s := by
              simp only [Finset.mem_filter] at hs; omega
            set q := p ^ s
            refine sum_ite_le_of_subsingleton S_idx
              (fun i => q ∣ 30 * n - i) (d := delta n q) ?_ ?_
            · intro i₀ hi₀ i₁ hi₁ ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩
              have _hi₀' : i₀ < r + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1
              have _hi₁' : i₁ < r + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
              have _hi₀_pos : 1 ≤ i₀ := (Finset.mem_filter.mp hi₀).2.1
              have _hi₁_pos : 1 ≤ i₁ := (Finset.mem_filter.mp hi₁).2.1
              by_contra hne
              rcases (by omega : i₀ < i₁ ∨ i₁ < i₀) with _hlt | _hlt
              · have hdlt : d₁ + 1 ≤ d₀ := by
                  by_contra _hge
                  have := Nat.mul_le_mul_left q (show d₀ ≤ d₁ by omega)
                  omega
                have := Nat.mul_le_mul_left q hdlt
                rw [Nat.mul_add, Nat.mul_one] at this
                omega
              · have hdlt : d₀ + 1 ≤ d₁ := by
                  by_contra _hge
                  have := Nat.mul_le_mul_left q (show d₁ ≤ d₀ by omega)
                  omega
                have := Nat.mul_le_mul_left q hdlt
                rw [Nat.mul_add, Nat.mul_one] at this
                omega
            · intro i hi hdvd_i
              have hmem := Finset.mem_filter.mp hi
              have _hi_lt : i < r + 1 := Finset.mem_range.mp hmem.1
              have hi_pos : 1 ≤ i := hmem.2.1
              have hg : Nat.gcd i 30 = 1 := hmem.2.2
              have _hj := jump_of_dvd_thirty_mul_sub hi_pos (by omega) (by omega) hg hdvd_i
              unfold delta
              omega
        _ ≤ ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) :=
            sum_le_sum_subset_nat _ (Finset.filter_subset _ _)
    have _ : 1 ≤ r := hr
    exact Nat.add_le_add hsmall hlarge


section SupercongruenceHelpers

private lemma int_dvd_add {M x y : ℤ} (hx : M ∣ x) (hy : M ∣ y) : M ∣ x + y := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  exact ⟨u + v, by ring⟩

private lemma int_dvd_sub {M x y : ℤ} (hx : M ∣ x) (hy : M ∣ y) : M ∣ x - y := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  exact ⟨u - v, by ring⟩

private lemma int_dvd_of_dvd_neg {M x : ℤ} (h : M ∣ -x) : M ∣ x := by
  rcases h with ⟨u, hu⟩
  refine ⟨-u, ?_⟩
  calc x = -(-x) := by ring
    _ = -(M * u) := by rw [hu]
    _ = M * (-u) := by ring

private lemma finset_mul_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (c : ℤ) :
    c * (∑ i ∈ s, f i) = ∑ i ∈ s, c * f i := by
  classical
  refine Finset.induction_on s (by simp) fun x t hxt ih => ?_
  rw [Finset.sum_insert hxt, Finset.sum_insert hxt, ← ih]
  ring

private lemma finset_dvd_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) (M : ℤ)
    (h : ∀ i ∈ s, M ∣ f i) : M ∣ ∑ i ∈ s, f i := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ⟨0, by simp⟩) fun x t hxt ih h => ?_
  rw [Finset.sum_insert hxt]
  exact int_dvd_add (h x (Finset.mem_insert_self x t))
    (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma mul_congr_dvd {M x₁ y₁ x₂ y₂ : ℤ} (h1 : M ∣ x₁ - y₁) (h2 : M ∣ x₂ - y₂) :
    M ∣ x₁ * x₂ - y₁ * y₂ := by
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨v, hv⟩
  refine ⟨u * x₂ + y₁ * v, ?_⟩
  calc x₁ * x₂ - y₁ * y₂
      = (x₁ - y₁) * x₂ + y₁ * (x₂ - y₂) := by ring
    _ = M * u * x₂ + y₁ * (M * v) := by rw [hu, hv]
    _ = M * (u * x₂ + y₁ * v) := by ring

private lemma natCast_dvd_iff_dvd_natAbs (d : ℕ) (x : ℤ) :
    (d : ℤ) ∣ x ↔ d ∣ x.natAbs := by
  rcases Int.natAbs_eq x with hx | hx
  · constructor
    · rintro ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      have h1 := congrArg Int.natAbs hk
      rw [hx, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1
    · rintro ⟨k, hk⟩
      exact ⟨(k : ℤ), by rw [hx, hk, Nat.cast_mul]⟩
  · constructor
    · rintro ⟨k, hk⟩
      refine ⟨k.natAbs, ?_⟩
      have h3 : (x.natAbs : ℤ) = (d : ℤ) * (-k) := by
        calc (x.natAbs : ℤ) = -x := by omega
          _ = -((d : ℤ) * k) := by rw [hk]
          _ = (d : ℤ) * (-k) := by ring
      have h4 := congrArg Int.natAbs h3
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at h4
      exact h4
    · rintro ⟨k, hk⟩
      exact ⟨-(k : ℤ), by rw [hx, hk, Nat.cast_mul]; ring⟩

private lemma pow_dvd_of_pow_dvd_mul_nat {p A : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ A) :
    ∀ (m B : ℕ), p ^ m ∣ A * B → p ^ m ∣ B
  | 0, B, _ => one_dvd B
  | m + 1, B, h => by
    have hp_dvd : p ∣ A * B := dvd_trans ⟨p ^ m, by rw [pow_succ']⟩ h
    rcases hp.dvd_mul.mp hp_dvd with hA | ⟨B', rfl⟩
    · exact absurd hA hnd
    · have hm : p ^ m ∣ A * B' := by
        rw [pow_succ', show A * (p * B') = p * (A * B') by ring] at h
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h
      rw [pow_succ']
      exact mul_dvd_mul_left p (pow_dvd_of_pow_dvd_mul_nat hp hnd m B' hm)

private lemma pow_dvd_of_pow_dvd_mul_int {p : ℕ} {a b : ℤ} (hp : p.Prime)
    (hnd : ¬ (p : ℤ) ∣ a) (m : ℕ) (h : (p : ℤ) ^ m ∣ a * b) : (p : ℤ) ^ m ∣ b := by
  have hnd_nat : ¬ p ∣ a.natAbs := fun hd => hnd ((natCast_dvd_iff_dvd_natAbs p a).mpr hd)
  have h_cast : ((p ^ m : ℕ) : ℤ) ∣ a * b := by simpa [Nat.cast_pow] using h
  have h_nat : p ^ m ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]
    exact (natCast_dvd_iff_dvd_natAbs (p ^ m) (a * b)).mp h_cast
  have hb_nat : p ^ m ∣ b.natAbs := pow_dvd_of_pow_dvd_mul_nat hp hnd_nat m b.natAbs h_nat
  have hb_cast : ((p ^ m : ℕ) : ℤ) ∣ b := (natCast_dvd_iff_dvd_natAbs (p ^ m) b).mpr hb_nat
  simpa [Nat.cast_pow] using hb_cast

private lemma prime_not_dvd_prod_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (h : ∀ i ∈ s, ¬ p ∣ f i) : ¬ p ∣ ∏ i ∈ s, f i := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simp [hp.not_dvd_one]) fun x t hxt ih h => ?_
  rw [Finset.prod_insert hxt]
  intro hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact h x (Finset.mem_insert_self x t) h1
  · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) h2

/-- Product of integers in `[1, N]` coprime to `p`. -/
private def uFact (p N : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico 1 (N + 1), if p ∣ j then 1 else j

private lemma uFact_step (p m : ℕ) :
    uFact p (m + 1) = uFact p m * (if p ∣ m + 1 then 1 else m + 1) := by
  unfold uFact
  have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
  rw [hIco, Finset.prod_insert hnot, Nat.mul_comm]

private lemma factorial_eq_pow_mul_uFact {p : ℕ} (hp : 0 < p) (N : ℕ) :
    N.factorial = p ^ (N / p) * (N / p).factorial * uFact p N := by
  induction N with
  | zero => simp [uFact]
  | succ m ih =>
    have hds := div_succ_eq (m := m) hp
    rw [Nat.factorial_succ, ih, hds, uFact_step]
    by_cases hd : p ∣ m + 1
    · rcases hd with ⟨k, hk⟩
      have hd' : p ∣ m + 1 := ⟨k, hk⟩
      simp only [hd', ↓reduceIte]
      have hm1 : m + 1 = p * (m / p + 1) := by
        have h1 := hds
        simp only [hd', ↓reduceIte] at h1
        rw [hk, mul_div_self_left hp] at h1
        rw [h1] at hk
        exact hk
      rw [pow_succ, Nat.factorial_succ]
      calc (m + 1) * (p ^ (m / p) * (m / p).factorial * uFact p m)
          = (p * (m / p + 1)) * (p ^ (m / p) * (m / p).factorial * uFact p m) := by rw [hm1]
        _ = p ^ (m / p) * p * ((m / p + 1) * (m / p).factorial) * (uFact p m * 1) := by ring
    · simp only [hd, ↓reduceIte, Nat.add_zero]
      ring

private lemma prime_not_dvd_uFact {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ¬ p ∣ uFact p N := by
  unfold uFact
  refine prime_not_dvd_prod_nat _ _ hp fun j _ => ?_
  by_cases hd : p ∣ j
  · rw [if_pos hd]; exact hp.not_dvd_one
  · rw [if_neg hd]; exact hd

private lemma uFact_add (p A B : ℕ) :
    uFact p (A + B) =
      uFact p A * ∏ i ∈ Finset.range B, if p ∣ A + (i + 1) then 1 else A + (i + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.add_succ, uFact_step, ih, Finset.prod_range_succ, Nat.mul_assoc, Nat.add_assoc]

private lemma prod_range_add_one_eq_Ico {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (∏ i ∈ Finset.range m, f (i + 1)) = ∏ r ∈ Finset.Ico 1 (m + 1), f r := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ico 1 (m + 1) := by simp
    rw [Finset.prod_range_succ, ih, hIco, Finset.prod_insert hnot, mul_comm]

private def unitSet (p q : ℕ) : Finset ℕ :=
  (Finset.Ico 1 q).filter (fun r => ¬ p ∣ r)

private def blockZ (p q t : ℕ) : ℤ :=
  ∏ r ∈ unitSet p q, ((t : ℤ) * (q : ℤ) + (r : ℤ))

private lemma uFact_mul_eq_prod_blockZ {p q : ℕ} (hq : 0 < q) (hpq : p ∣ q) (c : ℕ) :
    (uFact p (c * q) : ℤ) = ∏ t ∈ Finset.range c, blockZ p q t := by
  induction c with
  | zero =>
    unfold uFact
    rw [Nat.zero_mul, Nat.zero_add, show Finset.Ico 1 1 = ∅ by rfl,
      Finset.prod_empty, Nat.cast_one, Finset.range_zero, Finset.prod_empty]
  | succ c ih =>
    have hstep : (c + 1) * q = c * q + q := by ring
    rw [hstep, uFact_add, Nat.cast_mul, ih, Finset.prod_range_succ]
    congr 1
    have hq_pred : q = (q - 1) + 1 := by omega
    have htop_dvd : p ∣ c * q + (q - 1 + 1) := by
      rw [show c * q + (q - 1 + 1) = (c + 1) * q by omega]
      exact dvd_mul_of_dvd_right hpq (c + 1)
    rw [show Finset.range q = Finset.range (q - 1 + 1) by rw [← hq_pred],
      Finset.prod_range_succ, if_pos htop_dvd, Nat.cast_mul, Nat.cast_one, mul_one]
    rw [prod_range_add_one_eq_Ico (fun r => if p ∣ c * q + r then 1 else c * q + r) (q - 1), show q - 1 + 1 = q by omega]
    have hcong :
        (∏ r ∈ Finset.Ico 1 q, if p ∣ c * q + r then 1 else c * q + r) =
        ∏ r ∈ Finset.Ico 1 q, if ¬ p ∣ r then c * q + r else 1 := by
      refine Finset.prod_congr rfl fun r _ => ?_
      have hd_iff : p ∣ c * q + r ↔ p ∣ r :=
        Nat.dvd_add_right (dvd_mul_of_dvd_right hpq c)
      by_cases hr : p ∣ r
      · simp only [hd_iff.mpr hr, hr, not_true_eq_false, ↓reduceIte]
      · simp only [mt hd_iff.mp hr, hr, not_false_eq_true, ↓reduceIte]
    rw [hcong, ← Finset.prod_filter]
    unfold blockZ unitSet
    rw [natCast_prod_finset]
    refine Finset.prod_congr rfl fun r _ => ?_
    push_cast
    rfl

private lemma prod_add_mod_sq (S : Finset ℕ) (f : ℕ → ℤ) (w : ℤ) :
    w ^ 2 ∣ (∏ r ∈ S, (f r + w)) - (∏ r ∈ S, f r) -
      w * ∑ r ∈ S, ∏ s ∈ S.erase r, f s := by
  classical
  refine Finset.induction_on S (by simp) fun x s hx ih => ?_
  rcases ih with ⟨K, hK⟩
  have hP1 : (∏ r ∈ s, (f r + w)) = (∏ r ∈ s, f r) +
      w * (∑ r ∈ s, ∏ u ∈ s.erase r, f u) + w ^ 2 * K := by
    omega
  have herase : (∑ r ∈ insert x s, ∏ u ∈ (insert x s).erase r, f u) =
      (∏ u ∈ s, f u) + f x * ∑ r ∈ s, ∏ u ∈ s.erase r, f u := by
    rw [Finset.sum_insert hx, Finset.erase_insert hx, finset_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne : x ≠ r := fun h => hx (h ▸ hr)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
  rw [Finset.prod_insert hx, Finset.prod_insert hx, hP1, herase]
  refine ⟨(∑ r ∈ s, ∏ u ∈ s.erase r, f u) + (f x + w) * K, ?_⟩
  ring

private lemma blockZ_sq_eq_prod_pair {p q : ℕ} (hpq : p ∣ q) (t : ℕ) :
    blockZ p q t ^ 2 =
      ∏ r ∈ unitSet p q, ((r : ℤ) * ((q : ℤ) - r) + (t : ℤ) * (t + 1) * (q : ℤ) ^ 2) := by
  classical
  set U := unitSet p q
  let rev : ℕ → ℕ := fun r => q - r
  have hsub : U.image rev ⊆ U := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    have hm := Finset.mem_filter.mp hr
    have hI := Finset.mem_Ico.mp hm.1
    dsimp only [U, unitSet, rev]
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, fun hd => hm.2 ?_⟩
    have hsub_dvd := Nat.dvd_sub hpq hd
    rwa [Nat.sub_sub_self (by omega)] at hsub_dvd
  have hinj : Set.InjOn rev U := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hr₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hr₂).1
    dsimp [rev] at heq
    omega
  have hcard : (U.image rev).card = U.card := Finset.card_image_of_injOn hinj
  have him : U.image rev = U := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hrefl : (∏ r ∈ U, ((t : ℤ) * (q : ℤ) + (r : ℤ))) =
      ∏ r ∈ U, ((t : ℤ) * (q : ℤ) + ((q - r : ℕ) : ℤ)) := by
    calc (∏ r ∈ U, ((t : ℤ) * (q : ℤ) + (r : ℤ)))
        = ∏ u ∈ U.image rev, ((t : ℤ) * (q : ℤ) + (u : ℤ)) := by rw [him]
      _ = ∏ r ∈ U, ((t : ℤ) * (q : ℤ) + ((q - r : ℕ) : ℤ)) := Finset.prod_image hinj
  unfold blockZ
  change (∏ r ∈ U, ((t : ℤ) * (q : ℤ) + (r : ℤ))) ^ 2 = _
  rw [pow_two]
  calc (∏ r ∈ U, ((t : ℤ) * (q : ℤ) + (r : ℤ))) *
        (∏ r ∈ U, ((t : ℤ) * (q : ℤ) + (r : ℤ)))
      = (∏ r ∈ U, ((t : ℤ) * (q : ℤ) + (r : ℤ))) *
        (∏ r ∈ U, ((t : ℤ) * (q : ℤ) + ((q - r : ℕ) : ℤ))) := by rw [← hrefl]
    _ = ∏ r ∈ U,
          (((t : ℤ) * (q : ℤ) + (r : ℤ)) * ((t : ℤ) * (q : ℤ) + ((q - r : ℕ) : ℤ))) :=
          Finset.prod_mul_distrib.symm
    _ = ∏ r ∈ U, ((r : ℤ) * ((q : ℤ) - r) + (t : ℤ) * (t + 1) * (q : ℤ) ^ 2) := by
          refine Finset.prod_congr rfl fun r hr => ?_
          have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1
          rw [Nat.cast_sub (show r ≤ q by omega)]
          ring

private lemma cofactor_sum_dvd {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    (p : ℤ) ^ k ∣ ∑ r ∈ unitSet p (p ^ k),
      ∏ s ∈ (unitSet p (p ^ k)).erase r, ((s : ℤ) * (((p ^ k : ℕ) : ℤ) - s)) := by
  classical
  set q := p ^ k
  have hq_pos : 0 < q := pow_pos hp.pos k
  have hpq : p ∣ q := by
    cases k with
    | zero => omega
    | succ k' => exact ⟨p ^ k', pow_succ' p k'⟩
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  set U := unitSet p q
  let f : ℕ → ℤ := fun r => (r : ℤ) * ((q : ℤ) - r)
  let C : ℕ → ℤ := fun r => ∏ s ∈ U.erase r, f s
  let P : ℤ := ∏ s ∈ U, f s
  let S : ℤ := ∑ r ∈ U, C r
  let g : ℕ → ℕ := fun r => (2 * r) % q
  have hg_mem : ∀ r ∈ U, g r ∈ U := by
    intro r hr
    have hm := Finset.mem_filter.mp hr
    have hnd_g : ¬ p ∣ g r := by
      intro hd
      have h2r : 2 * r = q * ((2 * r) / q) + g r := (Nat.div_add_mod (2 * r) q).symm
      have hd2r : p ∣ 2 * r := by
        rw [h2r]
        exact Nat.dvd_add (dvd_mul_of_dvd_left hpq _) hd
      rcases hp.dvd_mul.mp hd2r with h1 | h2
      · exact hp2 h1
      · exact hm.2 h2
    have hg_pos : 1 ≤ g r := by
      rcases Nat.eq_zero_or_pos (g r) with h0 | hpos
      · exfalso; exact hnd_g (h0 ▸ dvd_zero p)
      · exact hpos
    dsimp only [U, unitSet]
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hg_pos, Nat.mod_lt _ hq_pos⟩, hnd_g⟩
  have hg_inj : Set.InjOn g U := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hr₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hr₂).1
    have hd2 : (q : ℤ) ∣ 2 * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      have hm1 : (q : ℤ) * (((2 * r₁) / q : ℕ) : ℤ) + (g r₁ : ℤ) = 2 * (r₁ : ℤ) := by
        dsimp [g]; exact_mod_cast Nat.div_add_mod (2 * r₁) q
      have hm2 : (q : ℤ) * (((2 * r₂) / q : ℕ) : ℤ) + (g r₂ : ℤ) = 2 * (r₂ : ℤ) := by
        dsimp [g]; exact_mod_cast Nat.div_add_mod (2 * r₂) q
      rw [heq] at hm1
      refine ⟨(((2 * r₁) / q : ℕ) : ℤ) - (((2 * r₂) / q : ℕ) : ℤ), ?_⟩
      calc 2 * ((r₁ : ℤ) - (r₂ : ℤ))
          = (2 * (r₁ : ℤ)) - (2 * (r₂ : ℤ)) := by ring
        _ = ((q : ℤ) * (((2 * r₁) / q : ℕ) : ℤ) + (g r₂ : ℤ)) -
              ((q : ℤ) * (((2 * r₂) / q : ℕ) : ℤ) + (g r₂ : ℤ)) := by rw [← hm1, ← hm2]
        _ = (q : ℤ) * ((((2 * r₁) / q : ℕ) : ℤ) - (((2 * r₂) / q : ℕ) : ℤ)) := by ring
    have hnd2_int : ¬ (p : ℤ) ∣ 2 := fun hd => hp2 ((natCast_dvd_iff_dvd_natAbs p 2).mp hd)
    have hd2_pow : (p : ℤ) ^ k ∣ 2 * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      simpa [q, Nat.cast_pow] using hd2
    have hd1_pow : (p : ℤ) ^ k ∣ ((r₁ : ℤ) - (r₂ : ℤ)) :=
      pow_dvd_of_pow_dvd_mul_int hp hnd2_int k hd2_pow
    have hd1 : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) := by
      simpa [q, Nat.cast_pow] using hd1_pow
    have hd_nat : q ∣ ((r₁ : ℤ) - (r₂ : ℤ)).natAbs :=
      (natCast_dvd_iff_dvd_natAbs q _).mp hd1
    rcases Nat.eq_zero_or_pos ((r₁ : ℤ) - (r₂ : ℤ)).natAbs with h0 | hpos
    · omega
    · have hge := Nat.le_of_dvd hpos hd_nat
      omega
  have hsub_g : U.image g ⊆ U := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    exact hg_mem r hr
  have hcard_g : (U.image g).card = U.card := Finset.card_image_of_injOn hg_inj
  have him_g : U.image g = U := Finset.eq_of_subset_of_card_le hsub_g (by omega)
  have hsum_g : (∑ r ∈ U, C (g r)) = S := by
    calc (∑ r ∈ U, C (g r)) = ∑ u ∈ U.image g, C u := (Finset.sum_image hg_inj).symm
      _ = S := by rw [him_g]
  have hterm_dvd : ∀ r ∈ U, (q : ℤ) ∣ P * C r - 4 * P * C (g r) := by
    intro r hr
    have hPr : f r * C r = P := Finset.mul_prod_erase U f hr
    have hPgr : f (g r) * C (g r) = P := Finset.mul_prod_erase U f (hg_mem r hr)
    let m : ℕ := (2 * r) / q
    have hm_eq : (q : ℤ) * (m : ℤ) + (g r : ℤ) = 2 * (r : ℤ) := by
      dsimp [g, m]; exact_mod_cast Nat.div_add_mod (2 * r) q
    have hgr_eq : (g r : ℤ) = 2 * (r : ℤ) - (q : ℤ) * (m : ℤ) := by omega
    have hf_dvd : (q : ℤ) ∣ f (g r) - 4 * f r := by
      refine ⟨2 * (r : ℤ) * ((m : ℤ) + 1) - (q : ℤ) * (m : ℤ) * ((m : ℤ) + 1) +
        2 * (r : ℤ) * (m : ℤ) - 4 * (r : ℤ), ?_⟩
      dsimp [f]
      rw [hgr_eq]
      ring
    rcases hf_dvd with ⟨w, hw⟩
    refine ⟨C r * C (g r) * w, ?_⟩
    calc P * C r - 4 * P * C (g r)
        = (f (g r) * C (g r)) * C r - 4 * (f r * C r) * C (g r) := by rw [hPgr, hPr]
      _ = C r * C (g r) * (f (g r) - 4 * f r) := by ring
      _ = (q : ℤ) * (C r * C (g r) * w) := by rw [hw]; ring
  have hsum_dvd : (q : ℤ) ∣ ∑ r ∈ U, (P * C r - 4 * P * C (g r)) :=
    finset_dvd_sum U _ (q : ℤ) hterm_dvd
  have hsum_eq : (∑ r ∈ U, (P * C r - 4 * P * C (g r))) = -((3 * P) * S) := by
    rw [Finset.sum_sub_distrib, ← finset_mul_sum, ← finset_mul_sum, hsum_g]
    dsimp [S]
    ring
  rw [hsum_eq] at hsum_dvd
  have hsum_dvd' : (q : ℤ) ∣ (3 * P) * S := int_dvd_of_dvd_neg hsum_dvd
  have hP_nat : P = ((∏ s ∈ U, (s * (q - s)) : ℕ) : ℤ) := by
    dsimp [P, f]
    rw [natCast_prod_finset]
    refine Finset.prod_congr rfl fun s hs => ?_
    have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1
    rw [Nat.cast_mul, Nat.cast_sub (show s ≤ q by omega)]
  have hnd_3P : ¬ (p : ℤ) ∣ 3 * P := by
    rw [hP_nat, show (3 : ℤ) * ((∏ s ∈ U, (s * (q - s)) : ℕ) : ℤ) =
      ((3 * ∏ s ∈ U, (s * (q - s)) : ℕ) : ℤ) by push_cast; rfl,
      natCast_dvd_iff_dvd_natAbs, Int.natAbs_natCast]
    intro hd
    rcases hp.dvd_mul.mp hd with h3 | hprod
    · exact hp3 h3
    · refine prime_not_dvd_prod_nat U (fun s => s * (q - s)) hp (fun s hs => ?_) hprod
      have hm := Finset.mem_filter.mp hs
      have hI := Finset.mem_Ico.mp hm.1
      intro hsm
      rcases hp.dvd_mul.mp hsm with hs1 | hs2
      · exact hm.2 hs1
      · have hsub_dvd := Nat.dvd_sub hpq hs2
        rw [Nat.sub_sub_self (show s ≤ q by omega)] at hsub_dvd
        exact hm.2 hsub_dvd
  have hpow_3PS : (p : ℤ) ^ k ∣ (3 * P) * S := by
    simpa [q, Nat.cast_pow] using hsum_dvd'
  exact pow_dvd_of_pow_dvd_mul_int hp hnd_3P k hpow_3PS

private lemma prod_sub_prod_dvd {ι : Type*} (S : Finset ι) (F G : ι → ℤ) (M : ℤ)
    (h : ∀ i ∈ S, M ∣ F i - G i) : M ∣ (∏ i ∈ S, F i) - ∏ i ∈ S, G i := by
  classical
  revert h
  refine Finset.induction_on S (fun _ => by simp) fun x s hx ih h => ?_
  rw [Finset.prod_insert hx, Finset.prod_insert hx]
  have hx_dvd := h x (Finset.mem_insert_self x s)
  have hs_dvd := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  rcases hx_dvd with ⟨u, hu⟩
  rcases hs_dvd with ⟨v, hv⟩
  refine ⟨u * (∏ i ∈ s, F i) + G x * v, ?_⟩
  calc F x * (∏ i ∈ s, F i) - G x * (∏ i ∈ s, G i)
      = (F x - G x) * (∏ i ∈ s, F i) + G x * ((∏ i ∈ s, F i) - ∏ i ∈ s, G i) := by ring
    _ = M * u * (∏ i ∈ s, F i) + G x * (M * v) := by rw [hu, hv]
    _ = M * (u * (∏ i ∈ s, F i) + G x * v) := by ring

private lemma blockZ_congr {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) (t : ℕ) :
    (p : ℤ) ^ (3 * k) ∣ blockZ p (p ^ k) t - blockZ p (p ^ k) 0 := by
  set q := p ^ k
  have hpq : p ∣ q := by
    cases k with
    | zero => omega
    | succ k' => exact ⟨p ^ k', pow_succ' p k'⟩
  set U := unitSet p q
  let f : ℕ → ℤ := fun r => (r : ℤ) * ((q : ℤ) - r)
  let w : ℤ := (t : ℤ) * (t + 1) * (q : ℤ) ^ 2
  let S : ℤ := ∑ r ∈ U, ∏ s ∈ U.erase r, f s
  have hsq_t := blockZ_sq_eq_prod_pair (p := p) hpq t
  have hsq_0 := blockZ_sq_eq_prod_pair (p := p) hpq 0
  have hsq_diff : blockZ p q t ^ 2 - blockZ p q 0 ^ 2 =
      (∏ r ∈ U, (f r + w)) - (∏ r ∈ U, f r) := by
    rw [hsq_t, hsq_0]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [f]
  have hmod := prod_add_mod_sq U f w
  rw [← hsq_diff] at hmod
  have hM_w2 : (p : ℤ) ^ (3 * k) ∣ w ^ 2 := by
    have h4k : 4 * k = 3 * k + k := by omega
    refine ⟨((t : ℤ) * (t + 1)) ^ 2 * (p : ℤ) ^ k, ?_⟩
    dsimp [w, q]
    calc ((t : ℤ) * (t + 1) * ((p : ℤ) ^ k) ^ 2) ^ 2
        = ((t : ℤ) * (t + 1)) ^ 2 * ((p : ℤ) ^ k) ^ 4 := by ring
      _ = ((t : ℤ) * (t + 1)) ^ 2 * (p : ℤ) ^ (4 * k) := by rw [← pow_mul, Nat.mul_comm k 4]
      _ = (p : ℤ) ^ (3 * k) * (((t : ℤ) * (t + 1)) ^ 2 * (p : ℤ) ^ k) := by
          rw [h4k, pow_add]; ring
  have hcof : (p : ℤ) ^ k ∣ S := cofactor_sum_dvd hp hp5 hk
  have hM_wS : (p : ℤ) ^ (3 * k) ∣ w * S := by
    rcases hcof with ⟨m, hm⟩
    refine ⟨(t : ℤ) * (t + 1) * m, ?_⟩
    have h3k : 3 * k = 2 * k + k := by omega
    dsimp [w, q]
    rw [hm]
    calc (t : ℤ) * (t + 1) * ((p : ℤ) ^ k) ^ 2 * ((p : ℤ) ^ k * m)
        = (t : ℤ) * (t + 1) * ((p : ℤ) ^ (2 * k) * (p : ℤ) ^ k) * m := by
          rw [← pow_mul, Nat.mul_comm k 2]; ring
      _ = (p : ℤ) ^ (3 * k) * ((t : ℤ) * (t + 1) * m) := by
          rw [h3k, pow_add]; ring
  have hM_sq : (p : ℤ) ^ (3 * k) ∣ (blockZ p q t + blockZ p q 0) * (blockZ p q t - blockZ p q 0) := by
    rcases hmod with ⟨u, hu⟩
    rcases hM_w2 with ⟨v, hv⟩
    dsimp [S] at hM_wS
    have hsum : blockZ p q t ^ 2 - blockZ p q 0 ^ 2 =
        w ^ 2 * u + w * ∑ r ∈ U, ∏ s ∈ U.erase r, f s := by omega
    rw [show (blockZ p q t + blockZ p q 0) * (blockZ p q t - blockZ p q 0) =
      blockZ p q t ^ 2 - blockZ p q 0 ^ 2 by ring, hsum]
    exact int_dvd_add ⟨v * u, by rw [hv]; ring⟩ hM_wS
  have hp_diff : (p : ℤ) ∣ blockZ p q t - blockZ p q 0 := by
    unfold blockZ
    refine prod_sub_prod_dvd U _ _ (p : ℤ) fun r _ => ?_
    rcases hpq with ⟨q', hq'⟩
    refine ⟨(t : ℤ) * (q' : ℤ), ?_⟩
    rw [hq']
    push_cast
    ring
  have hnd_sum : ¬ (p : ℤ) ∣ blockZ p q t + blockZ p q 0 := by
    intro hd_sum
    have hd_2B0 : (p : ℤ) ∣ 2 * blockZ p q 0 := by
      have hsub := int_dvd_sub hd_sum hp_diff
      rwa [show (blockZ p q t + blockZ p q 0) - (blockZ p q t - blockZ p q 0) =
        2 * blockZ p q 0 by ring] at hsub
    have hB0_nat : 2 * blockZ p q 0 = ((2 * ∏ r ∈ U, r : ℕ) : ℤ) := by
      unfold blockZ
      rw [Nat.cast_mul, show ((2 : ℕ) : ℤ) = 2 by rfl, natCast_prod_finset]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      simp
    rw [hB0_nat, natCast_dvd_iff_dvd_natAbs, Int.natAbs_natCast] at hd_2B0
    have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    rcases hp.dvd_mul.mp hd_2B0 with h2 | hprod
    · exact hp2 h2
    · exact prime_not_dvd_prod_nat U id hp (fun r hr => (Finset.mem_filter.mp hr).2) hprod
  exact pow_dvd_of_pow_dvd_mul_int hp hnd_sum (3 * k) hM_sq

private lemma uFact_congr_blockZ_pow {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) (c : ℕ) :
    (p : ℤ) ^ (3 * k) ∣ (uFact p (c * p ^ k) : ℤ) - (blockZ p (p ^ k) 0) ^ c := by
  have hq_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpq : p ∣ p ^ k := by
    cases k with
    | zero => omega
    | succ k' => exact ⟨p ^ k', pow_succ' p k'⟩
  rw [uFact_mul_eq_prod_blockZ hq_pos hpq c]
  have hconst : (blockZ p (p ^ k) 0) ^ c = ∏ _t ∈ Finset.range c, blockZ p (p ^ k) 0 := by
    simp
  rw [hconst]
  exact prod_sub_prod_dvd (Finset.range c) _ _ _ fun t _ => blockZ_congr hp hp5 hk t

private lemma a_mul_den_fact (n : ℕ) :
    (15 * n).factorial * (10 * n).factorial * (6 * n).factorial * a n =
      (30 * n).factorial * n.factorial := by
  set num := (30 * n).factorial * n.factorial
  set den := (15 * n).factorial * (10 * n).factorial * (6 * n).factorial
  have hnum_pos : 0 < num := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hden_pos : 0 < den :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hdvd : den ∣ num := by
    refine dvd_of_forall_vp_le _ _ hden_pos hnum_pos fun p hp => ?_
    set b := 30 * n + 1
    have hb : 30 * n < p ^ b := lt_prime_pow_succ hp (30 * n)
    have hvp_num : vp p num = ∑ s ∈ Finset.Ico 1 b, numTerm n (p ^ s) := by
      rw [vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _),
        vp_factorial_eq_sum b hp hb, vp_factorial_eq_sum b hp (by omega), ← Finset.sum_add_distrib]
      rfl
    have hvp_den : vp p den = ∑ s ∈ Finset.Ico 1 b, denTerm n (p ^ s) := by
      rw [vp_mul hp (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _),
        vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _),
        vp_factorial_eq_sum b hp (by omega), vp_factorial_eq_sum b hp (by omega),
        vp_factorial_eq_sum b hp (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rfl
    rw [hvp_den, hvp_num]
    exact sum_le_sum_nat _ _ _ fun s _ => denTerm_le_numTerm n (p ^ s)
  rw [Nat.mul_comm den (a n)]
  exact Nat.div_mul_cancel hdvd

private lemma a_prime_pow_uFact_rel {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    uFact p (15 * p ^ k) * uFact p (10 * p ^ k) * uFact p (6 * p ^ k) * a (p ^ k) =
      uFact p (30 * p ^ k) * uFact p (p ^ k) * a (p ^ (k - 1)) := by
  set r := p ^ (k - 1)
  have hpk : p ^ k = p * r := by
    cases k with
    | zero => omega
    | succ k' => exact pow_succ' p k'
  have hdiv : ∀ c : ℕ, (c * p ^ k) / p = c * r := fun c => by
    rw [hpk, show c * (p * r) = p * (c * r) by ring, mul_div_self_left hp.pos]
  have hfact : ∀ c : ℕ, (c * p ^ k).factorial =
      p ^ (c * r) * (c * r).factorial * uFact p (c * p ^ k) := fun c => by
    rw [factorial_eq_pow_mul_uFact hp.pos (c * p ^ k), hdiv c]
  have hfact1 : (p ^ k).factorial = p ^ r * r.factorial * uFact p (p ^ k) := by
    simpa using hfact 1
  let F : ℕ := p ^ (31 * r) * ((15 * r).factorial * (10 * r).factorial * (6 * r).factorial)
  have hF_pos : 0 < F :=
    Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
  have hpow_lhs : p ^ (15 * r) * p ^ (10 * r) * p ^ (6 * r) = p ^ (31 * r) := by
    rw [← pow_add, ← pow_add, show 15 * r + 10 * r + 6 * r = 31 * r by omega]
  have hpow_rhs : p ^ (30 * r) * p ^ r = p ^ (31 * r) := by
    rw [← pow_add, show 30 * r + r = 31 * r by omega]
  refine Nat.eq_of_mul_eq_mul_left hF_pos ?_
  calc F * (uFact p (15 * p ^ k) * uFact p (10 * p ^ k) * uFact p (6 * p ^ k) * a (p ^ k))
      = (p ^ (15 * r) * p ^ (10 * r) * p ^ (6 * r)) *
          ((15 * r).factorial * (10 * r).factorial * (6 * r).factorial) *
          (uFact p (15 * p ^ k) * uFact p (10 * p ^ k) * uFact p (6 * p ^ k) * a (p ^ k)) := by
        dsimp [F]; rw [hpow_lhs]
    _ = (p ^ (15 * r) * (15 * r).factorial * uFact p (15 * p ^ k)) *
          (p ^ (10 * r) * (10 * r).factorial * uFact p (10 * p ^ k)) *
          (p ^ (6 * r) * (6 * r).factorial * uFact p (6 * p ^ k)) * a (p ^ k) := by ring
    _ = (15 * p ^ k).factorial * (10 * p ^ k).factorial * (6 * p ^ k).factorial * a (p ^ k) := by
        rw [← hfact 15, ← hfact 10, ← hfact 6]
    _ = (30 * p ^ k).factorial * (p ^ k).factorial := a_mul_den_fact (p ^ k)
    _ = (p ^ (30 * r) * (30 * r).factorial * uFact p (30 * p ^ k)) *
          (p ^ r * r.factorial * uFact p (p ^ k)) := by rw [hfact 30, hfact1]
    _ = (p ^ (30 * r) * p ^ r) * ((30 * r).factorial * r.factorial) *
          (uFact p (30 * p ^ k) * uFact p (p ^ k)) := by ring
    _ = p ^ (31 * r) * ((15 * r).factorial * (10 * r).factorial * (6 * r).factorial * a r) *
          (uFact p (30 * p ^ k) * uFact p (p ^ k)) := by
        rw [hpow_rhs, ← a_mul_den_fact r]
    _ = F * (uFact p (30 * p ^ k) * uFact p (p ^ k) * a r) := by dsimp [F]; ring

end SupercongruenceHelpers

theorem supercongruence (p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 0 < k) :
    (p : ℤ) ^ (3 * k) ∣ ((a (p ^ k) : ℤ) - (a (p ^ (k - 1)) : ℤ)) := by
  let M : ℤ := (p : ℤ) ^ (3 * k)
  let B₀ : ℤ := blockZ p (p ^ k) 0
  have hu15 : M ∣ (uFact p (15 * p ^ k) : ℤ) - B₀ ^ 15 := uFact_congr_blockZ_pow hp hp5 hk 15
  have hu10 : M ∣ (uFact p (10 * p ^ k) : ℤ) - B₀ ^ 10 := uFact_congr_blockZ_pow hp hp5 hk 10
  have hu6 : M ∣ (uFact p (6 * p ^ k) : ℤ) - B₀ ^ 6 := uFact_congr_blockZ_pow hp hp5 hk 6
  have hu30 : M ∣ (uFact p (30 * p ^ k) : ℤ) - B₀ ^ 30 := uFact_congr_blockZ_pow hp hp5 hk 30
  have hu1 : M ∣ (uFact p (p ^ k) : ℤ) - B₀ ^ 1 := by
    rw [← one_mul (p ^ k)]
    exact uFact_congr_blockZ_pow hp hp5 hk 1
  let L_nat : ℕ := uFact p (15 * p ^ k) * uFact p (10 * p ^ k) * uFact p (6 * p ^ k)
  let R_nat : ℕ := uFact p (30 * p ^ k) * uFact p (p ^ k)
  have hL : M ∣ (L_nat : ℤ) - B₀ ^ 31 := by
    have h123 := mul_congr_dvd (mul_congr_dvd hu15 hu10) hu6
    rw [show B₀ ^ 15 * B₀ ^ 10 * B₀ ^ 6 = B₀ ^ 31 by ring] at h123
    simpa only [L_nat, Nat.cast_mul] using h123
  have hR : M ∣ (R_nat : ℤ) - B₀ ^ 31 := by
    have h12 := mul_congr_dvd hu30 hu1
    rw [show B₀ ^ 30 * B₀ ^ 1 = B₀ ^ 31 by ring] at h12
    simpa only [R_nat, Nat.cast_mul] using h12
  have hLR : M ∣ (L_nat : ℤ) - (R_nat : ℤ) := by
    have hsub := int_dvd_sub hL hR
    rwa [show ((L_nat : ℤ) - B₀ ^ 31) - ((R_nat : ℤ) - B₀ ^ 31) =
      (L_nat : ℤ) - (R_nat : ℤ) by ring] at hsub
  have hrelZ : (L_nat : ℤ) * (a (p ^ k) : ℤ) = (R_nat : ℤ) * (a (p ^ (k - 1)) : ℤ) := by
    have hnat := a_prime_pow_uFact_rel hp hk
    dsimp [L_nat, R_nat]
    exact_mod_cast hnat
  have hmul : M ∣ (L_nat : ℤ) * ((a (p ^ k) : ℤ) - (a (p ^ (k - 1)) : ℤ)) := by
    rcases hLR with ⟨u, hu⟩
    refine ⟨-(u * (a (p ^ (k - 1)) : ℤ)), ?_⟩
    calc (L_nat : ℤ) * ((a (p ^ k) : ℤ) - (a (p ^ (k - 1)) : ℤ))
        = (L_nat : ℤ) * (a (p ^ k) : ℤ) - (L_nat : ℤ) * (a (p ^ (k - 1)) : ℤ) := by ring
      _ = (R_nat : ℤ) * (a (p ^ (k - 1)) : ℤ) - (L_nat : ℤ) * (a (p ^ (k - 1)) : ℤ) := by
          rw [hrelZ]
      _ = -(((L_nat : ℤ) - (R_nat : ℤ)) * (a (p ^ (k - 1)) : ℤ)) := by ring
      _ = -(M * u * (a (p ^ (k - 1)) : ℤ)) := by rw [hu]
      _ = M * (-(u * (a (p ^ (k - 1)) : ℤ))) := by ring
  have hnd_L : ¬ (p : ℤ) ∣ (L_nat : ℤ) := by
    rw [natCast_dvd_iff_dvd_natAbs, Int.natAbs_natCast]
    intro hd
    rcases hp.dvd_mul.mp hd with h12 | h6
    · rcases hp.dvd_mul.mp h12 with h15 | h10
      · exact prime_not_dvd_uFact hp _ h15
      · exact prime_not_dvd_uFact hp _ h10
    · exact prime_not_dvd_uFact hp _ h6
  exact pow_dvd_of_pow_dvd_mul_int hp hnd_L (3 * k) hmul

end OeisA211417

#print axioms OeisA211417.thirty_mul_sub_one_dvd_a
#print axioms OeisA211417.seven_mul_a_dvd_two_mul_add_one
#print axioms OeisA211417.a_dvd_three_mul_add_one
#print axioms OeisA211417.a_dvd_five_mul_add_one
#print axioms OeisA211417.forty_two_mul_a_dvd_product
#print axioms OeisA211417.general_divisibility
#print axioms OeisA211417.supercongruence
