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

end OeisA211417

#print axioms OeisA211417.thirty_mul_sub_one_dvd_a
#print axioms OeisA211417.seven_mul_a_dvd_two_mul_add_one
#print axioms OeisA211417.a_dvd_three_mul_add_one
#print axioms OeisA211417.a_dvd_five_mul_add_one
#print axioms OeisA211417.forty_two_mul_a_dvd_product
#print axioms OeisA211417.general_divisibility
