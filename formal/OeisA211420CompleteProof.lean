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
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# OEIS A211420: Complete Proofs of All Six Divisibility Conjectures

Complete unconditional Lean 4 + Mathlib4 proofs of all six conjectures (`conjecture_1` through
`conjecture_6`) and initial value tests (`a_0` through `a_4`) for OEIS A211420:
`a(n) = (8n)! n! / ((4n)! (3n)! (2n)!)`.
-/

namespace OeisA211420

def a (n : ℕ) : ℕ :=
  (8 * n).factorial * n.factorial / ((4 * n).factorial * (3 * n).factorial * (2 * n).factorial)

theorem a_0 : a 0 = 1 := by decide

theorem a_1 : a 1 = 140 := by decide

theorem a_2 : a 2 = 60060 := by decide

theorem a_3 : a 3 = 29745716 := by decide

theorem a_4 : a 4 = 15628090140 := by decide

def oddDescendingProduct (n r : ℕ) : ℤ :=
  ∏ i ∈ Finset.range (r + 1), ((8 * n : ℤ) - (2 * i + 1 : ℤ))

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

private lemma mul_div_decomp (c n q : ℕ) (hq : 0 < q) :
    (c * n) / q = c * (n / q) + (c * (n % q)) / q := by
  have hdm1 := Nat.div_add_mod n q
  have hdm2 := Nat.div_add_mod (c * (n % q)) q
  have _hlt2 := Nat.mod_lt (c * (n % q)) hq
  have _hexp : c * n = q * (c * (n / q) + (c * (n % q)) / q) + (c * (n % q)) % q := by
    calc c * n = c * (q * (n / q) + n % q) := by rw [hdm1]
      _ = q * (c * (n / q)) + (q * ((c * (n % q)) / q) + (c * (n % q)) % q) := by
          rw [hdm2]; ring
      _ = q * (c * (n / q) + (c * (n % q)) / q) + (c * (n % q)) % q := by ring
  exact div_eq_of_bounds (by omega) (by rw [Nat.mul_add, Nat.mul_one]; omega)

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

/-! ### Landau Step Function for `(8, 1)` vs `(4, 3, 2)` -/

private def numTerm (n d : ℕ) : ℕ := (8 * n) / d + n / d

private def denTerm (n d : ℕ) : ℕ := (4 * n) / d + (3 * n) / d + (2 * n) / d

private def delta (n q : ℕ) : ℕ := numTerm n q - denTerm n q

private lemma landau_mod_nonneg {u q : ℕ} (_hu : u < q) :
    (4 * u) / q + (3 * u) / q + (2 * u) / q ≤ (8 * u) / q := by
  rcases (by omega :
      8 * u < q ∨
      (q ≤ 8 * u ∧ 4 * u < q) ∨
      (q ≤ 4 * u ∧ 3 * u < q) ∨
      (q ≤ 3 * u ∧ 8 * u < 3 * q) ∨
      (3 * q ≤ 8 * u ∧ 2 * u < q) ∨
      (q ≤ 2 * u ∧ 8 * u < 5 * q) ∨
      (5 * q ≤ 8 * u ∧ 3 * u < 2 * q) ∨
      (2 * q ≤ 3 * u ∧ 4 * u < 3 * q) ∨
      (3 * q ≤ 4 * u ∧ 8 * u < 7 * q) ∨
      7 * q ≤ 8 * u) with
    _h1 | _h2 | _h3 | _h4 | _h5 | _h6 | _h7 | _h8 | _h9 | _h10
  · rw [div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega)]
  · rw [div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega)]; omega
  · rw [div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 2) (by omega) (by omega)]; omega
  · rw [div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 2) (by omega) (by omega)]
  · rw [div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 3) (by omega) (by omega)]; omega
  · rw [div_eq_of_bounds (k := 2) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 4) (by omega) (by omega)]
  · rw [div_eq_of_bounds (k := 2) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 5) (by omega) (by omega)]; omega
  · rw [div_eq_of_bounds (k := 2) (by omega) (by omega),
        div_eq_of_bounds (k := 2) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 5) (by omega) (by omega)]
  · rw [div_eq_of_bounds (k := 3) (by omega) (by omega),
        div_eq_of_bounds (k := 2) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 6) (by omega) (by omega)]
  · rw [div_eq_of_bounds (k := 3) (by omega) (by omega),
        div_eq_of_bounds (k := 2) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 7) (by omega) (by omega)]; omega

private lemma landau_mod_jump {u q : ℕ} (_hu : u < q)
    (hj :
      (q ≤ 8 * u ∧ 3 * u < q) ∨
      (3 * q ≤ 8 * u ∧ 2 * u < q) ∨
      (5 * q ≤ 8 * u ∧ 3 * u < 2 * q) ∨
      7 * q ≤ 8 * u) :
    (4 * u) / q + (3 * u) / q + (2 * u) / q + 1 ≤ (8 * u) / q := by
  rcases hj with _hI | _hII | _hIII | _hIV
  · by_cases _h4 : 4 * u < q
    · rw [div_eq_of_bounds (k := 0) (by omega) (by omega),
          div_eq_of_bounds (k := 0) (by omega) (by omega),
          div_eq_of_bounds (k := 0) (by omega) (by omega),
          div_eq_of_bounds (k := 1) (by omega) (by omega)]
    · rw [div_eq_of_bounds (k := 1) (by omega) (by omega),
          div_eq_of_bounds (k := 0) (by omega) (by omega),
          div_eq_of_bounds (k := 0) (by omega) (by omega),
          div_eq_of_bounds (k := 2) (by omega) (by omega)]
  · rw [div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 0) (by omega) (by omega),
        div_eq_of_bounds (k := 3) (by omega) (by omega)]
  · rw [div_eq_of_bounds (k := 2) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 5) (by omega) (by omega)]
  · rw [div_eq_of_bounds (k := 3) (by omega) (by omega),
        div_eq_of_bounds (k := 2) (by omega) (by omega),
        div_eq_of_bounds (k := 1) (by omega) (by omega),
        div_eq_of_bounds (k := 7) (by omega) (by omega)]

private lemma denTerm_le_numTerm (n q : ℕ) : denTerm n q ≤ numTerm n q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [denTerm, numTerm]
  · unfold denTerm numTerm
    rw [mul_div_decomp 4 n q hq, mul_div_decomp 3 n q hq,
        mul_div_decomp 2 n q hq, mul_div_decomp 8 n q hq]
    have _hm := landau_mod_nonneg (Nat.mod_lt n hq)
    omega

private lemma denTerm_lt_numTerm_of_interval {n d : ℕ} (hd : 0 < d)
    (hint :
      (d ≤ 8 * (n % d) ∧ 3 * (n % d) < d) ∨
      (3 * d ≤ 8 * (n % d) ∧ 2 * (n % d) < d) ∨
      (5 * d ≤ 8 * (n % d) ∧ 3 * (n % d) < 2 * d) ∨
      (7 * d ≤ 8 * (n % d))) :
    denTerm n d + 1 ≤ numTerm n d := by
  unfold denTerm numTerm
  rw [mul_div_decomp 4 n d hd, mul_div_decomp 3 n d hd,
      mul_div_decomp 2 n d hd, mul_div_decomp 8 n d hd]
  have _hm := landau_mod_jump (Nat.mod_lt n hd) hint
  omega

private lemma delta_jump {n q : ℕ} (hq : 0 < q)
    (hj :
      (q ≤ 8 * (n % q) ∧ 3 * (n % q) < q) ∨
      (3 * q ≤ 8 * (n % q) ∧ 2 * (n % q) < q) ∨
      (5 * q ≤ 8 * (n % q) ∧ 3 * (n % q) < 2 * q) ∨
      7 * q ≤ 8 * (n % q)) :
    1 ≤ delta n q := by
  unfold delta
  have _h := denTerm_lt_numTerm_of_interval hq hj
  omega

private lemma a_pos_and_vp_eq (n : ℕ) :
    0 < a n ∧ ∀ (p b : ℕ), p.Prime → 8 * n < p ^ b →
      vp p (a n) = ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) := by
  set num := (8 * n).factorial * n.factorial
  set den := (4 * n).factorial * (3 * n).factorial * (2 * n).factorial
  have hnum_pos : 0 < num :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hden_pos : 0 < den :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  have hvp_num : ∀ (p b : ℕ), p.Prime → 8 * n < p ^ b →
      vp p num = ∑ s ∈ Finset.Ico 1 b, numTerm n (p ^ s) := by
    intro p b hp hb
    rw [vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _),
      vp_factorial_eq_sum b hp hb, vp_factorial_eq_sum b hp (by omega), ← Finset.sum_add_distrib]
    rfl
  have hvp_den : ∀ (p b : ℕ), p.Prime → 8 * n < p ^ b →
      vp p den = ∑ s ∈ Finset.Ico 1 b, denTerm n (p ^ s) := by
    intro p b hp _hb
    rw [vp_mul hp (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _),
      vp_mul hp (Nat.factorial_pos _) (Nat.factorial_pos _),
      vp_factorial_eq_sum b hp (by omega), vp_factorial_eq_sum b hp (by omega),
      vp_factorial_eq_sum b hp (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rfl
  have hdvd : den ∣ num := by
    refine dvd_of_forall_vp_le _ _ hden_pos hnum_pos fun p hp => ?_
    have hb : 8 * n < p ^ (8 * n + 1) := lt_prime_pow_succ hp (8 * n)
    rw [hvp_den p (8 * n + 1) hp hb, hvp_num p (8 * n + 1) hp hb]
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
  let b := max (8 * n + 1) (S.sup id + 1)
  have hb_ge : 8 * n + 1 ≤ b := le_max_left _ _
  have hb_top : 8 * n < p ^ b :=
    lt_of_lt_of_le (lt_prime_pow_succ hp (8 * n)) (Nat.pow_le_pow_right hp.pos hb_ge)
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

/-! ### Helpers for Specific Linear Divisors (`conjecture_1`, `conjecture_2`, `conjecture_3`, `conjecture_5`) -/

private lemma prime_dvd_pow {p x : ℕ} (hp : p.Prime) : ∀ {k : ℕ}, p ∣ x ^ k → p ∣ x
  | 0, h => by
    simp only [pow_zero] at h
    have := Nat.le_of_dvd (by omega) h
    have := hp.two_le
    omega
  | k + 1, h => by
    rw [pow_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact prime_dvd_pow hp h1
    · exact h2

private lemma jump_of_dvd_add_one {n d : ℕ} (_hd8 : 8 ≤ d) (hdvd : d ∣ n + 1) :
    denTerm n d + 1 ≤ numTerm n d := by
  have hd : 0 < d := by omega
  let q := n / d
  let m := n % d
  have _hm : m < d := Nat.mod_lt n hd
  have _hdm : d * q + m = n := Nat.div_add_mod n d
  rcases hdvd with ⟨c, hc⟩
  have _hle : q ≤ c := by
    by_contra _hgt
    have : d * c + d ≤ d * q := by
      calc d * c + d = d * (c + 1) := by ring
        _ ≤ d * q := Nat.mul_le_mul_left d (by omega)
    omega
  let dc := c - q
  have hc_eq : c = q + dc := by omega
  have hmc : m + 1 = d * dc := by
    have _h1 : n + 1 = d * q + d * dc := by rw [hc, hc_eq]; ring
    omega
  have hq1 : dc = 1 := by
    have h0 : 0 < d * dc := by omega
    have hlt2 : d * dc < d * 2 := by omega
    have _hpos : 0 < dc := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at h0; omega
    have _hlt : dc < 2 := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  rw [hq1, mul_one] at hmc
  apply denTerm_lt_numTerm_of_interval hd
  right; right; right
  change 7 * d ≤ 8 * m
  omega

private lemma jump_of_dvd_two_mul_add_one {n d : ℕ} (_hd5 : 5 ≤ d) (hdvd : d ∣ 2 * n + 1) :
    denTerm n d + 1 ≤ numTerm n d := by
  have hd : 0 < d := by omega
  let q := n / d
  let m := n % d
  have _hm : m < d := Nat.mod_lt n hd
  have hdm : d * q + m = n := Nat.div_add_mod n d
  rcases hdvd with ⟨c, hc⟩
  have _h2n : 2 * n + 1 = d * (2 * q) + (2 * m + 1) := by
    rw [← hdm]; ring
  have _hle : 2 * q ≤ c := by
    by_contra _hgt
    have : d * c + d ≤ d * (2 * q) := by
      calc d * c + d = d * (c + 1) := by ring
        _ ≤ d * (2 * q) := Nat.mul_le_mul_left d (by omega)
    omega
  let dc := c - 2 * q
  have hc_eq : c = 2 * q + dc := by omega
  have hmc : 2 * m + 1 = d * dc := by
    have _h1 : 2 * n + 1 = d * (2 * q) + d * dc := by rw [hc, hc_eq]; ring
    omega
  have hq1 : dc = 1 := by
    have h0 : 0 < d * dc := by omega
    have hlt2 : d * dc < d * 2 := by omega
    have _hpos : 0 < dc := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at h0; omega
    have _hlt : dc < 2 := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  rw [hq1, mul_one] at hmc
  apply denTerm_lt_numTerm_of_interval hd
  right; left
  change 3 * d ≤ 8 * m ∧ 2 * m < d
  omega

private lemma jump_of_dvd_three_mul_add_one {n d : ℕ} (_hd4 : 4 ≤ d) (_hd5 : d ≠ 5)
    (hndvd3 : ¬ 3 ∣ d) (hdvd : d ∣ 3 * n + 1) :
    denTerm n d + 1 ≤ numTerm n d := by
  have hd : 0 < d := by omega
  let q := n / d
  let m := n % d
  have _hm : m < d := Nat.mod_lt n hd
  have hdm : d * q + m = n := Nat.div_add_mod n d
  rcases hdvd with ⟨c, hc⟩
  have _h3n : 3 * n + 1 = d * (3 * q) + (3 * m + 1) := by
    rw [← hdm]; ring
  have _hle : 3 * q ≤ c := by
    by_contra _hgt
    have : d * c + d ≤ d * (3 * q) := by
      calc d * c + d = d * (c + 1) := by ring
        _ ≤ d * (3 * q) := Nat.mul_le_mul_left d (by omega)
    omega
  let u := c - 3 * q
  have hc_eq : c = 3 * q + u := by omega
  have hmc : 3 * m + 1 = d * u := by
    have _h1 : 3 * n + 1 = d * (3 * q) + d * u := by rw [hc, hc_eq]; ring
    omega
  have _hu_pos : 0 < u := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hmc; omega
  have _hu_lt : u < 3 := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
  apply denTerm_lt_numTerm_of_interval hd
  rcases (by omega : u = 1 ∨ u = 2) with hu | hu
  · have _hmc1 : 3 * m + 1 = d := by rw [hu, mul_one] at hmc; exact hmc
    left
    change d ≤ 8 * m ∧ 3 * m < d
    omega
  · have _hmc2 : 3 * m + 1 = d * 2 := by rw [hu] at hmc; exact hmc
    have _hd6 : d ≠ 6 := fun h6 => hndvd3 ⟨2, by omega⟩
    right; right; left
    change 5 * d ≤ 8 * m ∧ 3 * m < 2 * d
    omega

private lemma jump_of_dvd_eight_mul_sub_one {n d : ℕ} (_hn : 1 ≤ n) (_hd5 : 5 ≤ d)
    (hodd : d % 2 = 1) (hdvd : d ∣ 8 * n - 1) :
    denTerm n d + 1 ≤ numTerm n d := by
  have hd : 0 < d := by omega
  let q := n / d
  let m := n % d
  have _hm : m < d := Nat.mod_lt n hd
  have hdm : d * q + m = n := Nat.div_add_mod n d
  rcases hdvd with ⟨c, hc⟩
  have _hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmp
    · exfalso
      have h8n : 8 * n = d * (8 * q) := by rw [← hdm, hm0]; ring
      have _hle : c < 8 * q := by
        by_contra _hge
        have : d * (8 * q) ≤ d * c := Nat.mul_le_mul_left d (by omega)
        omega
      let dq := 8 * q - c
      have h8q_eq : 8 * q = c + dq := by omega
      have hd1 : d * dq = 1 := by
        have _h1 : 8 * n = d * c + d * dq := by rw [h8n, h8q_eq]; ring
        omega
      have : d ≤ 1 := Nat.le_of_dvd (by omega) ⟨dq, hd1.symm⟩
      omega
    · exact hmp
  have _h8n : 8 * n = d * (8 * q) + 8 * m := by rw [← hdm]; ring
  have _hle : 8 * q ≤ c := by
    by_contra _hgt
    have : d * c + d ≤ d * (8 * q) := by
      calc d * c + d = d * (c + 1) := by ring
        _ ≤ d * (8 * q) := Nat.mul_le_mul_left d (by omega)
    omega
  let t := c - 8 * q
  have hc_eq : c = 8 * q + t := by omega
  have hmc : 8 * m = d * t + 1 := by
    have _h1 : 8 * n - 1 = d * (8 * q) + d * t := by rw [hc, hc_eq]; ring
    omega
  have _ht_lt : t < 8 := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
  have _ht_odd : t % 2 = 1 := by
    have hdt : (d * t) % 2 = 1 := by omega
    rw [Nat.mul_mod, hodd] at hdt
    omega
  apply denTerm_lt_numTerm_of_interval hd
  rcases (by omega : t = 1 ∨ t = 3 ∨ t = 5 ∨ t = 7) with ht | ht | ht | ht
  · rw [ht, mul_one] at hmc
    left; change d ≤ 8 * m ∧ 3 * m < d; omega
  · rw [ht] at hmc
    right; left; change 3 * d ≤ 8 * m ∧ 2 * m < d; omega
  · rw [ht] at hmc
    right; right; left; change 5 * d ≤ 8 * m ∧ 3 * m < 2 * d; omega
  · rw [ht] at hmc
    right; right; right; change 7 * d ≤ 8 * m; omega

private lemma base3_escape_aux :
    ∀ (t : ℕ) (n k : ℕ), n / 3 ^ k = t → 3 * 3 ^ k ≤ 8 * (n % 3 ^ k) →
      ∃ j : ℕ, k ≤ j ∧ denTerm n (3 ^ (j + 1)) + 1 ≤ numTerm n (3 ^ (j + 1)) := by
  intro t
  refine Nat.strong_induction_on t fun t ih n k ht hinv => ?_
  have h3k_pos : 0 < 3 ^ k := pow_pos (by omega) k
  have h3k1_pos : 0 < 3 ^ (k + 1) := pow_pos (by omega) (k + 1)
  let m := n % 3 ^ k
  have hm_lt : m < 3 ^ k := Nat.mod_lt n h3k_pos
  have hdm : 3 ^ k * t + m = n := by rw [← ht]; exact Nat.div_add_mod n (3 ^ k)
  have ht_dm : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
  have ht_le2 : t % 3 ≤ 2 := by have := Nat.mod_lt t (by omega : 0 < 3); omega
  let m1 := 3 ^ k * (t % 3) + m
  have _hm1_lt : m1 < 3 ^ (k + 1) := by
    calc m1 = 3 ^ k * (t % 3) + m := rfl
      _ ≤ 3 ^ k * 2 + m := Nat.add_le_add_right (Nat.mul_le_mul_left _ ht_le2) m
      _ < 3 ^ k * 2 + 3 ^ k := Nat.add_lt_add_left hm_lt _
      _ = 3 ^ (k + 1) := by rw [pow_succ]; ring
  have hn_decomp : 3 ^ (k + 1) * (t / 3) + m1 = n := by
    calc 3 ^ (k + 1) * (t / 3) + (3 ^ k * (t % 3) + m)
        = 3 ^ k * (3 * (t / 3) + t % 3) + m := by rw [pow_succ]; ring
      _ = 3 ^ k * t + m := by rw [ht_dm]
      _ = n := hdm
  have hdiv1 : n / 3 ^ (k + 1) = t / 3 := by
    apply nat_div_eq_of_bounds h3k1_pos
    · calc (t / 3) * 3 ^ (k + 1) = 3 ^ (k + 1) * (t / 3) := by ring
        _ ≤ n := by omega
    · calc n = 3 ^ (k + 1) * (t / 3) + m1 := hn_decomp.symm
        _ < 3 ^ (k + 1) * (t / 3) + 3 ^ (k + 1) := by omega
        _ = (t / 3 + 1) * 3 ^ (k + 1) := by ring
  have hmod1 : n % 3 ^ (k + 1) = m1 := by
    have hdm1 := Nat.div_add_mod n (3 ^ (k + 1))
    rw [hdiv1] at hdm1
    omega
  rcases (by omega : t % 3 = 0 ∨ 1 ≤ t % 3) with ht0 | ht1
  · refine ⟨k, le_rfl, ?_⟩
    apply denTerm_lt_numTerm_of_interval h3k1_pos
    left
    rw [hmod1]
    have hm1_eq : m1 = m := by dsimp [m1]; rw [ht0]; ring
    have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
    rw [hm1_eq, hpow3]
    change 3 * 3 ^ k ≤ 8 * m ∧ 3 * m < 3 * 3 ^ k
    omega
  · have hlt_t : t / 3 < t := by omega
    have hinv1 : 3 * 3 ^ (k + 1) ≤ 8 * (n % 3 ^ (k + 1)) := by
      rw [hmod1]
      have hpow3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      rw [hpow3]
      have _hm1_ge : 3 ^ k + m ≤ m1 := by
        calc 3 ^ k + m = 3 ^ k * 1 + m := by ring
          _ ≤ 3 ^ k * (t % 3) + m := Nat.add_le_add_right (Nat.mul_le_mul_left _ ht1) m
      change 3 * 3 ^ k ≤ 8 * m at hinv
      omega
    obtain ⟨j, _hkj, hjump⟩ := ih (t / 3) hlt_t n (k + 1) hdiv1 hinv1
    exact ⟨j, by omega, hjump⟩

private lemma four_pow_mod_three (m : ℕ) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma three_pow_mod_eight (m : ℕ) : 3 ^ m % 8 = 1 ∨ 3 ^ m % 8 = 3 := by
  induction m with
  | zero => left; rfl
  | succ _ ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> omega

/-! ### Helpers for Bounded Factorial Products (`conjecture_4`, `conjecture_6`) -/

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

private lemma ascFactorial_eq_prod_range (m r : ℕ) :
    m.ascFactorial r = ∏ i ∈ Finset.range r, (m + i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.ascFactorial_succ, ih, Finset.prod_range_succ, Nat.mul_comm]

private lemma oddDescendingProduct_ne_zero (m r : ℕ) : oddDescendingProduct m r ≠ 0 := by
  unfold oddDescendingProduct
  induction r with
  | zero =>
    rw [Finset.range_one, Finset.prod_singleton]
    omega
  | succ r ih =>
    rw [Finset.prod_range_succ]
    exact mul_ne_zero ih (by omega)

private lemma natCast_prod_range (f : ℕ → ℕ) (m : ℕ) :
    ((∏ i ∈ Finset.range m, f i : ℕ) : ℤ) = ∏ i ∈ Finset.range m, (f i : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Int.natCast_mul, ih]

end Helpers

theorem conjecture_1 (n : ℕ) : (n + 1) ∣ 35 * a n := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn_pos
  · exact one_dvd _
  · apply dvd_of_forall_exact_prime_pow (by omega : n + 1 ≠ 0)
    intro p e hp he1 hdvd hndvd
    by_cases hp2 : p = 2
    · subst hp2
      have hjump_e1 : denTerm n (2 ^ (e + 1)) + 1 ≤ numTerm n (2 ^ (e + 1)) := by
        let d1 := 2 ^ (e + 1)
        have hd1_eq : d1 = 2 * 2 ^ e := by dsimp [d1]; rw [pow_succ]; ring
        have _h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by omega)
        have hd1_pos : 0 < d1 := by omega
        rcases hdvd with ⟨u, hu⟩
        let half_u := u / 2
        have _hu_odd : u % 2 = 1 := by
          rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with _hu0 | hu1
          · exfalso
            apply hndvd
            have hu2 : u = 2 * half_u := by omega
            exact ⟨half_u, by rw [hu, hu2, pow_succ]; ring⟩
          · exact hu1
        have hu_dm : u = 2 * half_u + 1 := by omega
        have hn_eq : d1 * half_u + (2 ^ e - 1) = n := by
          have _h1 : n + 1 = d1 * half_u + 2 ^ e := by
            rw [hu, hu_dm, hd1_eq]; ring
          omega
        have hdiv_u : n / d1 = half_u := by
          apply nat_div_eq_of_bounds hd1_pos
          · calc half_u * d1 = d1 * half_u := by ring
              _ ≤ n := by omega
          · calc n = d1 * half_u + (2 ^ e - 1) := hn_eq.symm
              _ < d1 * half_u + d1 := by omega
              _ = (half_u + 1) * d1 := by ring
        have hm1_eq : n % d1 = 2 ^ e - 1 := by
          have hdm := Nat.div_add_mod n d1
          rw [hdiv_u] at hdm
          omega
        change denTerm n d1 + 1 ≤ numTerm n d1
        apply denTerm_lt_numTerm_of_interval hd1_pos
        rw [hm1_eq]
        rcases (by omega : e = 1 ∨ 2 ≤ e) with rfl | he2
        · left
          have _hd1_4 : d1 = 4 := rfl
          omega
        · right; left
          have _h4le : 4 ≤ 2 ^ e := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he2
          omega
      rcases (by omega : e = 1 ∨ 2 ≤ e) with rfl | he2
      · have hcard : ({2} : Finset ℕ).card = 1 := rfl
        have ha := pow_card_dvd_a Nat.prime_two {2}
          (by intro i hi; simp at hi; omega)
          (by intro i hi; simp at hi; subst hi; exact hjump_e1)
        rw [hcard] at ha
        exact dvd_mul_of_dvd_right ha 35
      · let k := Nat.log 2 (3 * n) + 1
        have h3n_lt : 3 * n < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) (3 * n)
        have h2k_le : 2 ^ k ≤ 8 * n := by
          have hlog : 2 ^ Nat.log 2 (3 * n) ≤ 3 * n := Nat.pow_log_le_self 2 (by omega)
          calc 2 ^ k = 2 ^ Nat.log 2 (3 * n) * 2 := pow_succ 2 _
            _ ≤ (3 * n) * 2 := Nat.mul_le_mul_right 2 hlog
            _ ≤ 8 * n := by omega
        have _he2_le_k : e + 2 ≤ k := by
          have _h4le : 4 ≤ 2 ^ e := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he2
          have _h2e_le : 2 ^ e ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
          have hlt_pow : 2 ^ (e + 1) < 2 ^ k := by
            rw [pow_succ]
            omega
          have _hlt_exp : e + 1 < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_pow
          omega
        have hjump_k : denTerm n (2 ^ k) + 1 ≤ numTerm n (2 ^ k) := by
          apply denTerm_lt_numTerm_of_interval (pow_pos (by omega) k)
          left
          have hmod_n : n % 2 ^ k = n := Nat.mod_eq_of_lt (by omega)
          rw [hmod_n]
          exact ⟨h2k_le, h3n_lt⟩
        let S : Finset ℕ := insert k (insert (e + 1) (Finset.Icc 3 e))
        have hk_not_mem : k ∉ insert (e + 1) (Finset.Icc 3 e) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        have he1_not_mem : e + 1 ∉ Finset.Icc 3 e := by
          simp only [Finset.mem_Icc]
          omega
        have hS_card : S.card = e := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem hk_not_mem,
              Finset.card_insert_of_notMem he1_not_mem, Nat.card_Icc]
          omega
        have ha := pow_card_dvd_a Nat.prime_two S
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            rcases hi with rfl | rfl | ⟨hi3, hie⟩
            · exact hjump_k
            · exact hjump_e1
            · apply jump_of_dvd_add_one
              · calc 8 = 2 ^ 3 := rfl
                  _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi3
              · exact dvd_trans (Nat.pow_dvd_pow 2 hie) hdvd)
        rw [hS_card] at ha
        exact dvd_mul_of_dvd_right ha 35
    · by_cases hp3 : p = 3
      · subst hp3
        have h3e_ge : 3 ≤ 3 ^ e := by
          calc 3 = 3 ^ 1 := rfl
            _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) he1
        have hm_eq : n % 3 ^ e = 3 ^ e - 1 := by
          let d := 3 ^ e
          have _hd_ge : 3 ≤ d := h3e_ge
          have hd_pos : 0 < d := by omega
          let q := n / d
          let m := n % d
          have _hm_lt : m < d := Nat.mod_lt n hd_pos
          have _hdm : d * q + m = n := Nat.div_add_mod n d
          have hdvd_d : d ∣ n + 1 := hdvd
          rcases hdvd_d with ⟨c, hc⟩
          have _hle : q < c := by
            by_contra _hge
            have : d * c ≤ d * q := Nat.mul_le_mul_left d (by omega)
            omega
          let dc := c - q
          have hc_eq : c = q + dc := by omega
          have hmc : m + 1 = d * dc := by
            have _h1 : n + 1 = d * q + d * dc := by rw [hc, hc_eq]; ring
            omega
          have hq1 : dc = 1 := by
            have hlt : d * dc < d * 2 := by omega
            have _hlt2 : dc < 2 := Nat.lt_of_mul_lt_mul_left hlt
            omega
          rw [hq1, mul_one] at hmc
          change m = d - 1
          omega
        obtain ⟨j, _hej, hjump_j⟩ := base3_escape_aux (n / 3 ^ e) n e rfl (by rw [hm_eq]; omega)
        let S : Finset ℕ := insert (j + 1) (Finset.Icc 2 e)
        have hj_not : j + 1 ∉ Finset.Icc 2 e := by simp only [Finset.mem_Icc]; omega
        have hS_card : S.card = e := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem hj_not, Nat.card_Icc]
          omega
        have ha := pow_card_dvd_a Nat.prime_three S
          (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            rcases hi with rfl | ⟨hi2, hie⟩
            · exact hjump_j
            · apply jump_of_dvd_add_one
              · calc 8 ≤ 9 := by omega
                  _ = 3 ^ 2 := rfl
                  _ ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) hi2
              · exact dvd_trans (Nat.pow_dvd_pow 3 hie) hdvd)
        rw [hS_card] at ha
        exact dvd_mul_of_dvd_right ha 35
      · by_cases hp5 : p = 5
        · subst hp5
          let S : Finset ℕ := Finset.Icc 2 e
          have hS_card : S.card = e - 1 := by dsimp [S]; rw [Nat.card_Icc]; omega
          have ha := pow_card_dvd_a (by decide : Nat.Prime 5) S
            (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
            (by
              intro i hi
              simp only [S, Finset.mem_Icc] at hi
              apply jump_of_dvd_add_one
              · calc 8 ≤ 25 := by omega
                  _ = 5 ^ 2 := rfl
                  _ ≤ 5 ^ i := Nat.pow_le_pow_right (by omega) hi.1
              · exact dvd_trans (Nat.pow_dvd_pow 5 hi.2) hdvd)
          rw [hS_card] at ha
          rcases ha with ⟨c, hc⟩
          refine ⟨7 * c, ?_⟩
          have hexp : 5 ^ e = 5 * 5 ^ (e - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ]
            ring
          rw [hc, hexp]
          ring
        · by_cases hp7 : p = 7
          · subst hp7
            let S : Finset ℕ := Finset.Icc 2 e
            have hS_card : S.card = e - 1 := by dsimp [S]; rw [Nat.card_Icc]; omega
            have ha := pow_card_dvd_a (by decide : Nat.Prime 7) S
              (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
              (by
                intro i hi
                simp only [S, Finset.mem_Icc] at hi
                apply jump_of_dvd_add_one
                · calc 8 ≤ 49 := by omega
                    _ = 7 ^ 2 := rfl
                    _ ≤ 7 ^ i := Nat.pow_le_pow_right (by omega) hi.1
                · exact dvd_trans (Nat.pow_dvd_pow 7 hi.2) hdvd)
            rw [hS_card] at ha
            rcases ha with ⟨c, hc⟩
            refine ⟨5 * c, ?_⟩
            have hexp : 7 ^ e = 7 * 7 ^ (e - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ]
              ring
            rw [hc, hexp]
            ring
          · have hp8 : 8 ≤ p := by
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
                apply jump_of_dvd_add_one
                · calc 8 ≤ p ^ 1 := by simpa using hp8
                    _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
                · exact dvd_trans (Nat.pow_dvd_pow p hi.2) hdvd)
            rw [hS_card] at ha
            exact dvd_mul_of_dvd_right ha 35

theorem conjecture_2 (n : ℕ) : (2 * n + 1) ∣ 3 * a n := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact one_dvd _
  · apply dvd_of_forall_exact_prime_pow (by omega : 2 * n + 1 ≠ 0)
    intro p e hp he1 hdvd _
    have _hp_ne_2 : p ≠ 2 := by
      intro h2
      subst h2
      have _h2d : 2 ∣ 2 * n + 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 he1) hdvd
      omega
    by_cases hp3 : p = 3
    · subst hp3
      let S : Finset ℕ := Finset.Icc 2 e
      have hS_card : S.card = e - 1 := by dsimp [S]; rw [Nat.card_Icc]; omega
      have ha := pow_card_dvd_a Nat.prime_three S
        (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
        (by
          intro i hi
          simp only [S, Finset.mem_Icc] at hi
          apply jump_of_dvd_two_mul_add_one
          · calc 5 ≤ 9 := by omega
              _ = 3 ^ 2 := rfl
              _ ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) hi.1
          · exact dvd_trans (Nat.pow_dvd_pow 3 hi.2) hdvd)
      rw [hS_card] at ha
      rcases ha with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hexp : 3 ^ e = 3 * 3 ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ]
        ring
      rw [hc, hexp]
      ring
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have _hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      let S : Finset ℕ := Finset.Icc 1 e
      have hS_card : S.card = e := by dsimp [S]; rw [Nat.card_Icc]; omega
      have ha := pow_card_dvd_a hp S
        (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
        (by
          intro i hi
          simp only [S, Finset.mem_Icc] at hi
          apply jump_of_dvd_two_mul_add_one
          · calc 5 ≤ p ^ 1 := by simpa using hp5
              _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
          · exact dvd_trans (Nat.pow_dvd_pow p hi.2) hdvd)
      rw [hS_card] at ha
      exact dvd_mul_of_dvd_right ha 3

theorem conjecture_3 (n : ℕ) : (3 * n + 1) ∣ 5 * a n := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact one_dvd _
  · apply dvd_of_forall_exact_prime_pow (by omega : 3 * n + 1 ≠ 0)
    intro p e hp he1 hdvd hndvd
    have _hp_ne_3 : p ≠ 3 := by
      intro h3
      subst h3
      have _h3d : 3 ∣ 3 * n + 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 3 he1) hdvd
      omega
    by_cases hp2 : p = 2
    · subst hp2
      rcases Nat.even_or_odd e with ⟨r, _hr⟩ | ⟨r, hr⟩
      · have he_eq : e = 2 * r := by omega
        have _hr1 : 1 ≤ r := by omega
        have hjump_top : denTerm n (2 ^ (e + 1)) + 1 ≤ numTerm n (2 ^ (e + 1)) := by
          let d := 2 ^ (e + 1)
          have hd_eq : d = 2 ^ e * 2 := by dsimp [d]; rw [pow_succ]
          have _h2e_pos : 0 < 2 ^ e := pow_pos (by omega) e
          have hd_pos : 0 < d := by omega
          let q := n / d
          let m := n % d
          have _hm_lt : m < d := Nat.mod_lt n hd_pos
          have hdm : d * q + m = n := Nat.div_add_mod n d
          rcases hdvd with ⟨u, hu⟩
          let half_u := u / 2
          have _hu_odd : u % 2 = 1 := by
            rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with _hu0 | hu1
            · exfalso
              apply hndvd
              have hu2 : u = 2 * half_u := by omega
              exact ⟨half_u, by rw [hu, hu2, pow_succ]; ring⟩
            · exact hu1
          have _h3n : 3 * n + 1 = 2 ^ e * (2 * (3 * q)) + (3 * m + 1) := by
            rw [← hdm, hd_eq]; ring
          have _hle : 2 * (3 * q) ≤ u := by
            by_contra _hgt
            have : 2 ^ e * u + 2 ^ e ≤ 2 ^ e * (2 * (3 * q)) := by
              calc 2 ^ e * u + 2 ^ e = 2 ^ e * (u + 1) := by ring
                _ ≤ 2 ^ e * (2 * (3 * q)) := Nat.mul_le_mul_left _ (by omega)
            omega
          let c := u - 2 * (3 * q)
          have hu_eq : u = 2 * (3 * q) + c := by omega
          have hmc : 3 * m + 1 = 2 ^ e * c := by
            have _h1 : 3 * n + 1 = 2 ^ e * (2 * (3 * q)) + 2 ^ e * c := by
              rw [hu, hu_eq]; ring
            omega
          have _hc_odd : c % 2 = 1 := by omega
          have _hc_lt : c < 6 := by
            have : 2 ^ e * c < 2 ^ e * 6 := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          have h2e_mod3 : 2 ^ e % 3 = 1 := by
            rw [he_eq, pow_mul]
            exact four_pow_mod_three r
          have hc_mod3 : (2 ^ e * c) % 3 = 1 := by omega
          rw [Nat.mul_mod, h2e_mod3] at hc_mod3
          have hc1 : c = 1 := by omega
          rw [hc1, mul_one] at hmc
          have _h4le : 4 ≤ 2 ^ e := by
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
          change denTerm n d + 1 ≤ numTerm n d
          apply denTerm_lt_numTerm_of_interval hd_pos
          left
          change d ≤ 8 * m ∧ 3 * m < d
          omega
        let S : Finset ℕ := insert (e + 1) (Finset.Icc 2 e)
        have hnot : e + 1 ∉ Finset.Icc 2 e := by simp only [Finset.mem_Icc]; omega
        have hS_card : S.card = e := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc]
          omega
        have ha := pow_card_dvd_a Nat.prime_two S
          (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            rcases hi with rfl | ⟨hi2, hie⟩
            · exact hjump_top
            · apply jump_of_dvd_three_mul_add_one
              · calc 4 = 2 ^ 2 := rfl
                  _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi2
              · intro h5
                have _h2d : 2 ∣ 5 := by
                  rw [← h5]
                  exact dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
                omega
              · intro h3d
                have := prime_dvd_pow Nat.prime_three h3d
                omega
              · exact dvd_trans (Nat.pow_dvd_pow 2 hie) hdvd)
        rw [hS_card] at ha
        exact dvd_mul_of_dvd_right ha 5
      · have he_eq : e = 2 * r + 1 := hr
        have hjump_top : denTerm n (2 ^ (e + 2)) + 1 ≤ numTerm n (2 ^ (e + 2)) := by
          let d := 2 ^ (e + 2)
          have hpow4 : d = 2 ^ e * 4 := by
            dsimp [d]; rw [show e + 2 = e + 1 + 1 by omega, pow_succ, pow_succ]; ring
          have _h2e_pos : 0 < 2 ^ e := pow_pos (by omega) e
          have hd_pos : 0 < d := by omega
          let q := n / d
          let m := n % d
          have _hm_lt : m < d := Nat.mod_lt n hd_pos
          have hdm : d * q + m = n := Nat.div_add_mod n d
          rcases hdvd with ⟨u, hu⟩
          let half_u := u / 2
          have _hu_odd : u % 2 = 1 := by
            rcases (by omega : u % 2 = 0 ∨ u % 2 = 1) with _hu0 | hu1
            · exfalso
              apply hndvd
              have hu2 : u = 2 * half_u := by omega
              exact ⟨half_u, by rw [hu, hu2, pow_succ]; ring⟩
            · exact hu1
          have _h3n : 3 * n + 1 = 2 ^ e * (4 * (3 * q)) + (3 * m + 1) := by
            rw [← hdm, hpow4]; ring
          have _hle : 4 * (3 * q) ≤ u := by
            by_contra _hgt
            have : 2 ^ e * u + 2 ^ e ≤ 2 ^ e * (4 * (3 * q)) := by
              calc 2 ^ e * u + 2 ^ e = 2 ^ e * (u + 1) := by ring
                _ ≤ 2 ^ e * (4 * (3 * q)) := Nat.mul_le_mul_left _ (by omega)
            omega
          let c := u - 4 * (3 * q)
          have hu_eq : u = 4 * (3 * q) + c := by omega
          have hmc : 3 * m + 1 = 2 ^ e * c := by
            have _h1 : 3 * n + 1 = 2 ^ e * (4 * (3 * q)) + 2 ^ e * c := by
              rw [hu, hu_eq]; ring
            omega
          have _hc_odd : c % 2 = 1 := by omega
          have _hc_lt : c < 12 := by
            have : 2 ^ e * c < 2 ^ e * 12 := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          have h2e_mod3 : 2 ^ e % 3 = 2 := by
            rw [he_eq, pow_succ, pow_mul, Nat.mul_mod]
            change 4 ^ r % 3 * (2 % 3) % 3 = 2
            rw [four_pow_mod_three]
          have hc_mod3 : (2 ^ e * c) % 3 = 1 := by omega
          rw [Nat.mul_mod, h2e_mod3] at hc_mod3
          have _h2le : 2 ≤ 2 ^ e := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) he1
          change denTerm n d + 1 ≤ numTerm n d
          apply denTerm_lt_numTerm_of_interval hd_pos
          rcases (by omega : c = 5 ∨ c = 11) with hc5 | hc11
          · rw [hc5] at hmc
            right; left
            change 3 * d ≤ 8 * m ∧ 2 * m < d
            omega
          · rw [hc11] at hmc
            right; right; right
            change 7 * d ≤ 8 * m
            omega
        let S : Finset ℕ := insert (e + 2) (Finset.Icc 2 e)
        have hnot : e + 2 ∉ Finset.Icc 2 e := by simp only [Finset.mem_Icc]; omega
        have hS_card : S.card = e := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem hnot, Nat.card_Icc]
          omega
        have ha := pow_card_dvd_a Nat.prime_two S
          (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
            rcases hi with rfl | ⟨hi2, hie⟩
            · exact hjump_top
            · apply jump_of_dvd_three_mul_add_one
              · calc 4 = 2 ^ 2 := rfl
                  _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi2
              · intro h5
                have _h2d : 2 ∣ 5 := by
                  rw [← h5]
                  exact dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
                omega
              · intro h3d
                have := prime_dvd_pow Nat.prime_three h3d
                omega
              · exact dvd_trans (Nat.pow_dvd_pow 2 hie) hdvd)
        rw [hS_card] at ha
        exact dvd_mul_of_dvd_right ha 5
    · by_cases hp5 : p = 5
      · subst hp5
        let S : Finset ℕ := Finset.Icc 2 e
        have hS_card : S.card = e - 1 := by dsimp [S]; rw [Nat.card_Icc]; omega
        have ha := pow_card_dvd_a (by decide : Nat.Prime 5) S
          (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
          (by
            intro i hi
            simp only [S, Finset.mem_Icc] at hi
            apply jump_of_dvd_three_mul_add_one
            · calc 4 ≤ 25 := by omega
                _ = 5 ^ 2 := rfl
                _ ≤ 5 ^ i := Nat.pow_le_pow_right (by omega) hi.1
            · intro _h5
              have : 25 ≤ 5 ^ i := by
                calc 25 = 5 ^ 2 := rfl
                  _ ≤ 5 ^ i := Nat.pow_le_pow_right (by omega) hi.1
              omega
            · intro h3d
              have := prime_dvd_pow Nat.prime_three h3d
              omega
            · exact dvd_trans (Nat.pow_dvd_pow 5 hi.2) hdvd)
        rw [hS_card] at ha
        rcases ha with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hexp : 5 ^ e = 5 * 5 ^ (e - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ]
          ring
        rw [hc, hexp]
        ring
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
            have _hpi7 : 7 ≤ p ^ i := by
              calc 7 ≤ p ^ 1 := by simpa using hp7
                _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
            apply jump_of_dvd_three_mul_add_one (by omega) (by omega)
            · intro h3d
              have h3p := prime_dvd_pow Nat.prime_three h3d
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
              omega
            · exact dvd_trans (Nat.pow_dvd_pow p hi.2) hdvd)
        rw [hS_card] at ha
        exact dvd_mul_of_dvd_right ha 5

theorem conjecture_4 (k r : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) (hr : 1 ≤ r) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, (k * n + 1).ascFactorial r ∣ C * a n := by
  classical
  let M : ℕ := 8 * r
  let C : ℕ := M.factorial ^ (r * M)
  have hC_pos : 0 < C := pow_pos (Nat.factorial_pos M) (r * M)
  refine ⟨C, hC_pos, fun n => ?_⟩
  rcases a_pos_and_vp_eq n with ⟨ha_pos, ha_vp⟩
  have hprod_eq : (k * n + 1).ascFactorial r = ∏ i ∈ Finset.range r, (k * n + (i + 1)) := by
    rw [ascFactorial_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => by omega
  have hlhs_pos : 0 < (k * n + 1).ascFactorial r := by
    rw [hprod_eq]
    exact prod_pos_nat _ _ fun i _ => by omega
  refine dvd_of_forall_vp_le _ _ hlhs_pos (Nat.mul_pos hC_pos ha_pos) fun p hp => ?_
  set b : ℕ := 8 * n + r + 1
  have _hb_top : 8 * n + r < p ^ b := lt_prime_pow_succ hp (8 * n + r)
  have hk_le : k ≤ 3 := by rcases hk with rfl | rfl | rfl <;> omega
  have _hkn_le : k * n ≤ 3 * n := Nat.mul_le_mul_right n hk_le
  rw [vp_mul hp hC_pos ha_pos, ha_vp p b hp (by omega), hprod_eq,
    vp_prod (Finset.range r) (fun i => k * n + (i + 1)) hp (fun i _ => by omega)]
  have hlhs_sum :
      (∑ i ∈ Finset.range r, vp p (k * n + (i + 1))) =
      ∑ s ∈ Finset.Ico 1 b,
        (∑ i ∈ Finset.range r, if p ^ s ∣ k * n + (i + 1) then 1 else 0) := by
    have hterm : ∀ i ∈ Finset.range r,
        vp p (k * n + (i + 1)) =
        ∑ s ∈ Finset.Ico 1 b, (if p ^ s ∣ k * n + (i + 1) then 1 else 0) := by
      intro i hi
      have _hi_lt : i < r := Finset.mem_range.mp hi
      exact vp_eq_sum_Ico b hp (by omega) (by omega)
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [hlhs_sum]
  set c : ℕ → ℕ := fun s => ∑ i ∈ Finset.range r, if p ^ s ∣ k * n + (i + 1) then 1 else 0
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 b) (fun s => p ^ s ≤ M) c).symm
  rw [hsplit]
  have hsmall : (∑ s ∈ (Finset.Ico 1 b).filter (fun s => p ^ s ≤ M), c s) ≤ vp p C := by
    refine small_prime_powers_le_vp_const hp c fun s => ?_
    calc c s ≤ ∑ _i ∈ Finset.range r, (1 : ℕ) := by
          refine sum_le_sum_nat _ _ _ fun i _ => ?_
          by_cases hd : p ^ s ∣ k * n + (i + 1) <;> simp [hd]
      _ = r := by simp
  have hlarge : (∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ M), c s) ≤
      ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) := by
    calc (∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ M), c s)
        ≤ ∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ M), delta n (p ^ s) := by
          refine sum_le_sum_nat _ _ _ fun s hs => ?_
          have _hqM : M < p ^ s := by
            simp only [Finset.mem_filter] at hs; omega
          set q := p ^ s
          refine sum_ite_le_of_subsingleton (Finset.range r) (fun i => q ∣ k * n + (i + 1))
            (d := delta n q) ?_ ?_
          · intro i₀ hi₀ i₁ hi₁ ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩
            have _hi₀' : i₀ < r := Finset.mem_range.mp hi₀
            have _hi₁' : i₁ < r := Finset.mem_range.mp hi₁
            by_contra hne
            rcases (by omega : i₀ < i₁ ∨ i₁ < i₀) with _hlt | _hlt
            · have hdlt : d₀ + 1 ≤ d₁ := by
                by_contra _hge
                have := Nat.mul_le_mul_left q (show d₁ ≤ d₀ by omega)
                omega
              have := Nat.mul_le_mul_left q hdlt
              rw [Nat.mul_add, Nat.mul_one] at this
              omega
            · have hdlt : d₁ + 1 ≤ d₀ := by
                by_contra _hge
                have := Nat.mul_le_mul_left q (show d₀ ≤ d₁ by omega)
                omega
              have := Nat.mul_le_mul_left q hdlt
              rw [Nat.mul_add, Nat.mul_one] at this
              omega
          · intro i hi ⟨d, hd⟩
            have _hi' : i < r := Finset.mem_range.mp hi
            set j := i + 1
            set u := n % q
            have hq_pos : 0 < q := by omega
            have _hu_lt : u < q := Nat.mod_lt n hq_pos
            have hdm := Nat.div_add_mod n q
            have _hexp : q * (k * (n / q)) + (k * u + j) = q * d := by
              calc q * (k * (n / q)) + (k * u + j)
                  = k * (q * (n / q) + u) + j := by ring
                _ = k * n + j := by rw [hdm]
                _ = q * d := hd
            have _hd_gt : k * (n / q) + 1 ≤ d := by
              by_contra _hle
              have := Nat.mul_le_mul_left q (show d ≤ k * (n / q) by omega)
              omega
            set t := d - k * (n / q)
            have _ht_pos : 1 ≤ t := by omega
            have ht_eq : k * u + j = q * t := by
              have _hsub : q * d = q * (k * (n / q)) + q * t := by
                rw [← Nat.mul_add, show k * (n / q) + t = d by omega]
              omega
            have _ht_le_k : t ≤ k := by
              by_contra _hgt
              have hkt : k + 1 ≤ t := by omega
              have _hmul_t := Nat.mul_le_mul_left q hkt
              have _hku : k * u + j < q * (k + 1) := by
                rcases hk with rfl | rfl | rfl <;> (rw [Nat.mul_add, Nat.mul_one]; omega)
              omega
            refine delta_jump hq_pos ?_
            rcases hk with rfl | rfl | rfl
            · have ht1 : t = 1 := by omega
              rw [ht1] at ht_eq
              omega
            · rcases (by omega : t = 1 ∨ t = 2) with ht | ht <;> (rw [ht] at ht_eq; omega)
            · rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with ht | ht | ht <;> (rw [ht] at ht_eq; omega)
      _ ≤ ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) :=
          sum_le_sum_subset_nat _ (Finset.filter_subset _ _)
  exact Nat.add_le_add hsmall hlarge

theorem conjecture_5 (n : ℕ) : ((8 * n : ℤ) - 1) ∣ (a n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨-(a 0 : ℤ), ?_⟩
    ring
  · have hcast : ((8 * n : ℤ) - 1) = ((8 * n - 1 : ℕ) : ℤ) := by omega
    rw [hcast]
    apply Int.ofNat_dvd.mpr
    apply dvd_of_forall_exact_prime_pow (by omega : 8 * n - 1 ≠ 0)
    intro p e hp he1 hdvd _
    have _hp_ne_2 : p ≠ 2 := by
      intro h2
      subst h2
      have _h2d : 2 ∣ 8 * n - 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 he1) hdvd
      omega
    have hp_odd_pow : ∀ i : ℕ, p ^ i % 2 = 1 := by
      intro i
      rcases (by omega : p ^ i % 2 = 0 ∨ p ^ i % 2 = 1) with h0 | h1
      · exfalso
        have h2d : 2 ∣ p ^ i := Nat.dvd_of_mod_eq_zero h0
        have h2p := prime_dvd_pow Nat.prime_two h2d
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
        omega
      · exact h1
    by_cases hp3 : p = 3
    · subst hp3
      have hm_inv : 3 * 3 ^ e ≤ 8 * (n % 3 ^ e) := by
        let d := 3 ^ e
        have _h3e_ge : 3 ≤ d := by
          calc 3 = 3 ^ 1 := rfl
            _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) he1
        have hd_pos : 0 < d := by omega
        let q := n / d
        let m := n % d
        have _hm_lt : m < d := Nat.mod_lt n hd_pos
        have hdm : d * q + m = n := Nat.div_add_mod n d
        have hdvd_d : d ∣ 8 * n - 1 := hdvd
        rcases hdvd_d with ⟨c, hc⟩
        have _hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · exfalso
            have h8n : 8 * n = d * (8 * q) := by rw [← hdm, hm0]; ring
            have _hle : c < 8 * q := by
              by_contra _hge
              have : d * (8 * q) ≤ d * c := Nat.mul_le_mul_left d (by omega)
              omega
            let dq := 8 * q - c
            have h8q_eq : 8 * q = c + dq := by omega
            have hd1 : d * dq = 1 := by
              have _h1 : 8 * n = d * c + d * dq := by rw [h8n, h8q_eq]; ring
              omega
            have : d ≤ 1 := Nat.le_of_dvd (by omega) ⟨dq, hd1.symm⟩
            omega
          · exact hmp
        have _h8n : 8 * n = d * (8 * q) + 8 * m := by rw [← hdm]; ring
        have _hle : 8 * q ≤ c := by
          by_contra _hgt
          have : d * c + d ≤ d * (8 * q) := by
            calc d * c + d = d * (c + 1) := by ring
              _ ≤ d * (8 * q) := Nat.mul_le_mul_left d (by omega)
          omega
        let t := c - 8 * q
        have hc_eq : c = 8 * q + t := by omega
        have hmc : 8 * m = d * t + 1 := by
          have _h1 : 8 * n - 1 = d * (8 * q) + d * t := by rw [hc, hc_eq]; ring
          omega
        have _ht_lt : t < 8 := Nat.lt_of_mul_lt_mul_left (a := d) (by omega)
        have hdt8 : (d * t) % 8 = 7 := by omega
        rw [Nat.mul_mod] at hdt8
        rcases three_pow_mod_eight e with h38 | h38
        · change d % 8 = 1 at h38
          rw [h38] at hdt8
          have ht7 : t = 7 := by omega
          rw [ht7] at hmc
          change 3 * d ≤ 8 * m
          omega
        · change d % 8 = 3 at h38
          rw [h38] at hdt8
          have ht5 : t = 5 := by omega
          rw [ht5] at hmc
          change 3 * d ≤ 8 * m
          omega
      obtain ⟨j, _hej, hjump_j⟩ := base3_escape_aux (n / 3 ^ e) n e rfl hm_inv
      let S : Finset ℕ := insert (j + 1) (Finset.Icc 2 e)
      have hj_not : j + 1 ∉ Finset.Icc 2 e := by simp only [Finset.mem_Icc]; omega
      have hS_card : S.card = e := by
        dsimp [S]
        rw [Finset.card_insert_of_notMem hj_not, Nat.card_Icc]
        omega
      have ha := pow_card_dvd_a Nat.prime_three S
        (by intro i hi; simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi; omega)
        (by
          intro i hi
          simp only [S, Finset.mem_insert, Finset.mem_Icc] at hi
          rcases hi with rfl | ⟨hi2, hie⟩
          · exact hjump_j
          · apply jump_of_dvd_eight_mul_sub_one hn_pos
            · calc 5 ≤ 9 := by omega
                _ = 3 ^ 2 := rfl
                _ ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) hi2
            · exact hp_odd_pow i
            · exact dvd_trans (Nat.pow_dvd_pow 3 hie) hdvd)
      rwa [hS_card] at ha
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have _hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      let S : Finset ℕ := Finset.Icc 1 e
      have hS_card : S.card = e := by dsimp [S]; rw [Nat.card_Icc]; omega
      have ha := pow_card_dvd_a hp S
        (by intro i hi; simp only [S, Finset.mem_Icc] at hi; omega)
        (by
          intro i hi
          simp only [S, Finset.mem_Icc] at hi
          apply jump_of_dvd_eight_mul_sub_one hn_pos
          · calc 5 ≤ p ^ 1 := by simpa using hp5
              _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos hi.1
          · exact hp_odd_pow i
          · exact dvd_trans (Nat.pow_dvd_pow p hi.2) hdvd)
      rwa [hS_card] at ha

theorem conjecture_6 (r : ℕ) :
    ∃ K : ℤ, 0 < K ∧ ∀ n : ℕ, oddDescendingProduct n r ∣ (a n : ℤ) * K := by
  classical
  let M : ℕ := 8 * (r + 1)
  let K₁ : ℕ := M.factorial ^ ((r + 1) * M)
  let K₂ : ℕ := ∏ m ∈ Finset.range (r + 1), (oddDescendingProduct m r).natAbs
  let K_nat : ℕ := K₁ * K₂
  have hK₁_pos : 0 < K₁ := pow_pos (Nat.factorial_pos M) ((r + 1) * M)
  have hK₂_pos : 0 < K₂ :=
    prod_pos_nat _ _ fun m _ => Int.natAbs_pos.mpr (oddDescendingProduct_ne_zero m r)
  have hK_pos : 0 < K_nat := Nat.mul_pos hK₁_pos hK₂_pos
  refine ⟨(K_nat : ℤ), Int.natCast_pos.mpr hK_pos, fun n => ?_⟩
  by_cases hsmall_n : n < r + 1
  · have hdvd_K₂ : (oddDescendingProduct n r).natAbs ∣ K₂ :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hsmall_n)
    have hdvd_Knat : (oddDescendingProduct n r).natAbs ∣ K_nat :=
      dvd_mul_of_dvd_right hdvd_K₂ K₁
    have hdvd_int : ((oddDescendingProduct n r).natAbs : ℤ) ∣ (K_nat : ℤ) :=
      Int.ofNat_dvd.mpr hdvd_Knat
    have hself_dvd : oddDescendingProduct n r ∣ ((oddDescendingProduct n r).natAbs : ℤ) := by
      rcases Int.natAbs_eq (oddDescendingProduct n r) with _h | _h
      · exact ⟨1, by omega⟩
      · exact ⟨-1, by omega⟩
    exact dvd_mul_of_dvd_right (dvd_trans hself_dvd hdvd_int) (a n : ℤ)
  · have _hn_ge : r + 1 ≤ n := by omega
    set P_nat : ℕ := ∏ i ∈ Finset.range (r + 1), (8 * n - (2 * i + 1))
    have hP_cast : oddDescendingProduct n r = (P_nat : ℤ) := by
      unfold oddDescendingProduct P_nat
      rw [natCast_prod_range]
      refine Finset.prod_congr rfl fun i hi => ?_
      have _hi_lt : i < r + 1 := Finset.mem_range.mp hi
      have hle : 2 * i + 1 ≤ 8 * n := by omega
      rw [Nat.cast_sub hle]
      simp
    suffices hdvd_nat : P_nat ∣ K₁ * a n by
      have hdvd_full : P_nat ∣ a n * K_nat := by
        rcases hdvd_nat with ⟨u, hu⟩
        refine ⟨u * K₂, ?_⟩
        calc a n * K_nat = (K₁ * a n) * K₂ := by dsimp [K_nat]; ring
          _ = (P_nat * u) * K₂ := by rw [hu]
          _ = P_nat * (u * K₂) := by ring
      rw [hP_cast, ← Int.natCast_mul]
      exact Int.ofNat_dvd.mpr hdvd_full
    rcases a_pos_and_vp_eq n with ⟨ha_pos, ha_vp⟩
    have hP_pos : 0 < P_nat := by
      refine prod_pos_nat _ _ fun i hi => ?_
      have := Finset.mem_range.mp hi
      omega
    refine dvd_of_forall_vp_le _ _ hP_pos (Nat.mul_pos hK₁_pos ha_pos) fun p hp => ?_
    set b : ℕ := 8 * n + 1
    have hb_top : 8 * n < p ^ b := lt_prime_pow_succ hp (8 * n)
    rw [vp_mul hp hK₁_pos ha_pos, ha_vp p b hp hb_top,
      vp_prod (Finset.range (r + 1)) (fun i => 8 * n - (2 * i + 1)) hp
        (fun i hi => by have := Finset.mem_range.mp hi; omega)]
    have hlhs_sum :
        (∑ i ∈ Finset.range (r + 1), vp p (8 * n - (2 * i + 1))) =
        ∑ s ∈ Finset.Ico 1 b,
          (∑ i ∈ Finset.range (r + 1), if p ^ s ∣ 8 * n - (2 * i + 1) then 1 else 0) := by
      have hterm : ∀ i ∈ Finset.range (r + 1),
          vp p (8 * n - (2 * i + 1)) =
          ∑ s ∈ Finset.Ico 1 b, (if p ^ s ∣ 8 * n - (2 * i + 1) then 1 else 0) := by
        intro i hi
        have := Finset.mem_range.mp hi
        exact vp_eq_sum_Ico b hp (by omega) (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    rw [hlhs_sum]
    set c : ℕ → ℕ := fun s =>
      ∑ i ∈ Finset.range (r + 1), if p ^ s ∣ 8 * n - (2 * i + 1) then 1 else 0
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 b) (fun s => p ^ s ≤ M) c).symm
    rw [hsplit]
    have hsmall : (∑ s ∈ (Finset.Ico 1 b).filter (fun s => p ^ s ≤ M), c s) ≤ vp p K₁ := by
      refine small_prime_powers_le_vp_const hp c fun s => ?_
      calc c s ≤ ∑ _i ∈ Finset.range (r + 1), (1 : ℕ) := by
            refine sum_le_sum_nat _ _ _ fun i _ => ?_
            by_cases hd : p ^ s ∣ 8 * n - (2 * i + 1) <;> simp [hd]
        _ = r + 1 := by simp
    have hlarge : (∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ M), c s) ≤
        ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) := by
      calc (∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ M), c s)
          ≤ ∑ s ∈ (Finset.Ico 1 b).filter (fun s => ¬ p ^ s ≤ M), delta n (p ^ s) := by
            refine sum_le_sum_nat _ _ _ fun s hs => ?_
            have _hqM : M < p ^ s := by
              simp only [Finset.mem_filter] at hs; omega
            set q := p ^ s
            refine sum_ite_le_of_subsingleton (Finset.range (r + 1))
              (fun i => q ∣ 8 * n - (2 * i + 1)) (d := delta n q) ?_ ?_
            · intro i₀ hi₀ i₁ hi₁ ⟨d₀, hd₀⟩ ⟨d₁, hd₁⟩
              have _hi₀' : i₀ < r + 1 := Finset.mem_range.mp hi₀
              have _hi₁' : i₁ < r + 1 := Finset.mem_range.mp hi₁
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
            · intro i hi ⟨d, hd⟩
              have _hi' : i < r + 1 := Finset.mem_range.mp hi
              set w := 2 * i + 1
              set u := n % q
              have hq_pos : 0 < q := by omega
              have _hu_lt : u < q := Nat.mod_lt n hq_pos
              have hdm := Nat.div_add_mod n q
              have _h8n : 8 * n = q * (8 * (n / q)) + 8 * u := by
                calc 8 * n = 8 * (q * (n / q) + u) := by rw [hdm]
                  _ = q * (8 * (n / q)) + 8 * u := by ring
              have _hw_le_8u : w ≤ 8 * u := by
                by_contra _hlt
                have hd_lt : d + 1 ≤ 8 * (n / q) := by
                  by_contra _hge
                  have := Nat.mul_le_mul_left q (show 8 * (n / q) ≤ d by omega)
                  omega
                have := Nat.mul_le_mul_left q hd_lt
                rw [Nat.mul_add, Nat.mul_one] at this
                omega
              have _hd_gt : 8 * (n / q) + 1 ≤ d := by
                by_contra _hle
                have := Nat.mul_le_mul_left q (show d ≤ 8 * (n / q) by omega)
                omega
              set t := d - 8 * (n / q)
              have _ht_pos : 1 ≤ t := by omega
              have ht_eq : 8 * u = q * t + w := by
                have _hsub : q * d = q * (8 * (n / q)) + q * t := by
                  rw [← Nat.mul_add, show 8 * (n / q) + t = d by omega]
                omega
              have _ht_le : t ≤ 7 := by
                by_contra _hgt
                have ht8 : 8 ≤ t := by omega
                have := Nat.mul_le_mul_left q ht8
                omega
              refine delta_jump hq_pos ?_
              rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) with
                ht | ht | ht | ht | ht | ht | ht <;> (rw [ht] at ht_eq; omega)
        _ ≤ ∑ s ∈ Finset.Ico 1 b, delta n (p ^ s) :=
            sum_le_sum_subset_nat _ (Finset.filter_subset _ _)
    exact Nat.add_le_add hsmall hlarge

end OeisA211420

#print axioms OeisA211420.conjecture_1
#print axioms OeisA211420.conjecture_2
#print axioms OeisA211420.conjecture_3
#print axioms OeisA211420.conjecture_4
#print axioms OeisA211420.conjecture_5
#print axioms OeisA211420.conjecture_6
