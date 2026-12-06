/-
Copyright 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)
SPDX-License-Identifier: Apache-2.0

Self-contained Mathlib4 proof of `Erdos141.erdos_141.variants.first_cases` (3 <= k <= 10)
under default compiler options and kernel rfl, 388-node Pratt-DAG, and 1,872/1,881 explicit divisors
(51 Pollard-Brent + 11 Montgomery ECM up to 62 bits) + 9 Fermat base-2 composite certificates.
Finite boolean steps reduce via kernel `rfl` on radix-256 `powMod256 40`.
-/
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

def Set.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

namespace Erdos141

def Set.IsPrimeProgressionOfLength (s : Set ℕ) (l : ℕ∞) : Prop :=
    ∃ a, ENat.card s = l ∧ s = {(a + n).nth Nat.Prime | (n : ℕ) (_ : n < l)}

open Nat Erdos141

def Set.IsAPAndPrimeProgressionOfLength (s : Set ℕ) (l : ℕ) :=
   s.IsAPOfLength l ∧ s.IsPrimeProgressionOfLength l

private def bound320 : ℕ := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576

private lemma bound320_eq : bound320 = 256 ^ 40 := rfl

private def sq8 (b m : ℕ) : ℕ := ((b ^ 16 % m) ^ 16) % m

private def powByte (b r m : ℕ) : ℕ := ((b ^ (r % 16) % m) * (((b ^ 16 % m) ^ (r / 16)) % m)) % m

private lemma sq8_modEq (b m : ℕ) : sq8 b m ≡ b ^ 256 [MOD m] := by
  unfold sq8
  have h16 : b ^ 16 % m ≡ b ^ 16 [MOD m] := Nat.mod_modEq _ _
  have h256 : (b ^ 16 % m) ^ 16 ≡ (b ^ 16) ^ 16 [MOD m] := h16.pow 16
  exact (Nat.mod_modEq _ _).trans (by simpa [← pow_mul] using h256)

private lemma powByte_modEq (b r m : ℕ) : powByte b r m ≡ b ^ r [MOD m] := by
  unfold powByte
  have h1 : b ^ (r % 16) % m ≡ b ^ (r % 16) [MOD m] := Nat.mod_modEq _ _
  have h2 : ((b ^ 16 % m) ^ (r / 16)) % m ≡ (b ^ 16) ^ (r / 16) [MOD m] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq (b ^ 16) m).pow (r / 16))
  have hm := (Nat.mod_modEq _ _).trans (h1.mul h2)
  have hr : r = r % 16 + 16 * (r / 16) := by omega
  conv_rhs => rw [hr, pow_add, pow_mul]
  exact hm

private def powMod256 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, e, m, acc =>
    match e == 0 with
    | true => acc % m
    | false => powMod256 fuel (sq8 b m) (e / 256) m ((acc * powByte b (e % 256) m) % m)

private def powMod (b e m : ℕ) : ℕ := powMod256 40 (b % m) e m 1

private lemma powMod256_eq : ∀ (fuel b e m acc : ℕ), e < 256 ^ fuel →
    powMod256 fuel b e m acc = (acc * b ^ e) % m
  | 0, _, e, m, acc, hlt => by
    have he : e = 0 := by omega
    subst he; simp [powMod256]
  | fuel + 1, b, e, m, acc, hlt => by
    simp only [powMod256]
    by_cases he : e = 0
    · subst he; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he
      rw [hbeq0]; dsimp only
      have hdiv : e / 256 < 256 ^ fuel := by rw [pow_succ'] at hlt; omega
      rw [powMod256_eq fuel _ _ _ _ hdiv]
      have heq : e = 256 * (e / 256) + e % 256 := by omega
      conv_rhs => rw [heq, pow_add, pow_mul]
      have hacc : (acc * powByte b (e % 256) m) % m ≡ acc * b ^ (e % 256) [MOD m] :=
        (Nat.mod_modEq _ _).trans ((Nat.ModEq.refl acc).mul (powByte_modEq b (e % 256) m))
      have hbase : (sq8 b m) ^ (e / 256) ≡ (b ^ 256) ^ (e / 256) [MOD m] :=
        (sq8_modEq b m).pow (e / 256)
      have hmul := hacc.mul hbase
      change ((acc * powByte b (e % 256) m) % m * (sq8 b m) ^ (e / 256)) % m =
        (acc * ((b ^ 256) ^ (e / 256) * b ^ (e % 256))) % m
      rw [hmul]
      congr 1; ring

private lemma powMod_eq (b e m : ℕ) (he : e < bound320) : powMod b e m = b ^ e % m := by
  rw [bound320_eq] at he
  unfold powMod
  rw [powMod256_eq 40 _ _ _ _ he]
  have h : (b % m) ^ e ≡ b ^ e [MOD m] := (Nat.mod_modEq b m).pow e
  simpa [Nat.ModEq] using (Nat.ModEq.refl 1).mul h

private def prodFactorsPlain : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodFactorsPlain rest

private def checkFactorOrders (p a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, e) :: rest =>
    (Nat.ble 2 q) && (Nat.ble 1 e) && (powMod a ((p - 1) / q) p != 1) && checkFactorOrders p a rest

private def verifyPrattStep (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  (Nat.ble 3 p) && (Nat.ble (p + 1) bound320) && (prodFactorsPlain factors == p - 1) &&
  (powMod a (p - 1) p == 1) && checkFactorOrders p a factors

private inductive AllPrimeFirst : List (ℕ × ℕ) → Prop
  | nil : AllPrimeFirst []
  | cons {q e : ℕ} {tl : List (ℕ × ℕ)} : Nat.Prime q → AllPrimeFirst tl → AllPrimeFirst ((q, e) :: tl)

private lemma allPrimeFirst_mem {fs : List (ℕ × ℕ)} (h : AllPrimeFirst fs) :
    ∀ x ∈ fs, Nat.Prime x.1 := by
  induction h with
  | nil => intro x hx; simp at hx
  | cons hq _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | htl
    · exact hq
    · exact ih x htl

private lemma checkFactorOrders_mem {p a : ℕ} {fs : List (ℕ × ℕ)}
    (h : checkFactorOrders p a fs = true) {q e : ℕ} (hmem : (q, e) ∈ fs) :
    q ≥ 2 ∧ e ≥ 1 ∧ powMod a ((p - 1) / q) p ≠ 1 := by
  induction fs with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨q', e'⟩
    simp only [checkFactorOrders, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne] at h
    rcases List.mem_cons.1 hmem with heq | htl
    · cases heq; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 htl

private lemma dvd_prodFactorsPlain_of_prime_dvd {q : ℕ} (hq : Nat.Prime q) :
    ∀ {fs : List (ℕ × ℕ)}, (∀ x ∈ fs, Nat.Prime x.1) → q ∣ prodFactorsPlain fs → ∃ x ∈ fs, x.1 = q
  | [], _, hdvd => by simp [prodFactorsPlain] at hdvd; exact absurd hdvd hq.ne_one
  | (r, e) :: rest, hall, hdvd => by
    simp only [prodFactorsPlain] at hdvd
    rcases hq.dvd_mul.1 hdvd with h1 | h2
    · have hqr := hq.dvd_of_dvd_pow h1
      have hrp : Nat.Prime r := hall (r, e) (by simp)
      exact ⟨(r, e), by simp, ((Nat.prime_dvd_prime_iff_eq hq hrp).1 hqr).symm⟩
    · rcases dvd_prodFactorsPlain_of_prime_dvd hq (fun x hx => hall x (by simp [hx])) h2 with ⟨x, hx, hxq⟩
      exact ⟨x, by simp [hx], hxq⟩

private lemma powMod_eq_one_coprime {a e p : ℕ} (he : e ≥ 1) (he320 : e < bound320) (h : powMod a e p = 1) :
    Nat.Coprime a p := by
  rw [powMod_eq _ _ _ he320] at h
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd a p
  have hd1 : d ∣ a := Nat.gcd_dvd_left a p
  have hd2 : d ∣ p := Nat.gcd_dvd_right a p
  have hd_pow : d ∣ a ^ e := dvd_trans hd1 (dvd_pow_self a (by omega))
  have hd_mod : d ∣ a ^ e % p := (Nat.dvd_mod_iff hd2).2 hd_pow
  rw [h] at hd_mod
  exact Nat.eq_one_of_dvd_one hd_mod

private theorem verifyPrattStep_sound (p a : ℕ) (factors : List (ℕ × ℕ))
    (hver : verifyPrattStep p a factors = true)
    (hall : AllPrimeFirst factors) : Nat.Prime p := by
  have hmem_prime : ∀ x ∈ factors, Nat.Prime x.1 := allPrimeFirst_mem hall
  simp only [verifyPrattStep, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hver
  rcases hver with ⟨⟨⟨⟨hp_gt2, hp320⟩, hprod⟩, hpow1⟩, hfacs⟩
  have hp_lt : p < bound320 := by omega
  have : NeZero p := ⟨by omega⟩
  have hcop : Nat.Coprime a p := powMod_eq_one_coprime (by omega) (by omega) hpow1
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (p - 1) = 1 := by
    ext
    simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
    rw [powMod_eq _ _ _ (by omega)] at hpow1
    simp [Nat.ModEq, hpow1, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    have hord_pos : 0 < orderOf u := orderOf_pos u
    have hq_gt : 1 < (p - 1) / orderOf u := by rw [Nat.lt_div_iff_mul_lt' hord_dvd]; omega
    let q := Nat.minFac ((p - 1) / orderOf u)
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ (p - 1) / orderOf u := Nat.minFac_dvd _
    have hq_dvd_prod : q ∣ prodFactorsPlain factors := by
      rw [hprod]; exact dvd_trans hq_dvd (Nat.div_dvd_of_dvd hord_dvd)
    rcases dvd_prodFactorsPlain_of_prime_dvd hq_prime hmem_prime hq_dvd_prod with ⟨⟨q', e'⟩, hx, hxq⟩
    simp only at hxq; subst hxq
    have hfx := checkFactorOrders_mem hfacs hx
    have hord_dvd_div : orderOf u ∣ (p - 1) / q := by
      rcases hord_dvd with ⟨k, hk⟩
      have hk' : k = (p - 1) / orderOf u := by rw [hk, Nat.mul_div_cancel_left _ hord_pos]
      rw [← hk'] at hq_dvd
      rcases hq_dvd with ⟨m, hm⟩
      rw [hm] at hk
      have hpm1 : p - 1 = q * (orderOf u * m) := by rw [hk]; ring
      rw [hpm1, Nat.mul_div_cancel_left _ hq_prime.pos]
      exact dvd_mul_right _ _
    have hu_div : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.1 hord_dvd_div
    have hval : ((u ^ ((p - 1) / q) : (ZMod p)ˣ) : ZMod p) = 1 := by rw [hu_div]; simp
    simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at hval
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff] at hval
    simp only [Nat.ModEq] at hval
    rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hval
    rw [powMod_eq _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hfx
    exact hfx.2.2 hval
  have hcard : p - 1 ∣ Fintype.card (ZMod p)ˣ := by rw [← hord_eq]; exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient] at hcard
  have htot_lt : Nat.totient p < p := Nat.totient_lt p (by omega)
  have htot_pos : 0 < Nat.totient p := Nat.totient_pos.2 (by omega)
  have htot_eq : Nat.totient p = p - 1 := le_antisymm (by omega) (Nat.le_of_dvd htot_pos hcard)
  exact (Nat.totient_eq_iff_prime (by omega)).1 htot_eq

private lemma lp_0 : Nat.Prime 3 := verifyPrattStep_sound 3 2 [(2, 1)] rfl (.cons Nat.prime_two .nil)
private lemma lp_1 : Nat.Prime 5 := verifyPrattStep_sound 5 2 [(2, 2)] rfl (.cons Nat.prime_two .nil)
private lemma lp_2 : Nat.Prime 7 := verifyPrattStep_sound 7 3 [(2, 1), (3, 1)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_3 : Nat.Prime 11 := verifyPrattStep_sound 11 2 [(2, 1), (5, 1)] rfl (.cons Nat.prime_two (.cons lp_1 .nil))
private lemma lp_4 : Nat.Prime 13 := verifyPrattStep_sound 13 2 [(2, 2), (3, 1)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_5 : Nat.Prime 17 := verifyPrattStep_sound 17 3 [(2, 4)] rfl (.cons Nat.prime_two .nil)
private lemma lp_6 : Nat.Prime 19 := verifyPrattStep_sound 19 2 [(2, 1), (3, 2)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_7 : Nat.Prime 23 := verifyPrattStep_sound 23 5 [(2, 1), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_3 .nil))
private lemma lp_8 : Nat.Prime 29 := verifyPrattStep_sound 29 2 [(2, 2), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_2 .nil))
private lemma lp_9 : Nat.Prime 31 := verifyPrattStep_sound 31 3 [(2, 1), (3, 1), (5, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 .nil)))
private lemma lp_10 : Nat.Prime 37 := verifyPrattStep_sound 37 2 [(2, 2), (3, 2)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_11 : Nat.Prime 41 := verifyPrattStep_sound 41 6 [(2, 3), (5, 1)] rfl (.cons Nat.prime_two (.cons lp_1 .nil))
private lemma lp_12 : Nat.Prime 43 := verifyPrattStep_sound 43 3 [(2, 1), (3, 1), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 .nil)))
private lemma lp_13 : Nat.Prime 47 := verifyPrattStep_sound 47 5 [(2, 1), (23, 1)] rfl (.cons Nat.prime_two (.cons lp_7 .nil))
private lemma lp_14 : Nat.Prime 53 := verifyPrattStep_sound 53 2 [(2, 2), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_4 .nil))
private lemma lp_15 : Nat.Prime 59 := verifyPrattStep_sound 59 2 [(2, 1), (29, 1)] rfl (.cons Nat.prime_two (.cons lp_8 .nil))
private lemma lp_16 : Nat.Prime 61 := verifyPrattStep_sound 61 2 [(2, 2), (3, 1), (5, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 .nil)))
private lemma lp_17 : Nat.Prime 67 := verifyPrattStep_sound 67 2 [(2, 1), (3, 1), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_3 .nil)))
private lemma lp_18 : Nat.Prime 71 := verifyPrattStep_sound 71 7 [(2, 1), (5, 1), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 .nil)))
private lemma lp_19 : Nat.Prime 73 := verifyPrattStep_sound 73 5 [(2, 3), (3, 2)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_20 : Nat.Prime 79 := verifyPrattStep_sound 79 3 [(2, 1), (3, 1), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 .nil)))
private lemma lp_21 : Nat.Prime 83 := verifyPrattStep_sound 83 2 [(2, 1), (41, 1)] rfl (.cons Nat.prime_two (.cons lp_11 .nil))
private lemma lp_22 : Nat.Prime 89 := verifyPrattStep_sound 89 3 [(2, 3), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_3 .nil))
private lemma lp_23 : Nat.Prime 97 := verifyPrattStep_sound 97 5 [(2, 5), (3, 1)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_24 : Nat.Prime 101 := verifyPrattStep_sound 101 2 [(2, 2), (5, 2)] rfl (.cons Nat.prime_two (.cons lp_1 .nil))
private lemma lp_25 : Nat.Prime 103 := verifyPrattStep_sound 103 5 [(2, 1), (3, 1), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 .nil)))
private lemma lp_26 : Nat.Prime 107 := verifyPrattStep_sound 107 2 [(2, 1), (53, 1)] rfl (.cons Nat.prime_two (.cons lp_14 .nil))
private lemma lp_27 : Nat.Prime 109 := verifyPrattStep_sound 109 6 [(2, 2), (3, 3)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_28 : Nat.Prime 113 := verifyPrattStep_sound 113 3 [(2, 4), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_2 .nil))
private lemma lp_29 : Nat.Prime 127 := verifyPrattStep_sound 127 3 [(2, 1), (3, 2), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 .nil)))
private lemma lp_30 : Nat.Prime 131 := verifyPrattStep_sound 131 2 [(2, 1), (5, 1), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_4 .nil)))
private lemma lp_31 : Nat.Prime 137 := verifyPrattStep_sound 137 3 [(2, 3), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_5 .nil))
private lemma lp_32 : Nat.Prime 139 := verifyPrattStep_sound 139 2 [(2, 1), (3, 1), (23, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_7 .nil)))
private lemma lp_33 : Nat.Prime 149 := verifyPrattStep_sound 149 2 [(2, 2), (37, 1)] rfl (.cons Nat.prime_two (.cons lp_10 .nil))
private lemma lp_34 : Nat.Prime 151 := verifyPrattStep_sound 151 6 [(2, 1), (3, 1), (5, 2)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 .nil)))
private lemma lp_35 : Nat.Prime 163 := verifyPrattStep_sound 163 2 [(2, 1), (3, 4)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_36 : Nat.Prime 167 := verifyPrattStep_sound 167 5 [(2, 1), (83, 1)] rfl (.cons Nat.prime_two (.cons lp_21 .nil))
private lemma lp_37 : Nat.Prime 173 := verifyPrattStep_sound 173 2 [(2, 2), (43, 1)] rfl (.cons Nat.prime_two (.cons lp_12 .nil))
private lemma lp_38 : Nat.Prime 179 := verifyPrattStep_sound 179 2 [(2, 1), (89, 1)] rfl (.cons Nat.prime_two (.cons lp_22 .nil))
private lemma lp_39 : Nat.Prime 181 := verifyPrattStep_sound 181 2 [(2, 2), (3, 2), (5, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 .nil)))
private lemma lp_40 : Nat.Prime 191 := verifyPrattStep_sound 191 19 [(2, 1), (5, 1), (19, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_6 .nil)))
private lemma lp_41 : Nat.Prime 193 := verifyPrattStep_sound 193 5 [(2, 6), (3, 1)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_42 : Nat.Prime 199 := verifyPrattStep_sound 199 3 [(2, 1), (3, 2), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_3 .nil)))
private lemma lp_43 : Nat.Prime 223 := verifyPrattStep_sound 223 3 [(2, 1), (3, 1), (37, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_10 .nil)))
private lemma lp_44 : Nat.Prime 233 := verifyPrattStep_sound 233 3 [(2, 3), (29, 1)] rfl (.cons Nat.prime_two (.cons lp_8 .nil))
private lemma lp_45 : Nat.Prime 239 := verifyPrattStep_sound 239 7 [(2, 1), (7, 1), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_5 .nil)))
private lemma lp_46 : Nat.Prime 241 := verifyPrattStep_sound 241 7 [(2, 4), (3, 1), (5, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 .nil)))
private lemma lp_47 : Nat.Prime 251 := verifyPrattStep_sound 251 6 [(2, 1), (5, 3)] rfl (.cons Nat.prime_two (.cons lp_1 .nil))
private lemma lp_48 : Nat.Prime 263 := verifyPrattStep_sound 263 5 [(2, 1), (131, 1)] rfl (.cons Nat.prime_two (.cons lp_30 .nil))
private lemma lp_49 : Nat.Prime 271 := verifyPrattStep_sound 271 6 [(2, 1), (3, 3), (5, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 .nil)))
private lemma lp_50 : Nat.Prime 277 := verifyPrattStep_sound 277 5 [(2, 2), (3, 1), (23, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_7 .nil)))
private lemma lp_51 : Nat.Prime 281 := verifyPrattStep_sound 281 3 [(2, 3), (5, 1), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 .nil)))
private lemma lp_52 : Nat.Prime 293 := verifyPrattStep_sound 293 2 [(2, 2), (73, 1)] rfl (.cons Nat.prime_two (.cons lp_19 .nil))
private lemma lp_53 : Nat.Prime 307 := verifyPrattStep_sound 307 5 [(2, 1), (3, 2), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 .nil)))
private lemma lp_54 : Nat.Prime 311 := verifyPrattStep_sound 311 17 [(2, 1), (5, 1), (31, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_9 .nil)))
private lemma lp_55 : Nat.Prime 313 := verifyPrattStep_sound 313 10 [(2, 3), (3, 1), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 .nil)))
private lemma lp_56 : Nat.Prime 331 := verifyPrattStep_sound 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_3 .nil))))
private lemma lp_57 : Nat.Prime 347 := verifyPrattStep_sound 347 2 [(2, 1), (173, 1)] rfl (.cons Nat.prime_two (.cons lp_37 .nil))
private lemma lp_58 : Nat.Prime 353 := verifyPrattStep_sound 353 3 [(2, 5), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_3 .nil))
private lemma lp_59 : Nat.Prime 359 := verifyPrattStep_sound 359 7 [(2, 1), (179, 1)] rfl (.cons Nat.prime_two (.cons lp_38 .nil))
private lemma lp_60 : Nat.Prime 367 := verifyPrattStep_sound 367 6 [(2, 1), (3, 1), (61, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_16 .nil)))
private lemma lp_61 : Nat.Prime 373 := verifyPrattStep_sound 373 2 [(2, 2), (3, 1), (31, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_9 .nil)))
private lemma lp_62 : Nat.Prime 383 := verifyPrattStep_sound 383 5 [(2, 1), (191, 1)] rfl (.cons Nat.prime_two (.cons lp_40 .nil))
private lemma lp_63 : Nat.Prime 409 := verifyPrattStep_sound 409 21 [(2, 3), (3, 1), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 .nil)))
private lemma lp_64 : Nat.Prime 439 := verifyPrattStep_sound 439 15 [(2, 1), (3, 1), (73, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_19 .nil)))
private lemma lp_65 : Nat.Prime 457 := verifyPrattStep_sound 457 13 [(2, 3), (3, 1), (19, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_6 .nil)))
private lemma lp_66 : Nat.Prime 461 := verifyPrattStep_sound 461 2 [(2, 2), (5, 1), (23, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_7 .nil)))
private lemma lp_67 : Nat.Prime 463 := verifyPrattStep_sound 463 3 [(2, 1), (3, 1), (7, 1), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_3 .nil))))
private lemma lp_68 : Nat.Prime 487 := verifyPrattStep_sound 487 3 [(2, 1), (3, 5)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_69 : Nat.Prime 491 := verifyPrattStep_sound 491 2 [(2, 1), (5, 1), (7, 2)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 .nil)))
private lemma lp_70 : Nat.Prime 499 := verifyPrattStep_sound 499 7 [(2, 1), (3, 1), (83, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_21 .nil)))
private lemma lp_71 : Nat.Prime 503 := verifyPrattStep_sound 503 5 [(2, 1), (251, 1)] rfl (.cons Nat.prime_two (.cons lp_47 .nil))
private lemma lp_72 : Nat.Prime 521 := verifyPrattStep_sound 521 3 [(2, 3), (5, 1), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_4 .nil)))
private lemma lp_73 : Nat.Prime 523 := verifyPrattStep_sound 523 2 [(2, 1), (3, 2), (29, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_8 .nil)))
private lemma lp_74 : Nat.Prime 557 := verifyPrattStep_sound 557 2 [(2, 2), (139, 1)] rfl (.cons Nat.prime_two (.cons lp_32 .nil))
private lemma lp_75 : Nat.Prime 569 := verifyPrattStep_sound 569 3 [(2, 3), (71, 1)] rfl (.cons Nat.prime_two (.cons lp_18 .nil))
private lemma lp_76 : Nat.Prime 577 := verifyPrattStep_sound 577 5 [(2, 6), (3, 2)] rfl (.cons Nat.prime_two (.cons lp_0 .nil))
private lemma lp_77 : Nat.Prime 587 := verifyPrattStep_sound 587 2 [(2, 1), (293, 1)] rfl (.cons Nat.prime_two (.cons lp_52 .nil))
private lemma lp_78 : Nat.Prime 601 := verifyPrattStep_sound 601 7 [(2, 3), (3, 1), (5, 2)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 .nil)))
private lemma lp_79 : Nat.Prime 613 := verifyPrattStep_sound 613 2 [(2, 2), (3, 2), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 .nil)))
private lemma lp_80 : Nat.Prime 617 := verifyPrattStep_sound 617 3 [(2, 3), (7, 1), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_3 .nil)))
private lemma lp_81 : Nat.Prime 641 := verifyPrattStep_sound 641 3 [(2, 7), (5, 1)] rfl (.cons Nat.prime_two (.cons lp_1 .nil))
private lemma lp_82 : Nat.Prime 643 := verifyPrattStep_sound 643 11 [(2, 1), (3, 1), (107, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_26 .nil)))
private lemma lp_83 : Nat.Prime 653 := verifyPrattStep_sound 653 2 [(2, 2), (163, 1)] rfl (.cons Nat.prime_two (.cons lp_35 .nil))
private lemma lp_84 : Nat.Prime 659 := verifyPrattStep_sound 659 2 [(2, 1), (7, 1), (47, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_13 .nil)))
private lemma lp_85 : Nat.Prime 691 := verifyPrattStep_sound 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_7 .nil))))
private lemma lp_86 : Nat.Prime 719 := verifyPrattStep_sound 719 11 [(2, 1), (359, 1)] rfl (.cons Nat.prime_two (.cons lp_59 .nil))
private lemma lp_87 : Nat.Prime 751 := verifyPrattStep_sound 751 3 [(2, 1), (3, 1), (5, 3)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 .nil)))
private lemma lp_88 : Nat.Prime 757 := verifyPrattStep_sound 757 2 [(2, 2), (3, 3), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 .nil)))
private lemma lp_89 : Nat.Prime 773 := verifyPrattStep_sound 773 2 [(2, 2), (193, 1)] rfl (.cons Nat.prime_two (.cons lp_41 .nil))
private lemma lp_90 : Nat.Prime 787 := verifyPrattStep_sound 787 2 [(2, 1), (3, 1), (131, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_30 .nil)))
private lemma lp_91 : Nat.Prime 797 := verifyPrattStep_sound 797 2 [(2, 2), (199, 1)] rfl (.cons Nat.prime_two (.cons lp_42 .nil))
private lemma lp_92 : Nat.Prime 821 := verifyPrattStep_sound 821 2 [(2, 2), (5, 1), (41, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_11 .nil)))
private lemma lp_93 : Nat.Prime 823 := verifyPrattStep_sound 823 3 [(2, 1), (3, 1), (137, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_31 .nil)))
private lemma lp_94 : Nat.Prime 859 := verifyPrattStep_sound 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_3 (.cons lp_4 .nil))))
private lemma lp_95 : Nat.Prime 877 := verifyPrattStep_sound 877 2 [(2, 2), (3, 1), (73, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_19 .nil)))
private lemma lp_96 : Nat.Prime 881 := verifyPrattStep_sound 881 3 [(2, 4), (5, 1), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_3 .nil)))
private lemma lp_97 : Nat.Prime 883 := verifyPrattStep_sound 883 2 [(2, 1), (3, 2), (7, 2)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 .nil)))
private lemma lp_98 : Nat.Prime 929 := verifyPrattStep_sound 929 3 [(2, 5), (29, 1)] rfl (.cons Nat.prime_two (.cons lp_8 .nil))
private lemma lp_99 : Nat.Prime 937 := verifyPrattStep_sound 937 5 [(2, 3), (3, 2), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 .nil)))
private lemma lp_100 : Nat.Prime 953 := verifyPrattStep_sound 953 3 [(2, 3), (7, 1), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_5 .nil)))
private lemma lp_101 : Nat.Prime 983 := verifyPrattStep_sound 983 5 [(2, 1), (491, 1)] rfl (.cons Nat.prime_two (.cons lp_69 .nil))
private lemma lp_102 : Nat.Prime 991 := verifyPrattStep_sound 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_3 .nil))))
private lemma lp_103 : Nat.Prime 1031 := verifyPrattStep_sound 1031 14 [(2, 1), (5, 1), (103, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_25 .nil)))
private lemma lp_104 : Nat.Prime 1049 := verifyPrattStep_sound 1049 3 [(2, 3), (131, 1)] rfl (.cons Nat.prime_two (.cons lp_30 .nil))
private lemma lp_105 : Nat.Prime 1061 := verifyPrattStep_sound 1061 2 [(2, 2), (5, 1), (53, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_14 .nil)))
private lemma lp_106 : Nat.Prime 1087 := verifyPrattStep_sound 1087 3 [(2, 1), (3, 1), (181, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_39 .nil)))
private lemma lp_107 : Nat.Prime 1091 := verifyPrattStep_sound 1091 2 [(2, 1), (5, 1), (109, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_27 .nil)))
private lemma lp_108 : Nat.Prime 1093 := verifyPrattStep_sound 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_4 .nil))))
private lemma lp_109 : Nat.Prime 1103 := verifyPrattStep_sound 1103 5 [(2, 1), (19, 1), (29, 1)] rfl (.cons Nat.prime_two (.cons lp_6 (.cons lp_8 .nil)))
private lemma lp_110 : Nat.Prime 1109 := verifyPrattStep_sound 1109 2 [(2, 2), (277, 1)] rfl (.cons Nat.prime_two (.cons lp_50 .nil))
private lemma lp_111 : Nat.Prime 1171 := verifyPrattStep_sound 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_4 .nil))))
private lemma lp_112 : Nat.Prime 1259 := verifyPrattStep_sound 1259 2 [(2, 1), (17, 1), (37, 1)] rfl (.cons Nat.prime_two (.cons lp_5 (.cons lp_10 .nil)))
private lemma lp_113 : Nat.Prime 1283 := verifyPrattStep_sound 1283 2 [(2, 1), (641, 1)] rfl (.cons Nat.prime_two (.cons lp_81 .nil))
private lemma lp_114 : Nat.Prime 1289 := verifyPrattStep_sound 1289 6 [(2, 3), (7, 1), (23, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_7 .nil)))
private lemma lp_115 : Nat.Prime 1439 := verifyPrattStep_sound 1439 7 [(2, 1), (719, 1)] rfl (.cons Nat.prime_two (.cons lp_86 .nil))
private lemma lp_116 : Nat.Prime 1447 := verifyPrattStep_sound 1447 3 [(2, 1), (3, 1), (241, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_46 .nil)))
private lemma lp_117 : Nat.Prime 1499 := verifyPrattStep_sound 1499 2 [(2, 1), (7, 1), (107, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_26 .nil)))
private lemma lp_118 : Nat.Prime 1567 := verifyPrattStep_sound 1567 3 [(2, 1), (3, 3), (29, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_8 .nil)))
private lemma lp_119 : Nat.Prime 1597 := verifyPrattStep_sound 1597 11 [(2, 2), (3, 1), (7, 1), (19, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_6 .nil))))
private lemma lp_120 : Nat.Prime 1777 := verifyPrattStep_sound 1777 5 [(2, 4), (3, 1), (37, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_10 .nil)))
private lemma lp_121 : Nat.Prime 1787 := verifyPrattStep_sound 1787 2 [(2, 1), (19, 1), (47, 1)] rfl (.cons Nat.prime_two (.cons lp_6 (.cons lp_13 .nil)))
private lemma lp_122 : Nat.Prime 1831 := verifyPrattStep_sound 1831 3 [(2, 1), (3, 1), (5, 1), (61, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_16 .nil))))
private lemma lp_123 : Nat.Prime 1993 := verifyPrattStep_sound 1993 5 [(2, 3), (3, 1), (83, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_21 .nil)))
private lemma lp_124 : Nat.Prime 2017 := verifyPrattStep_sound 2017 5 [(2, 5), (3, 2), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 .nil)))
private lemma lp_125 : Nat.Prime 2309 := verifyPrattStep_sound 2309 2 [(2, 2), (577, 1)] rfl (.cons Nat.prime_two (.cons lp_76 .nil))
private lemma lp_126 : Nat.Prime 2347 := verifyPrattStep_sound 2347 3 [(2, 1), (3, 1), (17, 1), (23, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 (.cons lp_7 .nil))))
private lemma lp_127 : Nat.Prime 2351 := verifyPrattStep_sound 2351 13 [(2, 1), (5, 2), (47, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_13 .nil)))
private lemma lp_128 : Nat.Prime 2521 := verifyPrattStep_sound 2521 17 [(2, 3), (3, 2), (5, 1), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_2 .nil))))
private lemma lp_129 : Nat.Prime 2689 := verifyPrattStep_sound 2689 19 [(2, 7), (3, 1), (7, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 .nil)))
private lemma lp_130 : Nat.Prime 2729 := verifyPrattStep_sound 2729 3 [(2, 3), (11, 1), (31, 1)] rfl (.cons Nat.prime_two (.cons lp_3 (.cons lp_9 .nil)))
private lemma lp_131 : Nat.Prime 2741 := verifyPrattStep_sound 2741 2 [(2, 2), (5, 1), (137, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_31 .nil)))
private lemma lp_132 : Nat.Prime 2879 := verifyPrattStep_sound 2879 7 [(2, 1), (1439, 1)] rfl (.cons Nat.prime_two (.cons lp_115 .nil))
private lemma lp_133 : Nat.Prime 2971 := verifyPrattStep_sound 2971 10 [(2, 1), (3, 3), (5, 1), (11, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_3 .nil))))
private lemma lp_134 : Nat.Prime 3061 := verifyPrattStep_sound 3061 6 [(2, 2), (3, 2), (5, 1), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_5 .nil))))
private lemma lp_135 : Nat.Prime 3331 := verifyPrattStep_sound 3331 3 [(2, 1), (3, 2), (5, 1), (37, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_10 .nil))))
private lemma lp_136 : Nat.Prime 3533 := verifyPrattStep_sound 3533 2 [(2, 2), (883, 1)] rfl (.cons Nat.prime_two (.cons lp_97 .nil))
private lemma lp_137 : Nat.Prime 3541 := verifyPrattStep_sound 3541 7 [(2, 2), (3, 1), (5, 1), (59, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_15 .nil))))
private lemma lp_138 : Nat.Prime 3637 := verifyPrattStep_sound 3637 2 [(2, 2), (3, 2), (101, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_24 .nil)))
private lemma lp_139 : Nat.Prime 4483 := verifyPrattStep_sound 4483 2 [(2, 1), (3, 3), (83, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_21 .nil)))
private lemma lp_140 : Nat.Prime 4597 := verifyPrattStep_sound 4597 5 [(2, 2), (3, 1), (383, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_62 .nil)))
private lemma lp_141 : Nat.Prime 4703 := verifyPrattStep_sound 4703 5 [(2, 1), (2351, 1)] rfl (.cons Nat.prime_two (.cons lp_127 .nil))
private lemma lp_142 : Nat.Prime 4783 := verifyPrattStep_sound 4783 6 [(2, 1), (3, 1), (797, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_91 .nil)))
private lemma lp_143 : Nat.Prime 4931 := verifyPrattStep_sound 4931 6 [(2, 1), (5, 1), (17, 1), (29, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_5 (.cons lp_8 .nil))))
private lemma lp_144 : Nat.Prime 4937 := verifyPrattStep_sound 4937 3 [(2, 3), (617, 1)] rfl (.cons Nat.prime_two (.cons lp_80 .nil))
private lemma lp_145 : Nat.Prime 5023 := verifyPrattStep_sound 5023 3 [(2, 1), (3, 4), (31, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_9 .nil)))
private lemma lp_146 : Nat.Prime 5441 := verifyPrattStep_sound 5441 3 [(2, 6), (5, 1), (17, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_5 .nil)))
private lemma lp_147 : Nat.Prime 5557 := verifyPrattStep_sound 5557 2 [(2, 2), (3, 1), (463, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_67 .nil)))
private lemma lp_148 : Nat.Prime 5839 := verifyPrattStep_sound 5839 6 [(2, 1), (3, 1), (7, 1), (139, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_32 .nil))))
private lemma lp_149 : Nat.Prime 5849 := verifyPrattStep_sound 5849 3 [(2, 3), (17, 1), (43, 1)] rfl (.cons Nat.prime_two (.cons lp_5 (.cons lp_12 .nil)))
private lemma lp_150 : Nat.Prime 6037 := verifyPrattStep_sound 6037 5 [(2, 2), (3, 1), (503, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_71 .nil)))
private lemma lp_151 : Nat.Prime 6131 := verifyPrattStep_sound 6131 2 [(2, 1), (5, 1), (613, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_79 .nil)))
private lemma lp_152 : Nat.Prime 6397 := verifyPrattStep_sound 6397 2 [(2, 2), (3, 1), (13, 1), (41, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 (.cons lp_11 .nil))))
private lemma lp_153 : Nat.Prime 6917 := verifyPrattStep_sound 6917 2 [(2, 2), (7, 1), (13, 1), (19, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_4 (.cons lp_6 .nil))))
private lemma lp_154 : Nat.Prime 7027 := verifyPrattStep_sound 7027 2 [(2, 1), (3, 1), (1171, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_111 .nil)))
private lemma lp_155 : Nat.Prime 7057 := verifyPrattStep_sound 7057 5 [(2, 4), (3, 2), (7, 2)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 .nil)))
private lemma lp_156 : Nat.Prime 7243 := verifyPrattStep_sound 7243 2 [(2, 1), (3, 1), (17, 1), (71, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 (.cons lp_18 .nil))))
private lemma lp_157 : Nat.Prime 7919 := verifyPrattStep_sound 7919 7 [(2, 1), (37, 1), (107, 1)] rfl (.cons Nat.prime_two (.cons lp_10 (.cons lp_26 .nil)))
private lemma lp_158 : Nat.Prime 8537 := verifyPrattStep_sound 8537 3 [(2, 3), (11, 1), (97, 1)] rfl (.cons Nat.prime_two (.cons lp_3 (.cons lp_23 .nil)))
private lemma lp_159 : Nat.Prime 8951 := verifyPrattStep_sound 8951 13 [(2, 1), (5, 2), (179, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_38 .nil)))
private lemma lp_160 : Nat.Prime 9011 := verifyPrattStep_sound 9011 2 [(2, 1), (5, 1), (17, 1), (53, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_5 (.cons lp_14 .nil))))
private lemma lp_161 : Nat.Prime 9239 := verifyPrattStep_sound 9239 19 [(2, 1), (31, 1), (149, 1)] rfl (.cons Nat.prime_two (.cons lp_9 (.cons lp_33 .nil)))
private lemma lp_162 : Nat.Prime 9277 := verifyPrattStep_sound 9277 5 [(2, 2), (3, 1), (773, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_89 .nil)))
private lemma lp_163 : Nat.Prime 9689 := verifyPrattStep_sound 9689 3 [(2, 3), (7, 1), (173, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_37 .nil)))
private lemma lp_164 : Nat.Prime 9829 := verifyPrattStep_sound 9829 10 [(2, 2), (3, 3), (7, 1), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_4 .nil))))
private lemma lp_165 : Nat.Prime 9931 := verifyPrattStep_sound 9931 10 [(2, 1), (3, 1), (5, 1), (331, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_56 .nil))))
private lemma lp_166 : Nat.Prime 10301 := verifyPrattStep_sound 10301 2 [(2, 2), (5, 2), (103, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_25 .nil)))
private lemma lp_167 : Nat.Prime 10597 := verifyPrattStep_sound 10597 5 [(2, 2), (3, 1), (883, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_97 .nil)))
private lemma lp_168 : Nat.Prime 10883 := verifyPrattStep_sound 10883 2 [(2, 1), (5441, 1)] rfl (.cons Nat.prime_two (.cons lp_146 .nil))
private lemma lp_169 : Nat.Prime 11657 := verifyPrattStep_sound 11657 3 [(2, 3), (31, 1), (47, 1)] rfl (.cons Nat.prime_two (.cons lp_9 (.cons lp_13 .nil)))
private lemma lp_170 : Nat.Prime 11927 := verifyPrattStep_sound 11927 5 [(2, 1), (67, 1), (89, 1)] rfl (.cons Nat.prime_two (.cons lp_17 (.cons lp_22 .nil)))
private lemma lp_171 : Nat.Prime 12263 := verifyPrattStep_sound 12263 5 [(2, 1), (6131, 1)] rfl (.cons Nat.prime_two (.cons lp_151 .nil))
private lemma lp_172 : Nat.Prime 12373 := verifyPrattStep_sound 12373 2 [(2, 2), (3, 1), (1031, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_103 .nil)))
private lemma lp_173 : Nat.Prime 13309 := verifyPrattStep_sound 13309 6 [(2, 2), (3, 1), (1109, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_110 .nil)))
private lemma lp_174 : Nat.Prime 13313 := verifyPrattStep_sound 13313 3 [(2, 10), (13, 1)] rfl (.cons Nat.prime_two (.cons lp_4 .nil))
private lemma lp_175 : Nat.Prime 15443 := verifyPrattStep_sound 15443 2 [(2, 1), (7, 1), (1103, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_109 .nil)))
private lemma lp_176 : Nat.Prime 16069 := verifyPrattStep_sound 16069 2 [(2, 2), (3, 1), (13, 1), (103, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 (.cons lp_25 .nil))))
private lemma lp_177 : Nat.Prime 16421 := verifyPrattStep_sound 16421 2 [(2, 2), (5, 1), (821, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_92 .nil)))
private lemma lp_178 : Nat.Prime 17203 := verifyPrattStep_sound 17203 2 [(2, 1), (3, 1), (47, 1), (61, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_13 (.cons lp_16 .nil))))
private lemma lp_179 : Nat.Prime 18047 := verifyPrattStep_sound 18047 5 [(2, 1), (7, 1), (1289, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_114 .nil)))
private lemma lp_180 : Nat.Prime 23671 := verifyPrattStep_sound 23671 3 [(2, 1), (3, 2), (5, 1), (263, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_48 .nil))))
private lemma lp_181 : Nat.Prime 23767 := verifyPrattStep_sound 23767 3 [(2, 1), (3, 1), (17, 1), (233, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 (.cons lp_44 .nil))))
private lemma lp_182 : Nat.Prime 23971 := verifyPrattStep_sound 23971 10 [(2, 1), (3, 1), (5, 1), (17, 1), (47, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_5 (.cons lp_13 .nil)))))
private lemma lp_183 : Nat.Prime 24509 := verifyPrattStep_sound 24509 2 [(2, 2), (11, 1), (557, 1)] rfl (.cons Nat.prime_two (.cons lp_3 (.cons lp_74 .nil)))
private lemma lp_184 : Nat.Prime 26417 := verifyPrattStep_sound 26417 3 [(2, 4), (13, 1), (127, 1)] rfl (.cons Nat.prime_two (.cons lp_4 (.cons lp_29 .nil)))
private lemma lp_185 : Nat.Prime 28591 := verifyPrattStep_sound 28591 3 [(2, 1), (3, 1), (5, 1), (953, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_100 .nil))))
private lemma lp_186 : Nat.Prime 28837 := verifyPrattStep_sound 28837 2 [(2, 2), (3, 4), (89, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_22 .nil)))
private lemma lp_187 : Nat.Prime 30071 := verifyPrattStep_sound 30071 13 [(2, 1), (5, 1), (31, 1), (97, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_9 (.cons lp_23 .nil))))
private lemma lp_188 : Nat.Prime 32843 := verifyPrattStep_sound 32843 2 [(2, 1), (16421, 1)] rfl (.cons Nat.prime_two (.cons lp_177 .nil))
private lemma lp_189 : Nat.Prime 34127 := verifyPrattStep_sound 34127 5 [(2, 1), (113, 1), (151, 1)] rfl (.cons Nat.prime_two (.cons lp_28 (.cons lp_34 .nil)))
private lemma lp_190 : Nat.Prime 37003 := verifyPrattStep_sound 37003 2 [(2, 1), (3, 1), (7, 1), (881, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_96 .nil))))
private lemma lp_191 : Nat.Prime 37337 := verifyPrattStep_sound 37337 3 [(2, 3), (13, 1), (359, 1)] rfl (.cons Nat.prime_two (.cons lp_4 (.cons lp_59 .nil)))
private lemma lp_192 : Nat.Prime 37489 := verifyPrattStep_sound 37489 19 [(2, 4), (3, 1), (11, 1), (71, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_3 (.cons lp_18 .nil))))
private lemma lp_193 : Nat.Prime 40627 := verifyPrattStep_sound 40627 2 [(2, 1), (3, 2), (37, 1), (61, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_10 (.cons lp_16 .nil))))
private lemma lp_194 : Nat.Prime 41681 := verifyPrattStep_sound 41681 3 [(2, 4), (5, 1), (521, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_72 .nil)))
private lemma lp_195 : Nat.Prime 47809 := verifyPrattStep_sound 47809 7 [(2, 6), (3, 2), (83, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_21 .nil)))
private lemma lp_196 : Nat.Prime 49019 := verifyPrattStep_sound 49019 2 [(2, 1), (24509, 1)] rfl (.cons Nat.prime_two (.cons lp_183 .nil))
private lemma lp_197 : Nat.Prime 55697 := verifyPrattStep_sound 55697 3 [(2, 4), (59, 2)] rfl (.cons Nat.prime_two (.cons lp_15 .nil))
private lemma lp_198 : Nat.Prime 58193 := verifyPrattStep_sound 58193 3 [(2, 4), (3637, 1)] rfl (.cons Nat.prime_two (.cons lp_138 .nil))
private lemma lp_199 : Nat.Prime 59791 := verifyPrattStep_sound 59791 3 [(2, 1), (3, 1), (5, 1), (1993, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_123 .nil))))
private lemma lp_200 : Nat.Prime 63617 := verifyPrattStep_sound 63617 3 [(2, 7), (7, 1), (71, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_18 .nil)))
private lemma lp_201 : Nat.Prime 64853 := verifyPrattStep_sound 64853 2 [(2, 2), (31, 1), (523, 1)] rfl (.cons Nat.prime_two (.cons lp_9 (.cons lp_73 .nil)))
private lemma lp_202 : Nat.Prime 66109 := verifyPrattStep_sound 66109 2 [(2, 2), (3, 1), (7, 1), (787, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_90 .nil))))
private lemma lp_203 : Nat.Prime 73553 := verifyPrattStep_sound 73553 3 [(2, 4), (4597, 1)] rfl (.cons Nat.prime_two (.cons lp_140 .nil))
private lemma lp_204 : Nat.Prime 74761 := verifyPrattStep_sound 74761 19 [(2, 3), (3, 1), (5, 1), (7, 1), (89, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_2 (.cons lp_22 .nil)))))
private lemma lp_205 : Nat.Prime 77513 := verifyPrattStep_sound 77513 3 [(2, 3), (9689, 1)] rfl (.cons Nat.prime_two (.cons lp_163 .nil))
private lemma lp_206 : Nat.Prime 82217 := verifyPrattStep_sound 82217 3 [(2, 3), (43, 1), (239, 1)] rfl (.cons Nat.prime_two (.cons lp_12 (.cons lp_45 .nil)))
private lemma lp_207 : Nat.Prime 84827 := verifyPrattStep_sound 84827 2 [(2, 1), (7, 1), (73, 1), (83, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_19 (.cons lp_21 .nil))))
private lemma lp_208 : Nat.Prime 90073 := verifyPrattStep_sound 90073 10 [(2, 3), (3, 4), (139, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_32 .nil)))
private lemma lp_209 : Nat.Prime 92269 := verifyPrattStep_sound 92269 10 [(2, 2), (3, 2), (11, 1), (233, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_3 (.cons lp_44 .nil))))
private lemma lp_210 : Nat.Prime 93257 := verifyPrattStep_sound 93257 3 [(2, 3), (11657, 1)] rfl (.cons Nat.prime_two (.cons lp_169 .nil))
private lemma lp_211 : Nat.Prime 111341 := verifyPrattStep_sound 111341 3 [(2, 2), (5, 1), (19, 1), (293, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_6 (.cons lp_52 .nil))))
private lemma lp_212 : Nat.Prime 114649 := verifyPrattStep_sound 114649 7 [(2, 3), (3, 1), (17, 1), (281, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 (.cons lp_51 .nil))))
private lemma lp_213 : Nat.Prime 116959 := verifyPrattStep_sound 116959 3 [(2, 1), (3, 1), (101, 1), (193, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_24 (.cons lp_41 .nil))))
private lemma lp_214 : Nat.Prime 123731 := verifyPrattStep_sound 123731 2 [(2, 1), (5, 1), (12373, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_172 .nil)))
private lemma lp_215 : Nat.Prime 129707 := verifyPrattStep_sound 129707 2 [(2, 1), (64853, 1)] rfl (.cons Nat.prime_two (.cons lp_201 .nil))
private lemma lp_216 : Nat.Prime 133241 := verifyPrattStep_sound 133241 6 [(2, 3), (5, 1), (3331, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_135 .nil)))
private lemma lp_217 : Nat.Prime 157351 := verifyPrattStep_sound 157351 21 [(2, 1), (3, 1), (5, 2), (1049, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_104 .nil))))
private lemma lp_218 : Nat.Prime 161779 := verifyPrattStep_sound 161779 2 [(2, 1), (3, 1), (59, 1), (457, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_15 (.cons lp_65 .nil))))
private lemma lp_219 : Nat.Prime 169199 := verifyPrattStep_sound 169199 7 [(2, 1), (31, 1), (2729, 1)] rfl (.cons Nat.prime_two (.cons lp_9 (.cons lp_130 .nil)))
private lemma lp_220 : Nat.Prime 169943 := verifyPrattStep_sound 169943 5 [(2, 1), (31, 1), (2741, 1)] rfl (.cons Nat.prime_two (.cons lp_9 (.cons lp_131 .nil)))
private lemma lp_221 : Nat.Prime 185821 := verifyPrattStep_sound 185821 10 [(2, 2), (3, 1), (5, 1), (19, 1), (163, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_6 (.cons lp_35 .nil)))))
private lemma lp_222 : Nat.Prime 217661 := verifyPrattStep_sound 217661 3 [(2, 2), (5, 1), (10883, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_168 .nil)))
private lemma lp_223 : Nat.Prime 229939 := verifyPrattStep_sound 229939 2 [(2, 1), (3, 1), (19, 1), (2017, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_6 (.cons lp_124 .nil))))
private lemma lp_224 : Nat.Prime 248827 := verifyPrattStep_sound 248827 2 [(2, 1), (3, 1), (113, 1), (367, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_28 (.cons lp_60 .nil))))
private lemma lp_225 : Nat.Prime 275491 := verifyPrattStep_sound 275491 10 [(2, 1), (3, 2), (5, 1), (3061, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_134 .nil))))
private lemma lp_226 : Nat.Prime 312553 := verifyPrattStep_sound 312553 7 [(2, 3), (3, 3), (1447, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_116 .nil)))
private lemma lp_227 : Nat.Prime 318691 := verifyPrattStep_sound 318691 3 [(2, 1), (3, 2), (5, 1), (3541, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_137 .nil))))
private lemma lp_228 : Nat.Prime 337969 := verifyPrattStep_sound 337969 13 [(2, 4), (3, 2), (2347, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_126 .nil)))
private lemma lp_229 : Nat.Prime 339887 := verifyPrattStep_sound 339887 5 [(2, 1), (169943, 1)] rfl (.cons Nat.prime_two (.cons lp_220 .nil))
private lemma lp_230 : Nat.Prime 360293 := verifyPrattStep_sound 360293 2 [(2, 2), (90073, 1)] rfl (.cons Nat.prime_two (.cons lp_208 .nil))
private lemma lp_231 : Nat.Prime 403061 := verifyPrattStep_sound 403061 3 [(2, 2), (5, 1), (7, 1), (2879, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 (.cons lp_132 .nil))))
private lemma lp_232 : Nat.Prime 440239 := verifyPrattStep_sound 440239 3 [(2, 1), (3, 1), (239, 1), (307, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_45 (.cons lp_53 .nil))))
private lemma lp_233 : Nat.Prime 471313 := verifyPrattStep_sound 471313 5 [(2, 4), (3, 3), (1091, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_107 .nil)))
private lemma lp_234 : Nat.Prime 475141 := verifyPrattStep_sound 475141 2 [(2, 2), (3, 1), (5, 1), (7919, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_157 .nil))))
private lemma lp_235 : Nat.Prime 492673 := verifyPrattStep_sound 492673 5 [(2, 7), (3, 1), (1283, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_113 .nil)))
private lemma lp_236 : Nat.Prime 695171 := verifyPrattStep_sound 695171 2 [(2, 1), (5, 1), (7, 1), (9931, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 (.cons lp_165 .nil))))
private lemma lp_237 : Nat.Prime 720653 := verifyPrattStep_sound 720653 2 [(2, 2), (67, 1), (2689, 1)] rfl (.cons Nat.prime_two (.cons lp_17 (.cons lp_129 .nil)))
private lemma lp_238 : Nat.Prime 771233 := verifyPrattStep_sound 771233 3 [(2, 5), (7, 1), (11, 1), (313, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_3 (.cons lp_55 .nil))))
private lemma lp_239 : Nat.Prime 930157 := verifyPrattStep_sound 930157 2 [(2, 2), (3, 1), (77513, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_205 .nil)))
private lemma lp_240 : Nat.Prime 952111 := verifyPrattStep_sound 952111 3 [(2, 1), (3, 2), (5, 1), (71, 1), (149, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_18 (.cons lp_33 .nil)))))
private lemma lp_241 : Nat.Prime 965357 := verifyPrattStep_sound 965357 3 [(2, 2), (7, 1), (23, 1), (1499, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_7 (.cons lp_117 .nil))))
private lemma lp_242 : Nat.Prime 1083707 := verifyPrattStep_sound 1083707 2 [(2, 1), (13, 1), (41681, 1)] rfl (.cons Nat.prime_two (.cons lp_4 (.cons lp_194 .nil)))
private lemma lp_243 : Nat.Prime 1305599 := verifyPrattStep_sound 1305599 11 [(2, 1), (7, 1), (93257, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_210 .nil)))
private lemma lp_244 : Nat.Prime 1652947 := verifyPrattStep_sound 1652947 2 [(2, 1), (3, 1), (275491, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_225 .nil)))
private lemma lp_245 : Nat.Prime 1858211 := verifyPrattStep_sound 1858211 10 [(2, 1), (5, 1), (185821, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_221 .nil)))
private lemma lp_246 : Nat.Prime 2018591 := verifyPrattStep_sound 2018591 7 [(2, 1), (5, 1), (7, 1), (28837, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 (.cons lp_186 .nil))))
private lemma lp_247 : Nat.Prime 2161759 := verifyPrattStep_sound 2161759 3 [(2, 1), (3, 1), (360293, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_230 .nil)))
private lemma lp_248 : Nat.Prime 2380463 := verifyPrattStep_sound 2380463 5 [(2, 1), (7, 1), (193, 1), (881, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_41 (.cons lp_96 .nil))))
private lemma lp_249 : Nat.Prime 2544811 := verifyPrattStep_sound 2544811 3 [(2, 1), (3, 1), (5, 1), (84827, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_207 .nil))))
private lemma lp_250 : Nat.Prime 2591189 := verifyPrattStep_sound 2591189 2 [(2, 2), (659, 1), (983, 1)] rfl (.cons Nat.prime_two (.cons lp_84 (.cons lp_101 .nil)))
private lemma lp_251 : Nat.Prime 2611199 := verifyPrattStep_sound 2611199 13 [(2, 1), (1305599, 1)] rfl (.cons Nat.prime_two (.cons lp_243 .nil))
private lemma lp_252 : Nat.Prime 4037183 := verifyPrattStep_sound 4037183 5 [(2, 1), (2018591, 1)] rfl (.cons Nat.prime_two (.cons lp_246 .nil))
private lemma lp_253 : Nat.Prime 4062701 := verifyPrattStep_sound 4062701 2 [(2, 2), (5, 2), (40627, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_193 .nil)))
private lemma lp_254 : Nat.Prime 4676323 := verifyPrattStep_sound 4676323 3 [(2, 1), (3, 1), (7, 1), (111341, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_211 .nil))))
private lemma lp_255 : Nat.Prime 4975823 := verifyPrattStep_sound 4975823 5 [(2, 1), (67, 1), (71, 1), (523, 1)] rfl (.cons Nat.prime_two (.cons lp_17 (.cons lp_18 (.cons lp_73 .nil))))
private lemma lp_256 : Nat.Prime 5182379 := verifyPrattStep_sound 5182379 2 [(2, 1), (2591189, 1)] rfl (.cons Nat.prime_two (.cons lp_250 .nil))
private lemma lp_257 : Nat.Prime 7152083 := verifyPrattStep_sound 7152083 2 [(2, 1), (7, 1), (487, 1), (1049, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_68 (.cons lp_104 .nil))))
private lemma lp_258 : Nat.Prime 15982339 := verifyPrattStep_sound 15982339 2 [(2, 1), (3, 1), (1499, 1), (1777, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_117 (.cons lp_120 .nil))))
private lemma lp_259 : Nat.Prime 16467721 := verifyPrattStep_sound 16467721 11 [(2, 3), (3, 1), (5, 1), (109, 1), (1259, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_27 (.cons lp_112 .nil)))))
private lemma lp_260 : Nat.Prime 18675439 := verifyPrattStep_sound 18675439 3 [(2, 1), (3, 1), (881, 1), (3533, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_96 (.cons lp_136 .nil))))
private lemma lp_261 : Nat.Prime 19189553 := verifyPrattStep_sound 19189553 3 [(2, 4), (751, 1), (1597, 1)] rfl (.cons Nat.prime_two (.cons lp_87 (.cons lp_119 .nil)))
private lemma lp_262 : Nat.Prime 21651121 := verifyPrattStep_sound 21651121 13 [(2, 4), (3, 2), (5, 1), (30071, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_187 .nil))))
private lemma lp_263 : Nat.Prime 26360903 := verifyPrattStep_sound 26360903 5 [(2, 1), (461, 1), (28591, 1)] rfl (.cons Nat.prime_two (.cons lp_66 (.cons lp_185 .nil)))
private lemma lp_264 : Nat.Prime 30164033 := verifyPrattStep_sound 30164033 3 [(2, 6), (471313, 1)] rfl (.cons Nat.prime_two (.cons lp_233 .nil))
private lemma lp_265 : Nat.Prime 31569287 := verifyPrattStep_sound 31569287 5 [(2, 1), (7, 1), (503, 1), (4483, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_71 (.cons lp_139 .nil))))
private lemma lp_266 : Nat.Prime 37937261 := verifyPrattStep_sound 37937261 2 [(2, 2), (5, 1), (179, 1), (10597, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_38 (.cons lp_167 .nil))))
private lemma lp_267 : Nat.Prime 43243117 := verifyPrattStep_sound 43243117 2 [(2, 2), (3, 1), (7, 1), (587, 1), (877, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_77 (.cons lp_95 .nil)))))
private lemma lp_268 : Nat.Prime 46694521 := verifyPrattStep_sound 46694521 14 [(2, 3), (3, 2), (5, 1), (129707, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_215 .nil))))
private lemma lp_269 : Nat.Prime 56784023 := verifyPrattStep_sound 56784023 5 [(2, 1), (4703, 1), (6037, 1)] rfl (.cons Nat.prime_two (.cons lp_141 (.cons lp_150 .nil)))
private lemma lp_270 : Nat.Prime 60534853 := verifyPrattStep_sound 60534853 2 [(2, 2), (3, 1), (7, 1), (720653, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_237 .nil))))
private lemma lp_271 : Nat.Prime 60703897 := verifyPrattStep_sound 60703897 5 [(2, 3), (3, 1), (11, 1), (229939, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_3 (.cons lp_223 .nil))))
private lemma lp_272 : Nat.Prime 79944847 := verifyPrattStep_sound 79944847 5 [(2, 1), (3, 1), (17, 1), (31, 1), (131, 1), (193, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 (.cons lp_9 (.cons lp_30 (.cons lp_41 .nil))))))
private lemma lp_273 : Nat.Prime 97169879 := verifyPrattStep_sound 97169879 7 [(2, 1), (13, 1), (101, 1), (37003, 1)] rfl (.cons Nat.prime_two (.cons lp_4 (.cons lp_24 (.cons lp_190 .nil))))
private lemma lp_274 : Nat.Prime 183577111 := verifyPrattStep_sound 183577111 3 [(2, 1), (3, 1), (5, 1), (499, 1), (12263, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_70 (.cons lp_171 .nil)))))
private lemma lp_275 : Nat.Prime 238771427 := verifyPrattStep_sound 238771427 2 [(2, 1), (17, 1), (757, 1), (9277, 1)] rfl (.cons Nat.prime_two (.cons lp_5 (.cons lp_88 (.cons lp_162 .nil))))
private lemma lp_276 : Nat.Prime 247956283 := verifyPrattStep_sound 247956283 2 [(2, 1), (3, 3), (7, 1), (71, 1), (9239, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_18 (.cons lp_161 .nil)))))
private lemma lp_277 : Nat.Prime 319779389 := verifyPrattStep_sound 319779389 2 [(2, 2), (79944847, 1)] rfl (.cons Nat.prime_two (.cons lp_272 .nil))
private lemma lp_278 : Nat.Prime 329668739 := verifyPrattStep_sound 329668739 2 [(2, 1), (7, 1), (79, 1), (347, 1), (859, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_20 (.cons lp_57 (.cons lp_94 .nil)))))
private lemma lp_279 : Nat.Prime 335730821 := verifyPrattStep_sound 335730821 2 [(2, 2), (5, 1), (1087, 1), (15443, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_106 (.cons lp_175 .nil))))
private lemma lp_280 : Nat.Prime 357852113 := verifyPrattStep_sound 357852113 5 [(2, 4), (29, 1), (771233, 1)] rfl (.cons Nat.prime_two (.cons lp_8 (.cons lp_238 .nil)))
private lemma lp_281 : Nat.Prime 461096189 := verifyPrattStep_sound 461096189 10 [(2, 2), (7, 1), (16467721, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_259 .nil)))
private lemma lp_282 : Nat.Prime 1058408119 := verifyPrattStep_sound 1058408119 3 [(2, 1), (3, 2), (173, 1), (339887, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_37 (.cons lp_229 .nil))))
private lemma lp_283 : Nat.Prime 1081539587 := verifyPrattStep_sound 1081539587 2 [(2, 1), (499, 1), (1083707, 1)] rfl (.cons Nat.prime_two (.cons lp_70 (.cons lp_242 .nil)))
private lemma lp_284 : Nat.Prime 1110031619 := verifyPrattStep_sound 1110031619 2 [(2, 1), (47, 1), (103, 1), (114649, 1)] rfl (.cons Nat.prime_two (.cons lp_13 (.cons lp_25 (.cons lp_212 .nil))))
private lemma lp_285 : Nat.Prime 1625900707 := verifyPrattStep_sound 1625900707 5 [(2, 1), (3, 2), (17, 2), (312553, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 (.cons lp_226 .nil))))
private lemma lp_286 : Nat.Prime 2109160373 := verifyPrattStep_sound 2109160373 2 [(2, 2), (11, 1), (29, 1), (1652947, 1)] rfl (.cons Nat.prime_two (.cons lp_3 (.cons lp_8 (.cons lp_244 .nil))))
private lemma lp_287 : Nat.Prime 2695073261 := verifyPrattStep_sound 2695073261 3 [(2, 2), (5, 1), (11, 1), (149, 1), (82217, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_3 (.cons lp_33 (.cons lp_206 .nil)))))
private lemma lp_288 : Nat.Prime 2854582189 := verifyPrattStep_sound 2854582189 2 [(2, 2), (3, 1), (7243, 1), (32843, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_156 (.cons lp_188 .nil))))
private lemma lp_289 : Nat.Prime 3262224011 := verifyPrattStep_sound 3262224011 6 [(2, 1), (5, 1), (17, 1), (19189553, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_5 (.cons lp_261 .nil))))
private lemma lp_290 : Nat.Prime 3308813021 := verifyPrattStep_sound 3308813021 3 [(2, 2), (5, 1), (17, 2), (43, 1), (13313, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_5 (.cons lp_12 (.cons lp_174 .nil)))))
private lemma lp_291 : Nat.Prime 5390146523 := verifyPrattStep_sound 5390146523 2 [(2, 1), (2695073261, 1)] rfl (.cons Nat.prime_two (.cons lp_287 .nil))
private lemma lp_292 : Nat.Prime 6823638763 := verifyPrattStep_sound 6823638763 2 [(2, 1), (3, 1), (17203, 1), (66109, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_178 (.cons lp_202 .nil))))
private lemma lp_293 : Nat.Prime 9135179189 := verifyPrattStep_sound 9135179189 2 [(2, 2), (307, 1), (313, 1), (23767, 1)] rfl (.cons Nat.prime_two (.cons lp_53 (.cons lp_55 (.cons lp_181 .nil))))
private lemma lp_294 : Nat.Prime 11197579487 := verifyPrattStep_sound 11197579487 5 [(2, 1), (23, 1), (131, 1), (1858211, 1)] rfl (.cons Nat.prime_two (.cons lp_7 (.cons lp_30 (.cons lp_245 .nil))))
private lemma lp_295 : Nat.Prime 12231997963 := verifyPrattStep_sound 12231997963 2 [(2, 1), (3, 1), (6397, 1), (318691, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_152 (.cons lp_227 .nil))))
private lemma lp_296 : Nat.Prime 12882676069 := verifyPrattStep_sound 12882676069 2 [(2, 2), (3, 2), (357852113, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_280 .nil)))
private lemma lp_297 : Nat.Prime 16174127069 := verifyPrattStep_sound 16174127069 2 [(2, 2), (11, 1), (23, 1), (15982339, 1)] rfl (.cons Nat.prime_two (.cons lp_3 (.cons lp_7 (.cons lp_258 .nil))))
private lemma lp_298 : Nat.Prime 22829695829 := verifyPrattStep_sound 22829695829 2 [(2, 2), (17, 1), (335730821, 1)] rfl (.cons Nat.prime_two (.cons lp_5 (.cons lp_279 .nil)))
private lemma lp_299 : Nat.Prime 27565782029 := verifyPrattStep_sound 27565782029 2 [(2, 2), (55697, 1), (123731, 1)] rfl (.cons Nat.prime_two (.cons lp_197 (.cons lp_214 .nil)))
private lemma lp_300 : Nat.Prime 37907731723 := verifyPrattStep_sound 37907731723 2 [(2, 1), (3, 1), (7, 2), (797, 1), (161779, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_91 (.cons lp_218 .nil)))))
private lemma lp_301 : Nat.Prime 47053325621 := verifyPrattStep_sound 47053325621 2 [(2, 2), (5, 1), (7, 1), (353, 1), (952111, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 (.cons lp_58 (.cons lp_240 .nil)))))
private lemma lp_302 : Nat.Prime 102678983629 := verifyPrattStep_sound 102678983629 6 [(2, 2), (3, 1), (13, 1), (23, 1), (71, 1), (403061, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 (.cons lp_7 (.cons lp_18 (.cons lp_231 .nil))))))
private lemma lp_303 : Nat.Prime 146783975557 := verifyPrattStep_sound 146783975557 2 [(2, 2), (3, 1), (12231997963, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_295 .nil)))
private lemma lp_304 : Nat.Prime 164433225403 := verifyPrattStep_sound 164433225403 3 [(2, 1), (3, 2), (9135179189, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_293 .nil)))
private lemma lp_305 : Nat.Prime 198528781261 := verifyPrattStep_sound 198528781261 7 [(2, 2), (3, 1), (5, 1), (3308813021, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_290 .nil))))
private lemma lp_306 : Nat.Prime 218447926987 := verifyPrattStep_sound 218447926987 2 [(2, 1), (3, 1), (17, 1), (71, 1), (30164033, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 (.cons lp_18 (.cons lp_264 .nil)))))
private lemma lp_307 : Nat.Prime 248692063469 := verifyPrattStep_sound 248692063469 2 [(2, 2), (19, 1), (31, 1), (5849, 1), (18047, 1)] rfl (.cons Nat.prime_two (.cons lp_6 (.cons lp_9 (.cons lp_149 (.cons lp_179 .nil)))))
private lemma lp_308 : Nat.Prime 327757380757 := verifyPrattStep_sound 327757380757 14 [(2, 2), (3, 1), (13, 1), (37, 1), (56784023, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 (.cons lp_10 (.cons lp_269 .nil)))))
private lemma lp_309 : Nat.Prime 528124563007 := verifyPrattStep_sound 528124563007 5 [(2, 1), (3, 1), (23, 1), (31, 1), (37, 1), (89, 1), (37489, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_7 (.cons lp_9 (.cons lp_10 (.cons lp_22 (.cons lp_192 .nil)))))))
private lemma lp_310 : Nat.Prime 582536588861 := verifyPrattStep_sound 582536588861 2 [(2, 2), (5, 1), (617, 1), (1787, 1), (26417, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_80 (.cons lp_121 (.cons lp_184 .nil)))))
private lemma lp_311 : Nat.Prime 804992177299 := verifyPrattStep_sound 804992177299 2 [(2, 1), (3, 1), (47, 1), (2854582189, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_13 (.cons lp_288 .nil))))
private lemma lp_312 : Nat.Prime 2653541220611 := verifyPrattStep_sound 2653541220611 2 [(2, 1), (5, 1), (7, 1), (37907731723, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 (.cons lp_300 .nil))))
private lemma lp_313 : Nat.Prime 3339337037807 := verifyPrattStep_sound 3339337037807 5 [(2, 1), (7, 1), (11, 1), (131, 1), (10301, 1), (16069, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_3 (.cons lp_30 (.cons lp_166 (.cons lp_176 .nil))))))
private lemma lp_314 : Nat.Prime 3495219533167 := verifyPrattStep_sound 3495219533167 5 [(2, 1), (3, 1), (582536588861, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_310 .nil)))
private lemma lp_315 : Nat.Prime 5357493895483 := verifyPrattStep_sound 5357493895483 3 [(2, 1), (3, 2), (116959, 1), (2544811, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_213 (.cons lp_249 .nil))))
private lemma lp_316 : Nat.Prime 9052516320917 := verifyPrattStep_sound 9052516320917 2 [(2, 2), (29, 1), (37, 1), (2109160373, 1)] rfl (.cons Nat.prime_two (.cons lp_8 (.cons lp_10 (.cons lp_286 .nil))))
private lemma lp_317 : Nat.Prime 14134419850597 := verifyPrattStep_sound 14134419850597 2 [(2, 2), (3, 1), (101, 1), (23671, 1), (492673, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_24 (.cons lp_180 (.cons lp_235 .nil)))))
private lemma lp_318 : Nat.Prime 15427219380457 := verifyPrattStep_sound 15427219380457 7 [(2, 3), (3, 1), (13, 1), (17, 1), (53, 1), (59, 1), (930157, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 (.cons lp_5 (.cons lp_14 (.cons lp_15 (.cons lp_239 .nil)))))))
private lemma lp_319 : Nat.Prime 69955944598277 := verifyPrattStep_sound 69955944598277 2 [(2, 2), (11, 1), (233, 1), (6823638763, 1)] rfl (.cons Nat.prime_two (.cons lp_3 (.cons lp_44 (.cons lp_292 .nil))))
private lemma lp_320 : Nat.Prime 544896287951143 := verifyPrattStep_sound 544896287951143 3 [(2, 1), (3, 1), (41, 1), (53, 1), (131, 1), (13309, 1), (23971, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_11 (.cons lp_14 (.cons lp_30 (.cons lp_173 (.cons lp_182 .nil)))))))
private lemma lp_321 : Nat.Prime 631331429277859 := verifyPrattStep_sound 631331429277859 2 [(2, 1), (3, 1), (271, 1), (359, 1), (1081539587, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_49 (.cons lp_59 (.cons lp_283 .nil)))))
private lemma lp_322 : Nat.Prime 1165527773351003 := verifyPrattStep_sound 1165527773351003 2 [(2, 1), (643, 1), (4937, 1), (183577111, 1)] rfl (.cons Nat.prime_two (.cons lp_82 (.cons lp_144 (.cons lp_274 .nil))))
private lemma lp_323 : Nat.Prime 2575135369222133 := verifyPrattStep_sound 2575135369222133 2 [(2, 2), (23, 1), (53, 1), (528124563007, 1)] rfl (.cons Nat.prime_two (.cons lp_7 (.cons lp_14 (.cons lp_309 .nil))))
private lemma lp_324 : Nat.Prime 3585642171096043 := verifyPrattStep_sound 3585642171096043 3 [(2, 1), (3, 4), (89, 1), (248692063469, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_22 (.cons lp_307 .nil))))
private lemma lp_325 : Nat.Prime 4859376605767591 := verifyPrattStep_sound 4859376605767591 12 [(2, 1), (3, 1), (5, 1), (29, 1), (92269, 1), (60534853, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_8 (.cons lp_209 (.cons lp_270 .nil))))))
private lemma lp_326 : Nat.Prime 6065932345248247 := verifyPrattStep_sound 6065932345248247 3 [(2, 1), (3, 1), (21651121, 1), (46694521, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_262 (.cons lp_268 .nil))))
private lemma lp_327 : Nat.Prime 6708178025567341 := verifyPrattStep_sound 6708178025567341 6 [(2, 2), (3, 1), (5, 1), (7, 1), (167, 1), (2521, 1), (37937261, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_2 (.cons lp_36 (.cons lp_128 (.cons lp_266 .nil)))))))
private lemma lp_328 : Nat.Prime 21437605762796233 := verifyPrattStep_sound 21437605762796233 5 [(2, 3), (3, 2), (29, 1), (47, 1), (218447926987, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_8 (.cons lp_13 (.cons lp_306 .nil)))))
private lemma lp_329 : Nat.Prime 27598490420822947 := verifyPrattStep_sound 27598490420822947 2 [(2, 1), (3, 2), (19, 1), (337969, 1), (238771427, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_6 (.cons lp_228 (.cons lp_275 .nil)))))
private lemma lp_330 : Nat.Prime 36336800512160839 := verifyPrattStep_sound 36336800512160839 3 [(2, 1), (3, 2), (223, 1), (9052516320917, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_43 (.cons lp_316 .nil))))
private lemma lp_331 : Nat.Prime 58312519269211093 := verifyPrattStep_sound 58312519269211093 2 [(2, 2), (3, 1), (4859376605767591, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_325 .nil)))
private lemma lp_332 : Nat.Prime 106906181114016397 := verifyPrattStep_sound 106906181114016397 22 [(2, 2), (3, 2), (7, 1), (17, 1), (31, 1), (804992177299, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_5 (.cons lp_9 (.cons lp_311 .nil))))))
private lemma lp_333 : Nat.Prime 118505370149481239 := verifyPrattStep_sound 118505370149481239 11 [(2, 1), (7, 1), (11, 2), (69955944598277, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_3 (.cons lp_319 .nil))))
private lemma lp_334 : Nat.Prime 178448335245923551 := verifyPrattStep_sound 178448335245923551 6 [(2, 1), (3, 1), (5, 2), (73553, 1), (16174127069, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_203 (.cons lp_297 .nil)))))
private lemma lp_335 : Nat.Prime 1039454884912343621 := verifyPrattStep_sound 1039454884912343621 2 [(2, 2), (5, 1), (7, 1), (127, 1), (8951, 1), (49019, 1), (133241, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 (.cons lp_29 (.cons lp_159 (.cons lp_196 (.cons lp_216 .nil)))))))
private lemma lp_336 : Nat.Prime 1863545304792909061 := verifyPrattStep_sound 1863545304792909061 6 [(2, 2), (3, 2), (5, 1), (19, 1), (544896287951143, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_6 (.cons lp_320 .nil)))))
private lemma lp_337 : Nat.Prime 5022872233605666871 := verifyPrattStep_sound 5022872233605666871 3 [(2, 1), (3, 1), (5, 1), (1093, 1), (5557, 1), (27565782029, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_108 (.cons lp_147 (.cons lp_299 .nil))))))
private lemma lp_338 : Nat.Prime 14648913693107146357 := verifyPrattStep_sound 14648913693107146357 2 [(2, 2), (3, 1), (61, 1), (60703897, 1), (329668739, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_16 (.cons lp_271 (.cons lp_278 .nil)))))
private lemma lp_339 : Nat.Prime 299051868215083704971 := verifyPrattStep_sound 299051868215083704971 6 [(2, 1), (5, 1), (823, 1), (36336800512160839, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_93 (.cons lp_330 .nil))))
private lemma lp_340 : Nat.Prime 353729277480602391317 := verifyPrattStep_sound 353729277480602391317 2 [(2, 2), (13, 1), (601, 1), (1831, 1), (63617, 1), (97169879, 1)] rfl (.cons Nat.prime_two (.cons lp_4 (.cons lp_78 (.cons lp_122 (.cons lp_200 (.cons lp_273 .nil))))))
private lemma lp_341 : Nat.Prime 614789822365154359909 := verifyPrattStep_sound 614789822365154359909 6 [(2, 2), (3, 1), (101, 1), (439, 1), (7027, 1), (164433225403, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_24 (.cons lp_64 (.cons lp_154 (.cons lp_304 .nil))))))
private lemma lp_342 : Nat.Prime 974736250413007345943 := verifyPrattStep_sound 974736250413007345943 7 [(2, 1), (7, 1), (577, 1), (8537, 1), (14134419850597, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_76 (.cons lp_158 (.cons lp_317 .nil)))))
private lemma lp_343 : Nat.Prime 1975395304598545436017 := verifyPrattStep_sound 1975395304598545436017 10 [(2, 4), (3, 1), (440239, 1), (2161759, 1), (43243117, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_232 (.cons lp_247 (.cons lp_267 .nil)))))
private lemma lp_344 : Nat.Prime 4440908034265130232169 := verifyPrattStep_sound 4440908034265130232169 11 [(2, 3), (3, 1), (7, 1), (13, 1), (137, 1), (74761, 1), (198528781261, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_4 (.cons lp_31 (.cons lp_204 (.cons lp_305 .nil)))))))
private lemma lp_345 : Nat.Prime 55993568495231890452157 := verifyPrattStep_sound 55993568495231890452157 2 [(2, 2), (3, 1), (217661, 1), (21437605762796233, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_222 (.cons lp_328 .nil))))
private lemma lp_346 : Nat.Prime 1310045520555081872947393 := verifyPrattStep_sound 1310045520555081872947393 10 [(2, 6), (3, 1), (7, 1), (974736250413007345943, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_342 .nil))))
private lemma lp_347 : Nat.Prime 1339318016517813805619527 := verifyPrattStep_sound 1339318016517813805619527 5 [(2, 1), (3, 1), (113, 1), (1975395304598545436017, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_28 (.cons lp_343 .nil))))
private lemma lp_348 : Nat.Prime 5160441010808557806518429 := verifyPrattStep_sound 5160441010808557806518429 3 [(2, 2), (11, 1), (29, 1), (34127, 1), (118505370149481239, 1)] rfl (.cons Nat.prime_two (.cons lp_3 (.cons lp_8 (.cons lp_189 (.cons lp_333 .nil)))))
private lemma lp_349 : Nat.Prime 14731071218372842851056069 := verifyPrattStep_sound 14731071218372842851056069 2 [(2, 2), (169199, 1), (4062701, 1), (5357493895483, 1)] rfl (.cons Nat.prime_two (.cons lp_219 (.cons lp_253 (.cons lp_315 .nil))))
private lemma lp_350 : Nat.Prime 72246174151319809291258007 := verifyPrattStep_sound 72246174151319809291258007 5 [(2, 1), (7, 1), (5160441010808557806518429, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_348 .nil)))
private lemma lp_351 : Nat.Prime 81467999847607904321136377 := verifyPrattStep_sound 81467999847607904321136377 3 [(2, 3), (695171, 1), (14648913693107146357, 1)] rfl (.cons Nat.prime_two (.cons lp_236 (.cons lp_338 .nil)))
private lemma lp_352 : Nat.Prime 553143617296955601932204753 := verifyPrattStep_sound 553143617296955601932204753 3 [(2, 4), (53, 1), (1061, 1), (614789822365154359909, 1)] rfl (.cons Nat.prime_two (.cons lp_14 (.cons lp_105 (.cons lp_341 .nil))))
private lemma lp_353 : Nat.Prime 6053413019594444547884628917 := verifyPrattStep_sound 6053413019594444547884628917 2 [(2, 2), (311, 1), (2611199, 1), (1863545304792909061, 1)] rfl (.cons Nat.prime_two (.cons lp_54 (.cons lp_251 (.cons lp_336 .nil))))
private lemma lp_354 : Nat.Prime 148303579333636000036955565587 := verifyPrattStep_sound 148303579333636000036955565587 2 [(2, 1), (247956283, 1), (299051868215083704971, 1)] rfl (.cons Nat.prime_two (.cons lp_276 (.cons lp_339 .nil)))
private lemma lp_355 : Nat.Prime 232921665463855065155015814569 := verifyPrattStep_sound 232921665463855065155015814569 3 [(2, 3), (13, 1), (31, 1), (72246174151319809291258007, 1)] rfl (.cons Nat.prime_two (.cons lp_4 (.cons lp_9 (.cons lp_350 .nil))))
private lemma lp_356 : Nat.Prime 90778245483882153483569567724259 := verifyPrattStep_sound 90778245483882153483569567724259 3 [(2, 1), (3, 1), (7, 1), (13, 1), (37337, 1), (59791, 1), (3262224011, 1), (22829695829, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_4 (.cons lp_191 (.cons lp_199 (.cons lp_289 (.cons lp_298 .nil))))))))
private lemma lp_357 : Nat.Prime 265457494880237509401972762941993 := verifyPrattStep_sound 265457494880237509401972762941993 3 [(2, 3), (5023, 1), (18675439, 1), (353729277480602391317, 1)] rfl (.cons Nat.prime_two (.cons lp_145 (.cons lp_260 (.cons lp_340 .nil))))
private lemma lp_358 : Nat.Prime 19386837104810232468830979355794989 := verifyPrattStep_sound 19386837104810232468830979355794989 2 [(2, 2), (11, 1), (2971, 1), (148303579333636000036955565587, 1)] rfl (.cons Nat.prime_two (.cons lp_3 (.cons lp_133 (.cons lp_354 .nil))))
private lemma lp_359 : Nat.Prime 282789059470568586463609095534188131 := verifyPrattStep_sound 282789059470568586463609095534188131 15 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1), (37, 1), (102678983629, 1), (1039454884912343621, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_2 (.cons lp_3 (.cons lp_9 (.cons lp_10 (.cons lp_302 (.cons lp_335 .nil)))))))))
private lemma lp_360 : Nat.Prime 23567721955657194776649723510218140673 := verifyPrattStep_sound 23567721955657194776649723510218140673 3 [(2, 10), (937, 1), (2729, 1), (3495219533167, 1), (2575135369222133, 1)] rfl (.cons Nat.prime_two (.cons lp_99 (.cons lp_130 (.cons lp_314 (.cons lp_323 .nil)))))
private lemma lp_361 : Nat.Prime 410716897908682995496769866714903337573 := verifyPrattStep_sound 410716897908682995496769866714903337573 2 [(2, 2), (17, 1), (61, 1), (373, 1), (265457494880237509401972762941993, 1)] rfl (.cons Nat.prime_two (.cons lp_5 (.cons lp_16 (.cons lp_61 (.cons lp_357 .nil)))))
private lemma lp_362 : Nat.Prime 31260942106937851086988820434353782113597 := verifyPrattStep_sound 31260942106937851086988820434353782113597 2 [(2, 2), (3, 2), (7, 1), (5182379, 1), (5390146523, 1), (4440908034265130232169, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_256 (.cons lp_291 (.cons lp_344 .nil))))))
private lemma lp_363 : Nat.Prime 2567189623092244449323981439041677545536149 := verifyPrattStep_sound 2567189623092244449323981439041677545536149 2 [(2, 2), (3, 1), (13, 1), (58193, 1), (282789059470568586463609095534188131, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 (.cons lp_198 (.cons lp_359 .nil)))))
private lemma lp_364 : Nat.Prime 8373094558265845827516770230329627536146799 := verifyPrattStep_sound 8373094558265845827516770230329627536146799 7 [(2, 1), (5839, 1), (47809, 1), (11197579487, 1), (1339318016517813805619527, 1)] rfl (.cons Nat.prime_two (.cons lp_148 (.cons lp_195 (.cons lp_294 (.cons lp_347 .nil)))))
private lemma lp_365 : Nat.Prime 165337136995061861490728657086431249608356451 := verifyPrattStep_sound 165337136995061861490728657086431249608356451 2 [(2, 1), (5, 2), (79, 1), (461096189, 1), (90778245483882153483569567724259, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_20 (.cons lp_281 (.cons lp_356 .nil)))))
private lemma lp_366 : Nat.Prime 334130122469124376448502703576854973706716799 := verifyPrattStep_sound 334130122469124376448502703576854973706716799 17 [(2, 1), (27598490420822947, 1), (6053413019594444547884628917, 1)] rfl (.cons Nat.prime_two (.cons lp_329 (.cons lp_353 .nil)))
private lemma lp_367 : Nat.Prime 472362132581542660756039516449996870043763098571 := verifyPrattStep_sound 472362132581542660756039516449996870043763098571 2 [(2, 1), (5, 1), (2309, 1), (4676323, 1), (3339337037807, 1), (1310045520555081872947393, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_125 (.cons lp_254 (.cons lp_313 (.cons lp_346 .nil))))))
private lemma lp_368 : Nat.Prime 166537906346951949512555048980432872272371711730863 := verifyPrattStep_sound 166537906346951949512555048980432872272371711730863 5 [(2, 1), (3, 1), (47, 1), (53, 1), (139, 1), (6917, 1), (12882676069, 1), (15427219380457, 1), (58312519269211093, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_13 (.cons lp_14 (.cons lp_32 (.cons lp_153 (.cons lp_296 (.cons lp_318 (.cons lp_331 .nil)))))))))
private lemma lp_369 : Nat.Prime 7605097443758365136139127684454071607399120106122204869 := verifyPrattStep_sound 7605097443758365136139127684454071607399120106122204869 11 [(2, 2), (3, 1), (7, 1), (4931, 1), (7152083, 1), (2567189623092244449323981439041677545536149, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_2 (.cons lp_143 (.cons lp_257 (.cons lp_363 .nil))))))
private lemma lp_370 : Nat.Prime 172065054976772107675581285529480503164616022973170886021 := verifyPrattStep_sound 172065054976772107675581285529480503164616022973170886021 2 [(2, 2), (5, 1), (7, 1), (146783975557, 1), (8373094558265845827516770230329627536146799, 1)] rfl (.cons Nat.prime_two (.cons lp_1 (.cons lp_2 (.cons lp_303 (.cons lp_364 .nil)))))
private lemma lp_371 : Nat.Prime 297944641350014385275436610378443430138886610872100450151 := verifyPrattStep_sound 297944641350014385275436610378443430138886610872100450151 21 [(2, 1), (3, 1), (5, 2), (11927, 1), (166537906346951949512555048980432872272371711730863, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_170 (.cons lp_368 .nil)))))
private lemma lp_372 : Nat.Prime 273555355051988393946924422809812955718146350217215709137931 := verifyPrattStep_sound 273555355051988393946924422809812955718146350217215709137931 3 [(2, 1), (3, 1), (5, 1), (11, 1), (109, 1), (7605097443758365136139127684454071607399120106122204869, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_1 (.cons lp_3 (.cons lp_27 (.cons lp_369 .nil))))))
private lemma lp_373 : Nat.Prime 40687297931583212434454439521483153605327032354191178561100493 := verifyPrattStep_sound 40687297931583212434454439521483153605327032354191178561100493 2 [(2, 2), (4037183, 1), (106906181114016397, 1), (23567721955657194776649723510218140673, 1)] rfl (.cons Nat.prime_two (.cons lp_252 (.cons lp_332 (.cons lp_360 .nil))))
private lemma lp_374 : Nat.Prime 6297297448939257420492825692420433831955731153612194642748437393 := verifyPrattStep_sound 6297297448939257420492825692420433831955731153612194642748437393 5 [(2, 4), (7, 1), (31, 1), (83, 1), (127, 1), (172065054976772107675581285529480503164616022973170886021, 1)] rfl (.cons Nat.prime_two (.cons lp_2 (.cons lp_9 (.cons lp_21 (.cons lp_29 (.cons lp_370 .nil))))))
private lemma lp_375 : Nat.Prime 30463286638653519166134094991866993173323371437334932151335007280987 := verifyPrattStep_sound 30463286638653519166134094991866993173323371437334932151335007280987 2 [(2, 1), (691, 1), (7057, 1), (2380463, 1), (31569287, 1), (178448335245923551, 1), (232921665463855065155015814569, 1)] rfl (.cons Nat.prime_two (.cons lp_85 (.cons lp_155 (.cons lp_248 (.cons lp_265 (.cons lp_334 (.cons lp_355 .nil)))))))
private lemma lp_376 : Nat.Prime 61471288489178400502227511463990027154771532183167217954139642300211427949197 := verifyPrattStep_sound 61471288489178400502227511463990027154771532183167217954139642300211427949197 2 [(2, 2), (3, 4), (569, 1), (26360903, 1), (1625900707, 1), (47053325621, 1), (165337136995061861490728657086431249608356451, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_75 (.cons lp_263 (.cons lp_285 (.cons lp_301 (.cons lp_365 .nil)))))))
private lemma lp_377 : Nat.Prime 446092199703710200243488189611814726284358184224501445344992905869145850914339049 := verifyPrattStep_sound 446092199703710200243488189611814726284358184224501445344992905869145850914339049 3 [(2, 3), (19, 1), (653, 1), (2653541220611, 1), (3585642171096043, 1), (472362132581542660756039516449996870043763098571, 1)] rfl (.cons Nat.prime_two (.cons lp_6 (.cons lp_83 (.cons lp_312 (.cons lp_324 (.cons lp_367 .nil))))))
private lemma lp_378 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 3 [(2, 1), (3, 1), (11, 1), (409, 1), (9011, 1), (9829, 1), (6708178025567341, 1), (6297297448939257420492825692420433831955731153612194642748437393, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_3 (.cons lp_63 (.cons lp_160 (.cons lp_164 (.cons lp_327 (.cons lp_374 .nil))))))))
private lemma lp_379 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929 7 [(2, 3), (3, 1), (17, 1), (1567, 1), (14731071218372842851056069, 1), (553143617296955601932204753, 1), (19386837104810232468830979355794989, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_5 (.cons lp_118 (.cons lp_349 (.cons lp_352 (.cons lp_358 .nil)))))))
private lemma lp_380 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139 2 [(2, 1), (3, 2), (929, 1), (248827, 1), (81467999847607904321136377, 1), (297944641350014385275436610378443430138886610872100450151, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_98 (.cons lp_224 (.cons lp_351 (.cons lp_371 .nil))))))
private lemma lp_381 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349 2 [(2, 2), (3, 1), (31, 1), (991, 1), (1110031619, 1), (6065932345248247, 1), (40687297931583212434454439521483153605327032354191178561100493, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_9 (.cons lp_102 (.cons lp_284 (.cons lp_326 (.cons lp_373 .nil)))))))
private lemma lp_382 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559 3 [(2, 1), (3, 1), (23, 1), (4783, 1), (5022872233605666871, 1), (30463286638653519166134094991866993173323371437334932151335007280987, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_7 (.cons lp_142 (.cons lp_337 (.cons lp_375 .nil))))))
private lemma lp_383 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769 7 [(2, 4), (3, 3), (97, 1), (157351, 1), (55993568495231890452157, 1), (273555355051988393946924422809812955718146350217215709137931, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_23 (.cons lp_217 (.cons lp_345 (.cons lp_372 .nil))))))
private lemma lp_384 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979 3 [(2, 1), (3, 1), (13, 1), (4975823, 1), (1058408119, 1), (631331429277859, 1), (1165527773351003, 1), (334130122469124376448502703576854973706716799, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_4 (.cons lp_255 (.cons lp_282 (.cons lp_321 (.cons lp_322 (.cons lp_366 .nil))))))))
private lemma lp_385 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189 7 [(2, 2), (3, 1), (59, 1), (319779389, 1), (446092199703710200243488189611814726284358184224501445344992905869145850914339049, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_15 (.cons lp_277 (.cons lp_377 .nil)))))
private lemma lp_386 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399 3 [(2, 1), (3, 2), (199, 1), (475141, 1), (965357, 1), (61471288489178400502227511463990027154771532183167217954139642300211427949197, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_42 (.cons lp_234 (.cons lp_241 (.cons lp_376 .nil))))))
private lemma lp_387 : Nat.Prime 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609 := verifyPrattStep_sound 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609 7 [(2, 3), (3, 1), (327757380757, 1), (410716897908682995496769866714903337573, 1), (31260942106937851086988820434353782113597, 1)] rfl (.cons Nat.prime_two (.cons lp_0 (.cons lp_308 (.cons lp_361 (.cons lp_362 .nil)))))

private def P10 : ℕ := 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719
private lemma k10_prime_0 : Nat.Prime (P10 + 0 * 210) := lp_378
private lemma k10_prime_1 : Nat.Prime (P10 + 1 * 210) := lp_379
private lemma k10_prime_2 : Nat.Prime (P10 + 2 * 210) := lp_380
private lemma k10_prime_3 : Nat.Prime (P10 + 3 * 210) := lp_381
private lemma k10_prime_4 : Nat.Prime (P10 + 4 * 210) := lp_382
private lemma k10_prime_5 : Nat.Prime (P10 + 5 * 210) := lp_383
private lemma k10_prime_6 : Nat.Prime (P10 + 6 * 210) := lp_384
private lemma k10_prime_7 : Nat.Prime (P10 + 7 * 210) := lp_385
private lemma k10_prime_8 : Nat.Prime (P10 + 8 * 210) := lp_386
private lemma k10_prime_9 : Nat.Prime (P10 + 9 * 210) := lp_387

private lemma fermat2_not_prime {m : ℕ} (hm2 : 2 < m) (hm320 : m < bound320) (hfail : powMod 2 (m - 1) m ≠ 1) :
    ¬ Nat.Prime m := by
  intro hp
  have : NeZero m := ⟨by omega⟩
  have hcop : Nat.Coprime 2 m := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.2 (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : u ^ Fintype.card (ZMod m)ˣ = 1 := pow_card_eq_one
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hu
  have hval : ((u ^ (m - 1) : (ZMod m)ˣ) : ZMod m) = 1 := by rw [hu]; simp
  simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at hval
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff] at hval
  simp only [Nat.ModEq] at hval
  rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
  have hm1_lt : m - 1 < bound320 := by omega
  rw [powMod_eq _ _ _ hm1_lt] at hfail
  exact hfail hval

private def verifyGapRowHybrid (base j : ℕ) : List ℕ → Bool
  | [] => true
  | f :: rest =>
    let m := base + j
    let ok :=
      match f == 0 with
      | true => (Nat.ble 3 m) && (Nat.ble (m + 1) bound320) && (powMod 2 (m - 1) m != 1)
      | false => (Nat.ble 2 f) && (Nat.ble (f + 1) m) && (m % f == 0)
    ok && verifyGapRowHybrid base (j + 1) rest

private lemma verifyGapRowHybrid_sound (base j : ℕ) (fs : List ℕ)
    (h : verifyGapRowHybrid base j fs = true) :
    ∀ t < fs.length, ¬ Nat.Prime (base + (j + t)) := by
  induction fs generalizing j with
  | nil => simp
  | cons f rest ih =>
    intro t ht
    simp only [verifyGapRowHybrid, Bool.and_eq_true] at h
    rcases t with _ | t'
    · simp only [Nat.add_zero]
      by_cases hf0 : f = 0
      · subst hf0
        simp only [beq_self_eq_true, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne] at h
        exact fermat2_not_prime (by omega) (by omega) h.1.2
      · have hbeq : (f == 0) = false := beq_false_of_ne hf0
        rw [hbeq] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
        intro hp
        have hdvd : f ∣ base + j := Nat.dvd_of_mod_eq_zero h.1.2
        rcases hp.eq_one_or_self_of_dvd f hdvd with h1 | h2 <;> omega
    · simp only [List.length_cons] at ht
      have h' := ih (j + 1) h.2 t' (by omega)
      convert h' using 2; omega

private def k10_gap_0_0 : List ℕ := [2, 3, 2, 264275171, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 61, 2]
private lemma k10_gap_ok_0_0 : verifyGapRowHybrid (P10 + 0 * 210) 1 k10_gap_0_0 = true := rfl
private lemma k10_gap_len_0_0 : k10_gap_0_0.length = 19 := rfl
private def k10_gap_0_1 : List ℕ := [3, 2, 17, 2, 13, 2, 3, 2, 137, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3]
private lemma k10_gap_ok_0_1 : verifyGapRowHybrid (P10 + 0 * 210) 20 k10_gap_0_1 = true := rfl
private lemma k10_gap_len_0_1 : k10_gap_0_1.length = 19 := rfl
private def k10_gap_0_2 : List ℕ := [2, 31, 2, 73, 2, 3, 2, 5, 2, 19, 2, 3, 2, 41, 2, 11, 2, 3, 2]
private lemma k10_gap_ok_0_2 : verifyGapRowHybrid (P10 + 0 * 210) 39 k10_gap_0_2 = true := rfl
private lemma k10_gap_len_0_2 : k10_gap_0_2.length = 19 := rfl
private def k10_gap_0_3 : List ℕ := [7, 2, 29, 2, 3, 2, 103, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_0_3 : verifyGapRowHybrid (P10 + 0 * 210) 58 k10_gap_0_3 = true := rfl
private lemma k10_gap_len_0_3 : k10_gap_0_3.length = 19 := rfl
private def k10_gap_0_4 : List ℕ := [2, 47, 2, 3, 2, 43, 2, 71, 2, 3, 2, 67, 2, 17, 2, 3, 2, 139, 2]
private lemma k10_gap_ok_0_4 : verifyGapRowHybrid (P10 + 0 * 210) 77 k10_gap_0_4 = true := rfl
private lemma k10_gap_len_0_4 : k10_gap_0_4.length = 19 := rfl
private def k10_gap_0_5 : List ℕ := [5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 151, 2, 3, 2, 59, 2, 7]
private lemma k10_gap_ok_0_5 : verifyGapRowHybrid (P10 + 0 * 210) 96 k10_gap_0_5 = true := rfl
private lemma k10_gap_len_0_5 : k10_gap_0_5.length = 19 := rfl
private def k10_gap_0_6 : List ℕ := [2, 3, 2, 29, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 89, 2, 46742406203, 2]
private lemma k10_gap_ok_0_6 : verifyGapRowHybrid (P10 + 0 * 210) 115 k10_gap_0_6 = true := rfl
private lemma k10_gap_len_0_6 : k10_gap_0_6.length = 19 := rfl
private def k10_gap_0_7 : List ℕ := [3, 2, 5, 2, 83, 2, 3, 2, 7, 2, 37, 2, 3, 2, 179, 2, 127, 2, 3]
private lemma k10_gap_ok_0_7 : verifyGapRowHybrid (P10 + 0 * 210) 134 k10_gap_0_7 = true := rfl
private lemma k10_gap_len_0_7 : k10_gap_0_7.length = 19 := rfl
private def k10_gap_0_8 : List ℕ := [2, 13, 2, 5, 2, 3, 2, 85176977, 2, 19, 2, 3, 2, 5, 2, 43, 2, 3, 2]
private lemma k10_gap_ok_0_8 : verifyGapRowHybrid (P10 + 0 * 210) 153 k10_gap_0_8 = true := rfl
private lemma k10_gap_len_0_8 : k10_gap_0_8.length = 19 := rfl
private def k10_gap_0_9 : List ℕ := [23, 2, 163, 2, 3, 2, 13121, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 109]
private lemma k10_gap_ok_0_9 : verifyGapRowHybrid (P10 + 0 * 210) 172 k10_gap_0_9 = true := rfl
private lemma k10_gap_len_0_9 : k10_gap_0_9.length = 19 := rfl
private def k10_gap_0_10 : List ℕ := [2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 173, 2, 149, 2, 3, 2, 11, 2]
private lemma k10_gap_ok_0_10 : verifyGapRowHybrid (P10 + 0 * 210) 191 k10_gap_0_10 = true := rfl
private lemma k10_gap_len_0_10 : k10_gap_0_10.length = 19 := rfl
private def k10_gap_1_0 : List ℕ := [2, 3, 2, 49529759, 2, 5, 2, 3, 2, 339450401, 2, 67, 2, 3, 2, 5, 2, 4271, 2]
private lemma k10_gap_ok_1_0 : verifyGapRowHybrid (P10 + 1 * 210) 1 k10_gap_1_0 = true := rfl
private lemma k10_gap_len_1_0 : k10_gap_1_0.length = 19 := rfl
private def k10_gap_1_1 : List ℕ := [3, 2, 13, 2, 29, 2, 3, 2, 19, 2, 7, 2, 3, 2, 601, 2, 5, 2, 3]
private lemma k10_gap_ok_1_1 : verifyGapRowHybrid (P10 + 1 * 210) 20 k10_gap_1_1 = true := rfl
private lemma k10_gap_len_1_1 : k10_gap_1_1.length = 19 := rfl
private def k10_gap_1_2 : List ℕ := [2, 263, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 61, 2, 23, 2, 3, 2]
private lemma k10_gap_ok_1_2 : verifyGapRowHybrid (P10 + 1 * 210) 39 k10_gap_1_2 = true := rfl
private lemma k10_gap_len_1_2 : k10_gap_1_2.length = 19 := rfl
private def k10_gap_1_3 : List ℕ := [7, 2, 103, 2, 3, 2, 11, 2, 5, 2, 3, 2, 79, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_1_3 : verifyGapRowHybrid (P10 + 1 * 210) 58 k10_gap_1_3 = true := rfl
private lemma k10_gap_len_1_3 : k10_gap_1_3.length = 19 := rfl
private def k10_gap_1_4 : List ℕ := [2, 31, 2, 3, 2, 29, 2, 17, 2, 3, 2, 41, 2, 258173, 2, 3, 2, 83, 2]
private lemma k10_gap_ok_1_4 : verifyGapRowHybrid (P10 + 1 * 210) 77 k10_gap_1_4 = true := rfl
private lemma k10_gap_len_1_4 : k10_gap_1_4.length = 19 := rfl
private def k10_gap_1_5 : List ℕ := [5, 2, 3, 2, 7, 2, 251, 2, 3, 2, 5, 2, 11, 2, 3, 2, 2850873911694308033, 2, 7]
private lemma k10_gap_ok_1_5 : verifyGapRowHybrid (P10 + 1 * 210) 96 k10_gap_1_5 = true := rfl
private lemma k10_gap_len_1_5 : k10_gap_1_5.length = 19 := rfl
private def k10_gap_1_6 : List ℕ := [2, 3, 2, 17, 2, 53, 2, 3, 2, 73, 2, 5, 2, 3, 2, 11, 2, 167, 2]
private lemma k10_gap_ok_1_6 : verifyGapRowHybrid (P10 + 1 * 210) 115 k10_gap_1_6 = true := rfl
private lemma k10_gap_len_1_6 : k10_gap_1_6.length = 19 := rfl
private def k10_gap_1_7 : List ℕ := [3, 2, 5, 2, 59, 2, 3, 2, 7, 2, 938989, 2, 3, 2, 157, 2, 47, 2, 3]
private lemma k10_gap_ok_1_7 : verifyGapRowHybrid (P10 + 1 * 210) 134 k10_gap_1_7 = true := rfl
private lemma k10_gap_len_1_7 : k10_gap_1_7.length = 19 := rfl
private def k10_gap_1_8 : List ℕ := [2, 563, 2, 5, 2, 3, 2, 97, 2, 139, 2, 3, 2, 5, 2, 181, 2, 3, 2]
private lemma k10_gap_ok_1_8 : verifyGapRowHybrid (P10 + 1 * 210) 153 k10_gap_1_8 = true := rfl
private lemma k10_gap_len_1_8 : k10_gap_1_8.length = 19 := rfl
private def k10_gap_1_9 : List ℕ := [113, 2, 11, 2, 3, 2, 13, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 223]
private lemma k10_gap_ok_1_9 : verifyGapRowHybrid (P10 + 1 * 210) 172 k10_gap_1_9 = true := rfl
private lemma k10_gap_len_1_9 : k10_gap_1_9.length = 19 := rfl
private def k10_gap_1_10 : List ℕ := [2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 13, 2, 3, 2, 191, 2]
private lemma k10_gap_ok_1_10 : verifyGapRowHybrid (P10 + 1 * 210) 191 k10_gap_1_10 = true := rfl
private lemma k10_gap_len_1_10 : k10_gap_1_10.length = 19 := rfl
private def k10_gap_2_0 : List ℕ := [2, 3, 2, 367, 2, 5, 2, 3, 2, 17, 2, 46630411, 2, 3, 2, 5, 2, 79, 2]
private lemma k10_gap_ok_2_0 : verifyGapRowHybrid (P10 + 2 * 210) 1 k10_gap_2_0 = true := rfl
private lemma k10_gap_len_2_0 : k10_gap_2_0.length = 19 := rfl
private def k10_gap_2_1 : List ℕ := [3, 2, 487, 2, 302573737, 2, 3, 2, 23, 2, 7, 2, 3, 2, 47, 2, 5, 2, 3]
private lemma k10_gap_ok_2_1 : verifyGapRowHybrid (P10 + 2 * 210) 20 k10_gap_2_1 = true := rfl
private lemma k10_gap_len_2_1 : k10_gap_2_1.length = 19 := rfl
private def k10_gap_2_2 : List ℕ := [2, 2741, 2, 41, 2, 3, 2, 5, 2, 6291211, 2, 3, 2, 11, 2, 31, 2, 3, 2]
private lemma k10_gap_ok_2_2 : verifyGapRowHybrid (P10 + 2 * 210) 39 k10_gap_2_2 = true := rfl
private lemma k10_gap_len_2_2 : k10_gap_2_2.length = 19 := rfl
private def k10_gap_2_3 : List ℕ := [7, 2, 73, 2, 3, 2, 3329, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_2_3 : verifyGapRowHybrid (P10 + 2 * 210) 58 k10_gap_2_3 = true := rfl
private lemma k10_gap_len_2_3 : k10_gap_2_3.length = 19 := rfl
private def k10_gap_2_4 : List ℕ := [2, 17, 2, 3, 2, 149, 2, 19, 2, 3, 2, 2602793, 2, 71, 2, 3, 2, 37, 2]
private lemma k10_gap_ok_2_4 : verifyGapRowHybrid (P10 + 2 * 210) 77 k10_gap_2_4 = true := rfl
private lemma k10_gap_len_2_4 : k10_gap_2_4.length = 19 := rfl
private def k10_gap_2_5 : List ℕ := [5, 2, 3, 2, 7, 2, 11597, 2, 3, 2, 5, 2, 107, 2, 3, 2, 17, 2, 7]
private lemma k10_gap_ok_2_5 : verifyGapRowHybrid (P10 + 2 * 210) 96 k10_gap_2_5 = true := rfl
private lemma k10_gap_len_2_5 : k10_gap_2_5.length = 19 := rfl
private def k10_gap_2_6 : List ℕ := [2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 241, 2, 739, 2]
private lemma k10_gap_ok_2_6 : verifyGapRowHybrid (P10 + 2 * 210) 115 k10_gap_2_6 = true := rfl
private lemma k10_gap_len_2_6 : k10_gap_2_6.length = 19 := rfl
private def k10_gap_2_7 : List ℕ := [3, 2, 5, 2, 61984871503, 2, 3, 2, 7, 2, 97, 2, 3, 2, 1657871, 2, 13, 2, 3]
private lemma k10_gap_ok_2_7 : verifyGapRowHybrid (P10 + 2 * 210) 134 k10_gap_2_7 = true := rfl
private lemma k10_gap_len_2_7 : k10_gap_2_7.length = 19 := rfl
private def k10_gap_2_8 : List ℕ := [2, 381223, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2]
private lemma k10_gap_ok_2_8 : verifyGapRowHybrid (P10 + 2 * 210) 153 k10_gap_2_8 = true := rfl
private lemma k10_gap_len_2_8 : k10_gap_2_8.length = 19 := rfl
private def k10_gap_2_9 : List ℕ := [193, 2, 819355779317, 2, 3, 2, 31, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 613]
private lemma k10_gap_ok_2_9 : verifyGapRowHybrid (P10 + 2 * 210) 172 k10_gap_2_9 = true := rfl
private lemma k10_gap_len_2_9 : k10_gap_2_9.length = 19 := rfl
private def k10_gap_2_10 : List ℕ := [2, 5143321, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 67, 2, 3, 2, 61, 2]
private lemma k10_gap_ok_2_10 : verifyGapRowHybrid (P10 + 2 * 210) 191 k10_gap_2_10 = true := rfl
private lemma k10_gap_len_2_10 : k10_gap_2_10.length = 19 := rfl
private def k10_gap_3_0 : List ℕ := [2, 3, 2, 17, 2, 5, 2, 3, 2, 29, 2, 47, 2, 3, 2, 5, 2, 11, 2]
private lemma k10_gap_ok_3_0 : verifyGapRowHybrid (P10 + 3 * 210) 1 k10_gap_3_0 = true := rfl
private lemma k10_gap_len_3_0 : k10_gap_3_0.length = 19 := rfl
private def k10_gap_3_1 : List ℕ := [3, 2, 71, 2, 32183, 2, 3, 2, 127, 2, 7, 2, 3, 2, 89, 2, 5, 2, 3]
private lemma k10_gap_ok_3_1 : verifyGapRowHybrid (P10 + 3 * 210) 20 k10_gap_3_1 = true := rfl
private lemma k10_gap_len_3_1 : k10_gap_3_1.length = 19 := rfl
private def k10_gap_3_2 : List ℕ := [2, 11, 2, 157, 2, 3, 2, 5, 2, 23, 2, 3, 2, 103, 2, 43, 2, 3, 2]
private lemma k10_gap_ok_3_2 : verifyGapRowHybrid (P10 + 3 * 210) 39 k10_gap_3_2 = true := rfl
private lemma k10_gap_len_3_2 : k10_gap_3_2.length = 19 := rfl
private def k10_gap_3_3 : List ℕ := [7, 2, 780694655124869, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_3_3 : verifyGapRowHybrid (P10 + 3 * 210) 58 k10_gap_3_3 = true := rfl
private lemma k10_gap_len_3_3 : k10_gap_3_3.length = 19 := rfl
private def k10_gap_3_4 : List ℕ := [2, 41, 2, 3, 2, 151, 2, 11, 2, 3, 2, 4679, 2, 313, 2, 3, 2, 23, 2]
private lemma k10_gap_ok_3_4 : verifyGapRowHybrid (P10 + 3 * 210) 77 k10_gap_3_4 = true := rfl
private lemma k10_gap_len_3_4 : k10_gap_3_4.length = 19 := rfl
private def k10_gap_3_5 : List ℕ := [5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 5429087, 2, 3, 2, 107, 2, 7]
private lemma k10_gap_ok_3_5 : verifyGapRowHybrid (P10 + 3 * 210) 96 k10_gap_3_5 = true := rfl
private lemma k10_gap_len_3_5 : k10_gap_3_5.length = 19 := rfl
private def k10_gap_3_6 : List ℕ := [2, 3, 2, 2347, 2, 61, 2, 3, 2, 53, 2, 5, 2, 3, 2, 281, 2, 137808721, 2]
private lemma k10_gap_ok_3_6 : verifyGapRowHybrid (P10 + 3 * 210) 115 k10_gap_3_6 = true := rfl
private lemma k10_gap_len_3_6 : k10_gap_3_6.length = 19 := rfl
private def k10_gap_3_7 : List ℕ := [3, 2, 5, 2, 144456976813, 2, 3, 2, 7, 2, 20963, 2, 3, 2, 13, 2, 11, 2, 3]
private lemma k10_gap_ok_3_7 : verifyGapRowHybrid (P10 + 3 * 210) 134 k10_gap_3_7 = true := rfl
private lemma k10_gap_len_3_7 : k10_gap_3_7.length = 19 := rfl
private def k10_gap_3_8 : List ℕ := [2, 31, 2, 5, 2, 3, 2, 41, 2, 131, 2, 3, 2, 5, 2, 0, 2, 3, 2]
private lemma k10_gap_ok_3_8 : verifyGapRowHybrid (P10 + 3 * 210) 153 k10_gap_3_8 = true := rfl
private lemma k10_gap_len_3_8 : k10_gap_3_8.length = 19 := rfl
private def k10_gap_3_9 : List ℕ := [11, 2, 13, 2, 3, 2, 19, 2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59]
private lemma k10_gap_ok_3_9 : verifyGapRowHybrid (P10 + 3 * 210) 172 k10_gap_3_9 = true := rfl
private lemma k10_gap_len_3_9 : k10_gap_3_9.length = 19 := rfl
private def k10_gap_3_10 : List ℕ := [2, 153156257, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 113, 2, 3, 2, 17, 2]
private lemma k10_gap_ok_3_10 : verifyGapRowHybrid (P10 + 3 * 210) 191 k10_gap_3_10 = true := rfl
private lemma k10_gap_len_3_10 : k10_gap_3_10.length = 19 := rfl
private def k10_gap_4_0 : List ℕ := [2, 3, 2, 109, 2, 5, 2, 3, 2, 137, 2, 937, 2, 3, 2, 5, 2, 227, 2]
private lemma k10_gap_ok_4_0 : verifyGapRowHybrid (P10 + 4 * 210) 1 k10_gap_4_0 = true := rfl
private lemma k10_gap_len_4_0 : k10_gap_4_0.length = 19 := rfl
private def k10_gap_4_1 : List ℕ := [3, 2, 23, 2, 179, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3]
private lemma k10_gap_ok_4_1 : verifyGapRowHybrid (P10 + 4 * 210) 20 k10_gap_4_1 = true := rfl
private lemma k10_gap_len_4_1 : k10_gap_4_1.length = 19 := rfl
private def k10_gap_4_2 : List ℕ := [2, 0, 2, 13, 2, 3, 2, 5, 2, 103, 2, 3, 2, 67, 2, 173, 2, 3, 2]
private lemma k10_gap_ok_4_2 : verifyGapRowHybrid (P10 + 4 * 210) 39 k10_gap_4_2 = true := rfl
private lemma k10_gap_len_4_2 : k10_gap_4_2.length = 19 := rfl
private def k10_gap_4_3 : List ℕ := [7, 2, 3499, 2, 3, 2, 1009, 2, 5, 2, 3, 2, 269, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_4_3 : verifyGapRowHybrid (P10 + 4 * 210) 58 k10_gap_4_3 = true := rfl
private lemma k10_gap_len_4_3 : k10_gap_4_3.length = 19 := rfl
private def k10_gap_4_4 : List ℕ := [2, 73, 2, 3, 2, 19, 2, 47, 2, 3, 2, 139, 2, 29, 2, 3, 2, 11, 2]
private lemma k10_gap_ok_4_4 : verifyGapRowHybrid (P10 + 4 * 210) 77 k10_gap_4_4 = true := rfl
private lemma k10_gap_len_4_4 : k10_gap_4_4.length = 19 := rfl
private def k10_gap_4_5 : List ℕ := [5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 603311, 2, 3, 2, 97, 2, 7]
private lemma k10_gap_ok_4_5 : verifyGapRowHybrid (P10 + 4 * 210) 96 k10_gap_4_5 = true := rfl
private lemma k10_gap_len_4_5 : k10_gap_4_5.length = 19 := rfl
private def k10_gap_4_6 : List ℕ := [2, 3, 2, 37, 2, 13, 2, 3, 2, 4871, 2, 5, 2, 3, 2, 31, 2, 2699, 2]
private lemma k10_gap_ok_4_6 : verifyGapRowHybrid (P10 + 4 * 210) 115 k10_gap_4_6 = true := rfl
private lemma k10_gap_len_4_6 : k10_gap_4_6.length = 19 := rfl
private def k10_gap_4_7 : List ℕ := [3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 12215512271, 2, 3, 2, 29, 2, 397, 2, 3]
private lemma k10_gap_ok_4_7 : verifyGapRowHybrid (P10 + 4 * 210) 134 k10_gap_4_7 = true := rfl
private lemma k10_gap_len_4_7 : k10_gap_4_7.length = 19 := rfl
private def k10_gap_4_8 : List ℕ := [2, 61, 2, 5, 2, 3, 2, 11, 2, 101, 2, 3, 2, 5, 2, 17, 2, 3, 2]
private lemma k10_gap_ok_4_8 : verifyGapRowHybrid (P10 + 4 * 210) 153 k10_gap_4_8 = true := rfl
private lemma k10_gap_len_4_8 : k10_gap_4_8.length = 19 := rfl
private def k10_gap_4_9 : List ℕ := [13, 2, 151, 2, 3, 2, 47, 2, 89, 2, 3, 2, 7, 2, 5, 2, 3, 2, 27259]
private lemma k10_gap_ok_4_9 : verifyGapRowHybrid (P10 + 4 * 210) 172 k10_gap_4_9 = true := rfl
private lemma k10_gap_len_4_9 : k10_gap_4_9.length = 19 := rfl
private def k10_gap_4_10 : List ℕ := [2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 11, 2, 3, 2, 431, 2]
private lemma k10_gap_ok_4_10 : verifyGapRowHybrid (P10 + 4 * 210) 191 k10_gap_4_10 = true := rfl
private lemma k10_gap_len_4_10 : k10_gap_4_10.length = 19 := rfl
private def k10_gap_5_0 : List ℕ := [2, 3, 2, 131, 2, 5, 2, 3, 2, 113, 2, 109, 2, 3, 2, 5, 2, 0, 2]
private lemma k10_gap_ok_5_0 : verifyGapRowHybrid (P10 + 5 * 210) 1 k10_gap_5_0 = true := rfl
private lemma k10_gap_len_5_0 : k10_gap_5_0.length = 19 := rfl
private def k10_gap_5_1 : List ℕ := [3, 2, 53, 2, 19, 2, 3, 2, 71, 2, 7, 2, 3, 2, 111156165179, 2, 5, 2, 3]
private lemma k10_gap_ok_5_1 : verifyGapRowHybrid (P10 + 5 * 210) 20 k10_gap_5_1 = true := rfl
private lemma k10_gap_len_5_1 : k10_gap_5_1.length = 19 := rfl
private def k10_gap_5_2 : List ℕ := [2, 13, 2, 23, 2, 3, 2, 5, 2, 149, 2, 3, 2, 181, 2, 29, 2, 3, 2]
private lemma k10_gap_ok_5_2 : verifyGapRowHybrid (P10 + 5 * 210) 39 k10_gap_5_2 = true := rfl
private lemma k10_gap_len_5_2 : k10_gap_5_2.length = 19 := rfl
private def k10_gap_5_3 : List ℕ := [7, 2, 11, 2, 3, 2, 43, 2, 5, 2, 3, 2, 3253, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_5_3 : verifyGapRowHybrid (P10 + 5 * 210) 58 k10_gap_5_3 = true := rfl
private lemma k10_gap_len_5_3 : k10_gap_5_3.length = 19 := rfl
private def k10_gap_5_4 : List ℕ := [2, 331, 2, 3, 2, 11, 2, 83, 2, 3, 2, 23, 2, 2693, 2, 3, 2, 17, 2]
private lemma k10_gap_ok_5_4 : verifyGapRowHybrid (P10 + 5 * 210) 77 k10_gap_5_4 = true := rfl
private lemma k10_gap_len_5_4 : k10_gap_5_4.length = 19 := rfl
private def k10_gap_5_5 : List ℕ := [5, 2, 3, 2, 7, 2, 163, 2, 3, 2, 5, 2, 367, 2, 3, 2, 29, 2, 7]
private lemma k10_gap_ok_5_5 : verifyGapRowHybrid (P10 + 5 * 210) 96 k10_gap_5_5 = true := rfl
private lemma k10_gap_len_5_5 : k10_gap_5_5.length = 19 := rfl
private def k10_gap_5_6 : List ℕ := [2, 3, 2, 13, 2, 107, 2, 3, 2, 59, 2, 5, 2, 3, 2, 37, 2, 191, 2]
private lemma k10_gap_ok_5_6 : verifyGapRowHybrid (P10 + 5 * 210) 115 k10_gap_5_6 = true := rfl
private lemma k10_gap_len_5_6 : k10_gap_5_6.length = 19 := rfl
private def k10_gap_5_7 : List ℕ := [3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3]
private lemma k10_gap_ok_5_7 : verifyGapRowHybrid (P10 + 5 * 210) 134 k10_gap_5_7 = true := rfl
private lemma k10_gap_len_5_7 : k10_gap_5_7.length = 19 := rfl
private def k10_gap_5_8 : List ℕ := [2, 101, 2, 5, 2, 3, 2, 73, 2, 17, 2, 3, 2, 5, 2, 31, 2, 3, 2]
private lemma k10_gap_ok_5_8 : verifyGapRowHybrid (P10 + 5 * 210) 153 k10_gap_5_8 = true := rfl
private lemma k10_gap_len_5_8 : k10_gap_5_8.length = 19 := rfl
private def k10_gap_5_9 : List ℕ := [179, 2, 1949, 2, 3, 2, 79, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 173]
private lemma k10_gap_ok_5_9 : verifyGapRowHybrid (P10 + 5 * 210) 172 k10_gap_5_9 = true := rfl
private lemma k10_gap_len_5_9 : k10_gap_5_9.length = 19 := rfl
private def k10_gap_5_10 : List ℕ := [2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11801, 2, 37, 2, 3, 2, 48301489, 2]
private lemma k10_gap_ok_5_10 : verifyGapRowHybrid (P10 + 5 * 210) 191 k10_gap_5_10 = true := rfl
private lemma k10_gap_len_5_10 : k10_gap_5_10.length = 19 := rfl
private def k10_gap_6_0 : List ℕ := [2, 3, 2, 11, 2, 5, 2, 3, 2, 3215747, 2, 13, 2, 3, 2, 5, 2, 29, 2]
private lemma k10_gap_ok_6_0 : verifyGapRowHybrid (P10 + 6 * 210) 1 k10_gap_6_0 = true := rfl
private lemma k10_gap_len_6_0 : k10_gap_6_0.length = 19 := rfl
private def k10_gap_6_1 : List ℕ := [3, 2, 41, 2, 53, 2, 3, 2, 26891, 2, 7, 2, 3, 2, 67, 2, 5, 2, 3]
private lemma k10_gap_ok_6_1 : verifyGapRowHybrid (P10 + 6 * 210) 20 k10_gap_6_1 = true := rfl
private lemma k10_gap_len_6_1 : k10_gap_6_1.length = 19 := rfl
private def k10_gap_6_2 : List ℕ := [2, 47, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 227, 2, 17, 2, 3, 2]
private lemma k10_gap_ok_6_2 : verifyGapRowHybrid (P10 + 6 * 210) 39 k10_gap_6_2 = true := rfl
private lemma k10_gap_len_6_2 : k10_gap_6_2.length = 19 := rfl
private def k10_gap_6_3 : List ℕ := [7, 2, 190507, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_6_3 : verifyGapRowHybrid (P10 + 6 * 210) 58 k10_gap_6_3 = true := rfl
private lemma k10_gap_len_6_3 : k10_gap_6_3.length = 19 := rfl
private def k10_gap_6_4 : List ℕ := [2, 10771, 2, 3, 2, 31, 2, 167, 2, 3, 2, 17, 2, 13, 2, 3, 2, 239, 2]
private lemma k10_gap_ok_6_4 : verifyGapRowHybrid (P10 + 6 * 210) 77 k10_gap_6_4 = true := rfl
private lemma k10_gap_len_6_4 : k10_gap_6_4.length = 19 := rfl
private def k10_gap_6_5 : List ℕ := [5, 2, 3, 2, 7, 2, 71, 2, 3, 2, 5, 2, 23, 2, 3, 2, 43, 2, 7]
private lemma k10_gap_ok_6_5 : verifyGapRowHybrid (P10 + 6 * 210) 96 k10_gap_6_5 = true := rfl
private lemma k10_gap_len_6_5 : k10_gap_6_5.length = 19 := rfl
private def k10_gap_6_6 : List ℕ := [2, 3, 2, 19, 2, 2389, 2, 3, 2, 107, 2, 5, 2, 3, 2, 53, 2, 0, 2]
private lemma k10_gap_ok_6_6 : verifyGapRowHybrid (P10 + 6 * 210) 115 k10_gap_6_6 = true := rfl
private lemma k10_gap_len_6_6 : k10_gap_6_6.length = 19 := rfl
private def k10_gap_6_7 : List ℕ := [3, 2, 5, 2, 137, 2, 3, 2, 7, 2, 31, 2, 3, 2, 1055591, 2, 59, 2, 3]
private lemma k10_gap_ok_6_7 : verifyGapRowHybrid (P10 + 6 * 210) 134 k10_gap_6_7 = true := rfl
private lemma k10_gap_len_6_7 : k10_gap_6_7.length = 19 := rfl
private def k10_gap_6_8 : List ℕ := [2, 23, 2, 5, 2, 3, 2, 127, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2]
private lemma k10_gap_ok_6_8 : verifyGapRowHybrid (P10 + 6 * 210) 153 k10_gap_6_8 = true := rfl
private lemma k10_gap_len_6_8 : k10_gap_6_8.length = 19 := rfl
private def k10_gap_6_9 : List ℕ := [32402617601, 2, 631, 2, 3, 2, 257, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17]
private lemma k10_gap_ok_6_9 : verifyGapRowHybrid (P10 + 6 * 210) 172 k10_gap_6_9 = true := rfl
private lemma k10_gap_len_6_9 : k10_gap_6_9.length = 19 := rfl
private def k10_gap_6_10 : List ℕ := [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 181, 2, 3, 2, 503, 2]
private lemma k10_gap_ok_6_10 : verifyGapRowHybrid (P10 + 6 * 210) 191 k10_gap_6_10 = true := rfl
private lemma k10_gap_len_6_10 : k10_gap_6_10.length = 19 := rfl
private def k10_gap_7_0 : List ℕ := [2, 3, 2, 4603, 2, 5, 2, 3, 2, 13, 2, 61, 2, 3, 2, 5, 2, 47, 2]
private lemma k10_gap_ok_7_0 : verifyGapRowHybrid (P10 + 7 * 210) 1 k10_gap_7_0 = true := rfl
private lemma k10_gap_len_7_0 : k10_gap_7_0.length = 19 := rfl
private def k10_gap_7_1 : List ℕ := [3, 2, 19, 2, 480869219, 2, 3, 2, 109, 2, 7, 2, 3, 2, 71, 2, 5, 2, 3]
private lemma k10_gap_ok_7_1 : verifyGapRowHybrid (P10 + 7 * 210) 20 k10_gap_7_1 = true := rfl
private lemma k10_gap_len_7_1 : k10_gap_7_1.length = 19 := rfl
private def k10_gap_7_2 : List ℕ := [2, 29, 2, 113, 2, 3, 2, 5, 2, 17, 2, 3, 2, 10169, 2, 26783, 2, 3, 2]
private lemma k10_gap_ok_7_2 : verifyGapRowHybrid (P10 + 7 * 210) 39 k10_gap_7_2 = true := rfl
private lemma k10_gap_len_7_2 : k10_gap_7_2.length = 19 := rfl
private def k10_gap_7_3 : List ℕ := [7, 2, 19, 2, 3, 2, 97, 2, 5, 2, 3, 2, 311, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_7_3 : verifyGapRowHybrid (P10 + 7 * 210) 58 k10_gap_7_3 = true := rfl
private lemma k10_gap_len_7_3 : k10_gap_7_3.length = 19 := rfl
private def k10_gap_7_4 : List ℕ := [2, 317, 2, 3, 2, 17, 2, 89, 2, 3, 2, 13, 2, 2011043491, 2, 3, 2, 191, 2]
private lemma k10_gap_ok_7_4 : verifyGapRowHybrid (P10 + 7 * 210) 77 k10_gap_7_4 = true := rfl
private lemma k10_gap_len_7_4 : k10_gap_7_4.length = 19 := rfl
private def k10_gap_7_5 : List ℕ := [5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 131, 2, 3, 2, 47, 2, 7]
private lemma k10_gap_ok_7_5 : verifyGapRowHybrid (P10 + 7 * 210) 96 k10_gap_7_5 = true := rfl
private lemma k10_gap_len_7_5 : k10_gap_7_5.length = 19 := rfl
private def k10_gap_7_6 : List ℕ := [2, 3, 2, 42013, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 2632037, 2, 53, 2]
private lemma k10_gap_ok_7_6 : verifyGapRowHybrid (P10 + 7 * 210) 115 k10_gap_7_6 = true := rfl
private lemma k10_gap_len_7_6 : k10_gap_7_6.length = 19 := rfl
private def k10_gap_7_7 : List ℕ := [3, 2, 5, 2, 101, 2, 3, 2, 7, 2, 157, 2, 3, 2, 151, 2, 17, 2, 3]
private lemma k10_gap_ok_7_7 : verifyGapRowHybrid (P10 + 7 * 210) 134 k10_gap_7_7 = true := rfl
private lemma k10_gap_len_7_7 : k10_gap_7_7.length = 19 := rfl
private def k10_gap_7_8 : List ℕ := [2, 37, 2, 5, 2, 3, 2, 43, 2, 83, 2, 3, 2, 5, 2, 11, 2, 3, 2]
private lemma k10_gap_ok_7_8 : verifyGapRowHybrid (P10 + 7 * 210) 153 k10_gap_7_8 = true := rfl
private lemma k10_gap_len_7_8 : k10_gap_7_8.length = 19 := rfl
private def k10_gap_7_9 : List ℕ := [0, 2, 19, 2, 3, 2, 73, 2, 1170679253581, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11]
private lemma k10_gap_ok_7_9 : verifyGapRowHybrid (P10 + 7 * 210) 172 k10_gap_7_9 = true := rfl
private lemma k10_gap_len_7_9 : k10_gap_7_9.length = 19 := rfl
private def k10_gap_7_10 : List ℕ := [2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 137, 2, 127, 2, 3, 2, 167, 2]
private lemma k10_gap_ok_7_10 : verifyGapRowHybrid (P10 + 7 * 210) 191 k10_gap_7_10 = true := rfl
private lemma k10_gap_len_7_10 : k10_gap_7_10.length = 19 := rfl
private def k10_gap_8_0 : List ℕ := [2, 3, 2, 29, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 37, 2]
private lemma k10_gap_ok_8_0 : verifyGapRowHybrid (P10 + 8 * 210) 1 k10_gap_8_0 = true := rfl
private lemma k10_gap_len_8_0 : k10_gap_8_0.length = 19 := rfl
private def k10_gap_8_1 : List ℕ := [3, 2, 79, 2, 11, 2, 3, 2, 53, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3]
private lemma k10_gap_ok_8_1 : verifyGapRowHybrid (P10 + 8 * 210) 20 k10_gap_8_1 = true := rfl
private lemma k10_gap_len_8_1 : k10_gap_8_1.length = 19 := rfl
private def k10_gap_8_2 : List ℕ := [2, 19, 2, 17, 2, 3, 2, 5, 2, 97, 2, 3, 2, 89, 2, 907, 2, 3, 2]
private lemma k10_gap_ok_8_2 : verifyGapRowHybrid (P10 + 8 * 210) 39 k10_gap_8_2 = true := rfl
private lemma k10_gap_len_8_2 : k10_gap_8_2.length = 19 := rfl
private def k10_gap_8_3 : List ℕ := [7, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 193, 2, 7, 2, 3, 2, 5]
private lemma k10_gap_ok_8_3 : verifyGapRowHybrid (P10 + 8 * 210) 58 k10_gap_8_3 = true := rfl
private lemma k10_gap_len_8_3 : k10_gap_8_3.length = 19 := rfl
private def k10_gap_8_4 : List ℕ := [2, 19, 2, 3, 2, 139, 2, 59, 2, 3, 2, 38333, 2, 11, 2, 3, 2, 41, 2]
private lemma k10_gap_ok_8_4 : verifyGapRowHybrid (P10 + 8 * 210) 77 k10_gap_8_4 = true := rfl
private lemma k10_gap_len_8_4 : k10_gap_8_4.length = 19 := rfl
private def k10_gap_8_5 : List ℕ := [5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 71, 2, 3, 2, 11, 2, 7]
private lemma k10_gap_ok_8_5 : verifyGapRowHybrid (P10 + 8 * 210) 96 k10_gap_8_5 = true := rfl
private lemma k10_gap_len_8_5 : k10_gap_8_5.length = 19 := rfl
private def k10_gap_8_6 : List ℕ := [2, 3, 2, 83, 2, 29, 2, 3, 2, 163, 2, 5, 2, 3, 2, 101, 2, 107, 2]
private lemma k10_gap_ok_8_6 : verifyGapRowHybrid (P10 + 8 * 210) 115 k10_gap_8_6 = true := rfl
private lemma k10_gap_len_8_6 : k10_gap_8_6.length = 19 := rfl
private def k10_gap_8_7 : List ℕ := [3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 17, 2, 3, 2, 23, 2, 67, 2, 3]
private lemma k10_gap_ok_8_7 : verifyGapRowHybrid (P10 + 8 * 210) 134 k10_gap_8_7 = true := rfl
private lemma k10_gap_len_8_7 : k10_gap_8_7.length = 19 := rfl
private def k10_gap_8_8 : List ℕ := [2, 19, 2, 5, 2, 3, 2, 131, 2, 1933, 2, 3, 2, 5, 2, 61, 2, 3, 2]
private lemma k10_gap_ok_8_8 : verifyGapRowHybrid (P10 + 8 * 210) 153 k10_gap_8_8 = true := rfl
private lemma k10_gap_len_8_8 : k10_gap_8_8.length = 19 := rfl
private def k10_gap_8_9 : List ℕ := [5779, 2, 521, 2, 3, 2, 11, 2, 79, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13]
private lemma k10_gap_ok_8_9 : verifyGapRowHybrid (P10 + 8 * 210) 172 k10_gap_8_9 = true := rfl
private lemma k10_gap_len_8_9 : k10_gap_8_9.length = 19 := rfl
private def k10_gap_8_10 : List ℕ := [2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 281, 2, 3, 2, 43, 2]
private lemma k10_gap_ok_8_10 : verifyGapRowHybrid (P10 + 8 * 210) 191 k10_gap_8_10 = true := rfl
private lemma k10_gap_len_8_10 : k10_gap_8_10.length = 19 := rfl

private lemma k10_all_primes : ∀ i < 10, Nat.Prime (P10 + i * 210)
  | 0, _ => k10_prime_0
  | 1, _ => k10_prime_1
  | 2, _ => k10_prime_2
  | 3, _ => k10_prime_3
  | 4, _ => k10_prime_4
  | 5, _ => k10_prime_5
  | 6, _ => k10_prime_6
  | 7, _ => k10_prime_7
  | 8, _ => k10_prime_8
  | 9, _ => k10_prime_9
  | _ + 10, hi => absurd hi (by omega)

private lemma k10_chunk19_step (base start : ℕ) (c : List ℕ)
    (hok : verifyGapRowHybrid base start c = true) (hlen : c.length = 19)
    {m : ℕ} (hm1 : base + start ≤ m) (hm2 : m < base + start + 19) : ¬ Nat.Prime m := by
  have hs := verifyGapRowHybrid_sound base start c hok (m - (base + start)) (by omega)
  have heq : m = base + (start + (m - (base + start))) := by omega
  rw [heq]; exact hs

private lemma k10_row_gaps_0 : ∀ m, P10 + 0 * 210 < m → m < P10 + (0 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 0 * 210 + 20
  · exact k10_chunk19_step (P10 + 0 * 210) 1 k10_gap_0_0 k10_gap_ok_0_0 k10_gap_len_0_0 (by omega) hc0
  by_cases hc1 : m < P10 + 0 * 210 + 39
  · exact k10_chunk19_step (P10 + 0 * 210) 20 k10_gap_0_1 k10_gap_ok_0_1 k10_gap_len_0_1 (by omega) hc1
  by_cases hc2 : m < P10 + 0 * 210 + 58
  · exact k10_chunk19_step (P10 + 0 * 210) 39 k10_gap_0_2 k10_gap_ok_0_2 k10_gap_len_0_2 (by omega) hc2
  by_cases hc3 : m < P10 + 0 * 210 + 77
  · exact k10_chunk19_step (P10 + 0 * 210) 58 k10_gap_0_3 k10_gap_ok_0_3 k10_gap_len_0_3 (by omega) hc3
  by_cases hc4 : m < P10 + 0 * 210 + 96
  · exact k10_chunk19_step (P10 + 0 * 210) 77 k10_gap_0_4 k10_gap_ok_0_4 k10_gap_len_0_4 (by omega) hc4
  by_cases hc5 : m < P10 + 0 * 210 + 115
  · exact k10_chunk19_step (P10 + 0 * 210) 96 k10_gap_0_5 k10_gap_ok_0_5 k10_gap_len_0_5 (by omega) hc5
  by_cases hc6 : m < P10 + 0 * 210 + 134
  · exact k10_chunk19_step (P10 + 0 * 210) 115 k10_gap_0_6 k10_gap_ok_0_6 k10_gap_len_0_6 (by omega) hc6
  by_cases hc7 : m < P10 + 0 * 210 + 153
  · exact k10_chunk19_step (P10 + 0 * 210) 134 k10_gap_0_7 k10_gap_ok_0_7 k10_gap_len_0_7 (by omega) hc7
  by_cases hc8 : m < P10 + 0 * 210 + 172
  · exact k10_chunk19_step (P10 + 0 * 210) 153 k10_gap_0_8 k10_gap_ok_0_8 k10_gap_len_0_8 (by omega) hc8
  by_cases hc9 : m < P10 + 0 * 210 + 191
  · exact k10_chunk19_step (P10 + 0 * 210) 172 k10_gap_0_9 k10_gap_ok_0_9 k10_gap_len_0_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 0 * 210) 191 k10_gap_0_10 k10_gap_ok_0_10 k10_gap_len_0_10 (by omega) (by omega)
private lemma k10_row_gaps_1 : ∀ m, P10 + 1 * 210 < m → m < P10 + (1 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 1 * 210 + 20
  · exact k10_chunk19_step (P10 + 1 * 210) 1 k10_gap_1_0 k10_gap_ok_1_0 k10_gap_len_1_0 (by omega) hc0
  by_cases hc1 : m < P10 + 1 * 210 + 39
  · exact k10_chunk19_step (P10 + 1 * 210) 20 k10_gap_1_1 k10_gap_ok_1_1 k10_gap_len_1_1 (by omega) hc1
  by_cases hc2 : m < P10 + 1 * 210 + 58
  · exact k10_chunk19_step (P10 + 1 * 210) 39 k10_gap_1_2 k10_gap_ok_1_2 k10_gap_len_1_2 (by omega) hc2
  by_cases hc3 : m < P10 + 1 * 210 + 77
  · exact k10_chunk19_step (P10 + 1 * 210) 58 k10_gap_1_3 k10_gap_ok_1_3 k10_gap_len_1_3 (by omega) hc3
  by_cases hc4 : m < P10 + 1 * 210 + 96
  · exact k10_chunk19_step (P10 + 1 * 210) 77 k10_gap_1_4 k10_gap_ok_1_4 k10_gap_len_1_4 (by omega) hc4
  by_cases hc5 : m < P10 + 1 * 210 + 115
  · exact k10_chunk19_step (P10 + 1 * 210) 96 k10_gap_1_5 k10_gap_ok_1_5 k10_gap_len_1_5 (by omega) hc5
  by_cases hc6 : m < P10 + 1 * 210 + 134
  · exact k10_chunk19_step (P10 + 1 * 210) 115 k10_gap_1_6 k10_gap_ok_1_6 k10_gap_len_1_6 (by omega) hc6
  by_cases hc7 : m < P10 + 1 * 210 + 153
  · exact k10_chunk19_step (P10 + 1 * 210) 134 k10_gap_1_7 k10_gap_ok_1_7 k10_gap_len_1_7 (by omega) hc7
  by_cases hc8 : m < P10 + 1 * 210 + 172
  · exact k10_chunk19_step (P10 + 1 * 210) 153 k10_gap_1_8 k10_gap_ok_1_8 k10_gap_len_1_8 (by omega) hc8
  by_cases hc9 : m < P10 + 1 * 210 + 191
  · exact k10_chunk19_step (P10 + 1 * 210) 172 k10_gap_1_9 k10_gap_ok_1_9 k10_gap_len_1_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 1 * 210) 191 k10_gap_1_10 k10_gap_ok_1_10 k10_gap_len_1_10 (by omega) (by omega)
private lemma k10_row_gaps_2 : ∀ m, P10 + 2 * 210 < m → m < P10 + (2 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 2 * 210 + 20
  · exact k10_chunk19_step (P10 + 2 * 210) 1 k10_gap_2_0 k10_gap_ok_2_0 k10_gap_len_2_0 (by omega) hc0
  by_cases hc1 : m < P10 + 2 * 210 + 39
  · exact k10_chunk19_step (P10 + 2 * 210) 20 k10_gap_2_1 k10_gap_ok_2_1 k10_gap_len_2_1 (by omega) hc1
  by_cases hc2 : m < P10 + 2 * 210 + 58
  · exact k10_chunk19_step (P10 + 2 * 210) 39 k10_gap_2_2 k10_gap_ok_2_2 k10_gap_len_2_2 (by omega) hc2
  by_cases hc3 : m < P10 + 2 * 210 + 77
  · exact k10_chunk19_step (P10 + 2 * 210) 58 k10_gap_2_3 k10_gap_ok_2_3 k10_gap_len_2_3 (by omega) hc3
  by_cases hc4 : m < P10 + 2 * 210 + 96
  · exact k10_chunk19_step (P10 + 2 * 210) 77 k10_gap_2_4 k10_gap_ok_2_4 k10_gap_len_2_4 (by omega) hc4
  by_cases hc5 : m < P10 + 2 * 210 + 115
  · exact k10_chunk19_step (P10 + 2 * 210) 96 k10_gap_2_5 k10_gap_ok_2_5 k10_gap_len_2_5 (by omega) hc5
  by_cases hc6 : m < P10 + 2 * 210 + 134
  · exact k10_chunk19_step (P10 + 2 * 210) 115 k10_gap_2_6 k10_gap_ok_2_6 k10_gap_len_2_6 (by omega) hc6
  by_cases hc7 : m < P10 + 2 * 210 + 153
  · exact k10_chunk19_step (P10 + 2 * 210) 134 k10_gap_2_7 k10_gap_ok_2_7 k10_gap_len_2_7 (by omega) hc7
  by_cases hc8 : m < P10 + 2 * 210 + 172
  · exact k10_chunk19_step (P10 + 2 * 210) 153 k10_gap_2_8 k10_gap_ok_2_8 k10_gap_len_2_8 (by omega) hc8
  by_cases hc9 : m < P10 + 2 * 210 + 191
  · exact k10_chunk19_step (P10 + 2 * 210) 172 k10_gap_2_9 k10_gap_ok_2_9 k10_gap_len_2_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 2 * 210) 191 k10_gap_2_10 k10_gap_ok_2_10 k10_gap_len_2_10 (by omega) (by omega)
private lemma k10_row_gaps_3 : ∀ m, P10 + 3 * 210 < m → m < P10 + (3 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 3 * 210 + 20
  · exact k10_chunk19_step (P10 + 3 * 210) 1 k10_gap_3_0 k10_gap_ok_3_0 k10_gap_len_3_0 (by omega) hc0
  by_cases hc1 : m < P10 + 3 * 210 + 39
  · exact k10_chunk19_step (P10 + 3 * 210) 20 k10_gap_3_1 k10_gap_ok_3_1 k10_gap_len_3_1 (by omega) hc1
  by_cases hc2 : m < P10 + 3 * 210 + 58
  · exact k10_chunk19_step (P10 + 3 * 210) 39 k10_gap_3_2 k10_gap_ok_3_2 k10_gap_len_3_2 (by omega) hc2
  by_cases hc3 : m < P10 + 3 * 210 + 77
  · exact k10_chunk19_step (P10 + 3 * 210) 58 k10_gap_3_3 k10_gap_ok_3_3 k10_gap_len_3_3 (by omega) hc3
  by_cases hc4 : m < P10 + 3 * 210 + 96
  · exact k10_chunk19_step (P10 + 3 * 210) 77 k10_gap_3_4 k10_gap_ok_3_4 k10_gap_len_3_4 (by omega) hc4
  by_cases hc5 : m < P10 + 3 * 210 + 115
  · exact k10_chunk19_step (P10 + 3 * 210) 96 k10_gap_3_5 k10_gap_ok_3_5 k10_gap_len_3_5 (by omega) hc5
  by_cases hc6 : m < P10 + 3 * 210 + 134
  · exact k10_chunk19_step (P10 + 3 * 210) 115 k10_gap_3_6 k10_gap_ok_3_6 k10_gap_len_3_6 (by omega) hc6
  by_cases hc7 : m < P10 + 3 * 210 + 153
  · exact k10_chunk19_step (P10 + 3 * 210) 134 k10_gap_3_7 k10_gap_ok_3_7 k10_gap_len_3_7 (by omega) hc7
  by_cases hc8 : m < P10 + 3 * 210 + 172
  · exact k10_chunk19_step (P10 + 3 * 210) 153 k10_gap_3_8 k10_gap_ok_3_8 k10_gap_len_3_8 (by omega) hc8
  by_cases hc9 : m < P10 + 3 * 210 + 191
  · exact k10_chunk19_step (P10 + 3 * 210) 172 k10_gap_3_9 k10_gap_ok_3_9 k10_gap_len_3_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 3 * 210) 191 k10_gap_3_10 k10_gap_ok_3_10 k10_gap_len_3_10 (by omega) (by omega)
private lemma k10_row_gaps_4 : ∀ m, P10 + 4 * 210 < m → m < P10 + (4 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 4 * 210 + 20
  · exact k10_chunk19_step (P10 + 4 * 210) 1 k10_gap_4_0 k10_gap_ok_4_0 k10_gap_len_4_0 (by omega) hc0
  by_cases hc1 : m < P10 + 4 * 210 + 39
  · exact k10_chunk19_step (P10 + 4 * 210) 20 k10_gap_4_1 k10_gap_ok_4_1 k10_gap_len_4_1 (by omega) hc1
  by_cases hc2 : m < P10 + 4 * 210 + 58
  · exact k10_chunk19_step (P10 + 4 * 210) 39 k10_gap_4_2 k10_gap_ok_4_2 k10_gap_len_4_2 (by omega) hc2
  by_cases hc3 : m < P10 + 4 * 210 + 77
  · exact k10_chunk19_step (P10 + 4 * 210) 58 k10_gap_4_3 k10_gap_ok_4_3 k10_gap_len_4_3 (by omega) hc3
  by_cases hc4 : m < P10 + 4 * 210 + 96
  · exact k10_chunk19_step (P10 + 4 * 210) 77 k10_gap_4_4 k10_gap_ok_4_4 k10_gap_len_4_4 (by omega) hc4
  by_cases hc5 : m < P10 + 4 * 210 + 115
  · exact k10_chunk19_step (P10 + 4 * 210) 96 k10_gap_4_5 k10_gap_ok_4_5 k10_gap_len_4_5 (by omega) hc5
  by_cases hc6 : m < P10 + 4 * 210 + 134
  · exact k10_chunk19_step (P10 + 4 * 210) 115 k10_gap_4_6 k10_gap_ok_4_6 k10_gap_len_4_6 (by omega) hc6
  by_cases hc7 : m < P10 + 4 * 210 + 153
  · exact k10_chunk19_step (P10 + 4 * 210) 134 k10_gap_4_7 k10_gap_ok_4_7 k10_gap_len_4_7 (by omega) hc7
  by_cases hc8 : m < P10 + 4 * 210 + 172
  · exact k10_chunk19_step (P10 + 4 * 210) 153 k10_gap_4_8 k10_gap_ok_4_8 k10_gap_len_4_8 (by omega) hc8
  by_cases hc9 : m < P10 + 4 * 210 + 191
  · exact k10_chunk19_step (P10 + 4 * 210) 172 k10_gap_4_9 k10_gap_ok_4_9 k10_gap_len_4_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 4 * 210) 191 k10_gap_4_10 k10_gap_ok_4_10 k10_gap_len_4_10 (by omega) (by omega)
private lemma k10_row_gaps_5 : ∀ m, P10 + 5 * 210 < m → m < P10 + (5 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 5 * 210 + 20
  · exact k10_chunk19_step (P10 + 5 * 210) 1 k10_gap_5_0 k10_gap_ok_5_0 k10_gap_len_5_0 (by omega) hc0
  by_cases hc1 : m < P10 + 5 * 210 + 39
  · exact k10_chunk19_step (P10 + 5 * 210) 20 k10_gap_5_1 k10_gap_ok_5_1 k10_gap_len_5_1 (by omega) hc1
  by_cases hc2 : m < P10 + 5 * 210 + 58
  · exact k10_chunk19_step (P10 + 5 * 210) 39 k10_gap_5_2 k10_gap_ok_5_2 k10_gap_len_5_2 (by omega) hc2
  by_cases hc3 : m < P10 + 5 * 210 + 77
  · exact k10_chunk19_step (P10 + 5 * 210) 58 k10_gap_5_3 k10_gap_ok_5_3 k10_gap_len_5_3 (by omega) hc3
  by_cases hc4 : m < P10 + 5 * 210 + 96
  · exact k10_chunk19_step (P10 + 5 * 210) 77 k10_gap_5_4 k10_gap_ok_5_4 k10_gap_len_5_4 (by omega) hc4
  by_cases hc5 : m < P10 + 5 * 210 + 115
  · exact k10_chunk19_step (P10 + 5 * 210) 96 k10_gap_5_5 k10_gap_ok_5_5 k10_gap_len_5_5 (by omega) hc5
  by_cases hc6 : m < P10 + 5 * 210 + 134
  · exact k10_chunk19_step (P10 + 5 * 210) 115 k10_gap_5_6 k10_gap_ok_5_6 k10_gap_len_5_6 (by omega) hc6
  by_cases hc7 : m < P10 + 5 * 210 + 153
  · exact k10_chunk19_step (P10 + 5 * 210) 134 k10_gap_5_7 k10_gap_ok_5_7 k10_gap_len_5_7 (by omega) hc7
  by_cases hc8 : m < P10 + 5 * 210 + 172
  · exact k10_chunk19_step (P10 + 5 * 210) 153 k10_gap_5_8 k10_gap_ok_5_8 k10_gap_len_5_8 (by omega) hc8
  by_cases hc9 : m < P10 + 5 * 210 + 191
  · exact k10_chunk19_step (P10 + 5 * 210) 172 k10_gap_5_9 k10_gap_ok_5_9 k10_gap_len_5_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 5 * 210) 191 k10_gap_5_10 k10_gap_ok_5_10 k10_gap_len_5_10 (by omega) (by omega)
private lemma k10_row_gaps_6 : ∀ m, P10 + 6 * 210 < m → m < P10 + (6 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 6 * 210 + 20
  · exact k10_chunk19_step (P10 + 6 * 210) 1 k10_gap_6_0 k10_gap_ok_6_0 k10_gap_len_6_0 (by omega) hc0
  by_cases hc1 : m < P10 + 6 * 210 + 39
  · exact k10_chunk19_step (P10 + 6 * 210) 20 k10_gap_6_1 k10_gap_ok_6_1 k10_gap_len_6_1 (by omega) hc1
  by_cases hc2 : m < P10 + 6 * 210 + 58
  · exact k10_chunk19_step (P10 + 6 * 210) 39 k10_gap_6_2 k10_gap_ok_6_2 k10_gap_len_6_2 (by omega) hc2
  by_cases hc3 : m < P10 + 6 * 210 + 77
  · exact k10_chunk19_step (P10 + 6 * 210) 58 k10_gap_6_3 k10_gap_ok_6_3 k10_gap_len_6_3 (by omega) hc3
  by_cases hc4 : m < P10 + 6 * 210 + 96
  · exact k10_chunk19_step (P10 + 6 * 210) 77 k10_gap_6_4 k10_gap_ok_6_4 k10_gap_len_6_4 (by omega) hc4
  by_cases hc5 : m < P10 + 6 * 210 + 115
  · exact k10_chunk19_step (P10 + 6 * 210) 96 k10_gap_6_5 k10_gap_ok_6_5 k10_gap_len_6_5 (by omega) hc5
  by_cases hc6 : m < P10 + 6 * 210 + 134
  · exact k10_chunk19_step (P10 + 6 * 210) 115 k10_gap_6_6 k10_gap_ok_6_6 k10_gap_len_6_6 (by omega) hc6
  by_cases hc7 : m < P10 + 6 * 210 + 153
  · exact k10_chunk19_step (P10 + 6 * 210) 134 k10_gap_6_7 k10_gap_ok_6_7 k10_gap_len_6_7 (by omega) hc7
  by_cases hc8 : m < P10 + 6 * 210 + 172
  · exact k10_chunk19_step (P10 + 6 * 210) 153 k10_gap_6_8 k10_gap_ok_6_8 k10_gap_len_6_8 (by omega) hc8
  by_cases hc9 : m < P10 + 6 * 210 + 191
  · exact k10_chunk19_step (P10 + 6 * 210) 172 k10_gap_6_9 k10_gap_ok_6_9 k10_gap_len_6_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 6 * 210) 191 k10_gap_6_10 k10_gap_ok_6_10 k10_gap_len_6_10 (by omega) (by omega)
private lemma k10_row_gaps_7 : ∀ m, P10 + 7 * 210 < m → m < P10 + (7 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 7 * 210 + 20
  · exact k10_chunk19_step (P10 + 7 * 210) 1 k10_gap_7_0 k10_gap_ok_7_0 k10_gap_len_7_0 (by omega) hc0
  by_cases hc1 : m < P10 + 7 * 210 + 39
  · exact k10_chunk19_step (P10 + 7 * 210) 20 k10_gap_7_1 k10_gap_ok_7_1 k10_gap_len_7_1 (by omega) hc1
  by_cases hc2 : m < P10 + 7 * 210 + 58
  · exact k10_chunk19_step (P10 + 7 * 210) 39 k10_gap_7_2 k10_gap_ok_7_2 k10_gap_len_7_2 (by omega) hc2
  by_cases hc3 : m < P10 + 7 * 210 + 77
  · exact k10_chunk19_step (P10 + 7 * 210) 58 k10_gap_7_3 k10_gap_ok_7_3 k10_gap_len_7_3 (by omega) hc3
  by_cases hc4 : m < P10 + 7 * 210 + 96
  · exact k10_chunk19_step (P10 + 7 * 210) 77 k10_gap_7_4 k10_gap_ok_7_4 k10_gap_len_7_4 (by omega) hc4
  by_cases hc5 : m < P10 + 7 * 210 + 115
  · exact k10_chunk19_step (P10 + 7 * 210) 96 k10_gap_7_5 k10_gap_ok_7_5 k10_gap_len_7_5 (by omega) hc5
  by_cases hc6 : m < P10 + 7 * 210 + 134
  · exact k10_chunk19_step (P10 + 7 * 210) 115 k10_gap_7_6 k10_gap_ok_7_6 k10_gap_len_7_6 (by omega) hc6
  by_cases hc7 : m < P10 + 7 * 210 + 153
  · exact k10_chunk19_step (P10 + 7 * 210) 134 k10_gap_7_7 k10_gap_ok_7_7 k10_gap_len_7_7 (by omega) hc7
  by_cases hc8 : m < P10 + 7 * 210 + 172
  · exact k10_chunk19_step (P10 + 7 * 210) 153 k10_gap_7_8 k10_gap_ok_7_8 k10_gap_len_7_8 (by omega) hc8
  by_cases hc9 : m < P10 + 7 * 210 + 191
  · exact k10_chunk19_step (P10 + 7 * 210) 172 k10_gap_7_9 k10_gap_ok_7_9 k10_gap_len_7_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 7 * 210) 191 k10_gap_7_10 k10_gap_ok_7_10 k10_gap_len_7_10 (by omega) (by omega)
private lemma k10_row_gaps_8 : ∀ m, P10 + 8 * 210 < m → m < P10 + (8 + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  by_cases hc0 : m < P10 + 8 * 210 + 20
  · exact k10_chunk19_step (P10 + 8 * 210) 1 k10_gap_8_0 k10_gap_ok_8_0 k10_gap_len_8_0 (by omega) hc0
  by_cases hc1 : m < P10 + 8 * 210 + 39
  · exact k10_chunk19_step (P10 + 8 * 210) 20 k10_gap_8_1 k10_gap_ok_8_1 k10_gap_len_8_1 (by omega) hc1
  by_cases hc2 : m < P10 + 8 * 210 + 58
  · exact k10_chunk19_step (P10 + 8 * 210) 39 k10_gap_8_2 k10_gap_ok_8_2 k10_gap_len_8_2 (by omega) hc2
  by_cases hc3 : m < P10 + 8 * 210 + 77
  · exact k10_chunk19_step (P10 + 8 * 210) 58 k10_gap_8_3 k10_gap_ok_8_3 k10_gap_len_8_3 (by omega) hc3
  by_cases hc4 : m < P10 + 8 * 210 + 96
  · exact k10_chunk19_step (P10 + 8 * 210) 77 k10_gap_8_4 k10_gap_ok_8_4 k10_gap_len_8_4 (by omega) hc4
  by_cases hc5 : m < P10 + 8 * 210 + 115
  · exact k10_chunk19_step (P10 + 8 * 210) 96 k10_gap_8_5 k10_gap_ok_8_5 k10_gap_len_8_5 (by omega) hc5
  by_cases hc6 : m < P10 + 8 * 210 + 134
  · exact k10_chunk19_step (P10 + 8 * 210) 115 k10_gap_8_6 k10_gap_ok_8_6 k10_gap_len_8_6 (by omega) hc6
  by_cases hc7 : m < P10 + 8 * 210 + 153
  · exact k10_chunk19_step (P10 + 8 * 210) 134 k10_gap_8_7 k10_gap_ok_8_7 k10_gap_len_8_7 (by omega) hc7
  by_cases hc8 : m < P10 + 8 * 210 + 172
  · exact k10_chunk19_step (P10 + 8 * 210) 153 k10_gap_8_8 k10_gap_ok_8_8 k10_gap_len_8_8 (by omega) hc8
  by_cases hc9 : m < P10 + 8 * 210 + 191
  · exact k10_chunk19_step (P10 + 8 * 210) 172 k10_gap_8_9 k10_gap_ok_8_9 k10_gap_len_8_9 (by omega) hc9
  exact k10_chunk19_step (P10 + 8 * 210) 191 k10_gap_8_10 k10_gap_ok_8_10 k10_gap_len_8_10 (by omega) (by omega)
private lemma k10_all_gaps : ∀ i < 9, ∀ m, P10 + i * 210 < m → m < P10 + (i + 1) * 210 → ¬ Nat.Prime m
  | 0, _ => k10_row_gaps_0
  | 1, _ => k10_row_gaps_1
  | 2, _ => k10_row_gaps_2
  | 3, _ => k10_row_gaps_3
  | 4, _ => k10_row_gaps_4
  | 5, _ => k10_row_gaps_5
  | 6, _ => k10_row_gaps_6
  | 7, _ => k10_row_gaps_7
  | 8, _ => k10_row_gaps_8
  | _ + 9, hi => absurd hi (by omega)

private lemma nth_prime_step {a p q : ℕ} (ha : a.nth Nat.Prime = p) (hq : Nat.Prime q) (hpq : p < q)
    (hcomp : ∀ m, p < m → m < q → ¬ Nat.Prime m) :
    (a + 1).nth Nat.Prime = q := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := by
    rw [Set.infinite_iff_exists_gt]; intro x
    obtain ⟨r, hr1, hr2⟩ := Nat.exists_infinite_primes (x + 1)
    exact ⟨r, hr2, by omega⟩
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  have hlt : p < (a + 1).nth Nat.Prime := by rw [← ha]; exact hmono (by omega)
  have hprime : Nat.Prime ((a + 1).nth Nat.Prime) := Nat.nth_mem_of_infinite hinf (a + 1)
  have hle : (a + 1).nth Nat.Prime ≤ q := by
    by_contra hgt; push Not at hgt
    have hcount := Nat.nth_count hq
    have h2 : Nat.count Nat.Prime q < a + 1 := by
      by_contra hle2; push Not at hle2
      have := hmono.monotone hle2; rw [hcount] at this; omega
    have h_a : Nat.count Nat.Prime q ≤ a := by omega
    have hq_le_p : q ≤ p := by have := hmono.monotone h_a; rw [hcount, ha] at this; exact this
    omega
  rcases eq_or_lt_of_le hle with heq | hlt_q
  · exact heq
  · exact absurd hprime (hcomp _ hlt hlt_q)

private theorem cpap_from_primes_and_gaps (p0 d k : ℕ) (hk1 : k ≥ 1) (hd1 : d ≥ 1)
    (hp : ∀ i < k, Nat.Prime (p0 + i * d))
    (hg : ∀ i < k - 1, ∀ m, p0 + i * d < m → m < p0 + (i + 1) * d → ¬ Nat.Prime m) :
    ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  let s : Set ℕ := {p0 + n * d | (n : ℕ) (_ : n < k)}
  have hcard_s : ENat.card s = (k : ℕ∞) := by
    have hinj : Function.Injective (fun n : Fin k => p0 + (n : ℕ) * d) := by
      intro x y hxy; dsimp only at hxy
      have h1 : (x : ℕ) * d = (y : ℕ) * d := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd1 h1)
    have hs_eq : s = Set.range (fun n : Fin k => p0 + (n : ℕ) * d) := by
      ext x
      change (∃ n, ∃ (_ : n < k), p0 + n * d = x) ↔ (∃ y : Fin k, p0 + (y : ℕ) * d = x)
      constructor
      · rintro ⟨n, hn, hnx⟩; exact ⟨⟨n, hn⟩, hnx⟩
      · rintro ⟨⟨n, hn⟩, hnx⟩; exact ⟨n, hn, hnx⟩
    rw [hs_eq]
    have heqv := (Equiv.ofInjective (fun n : Fin k => p0 + (n : ℕ) * d) hinj).symm
    rw [ENat.card_congr heqv, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨s, ⟨p0, d, hcard_s, ?_⟩, ?_⟩
  · ext x
    change (∃ (n : ℕ), ∃ (_ : n < k), p0 + n * d = x) ↔ (∃ (n : ℕ), ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), p0 + n • d = x)
    constructor
    · rintro ⟨n, hn, hnx⟩; exact ⟨n, Nat.cast_lt.2 hn, by simpa [smul_eq_mul] using hnx⟩
    · rintro ⟨n, hn, hnx⟩; exact ⟨n, Nat.cast_lt.1 hn, by simpa [smul_eq_mul] using hnx⟩
  · let a := Nat.count Nat.Prime p0
    have ha0 : a.nth Nat.Prime = p0 := Nat.nth_count (by simpa using hp 0 (by omega))
    have hnth : ∀ n < k, (a + n).nth Nat.Prime = p0 + n * d := by
      intro n hn; induction n with
      | zero => simpa using ha0
      | succ n' ih =>
        have ih' := ih (by omega)
        have hlt : p0 + n' * d < p0 + (n' + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hstep := nth_prime_step ih' (hp (n' + 1) hn) hlt (hg n' (by omega))
        simpa [Nat.add_assoc, Nat.add_mul, Nat.one_mul] using hstep
    refine ⟨a, hcard_s, ?_⟩
    ext x
    change (∃ (n : ℕ), ∃ (_ : n < k), p0 + n * d = x) ↔ (∃ (n : ℕ), ∃ (_ : (n : ℕ∞) < (k : ℕ∞)), (a + n).nth Nat.Prime = x)
    constructor
    · rintro ⟨n, hn, hnx⟩; exact ⟨n, Nat.cast_lt.2 hn, by rw [← hnx]; exact hnth n hn⟩
    · rintro ⟨n, hn, hnx⟩
      have hn' : n < k := Nat.cast_lt.1 hn
      exact ⟨n, hn', by rw [← hnx, hnth n hn']⟩


theorem erdos_141.variants.first_cases :
    (∀ k ≥ 3, k ≤ 10 → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k) := by
  intro k hk3 hk10
  exact cpap_from_primes_and_gaps P10 210 k (by omega) (by omega)
    (fun i hi => k10_all_primes i (by omega))
    (fun i hi => k10_all_gaps i (by omega))

end Erdos141
