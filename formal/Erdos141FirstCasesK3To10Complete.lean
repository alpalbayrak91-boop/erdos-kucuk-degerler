/-
Copyright 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)

Erdos Problem #141 (Consecutive Primes in Arithmetic Progression):
- Proves: `erdos_141_variants_first_cases`, i.e., for every `k` with `3 ≤ k ≤ 10`,
  there exists `s : Set ℕ` satisfying `Set.IsAPAndPrimeProgressionOfLength s k`
  (using exact definitions from `FormalConjectures/ErdosProblems/141.lean`),
  certified via Pratt primality trees, explicit composite gap factors, and a
  Mathlib4 `Nat.nth Nat.Prime` bridge (`verifyCPAP_sound`), with zero `sorry`,
  zero `native_decide`, and zero custom axioms.
- Closes ALL cases `3 ≤ k ≤ 10` of `FormalConjectures/ErdosProblems/141.lean`
  (`erdos_141.variants.first_cases`) via OEIS A033290 CPAP-10 (Toplic / Dubner et al., 1998/2002)
  with 10 full recursive Pratt trees + hybrid small-prime/Fermat-base-2 gap certification.
  Does NOT prove `k ≥ 11` or the open general conjecture `∀ k ≥ 3, ...`.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

namespace Erdos141Bridge

def Set.IsAPOfLengthWith (s : Set ℕ) (l : ℕ∞) (a d : ℕ) : Prop :=
  ENat.card s = l ∧ s = {a + n * d | (n : ℕ) (_ : (n : ℕ∞) < l)}

def Set.IsAPOfLength (s : Set ℕ) (l : ℕ∞) : Prop :=
  ∃ a d : ℕ, Set.IsAPOfLengthWith s l a d

def Set.IsPrimeProgressionOfLength (s : Set ℕ) (l : ℕ) : Prop :=
  ∃ a, ENat.card s = l ∧ s = {(a + n).nth Nat.Prime | (n : ℕ) (_ : n < l)}

def Set.IsAPAndPrimeProgressionOfLength (s : Set ℕ) (l : ℕ) : Prop :=
  Set.IsAPOfLength s l ∧ Set.IsPrimeProgressionOfLength s l

set_option maxRecDepth 200000
set_option exponentiation.threshold 512

def bound320 : ℕ := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576

lemma bound320_eq : bound320 = 2 ^ 320 := rfl

def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, e, m, acc =>
    if e == 0 then acc % m
    else if e % 2 == 1 then powModFuel fuel ((b * b) % m) (e / 2) m ((acc * b) % m)
    else powModFuel fuel ((b * b) % m) (e / 2) m acc

def powMod (b e m : ℕ) : ℕ := powModFuel 320 (b % m) e m 1

lemma powModFuel_eq : ∀ (fuel b e m acc : ℕ), e < 2 ^ fuel →
    powModFuel fuel b e m acc = (acc * b ^ e) % m
  | 0, b, e, m, acc, hlt => by
    have he : e = 0 := by omega
    subst he; simp [powModFuel]
  | fuel + 1, b, e, m, acc, hlt => by
    simp only [powModFuel]
    by_cases he : e = 0
    · subst he; simp
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq0, Bool.false_eq_true, ite_false]
      have hlt2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hlt; omega
      by_cases ho : e % 2 = 1
      · simp only [ho, beq_self_eq_true, ite_true]
        rw [powModFuel_eq fuel _ _ _ _ hlt2]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_mul, pow_one]
        have hmod1 : (acc * b) % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
        have hmod2 : ((b * b) % m) ^ (e / 2) ≡ (b ^ 2) ^ (e / 2) [MOD m] := by
          have hsq : (b * b) % m ≡ b ^ 2 [MOD m] := by rw [sq]; exact Nat.mod_modEq _ _
          exact hsq.pow (e / 2)
        have hmul := hmod1.mul hmod2
        change ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m = (acc * ((b ^ 2) ^ (e / 2) * b)) % m
        rw [hmul]
        congr 1; ring
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne ho
        simp only [hbeq1, Bool.false_eq_true, ite_false]
        rw [powModFuel_eq fuel _ _ _ _ hlt2]
        have heq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [heq, pow_mul]
        have hmod : ((b * b) % m) ^ (e / 2) ≡ (b ^ 2) ^ (e / 2) [MOD m] := by
          have hsq : (b * b) % m ≡ b ^ 2 [MOD m] := by rw [sq]; exact Nat.mod_modEq _ _
          exact hsq.pow (e / 2)
        exact (Nat.ModEq.refl acc).mul hmod

lemma powMod_eq (b e m : ℕ) (he : e < 2 ^ 320) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModFuel_eq 320 _ _ _ _ he]
  have h : (b % m) ^ e ≡ b ^ e [MOD m] := (Nat.mod_modEq b m).pow e
  simpa [Nat.ModEq] using (Nat.ModEq.refl 1).mul h

inductive PrattCert where
  | small (p : ℕ)
  | node (p a : ℕ) (factors : List (ℕ × ℕ × PrattCert))

def certPrime : PrattCert → ℕ
  | .small p => p
  | .node p _ _ => p

def prodFactors : List (ℕ × ℕ × PrattCert) → ℕ
  | [] => 1
  | (q, e, _) :: rest => q ^ e * prodFactors rest

mutual
def verifyPratt : PrattCert → Bool
  | .small p => p < 1000 && Nat.Prime p
  | .node p a factors =>
    p ≥ 2 && p < bound320 &&
    prodFactors factors == p - 1 &&
    powMod a (p - 1) p == 1 &&
    verifyFactors p a factors

def verifyFactors (p a : ℕ) : List (ℕ × ℕ × PrattCert) → Bool
  | [] => true
  | (q, e, c) :: rest =>
    (certPrime c == q) &&
    q ≥ 2 &&
    e ≥ 1 &&
    (powMod a ((p - 1) / q) p != 1) &&
    verifyPratt c &&
    verifyFactors p a rest
end

lemma verifyFactors_mem {p a : ℕ} {fs : List (ℕ × ℕ × PrattCert)}
    (h : verifyFactors p a fs = true) {q e : ℕ} {c : PrattCert} (hmem : (q, e, c) ∈ fs) :
    certPrime c = q ∧ q ≥ 2 ∧ e ≥ 1 ∧ powMod a ((p - 1) / q) p ≠ 1 ∧ verifyPratt c = true := by
  induction fs with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨q', e', c'⟩
    simp only [verifyFactors, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
    rcases List.mem_cons.1 hmem with heq | htl
    · cases heq
      exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2⟩
    · exact ih h.2 htl

lemma dvd_prodFactors_of_mem {fs : List (ℕ × ℕ × PrattCert)} {q e : ℕ} {c : PrattCert}
    (hmem : (q, e, c) ∈ fs) (he : e ≥ 1) : q ∣ prodFactors fs := by
  induction fs with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨q', e', c'⟩
    simp only [prodFactors]
    rcases List.mem_cons.1 hmem with h1 | h2
    · cases h1
      exact dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
    · exact dvd_mul_of_dvd_right (ih h2) _

lemma powMod_eq_one_coprime {a e p : ℕ} (he : e ≥ 1) (he320 : e < 2 ^ 320) (h : powMod a e p = 1) :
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

lemma dvd_prodFactors_of_prime_dvd {q : ℕ} (hq : Nat.Prime q) :
    ∀ {fs : List (ℕ × ℕ × PrattCert)},
      (∀ x ∈ fs, Nat.Prime x.1) →
      q ∣ prodFactors fs → ∃ x ∈ fs, x.1 = q
  | [], _, hdvd => by
    simp [prodFactors] at hdvd
    exact absurd hdvd hq.ne_one
  | (r, e, c) :: rest, hall, hdvd => by
    simp only [prodFactors] at hdvd
    rcases hq.dvd_mul.1 hdvd with h1 | h2
    · have hqr := hq.dvd_of_dvd_pow h1
      have hrp : Nat.Prime r := hall (r, e, c) (by simp)
      exact ⟨(r, e, c), by simp, ((Nat.prime_dvd_prime_iff_eq hq hrp).1 hqr).symm⟩
    · rcases dvd_prodFactors_of_prime_dvd hq (fun x hx => hall x (by simp [hx])) h2 with ⟨x, hx, hxq⟩
      exact ⟨x, by simp [hx], hxq⟩

theorem verifyPratt_sound : ∀ n : ℕ, ∀ c : PrattCert, certPrime c = n → verifyPratt c = true → Nat.Prime n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hc hver
    cases c with
    | small p =>
      simp [certPrime] at hc
      subst hc
      simp only [verifyPratt, Bool.and_eq_true, decide_eq_true_eq] at hver
      exact hver.2
    | node p a factors =>
      simp [certPrime] at hc
      subst hc
      simp only [verifyPratt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hver
      rcases hver with ⟨⟨⟨⟨hp2, hp320⟩, hprod⟩, hpow1⟩, hfacs⟩
      have : NeZero p := ⟨by omega⟩
      have hcop : Nat.Coprime a p := powMod_eq_one_coprime (by omega) (by rw [← bound320_eq]; omega) hpow1
      let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
      have hu_pow : u ^ (p - 1) = 1 := by
        ext
        simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
        rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
        rw [powMod_eq _ _ _ (by rw [← bound320_eq]; omega)] at hpow1
        simp [Nat.ModEq, hpow1, Nat.mod_eq_of_lt (by omega : 1 < p)]
      have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
      have hord_eq : orderOf u = p - 1 := by
        by_contra hne
        have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
        have hord_pos : 0 < orderOf u := orderOf_pos u
        have hq_gt : 1 < (p - 1) / orderOf u := by
          rw [Nat.lt_div_iff_mul_lt' hord_dvd]
          omega
        let q := Nat.minFac ((p - 1) / orderOf u)
        have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
        have hq_dvd : q ∣ (p - 1) / orderOf u := Nat.minFac_dvd _
        have hmem_prime : ∀ x ∈ factors, Nat.Prime x.1 := by
          rintro ⟨q', e', c'⟩ hx
          have hfx := verifyFactors_mem hfacs hx
          have hdvd_q' : q' ∣ p - 1 := by rw [← hprod]; exact dvd_prodFactors_of_mem hx hfx.2.2.1
          have hq'_lt : q' < p := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdvd_q') (by omega)
          exact ih q' hq'_lt c' hfx.1 hfx.2.2.2.2
        have hq_dvd_prod : q ∣ prodFactors factors := by
          rw [hprod]
          exact dvd_trans hq_dvd (Nat.div_dvd_of_dvd hord_dvd)
        rcases dvd_prodFactors_of_prime_dvd hq_prime hmem_prime hq_dvd_prod with ⟨⟨q', e', c'⟩, hx, hxq⟩
        simp only at hxq
        subst hxq
        have hfx := verifyFactors_mem hfacs hx
        have hord_dvd_div : orderOf u ∣ (p - 1) / q := by
          rcases hord_dvd with ⟨k, hk⟩
          have hk' : k = (p - 1) / orderOf u := by
            rw [hk, Nat.mul_div_cancel_left _ hord_pos]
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
        rw [powMod_eq _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [← bound320_eq]; omega))] at hfx
        exact hfx.2.2.2.1 hval
      have hcard : p - 1 ∣ Fintype.card (ZMod p)ˣ := by
        rw [← hord_eq]
        exact orderOf_dvd_card
      rw [ZMod.card_units_eq_totient] at hcard
      have htot_lt : Nat.totient p < p := Nat.totient_lt p (by omega)
      have htot_pos : 0 < Nat.totient p := Nat.totient_pos.2 (by omega)
      have htot_eq : Nat.totient p = p - 1 :=
        le_antisymm (by omega) (Nat.le_of_dvd htot_pos hcard)
      exact (Nat.totient_eq_iff_prime (by omega)).1 htot_eq



lemma fermat2_not_prime {m : ℕ} (hm2 : 2 < m) (hm320 : m < bound320) (hfail : powMod 2 (m - 1) m ≠ 1) : ¬ Nat.Prime m := by
  intro hp
  have : NeZero m := ⟨by omega⟩
  have hcop : Nat.Coprime 2 m := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.2 (fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega)
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu : u ^ Fintype.card (ZMod m)ˣ = 1 := pow_card_eq_one
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hu
  have hval : ((u ^ (m - 1) : (ZMod m)ˣ) : ZMod m) = 1 := by rw [hu]; simp
  simp only [u, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at hval
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff] at hval
  simp only [Nat.ModEq] at hval
  rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at hval
  rw [powMod_eq _ _ _ (by rw [← bound320_eq]; omega)] at hfail
  exact hfail hval

def verifyGapRowHybrid (base j : ℕ) : List ℕ → Bool
  | [] => true
  | f :: rest =>
    let m := base + j
    let ok :=
      if f == 0 then (2 < m && m < bound320 && (powMod 2 (m - 1) m != 1))
      else (1 < f && f < m && m % f == 0)
    ok && verifyGapRowHybrid base (j + 1) rest

lemma verifyGapRowHybrid_sound (base j : ℕ) (fs : List ℕ)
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
        simp only [beq_self_eq_true, ite_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
        exact fermat2_not_prime h.1.1.1 h.1.1.2 h.1.2
      · have hbeq : (f == 0) = false := beq_false_of_ne hf0
        simp only [hbeq, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        intro hp
        have hdvd : f ∣ base + j := Nat.dvd_of_mod_eq_zero h.1.2
        rcases hp.eq_one_or_self_of_dvd f hdvd with h1 | h2 <;> omega
    · simp only [List.length_cons] at ht
      have h' := ih (j + 1) h.2 t' (by omega)
      convert h' using 2
      omega

lemma nth_prime_step {a p q : ℕ} (ha : a.nth Nat.Prime = p) (hq : Nat.Prime q) (hpq : p < q)
    (hcomp : ∀ m, p < m → m < q → ¬ Nat.Prime m) :
    (a + 1).nth Nat.Prime = q := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro x
    obtain ⟨r, hr1, hr2⟩ := Nat.exists_infinite_primes (x + 1)
    exact ⟨r, hr2, by omega⟩
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  have hlt : p < (a + 1).nth Nat.Prime := by rw [← ha]; exact hmono (by omega)
  have hprime : Nat.Prime ((a + 1).nth Nat.Prime) := Nat.nth_mem_of_infinite hinf (a + 1)
  have hle : (a + 1).nth Nat.Prime ≤ q := by
    by_contra hgt
    push Not at hgt
    have hcount := Nat.nth_count hq
    have h2 : Nat.count Nat.Prime q < a + 1 := by
      by_contra hle2
      push Not at hle2
      have := hmono.monotone hle2
      rw [hcount] at this
      omega
    have h_a : Nat.count Nat.Prime q ≤ a := by omega
    have hq_le_p : q ≤ p := by
      have := hmono.monotone h_a
      rw [hcount, ha] at this
      exact this
    omega
  rcases eq_or_lt_of_le hle with heq | hlt_q
  · exact heq
  · exact absurd hprime (hcomp _ hlt hlt_q)

theorem cpap_from_primes_and_gaps (p0 d k : ℕ) (hk1 : k ≥ 1) (hd1 : d ≥ 1)
    (hp : ∀ i < k, Nat.Prime (p0 + i * d))
    (hg : ∀ i < k - 1, ∀ m, p0 + i * d < m → m < p0 + (i + 1) * d → ¬ Nat.Prime m) :
    ∃ s : Set ℕ, Set.IsAPAndPrimeProgressionOfLength s k := by
  let s : Set ℕ := {p0 + n * d | (n : ℕ) (_ : n < k)}
  have hcard_s : ENat.card s = k := by
    have hinj : Function.Injective (fun n : Fin k => p0 + (n : ℕ) * d) := by
      intro x y hxy
      dsimp only at hxy
      have h1 : (x : ℕ) * d = (y : ℕ) * d := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd1 h1)
    have hs_eq : s = Set.range (fun n : Fin k => p0 + (n : ℕ) * d) := by
      ext x
      simp only [s, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨n, hn, rfl⟩; exact ⟨⟨n, hn⟩, rfl⟩
      · rintro ⟨⟨n, hn⟩, rfl⟩; exact ⟨n, hn, rfl⟩
    rw [hs_eq]
    have heqv := (Equiv.ofInjective (fun n : Fin k => p0 + (n : ℕ) * d) hinj).symm
    rw [ENat.card_congr heqv, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨s, ⟨p0, d, hcard_s, ?_⟩, ?_⟩
  · ext x
    simp only [s, Set.mem_ofPred_eq, Nat.cast_lt]
  · let a := Nat.count Nat.Prime p0
    have ha0 : a.nth Nat.Prime = p0 := Nat.nth_count (by simpa using hp 0 (by omega))
    have hnth : ∀ n < k, (a + n).nth Nat.Prime = p0 + n * d := by
      intro n hn
      induction n with
      | zero => simpa using ha0
      | succ n' ih =>
        have ih' := ih (by omega)
        have hlt : p0 + n' * d < p0 + (n' + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
        have hstep := nth_prime_step ih' (hp (n' + 1) hn) hlt (hg n' (by omega))
        simpa [Nat.add_assoc, Nat.add_mul, Nat.one_mul] using hstep
    refine ⟨a, hcard_s, ?_⟩
    ext x
    simp only [s, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, hnth n hn⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨n, hn, (hnth n hn).symm⟩

/-! ## OEIS A033290 CPAP-10 Witness (Toplic / Dubner et al., 1998/2002) -/

def P10 : ℕ := 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719

def k10_cert_0 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (11, 1, (.small 11)), (409, 1, (.small 409)), (9011, 1, (.node 9011 2 [(2, 1, (.small 2)), (5, 1, (.small 5)), (17, 1, (.small 17)), (53, 1, (.small 53))])), (9829, 1, (.node 9829 10 [(2, 2, (.small 2)), (3, 3, (.small 3)), (7, 1, (.small 7)), (13, 1, (.small 13))])), (6708178025567341, 1, (.node 6708178025567341 6 [(2, 2, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (7, 1, (.small 7)), (167, 1, (.small 167)), (2521, 1, (.node 2521 17 [(2, 3, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (7, 1, (.small 7))])), (37937261, 1, (.node 37937261 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (179, 1, (.small 179)), (10597, 1, (.node 10597 5 [(2, 2, (.small 2)), (3, 1, (.small 3)), (883, 1, (.small 883))]))]))])), (6297297448939257420492825692420433831955731153612194642748437393, 1, (.node 6297297448939257420492825692420433831955731153612194642748437393 5 [(2, 4, (.small 2)), (7, 1, (.small 7)), (31, 1, (.small 31)), (83, 1, (.small 83)), (127, 1, (.small 127)), (172065054976772107675581285529480503164616022973170886021, 1, (.node 172065054976772107675581285529480503164616022973170886021 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (7, 1, (.small 7)), (146783975557, 1, (.node 146783975557 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (12231997963, 1, (.node 12231997963 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (6397, 1, (.node 6397 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (13, 1, (.small 13)), (41, 1, (.small 41))])), (318691, 1, (.node 318691 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (3541, 1, (.node 3541 7 [(2, 2, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (59, 1, (.small 59))]))]))]))])), (8373094558265845827516770230329627536146799, 1, (.node 8373094558265845827516770230329627536146799 7 [(2, 1, (.small 2)), (5839, 1, (.node 5839 6 [(2, 1, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (139, 1, (.small 139))])), (47809, 1, (.node 47809 7 [(2, 6, (.small 2)), (3, 2, (.small 3)), (83, 1, (.small 83))])), (11197579487, 1, (.node 11197579487 5 [(2, 1, (.small 2)), (23, 1, (.small 23)), (131, 1, (.small 131)), (1858211, 1, (.node 1858211 10 [(2, 1, (.small 2)), (5, 1, (.small 5)), (185821, 1, (.node 185821 10 [(2, 2, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (19, 1, (.small 19)), (163, 1, (.small 163))]))]))])), (1339318016517813805619527, 1, (.node 1339318016517813805619527 5 [(2, 1, (.small 2)), (3, 1, (.small 3)), (113, 1, (.small 113)), (1975395304598545436017, 1, (.node 1975395304598545436017 10 [(2, 4, (.small 2)), (3, 1, (.small 3)), (440239, 1, (.node 440239 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (239, 1, (.small 239)), (307, 1, (.small 307))])), (2161759, 1, (.node 2161759 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (360293, 1, (.node 360293 2 [(2, 2, (.small 2)), (90073, 1, (.node 90073 10 [(2, 3, (.small 2)), (3, 4, (.small 3)), (139, 1, (.small 139))]))]))])), (43243117, 1, (.node 43243117 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (587, 1, (.small 587)), (877, 1, (.small 877))]))]))]))]))]))]))])
lemma k10_prime_0 : Nat.Prime (P10 + 0 * 210) := verifyPratt_sound _ k10_cert_0 rfl rfl
def k10_cert_1 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229929 7 [(2, 3, (.small 2)), (3, 1, (.small 3)), (17, 1, (.small 17)), (1567, 1, (.node 1567 3 [(2, 1, (.small 2)), (3, 3, (.small 3)), (29, 1, (.small 29))])), (14731071218372842851056069, 1, (.node 14731071218372842851056069 2 [(2, 2, (.small 2)), (169199, 1, (.node 169199 7 [(2, 1, (.small 2)), (31, 1, (.small 31)), (2729, 1, (.node 2729 3 [(2, 3, (.small 2)), (11, 1, (.small 11)), (31, 1, (.small 31))]))])), (4062701, 1, (.node 4062701 2 [(2, 2, (.small 2)), (5, 2, (.small 5)), (40627, 1, (.node 40627 2 [(2, 1, (.small 2)), (3, 2, (.small 3)), (37, 1, (.small 37)), (61, 1, (.small 61))]))])), (5357493895483, 1, (.node 5357493895483 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (116959, 1, (.node 116959 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (101, 1, (.small 101)), (193, 1, (.small 193))])), (2544811, 1, (.node 2544811 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (84827, 1, (.node 84827 2 [(2, 1, (.small 2)), (7, 1, (.small 7)), (73, 1, (.small 73)), (83, 1, (.small 83))]))]))]))])), (553143617296955601932204753, 1, (.node 553143617296955601932204753 3 [(2, 4, (.small 2)), (53, 1, (.small 53)), (1061, 1, (.node 1061 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (53, 1, (.small 53))])), (614789822365154359909, 1, (.node 614789822365154359909 6 [(2, 2, (.small 2)), (3, 1, (.small 3)), (101, 1, (.small 101)), (439, 1, (.small 439)), (7027, 1, (.node 7027 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (1171, 1, (.node 1171 2 [(2, 1, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (13, 1, (.small 13))]))])), (164433225403, 1, (.node 164433225403 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (9135179189, 1, (.node 9135179189 2 [(2, 2, (.small 2)), (307, 1, (.small 307)), (313, 1, (.small 313)), (23767, 1, (.node 23767 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (17, 1, (.small 17)), (233, 1, (.small 233))]))]))]))]))])), (19386837104810232468830979355794989, 1, (.node 19386837104810232468830979355794989 2 [(2, 2, (.small 2)), (11, 1, (.small 11)), (2971, 1, (.node 2971 10 [(2, 1, (.small 2)), (3, 3, (.small 3)), (5, 1, (.small 5)), (11, 1, (.small 11))])), (148303579333636000036955565587, 1, (.node 148303579333636000036955565587 2 [(2, 1, (.small 2)), (247956283, 1, (.node 247956283 2 [(2, 1, (.small 2)), (3, 3, (.small 3)), (7, 1, (.small 7)), (71, 1, (.small 71)), (9239, 1, (.node 9239 19 [(2, 1, (.small 2)), (31, 1, (.small 31)), (149, 1, (.small 149))]))])), (299051868215083704971, 1, (.node 299051868215083704971 6 [(2, 1, (.small 2)), (5, 1, (.small 5)), (823, 1, (.small 823)), (36336800512160839, 1, (.node 36336800512160839 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (223, 1, (.small 223)), (9052516320917, 1, (.node 9052516320917 2 [(2, 2, (.small 2)), (29, 1, (.small 29)), (37, 1, (.small 37)), (2109160373, 1, (.node 2109160373 2 [(2, 2, (.small 2)), (11, 1, (.small 11)), (29, 1, (.small 29)), (1652947, 1, (.node 1652947 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (275491, 1, (.node 275491 10 [(2, 1, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (3061, 1, (.node 3061 6 [(2, 2, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (17, 1, (.small 17))]))]))]))]))]))]))]))]))]))])
lemma k10_prime_1 : Nat.Prime (P10 + 1 * 210) := verifyPratt_sound _ k10_cert_1 rfl rfl
def k10_cert_2 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230139 2 [(2, 1, (.small 2)), (3, 2, (.small 3)), (929, 1, (.small 929)), (248827, 1, (.node 248827 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (113, 1, (.small 113)), (367, 1, (.small 367))])), (81467999847607904321136377, 1, (.node 81467999847607904321136377 3 [(2, 3, (.small 2)), (695171, 1, (.node 695171 2 [(2, 1, (.small 2)), (5, 1, (.small 5)), (7, 1, (.small 7)), (9931, 1, (.node 9931 10 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (331, 1, (.small 331))]))])), (14648913693107146357, 1, (.node 14648913693107146357 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (61, 1, (.small 61)), (60703897, 1, (.node 60703897 5 [(2, 3, (.small 2)), (3, 1, (.small 3)), (11, 1, (.small 11)), (229939, 1, (.node 229939 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (19, 1, (.small 19)), (2017, 1, (.node 2017 5 [(2, 5, (.small 2)), (3, 2, (.small 3)), (7, 1, (.small 7))]))]))])), (329668739, 1, (.node 329668739 2 [(2, 1, (.small 2)), (7, 1, (.small 7)), (79, 1, (.small 79)), (347, 1, (.small 347)), (859, 1, (.small 859))]))]))])), (297944641350014385275436610378443430138886610872100450151, 1, (.node 297944641350014385275436610378443430138886610872100450151 21 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 2, (.small 5)), (11927, 1, (.node 11927 5 [(2, 1, (.small 2)), (67, 1, (.small 67)), (89, 1, (.small 89))])), (166537906346951949512555048980432872272371711730863, 1, (.node 166537906346951949512555048980432872272371711730863 5 [(2, 1, (.small 2)), (3, 1, (.small 3)), (47, 1, (.small 47)), (53, 1, (.small 53)), (139, 1, (.small 139)), (6917, 1, (.node 6917 2 [(2, 2, (.small 2)), (7, 1, (.small 7)), (13, 1, (.small 13)), (19, 1, (.small 19))])), (12882676069, 1, (.node 12882676069 2 [(2, 2, (.small 2)), (3, 2, (.small 3)), (357852113, 1, (.node 357852113 5 [(2, 4, (.small 2)), (29, 1, (.small 29)), (771233, 1, (.node 771233 3 [(2, 5, (.small 2)), (7, 1, (.small 7)), (11, 1, (.small 11)), (313, 1, (.small 313))]))]))])), (15427219380457, 1, (.node 15427219380457 7 [(2, 3, (.small 2)), (3, 1, (.small 3)), (13, 1, (.small 13)), (17, 1, (.small 17)), (53, 1, (.small 53)), (59, 1, (.small 59)), (930157, 1, (.node 930157 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (77513, 1, (.node 77513 3 [(2, 3, (.small 2)), (9689, 1, (.node 9689 3 [(2, 3, (.small 2)), (7, 1, (.small 7)), (173, 1, (.small 173))]))]))]))])), (58312519269211093, 1, (.node 58312519269211093 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (4859376605767591, 1, (.node 4859376605767591 12 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (29, 1, (.small 29)), (92269, 1, (.node 92269 10 [(2, 2, (.small 2)), (3, 2, (.small 3)), (11, 1, (.small 11)), (233, 1, (.small 233))])), (60534853, 1, (.node 60534853 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (720653, 1, (.node 720653 2 [(2, 2, (.small 2)), (67, 1, (.small 67)), (2689, 1, (.node 2689 19 [(2, 7, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7))]))]))]))]))]))]))]))])
lemma k10_prime_2 : Nat.Prime (P10 + 2 * 210) := verifyPratt_sound _ k10_cert_2 rfl rfl
def k10_cert_3 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230349 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (31, 1, (.small 31)), (991, 1, (.small 991)), (1110031619, 1, (.node 1110031619 2 [(2, 1, (.small 2)), (47, 1, (.small 47)), (103, 1, (.small 103)), (114649, 1, (.node 114649 7 [(2, 3, (.small 2)), (3, 1, (.small 3)), (17, 1, (.small 17)), (281, 1, (.small 281))]))])), (6065932345248247, 1, (.node 6065932345248247 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (21651121, 1, (.node 21651121 13 [(2, 4, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (30071, 1, (.node 30071 13 [(2, 1, (.small 2)), (5, 1, (.small 5)), (31, 1, (.small 31)), (97, 1, (.small 97))]))])), (46694521, 1, (.node 46694521 14 [(2, 3, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (129707, 1, (.node 129707 2 [(2, 1, (.small 2)), (64853, 1, (.node 64853 2 [(2, 2, (.small 2)), (31, 1, (.small 31)), (523, 1, (.small 523))]))]))]))])), (40687297931583212434454439521483153605327032354191178561100493, 1, (.node 40687297931583212434454439521483153605327032354191178561100493 2 [(2, 2, (.small 2)), (4037183, 1, (.node 4037183 5 [(2, 1, (.small 2)), (2018591, 1, (.node 2018591 7 [(2, 1, (.small 2)), (5, 1, (.small 5)), (7, 1, (.small 7)), (28837, 1, (.node 28837 2 [(2, 2, (.small 2)), (3, 4, (.small 3)), (89, 1, (.small 89))]))]))])), (106906181114016397, 1, (.node 106906181114016397 22 [(2, 2, (.small 2)), (3, 2, (.small 3)), (7, 1, (.small 7)), (17, 1, (.small 17)), (31, 1, (.small 31)), (804992177299, 1, (.node 804992177299 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (47, 1, (.small 47)), (2854582189, 1, (.node 2854582189 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (7243, 1, (.node 7243 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (17, 1, (.small 17)), (71, 1, (.small 71))])), (32843, 1, (.node 32843 2 [(2, 1, (.small 2)), (16421, 1, (.node 16421 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (821, 1, (.small 821))]))]))]))]))])), (23567721955657194776649723510218140673, 1, (.node 23567721955657194776649723510218140673 3 [(2, 10, (.small 2)), (937, 1, (.small 937)), (2729, 1, (.node 2729 3 [(2, 3, (.small 2)), (11, 1, (.small 11)), (31, 1, (.small 31))])), (3495219533167, 1, (.node 3495219533167 5 [(2, 1, (.small 2)), (3, 1, (.small 3)), (582536588861, 1, (.node 582536588861 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (617, 1, (.small 617)), (1787, 1, (.node 1787 2 [(2, 1, (.small 2)), (19, 1, (.small 19)), (47, 1, (.small 47))])), (26417, 1, (.node 26417 3 [(2, 4, (.small 2)), (13, 1, (.small 13)), (127, 1, (.small 127))]))]))])), (2575135369222133, 1, (.node 2575135369222133 2 [(2, 2, (.small 2)), (23, 1, (.small 23)), (53, 1, (.small 53)), (528124563007, 1, (.node 528124563007 5 [(2, 1, (.small 2)), (3, 1, (.small 3)), (23, 1, (.small 23)), (31, 1, (.small 31)), (37, 1, (.small 37)), (89, 1, (.small 89)), (37489, 1, (.node 37489 19 [(2, 4, (.small 2)), (3, 1, (.small 3)), (11, 1, (.small 11)), (71, 1, (.small 71))]))]))]))]))]))])
lemma k10_prime_3 : Nat.Prime (P10 + 3 * 210) := verifyPratt_sound _ k10_cert_3 rfl rfl
def k10_cert_4 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230559 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (23, 1, (.small 23)), (4783, 1, (.node 4783 6 [(2, 1, (.small 2)), (3, 1, (.small 3)), (797, 1, (.small 797))])), (5022872233605666871, 1, (.node 5022872233605666871 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (1093, 1, (.node 1093 5 [(2, 2, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (13, 1, (.small 13))])), (5557, 1, (.node 5557 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (463, 1, (.small 463))])), (27565782029, 1, (.node 27565782029 2 [(2, 2, (.small 2)), (55697, 1, (.node 55697 3 [(2, 4, (.small 2)), (59, 2, (.small 59))])), (123731, 1, (.node 123731 2 [(2, 1, (.small 2)), (5, 1, (.small 5)), (12373, 1, (.node 12373 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (1031, 1, (.node 1031 14 [(2, 1, (.small 2)), (5, 1, (.small 5)), (103, 1, (.small 103))]))]))]))]))])), (30463286638653519166134094991866993173323371437334932151335007280987, 1, (.node 30463286638653519166134094991866993173323371437334932151335007280987 2 [(2, 1, (.small 2)), (691, 1, (.small 691)), (7057, 1, (.node 7057 5 [(2, 4, (.small 2)), (3, 2, (.small 3)), (7, 2, (.small 7))])), (2380463, 1, (.node 2380463 5 [(2, 1, (.small 2)), (7, 1, (.small 7)), (193, 1, (.small 193)), (881, 1, (.small 881))])), (31569287, 1, (.node 31569287 5 [(2, 1, (.small 2)), (7, 1, (.small 7)), (503, 1, (.small 503)), (4483, 1, (.node 4483 2 [(2, 1, (.small 2)), (3, 3, (.small 3)), (83, 1, (.small 83))]))])), (178448335245923551, 1, (.node 178448335245923551 6 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 2, (.small 5)), (73553, 1, (.node 73553 3 [(2, 4, (.small 2)), (4597, 1, (.node 4597 5 [(2, 2, (.small 2)), (3, 1, (.small 3)), (383, 1, (.small 383))]))])), (16174127069, 1, (.node 16174127069 2 [(2, 2, (.small 2)), (11, 1, (.small 11)), (23, 1, (.small 23)), (15982339, 1, (.node 15982339 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (1499, 1, (.node 1499 2 [(2, 1, (.small 2)), (7, 1, (.small 7)), (107, 1, (.small 107))])), (1777, 1, (.node 1777 5 [(2, 4, (.small 2)), (3, 1, (.small 3)), (37, 1, (.small 37))]))]))]))])), (232921665463855065155015814569, 1, (.node 232921665463855065155015814569 3 [(2, 3, (.small 2)), (13, 1, (.small 13)), (31, 1, (.small 31)), (72246174151319809291258007, 1, (.node 72246174151319809291258007 5 [(2, 1, (.small 2)), (7, 1, (.small 7)), (5160441010808557806518429, 1, (.node 5160441010808557806518429 3 [(2, 2, (.small 2)), (11, 1, (.small 11)), (29, 1, (.small 29)), (34127, 1, (.node 34127 5 [(2, 1, (.small 2)), (113, 1, (.small 113)), (151, 1, (.small 151))])), (118505370149481239, 1, (.node 118505370149481239 11 [(2, 1, (.small 2)), (7, 1, (.small 7)), (11, 2, (.small 11)), (69955944598277, 1, (.node 69955944598277 2 [(2, 2, (.small 2)), (11, 1, (.small 11)), (233, 1, (.small 233)), (6823638763, 1, (.node 6823638763 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (17203, 1, (.node 17203 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (47, 1, (.small 47)), (61, 1, (.small 61))])), (66109, 1, (.node 66109 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (787, 1, (.small 787))]))]))]))]))]))]))]))]))])
lemma k10_prime_4 : Nat.Prime (P10 + 4 * 210) := verifyPratt_sound _ k10_cert_4 rfl rfl
def k10_cert_5 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230769 7 [(2, 4, (.small 2)), (3, 3, (.small 3)), (97, 1, (.small 97)), (157351, 1, (.node 157351 21 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 2, (.small 5)), (1049, 1, (.node 1049 3 [(2, 3, (.small 2)), (131, 1, (.small 131))]))])), (55993568495231890452157, 1, (.node 55993568495231890452157 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (217661, 1, (.node 217661 3 [(2, 2, (.small 2)), (5, 1, (.small 5)), (10883, 1, (.node 10883 2 [(2, 1, (.small 2)), (5441, 1, (.node 5441 3 [(2, 6, (.small 2)), (5, 1, (.small 5)), (17, 1, (.small 17))]))]))])), (21437605762796233, 1, (.node 21437605762796233 5 [(2, 3, (.small 2)), (3, 2, (.small 3)), (29, 1, (.small 29)), (47, 1, (.small 47)), (218447926987, 1, (.node 218447926987 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (17, 1, (.small 17)), (71, 1, (.small 71)), (30164033, 1, (.node 30164033 3 [(2, 6, (.small 2)), (471313, 1, (.node 471313 5 [(2, 4, (.small 2)), (3, 3, (.small 3)), (1091, 1, (.node 1091 2 [(2, 1, (.small 2)), (5, 1, (.small 5)), (109, 1, (.small 109))]))]))]))]))]))])), (273555355051988393946924422809812955718146350217215709137931, 1, (.node 273555355051988393946924422809812955718146350217215709137931 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (11, 1, (.small 11)), (109, 1, (.small 109)), (7605097443758365136139127684454071607399120106122204869, 1, (.node 7605097443758365136139127684454071607399120106122204869 11 [(2, 2, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (4931, 1, (.node 4931 6 [(2, 1, (.small 2)), (5, 1, (.small 5)), (17, 1, (.small 17)), (29, 1, (.small 29))])), (7152083, 1, (.node 7152083 2 [(2, 1, (.small 2)), (7, 1, (.small 7)), (487, 1, (.small 487)), (1049, 1, (.node 1049 3 [(2, 3, (.small 2)), (131, 1, (.small 131))]))])), (2567189623092244449323981439041677545536149, 1, (.node 2567189623092244449323981439041677545536149 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (13, 1, (.small 13)), (58193, 1, (.node 58193 3 [(2, 4, (.small 2)), (3637, 1, (.node 3637 2 [(2, 2, (.small 2)), (3, 2, (.small 3)), (101, 1, (.small 101))]))])), (282789059470568586463609095534188131, 1, (.node 282789059470568586463609095534188131 15 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (7, 1, (.small 7)), (11, 1, (.small 11)), (31, 1, (.small 31)), (37, 1, (.small 37)), (102678983629, 1, (.node 102678983629 6 [(2, 2, (.small 2)), (3, 1, (.small 3)), (13, 1, (.small 13)), (23, 1, (.small 23)), (71, 1, (.small 71)), (403061, 1, (.node 403061 3 [(2, 2, (.small 2)), (5, 1, (.small 5)), (7, 1, (.small 7)), (2879, 1, (.node 2879 7 [(2, 1, (.small 2)), (1439, 1, (.node 1439 7 [(2, 1, (.small 2)), (719, 1, (.small 719))]))]))]))])), (1039454884912343621, 1, (.node 1039454884912343621 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (7, 1, (.small 7)), (127, 1, (.small 127)), (8951, 1, (.node 8951 13 [(2, 1, (.small 2)), (5, 2, (.small 5)), (179, 1, (.small 179))])), (49019, 1, (.node 49019 2 [(2, 1, (.small 2)), (24509, 1, (.node 24509 2 [(2, 2, (.small 2)), (11, 1, (.small 11)), (557, 1, (.small 557))]))])), (133241, 1, (.node 133241 6 [(2, 3, (.small 2)), (5, 1, (.small 5)), (3331, 1, (.node 3331 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (37, 1, (.small 37))]))]))]))]))]))]))]))])
lemma k10_prime_5 : Nat.Prime (P10 + 5 * 210) := verifyPratt_sound _ k10_cert_5 rfl rfl
def k10_cert_6 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067230979 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (13, 1, (.small 13)), (4975823, 1, (.node 4975823 5 [(2, 1, (.small 2)), (67, 1, (.small 67)), (71, 1, (.small 71)), (523, 1, (.small 523))])), (1058408119, 1, (.node 1058408119 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (173, 1, (.small 173)), (339887, 1, (.node 339887 5 [(2, 1, (.small 2)), (169943, 1, (.node 169943 5 [(2, 1, (.small 2)), (31, 1, (.small 31)), (2741, 1, (.node 2741 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (137, 1, (.small 137))]))]))]))])), (631331429277859, 1, (.node 631331429277859 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (271, 1, (.small 271)), (359, 1, (.small 359)), (1081539587, 1, (.node 1081539587 2 [(2, 1, (.small 2)), (499, 1, (.small 499)), (1083707, 1, (.node 1083707 2 [(2, 1, (.small 2)), (13, 1, (.small 13)), (41681, 1, (.node 41681 3 [(2, 4, (.small 2)), (5, 1, (.small 5)), (521, 1, (.small 521))]))]))]))])), (1165527773351003, 1, (.node 1165527773351003 2 [(2, 1, (.small 2)), (643, 1, (.small 643)), (4937, 1, (.node 4937 3 [(2, 3, (.small 2)), (617, 1, (.small 617))])), (183577111, 1, (.node 183577111 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (499, 1, (.small 499)), (12263, 1, (.node 12263 5 [(2, 1, (.small 2)), (6131, 1, (.node 6131 2 [(2, 1, (.small 2)), (5, 1, (.small 5)), (613, 1, (.small 613))]))]))]))])), (334130122469124376448502703576854973706716799, 1, (.node 334130122469124376448502703576854973706716799 17 [(2, 1, (.small 2)), (27598490420822947, 1, (.node 27598490420822947 2 [(2, 1, (.small 2)), (3, 2, (.small 3)), (19, 1, (.small 19)), (337969, 1, (.node 337969 13 [(2, 4, (.small 2)), (3, 2, (.small 3)), (2347, 1, (.node 2347 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (17, 1, (.small 17)), (23, 1, (.small 23))]))])), (238771427, 1, (.node 238771427 2 [(2, 1, (.small 2)), (17, 1, (.small 17)), (757, 1, (.small 757)), (9277, 1, (.node 9277 5 [(2, 2, (.small 2)), (3, 1, (.small 3)), (773, 1, (.small 773))]))]))])), (6053413019594444547884628917, 1, (.node 6053413019594444547884628917 2 [(2, 2, (.small 2)), (311, 1, (.small 311)), (2611199, 1, (.node 2611199 13 [(2, 1, (.small 2)), (1305599, 1, (.node 1305599 11 [(2, 1, (.small 2)), (7, 1, (.small 7)), (93257, 1, (.node 93257 3 [(2, 3, (.small 2)), (11657, 1, (.node 11657 3 [(2, 3, (.small 2)), (31, 1, (.small 31)), (47, 1, (.small 47))]))]))]))])), (1863545304792909061, 1, (.node 1863545304792909061 6 [(2, 2, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (19, 1, (.small 19)), (544896287951143, 1, (.node 544896287951143 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (41, 1, (.small 41)), (53, 1, (.small 53)), (131, 1, (.small 131)), (13309, 1, (.node 13309 6 [(2, 2, (.small 2)), (3, 1, (.small 3)), (1109, 1, (.node 1109 2 [(2, 2, (.small 2)), (277, 1, (.small 277))]))])), (23971, 1, (.node 23971 10 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (17, 1, (.small 17)), (47, 1, (.small 47))]))]))]))]))]))])
lemma k10_prime_6 : Nat.Prime (P10 + 6 * 210) := verifyPratt_sound _ k10_cert_6 rfl rfl
def k10_cert_7 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231189 7 [(2, 2, (.small 2)), (3, 1, (.small 3)), (59, 1, (.small 59)), (319779389, 1, (.node 319779389 2 [(2, 2, (.small 2)), (79944847, 1, (.node 79944847 5 [(2, 1, (.small 2)), (3, 1, (.small 3)), (17, 1, (.small 17)), (31, 1, (.small 31)), (131, 1, (.small 131)), (193, 1, (.small 193))]))])), (446092199703710200243488189611814726284358184224501445344992905869145850914339049, 1, (.node 446092199703710200243488189611814726284358184224501445344992905869145850914339049 3 [(2, 3, (.small 2)), (19, 1, (.small 19)), (653, 1, (.small 653)), (2653541220611, 1, (.node 2653541220611 2 [(2, 1, (.small 2)), (5, 1, (.small 5)), (7, 1, (.small 7)), (37907731723, 1, (.node 37907731723 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (7, 2, (.small 7)), (797, 1, (.small 797)), (161779, 1, (.node 161779 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (59, 1, (.small 59)), (457, 1, (.small 457))]))]))])), (3585642171096043, 1, (.node 3585642171096043 3 [(2, 1, (.small 2)), (3, 4, (.small 3)), (89, 1, (.small 89)), (248692063469, 1, (.node 248692063469 2 [(2, 2, (.small 2)), (19, 1, (.small 19)), (31, 1, (.small 31)), (5849, 1, (.node 5849 3 [(2, 3, (.small 2)), (17, 1, (.small 17)), (43, 1, (.small 43))])), (18047, 1, (.node 18047 5 [(2, 1, (.small 2)), (7, 1, (.small 7)), (1289, 1, (.node 1289 6 [(2, 3, (.small 2)), (7, 1, (.small 7)), (23, 1, (.small 23))]))]))]))])), (472362132581542660756039516449996870043763098571, 1, (.node 472362132581542660756039516449996870043763098571 2 [(2, 1, (.small 2)), (5, 1, (.small 5)), (2309, 1, (.node 2309 2 [(2, 2, (.small 2)), (577, 1, (.small 577))])), (4676323, 1, (.node 4676323 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (111341, 1, (.node 111341 3 [(2, 2, (.small 2)), (5, 1, (.small 5)), (19, 1, (.small 19)), (293, 1, (.small 293))]))])), (3339337037807, 1, (.node 3339337037807 5 [(2, 1, (.small 2)), (7, 1, (.small 7)), (11, 1, (.small 11)), (131, 1, (.small 131)), (10301, 1, (.node 10301 2 [(2, 2, (.small 2)), (5, 2, (.small 5)), (103, 1, (.small 103))])), (16069, 1, (.node 16069 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (13, 1, (.small 13)), (103, 1, (.small 103))]))])), (1310045520555081872947393, 1, (.node 1310045520555081872947393 10 [(2, 6, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (974736250413007345943, 1, (.node 974736250413007345943 7 [(2, 1, (.small 2)), (7, 1, (.small 7)), (577, 1, (.small 577)), (8537, 1, (.node 8537 3 [(2, 3, (.small 2)), (11, 1, (.small 11)), (97, 1, (.small 97))])), (14134419850597, 1, (.node 14134419850597 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (101, 1, (.small 101)), (23671, 1, (.node 23671 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (263, 1, (.small 263))])), (492673, 1, (.node 492673 5 [(2, 7, (.small 2)), (3, 1, (.small 3)), (1283, 1, (.node 1283 2 [(2, 1, (.small 2)), (641, 1, (.small 641))]))]))]))]))]))]))]))])
lemma k10_prime_7 : Nat.Prime (P10 + 7 * 210) := verifyPratt_sound _ k10_cert_7 rfl rfl
def k10_cert_8 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231399 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (199, 1, (.small 199)), (475141, 1, (.node 475141 2 [(2, 2, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (7919, 1, (.node 7919 7 [(2, 1, (.small 2)), (37, 1, (.small 37)), (107, 1, (.small 107))]))])), (965357, 1, (.node 965357 3 [(2, 2, (.small 2)), (7, 1, (.small 7)), (23, 1, (.small 23)), (1499, 1, (.node 1499 2 [(2, 1, (.small 2)), (7, 1, (.small 7)), (107, 1, (.small 107))]))])), (61471288489178400502227511463990027154771532183167217954139642300211427949197, 1, (.node 61471288489178400502227511463990027154771532183167217954139642300211427949197 2 [(2, 2, (.small 2)), (3, 4, (.small 3)), (569, 1, (.small 569)), (26360903, 1, (.node 26360903 5 [(2, 1, (.small 2)), (461, 1, (.small 461)), (28591, 1, (.node 28591 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (953, 1, (.small 953))]))])), (1625900707, 1, (.node 1625900707 5 [(2, 1, (.small 2)), (3, 2, (.small 3)), (17, 2, (.small 17)), (312553, 1, (.node 312553 7 [(2, 3, (.small 2)), (3, 3, (.small 3)), (1447, 1, (.node 1447 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (241, 1, (.small 241))]))]))])), (47053325621, 1, (.node 47053325621 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (7, 1, (.small 7)), (353, 1, (.small 353)), (952111, 1, (.node 952111 3 [(2, 1, (.small 2)), (3, 2, (.small 3)), (5, 1, (.small 5)), (71, 1, (.small 71)), (149, 1, (.small 149))]))])), (165337136995061861490728657086431249608356451, 1, (.node 165337136995061861490728657086431249608356451 2 [(2, 1, (.small 2)), (5, 2, (.small 5)), (79, 1, (.small 79)), (461096189, 1, (.node 461096189 10 [(2, 2, (.small 2)), (7, 1, (.small 7)), (16467721, 1, (.node 16467721 11 [(2, 3, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (109, 1, (.small 109)), (1259, 1, (.node 1259 2 [(2, 1, (.small 2)), (17, 1, (.small 17)), (37, 1, (.small 37))]))]))])), (90778245483882153483569567724259, 1, (.node 90778245483882153483569567724259 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (13, 1, (.small 13)), (37337, 1, (.node 37337 3 [(2, 3, (.small 2)), (13, 1, (.small 13)), (359, 1, (.small 359))])), (59791, 1, (.node 59791 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (1993, 1, (.node 1993 5 [(2, 3, (.small 2)), (3, 1, (.small 3)), (83, 1, (.small 83))]))])), (3262224011, 1, (.node 3262224011 6 [(2, 1, (.small 2)), (5, 1, (.small 5)), (17, 1, (.small 17)), (19189553, 1, (.node 19189553 3 [(2, 4, (.small 2)), (751, 1, (.small 751)), (1597, 1, (.node 1597 11 [(2, 2, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (19, 1, (.small 19))]))]))])), (22829695829, 1, (.node 22829695829 2 [(2, 2, (.small 2)), (17, 1, (.small 17)), (335730821, 1, (.node 335730821 2 [(2, 2, (.small 2)), (5, 1, (.small 5)), (1087, 1, (.node 1087 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (181, 1, (.small 181))])), (15443, 1, (.node 15443 2 [(2, 1, (.small 2)), (7, 1, (.small 7)), (1103, 1, (.node 1103 5 [(2, 1, (.small 2)), (19, 1, (.small 19)), (29, 1, (.small 29))]))]))]))]))]))]))]))])
lemma k10_prime_8 : Nat.Prime (P10 + 8 * 210) := verifyPratt_sound _ k10_cert_8 rfl rfl
def k10_cert_9 : PrattCert := (.node 100996972469714247637786655587969840329509324689190041803603417758904341703348882159067231609 7 [(2, 3, (.small 2)), (3, 1, (.small 3)), (327757380757, 1, (.node 327757380757 14 [(2, 2, (.small 2)), (3, 1, (.small 3)), (13, 1, (.small 13)), (37, 1, (.small 37)), (56784023, 1, (.node 56784023 5 [(2, 1, (.small 2)), (4703, 1, (.node 4703 5 [(2, 1, (.small 2)), (2351, 1, (.node 2351 13 [(2, 1, (.small 2)), (5, 2, (.small 5)), (47, 1, (.small 47))]))])), (6037, 1, (.node 6037 5 [(2, 2, (.small 2)), (3, 1, (.small 3)), (503, 1, (.small 503))]))]))])), (410716897908682995496769866714903337573, 1, (.node 410716897908682995496769866714903337573 2 [(2, 2, (.small 2)), (17, 1, (.small 17)), (61, 1, (.small 61)), (373, 1, (.small 373)), (265457494880237509401972762941993, 1, (.node 265457494880237509401972762941993 3 [(2, 3, (.small 2)), (5023, 1, (.node 5023 3 [(2, 1, (.small 2)), (3, 4, (.small 3)), (31, 1, (.small 31))])), (18675439, 1, (.node 18675439 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (881, 1, (.small 881)), (3533, 1, (.node 3533 2 [(2, 2, (.small 2)), (883, 1, (.small 883))]))])), (353729277480602391317, 1, (.node 353729277480602391317 2 [(2, 2, (.small 2)), (13, 1, (.small 13)), (601, 1, (.small 601)), (1831, 1, (.node 1831 3 [(2, 1, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (61, 1, (.small 61))])), (63617, 1, (.node 63617 3 [(2, 7, (.small 2)), (7, 1, (.small 7)), (71, 1, (.small 71))])), (97169879, 1, (.node 97169879 7 [(2, 1, (.small 2)), (13, 1, (.small 13)), (101, 1, (.small 101)), (37003, 1, (.node 37003 2 [(2, 1, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (881, 1, (.small 881))]))]))]))]))])), (31260942106937851086988820434353782113597, 1, (.node 31260942106937851086988820434353782113597 2 [(2, 2, (.small 2)), (3, 2, (.small 3)), (7, 1, (.small 7)), (5182379, 1, (.node 5182379 2 [(2, 1, (.small 2)), (2591189, 1, (.node 2591189 2 [(2, 2, (.small 2)), (659, 1, (.small 659)), (983, 1, (.small 983))]))])), (5390146523, 1, (.node 5390146523 2 [(2, 1, (.small 2)), (2695073261, 1, (.node 2695073261 3 [(2, 2, (.small 2)), (5, 1, (.small 5)), (11, 1, (.small 11)), (149, 1, (.small 149)), (82217, 1, (.node 82217 3 [(2, 3, (.small 2)), (43, 1, (.small 43)), (239, 1, (.small 239))]))]))])), (4440908034265130232169, 1, (.node 4440908034265130232169 11 [(2, 3, (.small 2)), (3, 1, (.small 3)), (7, 1, (.small 7)), (13, 1, (.small 13)), (137, 1, (.small 137)), (74761, 1, (.node 74761 19 [(2, 3, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (7, 1, (.small 7)), (89, 1, (.small 89))])), (198528781261, 1, (.node 198528781261 7 [(2, 2, (.small 2)), (3, 1, (.small 3)), (5, 1, (.small 5)), (3308813021, 1, (.node 3308813021 3 [(2, 2, (.small 2)), (5, 1, (.small 5)), (17, 2, (.small 17)), (43, 1, (.small 43)), (13313, 1, (.node 13313 3 [(2, 10, (.small 2)), (13, 1, (.small 13))]))]))]))]))]))])
lemma k10_prime_9 : Nat.Prime (P10 + 9 * 210) := verifyPratt_sound _ k10_cert_9 rfl rfl
def k10_gap_row_0 : List ℕ := [2, 3, 2, 0, 2, 5, 2, 3, 2, 11, 2, 53, 2, 3, 2, 5, 2, 61, 2, 3, 2, 17, 2, 13, 2, 3, 2, 137, 2, 7, 2, 3, 2, 23, 2, 5, 2, 3, 2, 31, 2, 73, 2, 3, 2, 5, 2, 19, 2, 3, 2, 41, 2, 11, 2, 3, 2, 7, 2, 29, 2, 3, 2, 103, 2, 5, 2, 3, 2, 37, 2, 7, 2, 3, 2, 5, 2, 47, 2, 3, 2, 43, 2, 71, 2, 3, 2, 67, 2, 17, 2, 3, 2, 139, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 151, 2, 3, 2, 59, 2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 89, 2, 0, 2, 3, 2, 5, 2, 83, 2, 3, 2, 7, 2, 37, 2, 3, 2, 179, 2, 127, 2, 3, 2, 13, 2, 5, 2, 3, 2, 0, 2, 19, 2, 3, 2, 5, 2, 43, 2, 3, 2, 23, 2, 163, 2, 3, 2, 0, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 109, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 173, 2, 149, 2, 3, 2, 11, 2]
lemma k10_gap_ok_0 : verifyGapRowHybrid (P10 + 0 * 210) 1 k10_gap_row_0 = true := rfl
lemma k10_gap_len_0 : k10_gap_row_0.length = 209 := rfl
def k10_gap_row_1 : List ℕ := [2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 67, 2, 3, 2, 5, 2, 0, 2, 3, 2, 13, 2, 29, 2, 3, 2, 19, 2, 7, 2, 3, 2, 601, 2, 5, 2, 3, 2, 263, 2, 11, 2, 3, 2, 5, 2, 13, 2, 3, 2, 61, 2, 23, 2, 3, 2, 7, 2, 103, 2, 3, 2, 11, 2, 5, 2, 3, 2, 79, 2, 7, 2, 3, 2, 5, 2, 31, 2, 3, 2, 29, 2, 17, 2, 3, 2, 41, 2, 0, 2, 3, 2, 83, 2, 5, 2, 3, 2, 7, 2, 251, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 17, 2, 53, 2, 3, 2, 73, 2, 5, 2, 3, 2, 11, 2, 167, 2, 3, 2, 5, 2, 59, 2, 3, 2, 7, 2, 0, 2, 3, 2, 157, 2, 47, 2, 3, 2, 563, 2, 5, 2, 3, 2, 97, 2, 139, 2, 3, 2, 5, 2, 181, 2, 3, 2, 113, 2, 11, 2, 3, 2, 13, 2, 19, 2, 3, 2, 7, 2, 5, 2, 3, 2, 223, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 31, 2, 13, 2, 3, 2, 191, 2]
lemma k10_gap_ok_1 : verifyGapRowHybrid (P10 + 1 * 210) 1 k10_gap_row_1 = true := rfl
lemma k10_gap_len_1 : k10_gap_row_1.length = 209 := rfl
def k10_gap_row_2 : List ℕ := [2, 3, 2, 367, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 79, 2, 3, 2, 487, 2, 0, 2, 3, 2, 23, 2, 7, 2, 3, 2, 47, 2, 5, 2, 3, 2, 0, 2, 41, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 31, 2, 3, 2, 7, 2, 73, 2, 3, 2, 0, 2, 5, 2, 3, 2, 67, 2, 7, 2, 3, 2, 5, 2, 17, 2, 3, 2, 149, 2, 19, 2, 3, 2, 0, 2, 71, 2, 3, 2, 37, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 107, 2, 3, 2, 17, 2, 7, 2, 3, 2, 11, 2, 23, 2, 3, 2, 13, 2, 5, 2, 3, 2, 241, 2, 739, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 97, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 19, 2, 11, 2, 3, 2, 5, 2, 37, 2, 3, 2, 193, 2, 0, 2, 3, 2, 31, 2, 17, 2, 3, 2, 7, 2, 5, 2, 3, 2, 613, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 67, 2, 3, 2, 61, 2]
lemma k10_gap_ok_2 : verifyGapRowHybrid (P10 + 2 * 210) 1 k10_gap_row_2 = true := rfl
lemma k10_gap_len_2 : k10_gap_row_2.length = 209 := rfl
def k10_gap_row_3 : List ℕ := [2, 3, 2, 17, 2, 5, 2, 3, 2, 29, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 71, 2, 0, 2, 3, 2, 127, 2, 7, 2, 3, 2, 89, 2, 5, 2, 3, 2, 11, 2, 157, 2, 3, 2, 5, 2, 23, 2, 3, 2, 103, 2, 43, 2, 3, 2, 7, 2, 0, 2, 3, 2, 19, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 41, 2, 3, 2, 151, 2, 11, 2, 3, 2, 0, 2, 313, 2, 3, 2, 23, 2, 5, 2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 0, 2, 3, 2, 107, 2, 7, 2, 3, 2, 0, 2, 61, 2, 3, 2, 53, 2, 5, 2, 3, 2, 281, 2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 41, 2, 131, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 13, 2, 3, 2, 19, 2, 37, 2, 3, 2, 7, 2, 5, 2, 3, 2, 59, 2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 113, 2, 3, 2, 17, 2]
lemma k10_gap_ok_3 : verifyGapRowHybrid (P10 + 3 * 210) 1 k10_gap_row_3 = true := rfl
lemma k10_gap_len_3 : k10_gap_row_3.length = 209 := rfl
def k10_gap_row_4 : List ℕ := [2, 3, 2, 109, 2, 5, 2, 3, 2, 137, 2, 937, 2, 3, 2, 5, 2, 227, 2, 3, 2, 23, 2, 179, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 103, 2, 3, 2, 67, 2, 173, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 269, 2, 7, 2, 3, 2, 5, 2, 73, 2, 3, 2, 19, 2, 47, 2, 3, 2, 139, 2, 29, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 43, 2, 3, 2, 5, 2, 0, 2, 3, 2, 97, 2, 7, 2, 3, 2, 37, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 31, 2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 0, 2, 3, 2, 29, 2, 397, 2, 3, 2, 61, 2, 5, 2, 3, 2, 11, 2, 101, 2, 3, 2, 5, 2, 17, 2, 3, 2, 13, 2, 151, 2, 3, 2, 47, 2, 89, 2, 3, 2, 7, 2, 5, 2, 3, 2, 0, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 17, 2, 11, 2, 3, 2, 431, 2]
lemma k10_gap_ok_4 : verifyGapRowHybrid (P10 + 4 * 210) 1 k10_gap_row_4 = true := rfl
lemma k10_gap_len_4 : k10_gap_row_4.length = 209 := rfl
def k10_gap_row_5 : List ℕ := [2, 3, 2, 131, 2, 5, 2, 3, 2, 113, 2, 109, 2, 3, 2, 5, 2, 0, 2, 3, 2, 53, 2, 19, 2, 3, 2, 71, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 23, 2, 3, 2, 5, 2, 149, 2, 3, 2, 181, 2, 29, 2, 3, 2, 7, 2, 11, 2, 3, 2, 43, 2, 5, 2, 3, 2, 0, 2, 7, 2, 3, 2, 5, 2, 331, 2, 3, 2, 11, 2, 83, 2, 3, 2, 23, 2, 0, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2, 163, 2, 3, 2, 5, 2, 367, 2, 3, 2, 29, 2, 7, 2, 3, 2, 13, 2, 107, 2, 3, 2, 59, 2, 5, 2, 3, 2, 37, 2, 191, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 13, 2, 3, 2, 11, 2, 41, 2, 3, 2, 101, 2, 5, 2, 3, 2, 73, 2, 17, 2, 3, 2, 5, 2, 31, 2, 3, 2, 179, 2, 0, 2, 3, 2, 79, 2, 23, 2, 3, 2, 7, 2, 5, 2, 3, 2, 173, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 37, 2, 3, 2, 0, 2]
lemma k10_gap_ok_5 : verifyGapRowHybrid (P10 + 5 * 210) 1 k10_gap_row_5 = true := rfl
lemma k10_gap_len_5 : k10_gap_row_5.length = 209 := rfl
def k10_gap_row_6 : List ℕ := [2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 13, 2, 3, 2, 5, 2, 29, 2, 3, 2, 41, 2, 53, 2, 3, 2, 0, 2, 7, 2, 3, 2, 67, 2, 5, 2, 3, 2, 47, 2, 19, 2, 3, 2, 5, 2, 11, 2, 3, 2, 227, 2, 17, 2, 3, 2, 7, 2, 0, 2, 3, 2, 13, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 31, 2, 167, 2, 3, 2, 17, 2, 13, 2, 3, 2, 239, 2, 5, 2, 3, 2, 7, 2, 71, 2, 3, 2, 5, 2, 23, 2, 3, 2, 43, 2, 7, 2, 3, 2, 19, 2, 0, 2, 3, 2, 107, 2, 5, 2, 3, 2, 53, 2, 0, 2, 3, 2, 5, 2, 137, 2, 3, 2, 7, 2, 31, 2, 3, 2, 0, 2, 59, 2, 3, 2, 23, 2, 5, 2, 3, 2, 127, 2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 631, 2, 3, 2, 257, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 17, 2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 181, 2, 3, 2, 503, 2]
lemma k10_gap_ok_6 : verifyGapRowHybrid (P10 + 6 * 210) 1 k10_gap_row_6 = true := rfl
lemma k10_gap_len_6 : k10_gap_row_6.length = 209 := rfl
def k10_gap_row_7 : List ℕ := [2, 3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 61, 2, 3, 2, 5, 2, 47, 2, 3, 2, 19, 2, 0, 2, 3, 2, 109, 2, 7, 2, 3, 2, 71, 2, 5, 2, 3, 2, 29, 2, 113, 2, 3, 2, 5, 2, 17, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 19, 2, 3, 2, 97, 2, 5, 2, 3, 2, 311, 2, 7, 2, 3, 2, 5, 2, 317, 2, 3, 2, 17, 2, 89, 2, 3, 2, 13, 2, 0, 2, 3, 2, 191, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 131, 2, 3, 2, 47, 2, 7, 2, 3, 2, 0, 2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0, 2, 53, 2, 3, 2, 5, 2, 101, 2, 3, 2, 7, 2, 157, 2, 3, 2, 151, 2, 17, 2, 3, 2, 37, 2, 5, 2, 3, 2, 43, 2, 83, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 73, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2, 7, 2, 3, 2, 137, 2, 127, 2, 3, 2, 167, 2]
lemma k10_gap_ok_7 : verifyGapRowHybrid (P10 + 7 * 210) 1 k10_gap_row_7 = true := rfl
lemma k10_gap_len_7 : k10_gap_row_7.length = 209 := rfl
def k10_gap_row_8 : List ℕ := [2, 3, 2, 29, 2, 5, 2, 3, 2, 23, 2, 41, 2, 3, 2, 5, 2, 37, 2, 3, 2, 79, 2, 11, 2, 3, 2, 53, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 97, 2, 3, 2, 89, 2, 907, 2, 3, 2, 7, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 193, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 139, 2, 59, 2, 3, 2, 0, 2, 11, 2, 3, 2, 41, 2, 5, 2, 3, 2, 7, 2, 23, 2, 3, 2, 5, 2, 71, 2, 3, 2, 11, 2, 7, 2, 3, 2, 83, 2, 29, 2, 3, 2, 163, 2, 5, 2, 3, 2, 101, 2, 107, 2, 3, 2, 5, 2, 13, 2, 3, 2, 7, 2, 17, 2, 3, 2, 23, 2, 67, 2, 3, 2, 19, 2, 5, 2, 3, 2, 131, 2, 0, 2, 3, 2, 5, 2, 61, 2, 3, 2, 0, 2, 521, 2, 3, 2, 11, 2, 79, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 19, 2, 3, 2, 5, 2, 7, 2, 3, 2, 59, 2, 281, 2, 3, 2, 43, 2]
lemma k10_gap_ok_8 : verifyGapRowHybrid (P10 + 8 * 210) 1 k10_gap_row_8 = true := rfl
lemma k10_gap_len_8 : k10_gap_row_8.length = 209 := rfl

lemma k10_all_primes : ∀ i < 10, Nat.Prime (P10 + i * 210)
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

lemma k10_gap_interval (j : ℕ) (row : List ℕ)
    (hok : verifyGapRowHybrid (P10 + j * 210) 1 row = true)
    (hlen : row.length = 209) :
    ∀ m, P10 + j * 210 < m → m < P10 + (j + 1) * 210 → ¬ Nat.Prime m := by
  intro m hm1 hm2
  have hsound := verifyGapRowHybrid_sound (P10 + j * 210) 1 row hok (m - (P10 + j * 210 + 1)) (by omega)
  have heq : m = P10 + j * 210 + (1 + (m - (P10 + j * 210 + 1))) := by omega
  rw [heq]
  exact hsound

lemma k10_all_gaps : ∀ i < 9, ∀ m, P10 + i * 210 < m → m < P10 + (i + 1) * 210 → ¬ Nat.Prime m
  | 0, _ => k10_gap_interval 0 k10_gap_row_0 k10_gap_ok_0 k10_gap_len_0
  | 1, _ => k10_gap_interval 1 k10_gap_row_1 k10_gap_ok_1 k10_gap_len_1
  | 2, _ => k10_gap_interval 2 k10_gap_row_2 k10_gap_ok_2 k10_gap_len_2
  | 3, _ => k10_gap_interval 3 k10_gap_row_3 k10_gap_ok_3 k10_gap_len_3
  | 4, _ => k10_gap_interval 4 k10_gap_row_4 k10_gap_ok_4 k10_gap_len_4
  | 5, _ => k10_gap_interval 5 k10_gap_row_5 k10_gap_ok_5 k10_gap_len_5
  | 6, _ => k10_gap_interval 6 k10_gap_row_6 k10_gap_ok_6 k10_gap_len_6
  | 7, _ => k10_gap_interval 7 k10_gap_row_7 k10_gap_ok_7 k10_gap_len_7
  | 8, _ => k10_gap_interval 8 k10_gap_row_8 k10_gap_ok_8 k10_gap_len_8
  | _ + 9, hi => absurd hi (by omega)

theorem erdos141_k10_certified : ∃ s : Set ℕ, Set.IsAPAndPrimeProgressionOfLength s 10 :=
  cpap_from_primes_and_gaps P10 210 10 (by omega) (by omega) k10_all_primes k10_all_gaps

theorem erdos141_k9_certified : ∃ s : Set ℕ, Set.IsAPAndPrimeProgressionOfLength s 9 :=
  cpap_from_primes_and_gaps P10 210 9 (by omega) (by omega)
    (fun i hi => k10_all_primes i (by omega))
    (fun i hi => k10_all_gaps i (by omega))

theorem erdos141_k8_certified : ∃ s : Set ℕ, Set.IsAPAndPrimeProgressionOfLength s 8 :=
  cpap_from_primes_and_gaps P10 210 8 (by omega) (by omega)
    (fun i hi => k10_all_primes i (by omega))
    (fun i hi => k10_all_gaps i (by omega))

/-- Closes ALL cases `3 ≤ k ≤ 10` of `FormalConjectures/ErdosProblems/141.lean`
(`erdos_141.variants.first_cases`) via prefixes of the certified OEIS A033290 CPAP-10. -/
theorem erdos_141_variants_first_cases :
    ∀ k ≥ 3, k ≤ 10 → ∃ s : Set ℕ, Set.IsAPAndPrimeProgressionOfLength s k :=
  fun k hk3 hk10 =>
    cpap_from_primes_and_gaps P10 210 k (by omega) (by omega)
      (fun i hi => k10_all_primes i (by omega))
      (fun i hi => k10_all_gaps i (by omega))

#print axioms erdos141_k8_certified
#print axioms erdos141_k9_certified
#print axioms erdos141_k10_certified
#print axioms erdos_141_variants_first_cases

end Erdos141Bridge
