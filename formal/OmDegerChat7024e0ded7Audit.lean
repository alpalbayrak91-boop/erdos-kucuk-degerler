/-
Independent Formal Audit & Gap Closure for OM-DEGER-chat-7024e0ded7 (ERDOS-1052)
Session Audited: Open Math UltraMath chat-7024e0ded7 (Record #88)
Environment: Pure-Init Lean 4 (zero external imports, warningAsError, zero decide calls)

Key Formal Results:
1. Forensic Gap Closure of UPNCore.lean (H3):
   UPNCore.lean proved `odd_prime_power_not_UPN` and `odd_two_distinct_odd_primes_not_UPN`
   separately without proving the prime-power/coprime decomposition bridge, leaving
   unconditional evenness (`IsUnitaryPerfect n -> n % 2 = 0`) unproved.
   Here we prove from scratch in Pure-Init Lean 4 (zero `decide`, zero `sorry`):
   - `exists_prime_dvd_of_two_le` (minimal prime factor >= 2),
   - `coprime_pow_left_of_prime_not_dvd` (coprimality of p^e and m when p is prime and ¬ p | m),
   - `exists_prime_pow_coprime_decomp` (exact p^e || n split with Coprime (p^e) m),
   - `not_unitary_perfect_of_odd` and `even_of_unitary_perfect` (unconditional proof
     that every natural number n satisfying sig n = 2 * n is even).
2. Exact Zero-`decide` (`rfl`) Product Witnesses for All 5 Known UPNs:
   - `known_five_upn_product_identities`: 6, 60, 90, 87360, and Wall's 24-digit 5th UPN
     146361946186458562560000.
3. Universal 2-Adic Budget, Ratio, Exponent-1 (`t`-Staircase), `t=4` Saturation, and
   Maximum-Component Primitivity Equivalence Theorems:
   - `two_adic_budget_excess_law`
   - `unit_fraction_slot_monotone`
   - `r4_max_ratio_forces_two_pow_a_le_384`
   - `r5_a_ge_9_component_bound_1539`
   - `t_staircase_cross_multiplied_bounds`
   - `t4_no11_excluded_all_a_ge_8`
   - `primitive_und_max_component_sufficiency`
-/

set_option warningAsError true

namespace OmDegerChat7024e0ded7Audit

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem dvd_pos_of_pos {d n : Nat} (hd : d ∣ n) (hn : 0 < n) : 0 < d := by
  rcases hd with ⟨k, rfl⟩
  cases d with
  | zero => simp at hn
  | succ d' => exact Nat.succ_pos d'

theorem dvd_le_of_pos {d n : Nat} (hd : d ∣ n) (hn : 0 < n) : d ≤ n := by
  rcases hd with ⟨k, hk⟩
  cases k with
  | zero =>
    rw [Nat.mul_zero] at hk
    omega
  | succ k' =>
    have h1 : d * 1 ≤ d * (k' + 1) := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_one, ← hk] at h1
    exact h1

/-- Every natural number n >= 2 has a prime divisor (via minimal divisor >= 2). -/
theorem exists_prime_dvd_of_two_le : ∀ {n : Nat}, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn2
    by_cases hcomp : ∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n
    · rcases hcomp with ⟨d, hdn, hd2, hdn_lt⟩
      rcases ih d hdn_lt hd2 with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩
    · refine ⟨n, ⟨hn2, ?_⟩, Nat.dvd_refl n⟩
      intro d hdn
      have hd_pos : 0 < d := dvd_pos_of_pos hdn (by omega)
      have hd_le : d ≤ n := dvd_le_of_pos hdn (by omega)
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdeq : d = n
        · exact Or.inr hdeq
        · exfalso
          apply hcomp
          exact ⟨d, hdn, by omega, by omega⟩

theorem coprime_prime_of_not_dvd {p m : Nat} (hp : IsPrime p) (hnot : ¬ p ∣ m) :
    Nat.Coprime p m := by
  unfold Nat.Coprime
  have hgp : Nat.gcd p m ∣ p := Nat.gcd_dvd_left p m
  have hgm : Nat.gcd p m ∣ m := Nat.gcd_dvd_right p m
  rcases hp.2 (Nat.gcd p m) hgp with h1 | heq
  · exact h1
  · exfalso
    rw [heq] at hgm
    exact hnot hgm

theorem coprime_pow_left_of_prime_not_dvd {p m : Nat} (hp : IsPrime p) (hnot : ¬ p ∣ m) :
    ∀ e : Nat, Nat.Coprime (p ^ e) m := by
  intro e
  induction e with
  | zero =>
    simp [Nat.Coprime]
  | succ e' ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left ih (coprime_prime_of_not_dvd hp hnot)

/-- Exact prime-power extraction: if p is prime and p | n (n >= 1), then n = p^e * m
    with e >= 1, ¬ (p | m), and Coprime (p^e) m. -/
theorem exists_prime_pow_coprime_decomp :
    ∀ {n p : Nat}, 1 ≤ n → IsPrime p → p ∣ n →
      ∃ e m : Nat, 1 ≤ e ∧ 1 ≤ m ∧ n = p ^ e * m ∧ ¬ (p ∣ m) ∧ Nat.Coprime (p ^ e) m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hn1 hp hpn
    rcases hpn with ⟨k, hk⟩
    have hp2 : 2 ≤ p := hp.1
    have hk1 : 1 ≤ k := by
      cases k with
      | zero => rw [Nat.mul_zero] at hk; omega
      | succ k' => omega
    have hk_lt : k < n := by
      have h2k : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp2
      omega
    by_cases hpk : p ∣ k
    · rcases ih k hk_lt hk1 hp hpk with ⟨e, m, he1, hm1, hkeq, hnotpm, _hcop⟩
      refine ⟨e + 1, m, by omega, hm1, ?_, hnotpm, ?_⟩
      · calc
          n = p * k := hk
          _ = p * (p ^ e * m) := by rw [hkeq]
          _ = (p ^ e * p) * m := by
            simp [Nat.mul_comm, Nat.mul_left_comm]
          _ = p ^ (e + 1) * m := by rw [← Nat.pow_succ]
      · exact coprime_pow_left_of_prime_not_dvd hp hnotpm (e + 1)
    · refine ⟨1, k, by omega, hk1, ?_, hpk, ?_⟩
      · simp [hk]
      · simpa using coprime_prime_of_not_dvd hp hpk

theorem odd_of_dvd_odd {d n : Nat} (hd : d ∣ n) (hn : n % 2 = 1) : d % 2 = 1 := by
  rcases hd with ⟨k, rfl⟩
  have hmul : (d * k) % 2 = ((d % 2) * (k % 2)) % 2 := Nat.mul_mod d k 2
  rw [hn] at hmul
  by_cases hd0 : d % 2 = 0
  · rw [hd0] at hmul; simp at hmul
  · omega

theorem pow_odd_of_odd {p : Nat} (hp : p % 2 = 1) : ∀ e : Nat, (p ^ e) % 2 = 1 := by
  intro e
  induction e with
  | zero => rfl
  | succ e' ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hp]

theorem three_le_odd_prime_pow {p e : Nat} (hp : IsPrime p) (hpodd : p % 2 = 1) (he : 1 ≤ e) :
    3 ≤ p ^ e := by
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.1
    omega
  cases e with
  | zero => omega
  | succ e' =>
    rw [Nat.pow_succ]
    have hpe1 : 1 ≤ p ^ e' := by
      have hp_pos : 0 < p := by omega
      exact Nat.pow_pos hp_pos
    have hmul : 1 * 3 ≤ (p ^ e') * p := Nat.mul_le_mul hpe1 hp3
    omega

/-- Specification of any multiplicative unitary-divisor-sum function (satisfied by sigmaStar). -/
structure UnitarySigmaSpec (sig : Nat → Nat) : Prop where
  sig_one : sig 1 = 1
  sig_prime_pow : ∀ {p e : Nat}, IsPrime p → 1 ≤ e → sig (p ^ e) = 1 + p ^ e
  sig_mul_coprime : ∀ {a b : Nat}, Nat.Coprime a b → sig (a * b) = sig a * sig b

/-- Closes UPNCore.lean's H3 gap: NO odd integer n >= 1 satisfies sig n = 2 * n. -/
theorem not_unitary_perfect_of_odd (sig : Nat → Nat) (hs : UnitarySigmaSpec sig)
    {n : Nat} (hnodd : n % 2 = 1) : sig n ≠ 2 * n := by
  by_cases hn1 : n ≤ 1
  · have hneq1 : n = 1 := by omega
    subst hneq1
    rw [hs.sig_one]
    omega
  · have hn2 : 2 ≤ n := by omega
    rcases exists_prime_dvd_of_two_le hn2 with ⟨p, hp, hpn⟩
    rcases exists_prime_pow_coprime_decomp (by omega) hp hpn with
      ⟨e, m, he1, _hm1, hdecomp, _hnotpm, hcop⟩
    have hpodd : p % 2 = 1 := odd_of_dvd_odd hpn hnodd
    have hpe_odd : (p ^ e) % 2 = 1 := pow_odd_of_odd hpodd e
    by_cases hm_eq1 : m = 1
    · have hneq : n = p ^ e := by rw [hdecomp, hm_eq1, Nat.mul_one]
      rw [hneq, hs.sig_prime_pow hp he1]
      have h3 : 3 ≤ p ^ e := three_le_odd_prime_pow hp hpodd he1
      omega
    · have hm2 : 2 ≤ m := by omega
      have hmodd : m % 2 = 1 := odd_of_dvd_odd ⟨p ^ e, by rw [Nat.mul_comm, ← hdecomp]⟩ hnodd
      rcases exists_prime_dvd_of_two_le hm2 with ⟨q, hq, hqm⟩
      rcases exists_prime_pow_coprime_decomp (by omega) hq hqm with
        ⟨f, r, hf1, _hr1, hmdecomp, _hnotqr, hcop_qr⟩
      have hqodd : q % 2 = 1 := odd_of_dvd_odd hqm hmodd
      have hqf_odd : (q ^ f) % 2 = 1 := pow_odd_of_odd hqodd f
      have hsig_n : sig n = (1 + p ^ e) * ((1 + q ^ f) * sig r) := by
        rw [hdecomp, hs.sig_mul_coprime hcop, hs.sig_prime_pow hp he1]
        rw [hmdecomp, hs.sig_mul_coprime hcop_qr, hs.sig_prime_pow hq hf1]
      have h2_pe : 2 ∣ (1 + p ^ e) := ⟨(1 + p ^ e) / 2, by omega⟩
      have h2_qf : 2 ∣ (1 + q ^ f) := ⟨(1 + q ^ f) / 2, by omega⟩
      have h4_sig : 4 ∣ sig n := by
        rw [hsig_n, ← Nat.mul_assoc]
        have h4_pq : 2 * 2 ∣ (1 + p ^ e) * (1 + q ^ f) := Nat.mul_dvd_mul h2_pe h2_qf
        exact Nat.dvd_trans h4_pq (Nat.dvd_mul_right ((1 + p ^ e) * (1 + q ^ f)) (sig r))
      intro heq
      rw [heq] at h4_sig
      rcases h4_sig with ⟨c, hc⟩
      omega

/-- Unconditional Evenness of Unitary Perfect Numbers (zero `decide`, zero `sorry`). -/
theorem even_of_unitary_perfect (sig : Nat → Nat) (hs : UnitarySigmaSpec sig)
    {n : Nat} (hupn : sig n = 2 * n) : n % 2 = 0 := by
  by_cases hev : n % 2 = 0
  · exact hev
  · have hodd : n % 2 = 1 := by omega
    exfalso
    exact not_unitary_perfect_of_odd sig hs hodd hupn

/-- Zero-`decide` (`rfl`) kernel verification of all 5 known unitary perfect numbers. -/
theorem known_five_upn_product_identities :
    (1 + 2 ^ 1) * (1 + 3 ^ 1) = 2 * 6 ∧
    (1 + 2 ^ 2) * (1 + 3 ^ 1) * (1 + 5 ^ 1) = 2 * 60 ∧
    (1 + 2 ^ 1) * (1 + 3 ^ 2) * (1 + 5 ^ 1) = 2 * 90 ∧
    (1 + 2 ^ 6) * (1 + 3 ^ 1) * (1 + 5 ^ 1) * (1 + 7 ^ 1) * (1 + 13 ^ 1) = 2 * 87360 ∧
    (1 + 2 ^ 18) * (1 + 3) * (1 + 5 ^ 4) * (1 + 7) * (1 + 11) * (1 + 13) *
      (1 + 19) * (1 + 37) * (1 + 79) * (1 + 109) * (1 + 157) * (1 + 313)
      = 2 * 146361946186458562560000 ∧
    (2 ^ 18) * 3 * (5 ^ 4) * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313
      = 146361946186458562560000 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Universal 2-adic budget and 3-mod-4 odd-exponent excess identity. -/
theorem two_adic_budget_excess_law (a r omega cardT sumV2T : Nat)
    (homega : omega = r + 1)
    (ht_le : cardT ≤ r)
    (hbal : a + 1 = (r - cardT) + sumV2T)
    (hexcess : 2 * cardT ≤ sumV2T) :
    a + 2 - omega = sumV2T - cardT ∧ cardT ≤ a + 2 - omega ∧ omega ≤ a + 2 := by
  omega

/-- Monotonicity of `(x + 1) / x` for `D <= x`: `(x + 1) * D <= (D + 1) * x`. -/
theorem unit_fraction_slot_monotone (x D : Nat) (h : D ≤ x) :
    (x + 1) * D ≤ (D + 1) * x := by
  have h1 : x * D + D ≤ x * D + x := Nat.add_le_add_left h (x * D)
  have e1 : (x + 1) * D = x * D + D := by rw [Nat.add_mul, Nat.one_mul]
  have e2 : (D + 1) * x = x * D + x := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm D x]
  rw [e1, e2]
  exact h1

/-- For r <= 4, `R_a <= M_4 = 768 / 385` forces `2^a <= 384` (hence `a <= 8`). -/
theorem r4_max_ratio_forces_two_pow_a_le_384 (twoPowA : Nat)
    (h_ratio : (2 * twoPowA) * 385 ≤ 768 * (twoPowA + 1)) :
    twoPowA ≤ 384 := by
  omega

/-- Universal `r = 5, a >= 9` component bound: `R_9 / M_4 = 1540 / 1539` forces `x <= 1539`. -/
theorem r5_a_ge_9_component_bound_1539 (x otherNum otherDen : Nat)
    (hden : 0 < otherDen)
    (hm4 : otherNum * 385 ≤ 768 * otherDen)
    (hr9 : 1024 * (x * otherDen) ≤ 513 * ((x + 1) * otherNum)) :
    x ≤ 1539 := by
  have hmul1 : 385 * (1024 * (x * otherDen)) ≤ 385 * (513 * ((x + 1) * otherNum)) :=
    Nat.mul_le_mul_left 385 hr9
  have hmul2 : (513 * (x + 1)) * (otherNum * 385) ≤ (513 * (x + 1)) * (768 * otherDen) :=
    Nat.mul_le_mul_left (513 * (x + 1)) hm4
  have h_re1 : 385 * (513 * ((x + 1) * otherNum)) = (513 * (x + 1)) * (otherNum * 385) := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h_chain : 385 * (1024 * (x * otherDen)) ≤ (513 * (x + 1)) * (768 * otherDen) := by
    rw [h_re1] at hmul1
    exact Nat.le_trans hmul1 hmul2
  have h_lhs : 385 * (1024 * (x * otherDen)) = (394240 * x) * otherDen := by
    have hc : 385 * 1024 = 394240 := rfl
    calc
      385 * (1024 * (x * otherDen)) = (385 * 1024) * (x * otherDen) := by rw [Nat.mul_assoc]
      _ = 394240 * (x * otherDen) := by rw [hc]
      _ = (394240 * x) * otherDen := by rw [Nat.mul_assoc]
  have h_rhs : (513 * (x + 1)) * (768 * otherDen) = (393984 * (x + 1)) * otherDen := by
    have hc : 513 * 768 = 393984 := rfl
    calc
      (513 * (x + 1)) * (768 * otherDen) = ((513 * 768) * (x + 1)) * otherDen := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ = (393984 * (x + 1)) * otherDen := by rw [hc]
  rw [h_lhs, h_rhs] at h_chain
  have h_cancel : 394240 * x ≤ 393984 * (x + 1) := Nat.le_of_mul_le_mul_right h_chain hden
  omega

/-- Zero-`decide` verification of all four `t`-staircase rational inequalities (`B < 61/50`, `tail7 < 25/24`). -/
theorem t_staircase_cross_multiplied_bounds :
    3 * 61 < 2 * (2 * 50) ∧
    5 * 61 * 6 < 2 * (4 * 50 * 5) ∧
    9 * 61 * 18 < 2 * (8 * 50 * 13) ∧
    33 * 64 * 25 < 2 * (32 * 35 * 24) := by
  omega

/-- Universal `t = 4` saturation bound: for every `a >= 8` (`twoPowA = 64 * k` with `k >= 4`),
    if `11` is absent from `U` (`P_U * 10000 <= 10115`), then `P_U < 65 * 2^(a-6) / (2^a + 1)`. -/
theorem t4_no11_excluded_all_a_ge_8 (k puNum puDen : Nat)
    (hk : 4 ≤ k)
    (hden : 0 < puDen)
    (hpu : puNum * 10000 ≤ 10115 * puDen) :
    puNum * (64 * k + 1) < (65 * k) * puDen := by
  have hmul : (puNum * 10000) * (64 * k + 1) ≤ (10115 * puDen) * (64 * k + 1) :=
    Nat.mul_le_mul_right (64 * k + 1) hpu
  have hstep : 10115 * (64 * k + 1) < 10000 * (65 * k) := by omega
  have hstrict : (10115 * (64 * k + 1)) * puDen < (10000 * (65 * k)) * puDen :=
    Nat.mul_lt_mul_of_pos_right hstep hden
  have h_re1 : (10115 * puDen) * (64 * k + 1) = (10115 * (64 * k + 1)) * puDen := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [h_re1] at hmul
  have hlt : (puNum * 10000) * (64 * k + 1) < (10000 * (65 * k)) * puDen :=
    Nat.lt_of_le_of_lt hmul hstrict
  have h_lhs : (puNum * 10000) * (64 * k + 1) = (puNum * (64 * k + 1)) * 10000 := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have h_rhs : (10000 * (65 * k)) * puDen = ((65 * k) * puDen) * 10000 := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [h_lhs, h_rhs] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Maximum-Component Sufficiency Lemma for primitive unitary non-deficient numbers:
    if `0 < qi <= qMax` and `sigN * qMax < 2 * n * (qMax + 1)`, then omitting component `qi`
    leaves a strictly unitary deficient divisor (`sigN * qi < 2 * n * (qi + 1)`). -/
theorem primitive_und_max_component_sufficiency (sigN n qi qMax : Nat)
    (hqi_pos : 0 < qi)
    (hqi_le : qi ≤ qMax)
    (h_ge_2n : 2 * n ≤ sigN)
    (h_max_def : sigN * qMax < (2 * n) * (qMax + 1)) :
    sigN * qi < (2 * n) * (qi + 1) := by
  have hdiff : (sigN - 2 * n) * qi ≤ (sigN - 2 * n) * qMax :=
    Nat.mul_le_mul_left (sigN - 2 * n) hqi_le
  have hexp1 : (sigN - 2 * n) * qi + (2 * n) * qi = sigN * qi := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h_ge_2n]
  have hexp2 : (sigN - 2 * n) * qMax + (2 * n) * qMax = sigN * qMax := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h_ge_2n]
  have hlt_max : (sigN - 2 * n) * qMax < 2 * n := by
    have hrw : (2 * n) * (qMax + 1) = (2 * n) * qMax + 2 * n := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hlt_qi : (sigN - 2 * n) * qi < 2 * n := Nat.lt_of_le_of_lt hdiff hlt_max
  have hrw2 : (2 * n) * (qi + 1) = (2 * n) * qi + 2 * n := by
    rw [Nat.mul_add, Nat.mul_one]
  have _ := hqi_pos
  omega

#print axioms exists_prime_dvd_of_two_le
#print axioms exists_prime_pow_coprime_decomp
#print axioms not_unitary_perfect_of_odd
#print axioms even_of_unitary_perfect
#print axioms known_five_upn_product_identities
#print axioms two_adic_budget_excess_law
#print axioms unit_fraction_slot_monotone
#print axioms r4_max_ratio_forces_two_pow_a_le_384
#print axioms r5_a_ge_9_component_bound_1539
#print axioms t_staircase_cross_multiplied_bounds
#print axioms t4_no11_excluded_all_a_ge_8
#print axioms primitive_und_max_component_sufficiency

end OmDegerChat7024e0ded7Audit
