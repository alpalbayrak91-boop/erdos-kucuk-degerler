#!/usr/bin/env python3
"""Deterministic builder and independent verifier for ErdosProblems/141.lean
(erdos_141.variants.first_cases, 3 <= k <= 10) with ECM-62 gap divisors,
388-node Pratt-DAG, radix-256 powMod256 (0 set_option, 0 decide, 0 chr36),
11 x 19 = 209 uniform gap chunks, and fc-upstream v4.33.1 FormalConjecturesUtil patch.
"""
from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
from typing import Dict, List, Tuple


PROJECTS_ROOT = pathlib.Path(os.environ.get("ERDOS141_PROJECTS_ROOT", str(pathlib.Path(__file__).resolve().parents[1])))
KAPI_SOURCE = PROJECTS_ROOT / "formal" / "Erdos141VariantsFirstCasesKapi.lean"
FC_UPSTREAM = pathlib.Path(os.environ.get("FC_UPSTREAM_DIR", str(PROJECTS_ROOT / "formal-conjectures")))

P10_EXPECTED = int(
    "100996972469714247637786655587969840329509324689190041803603417758904341703348882159067229719"
)

ECM_11_DIVISORS: Dict[Tuple[int, int], int] = {
    (0, 132): 46742406203,
    (1, 112): 2850873911694308033,
    (2, 138): 61984871503,
    (2, 174): 819355779317,
    (3, 60): 780694655124869,
    (3, 138): 144456976813,
    (4, 144): 12215512271,
    (5, 34): 111156165179,
    (6, 172): 32402617601,
    (7, 90): 2011043491,
    (7, 180): 1170679253581,
}

EXPECTED_FERMAT2_OFFSETS: List[Tuple[int, int]] = [
    (3, 168),
    (3, 202),
    (4, 34),
    (4, 40),
    (5, 18),
    (6, 132),
    (6, 162),
    (7, 172),
    (8, 64),
]


def is_prime_mr64(n: int) -> bool:
    """Deterministic Miller-Rabin for 64-bit integers and multi-base strong check above."""
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in bases:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_ecm_11_divisors() -> Dict[str, object]:
    """Independently verify all 11 newly found ECM prime divisors of CPAP-10 gaps."""
    checked = []
    for (j, off), f in sorted(ECM_11_DIVISORS.items()):
        m = P10_EXPECTED + j * 210 + off
        if not (1 < f < m):
            raise ValueError(f"Out-of-range divisor for ({j}, {off}): {f}")
        if m % f != 0:
            raise ValueError(f"Non-divisor for ({j}, {off}): {m} mod {f} != 0")
        if not is_prime_mr64(f):
            raise ValueError(f"Factor {f} for ({j}, {off}) failed primality check")
        checked.append({"j": j, "offset": off, "factor": f, "bits": f.bit_length()})
    return {
        "count": len(checked),
        "min_bits": min(item["bits"] for item in checked),
        "max_bits": max(item["bits"] for item in checked),
        "items": checked,
    }


def extract_pratt_and_upgraded_gaps(
    kapi_text: str,
) -> Tuple[List[Tuple[str, int, int, str, str]], List[List[int]], Dict[str, int]]:
    """Extract the 388 Pratt-DAG lemmas, apply the 11 ECM divisors, and verify every witness."""
    lp_lines: List[Tuple[str, int, int, str, str]] = []
    pratt_primes: Dict[str, int] = {}
    lp_re = re.compile(
        r"^private lemma (lp_\d+) : Nat\.Prime (\d+) := "
        r"verifyPrattStep_sound \d+ (\d+) \[(.*?)\] rfl \((.*)\)\Z"
    )
    for raw_line in kapi_text.splitlines():
        line = raw_line.strip()
        if line.startswith("private lemma lp_"):
            m = lp_re.match(line)
            if not m:
                raise ValueError(f"Malformed Pratt lemma line: {line[:80]}")
            name, p_s, a_s, fac_s, proof_s = m.groups()
            p_val = int(p_s)
            a_val = int(a_s)
            fac_pairs = [
                (int(qm), int(em))
                for qm, em in re.findall(r"\((\d+),\s*(\d+)\)", fac_s)
            ]
            prod_val = 1
            for qv, ev in fac_pairs:
                if qv != 2 and qv not in pratt_primes.values():
                    raise ValueError(f"Non-topological prime factor {qv} in {name}")
                prod_val *= qv ** ev
                if pow(a_val, (p_val - 1) // qv, p_val) == 1:
                    raise ValueError(f"Order check failed for {name} factor {qv}")
            if prod_val != p_val - 1:
                raise ValueError(f"Factor product mismatch for {name}")
            if pow(a_val, p_val - 1, p_val) != 1:
                raise ValueError(f"Fermat check failed for {name}")
            pratt_primes[name] = p_val
            lp_lines.append((name, p_val, a_val, fac_s, proof_s))

    if len(lp_lines) != 388:
        raise ValueError(f"Expected 388 Pratt-DAG lemmas, got {len(lp_lines)}")

    row_matches = re.findall(r"private def k10_gap_row_(\d+) : List ℕ := \[(.*?)\]", kapi_text)
    if len(row_matches) != 9:
        raise ValueError(f"Expected 9 gap rows, got {len(row_matches)}")

    upgraded_rows: List[List[int]] = []
    explicit_count = 0
    fermat2_offsets: List[Tuple[int, int]] = []
    for idx_s, body in row_matches:
        j = int(idx_s)
        vals = [int(x.strip()) for x in body.split(",")]
        if len(vals) != 209:
            raise ValueError(f"Row {j} has length {len(vals)} != 209")
        new_vals: List[int] = []
        for pos, f_val in enumerate(vals):
            off = pos + 1
            m_num = P10_EXPECTED + j * 210 + off
            if f_val == 0 and (j, off) in ECM_11_DIVISORS:
                f_val = ECM_11_DIVISORS[(j, off)]
            if f_val == 0:
                if pow(2, m_num - 1, m_num) == 1:
                    raise ValueError(f"Fermat-2 check failed at ({j}, {off})")
                fermat2_offsets.append((j, off))
            else:
                if not (1 < f_val < m_num and m_num % f_val == 0):
                    raise ValueError(f"Invalid divisor {f_val} at ({j}, {off})")
                explicit_count += 1
            new_vals.append(f_val)
        upgraded_rows.append(new_vals)

    if fermat2_offsets != EXPECTED_FERMAT2_OFFSETS:
        raise ValueError(f"Unexpected Fermat-2 offsets: {fermat2_offsets}")

    stats = {
        "pratt_dag_nodes": len(lp_lines),
        "total_gaps": 9 * 209,
        "explicit_divisors": explicit_count,
        "fermat2_gaps": len(fermat2_offsets),
    }
    return lp_lines, upgraded_rows, stats


def render_erdos141_core_block(
    lp_lines: List[Tuple[str, int, int, str, str]],
    upgraded_rows: List[List[int]],
    for_fc_upstream: bool,
) -> str:
    """Render the zero-set_option, zero-decide CPAP-10 certificate block (11 x 19 chunks)."""
    attr = "@[category API, AMS 5 11]\n" if for_fc_upstream else ""
    vis = "" if for_fc_upstream else "private "

    out: List[str] = []
    if for_fc_upstream:
        out.append("namespace FirstCasesCert\n")

    out.append(
        f"""{vis}def bound320 : ℕ := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576

{attr}{vis}lemma bound320_eq : bound320 = 256 ^ 40 := rfl

{vis}def sq8 (b m : ℕ) : ℕ := ((b ^ 16 % m) ^ 16) % m

{vis}def powByte (b r m : ℕ) : ℕ := ((b ^ (r % 16) % m) * (((b ^ 16 % m) ^ (r / 16)) % m)) % m

{attr}{vis}lemma sq8_modEq (b m : ℕ) : sq8 b m ≡ b ^ 256 [MOD m] := by
  unfold sq8
  have h16 : b ^ 16 % m ≡ b ^ 16 [MOD m] := Nat.mod_modEq _ _
  have h256 : (b ^ 16 % m) ^ 16 ≡ (b ^ 16) ^ 16 [MOD m] := h16.pow 16
  exact (Nat.mod_modEq _ _).trans (by simpa [← pow_mul] using h256)

{attr}{vis}lemma powByte_modEq (b r m : ℕ) : powByte b r m ≡ b ^ r [MOD m] := by
  unfold powByte
  have h1 : b ^ (r % 16) % m ≡ b ^ (r % 16) [MOD m] := Nat.mod_modEq _ _
  have h2 : ((b ^ 16 % m) ^ (r / 16)) % m ≡ (b ^ 16) ^ (r / 16) [MOD m] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq (b ^ 16) m).pow (r / 16))
  have hm := (Nat.mod_modEq _ _).trans (h1.mul h2)
  have hr : r = r % 16 + 16 * (r / 16) := by omega
  conv_rhs => rw [hr, pow_add, pow_mul]
  exact hm

{vis}def powMod256 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m, acc => acc % m
  | fuel + 1, b, e, m, acc =>
    match e == 0 with
    | true => acc % m
    | false => powMod256 fuel (sq8 b m) (e / 256) m ((acc * powByte b (e % 256) m) % m)

{vis}def powMod (b e m : ℕ) : ℕ := powMod256 40 (b % m) e m 1

{attr}{vis}lemma powMod256_eq : ∀ (fuel b e m acc : ℕ), e < 256 ^ fuel →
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

{attr}{vis}lemma powMod_eq (b e m : ℕ) (he : e < bound320) : powMod b e m = b ^ e % m := by
  rw [bound320_eq] at he
  unfold powMod
  rw [powMod256_eq 40 _ _ _ _ he]
  have h : (b % m) ^ e ≡ b ^ e [MOD m] := (Nat.mod_modEq b m).pow e
  simpa [Nat.ModEq] using (Nat.ModEq.refl 1).mul h

{vis}def prodFactorsPlain : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: rest => q ^ e * prodFactorsPlain rest

{vis}def checkFactorOrders (p a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, e) :: rest =>
    (Nat.ble 2 q) && (Nat.ble 1 e) && (powMod a ((p - 1) / q) p != 1) && checkFactorOrders p a rest

{vis}def verifyPrattStep (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  (Nat.ble 3 p) && (Nat.ble (p + 1) bound320) && (prodFactorsPlain factors == p - 1) &&
  (powMod a (p - 1) p == 1) && checkFactorOrders p a factors

{vis}inductive AllPrimeFirst : List (ℕ × ℕ) → Prop
  | nil : AllPrimeFirst []
  | cons {{q e : ℕ}} {{tl : List (ℕ × ℕ)}} : Nat.Prime q → AllPrimeFirst tl → AllPrimeFirst ((q, e) :: tl)

{attr}{vis}lemma allPrimeFirst_mem {{fs : List (ℕ × ℕ)}} (h : AllPrimeFirst fs) :
    ∀ x ∈ fs, Nat.Prime x.1 := by
  induction h with
  | nil => intro x hx; simp at hx
  | cons hq _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | htl
    · exact hq
    · exact ih x htl

{attr}{vis}lemma checkFactorOrders_mem {{p a : ℕ}} {{fs : List (ℕ × ℕ)}}
    (h : checkFactorOrders p a fs = true) {{q e : ℕ}} (hmem : (q, e) ∈ fs) :
    q ≥ 2 ∧ e ≥ 1 ∧ powMod a ((p - 1) / q) p ≠ 1 := by
  induction fs with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨q', e'⟩
    simp only [checkFactorOrders, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne] at h
    rcases List.mem_cons.1 hmem with heq | htl
    · cases heq; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    · exact ih h.2 htl

{attr}{vis}lemma dvd_prodFactorsPlain_of_prime_dvd {{q : ℕ}} (hq : Nat.Prime q) :
    ∀ {{fs : List (ℕ × ℕ)}}, (∀ x ∈ fs, Nat.Prime x.1) → q ∣ prodFactorsPlain fs → ∃ x ∈ fs, x.1 = q
  | [], _, hdvd => by simp [prodFactorsPlain] at hdvd; exact absurd hdvd hq.ne_one
  | (r, e) :: rest, hall, hdvd => by
    simp only [prodFactorsPlain] at hdvd
    rcases hq.dvd_mul.1 hdvd with h1 | h2
    · have hqr := hq.dvd_of_dvd_pow h1
      have hrp : Nat.Prime r := hall (r, e) (by simp)
      exact ⟨(r, e), by simp, ((Nat.prime_dvd_prime_iff_eq hq hrp).1 hqr).symm⟩
    · rcases dvd_prodFactorsPlain_of_prime_dvd hq (fun x hx => hall x (by simp [hx])) h2 with ⟨x, hx, hxq⟩
      exact ⟨x, by simp [hx], hxq⟩

{attr}{vis}lemma powMod_eq_one_coprime {{a e p : ℕ}} (he : e ≥ 1) (he320 : e < bound320) (h : powMod a e p = 1) :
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

{attr}{vis}theorem verifyPrattStep_sound (p a : ℕ) (factors : List (ℕ × ℕ))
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
"""
    )

    for name, p_val, a_val, fac_s, proof_s in lp_lines:
        out.append(
            f"{attr}{vis}lemma {name} : Nat.Prime {p_val} := "
            f"verifyPrattStep_sound {p_val} {a_val} [{fac_s}] rfl ({proof_s})"
        )

    out.append(f"\n{vis}def P10 : ℕ := {P10_EXPECTED}")
    for i in range(10):
        out.append(f"{attr}{vis}lemma k10_prime_{i} : Nat.Prime (P10 + {i} * 210) := lp_{378 + i}")

    out.append(
        f"""
{attr}{vis}lemma fermat2_not_prime {{m : ℕ}} (hm2 : 2 < m) (hm320 : m < bound320) (hfail : powMod 2 (m - 1) m ≠ 1) :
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

{vis}def verifyGapRowHybrid (base j : ℕ) : List ℕ → Bool
  | [] => true
  | f :: rest =>
    let m := base + j
    let ok :=
      match f == 0 with
      | true => (Nat.ble 3 m) && (Nat.ble (m + 1) bound320) && (powMod 2 (m - 1) m != 1)
      | false => (Nat.ble 2 f) && (Nat.ble (f + 1) m) && (m % f == 0)
    ok && verifyGapRowHybrid base (j + 1) rest

{attr}{vis}lemma verifyGapRowHybrid_sound (base j : ℕ) (fs : List ℕ)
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
"""
    )

    chunk_slices = [(19 * c, 19 * (c + 1), 1 + 19 * c, 19) for c in range(11)]
    for j, row in enumerate(upgraded_rows):
        for c_idx, (s0, s1, j_start, clen) in enumerate(chunk_slices):
            sub = ", ".join(str(v) for v in row[s0:s1])
            out.append(f"{vis}def k10_gap_{j}_{c_idx} : List ℕ := [{sub}]")
            out.append(
                f"{attr}{vis}lemma k10_gap_ok_{j}_{c_idx} : "
                f"verifyGapRowHybrid (P10 + {j} * 210) {j_start} k10_gap_{j}_{c_idx} = true := rfl"
            )
            out.append(
                f"{attr}{vis}lemma k10_gap_len_{j}_{c_idx} : "
                f"k10_gap_{j}_{c_idx}.length = {clen} := rfl"
            )

    out.append(
        f"""
{attr}{vis}lemma k10_all_primes : ∀ i < 10, Nat.Prime (P10 + i * 210)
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

{attr}{vis}lemma k10_chunk19_step (base start : ℕ) (c : List ℕ)
    (hok : verifyGapRowHybrid base start c = true) (hlen : c.length = 19)
    {{m : ℕ}} (hm1 : base + start ≤ m) (hm2 : m < base + start + 19) : ¬ Nat.Prime m := by
  have hs := verifyGapRowHybrid_sound base start c hok (m - (base + start)) (by omega)
  have heq : m = base + (start + (m - (base + start))) := by omega
  rw [heq]; exact hs
"""
    )

    for j in range(9):
        lines_j = [
            f"{attr}{vis}lemma k10_row_gaps_{j} : ∀ m, P10 + {j} * 210 < m → m < P10 + ({j} + 1) * 210 → ¬ Nat.Prime m := by",
            "  intro m hm1 hm2",
        ]
        for c_idx in range(10):
            end_off = 1 + 19 * (c_idx + 1)
            start_off = 1 + 19 * c_idx
            lines_j.append(f"  by_cases hc{c_idx} : m < P10 + {j} * 210 + {end_off}")
            lines_j.append(
                f"  · exact k10_chunk19_step (P10 + {j} * 210) {start_off} k10_gap_{j}_{c_idx} "
                f"k10_gap_ok_{j}_{c_idx} k10_gap_len_{j}_{c_idx} (by omega) hc{c_idx}"
            )
        lines_j.append(
            f"  exact k10_chunk19_step (P10 + {j} * 210) 191 k10_gap_{j}_10 "
            f"k10_gap_ok_{j}_10 k10_gap_len_{j}_10 (by omega) (by omega)"
        )
        out.append("\n".join(lines_j))

    out.append(
        f"{attr}{vis}lemma k10_all_gaps : ∀ i < 9, ∀ m, P10 + i * 210 < m → m < P10 + (i + 1) * 210 → ¬ Nat.Prime m"
    )
    for j in range(9):
        out.append(f"  | {j}, _ => k10_row_gaps_{j}")
    out.append("  | _ + 9, hi => absurd hi (by omega)")

    out.append(
        f"""
{attr}{vis}lemma nth_prime_step {{a p q : ℕ}} (ha : a.nth Nat.Prime = p) (hq : Nat.Prime q) (hpq : p < q)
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

{attr}{vis}theorem cpap_from_primes_and_gaps (p0 d k : ℕ) (hk1 : k ≥ 1) (hd1 : d ≥ 1)
    (hp : ∀ i < k, Nat.Prime (p0 + i * d))
    (hg : ∀ i < k - 1, ∀ m, p0 + i * d < m → m < p0 + (i + 1) * d → ¬ Nat.Prime m) :
    ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  let s : Set ℕ := {{p0 + n * d | (n : ℕ) (_ : n < k)}}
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
"""
    )
    if for_fc_upstream:
        out.append("end FirstCasesCert\n")

    res = "\n".join(out)
    if chr(36) in res:
        raise ValueError("chr(36) detected in rendered Erdos 141 Lean block")
    return res


def make_git_u1_patch(base_file: pathlib.Path, new_content: str, rel_path: str) -> bytes:
    """Create a clean unified -U1 git patch against base_file and assert zero chr(36)."""
    with tempfile.TemporaryDirectory() as td:
        tmp = pathlib.Path(td)
        subprocess.run(["git", "init", "-q", str(tmp)], check=True)
        subprocess.run(["git", "-C", str(tmp), "config", "user.email", "patch-builder@example.org"], check=True)
        subprocess.run(["git", "-C", str(tmp), "config", "user.name", "Alp Albayrak"], check=True)
        target = tmp / rel_path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(base_file, target)
        subprocess.run(["git", "-C", str(tmp), "add", rel_path], check=True)
        subprocess.run(["git", "-C", str(tmp), "commit", "-q", "-m", "base"], check=True)
        target.write_text(new_content, encoding="utf-8")
        diff_res = subprocess.run(
            ["git", "-C", str(tmp), "diff", "-U1", "--", rel_path],
            capture_output=True,
            check=True,
        )
        patch_bytes = diff_res.stdout
        patch_str = patch_bytes.decode("utf-8")
        if chr(36) in patch_str:
            bad = [i + 1 for i, ln in enumerate(patch_str.splitlines()) if chr(36) in ln]
            raise ValueError(f"chr(36) found in patch {rel_path} at lines {bad}")
        shutil.copy2(base_file, target)
        chk = subprocess.run(
            ["git", "-C", str(tmp), "apply", "--check", "-"],
            input=patch_bytes,
            capture_output=True,
        )
        if chk.returncode != 0:
            raise ValueError(f"git apply --check failed for {rel_path}: {chk.stderr.decode()}")
        return patch_bytes


def main() -> int:
    ecm_report = verify_ecm_11_divisors()
    kapi_text = KAPI_SOURCE.read_text(encoding="utf-8")
    lp_lines, upgraded_rows, e141_stats = extract_pratt_and_upgraded_gaps(kapi_text)
    standalone_core = render_erdos141_core_block(lp_lines, upgraded_rows, for_fc_upstream=False)

    mathlib_e141 = f"""/-
Copyright 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)
SPDX-License-Identifier: Apache-2.0

Self-contained Mathlib4 proof of `Erdos141.erdos_141.variants.first_cases` (3 <= k <= 10)
with zero `set_option`, zero `decide`, 388-node Pratt-DAG, and 1,872/1,881 explicit divisors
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

def Set.IsAPOfLengthWith {{α : Type*}} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {{a + n • d | (n : ℕ) (_ : n < l)}}

def Set.IsAPOfLength {{α : Type*}} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

namespace Erdos141

def Set.IsPrimeProgressionOfLength (s : Set ℕ) (l : ℕ∞) : Prop :=
    ∃ a, ENat.card s = l ∧ s = {{(a + n).nth Nat.Prime | (n : ℕ) (_ : n < l)}}

open Nat Erdos141

def Set.IsAPAndPrimeProgressionOfLength (s : Set ℕ) (l : ℕ) :=
   s.IsAPOfLength l ∧ s.IsPrimeProgressionOfLength l

{standalone_core}

theorem erdos_141.variants.first_cases :
    (∀ k ≥ 3, k ≤ 10 → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k) := by
  intro k hk3 hk10
  exact cpap_from_primes_and_gaps P10 210 k (by omega) (by omega)
    (fun i hi => k10_all_primes i (by omega))
    (fun i hi => k10_all_gaps i (by omega))

end Erdos141
"""
    if chr(36) in mathlib_e141:
        raise ValueError("chr(36) in mathlib_e141")
    mathlib_out = PROJECTS_ROOT / "formal" / "Erdos141FirstCasesEcm62Mathlib.lean"
    mathlib_out.write_text(mathlib_e141, encoding="utf-8")

    kapi_e141 = f"""/-
Copyright 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)
SPDX-License-Identifier: Apache-2.0
-/
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

namespace Erdos141

def Set.IsPrimeProgressionOfLength (s : Set ℕ) (l : ℕ∞) : Prop :=
    ∃ a, ENat.card s = l ∧ s = {{(a + n).nth Nat.Prime | (n : ℕ) (_ : n < l)}}

open Nat Erdos141

def Set.IsAPAndPrimeProgressionOfLength (s : Set ℕ) (l : ℕ) :=
   s.IsAPOfLength l ∧ s.IsPrimeProgressionOfLength l

{standalone_core}

theorem erdos_141.variants.first_cases :
    (∀ k ≥ 3, k ≤ 10 → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k) := by
  intro k hk3 hk10
  exact cpap_from_primes_and_gaps P10 210 k (by omega) (by omega)
    (fun i hi => k10_all_primes i (by omega))
    (fun i hi => k10_all_gaps i (by omega))

end Erdos141
"""
    kapi_out = PROJECTS_ROOT / "formal" / "Erdos141FirstCasesEcm62Kapi.lean"
    kapi_out.write_text(kapi_e141, encoding="utf-8")

    base_141 = FC_UPSTREAM / "FormalConjectures" / "ErdosProblems" / "141.lean"
    orig_141 = base_141.read_text(encoding="utf-8")
    fc_e141_block = render_erdos141_core_block(lp_lines, upgraded_rows, for_fc_upstream=True)
    anchor_141 = "def Set.IsAPAndPrimeProgressionOfLength (s : Set ℕ) (l : ℕ) :=\n   s.IsAPOfLength l ∧ s.IsPrimeProgressionOfLength l\n"
    patched_141 = orig_141.replace(anchor_141, anchor_141 + "\n" + fc_e141_block + "\n", 1)
    old_thm_141 = """theorem erdos_141.variants.first_cases :
    (∀ k ≥ 3, k ≤ 10 → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k) := by
  sorry"""
    new_thm_141 = """theorem erdos_141.variants.first_cases :
    (∀ k ≥ 3, k ≤ 10 → ∃ (s : Set ℕ), s.IsAPAndPrimeProgressionOfLength k) := by
  intro k hk3 hk10
  exact FirstCasesCert.cpap_from_primes_and_gaps FirstCasesCert.P10 210 k (by omega) (by omega)
    (fun i hi => FirstCasesCert.k10_all_primes i (by omega))
    (fun i hi => FirstCasesCert.k10_all_gaps i (by omega))"""
    patched_141 = patched_141.replace(old_thm_141, new_thm_141, 1)

    patch_141_bytes = make_git_u1_patch(
        base_141, patched_141, "FormalConjectures/ErdosProblems/141.lean"
    )
    patch_141_path = PROJECTS_ROOT / "patches" / "erdos141_first_cases_ecm62_zero_setoption_fc_upstream.patch"
    patch_141_path.write_bytes(patch_141_bytes)

    summary = {
        "kapi_source_sha256": hashlib.sha256(kapi_text.encode()).hexdigest(),
        "kapi_source_bytes": len(kapi_text.encode()),
        "stats": e141_stats,
        "ecm_11": ecm_report,
        "mathlib_lean": str(mathlib_out),
        "mathlib_lean_bytes": len(mathlib_e141.encode()),
        "mathlib_lean_sha256": hashlib.sha256(mathlib_e141.encode()).hexdigest(),
        "kapi_ecm62_lean": str(kapi_out),
        "kapi_ecm62_bytes": len(kapi_e141.encode()),
        "kapi_ecm62_sha256": hashlib.sha256(kapi_e141.encode()).hexdigest(),
        "fc_patch": str(patch_141_path),
        "fc_patch_bytes": len(patch_141_bytes),
        "fc_patch_sha256": hashlib.sha256(patch_141_bytes).hexdigest(),
        "fc_patch_chr36": patch_141_bytes.decode().count(chr(36)),
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
