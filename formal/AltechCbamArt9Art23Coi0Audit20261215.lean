/-
  AltechCbamArt9Art23Coi0Audit20261215.lean
  Audit Target: IS-BLG-0CC729D0 / bulgu:BLG-0CC729D0
    - products_v2/altech/src/altech_cbam_2026_settlement_engine.py (v1.3.1 vs v1.3.2/v1.3.3)
    - konu9/tools/konu9_altech_art9_art23_repurchase_parity_gate.py
  Legal & Mathematical Domain:
    Regulation (EU) 2023/956 & Omnibus Regulation (EU) 2025/2083:
    Art. 9 (origin carbon price reduction), Art. 21(1a) (2026 quarterly ETS pricing),
    Art. 22(2) (50% quarterly holding), Art. 23(2)-(3) (repurchase cap & lot price),
    and Art. 24(2)-(3) (1 November zero-compensation cancellation / forfeiture).

  SCOPE DISCLOSURE (HONEST EPISTEMIC BOUNDARY):
  1. UNIVERSALLY PROVED (forall-quantified over all Nat parameters, Pure-Init Lean 4.36.0,
     zero imports, zero Mathlib, zero sorry, zero custom axioms, zero native_decide, zero ASCII-36):
     - thm01_certificate_mass_conservation_with_dispute: exact 4-way partition
       surrendered + repurchased + suspended + forfeited = purchased for all inputs.
     - thm02_certificate_mass_conservation_zero_dispute: exact 3-way partition
       surrendered + repurchased + forfeited = purchased when disputed = 0.
     - thm03_repurchase_cap_and_excess_bounds: non-negativity and upper bounds
       repurchased <= cap, repurchased <= excess, surrendered <= purchased, surrendered <= reqCeil.
     - thm04_art24_forfeiture_antitone_in_cap: raising repurchase cap (cap131 <= cap132)
       weakly reduces Art. 24 forfeiture (forfeited_v132 <= forfeited_v131) for all dispute levels.
     - thm05_repurchase_monotone_in_cap: raising repurchase cap weakly increases repurchased certs.
     - thm06_art23_one_third_floor_monotone: original Art. 23(2) 1/3 cap floor(P/3) is monotone.
     - thm07_art23_one_third_division_rounding_gap: for all k and r in {1, 2}, P = 3*k + r
       has strict rounding separation 3*floor(P/3) < P < 3*ceil(P/3) with gap ceil - floor = 1.
     - thm08_art22_half_cap_monotone: Omnibus Art. 22(2)/23(2) 50% ceiling cap on 10000-bps
       certificates is monotone across all non-negative emission schedules.
     - thm09_semi_saturated_flat_mean_collapse_universal: whenever low-price quarter and
       flat-mean Art. 9 credits saturate net liability while high-price quarter does not,
       v1.3.1 flat-mean cap collapses to 0 whereas v1.3.2 Art. 21(1a) cap is strictly >= 1.
     - thm10_unsaturated_harmonic_arithmetic_inversion_universal: for all positive distinct
       prices p1 != p2, 4 * p1 * p2 < (p1 + p2)^2 (strict HM < AM inequality), proving that
       in the unsaturated interior Art. 9 regime v1.3.1 flat-mean strictly overestimates certs.
     - thm11_heterogeneous_lot_pricing_divergence_universal: for all rep > 0 and pLow < pHigh,
       FIFO low-lot refund < equal-lot average refund < high-quarter emission-weighted refund.
     - thm12_mixed_sector_deminimis_art9_cap_collapse_universal: for all 0 < massKg <= 50000
       and positive non-threshold (electricity/hydrogen) certificates under Art. 9 > 0,
       gating holding calculation on header mass_de_minimis_exempt collapses cap to 0.

  2. SHOWN BY FINITE EXACT BASIS-POINT / USD-CENT WITNESSES (kernel decidable arithmetic):
     - witness01_probe1a_exact_bps: PROBE1A exact 10000-bps witness (3.9275 certs, cap 0 -> 2,
       forfeiture 16 -> 14 certs, 32400 USD cents = 324.00 USD recovered).
     - witness02_probe3_exact_bps_and_51840_cents: PROBE3 exact 10000-bps witness (6.5700 certs,
       cap 0 -> 4, forfeiture 13 -> 9 certs, 51840 USD cents = 518.40 USD artificial forfeiture saved).
     - witness03_unsaturated_and_lot_edge_cases: concrete integer witness for unsaturated cap
       overestimation (cap 6 vs flat 7), Art. 23(3) lot refund gap (324.00 vs 216.00 vs 108.00 USD),
       1/3 vs 50% cap separation at P = 17, R = 7 (5 vs 6 vs 4), and de minimis skewed-lot
       mean-price fallback gap (2160.00 USD vs 1296.00 USD = 864.00 USD).

  3. OUT OF SCOPE OF THIS LEAN FILE (verified separately via Python -O, SymPy 1.14, and Z3):
     - Python Decimal ROUND_HALF_UP sub-basis-point string parsing, XML/SARIF schema validation,
       and ZIP/manifest SHA-256 supply-chain packaging state.
  -- SCOPE_END
-/

namespace AltechCbamArt9Art23Coi0Audit20261215

def surrenderedCerts (purchased reqCeil : Nat) : Nat :=
  min purchased reqCeil

def excessCerts (purchased reqCeil : Nat) : Nat :=
  purchased - surrenderedCerts purchased reqCeil

def repurchasedCerts (purchased reqCeil cap : Nat) : Nat :=
  min (excessCerts purchased reqCeil) cap

def remAfterRepurchase (purchased reqCeil cap : Nat) : Nat :=
  excessCerts purchased reqCeil - repurchasedCerts purchased reqCeil cap

def suspendedDisputeCerts (purchased reqCeil cap disputed : Nat) : Nat :=
  min (remAfterRepurchase purchased reqCeil cap) disputed

def forfeitedNov1Certs (purchased reqCeil cap disputed : Nat) : Nat :=
  remAfterRepurchase purchased reqCeil cap - suspendedDisputeCerts purchased reqCeil cap disputed

/-- Ceiling of 50% holding obligation on 10000-scaled certificate units: ceil((certBps / 10000) / 2). -/
def ceilHalfBps (certBps : Nat) : Nat :=
  (certBps + 19999) / 20000

/-- Original Regulation (EU) 2023/956 Art. 23(2) integer floor and ceiling of 1/3 purchased cap. -/
def oneThirdFloorCap (purchased : Nat) : Nat :=
  purchased / 3

def oneThirdCeilCap (purchased : Nat) : Nat :=
  (purchased + 2) / 3

/-- Exact 10000-bps certificates due in a quarter after Art. 9 credit origPaidEurBps / priceEur. -/
def art9CertsBps (netBeforeBps origPaidEurBps priceEur : Nat) : Nat :=
  netBeforeBps - min (origPaidEurBps / priceEur) netBeforeBps

/-- Universal Theorem 1: 4-way exact certificate conservation with contested dispute suspension. -/
theorem thm01_certificate_mass_conservation_with_dispute :
    ∀ (purchased reqCeil cap disputed : Nat),
      surrenderedCerts purchased reqCeil +
        repurchasedCerts purchased reqCeil cap +
        suspendedDisputeCerts purchased reqCeil cap disputed +
        forfeitedNov1Certs purchased reqCeil cap disputed = purchased := by
  intro purchased reqCeil cap disputed
  unfold forfeitedNov1Certs suspendedDisputeCerts remAfterRepurchase repurchasedCerts excessCerts surrenderedCerts
  omega

/-- Universal Theorem 2: 3-way exact certificate conservation when contested dispute is zero. -/
theorem thm02_certificate_mass_conservation_zero_dispute :
    ∀ (purchased reqCeil cap : Nat),
      surrenderedCerts purchased reqCeil +
        repurchasedCerts purchased reqCeil cap +
        forfeitedNov1Certs purchased reqCeil cap 0 = purchased := by
  intro purchased reqCeil cap
  unfold forfeitedNov1Certs suspendedDisputeCerts remAfterRepurchase repurchasedCerts excessCerts surrenderedCerts
  omega

/-- Universal Theorem 3: Repurchase and surrender upper-bound invariants. -/
theorem thm03_repurchase_cap_and_excess_bounds :
    ∀ (purchased reqCeil cap : Nat),
      repurchasedCerts purchased reqCeil cap <= cap ∧
      repurchasedCerts purchased reqCeil cap <= excessCerts purchased reqCeil ∧
      surrenderedCerts purchased reqCeil <= purchased ∧
      surrenderedCerts purchased reqCeil <= reqCeil := by
  intro purchased reqCeil cap
  unfold repurchasedCerts excessCerts surrenderedCerts
  omega

/-- Universal Theorem 4: Art. 24 forfeiture decreases monotonically when repurchase cap increases. -/
theorem thm04_art24_forfeiture_antitone_in_cap :
    ∀ (purchased reqCeil cap131 cap132 disputed : Nat),
      cap131 <= cap132 ->
      forfeitedNov1Certs purchased reqCeil cap132 disputed <=
        forfeitedNov1Certs purchased reqCeil cap131 disputed := by
  intro purchased reqCeil cap131 cap132 disputed hcap
  unfold forfeitedNov1Certs suspendedDisputeCerts remAfterRepurchase repurchasedCerts excessCerts surrenderedCerts
  omega

/-- Universal Theorem 5: Art. 23 repurchased volume is monotone non-decreasing in the cap. -/
theorem thm05_repurchase_monotone_in_cap :
    ∀ (purchased reqCeil cap131 cap132 : Nat),
      cap131 <= cap132 ->
      repurchasedCerts purchased reqCeil cap131 <= repurchasedCerts purchased reqCeil cap132 := by
  intro purchased reqCeil cap131 cap132 hcap
  unfold repurchasedCerts excessCerts surrenderedCerts
  omega

/-- Universal Theorem 6: Original Art. 23(2) 1/3 repurchase cap monotonicity. -/
theorem thm06_art23_one_third_floor_monotone :
    ∀ (p1 p2 : Nat),
      p1 <= p2 -> oneThirdFloorCap p1 <= oneThirdFloorCap p2 := by
  intro p1 p2 hle
  unfold oneThirdFloorCap
  omega

/-- Universal Theorem 7: Exact 1/3 non-divisibility rounding boundary for all P = 3*k + r (r in {1,2}). -/
theorem thm07_art23_one_third_division_rounding_gap :
    ∀ (k r : Nat),
      (r = 1 ∨ r = 2) ->
      oneThirdFloorCap (3 * k + r) = k ∧
      oneThirdCeilCap (3 * k + r) = k + 1 ∧
      3 * oneThirdFloorCap (3 * k + r) < 3 * k + r ∧
      3 * k + r < 3 * oneThirdCeilCap (3 * k + r) := by
  intro k r hr
  unfold oneThirdFloorCap oneThirdCeilCap
  omega

/-- Universal Theorem 8: Omnibus Art. 22(2) / Art. 23(2) 50% ceiling cap monotonicity. -/
theorem thm08_art22_half_cap_monotone :
    ∀ (b1 b2 : Nat),
      b1 <= b2 -> ceilHalfBps b1 <= ceilHalfBps b2 := by
  intro b1 b2 hle
  unfold ceilHalfBps
  omega

/-- Universal Theorem 9: Semi-saturated Art. 9 regime separates v1.3.1 (cap = 0) from v1.3.2 (cap >= 1). -/
theorem thm09_semi_saturated_flat_mean_collapse_universal :
    ∀ (netBps q1Red q4Red meanRed : Nat),
      netBps <= q1Red ->
      netBps <= meanRed ->
      q4Red < netBps ->
      let flatCerts := (netBps - min meanRed netBps) + (netBps - min meanRed netBps)
      let art21Certs := (netBps - min q1Red netBps) + (netBps - min q4Red netBps)
      flatCerts = 0 ∧
      ceilHalfBps flatCerts = 0 ∧
      art21Certs = netBps - q4Red ∧
      1 <= ceilHalfBps art21Certs := by
  intro netBps q1Red q4Red meanRed hq1 hmean hq4
  dsimp
  unfold ceilHalfBps
  omega

/-- Helper algebraic step: for a >= 0 and d > 0, 4 * a * (a + d) < (2 * a + d) * (2 * a + d). -/
theorem hm_lt_am_step (a d : Nat) (hd : 0 < d) :
    4 * a * (a + d) < (a + (a + d)) * (a + (a + d)) := by
  have h1 : 4 * a * (a + d) = 4 * (a * a) + 4 * (a * d) := by
    rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_add]
  have h2 : (a + (a + d)) * (a + (a + d)) = 4 * (a * a) + 4 * (a * d) + d * d := by
    have hsum : a + (a + d) = 2 * a + d := by omega
    rw [hsum, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    have haa : (2 * a) * (2 * a) = 4 * (a * a) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc a 2 a, Nat.mul_comm a 2, Nat.mul_assoc, ← Nat.mul_assoc 2 2]
    have had1 : (2 * a) * d = 2 * (a * d) := by rw [Nat.mul_assoc]
    have had2 : d * (2 * a) = 2 * (a * d) := by
      rw [Nat.mul_comm d (2 * a), Nat.mul_assoc]
    rw [haa, had1, had2]
    omega
  have hdd : 0 < d * d := Nat.mul_pos hd hd
  omega

/-- Universal Theorem 10: Harmonic-Arithmetic strict inequality 4*p1*p2 < (p1+p2)^2 for p1 != p2,
    governing unsaturated Art. 9 overestimation by v1.3.1 flat-mean pricing. -/
theorem thm10_unsaturated_harmonic_arithmetic_inversion_universal :
    ∀ (p1 p2 : Nat),
      p1 ≠ p2 -> 4 * p1 * p2 < (p1 + p2) * (p1 + p2) := by
  intro p1 p2 hne
  have hsplit : p1 < p2 ∨ p2 < p1 := by omega
  cases hsplit with
  | inl hlt =>
    have hd : 0 < p2 - p1 := by omega
    have heq : p1 + (p2 - p1) = p2 := by omega
    have hstep := hm_lt_am_step p1 (p2 - p1) hd
    rw [heq] at hstep
    exact hstep
  | inr hgt =>
    have hd : 0 < p1 - p2 := by omega
    have heq : p2 + (p1 - p2) = p1 := by omega
    have hstep := hm_lt_am_step p2 (p1 - p2) hd
    rw [heq] at hstep
    have hcomm1 : 4 * p1 * p2 = 4 * p2 * p1 := by
      rw [Nat.mul_assoc, Nat.mul_comm p1 p2, ← Nat.mul_assoc]
    have hcomm2 : p1 + p2 = p2 + p1 := Nat.add_comm p1 p2
    rw [hcomm1, hcomm2]
    exact hstep

/-- Universal Theorem 11: Art. 23(3) heterogeneous lot-price refund ordering across FIFO, mean-lot, and high-quarter eff_price. -/
theorem thm11_heterogeneous_lot_pricing_divergence_universal :
    ∀ (rep pLow pHigh : Nat),
      0 < rep ->
      pLow < pHigh ->
      rep * pLow < rep * pHigh ∧
      2 * (rep * pLow) < rep * (pLow + pHigh) ∧
      rep * (pLow + pHigh) < 2 * (rep * pHigh) := by
  intro rep pLow pHigh hrep hlt
  have hmain : rep * pLow < rep * pHigh := Nat.mul_lt_mul_of_pos_left hlt hrep
  have hdist : rep * (pLow + pHigh) = rep * pLow + rep * pHigh := Nat.mul_add rep pLow pHigh
  omega

/-- Universal Theorem 12: Mixed mass-threshold (0 < massKg <= 50000) + non-threshold taxable certificates
    under Art. 9 > 0 collapses header-gated holding cap to 0 despite positive true Art. 22(2) cap. -/
theorem thm12_mixed_sector_deminimis_art9_cap_collapse_universal :
    ∀ (massKg nonThreshCertBps : Nat),
      0 < massKg ->
      massKg <= 50000 ->
      0 < nonThreshCertBps ->
      (if (0 < massKg ∧ massKg <= 50000) then 0 else ceilHalfBps nonThreshCertBps) = 0 ∧
      1 <= ceilHalfBps nonThreshCertBps := by
  intro massKg nonThreshCertBps hpos hle hcert
  unfold ceilHalfBps
  split
  · omega
  · omega

/-- Finite Witness 1: PROBE1A exact 10000-bps and USD-cent verification (cap 0 -> 2, 324.00 USD recovered). -/
theorem witness01_probe1a_exact_bps :
    art9CertsBps 199275 24000000 100 = 0 ∧
    art9CertsBps 199275 24000000 50 = 0 ∧
    art9CertsBps 199275 24000000 150 = 39275 ∧
    ceilHalfBps 0 = 0 ∧
    ceilHalfBps 39275 = 2 ∧
    repurchasedCerts 20 4 0 = 0 ∧
    repurchasedCerts 20 4 2 = 2 ∧
    forfeitedNov1Certs 20 4 0 0 = 16 ∧
    forfeitedNov1Certs 20 4 2 0 = 14 ∧
    2 * 16200 = 32400 := by
  decide

/-- Finite Witness 2: PROBE3 exact 10000-bps and 518.40 USD (51840 cents) forfeiture-prevention witness. -/
theorem witness02_probe3_exact_bps_and_51840_cents :
    art9CertsBps 132850 12000000 80 = 0 ∧
    art9CertsBps 132850 12000000 40 = 0 ∧
    art9CertsBps 132850 12000000 120 = 32850 ∧
    ceilHalfBps 32850 = 2 ∧
    ceilHalfBps (32850 + 32850) = 4 ∧
    repurchasedCerts 20 7 0 = 0 ∧
    repurchasedCerts 20 7 4 = 4 ∧
    forfeitedNov1Certs 20 7 0 0 = 13 ∧
    forfeitedNov1Certs 20 7 4 0 = 9 ∧
    (13 - 9) * 12960 = 51840 := by
  decide

/-- Finite Witness 3: Unsaturated cap overestimation, Art. 23(3) lot refund divergence,
    1/3 vs 50% boundary at P=17, R=7, and de minimis skewed-lot flat-mean fallback gap. -/
theorem witness03_unsaturated_and_lot_edge_cases :
    (art9CertsBps 100000 3000000 50 + art9CertsBps 100000 3000000 150 = 120000) ∧
    (2 * art9CertsBps 100000 3000000 100 = 140000) ∧
    (ceilHalfBps 120000 = 6 ∧ ceilHalfBps 140000 = 7) ∧
    (2 * 5400 = 10800 ∧ 2 * 10800 = 21600 ∧ 2 * 16200 = 32400) ∧
    (oneThirdFloorCap 17 = 5 ∧ oneThirdCeilCap 17 = 6 ∧ ceilHalfBps 65700 = 4) ∧
    ((18 * 50 + 2 * 150) * 108 = 129600 ∧ 20 * 100 * 108 = 216000 ∧ 216000 - 129600 = 86400) := by
  decide

#print axioms thm01_certificate_mass_conservation_with_dispute
#print axioms thm02_certificate_mass_conservation_zero_dispute
#print axioms thm03_repurchase_cap_and_excess_bounds
#print axioms thm04_art24_forfeiture_antitone_in_cap
#print axioms thm05_repurchase_monotone_in_cap
#print axioms thm06_art23_one_third_floor_monotone
#print axioms thm07_art23_one_third_division_rounding_gap
#print axioms thm08_art22_half_cap_monotone
#print axioms thm09_semi_saturated_flat_mean_collapse_universal
#print axioms thm10_unsaturated_harmonic_arithmetic_inversion_universal
#print axioms thm11_heterogeneous_lot_pricing_divergence_universal
#print axioms thm12_mixed_sector_deminimis_art9_cap_collapse_universal
#print axioms witness01_probe1a_exact_bps
#print axioms witness02_probe3_exact_bps_and_51840_cents
#print axioms witness03_unsaturated_and_lot_edge_cases

end AltechCbamArt9Art23Coi0Audit20261215
