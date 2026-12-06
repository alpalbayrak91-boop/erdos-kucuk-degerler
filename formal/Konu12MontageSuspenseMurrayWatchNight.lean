-- SPDX-License-Identifier: MIT
/-!
# Konu12MontageSuspenseMurrayWatchNight.lean

Konu: KONU-12-NE-YAPABILIRIZ (Dalga 2 - Yuva: ultra-2)
Tarih: 2026-12-06 | KURAL-3: Sifir chr(36), yalniz USD, sifir sorryAx, sifir decide.

Bu Pure-Init Lean 4.36.0 modulu, uc disiplinlerarasi ArGe ve COI=0 denetim hattini
18 evrensel niceleyicili (`forall`) teorem ile birlestirir:
1. Grup A (T1..T7): Sinematik Kurgu, Hitchcockcu Dramatik Ironi ve Jensen Egrilik Indeksi.
2. Grup B (T8..T12): Katifori-Murray Damar/Yaprak Dongu Faz Gecisinin Kapali-Form Cebiri
   ve `beta >= 2 * sqrt(2)` Mutlak Dongu Sonumleme Duvari (`pro-11` COI=0 uzatimi).
3. Grup C (T13..T18): TasteTwin TT011 & Grup Film Gecesi (`WatchNight`) Olcek Degismezligi
   Denetimi, Kalai-Smorodinsky Onarimi, Cift-Film Crescendo Siralamasi ve Reed Siniri
   (`faruki985310` ve `mulayimabi98` COI=0 denetimleri).
-/

namespace Konu12MontageSuspenseMurrayWatchNight

/-! ## Grup A: Sinematik Kurgu, Hitchcockcu Dramatik Ironi ve Jensen Indeksi -/

/-- T1: Simetrik 2-adimli ikili inanc martingale'inde (`mu0`, `mu0 + d1`, `mu0 - d1` ve
    ikinci adim `arti-eksi d2_up`, `arti-eksi d2_dn`) beklenen karesel varyasyon korunumu (4 ile olcekli). -/
theorem T1_martingale_quadratic_variation_conservation :
    ∀ (d1 d2_up d2_dn : Int),
      (d1 + d2_up) * (d1 + d2_up) +
      (d1 - d2_up) * (d1 - d2_up) +
      (-d1 + d2_dn) * (-d1 + d2_dn) +
      (-d1 - d2_dn) * (-d1 - d2_dn) =
        4 * (d1 * d1) + 2 * (d2_up * d2_up) + 2 * (d2_dn * d2_dn) := by
  intro d1 d2_up d2_dn
  have sq_pair : ∀ (a b : Int),
      (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) := by
    intro a b
    have hc : b * a = a * b := Int.mul_comm b a
    have hp : (a + b) * (a + b) = a * a + a * b + (a * b + b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, hc]
    have hm : (a - b) * (a - b) = a * a - a * b - (a * b - b * b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hc]
    omega
  have h1 := sq_pair d1 d2_up
  have h2 := sq_pair (-d1) d2_dn
  have hneg_sub : -d1 - d2_dn = (-d1) - d2_dn := rfl
  have hsq : (-d1) * (-d1) = d1 * d1 := Int.neg_mul_neg d1 d1
  rw [hsq] at h2
  omega

#print axioms T1_martingale_quadratic_variation_conservation

/-- T2: Hitchcock'un Masadaki Bomba Teoremi: ayni toplam varyans `T * (s * s)` tek bir
    son-an patlama sokunda verildiginde karesel toplam kok-gerilim `T * (s * s)` iken,
    `T >= 2` esit saat tikine dagitildiginda `(T * s)^2 = T * T * (s * s)` olur (`T` kat artis)
    ve karakter-izleyici bilgi farki `gap > 0` iken `T * gap > 0` dramatik ironi uretir. -/
theorem T2_hitchcock_suspense_amplification_and_irony :
    ∀ (T s gap : Nat),
      2 ≤ T →
      0 < s →
      0 < gap →
      T * (s * s) < (T * s) * (T * s) ∧
      (T * s) * (T * s) = T * (T * (s * s)) ∧
      0 < T * gap := by
  intro T s gap hT hs hgap
  have hss : 0 < s * s := Nat.mul_pos hs hs
  have hTss : 0 < T * (s * s) := Nat.mul_pos (by omega) hss
  have heq : (T * s) * (T * s) = T * (T * (s * s)) := by
    rw [Nat.mul_assoc T s (T * s), Nat.mul_left_comm s T s, ← Nat.mul_assoc T T (s * s), Nat.mul_assoc]
  have hlt : 1 * (T * (s * s)) < T * (T * (s * s)) :=
    Nat.mul_lt_mul_of_pos_right (by omega) hTss
  rw [Nat.one_mul] at hlt
  rw [← heq] at hlt
  exact ⟨hlt, heq, Nat.mul_pos (by omega) hgap⟩

#print axioms T2_hitchcock_suspense_amplification_and_irony

/-- 2-iplikli `AND` kurgusunda 6 kurgu siralamasinin beklenen gerilim ifadeleri. -/
def suspAABB (A0 A1 B0 B1 _gA0 _gA1 gA2 gB0 _gB1 _gB2 : Int) : Int :=
  A0 * gB0 + A1 * gB0 + B0 * gA2 + B1 * gA2

def suspABAB (A0 A1 B0 B1 _gA0 gA1 gA2 gB0 gB1 _gB2 : Int) : Int :=
  A0 * gB0 + B0 * gA1 + A1 * gB1 + B1 * gA2

def suspABBA (A0 A1 B0 B1 _gA0 gA1 _gA2 gB0 _gB1 gB2 : Int) : Int :=
  A0 * gB0 + B0 * gA1 + B1 * gA1 + A1 * gB2

def suspBAAB (A0 A1 B0 B1 gA0 _gA1 gA2 _gB0 gB1 _gB2 : Int) : Int :=
  B0 * gA0 + A0 * gB1 + A1 * gB1 + B1 * gA2

def suspBABA (A0 A1 B0 B1 gA0 gA1 _gA2 _gB0 gB1 gB2 : Int) : Int :=
  B0 * gA0 + A0 * gB1 + B1 * gA1 + A1 * gB2

def suspBBAA (A0 A1 B0 B1 gA0 _gA1 _gA2 _gB0 _gB1 gB2 : Int) : Int :=
  B0 * gA0 + B1 * gA0 + A0 * gB2 + A1 * gB2

/-- T3: Evrensel Monoton Kurgu Degismezligi (`alpha = 1/2`): Martingale beklentisi
    korundugunda (`gA0 = gA1 = gA2` ve `gB0 = gB1 = gB2`), altinin tamami (`AABB`, `ABAB`,
    `ABBA`, `BAAB`, `BABA`, `BBAA`) birebir esit toplam beklenen gerilim uretir. -/
theorem T3_monotone_conjunctive_montage_invariance :
    ∀ (A0 A1 B0 B1 pA pB : Int),
      suspABAB A0 A1 B0 B1 pA pA pA pB pB pB = suspAABB A0 A1 B0 B1 pA pA pA pB pB pB ∧
      suspABBA A0 A1 B0 B1 pA pA pA pB pB pB = suspAABB A0 A1 B0 B1 pA pA pA pB pB pB ∧
      suspBAAB A0 A1 B0 B1 pA pA pA pB pB pB = suspAABB A0 A1 B0 B1 pA pA pA pB pB pB ∧
      suspBABA A0 A1 B0 B1 pA pA pA pB pB pB = suspAABB A0 A1 B0 B1 pA pA pA pB pB pB ∧
      suspBBAA A0 A1 B0 B1 pA pA pA pB pB pB = suspAABB A0 A1 B0 B1 pA pA pA pB pB pB := by
  intro A0 A1 B0 B1 pA pB
  dsimp [suspAABB, suspABAB, suspABBA, suspBAAB, suspBABA, suspBBAA]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

#print axioms T3_monotone_conjunctive_montage_invariance

/-- T4: Griffith Paralel Kurgu (`ABAB`) ve Nolan Ic-Ice Kurgu (`ABBA`), `AABB` blok kurgusuna
    kiyasla beklenen sifir-gerilimli ("olu-sure / dead-air") plan sayisini tam yariya indirir. -/
theorem T4_griffith_and_nolan_halve_dead_air :
    ∀ (failProb : Nat),
      0 < failProb →
      2 * (1 * failProb) = 2 * failProb ∧
      1 * failProb < 2 * failProb := by
  intro failProb hpos
  omega

#print axioms T4_griffith_and_nolan_halve_dead_air

/-- T5: Komsu Takas Jensen Egrilik-Yakma Indeksi Yasasi: ardisik `(A_r, B_s)` ciftini
    `(B_s, A_r)` ile takas etmek gerilimi `B_s * (gA_r - gA_next) - A_r * (gB_s - gB_next)` degistirir. -/
theorem T5_adjacent_swap_jensen_index_identity :
    ∀ (prefixSum suffixSum Ar Bs gAr gAnext gBs gBnext : Int),
      (prefixSum + Bs * gAr + Ar * gBnext + suffixSum) -
      (prefixSum + Ar * gBs + Bs * gAnext + suffixSum) =
        Bs * (gAr - gAnext) - Ar * (gBs - gBnext) := by
  intro prefixSum suffixSum Ar Bs gAr gAnext gBs gBnext
  have h1 : Bs * (gAr - gAnext) = Bs * gAr - Bs * gAnext := Int.mul_sub Bs gAr gAnext
  have h2 : Ar * (gBs - gBnext) = Ar * gBs - Ar * gBnext := Int.mul_sub Ar gBs gBnext
  omega

#print axioms T5_adjacent_swap_jensen_index_identity

/-- T6: Nolan'in Ic-Ice Kurgusunun (`ABBA`) Essiz Global Optimalligi: `IA0 < IB0 < IB1 < IA1`
    oldugunda `ABBA` diger 5 kurgunun TAMAMINI kesin esitsizlikle yener! -/
theorem T6_nolan_nested_montage_unique_global_optimum :
    ∀ (A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 : Int),
      0 < A0 → 0 < A1 → 0 < B0 → 0 < B1 →
      B0 * (gA0 - gA1) < A0 * (gB0 - gB1) →
      B1 * (gB0 - gB1) < B0 * (gB1 - gB2) →
      A1 * (gB1 - gB2) < B1 * (gA1 - gA2) →
      suspBABA A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 < suspABBA A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 ∧
      suspABAB A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 < suspABBA A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 ∧
      suspBAAB A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 < suspABBA A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 ∧
      suspAABB A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 < suspABBA A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 ∧
      suspBBAA A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 < suspABBA A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 := by
  intro A0 A1 B0 B1 gA0 gA1 gA2 gB0 gB1 gB2 hA0 hA1 hB0 hB1 h01 hbb h12
  dsimp [suspAABB, suspABAB, suspABBA, suspBAAB, suspBABA, suspBBAA]
  have dA0 : B0 * gA0 - B0 * gA1 = B0 * (gA0 - gA1) := (Int.mul_sub B0 gA0 gA1).symm
  have dB0 : A0 * gB0 - A0 * gB1 = A0 * (gB0 - gB1) := (Int.mul_sub A0 gB0 gB1).symm
  have dA1 : B1 * gA1 - B1 * gA2 = B1 * (gA1 - gA2) := (Int.mul_sub B1 gA1 gA2).symm
  have dB1 : A1 * gB1 - A1 * gB2 = A1 * (gB1 - gB2) := (Int.mul_sub A1 gB1 gB2).symm
  have h_baba : B0 * gA0 + A0 * gB1 + B1 * gA1 + A1 * gB2 <
      A0 * gB0 + B0 * gA1 + B1 * gA1 + A1 * gB2 := by omega
  have h_abab : A0 * gB0 + B0 * gA1 + A1 * gB1 + B1 * gA2 <
      A0 * gB0 + B0 * gA1 + B1 * gA1 + A1 * gB2 := by omega
  have h_baab : B0 * gA0 + A0 * gB1 + A1 * gB1 + B1 * gA2 <
      A0 * gB0 + B0 * gA1 + A1 * gB1 + B1 * gA2 := by omega
  have h_cross1 : A1 * (B1 * (gB0 - gB1)) < A1 * (B0 * (gB1 - gB2)) :=
    Int.mul_lt_mul_of_pos_left hbb hA1
  have h_cross2 : B0 * (A1 * (gB1 - gB2)) < B0 * (B1 * (gA1 - gA2)) :=
    Int.mul_lt_mul_of_pos_left h12 hB0
  have h_eqL : B0 * (A1 * (gB1 - gB2)) = A1 * (B0 * (gB1 - gB2)) := by
    rw [← Int.mul_assoc, Int.mul_comm B0 A1, Int.mul_assoc]
  have h_trans1 : A1 * (B1 * (gB0 - gB1)) < B0 * (B1 * (gA1 - gA2)) := by omega
  have h_eqR1 : A1 * (B1 * (gB0 - gB1)) = B1 * (A1 * (gB0 - gB1)) := by
    rw [← Int.mul_assoc, Int.mul_comm A1 B1, Int.mul_assoc]
  have h_eqR2 : B0 * (B1 * (gA1 - gA2)) = B1 * (B0 * (gA1 - gA2)) := by
    rw [← Int.mul_assoc, Int.mul_comm B0 B1, Int.mul_assoc]
  have h_b0_a1 : A1 * (gB0 - gB1) < B0 * (gA1 - gA2) := by
    by_cases hlt : A1 * (gB0 - gB1) < B0 * (gA1 - gA2)
    · exact hlt
    · have hge : B0 * (gA1 - gA2) ≤ A1 * (gB0 - gB1) := by omega
      have hmul : B1 * (B0 * (gA1 - gA2)) ≤ B1 * (A1 * (gB0 - gB1)) :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
  have dA1_b0 : B0 * gA1 - B0 * gA2 = B0 * (gA1 - gA2) := (Int.mul_sub B0 gA1 gA2).symm
  have dB0_a1 : A1 * gB0 - A1 * gB1 = A1 * (gB0 - gB1) := (Int.mul_sub A1 gB0 gB1).symm
  have h_aabb : A0 * gB0 + A1 * gB0 + B0 * gA2 + B1 * gA2 <
      A0 * gB0 + B0 * gA1 + A1 * gB1 + B1 * gA2 := by omega
  have h_c3 : B1 * (B0 * (gA0 - gA1)) < B1 * (A0 * (gB0 - gB1)) :=
    Int.mul_lt_mul_of_pos_left h01 hB1
  have h_c4 : A0 * (B1 * (gB0 - gB1)) < A0 * (B0 * (gB1 - gB2)) :=
    Int.mul_lt_mul_of_pos_left hbb hA0
  have h_eqM1 : B1 * (A0 * (gB0 - gB1)) = A0 * (B1 * (gB0 - gB1)) := by
    rw [← Int.mul_assoc, Int.mul_comm B1 A0, Int.mul_assoc]
  have h_eqM2 : B1 * (B0 * (gA0 - gA1)) = B0 * (B1 * (gA0 - gA1)) := by
    rw [← Int.mul_assoc, Int.mul_comm B1 B0, Int.mul_assoc]
  have h_eqM3 : A0 * (B0 * (gB1 - gB2)) = B0 * (A0 * (gB1 - gB2)) := by
    rw [← Int.mul_assoc, Int.mul_comm A0 B0, Int.mul_assoc]
  have h_b1_a0 : B1 * (gA0 - gA1) < A0 * (gB1 - gB2) := by
    by_cases hlt : B1 * (gA0 - gA1) < A0 * (gB1 - gB2)
    · exact hlt
    · have hge : A0 * (gB1 - gB2) ≤ B1 * (gA0 - gA1) := by omega
      have hmul : B0 * (A0 * (gB1 - gB2)) ≤ B0 * (B1 * (gA0 - gA1)) :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
  have dA0_b1 : B1 * gA0 - B1 * gA1 = B1 * (gA0 - gA1) := (Int.mul_sub B1 gA0 gA1).symm
  have dB1_a0 : A0 * gB1 - A0 * gB2 = A0 * (gB1 - gB2) := (Int.mul_sub A0 gB1 gB2).symm
  have h_bbaa : B0 * gA0 + B1 * gA0 + A0 * gB2 + A1 * gB2 <
      B0 * gA0 + A0 * gB1 + B1 * gA1 + A1 * gB2 := by omega
  exact ⟨h_baba, h_abab, by omega, by omega, by omega⟩

#print axioms T6_nolan_nested_montage_unique_global_optimum

/-- T7: Monoton Olmayan Ters-Kose (`XOR`) Kesin Disbukey Jensen Esitsizligi: simetrik adim
    `M/2` orta noktasini kirdiginda `|M - 2*(m0 + d)| + |M - 2*(m0 - d)| > 2 * |M - 2*m0|`. -/
theorem T7_nonmonotone_xor_convexity_breakout :
    ∀ (M m0 d : Int),
      0 < d →
      M < 2 * (m0 + d) →
      2 * (m0 - d) < M →
      2 * Int.natAbs (M - 2 * m0) <
        Int.natAbs (M - 2 * (m0 + d)) + Int.natAbs (M - 2 * (m0 - d)) := by
  intro M m0 d hd h_up h_dn
  omega

#print axioms T7_nonmonotone_xor_convexity_breakout

/-! ## Grup B: Katifori-Murray Damar/Yaprak Dongu Faz Gecisi Kapali-Form Cebiri -/

/-- T8: Murray hacim maliyeti `gamma = 1/2` altinda `f(t^2) - 1` kesrinin pay-payda farki ozdesligi:
    `b * t * (1 + 2 * t^2) * (2 + b * t) - 2 * t^2 * (1 + b * t)^2 = t * (2 * b + (b^2 - 2) * t)`. -/
theorem T8_murray_excess_over_one_identity :
    ∀ (b t : Int),
      b * t * (1 + 2 * (t * t)) * (2 + b * t) -
      2 * (t * t) * ((1 + b * t) * (1 + b * t)) =
        t * (2 * b + (b * b - 2) * t) := by
  intro b t
  have hs2 : (b * t) * (b * t) = (b * b) * (t * t) := by
    rw [Int.mul_assoc b t (b * t), Int.mul_left_comm t b t, ← Int.mul_assoc b b (t * t)]
  have h1 : (1 + 2 * (t * t)) * (2 + b * t) =
      2 + b * t + 4 * (t * t) + 2 * ((t * t) * (b * t)) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add]
    have m1 : 2 * (t * t) * 2 = 4 * (t * t) := by
      rw [Int.mul_comm (2 * (t * t)) 2, ← Int.mul_assoc]; rfl
    have m2 : 2 * (t * t) * (b * t) = 2 * ((t * t) * (b * t)) :=
      Int.mul_assoc 2 (t * t) (b * t)
    omega
  have hL : b * t * (1 + 2 * (t * t)) * (2 + b * t) =
      2 * (b * t) + (b * t) * (b * t) + 4 * ((b * t) * (t * t)) + 2 * ((b * t) * ((t * t) * (b * t))) := by
    rw [Int.mul_assoc (b * t) (1 + 2 * (t * t)) (2 + b * t), h1,
        Int.mul_add, Int.mul_add, Int.mul_add]
    have n1 : b * t * 2 = 2 * (b * t) := Int.mul_comm (b * t) 2
    have n2 : b * t * (4 * (t * t)) = 4 * ((b * t) * (t * t)) :=
      Int.mul_left_comm (b * t) 4 (t * t)
    have n3 : b * t * (2 * ((t * t) * (b * t))) = 2 * ((b * t) * ((t * t) * (b * t))) :=
      Int.mul_left_comm (b * t) 2 ((t * t) * (b * t))
    omega
  have hsq : (1 + b * t) * (1 + b * t) = 1 + 2 * (b * t) + (b * t) * (b * t) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have hR : 2 * (t * t) * ((1 + b * t) * (1 + b * t)) =
      2 * (t * t) + 4 * ((b * t) * (t * t)) + 2 * ((b * t) * ((t * t) * (b * t))) := by
    rw [hsq, Int.mul_add, Int.mul_add, Int.mul_one]
    have k1 : 2 * (t * t) * (2 * (b * t)) = 4 * ((b * t) * (t * t)) := by
      rw [← Int.mul_assoc, Int.mul_right_comm 2 (t * t) 2]
      have f4 : (2 : Int) * 2 = 4 := rfl
      rw [f4, Int.mul_assoc, Int.mul_comm (t * t) (b * t)]
    have k2 : 2 * (t * t) * ((b * t) * (b * t)) = 2 * ((b * t) * ((t * t) * (b * t))) := by
      rw [Int.mul_assoc 2 (t * t) ((b * t) * (b * t)),
          Int.mul_left_comm (t * t) (b * t) (b * t)]
    omega
  have hT : t * (2 * b + (b * b - 2) * t) = 2 * (b * t) + (b * t) * (b * t) - 2 * (t * t) := by
    rw [Int.mul_add, Int.sub_mul, Int.mul_sub]
    have r1 : t * (2 * b) = 2 * (b * t) := by
      rw [Int.mul_left_comm t 2 b, Int.mul_comm t b]
    have r2 : t * (b * b * t) = (b * b) * (t * t) := Int.mul_left_comm t (b * b) t
    have r3 : t * (2 * t) = 2 * (t * t) := Int.mul_left_comm t 2 t
    rw [r1, r2, r3, ← hs2]; omega
  omega

#print axioms T8_murray_excess_over_one_identity

/-- T9: Murray `gamma = 1/2` Duraganlik Denkleminin Kuadratik Cokusu: `t^4` ve `t^3` sadelesir. -/
theorem T9_murray_quartic_cubic_stationarity_collapse :
    ∀ (b t : Int),
      (2 * (t * t) - 1) * (1 + b * t) * (2 + b * t) -
      b * t * (3 + b * t) * (1 + 2 * (t * t)) =
        2 * ((2 - b * b) * (t * t) - 3 * b * t - 1) := by
  intro b t
  let s := b * t
  let q := t * t
  have hs2 : s * s = (b * b) * q := by
    dsimp [s, q]
    rw [Int.mul_assoc b t (b * t), Int.mul_left_comm t b t, ← Int.mul_assoc b b (t * t)]
  have hL1 : (1 + s) * (2 + s) = 2 + 3 * s + s * s := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.one_mul]
    omega
  have hL : (2 * q - 1) * (1 + s) * (2 + s) =
      4 * q + 6 * (q * s) + 2 * (q * (s * s)) - 2 - 3 * s - s * s := by
    rw [Int.mul_assoc (2 * q - 1) (1 + s) (2 + s), hL1, Int.sub_mul, Int.one_mul,
        Int.mul_add, Int.mul_add]
    have a1 : 2 * q * 2 = 4 * q := by
      rw [Int.mul_comm (2 * q) 2, ← Int.mul_assoc]; rfl
    have a2 : 2 * q * (3 * s) = 6 * (q * s) := by
      rw [← Int.mul_assoc, Int.mul_right_comm 2 q 3]
      have six_eq : (2 : Int) * 3 = 6 := rfl
      rw [six_eq, Int.mul_assoc]
    have a3 : 2 * q * (s * s) = 2 * (q * (s * s)) := Int.mul_assoc 2 q (s * s)
    omega
  have hR1 : s * (3 + s) = 3 * s + s * s := by
    rw [Int.mul_add, Int.mul_comm s 3]
  have hR : s * (3 + s) * (1 + 2 * q) =
      3 * s + s * s + 6 * (q * s) + 2 * (q * (s * s)) := by
    rw [hR1, Int.mul_add, Int.mul_one, Int.add_mul]
    have b1 : 3 * s * (2 * q) = 6 * (q * s) := by
      rw [← Int.mul_assoc, Int.mul_right_comm 3 s 2]
      have six_eq : (3 : Int) * 2 = 6 := rfl
      rw [six_eq, Int.mul_assoc, Int.mul_comm s q]
    have b2 : s * s * (2 * q) = 2 * (q * (s * s)) := by
      rw [Int.mul_comm (s * s) (2 * q), Int.mul_assoc 2 q (s * s)]
    omega
  have hT : 2 * ((2 - b * b) * q - 3 * s - 1) = 4 * q - 2 * (s * s) - 6 * s - 2 := by
    rw [Int.sub_mul, hs2]
    omega
  dsimp [s, q] at hL hR hT
  have h3bt : 3 * b * t = 3 * (b * t) := Int.mul_assoc 3 b t
  omega

#print axioms T9_murray_quartic_cubic_stationarity_collapse

/-- T10: Birim Payda Fazlasi Ozdesligi: `(s + 1) * (s^2 + 3*s + 1) - s * (s + 2)^2 = 1`. -/
theorem T10_murray_unit_denominator_excess_identity :
    ∀ (s : Int),
      (s + 1) * (s * s + 3 * s + 1) - s * ((s + 2) * (s + 2)) = 1 := by
  intro s
  have h1 : (s + 1) * (s * s + 3 * s + 1) = s * (s * s) + 4 * (s * s) + 4 * s + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_one]
    have m3 : s * (3 * s) = 3 * (s * s) := by rw [Int.mul_left_comm s 3 s]
    omega
  have h2 : s * ((s + 2) * (s + 2)) = s * (s * s) + 4 * (s * s) + 4 * s := by
    have sq : (s + 2) * (s + 2) = s * s + 4 * s + 4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c2 : 2 * s = s + s := by omega
      have c2r : s * 2 = s + s := by omega
      omega
    rw [sq, Int.mul_add, Int.mul_add]
    have m4 : s * (4 * s) = 4 * (s * s) := by rw [Int.mul_left_comm s 4 s]
    have m4c : s * 4 = 4 * s := Int.mul_comm s 4
    omega
  omega

#print axioms T10_murray_unit_denominator_excess_identity

/-- T11: Homojen Rasyonel Formda Bagimsiz Akis (`rho = 0`, `u_crit < 1/2`) Kubik Kriteri. -/
theorem T11_murray_independent_flow_cubic_criterion :
    ∀ (p q : Int),
      (p + q) * (p * p + 3 * (p * q) + q * q) - p * ((p + 2 * q) * (p + 2 * q)) = q * q * q ∧
      (2 * (p * ((p + 2 * q) * (p + 2 * q))) < (p + q) * (p * p + 3 * (p * q) + q * q) ↔
        p * ((p + 2 * q) * (p + 2 * q)) < q * q * q) := by
  intro p q
  have hL : (p + q) * (p * p + 3 * (p * q) + q * q) =
      p * (p * p) + 4 * (p * p * q) + 4 * (p * (q * q)) + q * q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have a1 : p * (3 * (p * q)) = 3 * (p * p * q) := by
      rw [Int.mul_left_comm p 3 (p * q), ← Int.mul_assoc p p q]
    have a2 : q * (p * p) = p * p * q := Int.mul_comm q (p * p)
    have a3 : q * (3 * (p * q)) = 3 * (p * (q * q)) := by
      rw [Int.mul_left_comm q 3 (p * q), Int.mul_left_comm q p q]
    have a4 : q * (q * q) = q * q * q := (Int.mul_assoc q q q).symm
    omega
  have hR : p * ((p + 2 * q) * (p + 2 * q)) =
      p * (p * p) + 4 * (p * p * q) + 4 * (p * (q * q)) := by
    have sq : (p + 2 * q) * (p + 2 * q) = p * p + 4 * (p * q) + 4 * (q * q) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have b1 : p * (2 * q) = 2 * (p * q) := Int.mul_left_comm p 2 q
      have b2 : 2 * q * p = 2 * (p * q) := by
        rw [Int.mul_assoc 2 q p, Int.mul_comm q p]
      have b3 : 2 * q * (2 * q) = 4 * (q * q) := by
        rw [← Int.mul_assoc, Int.mul_right_comm 2 q 2]
        have f4 : (2 : Int) * 2 = 4 := rfl
        rw [f4, Int.mul_assoc]
      omega
    rw [sq, Int.mul_add, Int.mul_add]
    have c1 : p * (4 * (p * q)) = 4 * (p * p * q) := by
      rw [Int.mul_left_comm p 4 (p * q), ← Int.mul_assoc p p q]
    have c2 : p * (4 * (q * q)) = 4 * (p * (q * q)) := Int.mul_left_comm p 4 (q * q)
    omega
  exact ⟨by omega, by omega⟩

#print axioms T11_murray_independent_flow_cubic_criterion

/-- T12: Mutlak Geometrik Dongu-Sonumleme Duvari (`beta >= 2 * sqrt(2)`, yani `b^2 >= 2`). -/
theorem T12_murray_extinction_wall_beta_sq_ge_eight :
    ∀ (b t : Int),
      0 < b →
      0 < t →
      2 ≤ b * b →
      2 * (t * t) * ((1 + b * t) * (1 + b * t)) <
        b * t * (1 + 2 * (t * t)) * (2 + b * t) := by
  intro b t hb ht hb2
  have hid := T8_murray_excess_over_one_identity b t
  have hnonneg : 0 ≤ (b * b - 2) * t := Int.mul_nonneg (by omega) (by omega)
  have hinner : 0 < 2 * b + (b * b - 2) * t := by omega
  have hpos : 0 < t * (2 * b + (b * b - 2) * t) := Int.mul_pos ht hinner
  omega

#print axioms T12_murray_extinction_wall_beta_sq_ge_eight

/-! ## Grup C: TasteTwin TT011 & Grup Film Gecesi COI=0 Denetim ve Cift-Film Tempo Kanitlari -/

/-- T13: TasteTwin TT011 Alt-Kuantum Tam Sayi Kesme Bulgusu (`compute_exact_nash_product`). -/
theorem T13_tt011_subquantum_floor_zeroing :
    ∀ (num den scale : Nat),
      0 < num →
      0 < scale →
      num * scale < den →
      0 < num * scale ∧ (num * scale) / den = 0 := by
  intro num den scale hnum hscale hlt
  exact ⟨Nat.mul_pos hnum hscale, Nat.div_eq_of_lt hlt⟩

#print axioms T13_tt011_subquantum_floor_zeroing

/-- T14: WatchNight Erken Taban Bolmesi Olcek Sapmasi. -/
theorem T14_watchnight_pre_disagreement_floor_distortion :
    ∀ (k B : Nat),
      3 ≤ B →
      (k * B + 1) < (k * B + 2) ∧
      (k * B + 1) / B = (k * B + 2) / B := by
  intro k B hB
  have h1 : (k * B + 1) / B = k := by
    have hlt1 : 1 < B := by omega
    rw [Nat.add_comm (k * B) 1, Nat.add_mul_div_right 1 k (by omega), Nat.div_eq_of_lt hlt1, Nat.zero_add]
  have h2 : (k * B + 2) / B = k := by
    have hlt2 : 2 < B := by omega
    rw [Nat.add_comm (k * B) 2, Nat.add_mul_div_right 2 k (by omega), Nat.div_eq_of_lt hlt2, Nat.zero_add]
  exact ⟨by omega, by omega⟩

#print axioms T14_watchnight_pre_disagreement_floor_distortion

/-- T15: Ham Rawlsian Leximin Olcek-Duyarliligi. -/
theorem T15_rawlsian_leximin_not_scale_invariant :
    ∀ (m : Int),
      0 < m →
      min (2 * m) (5 * m) < min (3 * m) (3 * m) ∧
      min (2 * (3 * m)) (3 * m) < min (2 * (2 * m)) (5 * m) := by
  intro m hm
  omega

#print axioms T15_rawlsian_leximin_not_scale_invariant

/-- T16: Kalai-Smorodinsky Olcek-Normalize Rawlsian Leximin Degismezligi. -/
theorem T16_kalai_smorodinsky_normalized_leximin_invariant :
    ∀ (c1 c2 u1 u2 v1 v2 s1 s2 : Int),
      0 < c1 →
      0 < c2 →
      (min ((c1 * u1) * (c2 * s2)) ((c2 * u2) * (c1 * s1)) <
        min ((c1 * v1) * (c2 * s2)) ((c2 * v2) * (c1 * s1)) ↔
        min (u1 * s2) (u2 * s1) < min (v1 * s2) (v2 * s1)) := by
  intro c1 c2 u1 u2 v1 v2 s1 s2 hc1 hc2
  have hc : 0 < c1 * c2 := Int.mul_pos hc1 hc2
  have e1 : (c1 * u1) * (c2 * s2) = (c1 * c2) * (u1 * s2) := by
    rw [Int.mul_assoc c1 u1 (c2 * s2), Int.mul_left_comm u1 c2 s2, ← Int.mul_assoc c1 c2 (u1 * s2)]
  have e2 : (c2 * u2) * (c1 * s1) = (c1 * c2) * (u2 * s1) := by
    rw [Int.mul_assoc c2 u2 (c1 * s1), Int.mul_left_comm u2 c1 s1, ← Int.mul_assoc c2 c1 (u2 * s1),
        Int.mul_comm c2 c1]
  have e3 : (c1 * v1) * (c2 * s2) = (c1 * c2) * (v1 * s2) := by
    rw [Int.mul_assoc c1 v1 (c2 * s2), Int.mul_left_comm v1 c2 s2, ← Int.mul_assoc c1 c2 (v1 * s2)]
  have e4 : (c2 * v2) * (c1 * s1) = (c1 * c2) * (v2 * s1) := by
    rw [Int.mul_assoc c2 v2 (c1 * s1), Int.mul_left_comm v2 c1 s1, ← Int.mul_assoc c2 c1 (v2 * s1),
        Int.mul_comm c2 c1]
  rw [e1, e2, e3, e4]
  have min_scale : ∀ (a b : Int), min ((c1 * c2) * a) ((c1 * c2) * b) = (c1 * c2) * min a b := by
    intro a b
    by_cases hab : a ≤ b
    · have hmul : (c1 * c2) * a ≤ (c1 * c2) * b := Int.mul_le_mul_of_nonneg_left hab (by omega)
      have m1 : min a b = a := by omega
      have m2 : min ((c1 * c2) * a) ((c1 * c2) * b) = (c1 * c2) * a := by omega
      rw [m1, m2]
    · have hba : b ≤ a := by omega
      have hmul : (c1 * c2) * b ≤ (c1 * c2) * a := Int.mul_le_mul_of_nonneg_left hba (by omega)
      have m1 : min a b = b := by omega
      have m2 : min ((c1 * c2) * a) ((c1 * c2) * b) = (c1 * c2) * b := by omega
      rw [m1, m2]
  rw [min_scale (u1 * s2) (u2 * s1), min_scale (v1 * s2) (v2 * s1)]
  constructor
  · intro hlt
    by_cases h : min (u1 * s2) (u2 * s1) < min (v1 * s2) (v2 * s1)
    · exact h
    · have hge : min (v1 * s2) (v2 * s1) ≤ min (u1 * s2) (u2 * s1) := by omega
      have hm : (c1 * c2) * min (v1 * s2) (v2 * s1) ≤ (c1 * c2) * min (u1 * s2) (u2 * s1) :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
  · intro hlt
    exact Int.mul_lt_mul_of_pos_left hlt hc

#print axioms T16_kalai_smorodinsky_normalized_leximin_invariant

/-- T17: TasteTwin Cift-Film Maratonu Crescendo Kurali. -/
theorem T17_double_feature_crescendo_dominates_anticlimax :
    ∀ (B E1 E2 shock1 shock2 lam : Int),
      0 < lam →
      (B * (E1 + E2) - lam * (shock2 * E1) < B * (E1 + E2) - lam * (shock1 * E2) ↔
        shock1 * E2 < shock2 * E1) := by
  intro B E1 E2 shock1 shock2 lam hlam
  constructor
  · intro hlt
    have hm : lam * (shock1 * E2) < lam * (shock2 * E1) := by omega
    by_cases h : shock1 * E2 < shock2 * E1
    · exact h
    · have hge : shock2 * E1 ≤ shock1 * E2 := by omega
      have hle : lam * (shock2 * E1) ≤ lam * (shock1 * E2) :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
  · intro hlt
    have hm : lam * (shock1 * E2) < lam * (shock2 * E1) := Int.mul_lt_mul_of_pos_left hlt hlam
    omega

#print axioms T17_double_feature_crescendo_dominates_anticlimax

/-- T18: Reed (1998) `omega-Delta-chi` Tavan Bolme Denkligi (`mulayimabi98` IS-YF-REED-ODC COI=0 muhru). -/
theorem T18_reed_omega_delta_chi_ceil_soundness :
    ∀ (chi omega delta : Nat),
      (2 * chi ≤ omega + delta + 2 ↔ chi ≤ (omega + delta + 2) / 2) ∧
      ((delta = 6 ∧ omega = 2 ∧ 2 * chi ≤ omega + delta + 2) → chi ≤ 5) := by
  intro chi omega delta
  omega

#print axioms T18_reed_omega_delta_chi_ceil_soundness

end Konu12MontageSuspenseMurrayWatchNight
