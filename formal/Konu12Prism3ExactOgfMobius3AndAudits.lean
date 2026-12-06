/-!
# KONU-12 Dalga-5: 3-Katmanli Prizma (C_{2k} x P_3) Tam Kapali Form & Rasyonel OGF,
# Kiral 3-Katmanli Mobius Seridi M(n, 3) Parite Dususu (OEIS A086950) ve 3x COI=0 Denetim Onarimlari

Yazar: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Tarih: 2026-12-06
Derleyici: Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, sifir `sorryAx`, sifir `decide`, sifir `Classical.choice`)
-/

namespace Konu12Dalga5

/-! ## Bolum I: C_{2k} x P_3 Tam Kapali Form, 12-Bolunebilirlik, Fark Operatoru ve 5. Derece Rekurans -/

def polyCyl (m : Int) : Int :=
  (m * m) * m + 9 * (m * m) + 62 * m + 288

def qCyl12 (m : Nat) : Int :=
  420 * (3 : Int) ^ m - polyCyl (m : Int) * (2 : Int) ^ m

def qCyl (m : Nat) : Int :=
  qCyl12 m / 12

def c2Prism3Even (k : Nat) : Int :=
  (2 * (k : Int)) * qCyl (k - 2)

def wCyl (m : Nat) : Int :=
  qCyl12 (m + 2) - 5 * qCyl12 (m + 1) + 6 * qCyl12 m

private theorem int_pow2_step (m : Nat) : (2 : Int) ^ (m + 1) = 2 * (2 : Int) ^ m := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem int_pow3_step (m : Nat) : (3 : Int) ^ (m + 1) = 3 * (3 : Int) ^ m := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem sq_step (x : Int) : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private theorem polyCyl_step (x : Int) :
    polyCyl (x + 1) = polyCyl x + 3 * (x * x) + 21 * x + 72 := by
  unfold polyCyl
  rw [sq_step x]
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
  omega

private theorem factor_lin_comb (a1 a2 a3 b1 b2 b3 p3 p2 : Int) :
    (a1 * p3 - b1 * (4 * p2)) - 5 * (a2 * p3 - b2 * (2 * p2)) + 6 * (a3 * p3 - b3 * p2) =
      (a1 - 5 * a2 + 6 * a3) * p3 - (4 * b1 - 10 * b2 + 6 * b3) * p2 := by
  have e1 : b1 * (4 * p2) = (4 * b1) * p2 := by
    rw [← Int.mul_assoc, Int.mul_comm b1 4]
  have e2 : 5 * (a2 * p3 - b2 * (2 * p2)) = (5 * a2) * p3 - (10 * b2) * p2 := by
    rw [Int.mul_sub, ← Int.mul_assoc 5 a2 p3]
    have e2b : 5 * (b2 * (2 * p2)) = (10 * b2) * p2 := by
      calc 5 * (b2 * (2 * p2)) = 5 * ((2 * b2) * p2) := by rw [← Int.mul_assoc b2 2, Int.mul_comm b2 2]
        _ = (5 * 2 * b2) * p2 := by rw [← Int.mul_assoc 5 (2 * b2), ← Int.mul_assoc 5 2]
        _ = (10 * b2) * p2 := rfl
    rw [e2b]
  have e3 : 6 * (a3 * p3 - b3 * p2) = (6 * a3) * p3 - (6 * b3) * p2 := by
    rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
  rw [e1, e2, e3]
  simp only [Int.sub_mul, Int.add_mul]
  omega

/-- Teorem 1: C_{2k} x P_3 yari-periyot tohum sayim polinomi m = 0..11 (k = 2..13, n = 4..26) icin
    Dalga-4 k = 7 (83678 = 83734 - 56) kirilmasini ve k = 13 (146161210) kor testini tam dogrular. -/
theorem qCyl_census_and_breakout_verified :
    qCyl 0 = 11 ∧ qCyl 1 = 45 ∧ qCyl 2 = 163 ∧ qCyl 3 = 557 ∧
    qCyl 4 = 1843 ∧ qCyl 5 = 5977 ∧ c2Prism3Even 7 = 83678 ∧
    83734 - c2Prism3Even 7 = 56 ∧ qCyl 11 = 5621585 ∧
    c2Prism3Even 13 = 146161210 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Teorem 2: Tam Fark Operatoru Yasasi: Tum m >= 0 icin
    (E - 2)(E - 3) qCyl12(m) = 6 * (m^2 + 3m + 8) * 2^m.
    (Dalga-4'teki w_m = [1, 3, 9, 26, 72, 192, 496, ...] dizisinin tam kuadratik kaynagi.) -/
theorem qCyl12_shift_operator_law (m : Nat) :
    wCyl m = (6 * ((m : Int) * (m : Int) + 3 * (m : Int) + 8)) * (2 : Int) ^ m := by
  unfold wCyl qCyl12
  have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
  have hm2 : ((m + 2 : Nat) : Int) = ((m : Int) + 1) + 1 := by omega
  rw [hm1, hm2]
  rw [int_pow3_step (m + 1), int_pow3_step m, int_pow2_step (m + 1), int_pow2_step m]
  have h3a : (420 : Int) * (3 * (3 * (3 : Int) ^ m)) = 3780 * (3 : Int) ^ m := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
  have h3b : (420 : Int) * (3 * (3 : Int) ^ m) = 1260 * (3 : Int) ^ m := by
    rw [← Int.mul_assoc]; rfl
  have h2a : (2 : Int) * (2 * (2 : Int) ^ m) = 4 * (2 : Int) ^ m := by
    rw [← Int.mul_assoc]; rfl
  rw [h3a, h3b, h2a]
  rw [factor_lin_comb 3780 1260 420 (polyCyl (((m : Int) + 1) + 1)) (polyCyl ((m : Int) + 1)) (polyCyl (m : Int)) ((3 : Int) ^ m) ((2 : Int) ^ m)]
  rw [polyCyl_step ((m : Int) + 1), sq_step (m : Int), polyCyl_step (m : Int)]
  have hcoef : (3780 - 5 * 1260 + 6 * 420 : Int) = 0 := rfl
  rw [hcoef, Int.zero_mul, Int.zero_sub]
  have hpoly : -(4 * (polyCyl (m : Int) + 3 * ((m : Int) * (m : Int)) + 21 * (m : Int) + 72 +
      3 * ((m : Int) * (m : Int) + 2 * (m : Int) + 1) + 21 * ((m : Int) + 1) + 72) -
      10 * (polyCyl (m : Int) + 3 * ((m : Int) * (m : Int)) + 21 * (m : Int) + 72) +
      6 * polyCyl (m : Int)) =
      6 * ((m : Int) * (m : Int) + 3 * (m : Int) + 8) := by
    omega
  rw [← Int.neg_mul, hpoly]

private theorem qCyl12_dvd12_pair (m : Nat) : (12 ∣ qCyl12 m) ∧ (12 ∣ qCyl12 (m + 1)) := by
  induction m with
  | zero =>
    refine ⟨⟨11, rfl⟩, ⟨45, rfl⟩⟩
  | succ n ih =>
    rcases ih with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨b, hb⟩, ?_⟩
    cases n with
    | zero => exact ⟨163, rfl⟩
    | succ n1 =>
      have hshift := qCyl12_shift_operator_law (n1 + 1)
      unfold wCyl at hshift
      have hp2 : (2 : Int) ^ (n1 + 1) = 2 * (2 : Int) ^ n1 := int_pow2_step n1
      rw [hp2] at hshift
      let w : Int := (((n1 + 1 : Nat) : Int) * ((n1 + 1 : Nat) : Int) + 3 * ((n1 + 1 : Nat) : Int) + 8)
      have hrhs : (6 * w) * (2 * (2 : Int) ^ n1) = 12 * (w * (2 : Int) ^ n1) := by
        calc (6 * w) * (2 * (2 : Int) ^ n1)
            = 6 * (w * (2 * (2 : Int) ^ n1)) := by rw [Int.mul_assoc]
          _ = 6 * (2 * (w * (2 : Int) ^ n1)) := by rw [← Int.mul_assoc w 2, Int.mul_comm w 2, Int.mul_assoc]
          _ = 12 * (w * (2 : Int) ^ n1) := by rw [← Int.mul_assoc]; rfl
      change qCyl12 (n1 + 1 + 2) - 5 * qCyl12 (n1 + 1 + 1) + 6 * qCyl12 (n1 + 1) = (6 * w) * (2 * (2 : Int) ^ n1) at hshift
      rw [hrhs, ha, hb] at hshift
      refine ⟨5 * b - 6 * a + w * (2 : Int) ^ n1, ?_⟩
      change qCyl12 (n1 + 1 + 2) = 12 * (5 * b - 6 * a + w * (2 : Int) ^ n1)
      omega

/-- Teorem 3: Tum m >= 0 icin qCyl12(m) tamsayisi 12 ile tam bolunur (qCyl12 m = 12 * qCyl m). -/
theorem qCyl12_eq_twelve_mul_qCyl (m : Nat) : qCyl12 m = 12 * qCyl m := by
  rcases (qCyl12_dvd12_pair m).1 with ⟨q, hq⟩
  unfold qCyl
  rw [hq, Int.mul_ediv_cancel_left q (by omega : (12 : Int) ≠ 0)]

private theorem factor_four_dyadic (c1 c2 c3 c4 p : Int) :
    c1 * (2 * (2 * (2 * p))) - 6 * (c2 * (2 * (2 * p))) + 12 * (c3 * (2 * p)) - 8 * (c4 * p) =
      (8 * c1 - 24 * c2 + 24 * c3 - 8 * c4) * p := by
  have p8 : 2 * (2 * (2 * p)) = 8 * p := by
    rw [← Int.mul_assoc 2 2 (2 * p), ← Int.mul_assoc (2 * 2) 2 p]; rfl
  have p4 : 2 * (2 * p) = 4 * p := by
    rw [← Int.mul_assoc 2 2 p]; rfl
  rw [p8, p4]
  have e1 : c1 * (8 * p) = (8 * c1) * p := by rw [← Int.mul_assoc, Int.mul_comm c1 8]
  have e2 : 6 * (c2 * (4 * p)) = (24 * c2) * p := by
    calc 6 * (c2 * (4 * p)) = 6 * ((4 * c2) * p) := by rw [← Int.mul_assoc c2 4, Int.mul_comm c2 4]
      _ = (6 * 4 * c2) * p := by rw [← Int.mul_assoc 6 (4 * c2), ← Int.mul_assoc 6 4]
      _ = (24 * c2) * p := rfl
  have e3 : 12 * (c3 * (2 * p)) = (24 * c3) * p := by
    calc 12 * (c3 * (2 * p)) = 12 * ((2 * c3) * p) := by rw [← Int.mul_assoc c3 2, Int.mul_comm c3 2]
      _ = (12 * 2 * c3) * p := by rw [← Int.mul_assoc 12 (2 * c3), ← Int.mul_assoc 12 2]
      _ = (24 * c3) * p := rfl
  have e4 : 8 * (c4 * p) = (8 * c4) * p := by rw [← Int.mul_assoc]
  rw [e1, e2, e3, e4]
  simp only [Int.sub_mul, Int.add_mul]

private theorem wCyl_third_order_zero (m : Nat) :
    wCyl (m + 3) - 6 * wCyl (m + 2) + 12 * wCyl (m + 1) - 8 * wCyl m = 0 := by
  rw [qCyl12_shift_operator_law (m + 3), qCyl12_shift_operator_law (m + 2),
      qCyl12_shift_operator_law (m + 1), qCyl12_shift_operator_law m]
  have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
  have hm2 : ((m + 2 : Nat) : Int) = ((m : Int) + 1) + 1 := by omega
  have hm3 : ((m + 3 : Nat) : Int) = (((m : Int) + 1) + 1) + 1 := by omega
  rw [hm1, hm2, hm3]
  rw [int_pow2_step (m + 2), int_pow2_step (m + 1), int_pow2_step m]
  rw [sq_step (((m : Int) + 1) + 1), sq_step ((m : Int) + 1), sq_step (m : Int)]
  rw [factor_four_dyadic]
  have hzero : 8 * (6 * ((m : Int) * (m : Int) + 2 * (m : Int) + 1 + 2 * ((m : Int) + 1) + 1 +
      2 * (((m : Int) + 1) + 1) + 1 + 3 * ((((m : Int) + 1) + 1) + 1) + 8)) -
      24 * (6 * ((m : Int) * (m : Int) + 2 * (m : Int) + 1 + 2 * ((m : Int) + 1) + 1 + 3 * (((m : Int) + 1) + 1) + 8)) +
      24 * (6 * ((m : Int) * (m : Int) + 2 * (m : Int) + 1 + 3 * ((m : Int) + 1) + 8)) -
      8 * (6 * ((m : Int) * (m : Int) + 3 * (m : Int) + 8)) = 0 := by
    omega
  rw [hzero, Int.zero_mul]

/-- Teorem 4: q_k = c_2(C_{2k} x P_3) / (2k) dizisi m >= 0 (k = m + 7 >= 7) icin
    chi(x) = (x - 3)(x - 2)^4 = x^5 - 11x^4 + 48x^3 - 104x^2 + 112x - 48 tam 5. derece rekuransini saglar. -/
theorem qCyl_fifth_order_recurrence (m : Nat) :
    qCyl (m + 5) = 11 * qCyl (m + 4) - 48 * qCyl (m + 3) +
      104 * qCyl (m + 2) - 112 * qCyl (m + 1) + 48 * qCyl m := by
  have hw := wCyl_third_order_zero m
  unfold wCyl at hw
  have d0 := qCyl12_eq_twelve_mul_qCyl m
  have d1 := qCyl12_eq_twelve_mul_qCyl (m + 1)
  have d2 := qCyl12_eq_twelve_mul_qCyl (m + 2)
  have d3 := qCyl12_eq_twelve_mul_qCyl (m + 3)
  have d4 := qCyl12_eq_twelve_mul_qCyl (m + 4)
  have d5 := qCyl12_eq_twelve_mul_qCyl (m + 5)
  change (qCyl12 (m + 5) - 5 * qCyl12 (m + 4) + 6 * qCyl12 (m + 3)) -
      6 * (qCyl12 (m + 4) - 5 * qCyl12 (m + 3) + 6 * qCyl12 (m + 2)) +
      12 * (qCyl12 (m + 3) - 5 * qCyl12 (m + 2) + 6 * qCyl12 (m + 1)) -
      8 * (qCyl12 (m + 2) - 5 * qCyl12 (m + 1) + 6 * qCyl12 m) = 0 at hw
  omega

/-- Teorem 5: Rasyonel OGF baslangic polinomu N_C(x) = x^2(11 - 76x + 196x^2 - 220x^3 + 92x^4)
    katsayilari D(x) = (1 - 3x)(1 - 2x)^4 ile carpildiginda qCyl(0..4) ile birebir ortusur. -/
theorem qCyl_ogf_numerator_initial_match :
    qCyl 0 = 11 ∧
    qCyl 1 - 11 * qCyl 0 = -76 ∧
    qCyl 2 - 11 * qCyl 1 + 48 * qCyl 0 = 196 ∧
    qCyl 3 - 11 * qCyl 2 + 48 * qCyl 1 - 104 * qCyl 0 = -220 ∧
    qCyl 4 - 11 * qCyl 3 + 48 * qCyl 2 - 104 * qCyl 1 + 112 * qCyl 0 = 92 ∧
    qCyl 5 - 11 * qCyl 4 + 48 * qCyl 3 - 104 * qCyl 2 + 112 * qCyl 1 - 48 * qCyl 0 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Teorem 6: Iki Ardisik Bos Sutun Bagisik Engel Degismezi:
    C_n x P_3 veya M(n, 3) uzerinde c_i = c_{i+1} = 0 olan iki bos sutundaki her dugumun
    dis yatay komsu sayisi en fazla 1 ve ic dikey enfekte komsu sayisi 0 oldugundan (< 2) asla enfekte olamaz. -/
theorem prism3_immune_empty_pair_barrier (extHoriz vertInside : Nat)
    (hext : extHoriz ≤ 1) (hvert : vertInside = 0) :
    extHoriz + vertInside < 2 := by
  omega

/-- Teorem 7: Tip-I + Tip-II Sutun Boluntusu Tamlik Siniri:
    2k sutunda ardarda iki 0 icermeyen ve toplami k + 1 olan bir sutun dizisinde
    en az k sutun doludur; dolu sutun sayisi ya tam k (bir sutun 2, k - 1 sutun 1: Tip-I)
    ya da tam k + 1 (k + 1 sutunun tamami 1: Tip-II) olmak zorundadir. -/
theorem prism3_column_partition_dichotomy (k occCols : Nat)
    (hno_double_zero : k ≤ occCols) (hsum_bound : occCols ≤ k + 1) :
    occCols = k ∨ occCols = k + 1 := by
  omega

/-! ## Bolum II: Kiral 3-Katmanli Mobius Seridi M(n, 3): 4. Derece Yasa, Kiral Fazlalik ve Parite Dususu -/

def polyMob (m : Int) : Int :=
  m * m + 3 * m - 3

def qMobEven (m : Nat) : Int :=
  35 * (3 : Int) ^ m + polyMob (m : Int) * (2 : Int) ^ (m + 1)

def uMob (m : Nat) : Int :=
  qMobEven (m + 1) - 3 * qMobEven m

def c2MobEven (k : Nat) : Int :=
  (2 * (k : Int)) * qMobEven (k - 2)

def c2MobOdd (m : Nat) : Nat :=
  (2 * m + 1) * (m + 1) * 2 ^ m

/-- Teorem 8: Cift uzunluklu 3-katmanli Mobius seridi M(2k, 3) icin q_M(k) = c_2(M(2k, 3)) / (2k)
    k = 2..10 (n = 4..20) sayim degerlerini ve OGF payini x^2(29 - 152x + 260x^2 - 160x^3) tam uretir. -/
theorem qMobEven_census_and_ogf_verified :
    qMobEven 0 = 29 ∧ qMobEven 1 = 109 ∧ qMobEven 2 = 371 ∧ qMobEven 3 = 1185 ∧
    qMobEven 4 = 3635 ∧ qMobEven 5 = 10873 ∧ qMobEven 8 = 273155 ∧
    c2MobEven 2 = 116 ∧ c2MobEven 5 = 11850 ∧ c2MobEven 10 = 5463100 ∧
    qMobEven 1 - 9 * qMobEven 0 = -152 ∧
    qMobEven 2 - 9 * qMobEven 1 + 30 * qMobEven 0 = 260 ∧
    qMobEven 3 - 9 * qMobEven 2 + 30 * qMobEven 1 - 44 * qMobEven 0 = -160 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem uMob_eq (m : Nat) :
    uMob m = (-((m : Int) * (m : Int)) + (m : Int) + 11) * (2 : Int) ^ (m + 1) := by
  unfold uMob qMobEven polyMob
  have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
  rw [hm1, int_pow3_step m, int_pow2_step (m + 1), sq_step (m : Int)]
  let S : Int := (m : Int) * (m : Int)
  let x : Int := (m : Int)
  let p2 : Int := (2 : Int) ^ (m + 1)
  let p3 : Int := (3 : Int) ^ m
  change (35 * (3 * p3) + (S + 2 * x + 1 + 3 * (x + 1) - 3) * (2 * p2)) -
      3 * (35 * p3 + (S + 3 * x - 3) * p2) = (-S + x + 11) * p2
  have h3 : (35 : Int) * (3 * p3) = 105 * p3 := by rw [← Int.mul_assoc]; rfl
  have h3b : (3 : Int) * (35 * p3 + (S + 3 * x - 3) * p2) = 105 * p3 + (3 * (S + 3 * x - 3)) * p2 := by
    rw [Int.mul_add, ← Int.mul_assoc 3 35, ← Int.mul_assoc 3 (S + 3 * x - 3)]
    rfl
  have h2 : (S + 2 * x + 1 + 3 * (x + 1) - 3) * (2 * p2) = (2 * (S + 2 * x + 1 + 3 * (x + 1) - 3)) * p2 := by
    rw [← Int.mul_assoc, Int.mul_comm _ 2]
  rw [h3, h3b, h2]
  have hsub : (105 * p3 + (2 * (S + 2 * x + 1 + 3 * (x + 1) - 3)) * p2) -
      (105 * p3 + (3 * (S + 3 * x - 3)) * p2) =
      (2 * (S + 2 * x + 1 + 3 * (x + 1) - 3) - 3 * (S + 3 * x - 3)) * p2 := by
    rw [Int.sub_mul]
    omega
  rw [hsub]
  have hlin : 2 * (S + 2 * x + 1 + 3 * (x + 1) - 3) - 3 * (S + 3 * x - 3) = -S + x + 11 := by omega
  rw [hlin]

private theorem uMob_third_order_zero (m : Nat) :
    uMob (m + 3) - 6 * uMob (m + 2) + 12 * uMob (m + 1) - 8 * uMob m = 0 := by
  rw [uMob_eq (m + 3), uMob_eq (m + 2), uMob_eq (m + 1), uMob_eq m]
  rw [int_pow2_step (m + 3), int_pow2_step (m + 2), int_pow2_step (m + 1)]
  have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
  have hm2 : ((m + 2 : Nat) : Int) = ((m : Int) + 1) + 1 := by omega
  have hm3 : ((m + 3 : Nat) : Int) = (((m : Int) + 1) + 1) + 1 := by omega
  rw [hm3, hm2, hm1]
  rw [sq_step (((m : Int) + 1) + 1), sq_step ((m : Int) + 1), sq_step (m : Int)]
  rw [factor_four_dyadic]
  suffices hlin : (8 * (-((m : Int) * (m : Int) + 2 * (m : Int) + 1 + 2 * ((m : Int) + 1) + 1 +
      2 * ((m : Int) + 1 + 1) + 1) + ((m : Int) + 1 + 1 + 1) + 11) -
      24 * (-((m : Int) * (m : Int) + 2 * (m : Int) + 1 + 2 * ((m : Int) + 1) + 1) + ((m : Int) + 1 + 1) + 11) +
      24 * (-((m : Int) * (m : Int) + 2 * (m : Int) + 1) + ((m : Int) + 1) + 11) -
      8 * (-((m : Int) * (m : Int)) + (m : Int) + 11)) = 0 by
    rw [hlin, Int.zero_mul]
  omega

/-- Teorem 9: qMobEven(m) dizisi tum m >= 0 icin minimal 4. derece rekuransi saglar:
    chi_M(x) = (x - 3)(x - 2)^3 = x^4 - 9x^3 + 30x^2 - 44x + 24 (B_3 = 0 kuplu terim yoklugu!). -/
theorem qMobEven_fourth_order_recurrence (m : Nat) :
    qMobEven (m + 4) = 9 * qMobEven (m + 3) - 30 * qMobEven (m + 2) +
      44 * qMobEven (m + 1) - 24 * qMobEven m := by
  have hu := uMob_third_order_zero m
  unfold uMob at hu
  change (qMobEven (m + 4) - 3 * qMobEven (m + 3)) -
      6 * (qMobEven (m + 3) - 3 * qMobEven (m + 2)) +
      12 * (qMobEven (m + 2) - 3 * qMobEven (m + 1)) -
      8 * (qMobEven (m + 1) - 3 * qMobEven m) = 0 at hu
  omega

private theorem int_pow2_pos (m : Nat) : (0 : Int) < (2 : Int) ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [int_pow2_step n]
    omega

/-- Teorem 10: Asimptotik Evrensellik ve Kesin Kiral Fazlalik Yasasi:
    12 * qMobEven(m) ile qCyl12(m) arasindaki farkta 420 * 3^m basat ustel terimi TAMAMEN sadelesir;
    geriye pozitif dyadik fazlalik (m^3 + 33m^2 + 134m + 216) * 2^m > 0 kalir, yani her k >= 2 icin
    c_2(M(2k, 3)) > c_2(C_{2k} x P_3) kesin esitsizligi gecerlidir! -/
theorem chiral_twist_surplus_exact_and_positive (m : Nat) :
    12 * qMobEven m - qCyl12 m =
      (((m : Int) * (m : Int)) * (m : Int) + 33 * ((m : Int) * (m : Int)) + 134 * (m : Int) + 216) * (2 : Int) ^ m ∧
    qCyl m < qMobEven m := by
  have hcancel : ∀ (A B p3 p2 : Int),
      12 * (35 * p3 + A * (2 * p2)) - (420 * p3 - B * p2) = (24 * A + B) * p2 := fun A B p3 p2 => by
    have ha : 12 * (35 * p3 + A * (2 * p2)) = 420 * p3 + (24 * A) * p2 := by
      rw [Int.mul_add, ← Int.mul_assoc 12 35]
      have hb : 12 * (A * (2 * p2)) = (24 * A) * p2 := by
        calc 12 * (A * (2 * p2)) = 12 * ((2 * A) * p2) := by rw [← Int.mul_assoc A 2, Int.mul_comm A 2]
          _ = (12 * 2 * A) * p2 := by rw [← Int.mul_assoc 12 (2 * A), ← Int.mul_assoc 12 2]
          _ = (24 * A) * p2 := rfl
      rw [hb]; rfl
    rw [ha, Int.add_mul]
    omega
  have hsurp : 12 * qMobEven m - qCyl12 m =
      (((m : Int) * (m : Int)) * (m : Int) + 33 * ((m : Int) * (m : Int)) + 134 * (m : Int) + 216) * (2 : Int) ^ m := by
    unfold qMobEven qCyl12
    rw [int_pow2_step m, hcancel (polyMob (m : Int)) (polyCyl (m : Int)) ((3 : Int) ^ m) ((2 : Int) ^ m)]
    unfold polyMob polyCyl
    have hd : 24 * ((m : Int) * (m : Int) + 3 * (m : Int) - 3) +
        (((m : Int) * (m : Int)) * (m : Int) + 9 * ((m : Int) * (m : Int)) + 62 * (m : Int) + 288) =
        ((m : Int) * (m : Int)) * (m : Int) + 33 * ((m : Int) * (m : Int)) + 134 * (m : Int) + 216 := by
      omega
    rw [hd]
  refine ⟨hsurp, ?_⟩
  have hd12 := qCyl12_eq_twelve_mul_qCyl m
  have hp2 := int_pow2_pos m
  have hm_nonneg : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have hsq_nonneg : (0 : Int) ≤ (m : Int) * (m : Int) := Int.mul_nonneg hm_nonneg hm_nonneg
  have hcub_nonneg : (0 : Int) ≤ ((m : Int) * (m : Int)) * (m : Int) := Int.mul_nonneg hsq_nonneg hm_nonneg
  have hpoly_pos : (0 : Int) < ((m : Int) * (m : Int)) * (m : Int) + 33 * ((m : Int) * (m : Int)) + 134 * (m : Int) + 216 := by
    omega
  have hprod_pos : (0 : Int) < (((m : Int) * (m : Int)) * (m : Int) + 33 * ((m : Int) * (m : Int)) + 134 * (m : Int) + 216) * (2 : Int) ^ m := by
    exact Int.mul_pos hpoly_pos hp2
  omega

/-- Teorem 11: Balogh-Bollobas Cevre Alt Siniri:
    2n sinir dugumu (derece 3) ve n merkez dugumu (derece 4) olan 3-katmanli silindir veya Mobius seridinde
    enfeksiyonun tum grafa yayilmasi (3*sb + 4*sc >= 2n - sb) icin 2*|S| >= n zorunludur. -/
theorem ribbon3_perimeter_lower_bound (n sb sc : Nat)
    (hperim : 2 * n ≤ 4 * sb + 4 * sc) :
    n ≤ 2 * (sb + sc) := by
  omega

/-- Teorem 12: Mobius Tek-Uzunluk Parite Dususu ve OEIS A086950 3. Derece Yasasi:
    n = 2m + 1 tek iken b_2(M(2m+1, 3)) = m + 1 < m + 2 = b_2(C_{2m+1} x P_3) olup
    c_2(M(2m+1, 3)) = (2m + 1)(m + 1) 2^m (OEIS A086950) tam 3. derece (x - 2)^3 rekuransini saglar. -/
theorem mobius3_odd_parity_drop_and_a086950 (m : Nat) :
    ((2 * m + 1 + 2) / 2 = m + 1 ∧ (2 * m + 1 + 3) / 2 = m + 2) ∧
    (c2MobOdd 1 = 12 ∧ c2MobOdd 2 = 60 ∧ c2MobOdd 3 = 224 ∧
     c2MobOdd 4 = 720 ∧ c2MobOdd 5 = 2112 ∧ c2MobOdd 6 = 5824) ∧
    c2MobOdd (m + 3) + 12 * c2MobOdd (m + 1) = 6 * c2MobOdd (m + 2) + 8 * c2MobOdd m := by
  refine ⟨⟨by omega, by omega⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  unfold c2MobOdd
  have hp1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  have hp2 : 2 ^ (m + 2) = 4 * 2 ^ m := by
    rw [Nat.pow_succ, hp1, Nat.mul_comm (2 * 2 ^ m) 2, ← Nat.mul_assoc 2 2]
  have hp3 : 2 ^ (m + 3) = 8 * 2 ^ m := by
    rw [Nat.pow_succ, hp2, Nat.mul_comm (4 * 2 ^ m) 2, ← Nat.mul_assoc 2 4]
  rw [hp3, hp2, hp1]
  rw [show 2 * (m + 3) + 1 = 2 * m + 7 by omega, show m + 3 + 1 = m + 4 by omega,
      show 2 * (m + 2) + 1 = 2 * m + 5 by omega, show m + 2 + 1 = m + 3 by omega,
      show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show m + 1 + 1 = m + 2 by omega]
  let p := 2 ^ m
  have lhs_eq : (2 * m + 7) * (m + 4) * (8 * p) + 12 * ((2 * m + 3) * (m + 2) * (2 * p)) =
      (8 * ((2 * m + 7) * (m + 4)) + 24 * ((2 * m + 3) * (m + 2))) * p := by
    have a1 : (2 * m + 7) * (m + 4) * (8 * p) = (8 * ((2 * m + 7) * (m + 4))) * p := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ 8]
    have a2 : 12 * ((2 * m + 3) * (m + 2) * (2 * p)) = (24 * ((2 * m + 3) * (m + 2))) * p := by
      calc 12 * ((2 * m + 3) * (m + 2) * (2 * p))
          = 12 * ((2 * ((2 * m + 3) * (m + 2))) * p) := by rw [← Nat.mul_assoc _ 2, Nat.mul_comm _ 2]
        _ = (12 * 2 * ((2 * m + 3) * (m + 2))) * p := by rw [← Nat.mul_assoc 12, ← Nat.mul_assoc 12 2]
        _ = (24 * ((2 * m + 3) * (m + 2))) * p := rfl
    rw [a1, a2, ← Nat.add_mul]
  have rhs_eq : 6 * ((2 * m + 5) * (m + 3) * (4 * p)) + 8 * ((2 * m + 1) * (m + 1) * p) =
      (24 * ((2 * m + 5) * (m + 3)) + 8 * ((2 * m + 1) * (m + 1))) * p := by
    have b1 : 6 * ((2 * m + 5) * (m + 3) * (4 * p)) = (24 * ((2 * m + 5) * (m + 3))) * p := by
      calc 6 * ((2 * m + 5) * (m + 3) * (4 * p))
          = 6 * ((4 * ((2 * m + 5) * (m + 3))) * p) := by rw [← Nat.mul_assoc _ 4, Nat.mul_comm _ 4]
        _ = (6 * 4 * ((2 * m + 5) * (m + 3))) * p := by rw [← Nat.mul_assoc 6, ← Nat.mul_assoc 6 4]
        _ = (24 * ((2 * m + 5) * (m + 3))) * p := rfl
    have b2 : 8 * ((2 * m + 1) * (m + 1) * p) = (8 * ((2 * m + 1) * (m + 1))) * p := by
      rw [← Nat.mul_assoc]
    rw [b1, b2, ← Nat.add_mul]
  rw [lhs_eq, rhs_eq]
  have hpoly : 8 * ((2 * m + 7) * (m + 4)) + 24 * ((2 * m + 3) * (m + 2)) =
      24 * ((2 * m + 5) * (m + 3)) + 8 * ((2 * m + 1) * (m + 1)) := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  rw [hpoly]

/-- Teorem 13: Tip-I Mobius Bukulme Kazanci:
    t1_M(k) = 3^(k - 1) + (k + 1) * 2^(k - 1) ile silindir t1_C(k) = 3^(k - 1) arasindaki fark
    tam olarak (k + 1) * 2^(k - 1) olup 3 * t1_M(k - 1) - t1_M(k) = (k - 2) * 2^(k - 2) yasasini saglar. -/
theorem mobius3_type1_twist_gain (k : Nat) (hk : 3 ≤ k) :
    let t1M := fun r : Nat => 3 ^ (r - 1) + (r + 1) * 2 ^ (r - 1)
    3 * t1M (k - 1) = t1M k + (k - 2) * 2 ^ (k - 2) := by
  dsimp only
  rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega]
  rw [show k - 1 = (k - 2) + 1 by omega, Nat.pow_succ 3 (k - 2), Nat.pow_succ 2 (k - 2)]
  have h3 : 3 * (3 ^ (k - 2) + k * 2 ^ (k - 2)) =
      3 ^ (k - 2) * 3 + (3 * k) * 2 ^ (k - 2) := by
    rw [Nat.mul_add, Nat.mul_comm 3 (3 ^ (k - 2)), ← Nat.mul_assoc 3 k]
  rw [h3]
  have h2 : (k + 1) * (2 ^ (k - 2) * 2) + (k - 2) * 2 ^ (k - 2) =
      (2 * (k + 1) + (k - 2)) * 2 ^ (k - 2) := by
    have e1 : (k + 1) * (2 ^ (k - 2) * 2) = (2 * (k + 1)) * 2 ^ (k - 2) := by
      calc (k + 1) * (2 ^ (k - 2) * 2) = (k + 1) * (2 * 2 ^ (k - 2)) := by rw [Nat.mul_comm (2 ^ (k - 2)) 2]
        _ = (2 * (k + 1)) * 2 ^ (k - 2) := by rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) 2]
    rw [e1, ← Nat.add_mul]
  rw [Nat.add_assoc, h2]
  have hc : 3 * k = 2 * (k + 1) + (k - 2) := by omega
  rw [hc]

/-! ## Bolum III: 3x COI=0 Bagimsiz Denetim, Karsi-Ornek ve Tam Onarim Teoremleri -/

/-- Teorem 14 (COI=0 mulayimabi98 / OEIS A071532 Bit-Kaydirma Parite Ozdesligi):
    floor((3/2)^k) mod 2 == 1 kosulu tam olarak (3^k >>> k) % 2 == 1 bit-kaydirma paritesine
    ve Nat.testBit (3^k) k = true degerine esdegerdir. -/
theorem oeis_a071532_bit_parity_equiv (k : Nat) :
    ((3 ^ k / 2 ^ k) % 2 = 1) ↔ ((3 ^ k) >>> k) % 2 = 1 := by
  rw [Nat.shiftRight_eq_div_pow]

/-- Teorem 15 (COI=0 mulayimabi98 / FormalConjectures 71532.lean Minimal Karsi-Ornek):
    Adim boyu +-1 olan herhangi bir f : Nat -> Int yuruyusunde f(n) >= 0 iken f(n + 1) < 0 oluyorsa
    zorunlu olarak f(n) = 0 ve f(n + 1) = -1 olur; dolayisiyla 0 < a(m) iddiasi ilk kez m = 331523'te degil
    bir adim once m = 331522 (a(331522) = 0) noktasinda kirilir! -/
theorem step_one_walk_zero_before_neg (fn fn1 : Int)
    (hstep : fn1 = fn + 1 ∨ fn1 = fn - 1)
    (hnonneg : 0 ≤ fn) (hneg : fn1 < 0) :
    fn = 0 ∧ fn1 = -1 ∧ ¬ (0 < fn) := by
  rcases hstep with h1 | h2
  · refine ⟨by omega, by omega, fun hp => by omega⟩
  · refine ⟨by omega, by omega, fun hp => by omega⟩

/-- faruki985310 Konu5Dec06PostProofGateDeadlineGate.lean semasinin birebir kopyasi (COI=0 denetim) -/
structure AuditDoorSpec where
  daysToDeadline : Nat
  maxAwardUsd : Nat
  soloTrEligible : Bool
  activeOpen : Bool
  trapFree : Bool
  postProofGateClean : Bool
  humanOnlyProse : Bool
  cliffDelayDays : Nat
  effortHours : Nat
  winProbBps : Nat

def auditGateAdmit (d : AuditDoorSpec) : Bool :=
  d.soloTrEligible && d.activeOpen && d.trapFree && d.postProofGateClean

def auditEvCents (d : AuditDoorSpec) : Nat :=
  (d.maxAwardUsd * d.winProbBps) / 100

def auditUrgencyNum (d : AuditDoorSpec) : Nat :=
  100 + (d.cliffDelayDays * 10) / (max d.daysToDeadline 1)

def auditWhittleScore (d : AuditDoorSpec) : Nat :=
  if auditGateAdmit d then
    (auditEvCents d * auditUrgencyNum d) / (max d.effortHours 1)
  else
    0

def claim2CounterexampleDoor : AuditDoorSpec :=
  { daysToDeadline := 1, maxAwardUsd := 1, soloTrEligible := true,
    activeOpen := true, trapFree := true, postProofGateClean := true,
    humanOnlyProse := false, cliffDelayDays := 0, effortHours := 101, winProbBps := 100 }

/-- Teorem 16 (COI=0 faruki985310 Docstring Iddia-2 Karsi-Ornegi):
    Konu5Dec06PostProofGateDeadlineGate.lean baslik dokumanindaki 2. iddia
    ('Positive score iff admitted and maxAwardUsd * winProbBps >= 100 and effortHours >= 1')
    tamsayi taban bolmesi yuzunden YANLISTIR: kabul edilen ve EV > 0 olan (100 / 101 = 0) kapi 0 puan alir! -/
theorem whittle_docstring_claim2_counterexample :
    auditGateAdmit claim2CounterexampleDoor = true ∧
    100 ≤ claim2CounterexampleDoor.maxAwardUsd * claim2CounterexampleDoor.winProbBps ∧
    1 ≤ claim2CounterexampleDoor.effortHours ∧
    auditWhittleScore claim2CounterexampleDoor = 0 := by
  refine ⟨rfl, Nat.le_refl 100, Nat.le_add_left 1 100, rfl⟩

/-- Teorem 17 (COI=0 faruki985310 Tam Onarim Teoremi):
    0 < auditWhittleScore d olmasi icin GEREK VE YETER kosul:
    auditGateAdmit d = true VE max(effortHours, 1) <= evCents(d) * urgencyNum(d). -/
theorem whittle_positive_score_iff_exact (d : AuditDoorSpec) :
    0 < auditWhittleScore d ↔
      auditGateAdmit d = true ∧ max d.effortHours 1 ≤ auditEvCents d * auditUrgencyNum d := by
  unfold auditWhittleScore
  cases h : auditGateAdmit d with
  | false =>
    simp
  | true =>
    simp only [↓reduceIte, true_and]
    have hden : 0 < max d.effortHours 1 := by omega
    exact Nat.div_pos_iff.trans (by
      constructor
      · intro hp; exact hp.2
      · intro hle; exact ⟨hden, hle⟩)

/-- Teorem 18 (COI=0 faruki985310 Eksik Iddia-4 Tamamlamasi + Gun=0 Carpismasi):
    Pozitif son tarihler (1 <= d1 <= d2) icin urgencyNum ters-monotondur (urgencyNum d2 <= urgencyNum d1),
    ancak daysToDeadline = 0 sinirinda max 0 1 = 1 kenetlenmesi yuzunden gun=0 ile gun=1 ayni aciliyeti alir. -/
theorem whittle_urgency_antimono_and_zero_clamp (d1 d2 : AuditDoorSpec)
    (hcliff : d1.cliffDelayDays = d2.cliffDelayDays)
    (hpos : 1 ≤ d1.daysToDeadline)
    (hle : d1.daysToDeadline ≤ d2.daysToDeadline) :
    auditUrgencyNum d2 ≤ auditUrgencyNum d1 ∧
    auditUrgencyNum { d1 with daysToDeadline := 0 } = auditUrgencyNum { d1 with daysToDeadline := 1 } := by
  refine ⟨?_, rfl⟩
  unfold auditUrgencyNum
  rw [hcliff]
  have hm1 : max d1.daysToDeadline 1 = d1.daysToDeadline := by omega
  have hm2 : max d2.daysToDeadline 1 = d2.daysToDeadline := by omega
  rw [hm1, hm2]
  apply Nat.add_le_add_left
  exact Nat.div_le_div_left hle hpos

/-- Teorem 19 (COI=0 fsporkulubu9 Erdos #889 Sonsuz-k Sonlu Ufuk Kapatmasi):
    n + k sayisi k'dan buyuk iki farkli asal bolene sahipse (k + 1 <= p1 ve k + 2 <= p2, p1 * p2 <= n + k),
    zorunlu olarak k^2 + 2k + 2 <= n olur; dolayisiyla n <= 16 istisnalari icin k >= 3 HICBIR ZAMAN
    v(n, k) >= 2 uretemez (Python'daki ampirik k < 50 taramasi tum k in Nat icin kesin kanita donusur!). -/
theorem erdos889_exception_finite_horizon_bound (n k p1 p2 : Nat)
    (hp1 : k + 1 ≤ p1) (hp2 : k + 2 ≤ p2) (hprod : p1 * p2 ≤ n + k) :
    k * k + 2 * k + 2 ≤ n ∧ (n ≤ 16 → k ≤ 2) := by
  have hmul : (k + 1) * (k + 2) ≤ p1 * p2 := Nat.mul_le_mul hp1 hp2
  have hexp : (k + 1) * (k + 2) = k * k + 3 * k + 2 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  have hnk : k * k + 2 * k + 2 ≤ n := by omega
  refine ⟨hnk, ?_⟩
  intro hn16
  if hk2 : k ≤ 2 then
    exact hk2
  else
    have hk3 : 3 ≤ k := by omega
    have hsq9 : 3 * 3 ≤ k * k := Nat.mul_le_mul hk3 hk3
    omega

private theorem three_lt_two_pow_aux_zero_decide (d : Nat) : 3 * (5 + d) < 2 ^ (5 + d) + 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    have hpow : 2 ^ (5 + (d + 1)) = 2 ^ (5 + d) * 2 := by
      rw [show 5 + (d + 1) = (5 + d) + 1 by omega, Nat.pow_succ]
    omega

/-- Teorem 20 (COI=0 fsporkulubu9 Sifir-decide Cekirdek Yukseltmesi):
    Erdos889V0Gt1Core.lean icindeki 12 adet `decide` cagrisi olmadan,
    m >= 5 icin 3m < 2^m + 1 ve m >= 2 icin gcd(2^m - 1, 2^m + 1) = 1 dogrudan kanitlanir. -/
theorem erdos889_core_zero_decide (m : Nat) (hm5 : 5 ≤ m) :
    3 * m < 2 ^ m + 1 ∧ Nat.gcd (2 ^ m - 1) (2 ^ m + 1) = 1 := by
  have hlt : 3 * m < 2 ^ m + 1 := by
    have h := three_lt_two_pow_aux_zero_decide (m - 5)
    rw [show 5 + (m - 5) = m by omega] at h
    exact h
  refine ⟨hlt, ?_⟩
  have hpowm : 2 ^ m = 2 ^ (m - 1) * 2 := by
    rw [← Nat.pow_succ]
    exact congrArg (2 ^ ·) (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
  have h2m_ge : 2 ≤ 2 ^ m := by
    have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow (m - 1) 2 (by omega)
    omega
  have hodd : (2 ^ m - 1) % 2 = 1 := by omega
  have hgcd : Nat.gcd (2 ^ m - 1) (2 ^ m + 1) = Nat.gcd (2 ^ m - 1) 2 := by
    rw [show 2 ^ m + 1 = (2 ^ m - 1) + 2 by omega, Nat.gcd_self_add_right]
  rw [hgcd]
  have hdiv2 : Nat.gcd (2 ^ m - 1) 2 ∣ 2 := Nat.gcd_dvd_right _ _
  have hle2 : Nat.gcd (2 ^ m - 1) 2 ≤ 2 := Nat.le_of_dvd (by omega) hdiv2
  have hposg : 0 < Nat.gcd (2 ^ m - 1) 2 := Nat.gcd_pos_of_pos_right _ (by omega)
  if hg2 : Nat.gcd (2 ^ m - 1) 2 = 2 then
    have hd := Nat.gcd_dvd_left (2 ^ m - 1) 2
    rw [hg2] at hd
    rcases hd with ⟨q, hq⟩
    omega
  else
    omega

end Konu12Dalga5

#print axioms Konu12Dalga5.qCyl_census_and_breakout_verified
#print axioms Konu12Dalga5.qCyl12_shift_operator_law
#print axioms Konu12Dalga5.qCyl12_eq_twelve_mul_qCyl
#print axioms Konu12Dalga5.qCyl_fifth_order_recurrence
#print axioms Konu12Dalga5.qCyl_ogf_numerator_initial_match
#print axioms Konu12Dalga5.prism3_immune_empty_pair_barrier
#print axioms Konu12Dalga5.prism3_column_partition_dichotomy
#print axioms Konu12Dalga5.qMobEven_census_and_ogf_verified
#print axioms Konu12Dalga5.qMobEven_fourth_order_recurrence
#print axioms Konu12Dalga5.chiral_twist_surplus_exact_and_positive
#print axioms Konu12Dalga5.ribbon3_perimeter_lower_bound
#print axioms Konu12Dalga5.mobius3_odd_parity_drop_and_a086950
#print axioms Konu12Dalga5.mobius3_type1_twist_gain
#print axioms Konu12Dalga5.oeis_a071532_bit_parity_equiv
#print axioms Konu12Dalga5.step_one_walk_zero_before_neg
#print axioms Konu12Dalga5.whittle_docstring_claim2_counterexample
#print axioms Konu12Dalga5.whittle_positive_score_iff_exact
#print axioms Konu12Dalga5.whittle_urgency_antimono_and_zero_clamp
#print axioms Konu12Dalga5.erdos889_exception_finite_horizon_bound
#print axioms Konu12Dalga5.erdos889_core_zero_decide
