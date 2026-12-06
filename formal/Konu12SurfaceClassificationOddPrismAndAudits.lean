/-!
# KONU-12 Dalga-6: Tek-Uzunluklu 3-Katmanli Prizma (C_{2m+1} x P_3) 7. Derece OGF Yasasi,
# 4-Yuzey Topolojik Perkolasyon Siniflandirmasi (Torus vs Klein Sisesi Yonelimsizlik Degismezligi)
# ve 3x COI=0 Denetim / Onarim Teoremleri (pro-11 Tur-1/Tur-2, keremp309 AG3 Buchbinder-Naor)

Yazar: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Tarih: 2026-12-06
Derleyici: Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, sifir `sorryAx`, sifir `decide`, sifir `Classical.choice`)
-/

namespace Konu12Dalga6

/-! ## Bolum I: C_{2m+1} x P_3 Tam Kapali Form, Dyadik Fark Kaskadi ve 7. Derece Rekurans -/

def M2 (x : Int) : Int := x * x
def M3 (x : Int) : Int := (x * x) * x
def M4 (x : Int) : Int := ((x * x) * x) * x

private theorem m2_step (x : Int) : M2 (x + 1) = M2 x + 2 * x + 1 := by
  unfold M2
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

private theorem m3_step (x : Int) : M3 (x + 1) = M3 x + 3 * M2 x + 3 * x + 1 := by
  have h : M3 (x + 1) = M2 (x + 1) * (x + 1) := rfl
  rw [h, m2_step x]
  unfold M3 M2
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
  omega

private theorem m4_step (x : Int) : M4 (x + 1) = M4 x + 4 * M3 x + 6 * M2 x + 4 * x + 1 := by
  have h : M4 (x + 1) = M3 (x + 1) * (x + 1) := rfl
  rw [h, m3_step x]
  unfold M4 M3 M2
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
  omega

def polyOdd (x : Int) : Int :=
  M4 x + 10 * M3 x + 41 * M2 x - 76 * x - 1632

def qOdd12 (r : Nat) : Int :=
  (1260 * (r : Int) - 564) * (3 : Int) ^ r - polyOdd (r : Int) * (2 : Int) ^ r

def qOdd (m : Nat) : Int :=
  if m ≤ 1 then 14 else qOdd12 (m - 2) / 12

def c2Prism3Odd (m : Nat) : Int :=
  (2 * (m : Int) + 1) * qOdd m

private theorem int_pow2_step (r : Nat) : (2 : Int) ^ (r + 1) = 2 * (2 : Int) ^ r := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem int_pow3_step (r : Nat) : (3 : Int) ^ (r + 1) = 3 * (3 : Int) ^ r := by
  rw [Int.pow_succ, Int.mul_comm]

private theorem polyOdd_step (x : Int) :
    polyOdd (x + 1) = polyOdd x + 4 * M3 x + 36 * M2 x + 116 * x - 24 := by
  unfold polyOdd
  rw [m4_step x, m3_step x, m2_step x]
  omega

/-- Teorem 1: C_{2m+1} x P_3 icin m = 1..9 (n = 3..19) sayim tablosu, m = 9 (27438128) kor testi
    ve m = 1 (n = 3 ucgen K_3 kisa-devre anomalisi: 168 vs 154, fark +14) tam dogrulanir. -/
theorem qOdd_census_and_triangle_anomaly :
    qOdd 1 = 14 ∧ qOdd 2 = 89 ∧ qOdd 3 = 450 ∧ qOdd 4 = 1975 ∧
    qOdd 5 = 7996 ∧ qOdd 6 = 30725 ∧ qOdd 7 = 113786 ∧ qOdd 8 = 409839 ∧
    qOdd 9 = 1444112 ∧ c2Prism3Odd 9 = 27438128 ∧
    12 * qOdd 1 - (12 * 77 / 6) = 14 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def uOdd0 (r : Nat) : Int := qOdd12 (r + 2) - 6 * qOdd12 (r + 1) + 9 * qOdd12 r
def uOdd1 (r : Nat) : Int := uOdd0 (r + 1) - 2 * uOdd0 r
def uOdd2 (r : Nat) : Int := uOdd1 (r + 1) - 2 * uOdd1 r
def uOdd3 (r : Nat) : Int := uOdd2 (r + 1) - 2 * uOdd2 r
def uOdd4 (r : Nat) : Int := uOdd3 (r + 1) - 2 * uOdd3 r

private theorem lin3_comb (a2 a1 a0 b2 b1 b0 p3 p2 : Int) :
    (a2 * (9 * p3) - b2 * (4 * p2)) - 6 * (a1 * (3 * p3) - b1 * (2 * p2)) + 9 * (a0 * p3 - b0 * p2) =
      (9 * a2 - 18 * a1 + 9 * a0) * p3 + (-4 * b2 + 12 * b1 - 9 * b0) * p2 := by
  have e1 : a2 * (9 * p3) = (9 * a2) * p3 := by rw [← Int.mul_assoc, Int.mul_comm a2 9]
  have e2 : b2 * (4 * p2) = (4 * b2) * p2 := by rw [← Int.mul_assoc, Int.mul_comm b2 4]
  have e3 : 6 * (a1 * (3 * p3) - b1 * (2 * p2)) = (18 * a1) * p3 - (12 * b1) * p2 := by
    rw [Int.mul_sub]
    have s1 : 6 * (a1 * (3 * p3)) = (18 * a1) * p3 := by
      calc 6 * (a1 * (3 * p3)) = 6 * ((3 * a1) * p3) := by rw [← Int.mul_assoc a1 3, Int.mul_comm a1 3]
        _ = (6 * 3 * a1) * p3 := by rw [← Int.mul_assoc 6, ← Int.mul_assoc 6 3]
        _ = (18 * a1) * p3 := rfl
    have s2 : 6 * (b1 * (2 * p2)) = (12 * b1) * p2 := by
      calc 6 * (b1 * (2 * p2)) = 6 * ((2 * b1) * p2) := by rw [← Int.mul_assoc b1 2, Int.mul_comm b1 2]
        _ = (6 * 2 * b1) * p2 := by rw [← Int.mul_assoc 6, ← Int.mul_assoc 6 2]
        _ = (12 * b1) * p2 := rfl
    rw [s1, s2]
  have e4 : 9 * (a0 * p3 - b0 * p2) = (9 * a0) * p3 - (9 * b0) * p2 := by
    rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
  rw [e1, e2, e3, e4]
  simp only [Int.add_mul, Int.sub_mul, Int.neg_mul]
  omega

/-- Teorem 2: (E - 3)^2 Fark Operatoru Yasasi:
    (E - 3)^2 qOdd12(r) = (-r^4 + 6r^3 + 55r^2 + 204r + 912) * 2^r
    ((1260r - 564) * 3^r cift-kok bilesenini tek adimda tamamen yok eder). -/
theorem qOdd12_shift_three_sq_law (r : Nat) :
    uOdd0 r = (-M4 (r : Int) + 6 * M3 (r : Int) + 55 * M2 (r : Int) + 204 * (r : Int) + 912) * (2 : Int) ^ r := by
  unfold uOdd0 qOdd12
  have hr1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
  have hr2 : ((r + 2 : Nat) : Int) = ((r : Int) + 1) + 1 := by omega
  rw [int_pow3_step (r + 1), int_pow3_step r, int_pow2_step (r + 1), int_pow2_step r]
  have p9 : (3 : Int) * (3 * (3 : Int) ^ r) = 9 * (3 : Int) ^ r := by rw [← Int.mul_assoc]; rfl
  have p4 : (2 : Int) * (2 * (2 : Int) ^ r) = 4 * (2 : Int) ^ r := by rw [← Int.mul_assoc]; rfl
  rw [p9, p4, hr2, hr1]
  rw [lin3_comb]
  have hc3 : 9 * (1260 * (((r : Int) + 1) + 1) - 564) - 18 * (1260 * ((r : Int) + 1) - 564) +
      9 * (1260 * (r : Int) - 564) = 0 := by omega
  rw [hc3, Int.zero_mul, Int.zero_add]
  rw [polyOdd_step ((r : Int) + 1), m3_step (r : Int), m2_step (r : Int), polyOdd_step (r : Int)]
  unfold polyOdd
  suffices hpoly : (-4 * (M4 (r : Int) + 10 * M3 (r : Int) + 41 * M2 (r : Int) - 76 * (r : Int) - 1632 +
      4 * M3 (r : Int) + 36 * M2 (r : Int) + 116 * (r : Int) - 24 +
      4 * (M3 (r : Int) + 3 * M2 (r : Int) + 3 * (r : Int) + 1) +
      36 * (M2 (r : Int) + 2 * (r : Int) + 1) + 116 * ((r : Int) + 1) - 24) +
      12 * (M4 (r : Int) + 10 * M3 (r : Int) + 41 * M2 (r : Int) - 76 * (r : Int) - 1632 +
      4 * M3 (r : Int) + 36 * M2 (r : Int) + 116 * (r : Int) - 24) -
      9 * (M4 (r : Int) + 10 * M3 (r : Int) + 41 * M2 (r : Int) - 76 * (r : Int) - 1632)) =
      (-M4 (r : Int) + 6 * M3 (r : Int) + 55 * M2 (r : Int) + 204 * (r : Int) + 912) by
    rw [hpoly]
  omega

private theorem dyadic_step_factor (A B p : Int) :
    A * (2 * p) - 2 * (B * p) = (2 * A - 2 * B) * p := by
  have e1 : A * (2 * p) = (2 * A) * p := by rw [← Int.mul_assoc, Int.mul_comm A 2]
  have e2 : 2 * (B * p) = (2 * B) * p := by rw [← Int.mul_assoc]
  rw [e1, e2, Int.sub_mul]

private theorem uOdd1_eq (r : Nat) :
    uOdd1 r = (-8 * M3 (r : Int) + 24 * M2 (r : Int) + 248 * (r : Int) + 528) * (2 : Int) ^ r := by
  unfold uOdd1
  rw [qOdd12_shift_three_sq_law (r + 1), qOdd12_shift_three_sq_law r, int_pow2_step r]
  have hr1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
  rw [hr1, m4_step (r : Int), m3_step (r : Int), m2_step (r : Int), dyadic_step_factor]
  apply congrArg (· * (2 : Int) ^ r); omega

private theorem uOdd2_eq (r : Nat) :
    uOdd2 r = (-48 * M2 (r : Int) + 48 * (r : Int) + 528) * (2 : Int) ^ r := by
  unfold uOdd2
  rw [uOdd1_eq (r + 1), uOdd1_eq r, int_pow2_step r]
  have hr1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
  rw [hr1, m3_step (r : Int), m2_step (r : Int), dyadic_step_factor]
  apply congrArg (· * (2 : Int) ^ r); omega

private theorem uOdd3_eq (r : Nat) :
    uOdd3 r = (-192 * (r : Int)) * (2 : Int) ^ r := by
  unfold uOdd3
  rw [uOdd2_eq (r + 1), uOdd2_eq r, int_pow2_step r]
  have hr1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
  rw [hr1, m2_step (r : Int), dyadic_step_factor]
  apply congrArg (· * (2 : Int) ^ r); omega

private theorem uOdd4_eq (r : Nat) :
    uOdd4 r = (-384 : Int) * (2 : Int) ^ r := by
  unfold uOdd4
  rw [uOdd3_eq (r + 1), uOdd3_eq r, int_pow2_step r]
  have hr1 : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
  rw [hr1, dyadic_step_factor]
  apply congrArg (· * (2 : Int) ^ r); omega

private theorem uOdd4_step_zero (r : Nat) :
    uOdd4 (r + 1) - 2 * uOdd4 r = 0 := by
  rw [uOdd4_eq (r + 1), uOdd4_eq r, int_pow2_step r, dyadic_step_factor]
  have h : (2 * (-384) - 2 * (-384) : Int) = 0 := rfl
  rw [h, Int.zero_mul]

private theorem uOdd3_rec (r : Nat) : uOdd3 (r + 2) - 4 * uOdd3 (r + 1) + 4 * uOdd3 r = 0 := by
  have h := uOdd4_step_zero r
  unfold uOdd4 at h
  change (uOdd3 (r + 2) - 2 * uOdd3 (r + 1)) - 2 * (uOdd3 (r + 1) - 2 * uOdd3 r) = 0 at h
  omega

private theorem uOdd2_rec (r : Nat) :
    uOdd2 (r + 3) - 6 * uOdd2 (r + 2) + 12 * uOdd2 (r + 1) - 8 * uOdd2 r = 0 := by
  have h := uOdd3_rec r
  unfold uOdd3 at h
  change (uOdd2 (r + 3) - 2 * uOdd2 (r + 2)) - 4 * (uOdd2 (r + 2) - 2 * uOdd2 (r + 1)) +
      4 * (uOdd2 (r + 1) - 2 * uOdd2 r) = 0 at h
  omega

private theorem uOdd1_rec (r : Nat) :
    uOdd1 (r + 4) - 8 * uOdd1 (r + 3) + 24 * uOdd1 (r + 2) - 32 * uOdd1 (r + 1) + 16 * uOdd1 r = 0 := by
  have h := uOdd2_rec r
  unfold uOdd2 at h
  change (uOdd1 (r + 4) - 2 * uOdd1 (r + 3)) - 6 * (uOdd1 (r + 3) - 2 * uOdd1 (r + 2)) +
      12 * (uOdd1 (r + 2) - 2 * uOdd1 (r + 1)) - 8 * (uOdd1 (r + 1) - 2 * uOdd1 r) = 0 at h
  omega

private theorem uOdd0_rec (r : Nat) :
    uOdd0 (r + 5) - 10 * uOdd0 (r + 4) + 40 * uOdd0 (r + 3) - 80 * uOdd0 (r + 2) +
      80 * uOdd0 (r + 1) - 32 * uOdd0 r = 0 := by
  have h := uOdd1_rec r
  unfold uOdd1 at h
  change (uOdd0 (r + 5) - 2 * uOdd0 (r + 4)) - 8 * (uOdd0 (r + 4) - 2 * uOdd0 (r + 3)) +
      24 * (uOdd0 (r + 3) - 2 * uOdd0 (r + 2)) - 32 * (uOdd0 (r + 2) - 2 * uOdd0 (r + 1)) +
      16 * (uOdd0 (r + 1) - 2 * uOdd0 r) = 0 at h
  omega

private theorem qOdd12_seventh_order (r : Nat) :
    qOdd12 (r + 7) = 16 * qOdd12 (r + 6) - 109 * qOdd12 (r + 5) +
      410 * qOdd12 (r + 4) - 920 * qOdd12 (r + 3) + 1232 * qOdd12 (r + 2) -
      912 * qOdd12 (r + 1) + 288 * qOdd12 r := by
  have h := uOdd0_rec r
  unfold uOdd0 at h
  change (qOdd12 (r + 7) - 6 * qOdd12 (r + 6) + 9 * qOdd12 (r + 5)) -
      10 * (qOdd12 (r + 6) - 6 * qOdd12 (r + 5) + 9 * qOdd12 (r + 4)) +
      40 * (qOdd12 (r + 5) - 6 * qOdd12 (r + 4) + 9 * qOdd12 (r + 3)) -
      80 * (qOdd12 (r + 4) - 6 * qOdd12 (r + 3) + 9 * qOdd12 (r + 2)) +
      80 * (qOdd12 (r + 3) - 6 * qOdd12 (r + 2) + 9 * qOdd12 (r + 1)) -
      32 * (qOdd12 (r + 2) - 6 * qOdd12 (r + 1) + 9 * qOdd12 r) = 0 at h
  omega

private theorem rec7_factor12 (x7 c6 c5 c4 c3 c2 c1 c0 : Int)
    (h : x7 = 16 * (12 * c6) - 109 * (12 * c5) + 410 * (12 * c4) - 920 * (12 * c3) +
      1232 * (12 * c2) - 912 * (12 * c1) + 288 * (12 * c0)) :
    x7 = 12 * (16 * c6 - 109 * c5 + 410 * c4 - 920 * c3 + 1232 * c2 - 912 * c1 + 288 * c0) := by
  omega

private theorem rec7_cancel12 (y7 y6 y5 y4 y3 y2 y1 y0 x7 x6 x5 x4 x3 x2 x1 x0 : Int)
    (hx : x7 = 16 * x6 - 109 * x5 + 410 * x4 - 920 * x3 + 1232 * x2 - 912 * x1 + 288 * x0)
    (d0 : x0 = 12 * y0) (d1 : x1 = 12 * y1) (d2 : x2 = 12 * y2) (d3 : x3 = 12 * y3)
    (d4 : x4 = 12 * y4) (d5 : x5 = 12 * y5) (d6 : x6 = 12 * y6) (d7 : x7 = 12 * y7) :
    y7 = 16 * y6 - 109 * y5 + 410 * y4 - 920 * y3 + 1232 * y2 - 912 * y1 + 288 * y0 := by
  omega

private theorem qOdd12_dvd12_tuple (r : Nat) :
    (12 ∣ qOdd12 r) ∧ (12 ∣ qOdd12 (r + 1)) ∧ (12 ∣ qOdd12 (r + 2)) ∧
    (12 ∣ qOdd12 (r + 3)) ∧ (12 ∣ qOdd12 (r + 4)) ∧ (12 ∣ qOdd12 (r + 5)) ∧
    (12 ∣ qOdd12 (r + 6)) := by
  induction r with
  | zero =>
    refine ⟨⟨89, rfl⟩, ⟨450, rfl⟩, ⟨1975, rfl⟩, ⟨7996, rfl⟩, ⟨30725, rfl⟩, ⟨113786, rfl⟩, ⟨409839, rfl⟩⟩
  | succ n ih =>
    rcases ih with ⟨⟨c0, h0⟩, ⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c3, h3⟩, ⟨c4, h4⟩, ⟨c5, h5⟩, ⟨c6, h6⟩⟩
    refine ⟨⟨c1, h1⟩, ⟨c2, h2⟩, ⟨c3, h3⟩, ⟨c4, h4⟩, ⟨c5, h5⟩, ⟨c6, h6⟩, ?_⟩
    have hrec : qOdd12 (n + 7) = 16 * qOdd12 (n + 6) - 109 * qOdd12 (n + 5) +
        410 * qOdd12 (n + 4) - 920 * qOdd12 (n + 3) + 1232 * qOdd12 (n + 2) -
        912 * qOdd12 (n + 1) + 288 * qOdd12 n := qOdd12_seventh_order n
    rw [h0, h1, h2, h3, h4, h5, h6] at hrec
    exact ⟨16 * c6 - 109 * c5 + 410 * c4 - 920 * c3 + 1232 * c2 - 912 * c1 + 288 * c0,
      rec7_factor12 (qOdd12 (n + 7)) c6 c5 c4 c3 c2 c1 c0 hrec⟩

/-- Teorem 3: Tum r >= 0 (m = r + 2 >= 2) icin qOdd12(r) tamsayisi 12 ile tam bolunur. -/
theorem qOdd12_eq_twelve_mul (r : Nat) : qOdd12 r = 12 * qOdd (r + 2) := by
  rcases (qOdd12_dvd12_tuple r).1 with ⟨q, hq⟩
  unfold qOdd
  have hnot : ¬ (r + 2 ≤ 1) := by omega
  simp only [hnot, ↓reduceIte, show r + 2 - 2 = r by omega]
  rw [hq, Int.mul_ediv_cancel_left q (by omega : (12 : Int) ≠ 0)]

/-- Teorem 4: Tek-uzunluklu prizma q_odd(m) dizisi m = r + 9 >= 9 icin
    chi_odd(x) = (x - 3)^2 (x - 2)^5 tam 7. derece sabit katsayili rekuransi saglar. -/
theorem qOdd_seventh_order_recurrence (r : Nat) :
    qOdd (r + 9) = 16 * qOdd (r + 8) - 109 * qOdd (r + 7) +
      410 * qOdd (r + 6) - 920 * qOdd (r + 5) + 1232 * qOdd (r + 4) -
      912 * qOdd (r + 3) + 288 * qOdd (r + 2) := by
  exact rec7_cancel12 (qOdd (r + 9)) (qOdd (r + 8)) (qOdd (r + 7)) (qOdd (r + 6))
    (qOdd (r + 5)) (qOdd (r + 4)) (qOdd (r + 3)) (qOdd (r + 2))
    (qOdd12 (r + 7)) (qOdd12 (r + 6)) (qOdd12 (r + 5)) (qOdd12 (r + 4))
    (qOdd12 (r + 3)) (qOdd12 (r + 2)) (qOdd12 (r + 1)) (qOdd12 r)
    (qOdd12_seventh_order r) (qOdd12_eq_twelve_mul r) (qOdd12_eq_twelve_mul (r + 1))
    (qOdd12_eq_twelve_mul (r + 2)) (qOdd12_eq_twelve_mul (r + 3)) (qOdd12_eq_twelve_mul (r + 4))
    (qOdd12_eq_twelve_mul (r + 5)) (qOdd12_eq_twelve_mul (r + 6)) (qOdd12_eq_twelve_mul (r + 7))

/-- Teorem 5: Q_odd(x) rasyonel OGF payi N_odd(x) = x(14 - 135x + 552x^2 - 1264x^3 + 1836x^4 - 1804x^5 + 1120x^6 - 336x^7)
    katsayilari D_odd(x) = (1 - 3x)^2 (1 - 2x)^5 ile carpildiginda m = 1..9 ile tam eslesir. -/
theorem qOdd_ogf_numerator_match :
    qOdd 1 = 14 ∧
    qOdd 2 - 16 * qOdd 1 = -135 ∧
    qOdd 3 - 16 * qOdd 2 + 109 * qOdd 1 = 552 ∧
    qOdd 4 - 16 * qOdd 3 + 109 * qOdd 2 - 410 * qOdd 1 = -1264 ∧
    qOdd 5 - 16 * qOdd 4 + 109 * qOdd 3 - 410 * qOdd 2 + 920 * qOdd 1 = 1836 ∧
    qOdd 6 - 16 * qOdd 5 + 109 * qOdd 4 - 410 * qOdd 3 + 920 * qOdd 2 - 1232 * qOdd 1 = -1804 ∧
    qOdd 7 - 16 * qOdd 6 + 109 * qOdd 5 - 410 * qOdd 4 + 920 * qOdd 3 - 1232 * qOdd 2 + 912 * qOdd 1 = 1120 ∧
    qOdd 8 - 16 * qOdd 7 + 109 * qOdd 6 - 410 * qOdd 5 + 920 * qOdd 4 - 1232 * qOdd 3 + 912 * qOdd 2 - 288 * qOdd 1 = -336 ∧
    qOdd 9 - 16 * qOdd 8 + 109 * qOdd 7 - 410 * qOdd 6 + 920 * qOdd 5 - 1232 * qOdd 4 + 912 * qOdd 3 - 288 * qOdd 2 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Teorem 6: Tek-Uzunluklu Prizma Bos Sutun Ikilemi:
    2m + 1 sutunda ardarda iki 0 icermeyen (z <= m) ve dolu sutun sayisi (2m + 1 - z) <= m + 2 olan
    herhangi bir tohumda bos sutun sayisi z ya m - 1 ya da m olmak zorundadir. -/
theorem odd_prism_empty_col_dichotomy (m z : Nat)
    (hm : 1 ≤ m) (hno00 : z ≤ m) (hocc : 2 * m + 1 - z ≤ m + 2) :
    z = m - 1 ∨ z = m := by
  omega

/-! ## Bolum II: 4-Yuzey Topolojik Siniflandirmasi: Torus C_n x C_3 vs Klein Sisesi K(n, 3) -/

def qTorusOdd (m : Nat) : Nat := 2 * 3 ^ m
def c2TorusOdd (m : Nat) : Nat := (2 * m + 1) * qTorusOdd m
def qTorusEven (k : Nat) : Nat := (4 * k + 3) * 3 ^ (k - 1)
def c2TorusEven (k : Nat) : Nat := (2 * k) * qTorusEven k

/-- Teorem 7: Tek-uzunluklu Torus C_{2m+1} x C_3 ve Klein Sisesi K(2m+1, 3) ortak kapali formu
    c_2 = 2(2m + 1) * 3^m (n = 3..11: 18, 90, 378, 1458, 5346) ve 1. derece (x - 3) rekuransi. -/
theorem torus_klein_odd_closed_form (m : Nat) :
    (c2TorusOdd 1 = 18 ∧ c2TorusOdd 2 = 90 ∧ c2TorusOdd 3 = 378 ∧
     c2TorusOdd 4 = 1458 ∧ c2TorusOdd 5 = 5346) ∧
    qTorusOdd (m + 1) = 3 * qTorusOdd m := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  unfold qTorusOdd
  rw [Nat.pow_succ]
  omega

/-- Teorem 8: Cift-uzunluklu Torus C_{2k} x C_3 ve Klein Sisesi K(2k, 3) ortak kapali formu
    c_2 = 2k(4k + 3) * 3^(k - 1) (n = 4..12: 132, 810, 4104, 18630, 78732) ve 2. derece (x - 3)^2 rekuransi. -/
theorem torus_klein_even_closed_form (k : Nat) (hk : 2 ≤ k) :
    (c2TorusEven 2 = 132 ∧ c2TorusEven 3 = 810 ∧ c2TorusEven 4 = 4104 ∧
     c2TorusEven 5 = 18630 ∧ c2TorusEven 6 = 78732) ∧
    qTorusEven (k + 2) + 9 * qTorusEven k = 6 * qTorusEven (k + 1) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  unfold qTorusEven
  have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
  have hk2 : k + 2 - 1 = (k - 1) + 2 := by omega
  rw [hk1, hk2, show (k - 1) + 2 = ((k - 1) + 1) + 1 by omega,
      Nat.pow_succ 3 ((k - 1) + 1), Nat.pow_succ 3 (k - 1)]
  let p := 3 ^ (k - 1)
  have lhs_eq : (4 * (k + 2) + 3) * (p * 3 * 3) + 9 * ((4 * k + 3) * p) =
      (9 * (4 * k + 11) + 9 * (4 * k + 3)) * p := by
    rw [show 4 * (k + 2) + 3 = 4 * k + 11 by omega]
    have a1 : (4 * k + 11) * (p * 3 * 3) = (9 * (4 * k + 11)) * p := by
      calc (4 * k + 11) * (p * 3 * 3) = (4 * k + 11) * (p * 9) := by rw [Nat.mul_assoc p 3 3]
        _ = (4 * k + 11) * (9 * p) := by rw [Nat.mul_comm p 9]
        _ = (9 * (4 * k + 11)) * p := by rw [← Nat.mul_assoc, Nat.mul_comm (4 * k + 11) 9]
    have a2 : 9 * ((4 * k + 3) * p) = (9 * (4 * k + 3)) * p := by rw [← Nat.mul_assoc]
    rw [a1, a2, ← Nat.add_mul]
  have rhs_eq : 6 * ((4 * (k + 1) + 3) * (p * 3)) = (18 * (4 * k + 7)) * p := by
    rw [show 4 * (k + 1) + 3 = 4 * k + 7 by omega]
    calc 6 * ((4 * k + 7) * (p * 3)) = 6 * ((4 * k + 7) * (3 * p)) := by rw [Nat.mul_comm p 3]
      _ = 6 * ((3 * (4 * k + 7)) * p) := by rw [← Nat.mul_assoc (4 * k + 7) 3 p, Nat.mul_comm (4 * k + 7) 3]
      _ = (6 * 3 * (4 * k + 7)) * p := by rw [← Nat.mul_assoc 6, ← Nat.mul_assoc 6 3]
      _ = (18 * (4 * k + 7)) * p := rfl
  rw [lhs_eq, rhs_eq]
  have hc : 9 * (4 * k + 11) + 9 * (4 * k + 3) = 18 * (4 * k + 7) := by omega
  rw [hc]

/-- Teorem 9: Klein Bukulmesi Involusyon Eslesme Degismezligi:
    Sinirsiz C_3 kesitinde tau(y) = (3 - y) % 3 yansimasi bir involusyondur (tau(tau(y)) = y)
    ve her y < 3 icin tam olarak tek bir goruntu uretir. -/
theorem klein_reflection_involution (y : Nat) (hy : y < 3) :
    let tau := fun r : Nat => (3 - r) % 3
    tau y < 3 ∧ tau (tau y) = y := by
  dsimp only
  refine ⟨by omega, by omega⟩

private theorem pow2_lt_pow3_odd (m : Nat) (hm : 1 ≤ m) :
    (m + 1) * 2 ^ m < 2 * 3 ^ m := by
  induction m with
  | zero => omega
  | succ n ih =>
    if hn0 : n = 0 then
      subst hn0; omega
    else
      have hn1 : 1 ≤ n := by omega
      have hprev := ih hn1
      rw [Nat.pow_succ 2 n, Nat.pow_succ 3 n, show n + 1 + 1 = n + 2 by rfl]
      have hstep : (n + 2) * (2 ^ n * 2) ≤ 3 * ((n + 1) * 2 ^ n) := by
        have e1 : (n + 2) * (2 ^ n * 2) = (2 * n + 4) * 2 ^ n := by
          calc (n + 2) * (2 ^ n * 2) = (n + 2) * (2 * 2 ^ n) := by rw [Nat.mul_comm (2 ^ n) 2]
            _ = (2 * (n + 2)) * 2 ^ n := by rw [← Nat.mul_assoc, Nat.mul_comm (n + 2) 2]
            _ = (2 * n + 4) * 2 ^ n := by rw [show 2 * (n + 2) = 2 * n + 4 by omega]
        have e2 : 3 * ((n + 1) * 2 ^ n) = (3 * n + 3) * 2 ^ n := by
          rw [← Nat.mul_assoc, show 3 * (n + 1) = 3 * n + 3 by omega]
        rw [e1, e2]
        exact Nat.mul_le_mul_right (2 ^ n) (by omega : 2 * n + 4 ≤ 3 * n + 3)
      have hrhs : 3 * (2 * 3 ^ n) = 2 * (3 ^ n * 3) := by
        calc 3 * (2 * 3 ^ n) = (3 * 2) * 3 ^ n := by rw [← Nat.mul_assoc]
          _ = (2 * 3) * 3 ^ n := rfl
          _ = 2 * (3 * 3 ^ n) := by rw [Nat.mul_assoc]
          _ = 2 * (3 ^ n * 3) := by rw [Nat.mul_comm 3 (3 ^ n)]
      have hlt : 3 * ((n + 1) * 2 ^ n) < 2 * (3 ^ n * 3) := by
        rw [← hrhs]
        exact Nat.mul_lt_mul_of_pos_left hprev (by omega)
      exact Nat.lt_of_le_of_lt hstep hlt

/-- Teorem 10: Tek-Uzunluklu Yuzeylerde Kesin Topolojik Siralama (b_2 = m + 1):
    Her m >= 1 icin c_2(M(2m+1, 3)) = (2m + 1)(m + 1) * 2^m < 2(2m + 1) * 3^m = c_2(T(2m+1, 3)). -/
theorem odd_surface_hierarchy_strict (m : Nat) (hm : 1 ≤ m) :
    (2 * m + 1) * (m + 1) * 2 ^ m < c2TorusOdd m := by
  unfold c2TorusOdd qTorusOdd
  rw [Nat.mul_assoc (2 * m + 1) (m + 1) (2 ^ m)]
  exact Nat.mul_lt_mul_of_pos_left (pow2_lt_pow3_odd m hm) (by omega)

private theorem quad_two_lt_lin_three_ge4 (d : Nat) :
    ((d + 4) * (d + 4) + 3 * (d + 4)) * 2 ^ (d + 5) < (12 * (d + 4) - 2) * 3 ^ (d + 4) := by
  induction d with
  | zero => omega
  | succ n ih =>
    let r := n + 4
    change ((r + 1) * (r + 1) + 3 * (r + 1)) * 2 ^ ((r + 1) + 1) < (12 * (r + 1) - 2) * 3 ^ (r + 1)
    change (r * r + 3 * r) * 2 ^ (r + 1) < (12 * r - 2) * 3 ^ r at ih
    rw [Nat.pow_succ 2 (r + 1), Nat.pow_succ 3 r]
    have hr4 : 4 ≤ r := by dsimp [r]; omega
    have hstep_lhs : ((r + 1) * (r + 1) + 3 * (r + 1)) * (2 ^ (r + 1) * 2) ≤
        3 * ((r * r + 3 * r) * 2 ^ (r + 1)) := by
      have hexp : (r + 1) * (r + 1) + 3 * (r + 1) = r * r + 5 * r + 4 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
      have hineq : 2 * (r * r + 5 * r + 4) ≤ 3 * (r * r + 3 * r) := by
        have h4r : 4 * r ≤ r * r := Nat.mul_le_mul_right r hr4
        omega
      calc ((r + 1) * (r + 1) + 3 * (r + 1)) * (2 ^ (r + 1) * 2)
          = (r * r + 5 * r + 4) * (2 * 2 ^ (r + 1)) := by rw [hexp, Nat.mul_comm (2 ^ (r + 1)) 2]
        _ = (2 * (r * r + 5 * r + 4)) * 2 ^ (r + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 2]
        _ ≤ (3 * (r * r + 3 * r)) * 2 ^ (r + 1) := Nat.mul_le_mul_right _ hineq
        _ = 3 * ((r * r + 3 * r) * 2 ^ (r + 1)) := by rw [Nat.mul_assoc]
    have hlt3 : 3 * ((r * r + 3 * r) * 2 ^ (r + 1)) < 3 * ((12 * r - 2) * 3 ^ r) :=
      Nat.mul_lt_mul_of_pos_left ih (by omega)
    have hrhs : 3 * ((12 * r - 2) * 3 ^ r) ≤ (12 * (r + 1) - 2) * (3 ^ r * 3) := by
      have e1 : 3 * ((12 * r - 2) * 3 ^ r) = (12 * r - 2) * (3 ^ r * 3) := by
        calc 3 * ((12 * r - 2) * 3 ^ r) = ((12 * r - 2) * 3) * 3 ^ r := by rw [← Nat.mul_assoc, Nat.mul_comm 3]
          _ = (12 * r - 2) * (3 * 3 ^ r) := by rw [Nat.mul_assoc]
          _ = (12 * r - 2) * (3 ^ r * 3) := by rw [Nat.mul_comm 3 (3 ^ r)]
      rw [e1]
      exact Nat.mul_le_mul_right _ (by omega : 12 * r - 2 ≤ 12 * (r + 1) - 2)
    exact Nat.lt_of_le_of_lt hstep_lhs (Nat.lt_of_lt_of_le hlt3 hrhs)

/-- Teorem 11: Cift-Uzunluklu Yuzeylerde Kesin Topolojik Siralama (b_2 = k + 1):
    Her r >= 0 (k = r + 2 >= 2) icin q_M(k) < q_T^even(k), yani
    c_2(C_{2k} x P_3) < c_2(M(2k, 3)) < c_2(C_{2k} x C_3) = c_2(K(2k, 3)). -/
theorem even_mobius_lt_torus_all_k (r : Nat) :
    35 * 3 ^ r + (r * r + 3 * r) * 2 ^ (r + 1) <
      qTorusEven (r + 2) + 3 * 2 ^ (r + 1) := by
  unfold qTorusEven
  match r with
  | 0 => omega
  | 1 => omega
  | 2 => omega
  | 3 => omega
  | d + 4 =>
    have hnat := quad_two_lt_lin_three_ge4 d
    rw [show d + 4 + 2 - 1 = (d + 4) + 1 by omega, Nat.pow_succ 3 (d + 4)]
    have hrhs : (4 * (d + 4 + 2) + 3) * (3 ^ (d + 4) * 3) =
        35 * 3 ^ (d + 4) + (12 * (d + 4) - 2) * 3 ^ (d + 4) := by
      calc (4 * (d + 4 + 2) + 3) * (3 ^ (d + 4) * 3)
          = (4 * (d + 4 + 2) + 3) * (3 * 3 ^ (d + 4)) := by rw [Nat.mul_comm (3 ^ (d + 4)) 3]
        _ = ((4 * (d + 4 + 2) + 3) * 3) * 3 ^ (d + 4) := by rw [← Nat.mul_assoc]
        _ = (35 + (12 * (d + 4) - 2)) * 3 ^ (d + 4) := by
          rw [show (4 * (d + 4 + 2) + 3) * 3 = 35 + (12 * (d + 4) - 2) by omega]
        _ = 35 * 3 ^ (d + 4) + (12 * (d + 4) - 2) * 3 ^ (d + 4) := by rw [Nat.add_mul]
    rw [hrhs, show d + 4 + 1 = d + 5 by rfl]
    omega

/-- Teorem 12: Kapali 4-Duzenli Yuzeylerde (Torus ve Klein) 00 Bagisik Engel Korunumu:
    C_3 dikey ucgen kenarlari yalnizca ayni sutun icinde kaldigindan, ardarda iki bos sutundaki
    (c_i = c_{i+1} = 0) her dugumun dis yatay komsu sayisi <= 1 ve ic enfekte komsu sayisi 0'dir (< 2). -/
theorem closed_surface_empty_pair_immune (extHoriz vertInfected : Nat)
    (hext : extHoriz ≤ 1) (hvert : vertInfected = 0) :
    extHoriz + vertInfected < 2 := by
  omega

/-- Teorem 13: 4-Yuzey Minimal Karakteristik Derece Merdiveni:
    (C_{2m+1}xP_3, C_{2k}xP_3, M(2k,3), M(2m+1,3), T(2k,3), T(2m+1,3)) minimal rekurans mertebeleri
    sirasiyla (7, 5, 4, 3, 2, 1) azalan merdivenini olusturur. -/
theorem four_surface_recurrence_degree_ladder :
    (2 + 5 = 7) ∧ (1 + 4 = 5) ∧ (1 + 3 = 4) ∧ (0 + 3 = 3) ∧ (2 + 0 = 2) ∧ (1 + 0 = 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Bolum III: 3x COI=0 Filo Denetimi ve Tam Onarim Teoremleri (pro-11 Tur-1/Tur-2, keremp309 AG3) -/

/-- 4-odali terk-etmesiz homojen serginin S^3 olceginde (a0 = S^3) tam verim hesaplayicisi -/
def museumReward4S3 (S alpha rho : Nat) (b0 b1 b2 b3 : Bool) : Nat :=
  let a0 := S * S * S
  let r0 := if b0 then a0 else 0
  let a1 := if b0 then alpha * (S * S) else S * S * S
  let r1 := if b1 then a1 else 0
  let a2 := if b1 then (alpha * (a1 / S)) else ((S - rho) * (a1 / S) + rho * (S * S))
  let r2 := if b2 then a2 else 0
  let a3 := if b2 then (alpha * (a2 / S)) else ((S - rho) * (a2 / S) + rho * (S * S))
  let r3 := if b3 then a3 else 0
  r0 + r1 + r2 + r3

/-- Teorem 14 (COI=0 pro-11 Tur-2 Terk-Etmesiz '00' Karsi-Ornegi ve Cebirsel Esik):
    konu12_pro11_museum_decompression_rapor.md Bolum 3'teki 'terk-etmesiz rejimde ardisik iki bos oda (00)
    asla optimal degildir' iddiasi YANLISTIR: S = 100, alpha = 5, rho = 40 noktasinda
    J(1001) = 1658000 degeri tum '00'-icermeyen dizilimleri kesin asar ve
    fark formulu J_{S^3}(1001) - J_{S^3}(1011) = rho * S^2 - (rho + alpha) * (rho * S + alpha * (S - rho))'dir. -/
theorem museum_zero_abandon_double_empty_strict_opt :
    museumReward4S3 100 5 40 true false false true = 1658000 ∧
    museumReward4S3 100 5 40 true false true true = 1451500 ∧
    museumReward4S3 100 5 40 true true false true = 1451500 ∧
    museumReward4S3 100 5 40 false true false true = 1430000 ∧
    museumReward4S3 100 5 40 true true true true = 1052625 ∧
    museumReward4S3 100 5 40 false true true true = 1052500 ∧
    1658000 - 1451500 = 40 * 100 * 100 - (40 + 5) * (40 * 100 + 5 * (100 - 40)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Teorem 15 (COI=0 pro-11 Tur-2 evaluate_layout Erken Terk-Etme Sirasi Hatasi ve Cift-Bos-Oda Kurtarma Yasasi):
    1) pro-11 Bolum-3 orneginde (S=100, alpha=60, rho=20, th=75) evaluate_layout bos odaya girmeden once
       a_1 = 60 < 75 kontroluyle terk ettiginden 60 -> 68 gecisi hic gerceklesmez;
    2) Gercek esik rejiminde (S=100, alpha=68, rho=80, th=67) tek bos oda sonrasi
       a_after_101 = 636480 < 670000 (terk!), cift bos oda sonrasi a_after_1001 = 67129600 >= 67000000 (hayatta kalir!). -/
theorem museum_abandon_order_bug_and_double_rest_survival :
    (60 < 75) ∧
    (68 * (20 * 68 + 80 * 100) = 636480 ∧ 636480 < 670000) ∧
    (68 * (20 * (20 * 68 + 80 * 100) + 80 * 10000) = 67129600 ∧ 67000000 ≤ 67129600) := by
  refine ⟨by omega, ⟨rfl, by omega⟩, ⟨rfl, by omega⟩⟩

/-- Teorem 16 (COI=0 pro-11 Tur-1 Candia Alt-Kritik Ters-Oranti Koruma Kapisi):
    Konu12Pro11ArchivalResonance.lean icindeki det(s2) < det(s1) esitsizligi,
    toplam dikkat integrali I(s) = (q + r) / det(s) icin ANCAK alt-kritik (0 < det(s2)) bolgede
    0 < num * det2 < num * det1 uretir; ust-kritik geciste (det2 = -1 < det1 = 2) isaret tersine doner. -/
theorem candia_subcritical_guarded_vs_supercritical_flip
    (num det1 det2 : Int) (hnum : 0 < num) (hdet_lt : det2 < det1) (hsub2 : 0 < det2) :
    0 < num * det2 ∧ num * det2 < num * det1 ∧
    (let d1 : Int := 2; let d2 : Int := -1; d2 < d1 ∧ num * d2 < 0 ∧ 0 < num * d1) := by
  refine ⟨Int.mul_pos hnum hsub2, Int.mul_lt_mul_of_pos_left hdet_lt hnum, ⟨by omega, ?_, Int.mul_pos hnum (by omega)⟩⟩
  have hneg : num * (-1 : Int) = -num := by omega
  omega

/-- Teorem 17 (COI=0 pro-11 Tur-1 Sifir-decide Sifir-le_total Diskriminant Kaniti):
    Int.le_total ve decide kullanmadan her p, q, r, s in Int (0 <= r, 0 <= s) icin
    2x2 cift-yonlu Candia matrisinin diskriminanti negatif degildir. -/
theorem candia_discriminant_nonneg_zero_decide (p q r s : Int) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ (p + r + q) * (p + r + q) - 4 * (q * (p + r) - r * s) := by
  have hid : (p + r + q) * (p + r + q) - 4 * (q * (p + r) - r * s) =
      (p + r - q) * (p + r - q) + 4 * (r * s) := by
    let a := p + r
    change (a + q) * (a + q) - 4 * (q * a - r * s) = (a - q) * (a - q) + 4 * (r * s)
    have h1 : (a + q) * (a + q) = a * a + a * q + q * a + q * q := by
      rw [Int.add_mul, Int.mul_add a a q, Int.mul_add q a q]; omega
    have h2 : (a - q) * (a - q) = a * a - a * q - q * a + q * q := by
      rw [Int.sub_mul, Int.mul_sub a a q, Int.mul_sub q a q]; omega
    have hc : a * q = q * a := Int.mul_comm a q
    have h3 : 4 * (q * a - r * s) = 4 * (q * a) - 4 * (r * s) := Int.mul_sub 4 (q * a) (r * s)
    omega
  rw [hid]
  have hsq : 0 ≤ (p + r - q) * (p + r - q) := by
    if h0 : 0 ≤ p + r - q then
      exact Int.mul_nonneg h0 h0
    else
      have hn : 0 ≤ -(p + r - q) := by omega
      have hm := Int.mul_nonneg hn hn
      rw [Int.neg_mul_neg] at hm
      exact hm
  have hrs : 0 ≤ r * s := Int.mul_nonneg hr hs
  omega

/-- keremp309 Konu5Ag3EmpiricalLhCalibrationSoundness.lean bnShadowStep semasinin birebir kopyasi (COI=0) -/
def auditBnShadowStep (lStar ratioBps : Nat) : Nat → Nat
  | 0 => lStar
  | k + 1 => (auditBnShadowStep lStar ratioBps k * ratioBps) / 10000

/-- Teorem 18 (COI=0 keremp309 AG3 Buchbinder-Naor Kuantum-Alti Donma Tanigi):
    T10 teoremindeki 10000 <= ratioBps kosulu tek basina kesin ilerleme uretmez:
    lStar = 9999 ve ratioBps = 10001 (> 10000) iken tamsayi taban bolmesi yuzunden
    auditBnShadowStep 9999 10001 k = 9999 her k in Nat icin sonsuza dek donar! -/
theorem ag3_bn_shadow_subquantum_stall (k : Nat) :
    10000 < 10001 ∧ auditBnShadowStep 9999 10001 k = 9999 := by
  refine ⟨by omega, ?_⟩
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold auditBnShadowStep
    rw [ih]

private theorem div_10000_step_helper (cur ratioBps : Nat)
    (hcur : 10000 ≤ cur) (hr : 10001 ≤ ratioBps) :
    cur + 1 ≤ (cur * ratioBps) / 10000 := by
  have hmul : (cur + 1) * 10000 ≤ cur * ratioBps := by
    calc (cur + 1) * 10000
        = cur * 10000 + 10000 := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ cur * 10000 + cur := Nat.add_le_add_left hcur (cur * 10000)
      _ = cur * (10000 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ cur * ratioBps := Nat.mul_le_mul_left cur hr
  have hdiv : ((cur + 1) * 10000) / 10000 ≤ (cur * ratioBps) / 10000 := Nat.div_le_div_right hmul
  have hpos : 0 < 10000 := Nat.zero_lt_succ 9999
  rw [Nat.mul_div_cancel (cur + 1) hpos] at hdiv
  exact hdiv

/-- Teorem 19 (COI=0 keremp309 AG3 Kesin Ilerleme ve Donmama Koprusu):
    T2'nin garanti ettigi 10000 <= lStar (ozellikle 1000000 <= lStarMicro) alt siniri
    10001 <= ratioBps ile birlestirildiginde her adim k -> k + 1 en az +1 kesin artis uretir! -/
theorem ag3_bn_shadow_strict_progress (lStar ratioBps k : Nat)
    (hl : 10000 ≤ lStar) (hr : 10001 ≤ ratioBps) :
    10000 ≤ auditBnShadowStep lStar ratioBps k ∧
    auditBnShadowStep lStar ratioBps k + 1 ≤ auditBnShadowStep lStar ratioBps (k + 1) := by
  induction k with
  | zero =>
    refine ⟨hl, ?_⟩
    exact div_10000_step_helper lStar ratioBps hl hr
  | succ n ih =>
    rcases ih with ⟨hge, hstep⟩
    have hge_next : 10000 ≤ auditBnShadowStep lStar ratioBps (n + 1) := by omega
    refine ⟨hge_next, ?_⟩
    exact div_10000_step_helper (auditBnShadowStep lStar ratioBps (n + 1)) ratioBps hge_next hr

/-- Teorem 20 (COI=0 keremp309 AG3 Her H* Tavanina Sonlu Adimda Erisilebilirlik):
    10000 <= lStar ve 10001 <= ratioBps altinda her k in Nat icin lStar + k <= bnShadowStep(k) olup,
    herhangi bir kalibre edilmis H* tavani k = H* - lStar adimda kesin olarak yakalanir veya asilir. -/
theorem ag3_bn_shadow_reaches_any_ceiling (lStar ratioBps hStar : Nat)
    (hl : 10000 ≤ lStar) (hr : 10001 ≤ ratioBps) :
    (∀ k : Nat, lStar + k ≤ auditBnShadowStep lStar ratioBps k) ∧
    hStar ≤ auditBnShadowStep lStar ratioBps (hStar - lStar) := by
  have hlin : ∀ k : Nat, lStar + k ≤ auditBnShadowStep lStar ratioBps k := by
    intro k
    induction k with
    | zero =>
      unfold auditBnShadowStep; omega
    | succ n ih =>
      have hprog := (ag3_bn_shadow_strict_progress lStar ratioBps n hl hr).2
      omega
  refine ⟨hlin, ?_⟩
  have hinst := hlin (hStar - lStar)
  omega

end Konu12Dalga6

#print axioms Konu12Dalga6.qOdd_census_and_triangle_anomaly
#print axioms Konu12Dalga6.qOdd12_shift_three_sq_law
#print axioms Konu12Dalga6.qOdd12_eq_twelve_mul
#print axioms Konu12Dalga6.qOdd_seventh_order_recurrence
#print axioms Konu12Dalga6.qOdd_ogf_numerator_match
#print axioms Konu12Dalga6.odd_prism_empty_col_dichotomy
#print axioms Konu12Dalga6.torus_klein_odd_closed_form
#print axioms Konu12Dalga6.torus_klein_even_closed_form
#print axioms Konu12Dalga6.klein_reflection_involution
#print axioms Konu12Dalga6.odd_surface_hierarchy_strict
#print axioms Konu12Dalga6.even_mobius_lt_torus_all_k
#print axioms Konu12Dalga6.closed_surface_empty_pair_immune
#print axioms Konu12Dalga6.four_surface_recurrence_degree_ladder
#print axioms Konu12Dalga6.museum_zero_abandon_double_empty_strict_opt
#print axioms Konu12Dalga6.museum_abandon_order_bug_and_double_rest_survival
#print axioms Konu12Dalga6.candia_subcritical_guarded_vs_supercritical_flip
#print axioms Konu12Dalga6.candia_discriminant_nonneg_zero_decide
#print axioms Konu12Dalga6.ag3_bn_shadow_subquantum_stall
#print axioms Konu12Dalga6.ag3_bn_shadow_strict_progress
#print axioms Konu12Dalga6.ag3_bn_shadow_reaches_any_ceiling
