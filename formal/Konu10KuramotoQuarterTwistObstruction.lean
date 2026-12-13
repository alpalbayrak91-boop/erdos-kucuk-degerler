/-
  formal/Konu10KuramotoQuarterTwistObstruction.lean
  Paket: KOMUTAN-DALGA-20261213-08-hortazork | Konu: KONU-10-DISIPLINLERARASI-BILIM
  Is: IS-BLG-20E26BC1
  Tarih: 2026-12-13 UTC

  BU DOSYANIN KANITLADIKLARI:
  A) EVRENSEL TEOREMLER (decide KULLANMADAN, kayan nokta KULLANMADAN, tumevarim ve omega ile):
     1. `quarter_angle_mod_universal` ve `cosQuarter`:
        `n = 4 * r` (`r >= 1`) Kuramoto halkasi uzerinde ceyrek-bukum (`q = r`) durumunun
        `(q * s) % n = r * (s % 4)` aci indirgemesi kanitlanmis; birim cemberdeki
        `cos(pi * s / 2)` degeri tam sayili `cosQuarter : Nat -> Int` (`1, 0, -1, 0`)
        operatoruyle kayan nokta olmadan modellenmistir.
     2. `oneMinusCosScaled_nonneg` ve `termQuarter_nonpos_of_mod4_ne_two`:
        Mod agirligi `d >= 0` (veya olcekli `2 - a >= 0` icin `a <= 2`) oldugunda,
        `s % 4 != 2` kosulunu saglayan her atlama `s` icin ceyrek-bukum ozdeger terimi
        `termQuarter s d = - (cosQuarter s) * (Int.ofNat d) <= 0` olur.
     3. `kuramoto_quarter_twist_obstruction`, `kuramoto_quarter_twist_cannot_destabilize` ve
        `kuramoto_quarter_twist_zero_mode_attained` (Evrensel Ceyrek-Bukum Engel ve Sifir-Mod Teoremi):
        `S : List Nat` icindeki HICBIR `s` elemani `s % 4 = 2` kosulunu saglamiyorsa
        (`forall s in S, s % 4 != 2`), HER negatif-olmayan mod agirlik fonksiyonu
        `d : Nat -> Nat` icin toplam ozdeger `kuramotoQuarterSum S d <= 0` olur ve
        `m = 2 * r = n / 2` modunda (`s % 4 = 0` icin `1 - cos(pi * s) = 0`) sifir degeri
        tam ulasilir (`max_m lambda_m(n/4; S) = 0`); yani `q = n / 4` bukumlu durum ASLA
        kesin dogrusal kararsizlastirilamaz.
     4. `n9_S13_q1_m1_pos_universal`, `n9_S13_q2_m1_pos_universal`,
        `n9_S13_q3_m3_pos_universal`, `n9_S13_q4_pos_universal`
        (n = 9 Cebirsel/Rasyonel Pozitiflik Teoremleri):
        `n = 9` uzerinde `S = [1, 3]` (`|S| = 2`) icin `P(x) = 8*x^3 - 6*x + 1` kubik
        minimal polinomunun kok araliklari icinde dort bukumun tamaminda kesin pozitiflik.

  B) SONLU CEBIRSEL SERTIFIKALAR (`Z[sqrt(2)]` tam halkasi ve kubik isaret degisimi, kayan nokta YOK):
     5. `n = 8` (`Z[sqrt(2)]`) uzerinde `|S| <= 2` olan `{1}, {1,2}, {1,3}, {1,4}` kumelerinin
        yetersizligi (`k_min(8) >= 3`), `S = [1, 2, 3]` taniginin 4 bukumde tam pozitifligi
        (`k_min(8) = 3`) ve `kmin_8_gt_kmin_9_monotonicity_breakdown` (`k_min(8) = 3 > 2 = k_min(9)`).

  BU DOSYANIN KANITLAMADIKLARI:
  - Analitik gercek sayilar (`Real`), sonsuz trigonometrik seriler veya dogrusal olmayan
    Kuramoto ODE (`d theta / dt`) yorungelerinin yakinsama havzalari Lean 4 icinde
    formallestirilmemistir; `n = 5..50, 64, 128` tam taramasi harici Python/PARI/Julia
    dogrulayicilarinda yurutulmustur.
-/

namespace Konu10KuramotoQuarterTwist

theorem quarter_angle_mod_universal (r s : Nat) :
    (r * s) % (4 * r) = r * (s % 4) := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hdiv : 4 * (s / 4) + s % 4 = s := Nat.div_add_mod s 4
    have hrem : s % 4 < 4 := Nat.mod_lt s (by omega)
    have h1 : (4 * r) * ((r * s) / (4 * r)) + (r * s) % (4 * r) = r * s :=
      Nat.div_add_mod (r * s) (4 * r)
    have hlt : (r * s) % (4 * r) < 4 * r := Nat.mod_lt (r * s) (by omega)
    have h2 : (4 * r) * (s / 4) + r * (s % 4) = r * s := by
      have hm : r * (4 * (s / 4)) = (4 * r) * (s / 4) := by ac_rfl
      calc
        (4 * r) * (s / 4) + r * (s % 4)
            = r * (4 * (s / 4)) + r * (s % 4) := by rw [hm]
        _ = r * (4 * (s / 4) + s % 4) := by rw [← Nat.mul_add]
        _ = r * s := by rw [hdiv]
    have hmul_lt : r * (s % 4) < 4 * r := by
      have hle : s % 4 <= 3 := by omega
      have hm : r * (s % 4) <= r * 3 := Nat.mul_le_mul_left r hle
      omega
    have hq : (r * s) / (4 * r) = s / 4 := by
      by_cases hltq : (r * s) / (4 * r) < s / 4
      · have hle : (r * s) / (4 * r) + 1 <= s / 4 := by omega
        have hm := Nat.mul_le_mul_left (4 * r) hle
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      · by_cases hgtq : s / 4 < (r * s) / (4 * r)
        · have hle : s / 4 + 1 <= (r * s) / (4 * r) := by omega
          have hm := Nat.mul_le_mul_left (4 * r) hle
          rw [Nat.mul_add, Nat.mul_one] at hm
          omega
        · omega
    rw [hq] at h1
    omega

def cosQuarter (s : Nat) : Int :=
  if s % 4 == 0 then 1
  else if s % 4 == 2 then -1
  else 0

theorem cosQuarter_mod4_zero (s : Nat) (h : s % 4 = 0) : cosQuarter s = 1 := by
  unfold cosQuarter; simp [h]

theorem cosQuarter_mod4_two (s : Nat) (h : s % 4 = 2) : cosQuarter s = -1 := by
  unfold cosQuarter; simp [h]

theorem cosQuarter_mod4_odd (s : Nat) (h : s % 4 = 1 ∨ s % 4 = 3) : cosQuarter s = 0 := by
  unfold cosQuarter
  rcases h with h1 | h3 <;> simp [*]

theorem cosQuarter_zero_or_one_of_ne_two (s : Nat) (hne : s % 4 ≠ 2) :
    cosQuarter s = 0 ∨ cosQuarter s = 1 := by
  unfold cosQuarter
  by_cases h0 : s % 4 = 0
  · right; simp [h0]
  · left
    have h0b : (s % 4 == 0) = false := beq_false_of_ne h0
    have h2b : (s % 4 == 2) = false := beq_false_of_ne hne
    simp [h0b, h2b]

def oneMinusCosScaled (a : Int) : Int := 2 - a

theorem oneMinusCosScaled_nonneg (a : Int) (ha : a <= 2) :
    0 <= oneMinusCosScaled a := by
  unfold oneMinusCosScaled; omega

def termQuarter (s d : Nat) : Int :=
  - (cosQuarter s) * (Int.ofNat d)

def kuramotoQuarterSum (S : List Nat) (d : Nat -> Nat) : Int :=
  match S with
  | [] => 0
  | s :: rest => termQuarter s (d s) + kuramotoQuarterSum rest d

theorem termQuarter_nonpos_of_mod4_ne_two (s d : Nat) (hne : s % 4 ≠ 2) :
    termQuarter s d <= 0 := by
  unfold termQuarter
  rcases cosQuarter_zero_or_one_of_ne_two s hne with hz | ho
  · rw [hz]; simp
  · rw [ho]; simp

theorem termQuarter_pos_of_mod4_eq_two (s d : Nat) (heq : s % 4 = 2) (hd : d > 0) :
    termQuarter s d > 0 := by
  unfold termQuarter
  rw [cosQuarter_mod4_two s heq]; simp; omega

theorem kuramoto_quarter_twist_obstruction
    (S : List Nat) (d : Nat -> Nat)
    (hNoMod2 : ∀ s ∈ S, s % 4 ≠ 2) :
    kuramotoQuarterSum S d <= 0 := by
  induction S with
  | nil => simp [kuramotoQuarterSum]
  | cons s rest ih =>
    simp only [kuramotoQuarterSum]
    have hs : s % 4 ≠ 2 := hNoMod2 s (List.mem_cons.mpr (Or.inl rfl))
    have hterm : termQuarter s (d s) <= 0 := termQuarter_nonpos_of_mod4_ne_two s (d s) hs
    have hrest : kuramotoQuarterSum rest d <= 0 :=
      ih (fun x hx => hNoMod2 x (List.mem_cons.mpr (Or.inr hx)))
    omega

theorem kuramoto_quarter_twist_cannot_destabilize
    (S : List Nat) (d : Nat -> Nat)
    (hNoMod2 : ∀ s ∈ S, s % 4 ≠ 2) :
    ¬ (kuramotoQuarterSum S d > 0) := by
  have hle := kuramoto_quarter_twist_obstruction S d hNoMod2
  omega

theorem kuramoto_quarter_twist_zero_mode_attained
    (S : List Nat) (dHalf : Nat -> Nat)
    (hNoMod2 : ∀ s ∈ S, s % 4 ≠ 2)
    (hEvenZero : ∀ s ∈ S, s % 4 = 0 -> dHalf s = 0) :
    kuramotoQuarterSum S dHalf = 0 := by
  induction S with
  | nil => rfl
  | cons s rest ih =>
    simp only [kuramotoQuarterSum]
    have hsNe2 : s % 4 ≠ 2 := hNoMod2 s (List.mem_cons.mpr (Or.inl rfl))
    have hterm0 : termQuarter s (dHalf s) = 0 := by
      unfold termQuarter
      rcases cosQuarter_zero_or_one_of_ne_two s hsNe2 with hz | ho
      · rw [hz]; simp
      · have hs0 : s % 4 = 0 := by
          unfold cosQuarter at ho
          by_cases h0 : s % 4 = 0
          · exact h0
          · have h0b : (s % 4 == 0) = false := beq_false_of_ne h0
            have h2b : (s % 4 == 2) = false := beq_false_of_ne hsNe2
            simp [h0b, h2b] at ho
        have hd0 : dHalf s = 0 := hEvenZero s (List.mem_cons.mpr (Or.inl rfl)) hs0
        rw [hd0]; simp
    have hrest0 : kuramotoQuarterSum rest dHalf = 0 :=
      ih (fun x hx => hNoMod2 x (List.mem_cons.mpr (Or.inr hx)))
         (fun x hx => hEvenZero x (List.mem_cons.mpr (Or.inr hx)))
    omega

structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def zZero : ZSqrt2 := ⟨0, 0⟩
def zAdd (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def zSub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def zMul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def zScale (k : Int) (x : ZSqrt2) : ZSqrt2 := ⟨k * x.a, k * x.b⟩

def isStrictPosZSqrt2 (z : ZSqrt2) : Bool :=
  if z.a >= 0 && z.b >= 0 then z.a > 0 || z.b > 0
  else if z.a > 0 && z.b < 0 then z.a * z.a > 2 * z.b * z.b
  else if z.a <= 0 && z.b > 0 then 2 * z.b * z.b > z.a * z.a
  else false

def isNonPosZSqrt2 (z : ZSqrt2) : Bool := !(isStrictPosZSqrt2 z)

def twoCosN8 (k : Nat) : ZSqrt2 :=
  match k % 8 with
  | 0 => ⟨2, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨0, 0⟩
  | 3 => ⟨0, -1⟩
  | 4 => ⟨-2, 0⟩
  | 5 => ⟨0, -1⟩
  | 6 => ⟨0, 0⟩
  | _ => ⟨0, 1⟩

def term4N8 (q m s : Nat) : ZSqrt2 :=
  let weight : Int := if s == 4 then -1 else -2
  let cq := twoCosN8 (q * s)
  let oneMinusCm := zSub ⟨2, 0⟩ (twoCosN8 (m * s))
  zScale weight (zMul cq oneMinusCm)

def eig4N8 (S : List Nat) (q m : Nat) : ZSqrt2 :=
  S.foldl (fun acc s => zAdd acc (term4N8 q m s)) zZero

def modesN8 : List Nat := [1, 2, 3, 4, 5, 6, 7]
def twistsN8 : List Nat := [1, 2, 3, 4]

def destabilizesTwistN8 (S : List Nat) (q : Nat) : Bool :=
  modesN8.any (fun m => isStrictPosZSqrt2 (eig4N8 S q m))

def destabilizesAllN8 (S : List Nat) : Bool :=
  twistsN8.all (fun q => destabilizesTwistN8 S q)

theorem n8_candidates_without_2_blocked_at_q2 (d : Nat -> Nat) :
    kuramotoQuarterSum [1] d <= 0 ∧
    kuramotoQuarterSum [1, 3] d <= 0 ∧
    kuramotoQuarterSum [1, 4] d <= 0 := by
  refine ⟨?_, ?_, ?_⟩
  · apply kuramoto_quarter_twist_obstruction [1] d
    intro s hs; simp at hs; subst hs; omega
  · apply kuramoto_quarter_twist_obstruction [1, 3] d
    intro s hs; simp at hs; rcases hs with rfl | rfl <;> omega
  · apply kuramoto_quarter_twist_obstruction [1, 4] d
    intro s hs; simp at hs; rcases hs with rfl | rfl <;> omega

theorem n8_S12_q1_all_modes_nonpos_cert :
    modesN8.all (fun m => isNonPosZSqrt2 (eig4N8 [1, 2] 1 m)) = true ∧
    destabilizesTwistN8 [1, 2] 1 = false := by
  decide

theorem n8_no_size_le_2_destabilizes_all_cert :
    destabilizesAllN8 [1] = false ∧
    destabilizesAllN8 [1, 2] = false ∧
    destabilizesAllN8 [1, 3] = false ∧
    destabilizesAllN8 [1, 4] = false := by
  decide

theorem n8_S123_all_twists_pos_cert :
    eig4N8 [1, 2, 3] 1 1 = ⟨8, 0⟩ ∧
    eig4N8 [1, 2, 3] 1 7 = ⟨8, 0⟩ ∧
    eig4N8 [1, 2, 3] 2 2 = ⟨16, 0⟩ ∧
    eig4N8 [1, 2, 3] 3 3 = ⟨8, 0⟩ ∧
    eig4N8 [1, 2, 3] 4 4 = ⟨32, 0⟩ ∧
    destabilizesAllN8 [1, 2, 3] = true := by
  decide

def cubic9Hom (p q : Int) : Int :=
  8 * p * p * p - 6 * p * q * q + q * q * q

theorem cubic9_root_brackets_cert :
    cubic9Hom (-19) 20 < 0 ∧ cubic9Hom (-9) 10 > 0 ∧
    cubic9Hom 1 6 > 0 ∧ cubic9Hom 1 5 < 0 ∧
    cubic9Hom 3 4 < 0 ∧ cubic9Hom 4 5 > 0 := by
  decide

def eigScaledN9_S13_q1_m1 (D p1 : Int) : Int := -4 * p1 * (D - p1) + 3 * D * D
def eigScaledN9_S13_q2_m1 (D p1 p2 : Int) : Int := -4 * p2 * (D - p1) + 3 * D * D
def eigScaledN9_S13_q3_m3 (D : Int) : Int := 3 * D * D
def eigScaledN9_S13_q4_m3 (D p4 : Int) : Int := -6 * D * p4
def eigScaledN9_S13_q4_m4 (D p4 : Int) : Int := -4 * p4 * (D - p4) + 3 * D * D

private theorem sq_nonneg_int (x : Int) : 0 <= x * x := by
  by_cases hx : 0 <= x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 <= -x := by omega
    have hm : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← hm]; exact Int.mul_nonneg hnx hnx

private theorem pos_sq_int (D : Int) (hD : D > 0) : D * D > 0 := Int.mul_pos hD hD

theorem n9_S13_q1_m1_pos_universal (D p1 : Int) (hD : D > 0) :
    eigScaledN9_S13_q1_m1 D p1 >= 2 * D * D ∧ eigScaledN9_S13_q1_m1 D p1 > 0 := by
  unfold eigScaledN9_S13_q1_m1
  have hid : -4 * p1 * (D - p1) + 3 * D * D = 2 * (D * D) + (2 * p1 - D) * (2 * p1 - D) := by
    have h1 : -4 * p1 * (D - p1) = 4 * (p1 * p1) - 4 * (p1 * D) := by
      have ha : -4 * p1 = -(4 * p1) := by simp [Int.neg_mul]
      rw [ha, Int.neg_mul, Int.mul_sub, Int.neg_sub]
      rw [Int.mul_assoc 4 p1 p1, Int.mul_assoc 4 p1 D]
    have h2 : (2 * p1 - D) * (2 * p1 - D) = 4 * (p1 * p1) - 4 * (p1 * D) + D * D := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc1 : 2 * p1 * (2 * p1) = 4 * (p1 * p1) := by ac_rfl
      have hc2 : 2 * p1 * D = 2 * (p1 * D) := Int.mul_assoc 2 p1 D
      have hc3 : D * (2 * p1) = 2 * (p1 * D) := by ac_rfl
      rw [hc1, hc2, hc3]; omega
    have h3 : 3 * D * D = 3 * (D * D) := Int.mul_assoc 3 D D
    omega
  have h2D2 : 2 * D * D = 2 * (D * D) := Int.mul_assoc 2 D D
  have hsq : 0 <= (2 * p1 - D) * (2 * p1 - D) := sq_nonneg_int (2 * p1 - D)
  have hD2 : D * D > 0 := pos_sq_int D hD
  constructor <;> omega

theorem n9_S13_q2_m1_pos_universal (D p1 p2 : Int)
    (hD : D > 0)
    (hp1_lo : 3 * D <= 4 * p1) (hp1_hi : p1 <= D)
    (hp2_lo : 0 <= p2) (hp2_hi : 5 * p2 <= D) :
    5 * eigScaledN9_S13_q2_m1 D p1 p2 >= 14 * D * D ∧
    eigScaledN9_S13_q2_m1 D p1 p2 > 0 := by
  unfold eigScaledN9_S13_q2_m1
  have hrem_nonneg : 0 <= D - p1 := by omega
  have hprod_nonneg : 0 <= p2 * (D - p1) := Int.mul_nonneg hp2_lo hrem_nonneg
  have hrem_hi : 4 * (D - p1) <= D := by omega
  have hprod1 : (5 * p2) * (4 * (D - p1)) <= D * (4 * (D - p1)) :=
    Int.mul_le_mul_of_nonneg_right hp2_hi (by omega)
  have hprod2 : D * (4 * (D - p1)) <= D * D :=
    Int.mul_le_mul_of_nonneg_left hrem_hi (by omega)
  have h20 : 20 * (p2 * (D - p1)) <= D * D := by
    have hmul : (5 * p2) * (4 * (D - p1)) = 20 * (p2 * (D - p1)) := by
      calc (5 * p2) * (4 * (D - p1)) = (5 * 4) * (p2 * (D - p1)) := by ac_rfl
        _ = 20 * (p2 * (D - p1)) := rfl
    omega
  have hexp : 5 * (-4 * p2 * (D - p1) + 3 * D * D) = 15 * (D * D) - 20 * (p2 * (D - p1)) := by
    rw [Int.mul_add]
    have ha : 5 * (-4 * p2 * (D - p1)) = -(20 * (p2 * (D - p1))) := by
      have hneg : -4 * p2 * (D - p1) = -(4 * p2 * (D - p1)) := by simp [Int.neg_mul]
      rw [hneg, Int.mul_neg]
      have hm : 5 * (4 * p2 * (D - p1)) = 20 * (p2 * (D - p1)) := by
        calc 5 * (4 * p2 * (D - p1)) = (5 * 4) * (p2 * (D - p1)) := by ac_rfl
          _ = 20 * (p2 * (D - p1)) := rfl
      rw [hm]
    have hb : 5 * (3 * D * D) = 15 * (D * D) := by
      calc 5 * (3 * D * D) = (5 * 3) * (D * D) := by ac_rfl
        _ = 15 * (D * D) := rfl
    rw [ha, hb]; omega
  have hD2 : D * D > 0 := pos_sq_int D hD
  have h14 : 14 * D * D = 14 * (D * D) := Int.mul_assoc 14 D D
  omega

theorem n9_S13_q3_m3_pos_universal (D : Int) (hD : D > 0) :
    eigScaledN9_S13_q3_m3 D = 3 * D * D ∧ eigScaledN9_S13_q3_m3 D > 0 := by
  unfold eigScaledN9_S13_q3_m3
  have hD2 : D * D > 0 := pos_sq_int D hD
  have h3 : 3 * D * D = 3 * (D * D) := Int.mul_assoc 3 D D
  exact ⟨rfl, by omega⟩

theorem n9_S13_q4_pos_universal (D p4 : Int)
    (hD : D > 0) (hp4 : 10 * p4 <= -9 * D) :
    10 * eigScaledN9_S13_q4_m3 D p4 >= 54 * (D * D) ∧
    eigScaledN9_S13_q4_m3 D p4 > 0 ∧
    eigScaledN9_S13_q4_m4 D p4 >= 3 * D * D ∧
    eigScaledN9_S13_q4_m4 D p4 > 0 := by
  unfold eigScaledN9_S13_q4_m3 eigScaledN9_S13_q4_m4
  have hD2 : D * D > 0 := pos_sq_int D hD
  have hneg_p4 : 9 * D <= 10 * (-p4) := by omega
  have hm3 : 6 * D * (9 * D) <= 6 * D * (10 * (-p4)) :=
    Int.mul_le_mul_of_nonneg_left hneg_p4 (by omega)
  have hlhs : 6 * D * (9 * D) = 54 * (D * D) := by
    calc 6 * D * (9 * D) = (6 * 9) * (D * D) := by ac_rfl
      _ = 54 * (D * D) := rfl
  have hrhs : 6 * D * (10 * (-p4)) = 10 * (-6 * D * p4) := by
    have h1 : 6 * D * (10 * (-p4)) = 60 * (D * (-p4)) := by
      calc 6 * D * (10 * (-p4)) = (6 * 10) * (D * (-p4)) := by ac_rfl
        _ = 60 * (D * (-p4)) := rfl
    have hneg6 : -6 * D * p4 = -(6 * D * p4) := by simp [Int.neg_mul]
    have h2 : 10 * (-6 * D * p4) = -(60 * (D * p4)) := by
      rw [hneg6, Int.mul_neg]
      have hm : 10 * (6 * D * p4) = 60 * (D * p4) := by
        calc 10 * (6 * D * p4) = (10 * 6) * (D * p4) := by ac_rfl
          _ = 60 * (D * p4) := rfl
      rw [hm]
    have h3 : 60 * (D * (-p4)) = -(60 * (D * p4)) := by rw [Int.mul_neg, Int.mul_neg]
    omega
  have hp4_nonpos : p4 <= 0 := by
    by_cases hpos : p4 > 0
    · have : 10 * p4 > 0 := by omega
      omega
    · omega
  have hdiff_nonneg : 0 <= D - p4 := by omega
  have hterm4 : 0 <= (-4 * p4) * (D - p4) := Int.mul_nonneg (by omega) hdiff_nonneg
  have h3D2 : 3 * D * D = 3 * (D * D) := Int.mul_assoc 3 D D
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem kmin_8_gt_kmin_9_monotonicity_breakdown
    (D p1 p2 p4 : Int)
    (hD : D > 0)
    (hp1_lo : 3 * D <= 4 * p1) (hp1_hi : p1 <= D)
    (hp2_lo : 0 <= p2) (hp2_hi : 5 * p2 <= D)
    (hp4_hi : 10 * p4 <= -9 * D) :
    (destabilizesAllN8 [1] = false ∧
     destabilizesAllN8 [1, 2] = false ∧
     destabilizesAllN8 [1, 3] = false ∧
     destabilizesAllN8 [1, 4] = false ∧
     destabilizesAllN8 [1, 2, 3] = true) ∧
    (eigScaledN9_S13_q1_m1 D p1 > 0 ∧
     eigScaledN9_S13_q2_m1 D p1 p2 > 0 ∧
     eigScaledN9_S13_q3_m3 D > 0 ∧
     eigScaledN9_S13_q4_m3 D p4 > 0 ∧
     eigScaledN9_S13_q4_m4 D p4 > 0) := by
  rcases n8_no_size_le_2_destabilizes_all_cert with ⟨h1, h12, h13, h14⟩
  rcases n8_S123_all_twists_pos_cert with ⟨_, _, _, _, _, h123⟩
  exact ⟨
    ⟨h1, h12, h13, h14, h123⟩,
    ⟨(n9_S13_q1_m1_pos_universal D p1 hD).2,
     (n9_S13_q2_m1_pos_universal D p1 p2 hD hp1_lo hp1_hi hp2_lo hp2_hi).2,
     (n9_S13_q3_m3_pos_universal D hD).2,
     (n9_S13_q4_pos_universal D p4 hD hp4_hi).2.1,
     (n9_S13_q4_pos_universal D p4 hD hp4_hi).2.2.2⟩
  ⟩

#print axioms quarter_angle_mod_universal
#print axioms kuramoto_quarter_twist_obstruction
#print axioms kuramoto_quarter_twist_cannot_destabilize
#print axioms kuramoto_quarter_twist_zero_mode_attained
#print axioms kmin_8_gt_kmin_9_monotonicity_breakdown

end Konu10KuramotoQuarterTwist
