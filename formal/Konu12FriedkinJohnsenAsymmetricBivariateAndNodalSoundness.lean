/-
Konu12FriedkinJohnsenAsymmetricBivariateAndNodalSoundness.lean

NEYI KANITLAR (saf Lean 4 Init, eksik kanit adimi yok):
1. `dab_resolvent_left_inverse` ve `dab_resolvent_right_inverse`: Asimetrik cift-yildiz D(a, b)
   (n = a + b + 2) uzerindeki 6 simetri sinifi icin tanimlanan tam tamsayi operatoru
   `applyScaledMDab a b`nin, dogrudan graf Laplasyen sistemi `(I + L_{D(a,b)})`yi temsil eden
   `applyLapDab a b` operatorunun TUM `a b : Int` icin tam `2 * Qab(a, b)` olcekli sol ve sag
   tersi oldugu ilk ilkelerden kanitlanir (`Qab(a, b) = a*b + 4*a + 4*b + 12`).
2. `dab_opp_leaf_poly_eq` ve `dab_opp_leaf_always_neg`: `applyScaledMDab` ve agirlikli ic carpimdan
   turetilen karsi-yaprak `(l_u, l_v)` Sherman-Morrison payinin TUM `a b : Int` icin `P_lu_lv16(a, b)`
   polinomuna esit oldugu ve TUM `a, b >= 1` icin kesin negatif (`< 0`) oldugu kanitlanir.
3. `dab_v_lu_poly_eq`, `dab_u_lv_symmetry` ve `dab_heavier_hub_chord_strictly_dominates`:
   Merkez-karsi-yaprak `(v, l_u)` payinin `b^4` bas katsayisi `-(a + 4)*(a^3 - 6*a^2 - 71*a - 116)`
   olan 2-degiskenli `P_v_lu16(a, b)` polinomuna esit oldugu, `(u, l_v)` simetrisi ve
   `1 <= a < b` iken agir merkezden hafif yapraga eklenen `(v, l_u)` kirisinin `(u, l_v)` kirisine
   TUM `(x, d) : Nat x Nat` uzerinde kesin baskin (`P_u_lv16 < P_v_lu16`) oldugu kanitlanir.
4. `dab_desert_a5_to_12_forever_pos`: `a in {5..12}` icin TUM `t : Nat` (`b = a + t >= a`, sonsuza dek)
   uzerinde `smNum16 a (a + t) d_v_lu > 0` oldugu (hicbir `b` degerinde yeniden-giris olmadigi) kanitlanir.
5. `dab_a13_sharp_threshold_230_pos` ve `dab_a13_reentry_231_ray_neg`: `a = 13` asimptotik esiginde
   `b = 230` noktasinda paradoksun surdugu (`= 12318446336 > 0`, tekil sinir noktasi hesabi) ve TUM `t : Nat`
   icin `b = 231 + t` isininda hem `(v, l_u)` hem `(u, l_v)` paylarinin `< 0` oldugu kanitlanir.
6. `dab_true_min_reentry_n41_cone_neg`: Dengeli `D(20, 20)` (`n = 42`) sinirindan daha kucuk olan
   `D(19, 20)` (`n = 41`) ve onun 2-parametreli sonsuz konisi `D(19 + s, 20 + s + t)` (`s, t : Nat`)
   uzerinde tum kiris siniflarinin kesin negatif (`< 0`) oldugu evrensel olarak kanitlanir.
7. `cat9_hub_hub_nodal_resolvent_exact`, `cat9_hub_hub_paradox_for_a_ge_2`,
   `cat9_a1_leaf_leaf_nodal_resolvent_and_paradox` ve `cat9_symmetric_diam4_never_paradox_free`:
   Simetrik cap-4 tirtil agaclari `C(a, m, a)` (`n = 2*a + m + 3`) uzerinde 9-bilesenli tam Laplasyen
   sisteminde antisimetrik kirislerin merkez `w` ve `m` merkez yapragini sifir dugum duzleminde
   (`xw = lw1 = lwr = 0`) tuttugu; `a >= 2` iken `(u, v)` kirisinin, `a = 1` iken `(l_u, l_v)` kirisinin
   (`+8/605`) TUM `m : Nat` icin kesin paradokslu (`> 0`) oldugu (cap-4 simetrik tirtillarda
   yeniden-girisin imkansizligi) evrensel olarak kanitlanir.

NEYI KANITLAMAZ:
- Genel keyfi agaclarda `n x n` Sherman-Morrison iz ozdesligi genel matris cebiriyle degil,
  6-durumlu `D(a, b)` ve 9-durumlu `C(a, m, a)` blok-simetrik Laplasyen sistemleri uzerinde kanitlanmistir;
  `n = 3..18` (`205,046` etiketlenmemis agac) tam sayimi eslik eden C99 ve Python dogrulayicilarinda yapilmistir.
- `dab_a13_sharp_threshold_230_pos` tek bir sinir noktasinin (`a=13, b=230`) sabit aritmetik degerlendirmesidir;
  diger 14 teorem sonsuz `Nat` veya `Int` aileleri uzerinde evrenseldir (`decide` hic kullanilmamistir).
-/

namespace Konu12FriedkinJohnsenAsymmetricBivariateAndNodalSoundness

structure State6 where
  xu : Int
  xv : Int
  lu1 : Int
  lur : Int
  lv1 : Int
  lvr : Int
  deriving DecidableEq, Repr

def scale6 (c : Int) (s : State6) : State6 :=
  ⟨c * s.xu, c * s.xv, c * s.lu1, c * s.lur, c * s.lv1, c * s.lvr⟩

def Qab (a b : Int) : Int := a * b + 4 * a + 4 * b + 12

def applyLapDab (a b : Int) (x : State6) : State6 :=
  ⟨(a + 2) * x.xu - x.lu1 - (a - 1) * x.lur - x.xv,
   (b + 2) * x.xv - x.lv1 - (b - 1) * x.lvr - x.xu,
   2 * x.lu1 - x.xu,
   2 * x.lur - x.xu,
   2 * x.lv1 - x.xv,
   2 * x.lvr - x.xv⟩

def applyScaledMDab (a b : Int) (r : State6) : State6 :=
  let Q := Qab a b
  let R2u := 2 * r.xu + r.lu1 + (a - 1) * r.lur
  let R2v := 2 * r.xv + r.lv1 + (b - 1) * r.lvr
  let hu := (b + 4) * R2u + 2 * R2v
  let hv := 2 * R2u + (a + 4) * R2v
  ⟨2 * hu, 2 * hv, Q * r.lu1 + hu, Q * r.lur + hu, Q * r.lv1 + hv, Q * r.lvr + hv⟩

def dotDab (a b : Int) (x y : State6) : Int :=
  x.xu * y.xu + x.xv * y.xv +
  x.lu1 * y.lu1 + (a - 1) * x.lur * y.lur +
  x.lv1 * y.lv1 + (b - 1) * x.lvr * y.lvr

def smNum16 (a b : Int) (d : State6) : Int :=
  let Q := Qab a b
  let v1 := applyScaledMDab a b d
  let v2 := applyScaledMDab a b v1
  let al := dotDab a b d v1
  let be := dotDab a b v1 v1
  let ga := dotDab a b v1 v2
  (2 * Q + al) * (2 * ga - 2 * Q * be) - be * be

def d_v_lu : State6 := ⟨0, 1, -1, 0, 0, 0⟩
def d_u_lv : State6 := ⟨1, 0, 0, 0, -1, 0⟩
def d_lu_lv : State6 := ⟨0, 0, 1, 0, -1, 0⟩

def P_lu_lv16 (a b : Int) : Int :=
  -((4 * a^4 + 44 * a^3 + 177 * a^2 + 336 * a + 304) * b^4 +
    (44 * a^4 + 514 * a^3 + 2336 * a^2 + 5056 * a + 4448) * b^3 +
    (177 * a^4 + 2336 * a^3 + 12064 * a^2 + 28192 * a + 24368) * b^2 +
    (336 * a^4 + 5056 * a^3 + 28192 * a^2 + 67296 * a + 56832) * b +
    (304 * a^4 + 4448 * a^3 + 24368 * a^2 + 56832 * a + 46592))

def c4_vlu (a : Int) : Int := -(a + 4) * (a^3 - 6 * a^2 - 71 * a - 116)
def c3_vlu (a : Int) : Int := 128 * a^3 + 1280 * a^2 + 4320 * a + 5024
def c2_vlu (a : Int) : Int := 16 * a^4 + 256 * a^3 + 1440 * a^2 + 3968 * a + 4560
def c1_vlu (a : Int) : Int := -(256 * a^4 + 4096 * a^3 + 23040 * a^2 + 55296 * a + 48384)
def c0_vlu (a : Int) : Int := -(1024 * a^4 + 12288 * a^3 + 55296 * a^2 + 110592 * a + 82944)

def P_v_lu16 (a b : Int) : Int :=
  c4_vlu a * b^4 + c3_vlu a * b^3 + c2_vlu a * b^2 + c1_vlu a * b + c0_vlu a

private theorem nat_pow_nonneg (k : Nat) : ∀ n : Nat, (0 : Int) ≤ (k : Int)^n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_pow_nonneg k n
    have hk : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    simpa [Int.pow_succ] using Int.mul_nonneg ih hk

private theorem quartic_shift (c4 c3 c2 c1 c0 b0 t : Int) :
    c4 * (b0 + t)^4 + c3 * (b0 + t)^3 + c2 * (b0 + t)^2 + c1 * (b0 + t) + c0 =
    (c4 * b0^4 + c3 * b0^3 + c2 * b0^2 + c1 * b0 + c0) +
    t * (4 * c4 * b0^3 + 3 * c3 * b0^2 + 2 * c2 * b0 + c1) +
    t^2 * (6 * c4 * b0^2 + 3 * c3 * b0 + c2) +
    t^3 * (4 * c4 * b0 + c3) +
    t^4 * c4 := by grind

/-- 1) Ilk ilkelerden (I + L_{D(a,b)}) sol ters ozdesligi. -/
theorem dab_resolvent_left_inverse (a b : Int) (r : State6) :
    applyLapDab a b (applyScaledMDab a b r) = scale6 (2 * Qab a b) r := by
  cases r
  simp only [applyLapDab, applyScaledMDab, scale6, Qab, State6.mk.injEq]
  grind

/-- 2) Ilk ilkelerden (I + L_{D(a,b)}) sag ters ozdesligi. -/
theorem dab_resolvent_right_inverse (a b : Int) (x : State6) :
    applyScaledMDab a b (applyLapDab a b x) = scale6 (2 * Qab a b) x := by
  cases x
  simp only [applyLapDab, applyScaledMDab, scale6, Qab, State6.mk.injEq]
  grind

/-- 3) Karsi-yaprak (l_u, l_v) 2-degiskenli polinom esitligi. -/
theorem dab_opp_leaf_poly_eq (a b : Int) :
    smNum16 a b d_lu_lv = P_lu_lv16 a b := by
  unfold smNum16 P_lu_lv16 d_lu_lv applyScaledMDab dotDab Qab
  grind

/-- 4) Tum a, b >= 1 icin karsi-yaprak kirisi uyusmazligi kesin azaltir (< 0). -/
theorem dab_opp_leaf_always_neg (x y : Nat) :
    smNum16 ((x : Int) + 1) ((y : Int) + 1) d_lu_lv < 0 := by
  rw [dab_opp_leaf_poly_eq]
  unfold P_lu_lv16
  have hx0 : (0 : Int) ≤ (x : Int) := Int.natCast_nonneg x
  have hy0 : (0 : Int) ≤ (y : Int) := Int.natCast_nonneg y
  have ha2 : (0 : Int) ≤ ((x : Int) + 1)^2 := by
    have h : ((x : Int) + 1)^2 = (x : Int)^2 + 2 * (x : Int) + 1 := by grind
    have := nat_pow_nonneg x 2; omega
  have ha3 : (0 : Int) ≤ ((x : Int) + 1)^3 := by
    have h : ((x : Int) + 1)^3 = (x : Int)^3 + 3 * (x : Int)^2 + 3 * (x : Int) + 1 := by grind
    have := nat_pow_nonneg x 3; have := nat_pow_nonneg x 2; omega
  have ha4 : (0 : Int) ≤ ((x : Int) + 1)^4 := by
    have h : ((x : Int) + 1)^4 = (x : Int)^4 + 4 * (x : Int)^3 + 6 * (x : Int)^2 + 4 * (x : Int) + 1 := by grind
    have := nat_pow_nonneg x 4; have := nat_pow_nonneg x 3; have := nat_pow_nonneg x 2; omega
  have hb2 : (0 : Int) ≤ ((y : Int) + 1)^2 := by
    have h : ((y : Int) + 1)^2 = (y : Int)^2 + 2 * (y : Int) + 1 := by grind
    have := nat_pow_nonneg y 2; omega
  have hb3 : (0 : Int) ≤ ((y : Int) + 1)^3 := by
    have h : ((y : Int) + 1)^3 = (y : Int)^3 + 3 * (y : Int)^2 + 3 * (y : Int) + 1 := by grind
    have := nat_pow_nonneg y 3; have := nat_pow_nonneg y 2; omega
  have hb4 : (0 : Int) ≤ ((y : Int) + 1)^4 := by
    have h : ((y : Int) + 1)^4 = (y : Int)^4 + 4 * (y : Int)^3 + 6 * (y : Int)^2 + 4 * (y : Int) + 1 := by grind
    have := nat_pow_nonneg y 4; have := nat_pow_nonneg y 3; have := nat_pow_nonneg y 2; omega
  have hA4 : 0 ≤ 4 * ((x : Int) + 1)^4 + 44 * ((x : Int) + 1)^3 + 177 * ((x : Int) + 1)^2 + 336 * ((x : Int) + 1) + 304 := by omega
  have hA3 : 0 ≤ 44 * ((x : Int) + 1)^4 + 514 * ((x : Int) + 1)^3 + 2336 * ((x : Int) + 1)^2 + 5056 * ((x : Int) + 1) + 4448 := by omega
  have hA2 : 0 ≤ 177 * ((x : Int) + 1)^4 + 2336 * ((x : Int) + 1)^3 + 12064 * ((x : Int) + 1)^2 + 28192 * ((x : Int) + 1) + 24368 := by omega
  have hA1 : 0 ≤ 336 * ((x : Int) + 1)^4 + 5056 * ((x : Int) + 1)^3 + 28192 * ((x : Int) + 1)^2 + 67296 * ((x : Int) + 1) + 56832 := by omega
  have hA0 : 0 < 304 * ((x : Int) + 1)^4 + 4448 * ((x : Int) + 1)^3 + 24368 * ((x : Int) + 1)^2 + 56832 * ((x : Int) + 1) + 46592 := by omega
  have hm4 := Int.mul_nonneg hA4 hb4
  have hm3 := Int.mul_nonneg hA3 hb3
  have hm2 := Int.mul_nonneg hA2 hb2
  have hm1 := Int.mul_nonneg hA1 (by omega : (0 : Int) ≤ (y : Int) + 1)
  omega

/-- 5) Merkez-karsi-yaprak (v, l_u) 2-degiskenli polinom esitligi (kubik asimptot faktorlu). -/
theorem dab_v_lu_poly_eq (a b : Int) :
    smNum16 a b d_v_lu = P_v_lu16 a b := by
  unfold smNum16 P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu d_v_lu applyScaledMDab dotDab Qab
  grind

/-- 6) (u, l_v) ve (v, l_u) kiris simetrisi. -/
theorem dab_u_lv_symmetry (a b : Int) :
    smNum16 a b d_u_lv = P_v_lu16 b a := by
  unfold smNum16 P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu d_u_lv applyScaledMDab dotDab Qab
  grind

/-- 7) Agir-merkez baskinligi: 1 <= a < b iken P_u_lv16(a, b) < P_v_lu16(a, b). -/
theorem dab_heavier_hub_chord_strictly_dominates (x d : Nat) :
    smNum16 (1 + (x : Int)) (2 + (x : Int) + (d : Int)) d_u_lv <
    smNum16 (1 + (x : Int)) (2 + (x : Int) + (d : Int)) d_v_lu := by
  rw [dab_u_lv_symmetry, dab_v_lu_poly_eq]
  have harith : 2 + (x : Int) + (d : Int) = 1 + (x : Int) + ((d : Int) + 1) := by omega
  rw [harith]
  have h1 : P_v_lu16 (1 + (x : Int)) (1 + (x : Int) + ((d : Int) + 1)) =
      P_v_lu16 (1 + (x : Int)) (1 + (x : Int)) +
      ((d : Int) + 1) * (4 * c4_vlu (1 + (x : Int)) * (1 + (x : Int))^3 + 3 * c3_vlu (1 + (x : Int)) * (1 + (x : Int))^2 + 2 * c2_vlu (1 + (x : Int)) * (1 + (x : Int)) + c1_vlu (1 + (x : Int))) +
      ((d : Int) + 1)^2 * (6 * c4_vlu (1 + (x : Int)) * (1 + (x : Int))^2 + 3 * c3_vlu (1 + (x : Int)) * (1 + (x : Int)) + c2_vlu (1 + (x : Int))) +
      ((d : Int) + 1)^3 * (4 * c4_vlu (1 + (x : Int)) * (1 + (x : Int)) + c3_vlu (1 + (x : Int))) +
      ((d : Int) + 1)^4 * c4_vlu (1 + (x : Int)) := by
    unfold P_v_lu16; exact quartic_shift _ _ _ _ _ (1 + (x : Int)) ((d : Int) + 1)
  have h2 : P_v_lu16 (1 + (x : Int) + ((d : Int) + 1)) (1 + (x : Int)) =
      P_v_lu16 (1 + (x : Int)) (1 + (x : Int)) +
      ((d : Int) + 1) * (4 * c4_vlu (1 + (x : Int)) * (1 + (x : Int))^3 + 3 * c3_vlu (1 + (x : Int)) * (1 + (x : Int))^2 + 2 * c2_vlu (1 + (x : Int)) * (1 + (x : Int)) + c1_vlu (1 + (x : Int)) -
           (286800 + 358722 * (x : Int) + 166858 * (x : Int)^2 + 36372 * (x : Int)^3 + 3812 * (x : Int)^4 + 170 * (x : Int)^5 + 2 * (x : Int)^6)) +
      ((d : Int) + 1)^2 * (6 * c4_vlu (1 + (x : Int)) * (1 + (x : Int))^2 + 3 * c3_vlu (1 + (x : Int)) * (1 + (x : Int)) + c2_vlu (1 + (x : Int)) -
             (179361 + 166858 * (x : Int) + 54558 * (x : Int)^2 + 7624 * (x : Int)^3 + 425 * (x : Int)^4 + 6 * (x : Int)^5)) +
      ((d : Int) + 1)^3 * (4 * c4_vlu (1 + (x : Int)) * (1 + (x : Int)) + c3_vlu (1 + (x : Int)) -
             (35650 + 22636 * (x : Int) + 4632 * (x : Int)^2 + 340 * (x : Int)^3 + 6 * (x : Int)^4)) +
      ((d : Int) + 1)^4 * (c4_vlu (1 + (x : Int)) - (2225 + 820 * (x : Int) + 85 * (x : Int)^2 + 2 * (x : Int)^3)) := by
    unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
  have h_id : P_v_lu16 (1 + (x : Int)) (1 + (x : Int) + ((d : Int) + 1)) -
              P_v_lu16 (1 + (x : Int) + ((d : Int) + 1)) (1 + (x : Int)) =
      ((d : Int) + 1) * (286800 + 358722 * (x : Int) + 166858 * (x : Int)^2 + 36372 * (x : Int)^3 + 3812 * (x : Int)^4 + 170 * (x : Int)^5 + 2 * (x : Int)^6) +
      ((d : Int) + 1)^2 * (179361 + 166858 * (x : Int) + 54558 * (x : Int)^2 + 7624 * (x : Int)^3 + 425 * (x : Int)^4 + 6 * (x : Int)^5) +
      ((d : Int) + 1)^3 * (35650 + 22636 * (x : Int) + 4632 * (x : Int)^2 + 340 * (x : Int)^3 + 6 * (x : Int)^4) +
      ((d : Int) + 1)^4 * (2225 + 820 * (x : Int) + 85 * (x : Int)^2 + 2 * (x : Int)^3) := by
    rw [h1, h2]; grind
  have hx0 := Int.natCast_nonneg x
  have hx2 := nat_pow_nonneg x 2; have hx3 := nat_pow_nonneg x 3; have hx4 := nat_pow_nonneg x 4
  have hx5 := nat_pow_nonneg x 5; have hx6 := nat_pow_nonneg x 6
  have hd0 := Int.natCast_nonneg d
  have hd2 : (0 : Int) ≤ ((d : Int) + 1)^2 := by
    have h : ((d : Int) + 1)^2 = (d : Int)^2 + 2 * (d : Int) + 1 := by grind
    have := nat_pow_nonneg d 2; omega
  have hd3 : (0 : Int) ≤ ((d : Int) + 1)^3 := by
    have h : ((d : Int) + 1)^3 = (d : Int)^3 + 3 * (d : Int)^2 + 3 * (d : Int) + 1 := by grind
    have := nat_pow_nonneg d 3; have := nat_pow_nonneg d 2; omega
  have hd4 : (0 : Int) ≤ ((d : Int) + 1)^4 := by
    have h : ((d : Int) + 1)^4 = (d : Int)^4 + 4 * (d : Int)^3 + 6 * (d : Int)^2 + 4 * (d : Int) + 1 := by grind
    have := nat_pow_nonneg d 4; have := nat_pow_nonneg d 3; have := nat_pow_nonneg d 2; omega
  have hp1 : 0 < 286800 + 358722 * (x : Int) + 166858 * (x : Int)^2 + 36372 * (x : Int)^3 + 3812 * (x : Int)^4 + 170 * (x : Int)^5 + 2 * (x : Int)^6 := by omega
  have hp2 : 0 ≤ 179361 + 166858 * (x : Int) + 54558 * (x : Int)^2 + 7624 * (x : Int)^3 + 425 * (x : Int)^4 + 6 * (x : Int)^5 := by omega
  have hp3 : 0 ≤ 35650 + 22636 * (x : Int) + 4632 * (x : Int)^2 + 340 * (x : Int)^3 + 6 * (x : Int)^4 := by omega
  have hp4 : 0 ≤ 2225 + 820 * (x : Int) + 85 * (x : Int)^2 + 2 * (x : Int)^3 := by omega
  have ht1 : 0 < ((d : Int) + 1) * (286800 + 358722 * (x : Int) + 166858 * (x : Int)^2 + 36372 * (x : Int)^3 + 3812 * (x : Int)^4 + 170 * (x : Int)^5 + 2 * (x : Int)^6) :=
    Int.mul_pos (by omega) hp1
  have ht2 := Int.mul_nonneg hd2 hp2
  have ht3 := Int.mul_nonneg hd3 hp3
  have ht4 := Int.mul_nonneg hd4 hp4
  omega

/-- 8) a in {5..12} evrensel paradoks colu: TUM b = a + t (t : Nat, sonsuza dek) icin > 0. -/
theorem dab_desert_a5_to_12_forever_pos (a : Int)
    (ha : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12) (t : Nat) :
    0 < smNum16 a (a + (t : Int)) d_v_lu := by
  rw [dab_v_lu_poly_eq]
  have ht0 := Int.natCast_nonneg t
  have ht2 := nat_pow_nonneg t 2
  have ht3 := nat_pow_nonneg t 3
  have ht4 := nat_pow_nonneg t 4
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h : P_v_lu16 5 (5 + (t : Int)) = 2619376 + 7279936 * (t : Int) + 1891360 * (t : Int)^2 + 163904 * (t : Int)^3 + 4464 * (t : Int)^4 := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    omega
  · have h : P_v_lu16 6 (6 + (t : Int)) = 13982976 + 15436224 * (t : Int) + 3211056 * (t : Int)^2 + 234752 * (t : Int)^3 + 5420 * (t : Int)^4 := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    omega
  · have h : P_v_lu16 7 (7 + (t : Int)) = 39462268 + 28993104 * (t : Int) + 5032744 * (t : Int)^2 + 315600 * (t : Int)^3 + 6204 * (t : Int)^4 := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    omega
  · have h : P_v_lu16 8 (8 + (t : Int)) = 88016896 + 49666048 * (t : Int) + 7376080 * (t : Int)^2 + 400544 * (t : Int)^3 + 6672 * (t : Int)^4 := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    omega
  · have h : P_v_lu16 9 (9 + (t : Int)) = 170678016 + 78941952 * (t : Int) + 10187520 * (t : Int)^2 + 480512 * (t : Int)^3 + 6656 * (t : Int)^4 := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    omega
  · have h : P_v_lu16 10 (10 + (t : Int)) = 299428096 + 117646656 * (t : Int) + 13309360 * (t : Int)^2 + 542784 * (t : Int)^3 + 5964 * (t : Int)^4 := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    omega
  · have h : P_v_lu16 11 (11 + (t : Int)) = 485033116 + 165356944 * (t : Int) + 16444456 * (t : Int)^2 + 570512 * (t : Int)^3 + 4380 * (t : Int)^4 := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    omega
  · have h : P_v_lu16 12 (12 + (t : Int)) = 733494528 + 219636864 * (t : Int) + 19116624 * (t : Int)^2 + 542240 * (t : Int)^3 + 1664 * (t : Int)^4 := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    omega

/-- 9) a = 13 keskin sinir noktasi: b = 230 noktasinda hala paradokslu (> 0, tekil sinir noktasi hesabi). -/
theorem dab_a13_sharp_threshold_230_pos :
    smNum16 13 230 d_v_lu = 12318446336 ∧ 0 < smNum16 13 230 d_v_lu := by
  rw [dab_v_lu_poly_eq]
  have hv : P_v_lu16 13 230 = 12318446336 := rfl
  omega

/-- 10) a = 13 evrensel yeniden-giris isini: TUM b = 231 + t (t : Nat) icin < 0. -/
theorem dab_a13_reentry_231_ray_neg (t : Nat) :
    smNum16 13 (231 + (t : Int)) d_v_lu < 0 ∧
    smNum16 13 (231 + (t : Int)) d_u_lv < 0 := by
  have hv_pos := dab_heavier_hub_chord_strictly_dominates 12 (217 + t)
  have har1 : (1 : Int) + ((12 : Nat) : Int) = 13 := by omega
  have har2 : (2 : Int) + ((12 : Nat) : Int) + ((217 + t : Nat) : Int) = 231 + (t : Int) := by omega
  rw [har1, har2] at hv_pos
  have hv : smNum16 13 (231 + (t : Int)) d_v_lu < 0 := by
    rw [dab_v_lu_poly_eq]
    have h : P_v_lu16 13 (231 + (t : Int)) =
        -(17958081040 + 30670081088 * (t : Int) + 395254496 * (t : Int)^2 +
          1703232 * (t : Int)^3 + 2448 * (t : Int)^4) := by unfold P_v_lu16 c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    have ht0 := Int.natCast_nonneg t
    have ht2 := nat_pow_nonneg t 2
    have ht3 := nat_pow_nonneg t 3
    have ht4 := nat_pow_nonneg t 4
    omega
  exact ⟨hv, by omega⟩

/-- 11) Gercek en kucuk yeniden-giris n = 41 (D(19, 20)) ve 2-parametreli koni D(19+s, 20+s+t). -/
theorem dab_true_min_reentry_n41_cone_neg (s t : Nat) :
    smNum16 (19 + (s : Int)) (20 + (s : Int) + (t : Int)) d_v_lu < 0 ∧
    smNum16 (19 + (s : Int)) (20 + (s : Int) + (t : Int)) d_u_lv < 0 ∧
    smNum16 (19 + (s : Int)) (20 + (s : Int) + (t : Int)) d_lu_lv < 0 := by
  have hdom := dab_heavier_hub_chord_strictly_dominates (18 + s) t
  have ha : (1 : Int) + ((18 + s : Nat) : Int) = 19 + (s : Int) := by omega
  have hb : (2 : Int) + ((18 + s : Nat) : Int) + (t : Int) = 20 + (s : Int) + (t : Int) := by omega
  rw [ha, hb] at hdom
  have hopp := dab_opp_leaf_always_neg (18 + s) (19 + s + t)
  have ha2 : ((18 + s : Nat) : Int) + 1 = 19 + (s : Int) := by omega
  have hb2 : ((19 + s + t : Nat) : Int) + 1 = 20 + (s : Int) + (t : Int) := by omega
  rw [ha2, hb2] at hopp
  have hv : smNum16 (19 + (s : Int)) (20 + (s : Int) + (t : Int)) d_v_lu < 0 := by
    rw [dab_v_lu_poly_eq]
    have hsh : P_v_lu16 (19 + (s : Int)) (20 + (s : Int) + (t : Int)) =
        (c4_vlu (19 + (s : Int)) * (20 + (s : Int))^4 + c3_vlu (19 + (s : Int)) * (20 + (s : Int))^3 + c2_vlu (19 + (s : Int)) * (20 + (s : Int))^2 + c1_vlu (19 + (s : Int)) * (20 + (s : Int)) + c0_vlu (19 + (s : Int))) +
        (t : Int) * (4 * c4_vlu (19 + (s : Int)) * (20 + (s : Int))^3 + 3 * c3_vlu (19 + (s : Int)) * (20 + (s : Int))^2 + 2 * c2_vlu (19 + (s : Int)) * (20 + (s : Int)) + c1_vlu (19 + (s : Int))) +
        (t : Int)^2 * (6 * c4_vlu (19 + (s : Int)) * (20 + (s : Int))^2 + 3 * c3_vlu (19 + (s : Int)) * (20 + (s : Int)) + c2_vlu (19 + (s : Int))) +
        (t : Int)^3 * (4 * c4_vlu (19 + (s : Int)) * (20 + (s : Int)) + c3_vlu (19 + (s : Int))) +
        (t : Int)^4 * c4_vlu (19 + (s : Int)) := by
      unfold P_v_lu16; exact quartic_shift _ _ _ _ _ (20 + (s : Int)) (t : Int)
    have e0 : c4_vlu (19 + (s : Int)) * (20 + (s : Int))^4 + c3_vlu (19 + (s : Int)) * (20 + (s : Int))^3 + c2_vlu (19 + (s : Int)) * (20 + (s : Int))^2 + c1_vlu (19 + (s : Int)) * (20 + (s : Int)) + c0_vlu (19 + (s : Int)) =
        -(342959104 + 2406870016 * (s : Int) + 763360384 * (s : Int)^2 + 105171072 * (s : Int)^3 + 8053828 * (s : Int)^4 + 369308 * (s : Int)^5 + 10133 * (s : Int)^6 + 154 * (s : Int)^7 + (s : Int)^8) := by
      unfold c4_vlu c3_vlu c2_vlu c1_vlu c0_vlu; grind
    have e1 : 4 * c4_vlu (19 + (s : Int)) * (20 + (s : Int))^3 + 3 * c3_vlu (19 + (s : Int)) * (20 + (s : Int))^2 + 2 * c2_vlu (19 + (s : Int)) * (20 + (s : Int)) + c1_vlu (19 + (s : Int)) =
        -(556484608 + 608046336 * (s : Int) + 142161536 * (s : Int)^2 + 15266800 * (s : Int)^3 + 897504 * (s : Int)^4 + 29972 * (s : Int)^5 + 536 * (s : Int)^6 + 4 * (s : Int)^7) := by
      unfold c4_vlu c3_vlu c2_vlu c1_vlu; grind
    have e2 : 6 * c4_vlu (19 + (s : Int)) * (20 + (s : Int))^2 + 3 * c3_vlu (19 + (s : Int)) * (20 + (s : Int)) + c2_vlu (19 + (s : Int)) =
        -(88116608 + 52291200 * (s : Int) + 9104664 * (s : Int)^2 + 739960 * (s : Int)^3 + 31502 * (s : Int)^4 + 684 * (s : Int)^5 + 6 * (s : Int)^6) := by
      unfold c4_vlu c3_vlu c2_vlu; grind
    have e3 : 4 * c4_vlu (19 + (s : Int)) * (20 + (s : Int)) + c3_vlu (19 + (s : Int)) =
        -(4512384 + 1806192 * (s : Int) + 233024 * (s : Int)^2 + 13620 * (s : Int)^3 + 376 * (s : Int)^4 + 4 * (s : Int)^5) := by
      unfold c4_vlu c3_vlu; grind
    have e4 : c4_vlu (19 + (s : Int)) = -(74244 + 21260 * (s : Int) + 1957 * (s : Int)^2 + 74 * (s : Int)^3 + (s : Int)^4) := by
      unfold c4_vlu; grind
    rw [hsh, e0, e1, e2, e3, e4]
    have hs0 := Int.natCast_nonneg s
    have hs2 := nat_pow_nonneg s 2; have hs3 := nat_pow_nonneg s 3; have hs4 := nat_pow_nonneg s 4
    have hs5 := nat_pow_nonneg s 5; have hs6 := nat_pow_nonneg s 6; have hs7 := nat_pow_nonneg s 7; have hs8 := nat_pow_nonneg s 8
    have ht0 := Int.natCast_nonneg t
    have ht2 := nat_pow_nonneg t 2; have ht3 := nat_pow_nonneg t 3; have ht4 := nat_pow_nonneg t 4
    have q0 : 0 < 342959104 + 2406870016 * (s : Int) + 763360384 * (s : Int)^2 + 105171072 * (s : Int)^3 + 8053828 * (s : Int)^4 + 369308 * (s : Int)^5 + 10133 * (s : Int)^6 + 154 * (s : Int)^7 + (s : Int)^8 := by omega
    have q1 : (t : Int) * (-(556484608 + 608046336 * (s : Int) + 142161536 * (s : Int)^2 + 15266800 * (s : Int)^3 + 897504 * (s : Int)^4 + 29972 * (s : Int)^5 + 536 * (s : Int)^6 + 4 * (s : Int)^7)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos ht0 (by omega)
    have q2 : (t : Int)^2 * (-(88116608 + 52291200 * (s : Int) + 9104664 * (s : Int)^2 + 739960 * (s : Int)^3 + 31502 * (s : Int)^4 + 684 * (s : Int)^5 + 6 * (s : Int)^6)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos ht2 (by omega)
    have q3 : (t : Int)^3 * (-(4512384 + 1806192 * (s : Int) + 233024 * (s : Int)^2 + 13620 * (s : Int)^3 + 376 * (s : Int)^4 + 4 * (s : Int)^5)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos ht3 (by omega)
    have q4 : (t : Int)^4 * (-(74244 + 21260 * (s : Int) + 1957 * (s : Int)^2 + 74 * (s : Int)^3 + (s : Int)^4)) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos ht4 (by omega)
    omega
  exact ⟨hv, by omega, hopp⟩

/-- Bolum B: Simetrik Cap-4 Tirtil Agaclari C(a, m, a) 9-Durumlu Nodal Ayrisma -/
structure State9 where
  xu : Int
  xw : Int
  xv : Int
  lu1 : Int
  lur : Int
  lw1 : Int
  lwr : Int
  lv1 : Int
  lvr : Int
  deriving DecidableEq, Repr

def scale9 (c : Int) (s : State9) : State9 :=
  ⟨c * s.xu, c * s.xw, c * s.xv, c * s.lu1, c * s.lur, c * s.lw1, c * s.lwr, c * s.lv1, c * s.lvr⟩

def applyLapCat9 (a m : Int) (x : State9) : State9 :=
  ⟨(a + 2) * x.xu - x.lu1 - (a - 1) * x.lur - x.xw,
   (m + 3) * x.xw - x.xu - x.xv - x.lw1 - (m - 1) * x.lwr,
   (a + 2) * x.xv - x.lv1 - (a - 1) * x.lvr - x.xw,
   2 * x.lu1 - x.xu,
   2 * x.lur - x.xu,
   2 * x.lw1 - x.xw,
   2 * x.lwr - x.xw,
   2 * x.lv1 - x.xv,
   2 * x.lvr - x.xv⟩

def dotCat9 (a m : Int) (x y : State9) : Int :=
  x.xu * y.xu + x.xw * y.xw + x.xv * y.xv +
  x.lu1 * y.lu1 + (a - 1) * x.lur * y.lur +
  x.lw1 * y.lw1 + (m - 1) * x.lwr * y.lwr +
  x.lv1 * y.lv1 + (a - 1) * x.lvr * y.lvr

def smNumFromChain9 (a m S : Int) (d v1 v2 : State9) : Int :=
  let al := dotCat9 a m d v1
  let be := dotCat9 a m v1 v1
  let ga := dotCat9 a m v1 v2
  (S + al) * (2 * ga - S * be) - be * be

def d_cat_uv : State9 := ⟨1, 0, -1, 0, 0, 0, 0, 0, 0⟩
def v1_cat_uv : State9 := ⟨4, 0, -4, 2, 2, 0, 0, -2, -2⟩
def v2_cat_uv (a : Int) : State9 :=
  ⟨4 * (a + 4), 0, -4 * (a + 4), 4 * (a + 4), 4 * (a + 4), 0, 0, -4 * (a + 4), -4 * (a + 4)⟩

/-- 12) C(a, m, a) merkez-merkez (u, v) kirisi icin m'den bagimsiz nodal sifir-duzlem tam cozumleri. -/
theorem cat9_hub_hub_nodal_resolvent_exact (a m : Int) :
    applyLapCat9 a m v1_cat_uv = scale9 (2 * (a + 4)) d_cat_uv ∧
    applyLapCat9 a m (v2_cat_uv a) = scale9 (2 * (a + 4)) v1_cat_uv ∧
    v1_cat_uv.xw = 0 ∧ (v2_cat_uv a).xw = 0 := by
  simp only [applyLapCat9, v1_cat_uv, v2_cat_uv, d_cat_uv, scale9, State9.mk.injEq]
  grind

/-- 13) C(a, m, a) uzerinde a = k + 2 >= 2 ve TUM m : Nat icin (u, v) kirisi kesin paradoksludur (> 0). -/
theorem cat9_hub_hub_paradox_for_a_ge_2 (k m : Nat) :
    0 < smNumFromChain9 ((k : Int) + 2) (m : Int) (2 * (((k : Int) + 2) + 4)) d_cat_uv v1_cat_uv (v2_cat_uv ((k : Int) + 2)) := by
  have hid : smNumFromChain9 ((k : Int) + 2) (m : Int) (2 * (((k : Int) + 2) + 4)) d_cat_uv v1_cat_uv (v2_cat_uv ((k : Int) + 2)) =
      32 * ((k : Int)^3 + 16 * (k : Int)^2 + 68 * (k : Int) + 48) := by
    unfold smNumFromChain9 d_cat_uv v1_cat_uv v2_cat_uv dotCat9
    grind
  rw [hid]
  have hk0 := Int.natCast_nonneg k
  have hk2 := nat_pow_nonneg k 2
  have hk3 := nat_pow_nonneg k 3
  omega

def d_cat_lulv : State9 := ⟨0, 0, 0, 1, 0, 0, 0, -1, 0⟩
def v1_cat1_lulv : State9 := ⟨2, 0, -2, 6, 1, 0, 0, -6, -1⟩
def v2_cat1_lulv : State9 := ⟨20, 0, -20, 40, 15, 0, 0, -40, -15⟩

/-- 14) C(1, m, 1) uzerinde TUM m : Nat icin (l_u, l_v) kirisi +8/605 > 0 kesin paradoksludur. -/
theorem cat9_a1_leaf_leaf_nodal_resolvent_and_paradox (m : Nat) :
    applyLapCat9 1 (m : Int) v1_cat1_lulv = scale9 10 d_cat_lulv ∧
    applyLapCat9 1 (m : Int) v2_cat1_lulv = scale9 10 v1_cat1_lulv ∧
    smNumFromChain9 1 (m : Int) 10 d_cat_lulv v1_cat1_lulv v2_cat1_lulv = 640 ∧
    (10 + dotCat9 1 (m : Int) d_cat_lulv v1_cat1_lulv)^2 * 10^2 = 48400 ∧
    640 * 605 = 8 * 48400 := by
  simp only [applyLapCat9, v1_cat1_lulv, v2_cat1_lulv, d_cat_lulv, scale9, smNumFromChain9, dotCat9, State9.mk.injEq]
  grind

/-- 15) Ana Cap-4 Teoremi: Hicbir simetrik tirtil C(a+1, m, a+1) (a, m : Nat) paradokssuz degildir. -/
theorem cat9_symmetric_diam4_never_paradox_free (a m : Nat) :
    ∃ (S : Int) (d v1 v2 : State9), 0 < S ∧
      applyLapCat9 ((a : Int) + 1) (m : Int) v1 = scale9 S d ∧
      applyLapCat9 ((a : Int) + 1) (m : Int) v2 = scale9 S v1 ∧
      0 < smNumFromChain9 ((a : Int) + 1) (m : Int) S d v1 v2 := by
  cases a with
  | zero =>
    have har0 : (((0 : Nat) : Int) + 1) = 1 := rfl
    rw [har0]
    have h1 := cat9_a1_leaf_leaf_nodal_resolvent_and_paradox m
    have hp0 : 0 < smNumFromChain9 1 (m : Int) 10 d_cat_lulv v1_cat1_lulv v2_cat1_lulv := by
      rw [h1.2.2.1]; omega
    exact ⟨10, d_cat_lulv, v1_cat1_lulv, v2_cat1_lulv, by omega, h1.1, h1.2.1, hp0⟩
  | succ k =>
    have har : (((k + 1 : Nat) : Int) + 1) = (k : Int) + 2 := by omega
    rw [har]
    have hr := cat9_hub_hub_nodal_resolvent_exact ((k : Int) + 2) (m : Int)
    have hp := cat9_hub_hub_paradox_for_a_ge_2 k m
    have hs : 0 < 2 * (((k : Int) + 2) + 4) := by have := Int.natCast_nonneg k; omega
    exact ⟨2 * (((k : Int) + 2) + 4), d_cat_uv, v1_cat_uv, v2_cat_uv ((k : Int) + 2), hs, hr.1, hr.2.1, hp⟩

#print axioms dab_resolvent_left_inverse
#print axioms dab_resolvent_right_inverse
#print axioms dab_opp_leaf_poly_eq
#print axioms dab_opp_leaf_always_neg
#print axioms dab_v_lu_poly_eq
#print axioms dab_u_lv_symmetry
#print axioms dab_heavier_hub_chord_strictly_dominates
#print axioms dab_desert_a5_to_12_forever_pos
#print axioms dab_a13_sharp_threshold_230_pos
#print axioms dab_a13_reentry_231_ray_neg
#print axioms dab_true_min_reentry_n41_cone_neg
#print axioms cat9_hub_hub_nodal_resolvent_exact
#print axioms cat9_hub_hub_paradox_for_a_ge_2
#print axioms cat9_a1_leaf_leaf_nodal_resolvent_and_paradox
#print axioms cat9_symmetric_diam4_never_paradox_free

end Konu12FriedkinJohnsenAsymmetricBivariateAndNodalSoundness
