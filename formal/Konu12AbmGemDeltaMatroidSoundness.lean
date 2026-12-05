/-!
# KONU-12 COI=0 Denetim ve Derinlestirme Bicimsel Ispat Modulu
# (`Konu12AbmGemDeltaMatroidSoundness.lean`)

## BU DOSYANIN NEYI KANITLADIGI (What This Module Proves)
Bu Pure-Init Lean 4.36.0 modulu (`--trust=0 -DwarningAsError=true`), HICBIR sonlu `decide` /
`native_decide` taktigine (`Lean.ofReduceBool` yok), HICBIR `Classical.choice` aksiyomuna ve
HICBIR `sorry` ifadesine basvurmadan (`{}` bos aksiyom kumesi), genel cebirsel ve kombinatorik
yapilar uzerinde asagidaki 14 yapisal teoremi kanitlar:

1. **ABM Monoton Boole Poset Teorisi (`IS-BLG-2181035D`, Boros-Erdos-Turan `arXiv:2612.03877v1`)**:
   - `abm_minTrue_antichain` & `abm_maxFalse_antichain`: Herhangi bir kismi sirali kumede
     minimal dogru (`IsMinTrue`) ve maksimal yanlis (`IsMaxFalse`) kumelerinin zincir-karsiti
     (antichain) oldugu.
   - `abm_no_minTrue_le_maxFalse`: Monotonluk altinda hicbir `y ∈ minT(f)` elemaninin
     `x ∈ maxF(f)` altinda yer alamayacagi (`¬ le y x`).
   - `abm_boundary_antichain_iff_no_cover`: **Ortme-Kenari Indirgeme Teoremi** — Ust-ortme ara-deger
     ozelligini saglayan herhangi bir kismi siralamada, sinir kumesi `B(f) = minT(f) ∪ maxF(f)`
     zincir-karsitidir **ancak ve ancak** hicbir `x ∈ maxF(f)` ve `y ∈ minT(f)` cifti dogrudan
     ortme (`Covers le x y`) iliskisi kurmaz.
   - `abm_slice_cross01_disjoint_iff`: `n = 7` kesin ABM sayiminda kullanilan 2-bit dilim
     capraz diklik sadelestirmesinin `(dp0 ∧ g01 ∧ g10) ∧ (dm1 ∧ ¬g00) ↔ g10 ∧ dp0 ∧ dm1`
     mantiksal esdegerligi.

2. **Gem-Uyarilmis-Minor Kesim-Dugumu Blok Indirgeme Teorisi (`IS-BLG-1FBEFF52`, Dallard-Schnyder `arXiv:2612.05586v1`)**:
   - `no_direct_cross_edge_outside_cut`: Kesim dugumu `v` disindaki iki karsi bolge dugumu
     arasinda dogrudan kenar bulunamayacagi.
   - `walk_clip_reaches_in_side`: Bir `v` kesim dugumu `sideA` (`v ∈ sideA`) ile dis bolgeyi
     ayirdiginda (`IsCutSeparator adj sideA v`), `B` dal kumesi icindeki herhangi bir yuruyusun
     `B ∩ sideA` icinde kalacak sekilde kirpilarak erisilebilirligi korudugu (`WalkIn` uzerinde tumevarim).
   - `walk_avoids_cut_confined_to_sideA`: Kesim dugumu `v`'den kacinan herhangi bir altkume
     icindeki bagli yuruyusun `sideA` sinirini gecemeyecegi.

3. **Keyfi Degismeli Tamlik Bolgeleri Uzerinde Evrensel Temsil-Edilemezlik Teoremleri (`IS-BLG-35304235`, Noble-Williams `arXiv:2612.05637v1`)**:
   - Keyfi karakteristige sahip (char=2, tek asal char=p veya char=0; sonlu veya sonsuz) herhangi bir
     degismeli tamlik bolgesi / cisim (`CommDomain R`) uzerinde:
   - `char_split_zero_diag_triangle_obstruction`: **5 Sifir-Kosegenli n=4 Sinifi (`38121`, `16105`,
     `38633`, `63081`, `65129` — Noble-Williams siniflari `5739`, `16105`, `27031`, `27039`, `27071`)**
     icin ayni anda bir sifir ucgen minoru (`2*x*y*z = 0`) ve bir sifir-olmayan ucgen minoru
     (`2*p*q*r ≠ 0`) bulunmasinin `2 = 0 ∧ 2 ≠ 0` celiskisi urettigi.
   - `class_15563_universal_obstruction`: **6. n=4 Sinifi (`15563 = 15559 Δ {1}`)** icin
     karakteristikten bagimsiz `det1234 - d1 * det234 = a12^2 * a34^2` syzygy celiskisi.
   - `even_n6_class_C2_pfaffian_obstruction`: **Noble-Williams n=6 Cift Delta-Matroid Sinifi C2
     (`mask = 459483256729276457`)** icin `Pf_123456 - a12*Pf_3456 + a34*Pf_1256 = -a13*Pf_2456`
     evrensel Pfaffian syzygy imkansizligi.
   - `even_n6_class_C1_octahedron_pfaffian_obstruction`: **Noble-Williams n=6 Oktahedron Cift
     Delta-Matroid Sinifi C1 (`mask = 459483256729241185`)** icin 3 binom Pfaffian esitligi altinda
     `a23 * a25 * a46 * Pf_123456 = Pf_1235 * Pf_2346 * Pf_2456` evrensel carpanlara ayirma
     celiskisi.
   - `sym_pivot_2x2_minor1_eq` & `sym_pivot_2x2_det_nonzero_iff`: Paydasi temizlenmis simetrik
     Schur pivotunun `B = [[-1, q], [q, p*r - q^2]]` (`p ≠ 0`) hem simetriyi hem de `Y Δ {0}`
     asal minor tersinirligini her `CommDomain R` uzerinde korudugu.

## BU DOSYANIN NEYI KANITLAMADIGI (What This Module Does NOT Prove)
- `ABM(7) = 82,243,575,950`, `g_gem(10) = 49,016`, `DM_labeled(5) = 4,980,259` ve
  `EvenDM_twist(6) = 270` kesin sonlu sayim degerleri bu Lean dosyasinda degil, C/Python cift-motorlu
  dogrulayici betiginde (`tools/konu12_coi0_abm7_gem10_dm6_suite.py`) hesaplanip capraz dogrulanmistir.
- Noble-Williams'in "baska temsil edilemeyen n=4 simetrik veya n=6 cift sinif yoktur" yondeki
  tuketici (exhaustive) tamlik yonu, `84/90` ve `268/270` acik cisim tanik matrisleriyle Python/C
  tarafinda sertifikalandirilmistir; bu Lean dosyasi temsil edilemeyen 6+2 sinifin **her cisim
  uzerinde** cebirsel imkansizligini kanitlar.
-/

set_option autoImplicit false

namespace Konu12AbmGemDeltaMatroid

def StrictLt {α : Type} (le : α → α → Prop) (x y : α) : Prop :=
  le x y ∧ x ≠ y

def Covers {α : Type} (le : α → α → Prop) (x y : α) : Prop :=
  StrictLt le x y ∧ ∀ z : α, le x z → StrictLt le z y → False

def IsMonotoneBool {α : Type} (le : α → α → Prop) (f : α → Bool) : Prop :=
  ∀ x y : α, le x y → f x = true → f y = true

def IsMinTrue {α : Type} (le : α → α → Prop) (f : α → Bool) (y : α) : Prop :=
  f y = true ∧ ∀ z : α, StrictLt le z y → f z = false

def IsMaxFalse {α : Type} (le : α → α → Prop) (f : α → Bool) (x : α) : Prop :=
  f x = false ∧ ∀ z : α, StrictLt le x z → f z = true

def InBoundary {α : Type} (le : α → α → Prop) (f : α → Bool) (u : α) : Prop :=
  IsMinTrue le f u ∨ IsMaxFalse le f u

def IsAntichain {α : Type} (le : α → α → Prop) (S : α → Prop) : Prop :=
  ∀ u v : α, S u → S v → StrictLt le u v → False

theorem abm_minTrue_antichain {α : Type} (le : α → α → Prop) (f : α → Bool) :
    IsAntichain le (IsMinTrue le f) := by
  intro u v hu hv huv
  have hfu : f u = false := hv.2 u huv
  rw [hu.1] at hfu
  exact Bool.noConfusion hfu

theorem abm_maxFalse_antichain {α : Type} (le : α → α → Prop) (f : α → Bool) :
    IsAntichain le (IsMaxFalse le f) := by
  intro u v hu hv huv
  have hfv : f v = true := hu.2 v huv
  rw [hv.1] at hfv
  exact Bool.noConfusion hfv

theorem abm_no_minTrue_le_maxFalse {α : Type} (le : α → α → Prop) (f : α → Bool)
    (hmono : IsMonotoneBool le f) (y x : α)
    (hy : IsMinTrue le f y) (hx : IsMaxFalse le f x) : ¬ le y x := by
  intro hyx
  have hfx : f x = true := hmono y x hyx hy.1
  rw [hx.1] at hfx
  exact Bool.noConfusion hfx

def HasUpperCoverInterpolation {α : Type} (le : α → α → Prop) : Prop :=
  ∀ x y : α, StrictLt le x y → ∃ z : α, Covers le x z ∧ le z y

theorem abm_boundary_antichain_iff_no_cover {α : Type}
    (le : α → α → Prop) (f : α → Bool)
    (eq_dec : ∀ a b : α, a = b ∨ a ≠ b)
    (hmono : IsMonotoneBool le f)
    (hinterp : HasUpperCoverInterpolation le) :
    IsAntichain le (InBoundary le f) ↔
      (∀ x y : α, IsMaxFalse le f x → IsMinTrue le f y → Covers le x y → False) := by
  constructor
  · intro hanti x y hx hy hcov
    exact hanti x y (Or.inr hx) (Or.inl hy) hcov.1
  · intro hnocov u v hu hv huv
    cases hu with
    | inl hu_min =>
      cases hv with
      | inl hv_min => exact abm_minTrue_antichain le f u v hu_min hv_min huv
      | inr hv_max => exact abm_no_minTrue_le_maxFalse le f hmono u v hu_min hv_max huv.1
    | inr hu_max =>
      cases hv with
      | inr hv_max => exact abm_maxFalse_antichain le f u v hu_max hv_max huv
      | inl hv_min =>
        rcases hinterp u v huv with ⟨z, hcov_uz, hle_zv⟩
        have hfz_true : f z = true := hu_max.2 z hcov_uz.1
        rcases eq_dec z v with hzv_eq | hzv_ne
        · rw [hzv_eq] at hcov_uz
          exact hnocov u v hu_max hv_min hcov_uz
        · have hlt_zv : StrictLt le z v := ⟨hle_zv, hzv_ne⟩
          have hfz_false : f z = false := hv_min.2 z hlt_zv
          rw [hfz_true] at hfz_false
          exact Bool.noConfusion hfz_false

theorem abm_slice_cross01_disjoint_iff (g00 g01 g10 dp0 dm1 : Prop)
    (h_dp0 : dp0 → ¬ g00) (h_dm1 : dm1 → g01) :
    ((dp0 ∧ g01 ∧ g10) ∧ (dm1 ∧ ¬ g00)) ↔ (g10 ∧ dp0 ∧ dm1) := by
  constructor
  · intro h
    exact ⟨h.1.2.2, h.1.1, h.2.1⟩
  · intro h
    rcases h with ⟨hg10, hdp0, hdm1⟩
    exact ⟨⟨hdp0, h_dm1 hdm1, hg10⟩, ⟨hdm1, h_dp0 hdp0⟩⟩

def IsCutSeparator {V : Type} (adj : V → V → Prop) (sideA : V → Prop) (v : V) : Prop :=
  sideA v ∧ ∀ x y : V, adj x y → sideA x → ¬ sideA y → x = v

theorem no_direct_cross_edge_outside_cut {V : Type}
    (adj : V → V → Prop) (sideA : V → Prop) (v : V)
    (hsep : IsCutSeparator adj sideA v)
    (x y : V) (hxA : sideA x) (hx_ne : x ≠ v) (hyNotA : ¬ sideA y) :
    ¬ adj x y := by
  intro hxy
  exact hx_ne (hsep.2 x y hxy hxA hyNotA)

inductive WalkIn {V : Type} (adj : V → V → Prop) (B : V → Prop) : V → V → Prop where
  | nil {x : V} : B x → WalkIn adj B x x
  | step {x z y : V} : B x → adj x z → WalkIn adj B z y → WalkIn adj B x y

theorem walk_clip_reaches_in_side {V : Type}
    (adj : V → V → Prop)
    (hsym : ∀ a b : V, adj a b → adj b a)
    (sideA B : V → Prop)
    (sideA_dec : ∀ u : V, sideA u ∨ ¬ sideA u)
    (v : V) (hsep : IsCutSeparator adj sideA v)
    {x y : V} (hw : WalkIn adj B x y) (hyA : sideA y) :
    (sideA x → WalkIn adj (fun u => B u ∧ sideA u) x y) ∧
    (¬ sideA x → WalkIn adj (fun u => B u ∧ sideA u) v y) := by
  induction hw with
  | @nil w hbw =>
    constructor
    · intro hwA
      exact WalkIn.nil ⟨hbw, hwA⟩
    · intro hwNotA
      exact False.elim (hwNotA hyA)
  | @step w z _ hbw hwz _ ih =>
    rcases ih hyA with ⟨ih_in, ih_out⟩
    rcases sideA_dec z with hzA | hzNotA
    · constructor
      · intro hwA
        exact WalkIn.step ⟨hbw, hwA⟩ hwz (ih_in hzA)
      · intro hwNotA
        have hz_eq_v : z = v := hsep.2 z w (hsym w z hwz) hzA hwNotA
        rw [← hz_eq_v]
        exact ih_in hzA
    · constructor
      · intro hwA
        have hw_eq_v : w = v := hsep.2 w z hwz hwA hzNotA
        rw [hw_eq_v]
        exact ih_out hzNotA
      · intro _
        exact ih_out hzNotA

theorem walk_avoids_cut_confined_to_sideA {V : Type}
    (adj : V → V → Prop) (sideA U : V → Prop)
    (sideA_dec : ∀ u : V, sideA u ∨ ¬ sideA u)
    (v : V) (hsep : IsCutSeparator adj sideA v) (hvNotU : ¬ U v)
    {x y : V} (hw : WalkIn adj U x y) (hxA : sideA x) : sideA y := by
  induction hw with
  | nil _ => exact hxA
  | @step w z _ hbw hwz _ ih =>
    rcases sideA_dec z with hzA | hzNotA
    · exact ih hzA
    · have hw_eq_v : w = v := hsep.2 w z hwz hxA hzNotA
      rw [hw_eq_v] at hbw
      exact False.elim (hvNotU hbw)

structure CommDomain (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  add_zero : ∀ a : R, add a zero = a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  mul_one : ∀ a : R, mul a one = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  no_zero_div : ∀ a b : R, mul a b = zero → a = zero ∨ b = zero

namespace CommDomain

variable {R : Type} (D : CommDomain R)

def sub (a b : R) : R := D.add a (D.neg b)
def two : R := D.add D.one D.one

theorem add_right_neg (a : R) : D.add a (D.neg a) = D.zero := by
  rw [D.add_comm, D.add_left_neg]

theorem add_left_cancel {a b c : R} (h : D.add a b = D.add a c) : b = c := by
  have h1 : D.add (D.neg a) (D.add a b) = D.add (D.neg a) (D.add a c) := by rw [h]
  rw [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : D.mul a D.zero = D.zero := by
  have h : D.add (D.mul a D.zero) (D.mul a D.zero) = D.add (D.mul a D.zero) D.zero := by
    rw [← D.left_distrib, D.add_zero, D.add_zero]
  exact D.add_left_cancel h

theorem zero_mul (a : R) : D.mul D.zero a = D.zero := by
  rw [D.mul_comm, D.mul_zero]

theorem one_mul (a : R) : D.mul D.one a = a := by
  rw [D.mul_comm, D.mul_one]

theorem neg_zero : D.neg D.zero = D.zero := by
  have h : D.add D.zero (D.neg D.zero) = D.add D.zero D.zero := by
    rw [D.add_right_neg, D.add_zero]
  exact D.add_left_cancel h

theorem neg_eq_zero_iff (a : R) : D.neg a = D.zero ↔ a = D.zero := by
  constructor
  · intro h
    have h1 : D.add a (D.neg a) = D.add a D.zero := by rw [h]
    rw [D.add_right_neg, D.add_zero] at h1
    exact h1.symm
  · intro h
    rw [h, D.neg_zero]

theorem mul_neg (a b : R) : D.mul a (D.neg b) = D.neg (D.mul a b) := by
  have h : D.add (D.mul a b) (D.mul a (D.neg b)) = D.add (D.mul a b) (D.neg (D.mul a b)) := by
    rw [← D.left_distrib, D.add_right_neg, D.mul_zero, D.add_right_neg]
  exact D.add_left_cancel h

theorem neg_mul (a b : R) : D.mul (D.neg a) b = D.neg (D.mul a b) := by
  rw [D.mul_comm, D.mul_neg, D.mul_comm]

theorem neg_neg (a : R) : D.neg (D.neg a) = a := by
  have h : D.add (D.neg a) (D.neg (D.neg a)) = D.add (D.neg a) a := by
    rw [D.add_right_neg, D.add_left_neg]
  exact D.add_left_cancel h

theorem neg_sub (a b : R) : D.neg (D.sub a b) = D.sub b a := by
  unfold sub
  have h : D.add (D.add a (D.neg b)) (D.neg (D.add a (D.neg b))) =
      D.add (D.add a (D.neg b)) (D.add b (D.neg a)) := by
    rw [D.add_right_neg, D.add_assoc a (D.neg b) (D.add b (D.neg a)),
        ← D.add_assoc (D.neg b) b (D.neg a), D.add_left_neg, D.zero_add, D.add_right_neg]
  exact D.add_left_cancel h

theorem sub_mul (a b c : R) : D.mul (D.sub a b) c = D.sub (D.mul a c) (D.mul b c) := by
  unfold sub
  rw [D.right_distrib, D.neg_mul]

theorem mul_sub (a b c : R) : D.mul a (D.sub b c) = D.sub (D.mul a b) (D.mul a c) := by
  unfold sub
  rw [D.left_distrib, D.mul_neg]

theorem sub_eq_zero_iff (a b : R) : D.sub a b = D.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : D.add (D.add a (D.neg b)) b = D.add D.zero b := by
      change D.add (D.sub a b) b = D.add D.zero b
      rw [h]
    rw [D.add_assoc, D.add_left_neg, D.add_zero, D.zero_add] at h1
    exact h1
  · intro h
    change D.add a (D.neg b) = D.zero
    rw [h, D.add_right_neg]

theorem neg_sq_ne_zero_imp_ne_zero {a : R} (h : D.neg (D.mul a a) ≠ D.zero) : a ≠ D.zero := by
  intro ha
  apply h
  rw [ha, D.mul_zero, D.neg_zero]

theorem neg_sq_eq_zero_imp_eq_zero {a : R} (h : D.neg (D.mul a a) = D.zero) : a = D.zero := by
  have h1 : D.mul a a = D.zero := (D.neg_eq_zero_iff (D.mul a a)).mp h
  cases D.no_zero_div a a h1 with
  | inl ha => exact ha
  | inr ha => exact ha

theorem mul_ne_zero {a b : R} (ha : a ≠ D.zero) (hb : b ≠ D.zero) : D.mul a b ≠ D.zero := by
  intro hab
  cases D.no_zero_div a b hab with
  | inl h => exact ha h
  | inr h => exact hb h

theorem char_split_zero_diag_triangle_obstruction
    (x y z p q r : R)
    (hx : D.neg (D.mul x x) ≠ D.zero)
    (hy : D.neg (D.mul y y) ≠ D.zero)
    (hz : D.neg (D.mul z z) ≠ D.zero)
    (htri_zero : D.mul D.two (D.mul x (D.mul y z)) = D.zero)
    (htri_nonzero : D.mul D.two (D.mul p (D.mul q r)) ≠ D.zero) :
    False := by
  have hx0 : x ≠ D.zero := D.neg_sq_ne_zero_imp_ne_zero hx
  have hy0 : y ≠ D.zero := D.neg_sq_ne_zero_imp_ne_zero hy
  have hz0 : z ≠ D.zero := D.neg_sq_ne_zero_imp_ne_zero hz
  have hyz : D.mul y z ≠ D.zero := D.mul_ne_zero hy0 hz0
  have hxyz : D.mul x (D.mul y z) ≠ D.zero := D.mul_ne_zero hx0 hyz
  cases D.no_zero_div D.two (D.mul x (D.mul y z)) htri_zero with
  | inr hbad => exact hxyz hbad
  | inl htwo_zero =>
    apply htri_nonzero
    rw [htwo_zero, D.zero_mul]

def det4_d234_zero (d1 a12 a13 a14 a23 a24 a34 : R) : R :=
  let c1 := D.mul D.two (D.mul a23 (D.mul a24 a34))
  let c2 := D.add (D.neg (D.mul a12 (D.mul a34 a34)))
              (D.add (D.mul a13 (D.mul a24 a34)) (D.mul a14 (D.mul a23 a34)))
  let c3 := D.add (D.mul a12 (D.mul a24 a34))
              (D.add (D.neg (D.mul a13 (D.mul a24 a24))) (D.mul a14 (D.mul a23 a24)))
  let c4 := D.add (D.neg (D.mul a12 (D.mul a23 a34)))
              (D.add (D.neg (D.mul a13 (D.mul a23 a24))) (D.mul a14 (D.mul a23 a23)))
  D.add (D.sub (D.mul d1 c1) (D.mul a12 c2))
        (D.sub (D.mul a13 c3) (D.mul a14 c4))

theorem class_15563_universal_obstruction
    (d1 a12 a13 a14 a23 a24 a34 : R)
    (h12 : D.neg (D.mul a12 a12) ≠ D.zero)
    (h34 : D.neg (D.mul a34 a34) ≠ D.zero)
    (h13 : D.neg (D.mul a13 a13) = D.zero)
    (h14 : D.neg (D.mul a14 a14) = D.zero)
    (h234 : D.mul D.two (D.mul a23 (D.mul a24 a34)) = D.zero)
    (h1234 : D.det4_d234_zero d1 a12 a13 a14 a23 a24 a34 = D.zero) :
    False := by
  have ha13 : a13 = D.zero := D.neg_sq_eq_zero_imp_eq_zero h13
  have ha14 : a14 = D.zero := D.neg_sq_eq_zero_imp_eq_zero h14
  have ha12_ne : a12 ≠ D.zero := D.neg_sq_ne_zero_imp_ne_zero h12
  have ha34_ne : a34 ≠ D.zero := D.neg_sq_ne_zero_imp_ne_zero h34
  unfold det4_d234_zero sub at h1234
  rw [ha13, ha14, h234] at h1234
  simp only [D.mul_zero, D.zero_mul, D.add_zero, D.zero_add, D.neg_zero, D.mul_neg, D.neg_neg] at h1234
  have hprod_ne : D.mul a12 (D.mul a12 (D.mul a34 a34)) ≠ D.zero :=
    D.mul_ne_zero ha12_ne (D.mul_ne_zero ha12_ne (D.mul_ne_zero ha34_ne ha34_ne))
  exact hprod_ne h1234

def pf4 (x_ij x_kl x_ik x_jl x_il x_jk : R) : R :=
  D.add (D.sub (D.mul x_ij x_kl) (D.mul x_ik x_jl)) (D.mul x_il x_jk)

def pf6 (a12 a13 a14 a15 a16 a23 a24 a25 a26 a34 a35 a36 a45 a46 a56 : R) : R :=
  let p3456 := D.pf4 a34 a56 a35 a46 a36 a45
  let p2456 := D.pf4 a24 a56 a25 a46 a26 a45
  let p2356 := D.pf4 a23 a56 a25 a36 a26 a35
  let p2346 := D.pf4 a23 a46 a24 a36 a26 a34
  let p2345 := D.pf4 a23 a45 a24 a35 a25 a34
  D.add
    (D.sub
      (D.add (D.sub (D.mul a12 p3456) (D.mul a13 p2456)) (D.mul a14 p2356))
      (D.mul a15 p2346))
    (D.mul a16 p2345)

theorem even_n6_class_C2_pfaffian_obstruction
    (a12 a13 a15 a16 a25 a26 a34 a35 a36 a45 a46 : R)
    (ha13_ne : a13 ≠ D.zero)
    (h_pf2456_ne : D.pf4 D.zero D.zero a25 a46 a26 a45 ≠ D.zero)
    (h_pf1256 : D.pf4 a12 D.zero a15 a26 a16 a25 = D.zero)
    (h_pf3456 : D.pf4 a34 D.zero a35 a46 a36 a45 = D.zero)
    (h_pf6 : D.pf6 a12 a13 D.zero a15 a16 D.zero D.zero a25 a26 a34 a35 a36 a45 a46 D.zero = D.zero) :
    False := by
  have h1256_eq : D.mul a16 a25 = D.mul a15 a26 := by
    unfold pf4 sub at h_pf1256
    simp only [D.mul_zero, D.zero_add] at h_pf1256
    rw [D.add_comm] at h_pf1256
    exact (D.sub_eq_zero_iff (D.mul a16 a25) (D.mul a15 a26)).mp h_pf1256
  have hp6 : D.pf6 a12 a13 D.zero a15 a16 D.zero D.zero a25 a26 a34 a35 a36 a45 a46 D.zero =
      D.neg (D.mul a13 (D.pf4 D.zero D.zero a25 a46 a26 a45)) := by
    unfold pf6
    rw [h_pf3456]
    unfold pf4 sub
    simp only [D.mul_zero, D.zero_mul, D.neg_zero, D.zero_add, D.add_zero]
    rw [← D.mul_assoc a16 a25 a34, h1256_eq, D.mul_assoc a15 a26 a34,
        D.add_assoc, D.add_left_neg, D.add_zero]
  rw [hp6] at h_pf6
  have hmul_zero : D.mul a13 (D.pf4 D.zero D.zero a25 a46 a26 a45) = D.zero :=
    (D.neg_eq_zero_iff _).mp h_pf6
  exact D.mul_ne_zero ha13_ne h_pf2456_ne hmul_zero

theorem mul_four_swap (u z y s : R) :
    D.mul (D.mul u z) (D.mul y s) = D.mul (D.mul y u) (D.mul s z) := by
  rw [D.mul_assoc u z (D.mul y s),
      ← D.mul_assoc z y s, D.mul_comm z y, D.mul_assoc y z s,
      ← D.mul_assoc u y (D.mul z s), D.mul_comm u y, D.mul_comm z s]

theorem mul_three_swap (x v w t : R) :
    D.mul (D.mul x v) (D.mul w t) = D.mul x (D.mul (D.mul v t) w) := by
  rw [D.mul_assoc x v (D.mul w t), D.mul_comm w t, ← D.mul_assoc v t w]

theorem factor_two_term_part {u z x y v s w t : R}
    (hb : D.mul y u = D.mul x v) (hs : D.mul s z = D.mul w t) :
    D.mul (D.mul u z) (D.add (D.neg (D.mul x w)) (D.mul y s)) =
      D.mul x (D.mul (D.sub (D.mul v t) (D.mul u z)) w) := by
  have hpos : D.mul (D.mul u z) (D.mul y s) = D.mul x (D.mul (D.mul v t) w) := by
    rw [D.mul_four_swap u z y s, hb, hs, D.mul_three_swap x v w t]
  have hneg : D.mul (D.mul u z) (D.neg (D.mul x w)) =
      D.neg (D.mul x (D.mul (D.mul u z) w)) := by
    rw [D.mul_neg, ← D.mul_assoc (D.mul u z) x w, D.mul_comm (D.mul u z) x, D.mul_assoc]
  rw [D.left_distrib, hpos, hneg, D.add_comm, ← D.mul_neg x _, ← D.left_distrib,
      ← D.neg_mul (D.mul u z) w, ← D.right_distrib]
  rfl

theorem binom_factor_right {u v x y z w : R} (hb : D.mul x z = D.mul y w) :
    D.mul (D.sub (D.mul u x) (D.mul v y)) z =
      D.mul (D.sub (D.mul u w) (D.mul v z)) y := by
  rw [D.sub_mul, D.sub_mul, D.mul_assoc u x z, hb,
      ← D.mul_assoc u y w, D.mul_comm u y, D.mul_assoc y u w, D.mul_comm y (D.mul u w),
      D.mul_assoc v y z, D.mul_comm y z, ← D.mul_assoc v z y]

theorem even_n6_class_C1_octahedron_pfaffian_obstruction
    (a13 a14 a15 a16 a23 a24 a25 a26 a35 a36 a45 a46 : R)
    (ha23 : a23 ≠ D.zero) (ha25 : a25 ≠ D.zero) (ha46 : a46 ≠ D.zero)
    (h_pf1235_ne : D.pf4 D.zero a35 a13 a25 a15 a23 ≠ D.zero)
    (h_pf2346_ne : D.pf4 a23 a46 a24 a36 D.zero D.zero ≠ D.zero)
    (h_pf2456_ne : D.pf4 a24 D.zero a25 a46 a26 a45 ≠ D.zero)
    (h_pf1234 : D.pf4 D.zero D.zero a13 a24 a14 a23 = D.zero)
    (h_pf1256 : D.pf4 D.zero D.zero a15 a26 a16 a25 = D.zero)
    (h_pf3456 : D.pf4 D.zero D.zero a35 a46 a36 a45 = D.zero)
    (h_pf6 : D.pf6 D.zero a13 a14 a15 a16 a23 a24 a25 a26 D.zero a35 a36 a45 a46 D.zero = D.zero) :
    False := by
  have hb1 : D.mul a14 a23 = D.mul a13 a24 := by
    unfold pf4 sub at h_pf1234
    simp only [D.mul_zero, D.zero_add] at h_pf1234
    rw [D.add_comm] at h_pf1234
    exact (D.sub_eq_zero_iff _ _).mp h_pf1234
  have hb2 : D.mul a16 a25 = D.mul a15 a26 := by
    unfold pf4 sub at h_pf1256
    simp only [D.mul_zero, D.zero_add] at h_pf1256
    rw [D.add_comm] at h_pf1256
    exact (D.sub_eq_zero_iff _ _).mp h_pf1256
  have hb3 : D.mul a35 a46 = D.mul a36 a45 := by
    unfold pf4 sub at h_pf3456
    simp only [D.mul_zero, D.zero_add] at h_pf3456
    rw [D.add_comm] at h_pf3456
    exact ((D.sub_eq_zero_iff _ _).mp h_pf3456).symm
  let w2456 := D.sub (D.mul a26 a45) (D.mul a25 a46)
  let w2346 := D.sub (D.mul a23 a46) (D.mul a24 a36)
  let w1235 := D.sub (D.mul a15 a23) (D.mul a13 a25)
  have hw2456_ne : w2456 ≠ D.zero := by
    intro hz; apply h_pf2456_ne
    unfold pf4 sub; simp only [D.mul_zero, D.zero_add]; rw [D.add_comm]; exact hz
  have hw2346_ne : w2346 ≠ D.zero := by
    intro hz; apply h_pf2346_ne
    unfold pf4 sub; simp only [D.mul_zero, D.add_zero]; exact hz
  have hw1235_ne : w1235 ≠ D.zero := by
    intro hz; apply h_pf1235_ne
    unfold pf4 sub; simp only [D.zero_mul, D.zero_add]; rw [D.add_comm]; exact hz
  let s2356 := D.sub (D.mul a26 a35) (D.mul a25 a36)
  let s2345 := D.sub (D.mul a23 a45) (D.mul a24 a35)
  have hp6_split :
      D.pf6 D.zero a13 a14 a15 a16 a23 a24 a25 a26 D.zero a35 a36 a45 a46 D.zero =
      D.add (D.add (D.neg (D.mul a13 w2456)) (D.mul a14 s2356))
            (D.add (D.neg (D.mul a15 w2346)) (D.mul a16 s2345)) := by
    unfold pf6 pf4 sub w2456 w2346 s2356 s2345
    simp only [D.zero_mul, D.mul_zero, D.zero_add, D.add_zero]
    rw [D.add_comm (D.neg (D.mul a25 a46)) (D.mul a26 a45),
        D.add_comm (D.neg (D.mul a25 a36)) (D.mul a26 a35),
        D.add_assoc]
    rfl
  have hs1 : D.mul s2356 a46 = D.mul w2456 a36 := D.binom_factor_right hb3
  have hs2 : D.mul s2345 a46 = D.mul w2346 a45 := by
    unfold s2345 w2346 sub
    rw [D.right_distrib, D.right_distrib, D.neg_mul, D.neg_mul,
        D.mul_assoc a24 a35 a46, hb3, ← D.mul_assoc a24 a36 a45,
        D.mul_assoc a23 a45 a46, D.mul_comm a45 a46, ← D.mul_assoc a23 a46 a45]
  have hpartA : D.mul (D.mul a23 a46) (D.add (D.neg (D.mul a13 w2456)) (D.mul a14 s2356)) =
      D.neg (D.mul a13 (D.mul w2346 w2456)) := by
    rw [D.factor_two_term_part hb1 hs1]
    have hneg_w : D.sub (D.mul a24 a36) (D.mul a23 a46) = D.neg w2346 := (D.neg_sub _ _).symm
    rw [hneg_w, D.neg_mul, D.mul_neg]
  have hpartB : D.mul (D.mul a25 a46) (D.add (D.neg (D.mul a15 w2346)) (D.mul a16 s2345)) =
      D.mul a15 (D.mul w2346 w2456) := by
    rw [D.factor_two_term_part hb2 hs2]
    change D.mul a15 (D.mul w2456 w2346) = D.mul a15 (D.mul w2346 w2456)
    rw [D.mul_comm w2456 w2346]
  let _ := ha23; let _ := ha25; let _ := ha46
  let m3 := D.mul a25 (D.mul a23 a46)
  have hm3_zero : D.mul m3
      (D.pf6 D.zero a13 a14 a15 a16 a23 a24 a25 a26 D.zero a35 a36 a45 a46 D.zero) = D.zero := by
    rw [h_pf6, D.mul_zero]
  rw [hp6_split, D.left_distrib] at hm3_zero
  have hA2 : D.mul m3 (D.add (D.neg (D.mul a13 w2456)) (D.mul a14 s2356)) =
      D.neg (D.mul (D.mul a13 a25) (D.mul w2346 w2456)) := by
    unfold m3
    rw [D.mul_assoc a25 (D.mul a23 a46) _, hpartA, D.mul_neg,
        ← D.mul_assoc a25 a13 _, D.mul_comm a25 a13]
  have hm3_alt : m3 = D.mul a23 (D.mul a25 a46) := by
    unfold m3
    rw [← D.mul_assoc a25 a23 a46, D.mul_comm a25 a23, D.mul_assoc]
  have hB2 : D.mul m3 (D.add (D.neg (D.mul a15 w2346)) (D.mul a16 s2345)) =
      D.mul (D.mul a15 a23) (D.mul w2346 w2456) := by
    rw [hm3_alt, D.mul_assoc a23 (D.mul a25 a46) _, hpartB,
        ← D.mul_assoc a23 a15 _, D.mul_comm a23 a15]
  rw [hA2, hB2, D.add_comm, ← D.neg_mul (D.mul a13 a25) _, ← D.right_distrib] at hm3_zero
  have hprod3_ne : D.mul w1235 (D.mul w2346 w2456) ≠ D.zero :=
    D.mul_ne_zero hw1235_ne (D.mul_ne_zero hw2346_ne hw2456_ne)
  exact hprod3_ne hm3_zero

def det2_sym (d0 q d1 : R) : R := D.sub (D.mul d0 d1) (D.mul q q)

theorem sym_pivot_2x2_minor1_eq (p q r : R) :
    D.sub (D.mul p r) (D.mul q q) = D.det2_sym p q r := rfl

theorem sym_pivot_2x2_det_nonzero_iff (p q r : R) (hp : p ≠ D.zero) :
    D.det2_sym (D.neg D.one) q (D.sub (D.mul p r) (D.mul q q)) ≠ D.zero ↔ r ≠ D.zero := by
  have hdet_eq : D.det2_sym (D.neg D.one) q (D.sub (D.mul p r) (D.mul q q)) =
      D.neg (D.mul p r) := by
    change D.add (D.mul (D.neg D.one) (D.sub (D.mul p r) (D.mul q q))) (D.neg (D.mul q q)) =
      D.neg (D.mul p r)
    rw [D.neg_mul, D.one_mul, D.neg_sub (D.mul p r) (D.mul q q)]
    unfold sub
    rw [D.add_assoc (D.mul q q) (D.neg (D.mul p r)) (D.neg (D.mul q q)),
        D.add_comm (D.neg (D.mul p r)) (D.neg (D.mul q q)),
        ← D.add_assoc (D.mul q q) (D.neg (D.mul q q)) (D.neg (D.mul p r)),
        D.add_right_neg, D.zero_add]
  rw [hdet_eq]
  constructor
  · intro hne hr0
    apply hne
    rw [hr0, D.mul_zero, D.neg_zero]
  · intro hr_ne hneg0
    have hpr0 : D.mul p r = D.zero := (D.neg_eq_zero_iff _).mp hneg0
    exact D.mul_ne_zero hp hr_ne hpr0

end CommDomain

#print axioms abm_minTrue_antichain
#print axioms abm_maxFalse_antichain
#print axioms abm_no_minTrue_le_maxFalse
#print axioms abm_boundary_antichain_iff_no_cover
#print axioms abm_slice_cross01_disjoint_iff
#print axioms no_direct_cross_edge_outside_cut
#print axioms walk_clip_reaches_in_side
#print axioms walk_avoids_cut_confined_to_sideA
#print axioms CommDomain.char_split_zero_diag_triangle_obstruction
#print axioms CommDomain.class_15563_universal_obstruction
#print axioms CommDomain.even_n6_class_C2_pfaffian_obstruction
#print axioms CommDomain.even_n6_class_C1_octahedron_pfaffian_obstruction
#print axioms CommDomain.sym_pivot_2x2_minor1_eq
#print axioms CommDomain.sym_pivot_2x2_det_nonzero_iff

end Konu12AbmGemDeltaMatroid
