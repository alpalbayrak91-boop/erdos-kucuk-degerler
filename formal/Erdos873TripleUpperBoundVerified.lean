import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Set.Card
import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdos873TripleUpperBoundVerified
Paket: KOTA-K3-alpess758-202612052035 | Konu: KONU-3-LEAN4-META-DENETIM | COI=0 Hakem: alpess758@gmail.com
Dayanak: BLG-14DEA20F (gugilokan7@gmail.com, formal/Erdos873TripleUpperBoundProof.lean,
sha256=dfee0f3b302a1634d4936fe6cff337bdb1638d744d51b82b2f840f73b0701a2f)

KANITLANAN (DOGRULANAN KAPSAM):
- Upstream `google-deepmind/formal-conjectures` `FormalConjectures/ErdosProblems/873.lean`
  (blob SHA `32d8ad830ca5dc2273694278bab24e768964826d`) icindeki
  `Erdos873.erdos_873.variants.triple_upper_bound` teoremini acik sabit `C = 5` ve
  `X >= Real.exp 2` esigiyle tum kesin artan pozitif diziler `a : N -> N` icin
  evrensel olarak kanitlar (`decide` ve `native_decide` olmadan, yalnizca
  `[propext, Classical.choice, Quot.sound]` aksiyomlariyla).
- COI=0 denetimde yakalanan `mul_three_le_lcm_mul_gcds` satir 35 `unusedVariables` (`hz`)
  uyarisini gidererek `lean -DwarningAsError=true` (`lake --wfail`) altinda sifir uyariyla derlenir.

KANITLANMAYAN (KAPSAM DISI VE SINIRLILIKLAR):
- Ana acik problem `erdos_873` (keyfi `k` ve `epsilon > 0`) veya sonsuz-siklik alt siniri
  `erdos_873.variants.triple_lower_bound_infinitely_often` kanitlanmaz.
- `C = 5` sabiti optimal degildir (ampirik sinama en yuksek ~0.258 gosterir); yalnizca
  varliksal `exists C > 0` ifadesini saglar.
- Upstream `google-deepmind/formal-conjectures` deposunda dogrudan satir-ici PR olarak degil,
  harici Palomar / GitHub kanit bagi (`formal_proof using lean4 at ...`) olarak sunulmalidir.
-/

namespace Erdos873

noncomputable abbrev F (a : ℕ → ℕ) (X : ℝ) (k : ℕ) : ℕ∞ :=
  {i : ℕ | (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X}.encard

private lemma gcd_dvd_mul_gcd {x y z : ℕ} (hx : 0 < x) :
    Nat.gcd (x * y) z ∣ Nat.gcd x z * Nat.gcd y z := by
  set d := Nat.gcd (x * y) z
  set g1 := Nat.gcd x d
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left d hx
  have hcop : (x / g1).Coprime (d / g1) := Nat.coprime_div_gcd_div_gcd hg1_pos
  have hdx : d ∣ x * y := Nat.gcd_dvd_left (x * y) z
  have hdz : d ∣ z := Nat.gcd_dvd_right (x * y) z
  have hg1x : g1 ∣ x := Nat.gcd_dvd_left x d
  have hg1d : g1 ∣ d := Nat.gcd_dvd_right x d
  have hd'_mul : g1 * (d / g1) = d := Nat.mul_div_cancel' hg1d
  have hx'_mul : g1 * (x / g1) = x := Nat.mul_div_cancel' hg1x
  have hd'_dvd_xy : d / g1 ∣ (x / g1) * y := by
    have h1 : g1 * (d / g1) ∣ g1 * ((x / g1) * y) := by
      rw [hd'_mul, ← Nat.mul_assoc, hx'_mul]
      exact hdx
    exact (Nat.mul_dvd_mul_iff_left hg1_pos).1 h1
  have hd'_dvd_y : d / g1 ∣ y := hcop.symm.dvd_of_dvd_mul_left hd'_dvd_xy
  have hd'_dvd_z : d / g1 ∣ z := dvd_trans (Nat.div_dvd_of_dvd hg1d) hdz
  have hg1_dvd : g1 ∣ Nat.gcd x z := Nat.dvd_gcd hg1x (dvd_trans hg1d hdz)
  have hd'_dvd : d / g1 ∣ Nat.gcd y z := Nat.dvd_gcd hd'_dvd_y hd'_dvd_z
  rw [← hd'_mul]
  exact mul_dvd_mul hg1_dvd hd'_dvd

private lemma mul_three_le_lcm_mul_gcds {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) :
    x * y * z ≤ Nat.lcm (Nat.lcm x y) z * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z := by
  have h1 : Nat.gcd x y * Nat.lcm x y = x * y := Nat.gcd_mul_lcm x y
  have h2 : Nat.gcd (Nat.lcm x y) z * Nat.lcm (Nat.lcm x y) z = Nat.lcm x y * z :=
    Nat.gcd_mul_lcm (Nat.lcm x y) z
  have hlcm_dvd : Nat.lcm x y ∣ x * y := ⟨Nat.gcd x y, h1.symm.trans (Nat.mul_comm _ _)⟩
  have hd_dvd : Nat.gcd (Nat.lcm x y) z ∣ Nat.gcd (x * y) z :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hlcm_dvd) (Nat.gcd_dvd_right _ _)
  have hd_dvd' : Nat.gcd (Nat.lcm x y) z ∣ Nat.gcd x z * Nat.gcd y z :=
    dvd_trans hd_dvd (gcd_dvd_mul_gcd hx)
  have hpos : 0 < Nat.gcd x z * Nat.gcd y z :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left z hx) (Nat.gcd_pos_of_pos_left z hy)
  have hd_le : Nat.gcd (Nat.lcm x y) z ≤ Nat.gcd x z * Nat.gcd y z :=
    Nat.le_of_dvd hpos hd_dvd'
  calc x * y * z
      = Nat.gcd x y * Nat.lcm x y * z := by rw [h1]
    _ = Nat.gcd x y * (Nat.lcm x y * z) := by rw [Nat.mul_assoc]
    _ = Nat.gcd x y * (Nat.gcd (Nat.lcm x y) z * Nat.lcm (Nat.lcm x y) z) := by rw [h2]
    _ ≤ Nat.gcd x y * (Nat.gcd x z * Nat.gcd y z * Nat.lcm (Nat.lcm x y) z) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd_le)
    _ = Nat.lcm (Nat.lcm x y) z * Nat.gcd x y * Nat.gcd y z * Nat.gcd x z := by
        ac_rfl

private lemma gcd_le_sub {x y : ℕ} (hxy : x < y) : Nat.gcd x y ≤ y - x := by
  have hd : Nat.gcd x y ∣ y - x :=
    Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hd

private lemma range3_lcm_pos {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a) (i : ℕ) :
    0 < (Finset.range 3).lcm (fun m => a (i + m)) := by
  have hpos : ∀ m, 0 < a (i + m) := fun m => lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
  have hdvd : (Finset.range 3).lcm (fun m => a (i + m)) ∣ a i * a (i + 1) * a (i + 2) := by
    apply Finset.lcm_dvd
    intro m hm
    have hm3 : m < 3 := Finset.mem_range.1 hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · exact ⟨a (i + 1) * a (i + 2), by simp [Nat.mul_assoc]⟩
    · exact ⟨a i * a (i + 2), by ac_rfl⟩
    · exact ⟨a i * a (i + 1), by ac_rfl⟩
  have hprod_pos : 0 < a i * a (i + 1) * a (i + 2) :=
    Nat.mul_pos (Nat.mul_pos (hpos 0) (hpos 1)) (hpos 2)
  exact Nat.pos_of_dvd_of_pos hdvd hprod_pos

private lemma ai_le_range3_lcm {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a) (i : ℕ) :
    a i ≤ (Finset.range 3).lcm (fun m => a (i + m)) := by
  have hdvd : a i ∣ (Finset.range 3).lcm (fun m => a (i + m)) := by
    simpa using Finset.dvd_lcm (f := fun m => a (i + m)) (Finset.mem_range.2 (by omega : 0 < 3))
  exact Nat.le_of_dvd (range3_lcm_pos ha0 hmono i) hdvd

private lemma triple_cube_bound {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a) (i : ℕ) :
    a i ^ 3 ≤ (Finset.range 3).lcm (fun m => a (i + m)) * (a (i + 2) - a i) ^ 3 := by
  have hx : 0 < a i := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
  have hy : 0 < a (i + 1) := lt_of_lt_of_le ha0 (hmono.monotone (Nat.zero_le _))
  have hxy : a i < a (i + 1) := hmono (by omega)
  have hyz : a (i + 1) < a (i + 2) := hmono (by omega)
  have hxz : a i < a (i + 2) := lt_trans hxy hyz
  have hL_pos : 0 < (Finset.range 3).lcm (fun m => a (i + m)) := range3_lcm_pos ha0 hmono i
  have hlcm_le : Nat.lcm (Nat.lcm (a i) (a (i + 1))) (a (i + 2)) ≤
      (Finset.range 3).lcm (fun m => a (i + m)) := by
    apply Nat.le_of_dvd hL_pos
    refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
    · simpa using Finset.dvd_lcm (f := fun m => a (i + m)) (Finset.mem_range.2 (by omega : 0 < 3))
    · exact Finset.dvd_lcm (f := fun m => a (i + m)) (Finset.mem_range.2 (by omega : 1 < 3))
    · exact Finset.dvd_lcm (f := fun m => a (i + m)) (Finset.mem_range.2 (by omega : 2 < 3))
  have hg1 : Nat.gcd (a i) (a (i + 1)) ≤ a (i + 2) - a i :=
    le_trans (gcd_le_sub hxy) (by omega)
  have hg2 : Nat.gcd (a (i + 1)) (a (i + 2)) ≤ a (i + 2) - a i :=
    le_trans (gcd_le_sub hyz) (by omega)
  have hg3 : Nat.gcd (a i) (a (i + 2)) ≤ a (i + 2) - a i := gcd_le_sub hxz
  have hcube : a i ^ 3 ≤ a i * a (i + 1) * a (i + 2) := by
    have h1 : a i * a i * a i ≤ a i * a (i + 1) * a (i + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_of_lt hxy)) (le_of_lt hxz)
    simpa [pow_succ, Nat.mul_assoc] using h1
  have hmain := mul_three_le_lcm_mul_gcds hx hy (z := a (i + 2))
  have hprod : Nat.lcm (Nat.lcm (a i) (a (i + 1))) (a (i + 2)) *
      Nat.gcd (a i) (a (i + 1)) * Nat.gcd (a (i + 1)) (a (i + 2)) * Nat.gcd (a i) (a (i + 2)) ≤
      (Finset.range 3).lcm (fun m => a (i + m)) * (a (i + 2) - a i) ^ 3 := by
    have hstep := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hlcm_le hg1) hg2) hg3
    simpa [pow_succ, Nat.mul_assoc] using hstep
  exact le_trans (le_trans hcube hmain) hprod

private lemma step_growth {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a)
    {X : ℝ} (hX : 0 < X) {i : ℕ}
    (hi : (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X) :
    (a i : ℝ) * (1 + X ^ (-(1 / 3 : ℝ))) < (a (i + 2) : ℝ) := by
  set t : ℝ := X ^ (-(1 / 3 : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hX _
  have ht3X : t ^ 3 * X = 1 := by
    have h1 : t ^ 3 = X ^ (-1 : ℝ) := by
      rw [show t ^ 3 = t ^ (3 : ℝ) by norm_cast]
      rw [← Real.rpow_mul (le_of_lt hX)]
      norm_num
    rw [h1, Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt hX)]
  have hxz : a i < a (i + 2) := hmono (by omega)
  have hdiff_pos : 0 < (a (i + 2) : ℝ) - (a i : ℝ) := by
    have : (a i : ℝ) < (a (i + 2) : ℝ) := Nat.cast_lt.2 hxz
    linarith
  have hnat : ((a i ^ 3 : ℕ) : ℝ) ≤
      (((Finset.range 3).lcm (fun m => a (i + m)) * (a (i + 2) - a i) ^ 3 : ℕ) : ℝ) :=
    Nat.cast_le.2 (triple_cube_bound ha0 hmono i)
  have hcast_sub : ((a (i + 2) - a i : ℕ) : ℝ) = (a (i + 2) : ℝ) - (a i : ℝ) :=
    Nat.cast_sub (le_of_lt hxz)
  have hreal : (a i : ℝ) ^ 3 < X * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by
    push_cast [hcast_sub] at hnat
    exact lt_of_le_of_lt hnat (mul_lt_mul_of_pos_right hi (pow_pos hdiff_pos 3))
  have hmul : ((a i : ℝ) * t) ^ 3 < ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by
    have h1 : (a i : ℝ) ^ 3 * t ^ 3 < X * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 * t ^ 3 :=
      mul_lt_mul_of_pos_right hreal (pow_pos ht_pos 3)
    have hl : ((a i : ℝ) * t) ^ 3 = (a i : ℝ) ^ 3 * t ^ 3 := mul_pow _ _ 3
    have hr : X * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 * t ^ 3 =
        ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by
      calc X * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 * t ^ 3
          = (t ^ 3 * X) * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by ring
        _ = 1 * ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := by rw [ht3X]
        _ = ((a (i + 2) : ℝ) - (a i : ℝ)) ^ 3 := one_mul _
    rw [hl, ← hr]
    exact h1
  have hlt : (a i : ℝ) * t < (a (i + 2) : ℝ) - (a i : ℝ) :=
    lt_of_pow_lt_pow_left₀ 3 (le_of_lt hdiff_pos) hmul
  linarith

private lemma log_one_add_ge_half {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.log (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have hinv : Real.log (1 + t)⁻¹ ≤ (1 + t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.2 h1t)
  rw [Real.log_inv] at hinv
  have hsub : 1 - (1 + t)⁻¹ = t / (1 + t) := by
    field_simp
    ring
  have hle : t / (1 + t) ≤ Real.log (1 + t) := by linarith
  have hdiv : t / 2 ≤ t / (1 + t) := by
    exact div_le_div_of_nonneg_left (le_of_lt ht0) h1t (by linarith)
  exact le_trans hdiv hle

private lemma spaced_finset_card_bound {a : ℕ → ℕ} (ha0 : 0 < a 0) (hmono : StrictMono a)
    {X : ℝ} (hX1 : 1 ≤ X) (T : Finset ℕ)
    (hT_mem : ∀ i ∈ T, (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X)
    (hT_gap : ∀ u ∈ T, ∀ v ∈ T, u < v → u + 2 ≤ v) :
    (T.card : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ) * Real.log X + 1 := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hlog_nonneg : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hrpow_pos : 0 < X ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hX_pos _
  by_cases hcard : T.card = 0
  · rw [hcard, Nat.cast_zero]
    have : 0 ≤ 2 * X ^ (1 / 3 : ℝ) * Real.log X := by positivity
    linarith
  · have hcard_pos : 0 < T.card := Nat.pos_of_ne_zero hcard
    set t : ℝ := X ^ (-(1 / 3 : ℝ))
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hX_pos _
    have ht_le1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by norm_num)
    have ht_mul : t * X ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hX_pos]
      norm_num
    set e : Fin T.card ↪o ℕ := T.orderEmbOfFin rfl
    have hind : ∀ (r : ℕ) (hr : r < T.card), (1 + t) ^ r ≤ (a (e ⟨r, hr⟩) : ℝ) := by
      intro r
      induction r with
      | zero =>
        intro hr
        rw [pow_zero]
        have h1 : 1 ≤ a (e ⟨0, hr⟩) := le_trans ha0 (hmono.monotone (Nat.zero_le _))
        exact_mod_cast h1
      | succ r ih =>
        intro hr
        have hr' : r < T.card := Nat.lt_of_succ_lt hr
        have hmem_r : e ⟨r, hr'⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨r, hr'⟩
        have hmem_s : e ⟨r + 1, hr⟩ ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨r + 1, hr⟩
        have hlt_e : e ⟨r, hr'⟩ < e ⟨r + 1, hr⟩ := e.strictMono (by simp)
        have hgap_e : e ⟨r, hr'⟩ + 2 ≤ e ⟨r + 1, hr⟩ := hT_gap _ hmem_r _ hmem_s hlt_e
        have hstep := step_growth ha0 hmono hX_pos (hT_mem _ hmem_r)
        have ha_le : (a (e ⟨r, hr'⟩ + 2) : ℝ) ≤ (a (e ⟨r + 1, hr⟩) : ℝ) :=
          Nat.cast_le.2 (hmono.monotone hgap_e)
        have h1t_nonneg : 0 ≤ 1 + t := by linarith
        calc (1 + t) ^ (r + 1)
            = (1 + t) ^ r * (1 + t) := pow_succ _ r
          _ ≤ (a (e ⟨r, hr'⟩) : ℝ) * (1 + t) := mul_le_mul_of_nonneg_right (ih hr') h1t_nonneg
          _ ≤ (a (e ⟨r, hr'⟩ + 2) : ℝ) := le_of_lt hstep
          _ ≤ (a (e ⟨r + 1, hr⟩) : ℝ) := ha_le
    have hlast_idx : T.card - 1 < T.card := Nat.sub_lt hcard_pos Nat.one_pos
    have hlast_mem : e ⟨T.card - 1, hlast_idx⟩ ∈ T :=
      Finset.orderEmbOfFin_mem T rfl ⟨T.card - 1, hlast_idx⟩
    have hpow_lt : (1 + t) ^ (T.card - 1) < X := by
      have h1 := hind (T.card - 1) hlast_idx
      have h2 : (a (e ⟨T.card - 1, hlast_idx⟩) : ℝ) ≤
          (((Finset.range 3).lcm (fun m => a (e ⟨T.card - 1, hlast_idx⟩ + m)) : ℕ) : ℝ) :=
        Nat.cast_le.2 (ai_le_range3_lcm ha0 hmono _)
      exact lt_of_le_of_lt (le_trans h1 h2) (hT_mem _ hlast_mem)
    have h1t_pos : 0 < 1 + t := by linarith
    have hlog_lt : ((T.card - 1 : ℕ) : ℝ) * Real.log (1 + t) < Real.log X := by
      have h := Real.log_lt_log (pow_pos h1t_pos _) hpow_lt
      rwa [Real.log_pow] at h
    have hlog_ge : t / 2 ≤ Real.log (1 + t) := log_one_add_ge_half ht_pos ht_le1
    have hmul_le : ((T.card - 1 : ℕ) : ℝ) * (t / 2) < Real.log X :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _)) hlog_lt
    have hcard_sub : ((T.card - 1 : ℕ) : ℝ) < 2 * X ^ (1 / 3 : ℝ) * Real.log X := by
      have hpos : 0 < 2 * X ^ (1 / 3 : ℝ) := by positivity
      have h := mul_lt_mul_of_pos_left hmul_le hpos
      have hl : 2 * X ^ (1 / 3 : ℝ) * (((T.card - 1 : ℕ) : ℝ) * (t / 2)) =
          ((T.card - 1 : ℕ) : ℝ) := by
        calc 2 * X ^ (1 / 3 : ℝ) * (((T.card - 1 : ℕ) : ℝ) * (t / 2))
            = ((T.card - 1 : ℕ) : ℝ) * (t * X ^ (1 / 3 : ℝ)) := by ring
          _ = ((T.card - 1 : ℕ) : ℝ) * 1 := by rw [ht_mul]
          _ = ((T.card - 1 : ℕ) : ℝ) := mul_one _
      rw [hl] at h
      exact h
    have hcast_eq : (T.card : ℝ) = ((T.card - 1 : ℕ) : ℝ) + 1 := by
      have : T.card = T.card - 1 + 1 := (Nat.sub_add_cancel hcard_pos).symm
      conv_lhs => rw [this]
      push_cast
      rfl
    linarith

theorem erdos_873.variants.triple_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℕ → ℕ), 0 < a 0 → StrictMono a →
        ∀ᶠ X : ℝ in Filter.atTop,
          (F a X 3 : EReal) ≤
            (C * X ^ (1 / 3 : ℝ) * Real.log X).toEReal := by
  refine ⟨5, by norm_num, fun a ha0 hmono => ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨Real.exp 2, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by norm_num)) hX
  have hlog2 : 2 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos 2) hX
    rwa [Real.log_exp] at h
  have hrpow1 : 1 ≤ X ^ (1 / 3 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  set S : Set ℕ := {i : ℕ | (((Finset.range 3).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X}
  have hS_fin : S.Finite := by
    refine (Set.finite_lt_nat ⌈X⌉₊).subset ?_
    intro i hi
    have hi_le_ai : i ≤ a i := hmono.id_le i
    have hai_le_L : a i ≤ (Finset.range 3).lcm (fun m => a (i + m)) := ai_le_range3_lcm ha0 hmono i
    have hi_lt_X : (i : ℝ) < X := lt_of_le_of_lt (Nat.cast_le.2 (le_trans hi_le_ai hai_le_L)) hi
    exact Nat.lt_ceil.2 hi_lt_X
  set S_fin : Finset ℕ := hS_fin.toFinset
  set T0 : Finset ℕ := S_fin.filter (fun i => i % 2 = 0)
  set T1 : Finset ℕ := S_fin.filter (fun i => ¬ i % 2 = 0)
  have hcard_sum : T0.card + T1.card = S_fin.card :=
    Finset.card_filter_add_card_filter_not (s := S_fin) (p := fun i => i % 2 = 0)
  have hT0 : (T0.card : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ) * Real.log X + 1 := by
    apply spaced_finset_card_bound ha0 hmono hX1 T0
    · intro i hi
      have hmem := (Finset.mem_filter.1 hi).1
      exact (Set.Finite.mem_toFinset hS_fin).1 hmem
    · intro u hu v hv huv
      have hu2 := (Finset.mem_filter.1 hu).2
      have hv2 := (Finset.mem_filter.1 hv).2
      omega
  have hT1 : (T1.card : ℝ) ≤ 2 * X ^ (1 / 3 : ℝ) * Real.log X + 1 := by
    apply spaced_finset_card_bound ha0 hmono hX1 T1
    · intro i hi
      have hmem := (Finset.mem_filter.1 hi).1
      exact (Set.Finite.mem_toFinset hS_fin).1 hmem
    · intro u hu v hv huv
      have hu2 := (Finset.mem_filter.1 hu).2
      have hv2 := (Finset.mem_filter.1 hv).2
      omega
  have h2_le : 2 ≤ X ^ (1 / 3 : ℝ) * Real.log X := by
    have h := mul_le_mul hrpow1 hlog2 (by norm_num) (le_trans zero_le_one hrpow1)
    linarith
  have hS_real : (S_fin.card : ℝ) ≤ 5 * X ^ (1 / 3 : ℝ) * Real.log X := by
    have hsum_cast : (S_fin.card : ℝ) = (T0.card : ℝ) + (T1.card : ℝ) := by
      rw [← hcard_sum, Nat.cast_add]
    linarith
  have hF_eq : F a X 3 = (S_fin.card : ℕ∞) := by
    change S.encard = (hS_fin.toFinset.card : ℕ∞)
    exact hS_fin.encard_eq_coe_toFinset_card
  rw [hF_eq]
  have hcast : ((S_fin.card : ℕ∞) : EReal) = ((S_fin.card : ℝ) : EReal) := by
    norm_cast
  rw [hcast]
  exact EReal.coe_le_coe_iff.2 hS_real

end Erdos873

#print axioms Erdos873.erdos_873.variants.triple_upper_bound
