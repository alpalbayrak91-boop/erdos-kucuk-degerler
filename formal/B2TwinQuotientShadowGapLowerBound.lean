/-!
# Universal Shadow-Gap / Two-Step Charging Lower Bound for `b_2(C_{2m}(1, m-1))`

Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), zero Mathlib, zero `sorry`,
zero `decide`, zero `native_decide`, zero `set_option`.

## Main Results
1. **Twin-Quotient Universal Lower Bound (`twin_quotient_universal_lower_bound`):**
   For every `m ≥ 3`, every `T : Nat`, and every 2-neighbor burning schedule on the
   twin quotient `C_m[bar(K_2)]`, if every twin pair is fully burned at round `T`, then
     `2 * m ≤ T * (T - 1)`   (and `m ≤ T * (T - 1) / 2`).
2. **Vertex-Level Quotient Commutation (`countOf_vRun_le` & `vertex_twin_universal_lower_bound`):**
   For vertex-level 2-neighbor burning on `C_m[bar(K_2)]` (`Fin m × Bool`), the twin-count
   projection `countOf B i ∈ {0, 1, 2}` commutes with `spont` and is dominated by `seed`,
   yielding `2 * m ≤ T * (T - 1)`.
3. **Circulant Isomorphism (`circAdj_iff_twinAdj`):**
   For every `m ≥ 3`, `C_{2m}(1, m-1)` is isomorphic to `C_m[bar(K_2)]` via
   `v ↦ (v % m, Nat.ble m v)`.
-/

namespace B2TwinQuotientShadowGap

/-! ## Section 1: Cyclic Index Arithmetic and Finite Sums -/

def nextIdx {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def prevIdx {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem prevIdx_nextIdx {m : Nat} (i : Fin m) : prevIdx (nextIdx i) = i := by
  apply Fin.ext
  change ((i.val + 1) % m + m - 1) % m = i.val
  have hi : i.val < m := i.isLt
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    have h1 : i.val + 1 + m - 1 = i.val + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have hEq : i.val + 1 = m := by omega
    rw [hEq, Nat.mod_self]
    have h1 : 0 + m - 1 = m - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega

theorem nextIdx_prevIdx {m : Nat} (i : Fin m) : nextIdx (prevIdx i) = i := by
  apply Fin.ext
  change ((i.val + m - 1) % m + 1) % m = i.val
  have hi : i.val < m := i.isLt
  by_cases h : i.val = 0
  · rw [h]
    have h1 : 0 + m - 1 = m - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2, Nat.mod_self]
  · have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < m)]
    have h2 : i.val - 1 + 1 = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem prevIdx_ne_nextIdx {m : Nat} (hm : 3 ≤ m) (i : Fin m) : prevIdx i ≠ nextIdx i := by
  intro heq
  have hval := congrArg Fin.val heq
  change (i.val + m - 1) % m = (i.val + 1) % m at hval
  have hi : i.val < m := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hval
    have hL : (0 + m - 1) % m = m - 1 := by
      have : 0 + m - 1 = m - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hR : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases hlast : i.val + 1 = m
    · have hL : (i.val + m - 1) % m = i.val - 1 := by
        have : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hR : (i.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
      omega
    · have hL : (i.val + m - 1) % m = i.val - 1 := by
        have : i.val + m - 1 = (i.val - 1) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hR : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      omega

theorem prevIdx_ne_self {m : Nat} (hm : 3 ≤ m) (i : Fin m) : prevIdx i ≠ i := by
  intro heq
  have hval := congrArg Fin.val heq
  change (i.val + m - 1) % m = i.val at hval
  have hi : i.val < m := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0] at hval
    have : (0 + m - 1) % m = m - 1 := by
      have h1 : 0 + m - 1 = m - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : (i.val + m - 1) % m = i.val - 1 := by
      have h1 : i.val + m - 1 = (i.val - 1) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem nextIdx_ne_self {m : Nat} (hm : 3 ≤ m) (i : Fin m) : nextIdx i ≠ i := by
  intro heq
  have := congrArg prevIdx heq
  rw [prevIdx_nextIdx] at this
  exact prevIdx_ne_self hm i this.symm

def sumAux {m : Nat} (f : Fin m → Nat) : (k : Nat) → k ≤ m → Nat
  | 0, _ => 0
  | k + 1, hk => sumAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def sumFin {m : Nat} (f : Fin m → Nat) : Nat :=
  sumAux f m (Nat.le_refl m)

theorem sumAux_le {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i ≤ g i) :
    ∀ k (hk : k ≤ m), sumAux f k hk ≤ sumAux g k hk
  | 0, _ => Nat.le_refl 0
  | k + 1, hk => Nat.add_le_add (sumAux_le f g h k (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem sumFin_le {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g :=
  sumAux_le f g h m (Nat.le_refl m)

theorem sumAux_add {m : Nat} (f g : Fin m → Nat) :
    ∀ k (hk : k ≤ m), sumAux (fun i => f i + g i) k hk = sumAux f k hk + sumAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumAux, sumAux_add f g k (Nat.le_of_succ_le hk)]
    omega

theorem sumFin_add {m : Nat} (f g : Fin m → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g :=
  sumAux_add f g m (Nat.le_refl m)

theorem sumAux_const {m : Nat} (c : Nat) :
    ∀ k (hk : k ≤ m), sumAux (fun _ => c) k hk = k * c
  | 0, _ => by simp [sumAux]
  | k + 1, hk => by
    simp only [sumAux, sumAux_const c k (Nat.le_of_succ_le hk)]
    rw [Nat.succ_mul]

theorem sumFin_const {m : Nat} (c : Nat) :
    sumFin (fun _ : Fin m => c) = m * c :=
  sumAux_const c m (Nat.le_refl m)

theorem sumAux_mul {m : Nat} (c : Nat) (f : Fin m → Nat) :
    ∀ k (hk : k ≤ m), sumAux (fun i => c * f i) k hk = c * sumAux f k hk
  | 0, _ => by simp [sumAux]
  | k + 1, hk => by
    simp only [sumAux, sumAux_mul c f k (Nat.le_of_succ_le hk), Nat.mul_add]

theorem sumFin_mul {m : Nat} (c : Nat) (f : Fin m → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f :=
  sumAux_mul c f m (Nat.le_refl m)

theorem sumAux_eq_congr {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i = g i) :
    ∀ k (hk : k ≤ m), sumAux f k hk = sumAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumAux, sumAux_eq_congr f g h k (Nat.le_of_succ_le hk), h ⟨k, hk⟩]

theorem sumFin_congr {m : Nat} (f g : Fin m → Nat) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g :=
  sumAux_eq_congr f g h m (Nat.le_refl m)

theorem sumAux_shift_step {m : Nat} (f : Fin m → Nat) :
    ∀ k (hk : k + 1 ≤ m),
      sumAux (fun i => f (nextIdx i)) k (Nat.le_of_succ_le hk)
        + f ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hk⟩
      = sumAux f (k + 1) hk
  | 0, _ => by
    simp only [sumAux, Nat.zero_add]
  | k + 1, hk => by
    have hk' : k + 1 ≤ m := Nat.le_of_succ_le hk
    have ih := sumAux_shift_step f k hk'
    have hnext : nextIdx ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      change (k + 1) % m = k + 1
      exact Nat.mod_eq_of_lt hk
    simp only [sumAux, hnext] at ih ⊢
    omega

theorem sumFin_shift_next {m : Nat} (hm : 1 ≤ m) (f : Fin m → Nat) :
    sumFin (fun i => f (nextIdx i)) = sumFin f := by
  cases m with
  | zero => omega
  | succ m' =>
    unfold sumFin
    simp only [sumAux]
    have hlast : nextIdx ⟨m', Nat.lt_succ_self m'⟩ = ⟨0, Nat.zero_lt_succ m'⟩ := by
      apply Fin.ext
      change (m' + 1) % (m' + 1) = 0
      exact Nat.mod_self _
    rw [hlast]
    exact sumAux_shift_step f m' (Nat.le_refl (m' + 1))

theorem sumFin_shift_prev {m : Nat} (hm : 1 ≤ m) (f : Fin m → Nat) :
    sumFin (fun i => f (prevIdx i)) = sumFin f := by
  have h := sumFin_shift_next hm (fun i => f (prevIdx i))
  rw [← h]
  apply sumFin_congr
  intro i
  rw [prevIdx_nextIdx]

theorem sumAux_single_le {m : Nat} (f : Fin m → Nat) (a : Fin m) :
    ∀ k (hk : k ≤ m), a.val < k → f a ≤ sumAux f k hk
  | 0, _, ha => absurd ha (Nat.not_lt_zero _)
  | k + 1, hk, ha => by
    simp only [sumAux]
    by_cases heq : a.val = k
    · have hfeq : a = ⟨k, hk⟩ := Fin.ext heq
      rw [hfeq]
      exact Nat.le_add_left _ _
    · have hlt : a.val < k := by omega
      exact Nat.le_trans (sumAux_single_le f a k (Nat.le_of_succ_le hk) hlt) (Nat.le_add_right _ _)

theorem sumAux_two_le {m : Nat} (f : Fin m → Nat) (a b : Fin m) (hab : a ≠ b) :
    ∀ k (hk : k ≤ m), a.val < k → b.val < k → f a + f b ≤ sumAux f k hk
  | 0, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | k + 1, hk, ha, hb => by
    simp only [sumAux]
    by_cases hae : a.val = k
    · have hfeq : a = ⟨k, hk⟩ := Fin.ext hae
      have hne_bk : b.val ≠ k := fun hbe => hab (Fin.ext (hae.trans hbe.symm))
      have hblt : b.val < k := by omega
      have hb_le := sumAux_single_le f b k (Nat.le_of_succ_le hk) hblt
      rw [hfeq]
      omega
    · by_cases hbe : b.val = k
      · have hfeq : b = ⟨k, hk⟩ := Fin.ext hbe
        have halt : a.val < k := by omega
        have ha_le := sumAux_single_le f a k (Nat.le_of_succ_le hk) halt
        rw [hfeq]
        omega
      · have halt : a.val < k := by omega
        have hblt : b.val < k := by omega
        exact Nat.le_trans (sumAux_two_le f a b hab k (Nat.le_of_succ_le hk) halt hblt) (Nat.le_add_right _ _)

theorem sumFin_two_le {m : Nat} (f : Fin m → Nat) (a b : Fin m) (hab : a ≠ b) :
    f a + f b ≤ sumFin f :=
  sumAux_two_le f a b hab m (Nat.le_refl m) a.isLt b.isLt

theorem sumAux_le_below {m : Nat} (f g : Fin m → Nat) (a : Fin m)
    (hother : ∀ i, i ≠ a → f i ≤ g i) :
    ∀ k (hk : k ≤ m), k ≤ a.val → sumAux f k hk ≤ sumAux g k hk
  | 0, _, _ => Nat.le_refl 0
  | k + 1, hk, hka => by
    simp only [sumAux]
    have h1 := sumAux_le_below f g a hother k (Nat.le_of_succ_le hk) (by omega)
    have hne : (⟨k, hk⟩ : Fin m) ≠ a := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    exact Nat.add_le_add h1 (hother _ hne)

theorem sumAux_diff_at_one {m : Nat} (f g : Fin m → Nat) (a : Fin m)
    (hother : ∀ i, i ≠ a → f i ≤ g i) :
    ∀ k (hk : k ≤ m), sumAux f k hk + g a ≤ sumAux g k hk + f a ∨ a.val ≥ k
  | 0, _ => Or.inr (Nat.zero_le _)
  | k + 1, hk => by
    simp only [sumAux]
    by_cases hae : a.val = k
    · left
      have hfeq : a = ⟨k, hk⟩ := Fin.ext hae
      have hle := sumAux_le_below f g a hother k (Nat.le_of_succ_le hk) (by omega)
      rw [← hfeq]
      omega
    · have ih := sumAux_diff_at_one f g a hother k (Nat.le_of_succ_le hk)
      have hne : (⟨k, hk⟩ : Fin m) ≠ a := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hgk := hother ⟨k, hk⟩ hne
      cases ih with
      | inl h => left; omega
      | inr h => right; omega

theorem sumFin_le_of_diff_one {m : Nat} (f g : Fin m → Nat) (a : Fin m) (d : Nat)
    (ha : f a ≤ g a + d) (hother : ∀ i, i ≠ a → f i ≤ g i) :
    sumFin f ≤ sumFin g + d := by
  have h := sumAux_diff_at_one f g a hother m (Nat.le_refl m)
  cases h with
  | inl hle => unfold sumFin; omega
  | inr hge => exact absurd a.isLt (Nat.not_lt.mpr hge)

theorem sumAux_split_three {m : Nat} (f g : Fin m → Nat) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hother : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i ≤ g i) :
    ∀ k (hk : k ≤ m),
      sumAux f k hk
      + (if a.val < k then g a else 0)
      + (if b.val < k then g b else 0)
      + (if c.val < k then g c else 0)
      ≤ sumAux g k hk
      + (if a.val < k then f a else 0)
      + (if b.val < k then f b else 0)
      + (if c.val < k then f c else 0)
  | 0, _ => by simp [sumAux]
  | k + 1, hk => by
    have ih := sumAux_split_three f g a b c hab hac hbc hother k (Nat.le_of_succ_le hk)
    simp only [sumAux]
    by_cases ha : a.val = k
    · have hfa : a = ⟨k, hk⟩ := Fin.ext ha
      have hne_b : b.val ≠ k := fun h => hab (Fin.ext (by omega))
      have hne_c : c.val ≠ k := fun h => hac (Fin.ext (by omega))
      have ha1 : a.val < k + 1 := by omega
      have ha0 : ¬ a.val < k := by omega
      have hb_iff : (b.val < k + 1) ↔ (b.val < k) := by omega
      have hc_iff : (c.val < k + 1) ↔ (c.val < k) := by omega
      simp only [ha1, ha0, hb_iff, hc_iff, ↓reduceIte] at ih ⊢
      rw [← hfa]
      omega
    · by_cases hb : b.val = k
      · have hfb : b = ⟨k, hk⟩ := Fin.ext hb
        have hne_c : c.val ≠ k := fun h => hbc (Fin.ext (by omega))
        have hb1 : b.val < k + 1 := by omega
        have hb0 : ¬ b.val < k := by omega
        have ha_iff : (a.val < k + 1) ↔ (a.val < k) := by omega
        have hc_iff : (c.val < k + 1) ↔ (c.val < k) := by omega
        simp only [hb1, hb0, ha_iff, hc_iff, ↓reduceIte] at ih ⊢
        rw [← hfb]
        omega
      · by_cases hc : c.val = k
        · have hfc : c = ⟨k, hk⟩ := Fin.ext hc
          have hc1 : c.val < k + 1 := by omega
          have hc0 : ¬ c.val < k := by omega
          have ha_iff : (a.val < k + 1) ↔ (a.val < k) := by omega
          have hb_iff : (b.val < k + 1) ↔ (b.val < k) := by omega
          simp only [hc1, hc0, ha_iff, hb_iff, ↓reduceIte] at ih ⊢
          rw [← hfc]
          omega
        · have ha_iff : (a.val < k + 1) ↔ (a.val < k) := by omega
          have hb_iff : (b.val < k + 1) ↔ (b.val < k) := by omega
          have hc_iff : (c.val < k + 1) ↔ (c.val < k) := by omega
          simp only [ha_iff, hb_iff, hc_iff]
          have hk_le : f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ := hother ⟨k, hk⟩
            (fun h => ha (congrArg Fin.val h).symm)
            (fun h => hb (congrArg Fin.val h).symm)
            (fun h => hc (congrArg Fin.val h).symm)
          omega

theorem sumFin_split_three {m : Nat} (f g : Fin m → Nat) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hother : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i ≤ g i) :
    sumFin f + g a + g b + g c ≤ sumFin g + f a + f b + f c := by
  have h := sumAux_split_three f g a b c hab hac hbc hother m (Nat.le_refl m)
  simp only [a.isLt, b.isLt, c.isLt, ↓reduceIte] at h
  exact h

/-! ## Section 2: Twin-Quotient Burning Dynamics on `C_m[bar(K_2)]` -/

def Valid {m : Nat} (c : Fin m → Nat) : Prop := ∀ i, c i ≤ 2

def zeroState (m : Nat) : Fin m → Nat := fun _ => 0

theorem valid_zero (m : Nat) : Valid (zeroState m) := fun _ => Nat.zero_le 2

def spont {m : Nat} (c : Fin m → Nat) : Fin m → Nat :=
  fun i => if c (prevIdx i) + c (nextIdx i) ≥ 2 then 2 else c i

theorem valid_spont {m : Nat} {c : Fin m → Nat} (hc : Valid c) : Valid (spont c) := by
  intro i
  unfold spont
  split
  · exact Nat.le_refl 2
  · exact hc i

def seed {m : Nat} (c : Fin m → Nat) (s : Fin m) : Fin m → Nat :=
  fun i => if i = s then (if c i < 2 then c i + 1 else 2) else c i

theorem valid_seed {m : Nat} {c : Fin m → Nat} (hc : Valid c) (s : Fin m) : Valid (seed c s) := by
  intro i
  unfold seed
  split
  · split
    · omega
    · exact Nat.le_refl 2
  · exact hc i

def step {m : Nat} (c : Fin m → Nat) (s : Fin m) : Fin m → Nat :=
  seed (spont c) s

theorem valid_step {m : Nat} {c : Fin m → Nat} (hc : Valid c) (s : Fin m) : Valid (step c s) :=
  valid_seed (valid_spont hc) s

def run {m : Nat} : (T : Nat) → (Nat → Fin m) → (Fin m → Nat)
  | 0, _ => zeroState m
  | t + 1, sched => step (run t sched) (sched t)

theorem valid_run {m : Nat} (T : Nat) (sched : Nat → Fin m) : Valid (run T sched) := by
  induction T with
  | zero => exact valid_zero m
  | succ t ih => exact valid_step ih (sched t)

/-! ## Section 3: Weight `W`, Frontier `K = E_20 + U`, and Pointwise Charging -/

def W {m : Nat} (c : Fin m → Nat) : Nat := sumFin c

def eR {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  if c i = 2 ∧ c (nextIdx i) = 0 then 1 else 0

def eL {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  if c i = 0 ∧ c (nextIdx i) = 2 then 1 else 0

def uOne {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  if c i = 1 then 1 else 0

def kLoc {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  eR c i + eL c i + uOne c i

def K {m : Nat} (c : Fin m → Nat) : Nat :=
  sumFin (kLoc c)

theorem W_zero (m : Nat) : W (zeroState m) = 0 := by
  unfold W zeroState
  rw [sumFin_const, Nat.mul_zero]

theorem K_zero (m : Nat) : K (zeroState m) = 0 := by
  unfold K kLoc eR eL uOne zeroState
  have h : sumFin (fun _ : Fin m =>
      (if (0 : Nat) = 2 ∧ (0 : Nat) = 0 then 1 else 0) +
      (if (0 : Nat) = 0 ∧ (0 : Nat) = 2 then 1 else 0) +
      (if (0 : Nat) = 1 then 1 else 0)) = sumFin (fun _ : Fin m => 0) :=
    sumFin_congr _ _ (fun _ => by simp)
  rw [h, sumFin_const, Nat.mul_zero]

theorem W_seed_le {m : Nat} (c : Fin m → Nat) (s : Fin m) :
    W (seed c s) ≤ W c + 1 := by
  unfold W
  apply sumFin_le_of_diff_one _ _ s 1
  · unfold seed; simp only [↓reduceIte]; split <;> omega
  · intro i hi; unfold seed; simp only [hi, ↓reduceIte]; exact Nat.le_refl _

/-! ### Lemma 1: `K (spont c) ≤ K c` via pointwise shifting -/

theorem K_spont_arith (a b d e f : Nat) (ha : a ≤ 2) (hb : b ≤ 2) (hd : d ≤ 2) (he : e ≤ 2) (hf : f ≤ 2) :
    (if (if b + e ≥ 2 then 2 else d) = 2 ∧ (if d + f ≥ 2 then 2 else e) = 0 then 1 else 0)
    + (if (if a + d ≥ 2 then 2 else b) = 0 ∧ (if b + e ≥ 2 then 2 else d) = 2 then 1 else 0)
    + (if (if b + e ≥ 2 then 2 else d) = 1 then 1 else 0)
    ≤ (if b = 2 ∧ d = 0 then 1 else 0)
      + (if d = 0 ∧ e = 2 then 1 else 0)
      + (if d = 1 then 1 else 0) := by
  by_cases hbe : b + e ≥ 2
  · simp only [hbe, ↓reduceIte]
    have h1 : (if (if d + f ≥ 2 then 2 else e) = 0 then 1 else 0) ≤ (if e = 0 then 1 else 0) := by
      split <;> split <;> omega
    have h2 : (if (if a + d ≥ 2 then 2 else b) = 0 then 1 else 0) ≤ (if b = 0 then 1 else 0) := by
      split <;> split <;> omega
    simp only [true_and, and_true]
    have h21 : ¬ ((2 : Nat) = 1) := by omega
    simp only [h21, ↓reduceIte, Nat.add_zero]
    by_cases hd0 : d = 0
    · subst hd0
      have hmid : (if e = 0 then 1 else 0) + (if b = 0 then 1 else 0)
          ≤ (if b = 2 ∧ (0 : Nat) = 0 then 1 else 0)
            + (if (0 : Nat) = 0 ∧ e = 2 then 1 else 0) := by
        have hb_c : b = 0 ∨ b = 1 ∨ b = 2 := by omega
        have he_c : e = 0 ∨ e = 1 ∨ e = 2 := by omega
        rcases hb_c with rfl | rfl | rfl <;> rcases he_c with rfl | rfl | rfl <;> simp <;> omega
      omega
    · by_cases hd1 : d = 1
      · subst hd1
        have hmid : (if e = 0 then 1 else 0) + (if b = 0 then 1 else 0) ≤ 1 := by
          split <;> split <;> omega
        have hrhs : (if (1 : Nat) = 1 then 1 else 0) = 1 := rfl
        omega
      · have hd2 : d = 2 := by omega
        subst hd2
        have hdf : 2 + f ≥ 2 := by omega
        have had : a + 2 ≥ 2 := by omega
        simp [hdf, had]
  · simp only [hbe, ↓reduceIte]
    by_cases hd2 : d = 2
    · subst hd2
      have hdf : 2 + f ≥ 2 := by omega
      have had : a + 2 ≥ 2 := by omega
      simp [hdf, had]
    · by_cases hd1 : d = 1
      · subst hd1
        simp
      · have hd0 : d = 0 := by omega
        subst hd0
        simp

theorem K_spont_pointwise {m : Nat} {c : Fin m → Nat} (hc : Valid c) (i : Fin m) :
    eR (spont c) i + eL (spont c) (prevIdx i) + uOne (spont c) i
      ≤ eR c (prevIdx i) + eL c i + uOne c i := by
  unfold eR eL uOne spont
  rw [nextIdx_prevIdx, prevIdx_nextIdx]
  exact K_spont_arith _ _ _ _ _
    (hc (prevIdx (prevIdx i))) (hc (prevIdx i)) (hc i) (hc (nextIdx i)) (hc (nextIdx (nextIdx i)))

theorem K_spont_le {m : Nat} (hm : 3 ≤ m) {c : Fin m → Nat} (hc : Valid c) :
    K (spont c) ≤ K c := by
  have hm1 : 1 ≤ m := by omega
  unfold K kLoc
  have hL : sumFin (fun i => eR (spont c) i + eL (spont c) i + uOne (spont c) i)
      = sumFin (fun i => eR (spont c) i + eL (spont c) (prevIdx i) + uOne (spont c) i) := by
    rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add]
    rw [sumFin_shift_prev hm1 (eL (spont c))]
  have hR : sumFin (fun i => eR c i + eL c i + uOne c i)
      = sumFin (fun i => eR c (prevIdx i) + eL c i + uOne c i) := by
    rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add]
    rw [sumFin_shift_prev hm1 (eR c)]
  rw [hL, hR]
  exact sumFin_le _ _ (K_spont_pointwise hc)

/-! ### Lemma 2: `K (seed c s) ≤ K c + 1` via 3-point local split -/

theorem K_seed_arith (p v n : Nat) (hp : p ≤ 2) (hv : v ≤ 2) (hn : n ≤ 2) :
    let v' := if v < 2 then v + 1 else 2
    ((if p = 2 ∧ v' = 0 then 1 else 0) + (if p = 0 ∧ v' = 2 then 1 else 0) + (if p = 1 then 1 else 0))
    + ((if v' = 2 ∧ n = 0 then 1 else 0) + (if v' = 0 ∧ n = 2 then 1 else 0) + (if v' = 1 then 1 else 0))
    ≤ ((if p = 2 ∧ v = 0 then 1 else 0) + (if p = 0 ∧ v = 2 then 1 else 0) + (if p = 1 then 1 else 0))
      + ((if v = 2 ∧ n = 0 then 1 else 0) + (if v = 0 ∧ n = 2 then 1 else 0) + (if v = 1 then 1 else 0))
      + 1 := by
  dsimp only
  have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv_cases with rfl | rfl | rfl
  · simp only [Nat.zero_lt_two, ↓reduceIte, Nat.zero_add]
    have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hp_cases with rfl | rfl | rfl <;> rcases hn_cases with rfl | rfl | rfl <;> simp
  · have h12 : (1 : Nat) < 2 := by omega
    simp only [h12, ↓reduceIte]
    have hp_cases : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hp_cases with rfl | rfl | rfl <;> rcases hn_cases with rfl | rfl | rfl <;> simp
  · have h22 : ¬ ((2 : Nat) < 2) := by omega
    simp only [h22, ↓reduceIte]
    omega

theorem K_seed_le {m : Nat} (hm : 3 ≤ m) {c : Fin m → Nat} (hc : Valid c) (s : Fin m) :
    K (seed c s) ≤ K c + 1 := by
  unfold K
  have h1 : prevIdx s ≠ s := prevIdx_ne_self hm s
  have h2 : prevIdx s ≠ nextIdx s := prevIdx_ne_nextIdx hm s
  have h3 : s ≠ nextIdx s := (nextIdx_ne_self hm s).symm
  have hsplit := sumFin_split_three (kLoc (seed c s)) (kLoc c) (prevIdx s) s (nextIdx s) h1 h2 h3
    (by
      intro i hi1 hi2 _
      unfold kLoc eR eL uOne seed
      have hni : nextIdx i ≠ s := by
        intro heq
        have := congrArg prevIdx heq
        rw [prevIdx_nextIdx] at this
        exact hi1 this
      simp only [hi2, hni, ↓reduceIte]
      exact Nat.le_refl _)
  have hnext_eq : kLoc (seed c s) (nextIdx s) = kLoc c (nextIdx s) := by
    unfold kLoc eR eL uOne seed
    have hns : nextIdx s ≠ s := h3.symm
    have hnn : nextIdx (nextIdx s) ≠ s := by
      intro heq
      have := congrArg prevIdx heq
      rw [prevIdx_nextIdx] at this
      exact h2 this.symm
    simp only [hns, hnn, ↓reduceIte]
  have hloc :
      kLoc (seed c s) (prevIdx s) + kLoc (seed c s) s
      ≤ kLoc c (prevIdx s) + kLoc c s + 1 := by
    unfold kLoc eR eL uOne seed
    rw [nextIdx_prevIdx]
    have hps : prevIdx s ≠ s := h1
    have hns : nextIdx s ≠ s := h3.symm
    simp only [hps, hns, ↓reduceIte]
    exact K_seed_arith (c (prevIdx s)) (c s) (c (nextIdx s))
      (hc (prevIdx s)) (hc s) (hc (nextIdx s))
  omega

theorem K_step_le {m : Nat} (hm : 3 ≤ m) {c : Fin m → Nat} (hc : Valid c) (s : Fin m) :
    K (step c s) ≤ K c + 1 :=
  Nat.le_trans (K_seed_le hm (valid_spont hc) s) (Nat.add_le_add_right (K_spont_le hm hc) 1)

theorem K_run_le {m : Nat} (hm : 3 ≤ m) (T : Nat) (sched : Nat → Fin m) :
    K (run T sched) ≤ T := by
  induction T with
  | zero => rw [run, K_zero]; exact Nat.le_refl 0
  | succ t ih =>
    exact Nat.le_trans (K_step_le hm (valid_run t sched) (sched t)) (Nat.add_le_add_right ih 1)

/-! ### Lemma 3: Pointwise Charging (`W (spont c) ≤ W c + 2 * K c`) and Exact Slack -/

def rEdge {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  if c i = 2 ∧ c (nextIdx i) = 0 then 2
  else if c i = 1 ∧ c (nextIdx i) = 0 then 1
  else 0

def lEdge {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  if c i = 2 ∧ c (prevIdx i) = 0 then 2
  else if c i = 1 ∧ c (prevIdx i) = 0 then 1
  else 0

def selfOne {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  if c i = 1 ∧ c (prevIdx i) + c (nextIdx i) ≥ 2 then 1 else 0

def cap {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  2 * eR c i + 2 * eL c (prevIdx i) + 2 * uOne c i

def budget {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  rEdge c i + lEdge c i + selfOne c i

def supply {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  rEdge c (prevIdx i) + lEdge c (nextIdx i) + selfOne c i

def delta {m : Nat} (c : Fin m → Nat) (i : Fin m) : Nat :=
  spont c i - c i

theorem sumFin_cap {m : Nat} (hm : 1 ≤ m) (c : Fin m → Nat) :
    sumFin (cap c) = 2 * K c := by
  unfold cap K kLoc
  rw [sumFin_add, sumFin_add, sumFin_mul, sumFin_mul, sumFin_mul]
  rw [sumFin_shift_prev hm (eL c)]
  rw [sumFin_add, sumFin_add]
  omega

theorem sumFin_supply_eq_budget {m : Nat} (hm : 1 ≤ m) (c : Fin m → Nat) :
    sumFin (supply c) = sumFin (budget c) := by
  unfold supply budget
  rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add]
  rw [sumFin_shift_prev hm (rEdge c), sumFin_shift_next hm (lEdge c)]

theorem budget_le_cap_arith (p v n : Nat) (hp : p ≤ 2) (hv : v ≤ 2) (hn : n ≤ 2) :
    (if v = 2 ∧ n = 0 then 2 else if v = 1 ∧ n = 0 then 1 else 0)
    + (if v = 2 ∧ p = 0 then 2 else if v = 1 ∧ p = 0 then 1 else 0)
    + (if v = 1 ∧ p + n ≥ 2 then 1 else 0)
    ≤ 2 * (if v = 2 ∧ n = 0 then 1 else 0)
      + 2 * (if p = 0 ∧ v = 2 then 1 else 0)
      + 2 * (if v = 1 then 1 else 0) := by
  have hp_c : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  have hv_c : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have hn_c : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hv_c with rfl | rfl | rfl <;> rcases hp_c with rfl | rfl | rfl <;> rcases hn_c with rfl | rfl | rfl <;> simp

theorem budget_le_cap {m : Nat} {c : Fin m → Nat} (hc : Valid c) (i : Fin m) :
    budget c i ≤ cap c i := by
  unfold budget cap rEdge lEdge selfOne eR eL uOne
  rw [nextIdx_prevIdx]
  exact budget_le_cap_arith (c (prevIdx i)) (c i) (c (nextIdx i))
    (hc (prevIdx i)) (hc i) (hc (nextIdx i))

theorem delta_le_supply_arith (p v n : Nat) (hp : p ≤ 2) (hv : v ≤ 2) (hn : n ≤ 2) :
    (if p + n ≥ 2 then 2 else v) - v
    ≤ (if p = 2 ∧ v = 0 then 2 else if p = 1 ∧ v = 0 then 1 else 0)
      + (if n = 2 ∧ v = 0 then 2 else if n = 1 ∧ v = 0 then 1 else 0)
      + (if v = 1 ∧ p + n ≥ 2 then 1 else 0) := by
  have hp_c : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  have hv_c : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  have hn_c : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hv_c with rfl | rfl | rfl <;> rcases hp_c with rfl | rfl | rfl <;> rcases hn_c with rfl | rfl | rfl <;> simp

theorem delta_le_supply {m : Nat} {c : Fin m → Nat} (hc : Valid c) (i : Fin m) :
    delta c i ≤ supply c i := by
  unfold delta supply rEdge lEdge selfOne spont
  rw [nextIdx_prevIdx, prevIdx_nextIdx]
  exact delta_le_supply_arith (c (prevIdx i)) (c i) (c (nextIdx i))
    (hc (prevIdx i)) (hc i) (hc (nextIdx i))

theorem c_le_spont {m : Nat} {c : Fin m → Nat} (hc : Valid c) (i : Fin m) :
    c i ≤ spont c i := by
  unfold spont
  split
  · exact hc i
  · exact Nat.le_refl _

theorem W_spont_with_slacks {m : Nat} (hm : 1 ≤ m) {c : Fin m → Nat} (hc : Valid c) :
    W (spont c) + sumFin (fun i => supply c i - delta c i) + sumFin (fun i => cap c i - budget c i)
      = W c + 2 * K c := by
  have h1 : sumFin (fun i => c i + delta c i) = W (spont c) := by
    unfold W
    apply sumFin_congr
    intro i
    unfold delta
    have := c_le_spont hc i
    omega
  have h2 : sumFin (fun i => delta c i + (supply c i - delta c i)) = sumFin (supply c) := by
    apply sumFin_congr
    intro i
    have := delta_le_supply hc i
    omega
  have h3 : sumFin (fun i => budget c i + (cap c i - budget c i)) = sumFin (cap c) := by
    apply sumFin_congr
    intro i
    have := budget_le_cap hc i
    omega
  rw [sumFin_add] at h1 h2 h3
  rw [sumFin_supply_eq_budget hm c] at h2
  rw [sumFin_cap hm c] at h3
  unfold W at h1 ⊢
  omega

theorem W_spont_le {m : Nat} (hm : 1 ≤ m) {c : Fin m → Nat} (hc : Valid c) :
    W (spont c) ≤ W c + 2 * K c := by
  have h := W_spont_with_slacks hm hc
  omega

/-! ### Lemma 4: Exact Two-Step Slack Bound `W (spont (step c s)) ≤ W c + 4 * K c + 1` -/

theorem spont_eq_one_imp {m : Nat} {c : Fin m → Nat} {x : Fin m}
    (hx : spont c x = 1) : c x = 1 := by
  unfold spont at hx
  split at hx
  · omega
  · exact hx

theorem spont_eq_zero_imp {m : Nat} {c : Fin m → Nat} {x : Fin m}
    (hx : spont c x = 0) : c x = 0 := by
  unfold spont at hx
  split at hx
  · omega
  · exact hx

theorem spont_mono {m : Nat} {c d : Fin m → Nat} (hd : Valid d) (hle : ∀ i, c i ≤ d i) :
    ∀ i, spont c i ≤ spont d i := by
  intro i
  unfold spont
  have hp := hle (prevIdx i)
  have hn := hle (nextIdx i)
  have hi := hle i
  have hdi := hd i
  split <;> split <;> omega

theorem seed_mono {m : Nat} {c d : Fin m → Nat} (hle : ∀ i, c i ≤ d i) (s : Fin m) :
    ∀ i, seed c s i ≤ seed d s i := by
  intro i
  unfold seed
  have hi := hle i
  split
  · split <;> split <;> omega
  · exact hi

theorem two_step_pointwise_slack {m : Nat} (hm : 3 ≤ m) {c : Fin m → Nat} (hc : Valid c)
    (s i : Fin m) (hne : i ≠ s) :
    spont (seed (spont c) s) i - spont (spont c) i
      ≤ (supply c i - delta c i)
        + (supply (spont c) i - delta (spont c) i)
        + (cap (spont c) i - budget (spont c) i) := by
  let c1 := spont c
  have hc1 : Valid c1 := valid_spont hc
  have hseed_i : seed c1 s i = c1 i := by
    unfold seed; simp [hne]
  have hseed_p_le : seed c1 s (prevIdx i) ≤ c1 (prevIdx i) + 1 := by
    unfold seed; split <;> (try split) <;> omega
  have hseed_n_le : seed c1 s (nextIdx i) ≤ c1 (nextIdx i) + 1 := by
    unfold seed; split <;> (try split) <;> omega
  by_cases htriv : spont (seed c1 s) i ≤ spont c1 i
  · change spont (seed c1 s) i - spont c1 i ≤ _
    omega
  · change spont (seed c1 s) i - spont c1 i ≤
      (supply c i - delta c i) + (supply c1 i - delta c1 i) + (cap c1 i - budget c1 i)
    have hlt2 : spont c1 i < 2 := by
      have hv : Valid (spont (seed c1 s)) := valid_spont (valid_seed hc1 s)
      have := hv i
      omega
    have hc1_lt2 : c1 i < 2 := by
      have := c_le_spont hc1 i
      omega
    have hsum_c1 : c1 (prevIdx i) + c1 (nextIdx i) < 2 := by
      by_cases hge : c1 (prevIdx i) + c1 (nextIdx i) ≥ 2
      · have : spont c1 i = 2 := by unfold spont; simp [hge]
        omega
      · omega
    have hsp_c1 : spont c1 i = c1 i := by
      unfold spont; simp [Nat.not_le.mpr hsum_c1]
    have hsp_seed : spont (seed c1 s) i = 2 := by
      rw [hsp_c1] at htriv
      unfold spont at htriv ⊢
      rw [hseed_i] at htriv ⊢
      split at htriv
      · rename_i hge; simp [hge]
      · omega
    have hsum_seed : seed c1 s (prevIdx i) + seed c1 s (nextIdx i) ≥ 2 := by
      by_cases hlt : seed c1 s (prevIdx i) + seed c1 s (nextIdx i) ≥ 2
      · exact hlt
      · have : spont (seed c1 s) i = c1 i := by
          unfold spont; rw [hseed_i]; simp [hlt]
        omega
    have hsum_eq_one : c1 (prevIdx i) + c1 (nextIdx i) = 1 := by
      by_cases hp : prevIdx i = s
      · have hn_ne : nextIdx i ≠ s := fun hn => prevIdx_ne_nextIdx hm i (hp.trans hn.symm)
        have hsn : seed c1 s (nextIdx i) = c1 (nextIdx i) := by
          unfold seed; simp [hn_ne]
        omega
      · have hsp : seed c1 s (prevIdx i) = c1 (prevIdx i) := by
          unfold seed; simp [hp]
        omega
    have hdelta_c1 : delta c1 i = 0 := by
      unfold delta; omega
    by_cases hci1 : c1 i = 1
    · have hcap_bud : cap c1 i - budget c1 i ≥ 1 := by
        unfold cap budget rEdge lEdge selfOne eR eL uOne
        rw [nextIdx_prevIdx]
        have hp_c : c1 (prevIdx i) = 0 ∨ c1 (prevIdx i) = 1 := by omega
        rcases hp_c with hp0 | hp1
        · have hn1 : c1 (nextIdx i) = 1 := by omega
          simp [hci1, hp0, hn1]
        · have hn0 : c1 (nextIdx i) = 0 := by omega
          simp [hci1, hp1, hn0]
      omega
    · have hci0 : c1 i = 0 := by omega
      have hsup_c1 : supply c1 i ≥ 1 := by
        unfold supply rEdge lEdge selfOne
        rw [nextIdx_prevIdx, prevIdx_nextIdx]
        have hp_c : c1 (prevIdx i) = 0 ∨ c1 (prevIdx i) = 1 := by omega
        rcases hp_c with hp0 | hp1
        · have hn1 : c1 (nextIdx i) = 1 := by omega
          simp [hci0, hp0, hn1]
        · have hn0 : c1 (nextIdx i) = 0 := by omega
          simp [hci0, hp1, hn0]
      have hc_i0 : c i = 0 := spont_eq_zero_imp hci0
      have hdelta_c : delta c i = 0 := by
        unfold delta
        change c1 i - c i = 0
        rw [hci0, hc_i0]
      have hsup_c : supply c i ≥ 1 := by
        by_cases hp1 : c1 (prevIdx i) = 1
        · have hcp1 : c (prevIdx i) = 1 := spont_eq_one_imp hp1
          unfold supply rEdge lEdge selfOne
          rw [nextIdx_prevIdx, prevIdx_nextIdx]
          simp [hc_i0, hcp1]
        · have hn1 : c1 (nextIdx i) = 1 := by omega
          have hcn1 : c (nextIdx i) = 1 := spont_eq_one_imp hn1
          unfold supply rEdge lEdge selfOne
          rw [nextIdx_prevIdx, prevIdx_nextIdx]
          simp [hc_i0, hcn1]
      omega

theorem spont_seed_at_s {m : Nat} (hm : 3 ≤ m) (c : Fin m → Nat) (s : Fin m) :
    spont (seed c s) s ≤ spont c s + 1 := by
  unfold spont
  have hp : prevIdx s ≠ s := prevIdx_ne_self hm s
  have hn : nextIdx s ≠ s := nextIdx_ne_self hm s
  have hsp : seed c s (prevIdx s) = c (prevIdx s) := by unfold seed; simp [hp]
  have hsn : seed c s (nextIdx s) = c (nextIdx s) := by unfold seed; simp [hn]
  rw [hsp, hsn]
  split
  · omega
  · unfold seed; simp only [↓reduceIte]; split <;> omega

theorem W_two_step_le {m : Nat} (hm : 3 ≤ m) {c : Fin m → Nat} (hc : Valid c) (s : Fin m) :
    W (spont (step c s)) ≤ W c + 4 * K c + 1 := by
  have hm1 : 1 ≤ m := by omega
  let c1 := spont c
  have hc1 : Valid c1 := valid_spont hc
  let c2 := seed c1 s
  have hc2 : Valid c2 := valid_seed hc1 s
  let c3 := spont c2
  let c1' := spont c1
  have hle_c1_c2 : ∀ i, c1 i ≤ c2 i := by
    intro i; unfold c2 seed; split
    · split <;> (try have := hc1 i) <;> omega
    · exact Nat.le_refl _
  have hle_c1'_c3 : ∀ i, c1' i ≤ c3 i := spont_mono hc2 hle_c1_c2
  have h1 : prevIdx s ≠ s := prevIdx_ne_self hm s
  have h2 : prevIdx s ≠ nextIdx s := prevIdx_ne_nextIdx hm s
  have h3 : s ≠ nextIdx s := (nextIdx_ne_self hm s).symm
  have hsplit := sumFin_split_three c3 c1' (prevIdx s) s (nextIdx s) h1 h2 h3
    (by
      intro i hi1 hi2 hi3
      have hpi : prevIdx i ≠ s := by
        intro heq
        have := congrArg nextIdx heq
        rw [nextIdx_prevIdx] at this
        exact hi3 this
      have hni : nextIdx i ≠ s := by
        intro heq
        have := congrArg prevIdx heq
        rw [prevIdx_nextIdx] at this
        exact hi1 this
      have h1' : c2 (prevIdx i) = c1 (prevIdx i) := by unfold c2 seed; simp [hpi]
      have h2' : c2 (nextIdx i) = c1 (nextIdx i) := by unfold c2 seed; simp [hni]
      have h3' : c2 i = c1 i := by unfold c2 seed; simp [hi2]
      change spont c2 i ≤ spont c1 i
      unfold spont
      rw [h1', h2', h3']
      exact Nat.le_refl _)
  let S : Fin m → Nat := fun i =>
    (supply c i - delta c i) + (supply c1 i - delta c1 i) + (cap c1 i - budget c1 i)
  have hSa : c3 (prevIdx s) - c1' (prevIdx s) ≤ S (prevIdx s) :=
    two_step_pointwise_slack hm hc s (prevIdx s) h1
  have hSb : c3 (nextIdx s) - c1' (nextIdx s) ≤ S (nextIdx s) :=
    two_step_pointwise_slack hm hc s (nextIdx s) h3.symm
  have hSs : c3 s ≤ c1' s + 1 := spont_seed_at_s hm c1 s
  have hS_two : S (prevIdx s) + S (nextIdx s) ≤ sumFin S :=
    sumFin_two_le S (prevIdx s) (nextIdx s) h2
  have hS_sum : sumFin S =
      sumFin (fun i => supply c i - delta c i)
      + sumFin (fun i => supply c1 i - delta c1 i)
      + sumFin (fun i => cap c1 i - budget c1 i) := by
    unfold S
    rw [sumFin_add, sumFin_add]
  have hslack1 : sumFin c1 + sumFin (fun i => supply c i - delta c i) + sumFin (fun i => cap c i - budget c i) = sumFin c + 2 * K c :=
    W_spont_with_slacks hm1 hc
  have hslack2 : sumFin c1' + sumFin (fun i => supply c1 i - delta c1 i) + sumFin (fun i => cap c1 i - budget c1 i) = sumFin c1 + 2 * K c1 :=
    W_spont_with_slacks hm1 hc1
  have hK1 : K c1 ≤ K c := K_spont_le hm hc
  have ha_le := hle_c1'_c3 (prevIdx s)
  have hb_le := hle_c1'_c3 (nextIdx s)
  change sumFin c3 ≤ sumFin c + 4 * K c + 1
  omega

/-! ## Section 4: Two-Step Induction and Universal Lower Bound `2 * m ≤ T * (T - 1)` -/

theorem W_run_even {m : Nat} (hm : 3 ≤ m) (sched : Nat → Fin m) :
    ∀ k : Nat, W (run (2 * k) sched) ≤ 2 * k * (2 * k - 1)
  | 0 => by
    change W (zeroState m) ≤ 0
    rw [W_zero]
    exact Nat.le_refl 0
  | k + 1 => by
    have ih := W_run_even hm sched k
    have hK := K_run_le hm (2 * k) sched
    have hv := valid_run (2 * k) sched
    have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [heq]
    change W (seed (spont (step (run (2 * k) sched) (sched (2 * k)))) (sched (2 * k + 1)))
      ≤ (2 * k + 1 + 1) * (2 * k + 1 + 1 - 1)
    have h1 := W_seed_le (spont (step (run (2 * k) sched) (sched (2 * k)))) (sched (2 * k + 1))
    have h2 := W_two_step_le hm hv (sched (2 * k))
    cases k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add] at ih hK h1 h2 ⊢
      omega
    | succ k' =>
      have hsub1 : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
      have hsub2 : 2 * (k' + 1) + 1 + 1 - 1 = 2 * k' + 3 := by omega
      have hmul :
          2 * (k' + 1) * (2 * k' + 1) + 4 * (2 * (k' + 1)) + 2
          = (2 * (k' + 1) + 1 + 1) * (2 * k' + 3) := by
        have ha : 2 * (k' + 1) * (2 * k' + 1) = (2 * k' + 2) * (2 * k' + 1) := by
          congr 1
        have hb : (2 * k' + 2) * (2 * k' + 1) + (2 * k' + 2) * 2 = (2 * k' + 2) * (2 * k' + 3) := by
          rw [← Nat.mul_add]
        have hc' : (2 * k' + 2) * (2 * k' + 3) + 2 * (2 * k' + 3) = (2 * k' + 4) * (2 * k' + 3) := by
          rw [← Nat.add_mul]
        have hd : (2 * (k' + 1) + 1 + 1) * (2 * k' + 3) = (2 * k' + 4) * (2 * k' + 3) := by
          congr 1
        omega
      rw [hsub1] at ih
      rw [hsub2]
      omega

theorem W_run_odd {m : Nat} (hm : 3 ≤ m) (sched : Nat → Fin m) (k : Nat) :
    W (run (2 * k + 1) sched) ≤ (2 * k + 1) * (2 * k) + 1 := by
  have hm1 : 1 ≤ m := by omega
  have heven := W_run_even hm sched k
  have hK := K_run_le hm (2 * k) sched
  have hv := valid_run (2 * k) sched
  change W (seed (spont (run (2 * k) sched)) (sched (2 * k))) ≤ (2 * k + 1) * (2 * k) + 1
  have h1 := W_seed_le (spont (run (2 * k) sched)) (sched (2 * k))
  have h2 := W_spont_le hm1 hv
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add] at heven hK h1 h2 ⊢
    omega
  | succ k' =>
    have hsub : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
    rw [hsub] at heven
    have hmul :
        2 * (k' + 1) * (2 * k' + 1) + 2 * (2 * (k' + 1))
        = (2 * (k' + 1) + 1) * (2 * (k' + 1)) := by
      have ha : 2 * (k' + 1) * (2 * k' + 1) = (2 * k' + 1) * (2 * (k' + 1)) := Nat.mul_comm _ _
      have hb : (2 * k' + 1) * (2 * (k' + 1)) + 2 * (2 * (k' + 1))
          = (2 * k' + 1 + 2) * (2 * (k' + 1)) := (Nat.add_mul _ _ _).symm
      have hc' : (2 * k' + 1 + 2) * (2 * (k' + 1))
          = (2 * (k' + 1) + 1) * (2 * (k' + 1)) := by
        congr 1
      omega
    omega

theorem twin_quotient_universal_lower_bound {m : Nat} (hm : 3 ≤ m) (T : Nat)
    (sched : Nat → Fin m) (hall : ∀ i : Fin m, run T sched i = 2) :
    2 * m ≤ T * (T - 1) := by
  have hW : W (run T sched) = 2 * m := by
    unfold W
    rw [sumFin_congr _ (fun _ => 2) hall, sumFin_const, Nat.mul_comm]
  have hdiv : T = 2 * (T / 2) ∨ T = 2 * (T / 2) + 1 := by omega
  cases hdiv with
  | inl heven =>
    have hb := W_run_even hm sched (T / 2)
    rw [← heven, hW] at hb
    exact hb
  | inr hodd =>
    have hb := W_run_odd hm sched (T / 2)
    rw [← hodd, hW] at hb
    have ht1 : 2 * (T / 2) = T - 1 := by omega
    rw [ht1] at hb
    have hprod_even : T * (T - 1) % 2 = 0 := by
      rw [← ht1, Nat.mul_left_comm, Nat.mul_mod_right]
    omega

theorem twin_quotient_m_le {m : Nat} (hm : 3 ≤ m) (T : Nat)
    (sched : Nat → Fin m) (hall : ∀ i : Fin m, run T sched i = 2) :
    m ≤ T * (T - 1) / 2 := by
  have h := twin_quotient_universal_lower_bound hm T sched hall
  omega

/-! ## Section 5: Vertex-Level Quotient Commutation on `C_m[bar(K_2)]` -/

abbrev TwinState (m : Nat) := Fin m → Bool → Bool

def countOf {m : Nat} (B : TwinState m) (i : Fin m) : Nat :=
  (if B i false then 1 else 0) + (if B i true then 1 else 0)

theorem valid_countOf {m : Nat} (B : TwinState m) : Valid (countOf B) := by
  intro i; unfold countOf; cases B i false <;> cases B i true <;> simp

def vZero (m : Nat) : TwinState m := fun _ _ => false

def vSpont {m : Nat} (B : TwinState m) : TwinState m :=
  fun i b => if countOf B (prevIdx i) + countOf B (nextIdx i) ≥ 2 then true else B i b

def vSeed {m : Nat} (B : TwinState m) (s : Fin m × Bool) : TwinState m :=
  fun i b => if i = s.1 ∧ b = s.2 then true else B i b

def vStep {m : Nat} (B : TwinState m) (s : Fin m × Bool) : TwinState m :=
  vSeed (vSpont B) s

def vRun {m : Nat} : (T : Nat) → (Nat → Fin m × Bool) → TwinState m
  | 0, _ => vZero m
  | t + 1, sched => vStep (vRun t sched) (sched t)

theorem countOf_vSpont {m : Nat} (B : TwinState m) (i : Fin m) :
    countOf (vSpont B) i = spont (countOf B) i := by
  unfold countOf vSpont spont
  by_cases h : countOf B (prevIdx i) + countOf B (nextIdx i) ≥ 2
  · have h' :
        ((if B (prevIdx i) false = true then 1 else 0) + (if B (prevIdx i) true = true then 1 else 0)) +
        ((if B (nextIdx i) false = true then 1 else 0) + (if B (nextIdx i) true = true then 1 else 0)) ≥ 2 := h
    simp only [h, h', ↓reduceIte]
  · have h' :
        ¬ (((if B (prevIdx i) false = true then 1 else 0) + (if B (prevIdx i) true = true then 1 else 0)) +
        ((if B (nextIdx i) false = true then 1 else 0) + (if B (nextIdx i) true = true then 1 else 0)) ≥ 2) := h
    simp only [h, h', ↓reduceIte]

theorem countOf_vSeed_le {m : Nat} (B : TwinState m) (s : Fin m × Bool) (i : Fin m) :
    countOf (vSeed B s) i ≤ seed (countOf B) s.1 i := by
  unfold countOf vSeed seed
  by_cases hi : i = s.1
  · subst hi
    simp only [↓reduceIte, true_and]
    cases s.2 <;> cases B s.1 false <;> cases B s.1 true <;> simp
  · simp [hi]

theorem countOf_vRun_le {m : Nat} (T : Nat) (sched : Nat → Fin m × Bool) :
    ∀ i, countOf (vRun T sched) i ≤ run T (fun t => (sched t).1) i := by
  induction T with
  | zero =>
    intro i
    change countOf (vZero m) i ≤ zeroState m i
    unfold countOf vZero zeroState
    simp
  | succ t ih =>
    intro i
    change countOf (vSeed (vSpont (vRun t sched)) (sched t)) i
      ≤ seed (spont (run t (fun t => (sched t).1))) (sched t).1 i
    have h1 := countOf_vSeed_le (vSpont (vRun t sched)) (sched t) i
    have h2 : ∀ j, countOf (vSpont (vRun t sched)) j ≤ spont (run t (fun t => (sched t).1)) j := by
      intro j
      rw [countOf_vSpont]
      exact spont_mono (valid_run t (fun t => (sched t).1)) ih j
    have h3 := seed_mono h2 (sched t).1 i
    exact Nat.le_trans h1 h3

theorem vertex_twin_universal_lower_bound {m : Nat} (hm : 3 ≤ m) (T : Nat)
    (sched : Nat → Fin m × Bool) (hall : ∀ i b, vRun T sched i b = true) :
    2 * m ≤ T * (T - 1) := by
  apply twin_quotient_universal_lower_bound hm T (fun t => (sched t).1)
  intro i
  have hle := countOf_vRun_le T sched i
  have hv := valid_run T (fun t => (sched t).1) i
  have hc : countOf (vRun T sched) i = 2 := by
    unfold countOf
    rw [hall i false, hall i true]
    rfl
  omega

/-! ## Section 6: Exact Circulant Isomorphism `C_{2m}(1, m-1) ≅ C_m[bar(K_2)]` -/

def circAdj {m : Nat} (u v : Fin (2 * m)) : Prop :=
  let d := (v.val + 2 * m - u.val) % (2 * m)
  d = 1 ∨ d = 2 * m - 1 ∨ d = m - 1 ∨ d = m + 1

def twinAdj {m : Nat} (p q : Fin m × Bool) : Prop :=
  q.1 = prevIdx p.1 ∨ q.1 = nextIdx p.1

def toTwin {m : Nat} (hm : 3 ≤ m) (v : Fin (2 * m)) : Fin m × Bool :=
  (⟨v.val % m, Nat.mod_lt _ (by omega)⟩, Nat.ble m v.val)

def ofTwin {m : Nat} (p : Fin m × Bool) : Fin (2 * m) :=
  ⟨if p.2 then p.1.val + m else p.1.val, by
    have hp := p.1.isLt
    split <;> omega⟩

theorem mod_m_of_ge {m x : Nat} (hge : m ≤ x) (hlt : x < 2 * m) : x % m = x - m := by
  calc x % m = ((x - m) + m) % m := by congr 1; omega
    _ = (x - m) % m := Nat.add_mod_right (x - m) m
    _ = x - m := Nat.mod_eq_of_lt (by omega)

theorem ofTwin_toTwin {m : Nat} (hm : 3 ≤ m) (v : Fin (2 * m)) :
    ofTwin (toTwin hm v) = v := by
  apply Fin.ext
  unfold ofTwin toTwin
  dsimp only
  have hv := v.isLt
  by_cases h : m ≤ v.val
  · have hble : Nat.ble m v.val = true := Nat.ble_eq.mpr h
    simp only [hble, ↓reduceIte]
    rw [mod_m_of_ge h hv]
    omega
  · have hble : Nat.ble m v.val = false := by
      cases hb : Nat.ble m v.val
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
    simp only [hble]
    exact Nat.mod_eq_of_lt (by omega)

theorem toTwin_ofTwin {m : Nat} (hm : 3 ≤ m) (p : Fin m × Bool) :
    toTwin hm (ofTwin p) = p := by
  cases p with
  | mk i b =>
    have hi := i.isLt
    unfold toTwin ofTwin
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : i.val % m = i.val := Nat.mod_eq_of_lt hi
      have h2 : Nat.ble m i.val = false := by
        cases hb : Nat.ble m i.val
        · rfl
        · have := Nat.ble_eq.mp hb; omega
      simp [h1, h2]
    | true =>
      simp only [↓reduceIte]
      have h1 : (i.val + m) % m = i.val := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have h2 : Nat.ble m (i.val + m) = true := Nat.ble_eq.mpr (by omega)
      simp [h1, h2]

theorem prev_mod_eq {m x : Nat} (hm : 3 ≤ m) (hx : x < m) :
    (x + m - 1) % m = if x = 0 then m - 1 else x - 1 := by
  by_cases h0 : x = 0
  · rw [h0]; simp only [↓reduceIte]
    have : 0 + m - 1 = m - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · simp only [h0, ↓reduceIte]
    have : x + m - 1 = (x - 1) + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem next_mod_eq {m x : Nat} (hx : x < m) :
    (x + 1) % m = if x + 1 = m then 0 else x + 1 := by
  by_cases hlast : x + 1 = m
  · simp only [hlast, ↓reduceIte]
    rw [Nat.mod_self]
  · simp only [hlast, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

theorem circAdj_iff_twinAdj {m : Nat} (hm : 3 ≤ m) (u v : Fin (2 * m)) :
    circAdj u v ↔ twinAdj (toTwin hm u) (toTwin hm v) := by
  unfold circAdj twinAdj toTwin prevIdx nextIdx
  dsimp only
  have hu := u.isLt
  have hv := v.isLt
  have hfin : ∀ (a b : Fin m), a = b ↔ a.val = b.val := fun a b => ⟨congrArg Fin.val, Fin.ext⟩
  rw [hfin, hfin]
  dsimp only
  have hu_lt_m : u.val % m < m := Nat.mod_lt _ (by omega)
  rw [prev_mod_eq hm hu_lt_m, next_mod_eq hu_lt_m]
  have hd_mod : (v.val + 2 * m - u.val) % (2 * m) =
      if u.val ≤ v.val then v.val - u.val else v.val + 2 * m - u.val := by
    by_cases hvu : u.val ≤ v.val
    · simp only [hvu, ↓reduceIte]
      calc (v.val + 2 * m - u.val) % (2 * m)
          = ((v.val - u.val) + 2 * m) % (2 * m) := by congr 1; omega
        _ = (v.val - u.val) % (2 * m) := Nat.add_mod_right _ _
        _ = v.val - u.val := Nat.mod_eq_of_lt (by omega)
    · simp only [hvu, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hd_mod]
  by_cases hu_lo : u.val < m
  · have hum : u.val % m = u.val := Nat.mod_eq_of_lt hu_lo
    rw [hum]
    by_cases hv_lo : v.val < m
    · have hvm : v.val % m = v.val := Nat.mod_eq_of_lt hv_lo
      rw [hvm]
      by_cases hvu : u.val ≤ v.val <;> simp only [hvu, ↓reduceIte] <;> split <;> split <;> omega
    · have hvm : v.val % m = v.val - m := mod_m_of_ge (by omega) hv
      rw [hvm]
      have hvu : u.val ≤ v.val := by omega
      simp only [hvu, ↓reduceIte]
      split <;> split <;> omega
  · have hum : u.val % m = u.val - m := mod_m_of_ge (by omega) hu
    rw [hum]
    by_cases hv_lo : v.val < m
    · have hvm : v.val % m = v.val := Nat.mod_eq_of_lt hv_lo
      rw [hvm]
      have hvu : ¬ (u.val ≤ v.val) := by omega
      simp only [hvu, ↓reduceIte]
      split <;> split <;> omega
    · have hvm : v.val % m = v.val - m := mod_m_of_ge (by omega) hv
      rw [hvm]
      by_cases hvu : u.val ≤ v.val <;> simp only [hvu, ↓reduceIte] <;> split <;> split <;> omega

end B2TwinQuotientShadowGap

#print axioms B2TwinQuotientShadowGap.twin_quotient_universal_lower_bound
#print axioms B2TwinQuotientShadowGap.twin_quotient_m_le
#print axioms B2TwinQuotientShadowGap.vertex_twin_universal_lower_bound
#print axioms B2TwinQuotientShadowGap.circAdj_iff_twinAdj
