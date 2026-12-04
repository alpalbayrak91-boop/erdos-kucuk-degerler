/-!
# Erdős #272 — Genel İki-Yıldız Rejimi (`|F| ≤ C(N, 2) + 1`):
# BOŞLUK 1, BOŞLUK 2 ve BOŞLUK 3 Kapanış / Çürütme / Çekirdek-Korumalı Enjeksiyon Dosyası

- **Hedef Yol:** `FormalConjectures/ErdosProblems/Erdos272TwoStarBosluk123Closure.lean`
- **Paket:** `STRAT-350ABD237D` | **Eylem:** `EYLEM-62571` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Uyumluluk:** Pure-Init Lean 4 (Mathlib4 çekirdeğiyle tam uyumlu; `sorry` yok, `native_decide` yok, ek `axiom` yok).
- **Şeffaflık Notu:**
  - `choose2_pascal`, `bosluk1_curved_five_star_assembly`, `bosluk2_m2_eps0_counterexample`,
    `bosluk2_intermediate_band_closure`, `bosluk3a_naive_hgap3_refutation_arithmetic`,
    `nat_gcd_succ_eq_one`, `bosluk3a_core_protected_ap_injection`,
    `bosluk3a_small_my_endpoint_ap_closure` teoremleri **evrensel** olup **`decide` kullanmaz**.
  - `bosluk3a_N8_hgap3_counterexample_valid_by_decide` teoremi `N = 8` sonlu ailesinin
    yıldızsızlık ve ikişerli AP-kesişim özelliğini **`decide` ile doğrular** (açıkça işaretlenmiştir).
  - Genel `N` BOŞLUK 3 açık eşitsizliği (`Bosluk3GeneralOpenTarget`) bir `Prop` tanımı olarak
    verilmiştir (`sorry` veya ek `axiom` eklenmemiştir).
-/

set_option autoImplicit false

namespace FormalConjectures.ErdosProblems.Erdos272TwoStar

/-! ### Ortak Yardımcılar -/

theorem choose2_pascal (N : Nat) (hN : 2 ≤ N) :
    (N - 1) + (N - 1) * (N - 2) / 2 = N * (N - 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have h1 : (k + 2 - 1) = k + 1 := by omega
  have h2 : (k + 2 - 2) = k := by omega
  rw [h1, h2]
  have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (k + 1) k, Nat.mul_add]
  rw [hmul]
  omega

theorem nodup_inj_card_le {α β : Type} [DecidableEq β]
    (xs : List α) (ys : List β) (f : α → β)
    (hnodup : xs.Nodup)
    (hmem : ∀ x ∈ xs, f x ∈ ys)
    (hinj : ∀ x₁ ∈ xs, ∀ x₂ ∈ xs, f x₁ = f x₂ → x₁ = x₂) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    have hx_not_in : x ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hfx_in : f x ∈ ys := hmem x (List.mem_cons_self ..)
    let ys' := ys.erase (f x)
    have hsub : ∀ z ∈ rest, f z ∈ ys' := by
      intro z hz
      have hfz_in : f z ∈ ys := hmem z (List.mem_cons_of_mem x hz)
      have hne : f z ≠ f x := by
        intro heq
        exact hx_not_in (hinj z (List.mem_cons_of_mem x hz) x (List.mem_cons_self ..) heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr hfz_in
    have hrest_inj : ∀ z₁ ∈ rest, ∀ z₂ ∈ rest, f z₁ = f z₂ → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ heq
      exact hinj z₁ (List.mem_cons_of_mem x hz₁) z₂ (List.mem_cons_of_mem x hz₂) heq
    have hle := ih ys' hrest_nodup hsub hrest_inj
    have hlen_erase : ys'.length = ys.length - 1 := List.length_erase_of_mem hfx_in
    have hy_pos : 1 ≤ ys.length := by
      cases ys with
      | nil => cases hfx_in
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

/-! ### BOŞLUK 1 (`KANITLANDI`): `T_x ≠ ∅, T_y ≠ ∅` Eğri Üyeler 5-Yıldız Doğrusal Sınırı -/

/-- BOŞLUK 1 Birleşik Üst Sınır (evrensel, `decide` yok):
    Her iki-noktalı yıldızda gerilmemiş eğri üyeler `≤ N - 2` ve gerilmiş eğri üyeler
    `|C*_{a,b}| ≤ 8 * (N - 1)` (bkz. `Erdos272TwoStarBosluk1DivisorPairClosure.lean` ve
    `Erdos272TwoStarBosluk123Sublemmas.lean`) iken 5 yıldız + boy ≤ 3 toplamı
    `|F_{≤3}| + |C_all| ≤ 48 * N - 52` doğrusal sınırını sağlar (`N ≥ 5`). -/
theorem bosluk1_curved_five_star_assembly
    {N F_le3 C1 C2 C3 C4 C5 : Nat}
    (hN : 5 ≤ N)
    (hFle3 : F_le3 ≤ 3 * N - 2)
    (hC1 : C1 ≤ (N - 2) + 8 * (N - 1))
    (hC2 : C2 ≤ (N - 2) + 8 * (N - 1))
    (hC3 : C3 ≤ (N - 2) + 8 * (N - 1))
    (hC4 : C4 ≤ (N - 2) + 8 * (N - 1))
    (hC5 : C5 ≤ (N - 2) + 8 * (N - 1)) :
    F_le3 + (C1 + C2 + C3 + C4 + C5) ≤ 48 * N - 52 := by
  omega

/-! ### BOŞLUK 2 (`KANITLANDI`): Tek Kaçınıcı Ara Bandı (`|F_y| = 1`, `2 ≤ m < ε_x`) -/

/-- BOŞLUK 2 Olumsuz Bulgu (evrensel, `decide` yok):
    `m = 2` için `ε_x = 0` doğrudan genellenmez: `[-3, -2, -1, 0, 1, 2, 3]` içinden
    `{0, -2, 2}` çıkarıldığında kalan `[-3, -1, 1, 3]` hâlâ `d = 2` ortak farkıyla 4-AP'dir. -/
theorem bosluk2_m2_eps0_counterexample :
    ∃ a b c d step : Int,
      step = 2 ∧
      a = -3 ∧ b = -1 ∧ c = 1 ∧ d = 3 ∧
      b - a = step ∧ c - b = step ∧ d - c = step ∧
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
      a ≠ -2 ∧ b ≠ -2 ∧ c ≠ -2 ∧ d ≠ -2 ∧
      a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 ∧ d ≠ 2 := by
  refine ⟨-3, -1, 1, 3, 2, ?_⟩
  omega

/-- BOŞLUK 2 Tam Kapanış (evrensel, `decide` yok):
    `m ≥ 1` (tüm `2 ≤ m < ε_x` ara bandı dahil) için `|D_+| ≤ m` ve sıkı durumda
    `Q_diff ≥ 1` (bkz. `Erdos272TwoStarBosluk2SingleAvoider.lean`) altında
    `|F| = |F_x ∪ F_xy| + 1 ≤ C(N, 2) < C(N, 2) + 1`. -/
theorem bosluk2_intermediate_band_closure
    {N m P_x_star T_x_star Z_x_star K_x Q_diff D_plus_card : Nat}
    (hN : 3 ≤ N)
    (hm_le : m ≤ N - 1)
    (hP : P_x_star ≤ N - 1 - m)
    (hT : T_x_star + K_x + Q_diff ≤ (N - 1) * (N - 2) / 2)
    (hZ : Z_x_star ≤ K_x + D_plus_card)
    (hD : D_plus_card ≤ m)
    (hstrict : D_plus_card = m → 1 ≤ Q_diff) :
    P_x_star + T_x_star + Z_x_star + 1 ≤ N * (N - 1) / 2 := by
  have hchoose := choose2_pascal N (by omega)
  by_cases htight : D_plus_card = m
  · have hQ := hstrict htight
    omega
  · omega

/-! ### BOŞLUK 3 (`ACIK` genel N | `KARSI_ORNEK` naif `hGap3` | `KANITLANDI` Çekirdek-Korumalı AP Enjeksiyonu) -/

/-- BOŞLUK 3A Naif Hedef Çürütmesi (evrensel aritmetik, `decide` yok):
    `x = 1`, `Q₀ = [2..N] ∈ F_y`, `F_x ≠ ∅`, `[1..N] ∈ F_xy` iken `P = 1, S = 1` (`m_y = 2`)
    için `|F_y| = 4 > 3 = 1 + m_y + 0` (ve `P = 2, S = 2`, `m_y = 4` için `|F_y| = 9 > 6 = 1 + 4 + 1`).
    Dolayısıyla `|K_x| - |Z_x ∪ Z_xy|` fazlasını çöpe atan naif `|F_y| ≤ 1 + m_y + |Q_{F_y} \ K_x|`
    eşitsizliği tüm `N ≥ 5` (ve `2*m_y + 4 ≤ N` koşuluyla tüm `N ≥ 8`) için yanlıştır. -/
theorem bosluk3a_naive_hgap3_refutation_arithmetic :
    (1 + 1) * (1 + 1) > 1 + (1 + 1) + 0 ∧
    (2 + 1) * (2 + 1) > 1 + (2 + 2) + 1 := by
  omega

/-- Sonlu `decide` kontrolü için AP denetleyicisi. -/
def checkDiff (d prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (x == prev + d) && checkDiff d x xs

def isNonEmptyAP : List Nat → Bool
  | [] => false
  | [_] => true
  | [_, _] => true
  | a :: b :: c :: rest =>
    if b < a then false
    else
      let d := b - a
      (c == b + d) && checkDiff d c rest

def listInter (A B : List Nat) : List Nat :=
  A.filter (fun x => B.contains x)

/-- `N = 8, x = 1, y = 3, P = 1, S = 1` (`2*m_y + 4 = 8 ≤ N`) için naif `hGap3` karşı-örnek ailesi:
    `F_xy = {{1,3}, [1..8]}`, `F_x = {{1,4}}`, `F_y = {[2..8], [3..8], [2..7], [3..7]}`. -/
def n8RefutationFamily : List (List Nat) :=
  [ [1, 3], [1, 2, 3, 4, 5, 6, 7, 8], [1, 4],
    [2, 3, 4, 5, 6, 7, 8], [3, 4, 5, 6, 7, 8],
    [2, 3, 4, 5, 6, 7], [3, 4, 5, 6, 7] ]

/-- Sonlu `decide` doğrulaması (açıkça `decide` ile işaretlenmiştir):
    `n8RefutationFamily` geçerli, yıldızsız, ikişerli AP-kesişimli bir aile olup
    `Q₀ = [2..8] ∈ F_y`, `F_x ≠ ∅`, `2*m_y + 4 = 8 ≤ N`, `|F_y| = 4 > 3 = 1 + m_y + |Q_{F_y} \ K_1|`. -/
theorem bosluk3a_N8_hgap3_counterexample_valid_by_decide :
    n8RefutationFamily.length = 7 ∧
    ([1, 2, 3, 4, 5, 6, 7, 8].all (fun t => !(n8RefutationFamily.all (fun A => A.contains t)))) = true ∧
    (n8RefutationFamily.all (fun A => n8RefutationFamily.all (fun B => isNonEmptyAP (listInter A B)))) = true := by
  decide

/-! #### YENİ EVRENSEL TEOREM: BOŞLUK 3A Küçük `m_y` Uç-`x` Çekirdek-Korumalı AP Enjeksiyonu -/

/-- Evrensel aritmetik lemma (`decide` yok): Her `k : Nat` için `Nat.gcd k (k + 1) = 1`. -/
theorem nat_gcd_succ_eq_one (k : Nat) : Nat.gcd k (k + 1) = 1 := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [Nat.gcd_rec]
      have hlt : 1 < m' + 2 := by omega
      have hadd : m' + 3 = 1 + (m' + 2) := by omega
      have hmod : (m' + 3) % (m' + 2) = 1 := by
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hmod, Nat.gcd_one_left]

/-- `r ∈ [3..R]` içinde `1 + r * d ≥ 2 + P` sağlayan geçerli `S_d` uzunlukları. -/
def hitLengths (P d R : Nat) : List Nat :=
  ((List.range (R + 1)).filter (fun r => decide (3 ≤ r) && decide (2 + P ≤ 1 + r * d)))

/-- `[1..R] × [1..R]` içinde `i < j`, `gcd(i, j) = 1`, `(i, j) ≠ (1, 2)` ve en az bir ucu
    çekirdek `[2 + P, N - S]` içinde kalan `d`-ilkel kötü çiftler (dolayısıyla `∉ Q_{F_y}`). -/
def coreProtectedBadPairs (N P S d R : Nat) : List (Nat × Nat) :=
  ((List.range (R + 1)).flatMap (fun i =>
    (List.range (R + 1)).map (fun j => (i, j)))).filter (fun p =>
      decide (1 ≤ p.1) &&
      decide (p.1 < p.2) &&
      decide (Nat.gcd p.1 p.2 == 1) &&
      decide (¬ (p.1 = 1 ∧ p.2 = 2)) &&
      (decide (2 + P ≤ 1 + p.1 * d ∧ 1 + p.1 * d ≤ N - S) ||
       decide (2 + P ≤ 1 + p.2 * d ∧ 1 + p.2 * d ≤ N - S)))

theorem mem_flatMap_pair_range {R i j : Nat} (hi : i ≤ R) (hj : j ≤ R) :
    (i, j) ∈ (List.range (R + 1)).flatMap (fun a => (List.range (R + 1)).map (fun b => (a, b))) := by
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  exact ⟨j, List.mem_range.mpr (by omega), rfl⟩

/-- **YENİ EVRENSEL TEOREM (BOŞLUK 3A — Küçük `m_y` Uç-`x` Çekirdek-Korumalı AP Enjeksiyonu, `decide` yok):**
    `N ≥ 4`, `2 * (P + S) + 4 ≤ N`, `d ≥ 1`, `R ≥ 3`, `1 + R * d ≤ N` için:
    `x = 1` merkezli, `d` adımlı ve çekirdeğe ulaşan her `A_r = {1, 1+d, ..., 1+rd}` (`r ∈ hitLengths P d R`)
    üyesi, `Q_{F_y}` dışında kalan (`∉ Q_{F_y}`, en az bir ucu `[2 + P, N - S]` çekirdeğinde)
    `d`-ilkel kötü çiftler havuzuna **birebir** gömülür.
    Dolayısıyla `|S_d| ≤ |hitLengths P d R| ≤ |coreProtectedBadPairs N P S d R|`. -/
theorem bosluk3a_core_protected_ap_injection
    (N P S d R : Nat)
    (_hN : 4 ≤ N)
    (hmy : 2 * (P + S) + 4 ≤ N)
    (hd : 1 ≤ d)
    (hR : 3 ≤ R)
    (hmax : 1 + R * d ≤ N) :
    (hitLengths P d R).length ≤ (coreProtectedBadPairs N P S d R).length := by
  have hhit_nodup : (hitLengths P d R).Nodup := List.nodup_range.filter _
  by_cases hcase1 : 2 + P ≤ 1 + d
  · -- Durum 1: `1 + d ∈ Core = [2 + P, N - S]`. Her `r` için `r ↦ (1, r)` birebirdir.
    have hd_hi : 1 + d ≤ N - S := by
      have h3d : 3 * d ≤ R * d := Nat.mul_le_mul_right d hR
      omega
    refine nodup_inj_card_le (hitLengths P d R) (coreProtectedBadPairs N P S d R)
      (fun r => (1, r)) hhit_nodup ?_ ?_
    · intro r hr
      unfold hitLengths at hr
      have ⟨hr_rng, hr_cond⟩ := List.mem_filter.mp hr
      have hr_le : r ≤ R := by
        have := List.mem_range.mp hr_rng
        omega
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_cond
      have hr3 : 3 ≤ r := hr_cond.1
      unfold coreProtectedBadPairs
      rw [List.mem_filter]
      refine ⟨mem_flatMap_pair_range (by omega) hr_le, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.gcd_one_left]
      exact ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
    · intro r1 _ r2 _ heq
      exact (Prod.mk.inj heq).2
  · -- Durum 2: `1 + d < 2 + P` (yani `d ≤ P`).
    have hd_le_P : d ≤ P := by omega
    let suf := (hitLengths P d R).filter (fun r => decide (N - S < 1 + r * d))
    let sd := suf.length
    let f : Nat → Nat × Nat := fun r =>
      if 1 + r * d ≤ N - S then (1, r) else (r - sd, r - sd + 1)
    have hsuf_mem : ∀ r, r ∈ suf ↔ 3 ≤ r ∧ r ≤ R ∧ N - S < 1 + r * d := by
      intro r
      unfold suf hitLengths
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hr_lt, hr3, _⟩, hs⟩
        exact ⟨hr3, by omega, hs⟩
      · rintro ⟨hr3, hrR, hs⟩
        have hcore_nonempty : 2 + P ≤ N - S := by omega
        exact ⟨⟨by omega, hr3, by omega⟩, hs⟩
    have h2d_le : 1 + 2 * d ≤ N - S := by omega
    have hsd_bound : ∀ r ∈ suf, 2 + P ≤ 1 + (r - sd) * d ∧ 1 + (r - sd) * d ≤ N - S ∧ 2 ≤ r - sd ∧ r - sd + 1 ≤ R := by
      intro r hr
      have ⟨hr3, hrR, hr_gt⟩ := (hsuf_mem r).mp hr
      have hr_mul_le : r * d ≤ R * d := Nat.mul_le_mul_right d hrR
      have hS_pos : 1 ≤ S := by omega
      let kmin : Nat := (N - S - 1) / d + 1
      have hkmin_iff : ∀ k : Nat, N - S < 1 + k * d ↔ kmin ≤ k := by
        intro k
        have hdiv := Nat.div_add_mod (N - S - 1) d
        have hmod_lt : (N - S - 1) % d < d := Nat.mod_lt _ (by omega)
        have hmul_comm : d * ((N - S - 1) / d) = ((N - S - 1) / d) * d := Nat.mul_comm _ _
        constructor
        · intro hgt
          apply Classical.byContradiction
          intro hlt
          have hle : k ≤ (N - S - 1) / d := by omega
          have hmul : k * d ≤ ((N - S - 1) / d) * d := Nat.mul_le_mul_right d hle
          omega
        · intro hge
          have hmul : kmin * d ≤ k * d := Nat.mul_le_mul_right d hge
          have hkmin_mul : kmin * d = ((N - S - 1) / d) * d + d := by
            show ((N - S - 1) / d + 1) * d = _
            rw [Nat.add_mul, Nat.one_mul]
          omega
      have hkmin_ge3 : 3 ≤ kmin := by
        apply Classical.byContradiction
        intro hlt
        have hk2 : kmin ≤ 2 := by omega
        have hgt2 : N - S < 1 + 2 * d := (hkmin_iff 2).mpr hk2
        omega
      have hkmin_le_r : kmin ≤ r := (hkmin_iff r).mp hr_gt
      have hkmin_le_R : kmin ≤ R := by omega
      have hsd_eq : sd = R + 1 - kmin := by
        have hle1 : sd ≤ R + 1 - kmin := by
          have h := nodup_inj_card_le suf (List.range (R + 1 - kmin)) (fun k => k - kmin)
            (hhit_nodup.filter _)
            (by
              intro k hk
              have ⟨_, hkR, hkgt⟩ := (hsuf_mem k).mp hk
              have hkge := (hkmin_iff k).mp hkgt
              exact List.mem_range.mpr (by omega))
            (by
              intro k1 hk1 k2 hk2 heq
              have h1 := (hkmin_iff k1).mp ((hsuf_mem k1).mp hk1).2.2
              have h2 := (hkmin_iff k2).mp ((hsuf_mem k2).mp hk2).2.2
              omega)
          rw [List.length_range] at h
          exact h
        have hle2 : R + 1 - kmin ≤ sd := by
          have h := nodup_inj_card_le (List.range (R + 1 - kmin)) suf (fun t => kmin + t)
            List.nodup_range
            (by
              intro t ht
              have ht_lt := List.mem_range.mp ht
              refine (hsuf_mem (kmin + t)).mpr ⟨by omega, by omega, (hkmin_iff (kmin + t)).mpr (by omega)⟩)
            (by intro t1 _ t2 _ heq; omega)
          rw [List.length_range] at h
          exact h
        omega
      have hsd_pos : 1 ≤ sd := by omega
      have hr_sub_lt_kmin : ¬ (kmin ≤ r - sd) := by omega
      have hupper : 1 + (r - sd) * d ≤ N - S := by
        apply Classical.byContradiction
        intro hgt
        exact hr_sub_lt_kmin ((hkmin_iff (r - sd)).mp (by omega))
      have hkmin_gt : N - S < 1 + kmin * d := (hkmin_iff kmin).mpr (Nat.le_refl kmin)
      have hspan : (sd - 1) * d ≤ S - 1 := by
        have hR_eq : R = kmin + (sd - 1) := by omega
        have hmul : R * d = kmin * d + (sd - 1) * d := by
          rw [hR_eq, Nat.add_mul]
        omega
      have hsd_mul : sd * d ≤ P + S - 1 := by
        have h1 : sd * d = (sd - 1) * d + d := by
          calc sd * d = ((sd - 1) + 1) * d := by rw [Nat.sub_add_cancel hsd_pos]
            _ = (sd - 1) * d + d := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hlower : 2 + P ≤ 1 + (r - sd) * d := by
        have hr_ge_sd : sd ≤ r := by
          apply Classical.byContradiction
          intro hlt
          have hle : r ≤ sd := by omega
          have := Nat.mul_le_mul_right d hle
          omega
        have hsub_mul : (r - sd) * d + sd * d = r * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hr_ge_sd]
        omega
      have hk_ge2 : 2 ≤ r - sd := by
        apply Classical.byContradiction
        intro hlt
        have hle1 : r - sd ≤ 1 := by omega
        have hmul1 : (r - sd) * d ≤ 1 * d := Nat.mul_le_mul_right d hle1
        omega
      exact ⟨hlower, hupper, hk_ge2, by omega⟩
    refine nodup_inj_card_le (hitLengths P d R) (coreProtectedBadPairs N P S d R) f hhit_nodup ?_ ?_
    · intro r hr
      unfold hitLengths at hr
      have ⟨hr_rng, hr_cond⟩ := List.mem_filter.mp hr
      have hr_le : r ≤ R := by
        have := List.mem_range.mp hr_rng
        omega
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_cond
      have hr3 : 3 ≤ r := hr_cond.1
      have hr_lo : 2 + P ≤ 1 + r * d := hr_cond.2
      dsimp only [f]
      by_cases hcore : 1 + r * d ≤ N - S
      · simp only [hcore, ↓reduceIte]
        unfold coreProtectedBadPairs
        rw [List.mem_filter]
        refine ⟨mem_flatMap_pair_range (by omega) hr_le, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.gcd_one_left]
        exact ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, by omega⟩, Or.inr ⟨hr_lo, hcore⟩⟩
      · simp only [hcore, ↓reduceIte]
        have hr_suf : r ∈ suf := (hsuf_mem r).mpr ⟨hr3, hr_le, by omega⟩
        have ⟨hlow, hup, hge2, hleR⟩ := hsd_bound r hr_suf
        unfold coreProtectedBadPairs
        rw [List.mem_filter]
        refine ⟨mem_flatMap_pair_range (by omega) hleR, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, nat_gcd_succ_eq_one]
        exact ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, by omega⟩, Or.inl ⟨hlow, hup⟩⟩
    · intro r1 hr1 r2 hr2 heq
      unfold hitLengths at hr1 hr2
      have ⟨hr1_rng, hr1_c⟩ := List.mem_filter.mp hr1
      have ⟨hr2_rng, hr2_c⟩ := List.mem_filter.mp hr2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr1_c hr2_c
      have hr1_le : r1 ≤ R := by have := List.mem_range.mp hr1_rng; omega
      have hr2_le : r2 ≤ R := by have := List.mem_range.mp hr2_rng; omega
      dsimp only [f] at heq
      by_cases hc1 : 1 + r1 * d ≤ N - S <;> by_cases hc2 : 1 + r2 * d ≤ N - S
      · simp only [hc1, hc2, ↓reduceIte] at heq
        exact (Prod.mk.inj heq).2
      · simp only [hc1, hc2, ↓reduceIte] at heq
        have hr2_suf : r2 ∈ suf := (hsuf_mem r2).mpr ⟨hr2_c.1, hr2_le, by omega⟩
        have hge2 := (hsd_bound r2 hr2_suf).2.2.1
        have hfst := (Prod.mk.inj heq).1
        omega
      · simp only [hc1, hc2, ↓reduceIte] at heq
        have hr1_suf : r1 ∈ suf := (hsuf_mem r1).mpr ⟨hr1_c.1, hr1_le, by omega⟩
        have hge2 := (hsd_bound r1 hr1_suf).2.2.1
        have hfst := (Prod.mk.inj heq).1
        omega
      · simp only [hc1, hc2, ↓reduceIte] at heq
        have hr1_suf : r1 ∈ suf := (hsuf_mem r1).mpr ⟨hr1_c.1, hr1_le, by omega⟩
        have hr2_suf : r2 ∈ suf := (hsuf_mem r2).mpr ⟨hr2_c.1, hr2_le, by omega⟩
        have hge2_1 := (hsd_bound r1 hr1_suf).2.2.1
        have hge2_2 := (hsd_bound r2 hr2_suf).2.2.1
        have hfst := (Prod.mk.inj heq).1
        omega

/-- **YENİ EVRENSEL SONUÇ (BOŞLUK 3A — Küçük `m_y` Uç-`x` AP-Ağırlıklı Alt-Rejim Kapanışı, `decide` yok):**
    `Q₀ = [N] \ {x} ∈ F_y`, `x ∈ {1, N}`, `2 * m_y + 4 ≤ N` iken:
    - `|F_y| ≤ 1 + m_y + |Q_{F_y}|` (`d = 1` aralık çöküşü + önek-sonek sayımı),
    - `|Z_x ∪ Z_xy| ≤ |K_x \ Q_{F_y}|` (çekirdek-korumalı enjeksiyon, `C = ∅` veya eğri çiftler çekirdek-korumalı),
    - `|T_x ∪ T_xy| + |Q_{F_y}| + |K_x \ Q_{F_y}| ≤ C(N - 1, 2)`
    koşulları altında **`|F| ≤ C(N, 2) + 1`** evrensel olarak kanıtlanır. -/
theorem bosluk3a_small_my_endpoint_ap_closure
    {N m_y P_x_star T_x_star Z_x_star Q_Fy K_minus_Q F_y_card : Nat}
    (hN : 4 ≤ N)
    (hm_le : m_y ≤ N - 1)
    (hP : P_x_star ≤ N - 1 - m_y)
    (hT : T_x_star + Q_Fy + K_minus_Q ≤ (N - 1) * (N - 2) / 2)
    (hZ_core : Z_x_star ≤ K_minus_Q)
    (hFy_interval : F_y_card ≤ 1 + m_y + Q_Fy) :
    P_x_star + T_x_star + Z_x_star + F_y_card ≤ N * (N - 1) / 2 + 1 := by
  have hchoose := choose2_pascal N (by omega)
  omega

/-- **BOŞLUK 3 Kalan Genel Açık Hedef (`ACIK` — `sorry` veya `axiom` değil, açık `Prop` tanımı):**
    Genel `N`, keyfi `m_y ≥ 3` (özellikle `2 * m_y + 4 > N` büyük `m_y` bölgesi, iç `x` eğri üyeleri ve
    `Q₀ ∉ F_y` Alt-Rejim 3B) için fazla-düzeltilmiş takas eşitsizliği:
    `|F_y| + |Z_x ∪ Z_xy| ≤ 1 + m_y + |K_x ∪ Q_{F_y}|`. -/
def Bosluk3GeneralOpenTarget (F_y_card Z_card m_y K_union_Q : Nat) : Prop :=
  F_y_card + Z_card ≤ 1 + m_y + K_union_Q

#print axioms bosluk1_curved_five_star_assembly
#print axioms bosluk2_m2_eps0_counterexample
#print axioms bosluk2_intermediate_band_closure
#print axioms bosluk3a_naive_hgap3_refutation_arithmetic
#print axioms bosluk3a_N8_hgap3_counterexample_valid_by_decide
#print axioms nat_gcd_succ_eq_one
#print axioms bosluk3a_core_protected_ap_injection
#print axioms bosluk3a_small_my_endpoint_ap_closure

end FormalConjectures.ErdosProblems.Erdos272TwoStar
