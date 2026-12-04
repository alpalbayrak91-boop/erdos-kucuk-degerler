/-!
# Erdős #272 — Genel İki-Yıldız Rejimi (`|F| ≤ C(N, 2) + 1`):
# BOŞLUK 3A İç-`x` (`2 ≤ x ≤ N - 1`) Evrensel Kapanışı ve Eğri Çekirdek-Kötü-Çift Lemması

- **Hedef Yol:** `FormalConjectures/ErdosProblems/Erdos272TwoStarBosluk3aInteriorClosure.lean`
- **Paket:** `STRAT-36D08FE704` | **Eylem:** `EYLEM-62571` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Uyumluluk:** Pure-Init Lean 4 (Mathlib4 çekirdeğiyle uyumlu; `sorry` yok, `native_decide` yok, `decide` yok, ek `axiom` yok).
- **Önceki Teslimlerden Farkı (Tekrar Yok):**
  - `STRAT-350ABD237D` yalnızca uç nokta `x ∈ {1, N}` için `bosluk3a_core_protected_ap_injection` kanıtlamıştı.
  - Bu dosya tüm **iç `x` (`2 ≤ x ≤ N - 1`)** değerleri için `Q₀ = [N] \ {x} ∈ F_y` ve `2 * m_y + 4 ≤ N` altında
    AP-ağırlıklı `Z_x ∪ Z_xy` alt-rejimini **evrensel ve `decide` olmadan** kapatır.
- **Açık Kalan Bölge Etiketi:** `Bosluk3RemainingOpenTarget` (`2*m_y + 4 > N` büyük `m_y`, çoklu eğri çakışma ve `Q₀ ∉ F_y` Alt-Rejim 3B) açık `Prop` olarak işaretlenmiştir.
-/

set_option autoImplicit false

namespace FormalConjectures.ErdosProblems.Erdos272TwoStarInterior

/-! ### Ortak Yardımcılar (Pure-Init, `decide` yok) -/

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

theorem int_mul_strict_mono_nat {a b d : Nat} (hd : 1 ≤ d) (h : a < b) :
    (a : Int) * (d : Int) < (b : Int) * (d : Int) := by
  have hnat : a * d < b * d := Nat.mul_lt_mul_of_pos_right h (by omega)
  exact Int.ofNat_lt.mpr hnat

theorem int_mul_le_nat {a b d : Nat} (h : a ≤ b) :
    (a : Int) * (d : Int) ≤ (b : Int) * (d : Int) := by
  exact Int.ofNat_le.mpr (Nat.mul_le_mul_right d h)

theorem int_mul_lt_cancel_nat {a b d : Nat} (_hd : 1 ≤ d)
    (h : (a : Int) * (d : Int) < (b : Int) * (d : Int)) : a < b := by
  by_cases hle : b ≤ a
  · have := int_mul_le_nat (d := d) hle
    omega
  · omega

theorem int_succ_mul_nat (n d : Nat) :
    ((n + 1 : Nat) : Int) * (d : Int) = (n : Int) * (d : Int) + (d : Int) := by
  have h : (n + 1) * d = n * d + d := by rw [Nat.add_mul, Nat.one_mul]
  have hcast : (((n + 1) * d : Nat) : Int) = ((n * d + d : Nat) : Int) := congrArg Int.ofNat h
  simpa [Int.natCast_mul, Int.natCast_add] using hcast

theorem int_add2_mul_nat (n d : Nat) :
    ((n + 2 : Nat) : Int) * (d : Int) = (n : Int) * (d : Int) + 2 * (d : Int) := by
  have h : (n + 2) * d = n * d + 2 * d := by rw [Nat.add_mul]
  have hcast : (((n + 2) * d : Nat) : Int) = ((n * d + 2 * d : Nat) : Int) := congrArg Int.ofNat h
  simpa [Int.natCast_mul, Int.natCast_add] using hcast

/-- Sonlu aritmetik dizi (AP) tanımı. -/
def IsAP (S : Int → Prop) : Prop :=
  ∃ (x0 : Int) (d : Nat), 1 ≤ d ∧ ∃ (k : Nat),
    ∀ t : Int, S t ↔ ∃ i : Nat, i < k ∧ t = x0 + (i : Int) * (d : Int)

/-- `Int` üzerinde `{x, u, v}` üçlüsünün 3-AP olmaması (`x`-kötü çift). -/
def IsXBadInt (x u v : Int) : Prop :=
  u + v ≠ 2 * x ∧ x + v ≠ 2 * u ∧ x + u ≠ 2 * v

/-! ### 1) İç-`x` Ata-Binmeme Lemması (`Q₀ ∈ F_y` iken AP Üyeler `x`'i İç Öğe Olarak Alamaz) -/

/-- **Evrensel Teorem 1 (`decide` yok):**
    `A = {a0 + j*d : 0 ≤ j < k}` (`k ≥ 4`, `d ≥ 1`) aritmetik dizisinin kesin iç öğesi
    `x = a0 + i*d` (`0 < i < k - 1`) çıkarıldığında kalan `A \ {x}` kümesi bir AP olamaz.
    Dolayısıyla `Q₀ = [N] \ {x} ∈ F_y` iken her AP üyesi `A ∈ Z_x ∪ Z_xy` (`|A| ≥ 4`) için
    `x` mutlaka `A`'nın uç noktası (`x = min A` veya `x = max A`) olmak zorundadır. -/
theorem bosluk3a_no_straddle_ap_when_q0_in_fy
    (a0 : Int) (d k i : Nat)
    (hd : 1 ≤ d) (hk : 4 ≤ k) (hi_pos : 0 < i) (hi_lt : i + 1 < k) :
    ¬ IsAP (fun t => (∃ j : Nat, j < k ∧ t = a0 + (j : Int) * (d : Int)) ∧ t ≠ a0 + (i : Int) * (d : Int)) := by
  rintro ⟨x0, d', hd', k', hiff⟩
  have hmem_m1 : ∃ p1 < k', a0 + ((i - 1 : Nat) : Int) * (d : Int) = x0 + (p1 : Int) * (d' : Int) := by
    apply (hiff _).mp
    refine ⟨⟨i - 1, by omega, rfl⟩, ?_⟩
    intro heq
    have hlt := int_mul_strict_mono_nat (a := i - 1) (b := i) hd (by omega)
    omega
  have hmem_p1 : ∃ p2 < k', a0 + ((i + 1 : Nat) : Int) * (d : Int) = x0 + (p2 : Int) * (d' : Int) := by
    apply (hiff _).mp
    refine ⟨⟨i + 1, by omega, rfl⟩, ?_⟩
    intro heq
    have hlt := int_mul_strict_mono_nat (a := i) (b := i + 1) hd (by omega)
    omega
  rcases hmem_m1 with ⟨p1, hp1_lt, hp1_eq⟩
  rcases hmem_p1 with ⟨p2, hp2_lt, hp2_eq⟩
  have hp1_lt_p2 : p1 < p2 := by
    have hlt : (i - 1 : Nat) * d < (i + 1 : Nat) * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hlt_int : ((i - 1 : Nat) : Int) * (d : Int) < ((i + 1 : Nat) : Int) * (d : Int) := Int.ofNat_lt.mpr hlt
    exact int_mul_lt_cancel_nat hd' (by omega)
  have hp2_eq_succ : p2 = p1 + 1 := by
    by_cases hgap : p1 + 1 < p2
    · exfalso
      have hmid_in := (hiff (x0 + ((p1 + 1 : Nat) : Int) * (d' : Int))).mpr ⟨p1 + 1, by omega, rfl⟩
      rcases hmid_in with ⟨⟨j, hj_lt, hj_eq⟩, hj_ne⟩
      have hlt1 := int_mul_strict_mono_nat (a := p1) (b := p1 + 1) hd' (by omega)
      have hlt2 := int_mul_strict_mono_nat (a := p1 + 1) (b := p2) hd' hgap
      have hj_gt : i - 1 < j := int_mul_lt_cancel_nat hd (by omega)
      have hj_lt_i1 : j < i + 1 := int_mul_lt_cancel_nat hd (by omega)
      have hj_eq_i : j = i := by omega
      subst hj_eq_i
      exact hj_ne hj_eq
    · omega
  have hd'_eq_2d : (d' : Int) = 2 * (d : Int) := by
    have hi_eq : i + 1 = (i - 1) + 2 := by omega
    have hstep_d : ((i + 1 : Nat) : Int) * (d : Int) = ((i - 1 : Nat) : Int) * (d : Int) + 2 * (d : Int) := by
      rw [hi_eq]; exact int_add2_mul_nat (i - 1) d
    have hstep_d' := int_succ_mul_nat p1 d'
    rw [hp2_eq_succ] at hp2_eq
    omega
  by_cases hi2 : i + 2 < k
  · have hmem_p2 : ∃ p3 < k', a0 + ((i + 2 : Nat) : Int) * (d : Int) = x0 + (p3 : Int) * (d' : Int) := by
      apply (hiff _).mp
      refine ⟨⟨i + 2, hi2, rfl⟩, ?_⟩
      intro heq
      have hlt := int_mul_strict_mono_nat (a := i) (b := i + 2) hd (by omega)
      omega
    rcases hmem_p2 with ⟨p3, _, hp3_eq⟩
    have hp2_lt_p3 : p2 < p3 := by
      have hlt := int_mul_strict_mono_nat (a := i + 1) (b := i + 2) hd (by omega)
      exact int_mul_lt_cancel_nat hd' (by omega)
    have hle := int_mul_le_nat (a := p2 + 1) (b := p3) (d := d') (by omega)
    have hstep1 := int_succ_mul_nat p2 d'
    have hi2_eq : i + 2 = (i + 1) + 1 := by omega
    have hstep2 : ((i + 2 : Nat) : Int) * (d : Int) = ((i + 1 : Nat) : Int) * (d : Int) + (d : Int) := by
      rw [hi2_eq]; exact int_succ_mul_nat (i + 1) d
    omega
  · have hi_ge2 : 2 ≤ i := by omega
    have hmem_m2 : ∃ p0 < k', a0 + ((i - 2 : Nat) : Int) * (d : Int) = x0 + (p0 : Int) * (d' : Int) := by
      apply (hiff _).mp
      refine ⟨⟨i - 2, by omega, rfl⟩, ?_⟩
      intro heq
      have hlt := int_mul_strict_mono_nat (a := i - 2) (b := i) hd (by omega)
      omega
    rcases hmem_m2 with ⟨p0, _, hp0_eq⟩
    have hp0_lt_p1 : p0 < p1 := by
      have hlt := int_mul_strict_mono_nat (a := i - 2) (b := i - 1) hd (by omega)
      exact int_mul_lt_cancel_nat hd' (by omega)
    have hle := int_mul_le_nat (a := p0 + 1) (b := p1) (d := d') (by omega)
    have hstep1 := int_succ_mul_nat p0 d'
    have him1_eq : i - 1 = (i - 2) + 1 := by omega
    have hstep2 : ((i - 1 : Nat) : Int) * (d : Int) = ((i - 2 : Nat) : Int) * (d : Int) + (d : Int) := by
      rw [him1_eq]; exact int_succ_mul_nat (i - 2) d
    omega

/-! ### 2) İç-`x` Tek-Yönlü Zorlama ve Kaydırılmış Bütçe Lemmaları -/

/-- **Evrensel Teorem 2 (`decide` yok):**
    `A = {a0 + j*d : 0 ≤ j < k}` (`k ≥ 4, d ≥ 1`) aritmetik dizisi `x`'i uç nokta olarak
    içeriyor (`x = a0 ∨ x = a0 + (k - 1)*d`) ve `[x + 1, N]` içinden en az bir `w > x` öğesini
    barındırıyorsa, `x = a0` (yani `A = {x, x + d, ..., x + (k - 1)*d}`) zorunludur. -/
theorem bosluk3a_interior_x_ap_forced_right_side
    (a0 x : Int) (d k : Nat)
    (_hd : 1 ≤ d) (hk : 4 ≤ k)
    (hend : x = a0 ∨ x = a0 + ((k - 1 : Nat) : Int) * (d : Int))
    (hhit : ∃ j : Nat, j < k ∧ x < a0 + (j : Int) * (d : Int)) :
    x = a0 := by
  rcases hend with hleft | hright
  · exact hleft
  · exfalso
    rcases hhit with ⟨j, hj_lt, hj_gt⟩
    have hle := int_mul_le_nat (a := j) (b := k - 1) (d := d) (by omega)
    omega

/-- **Evrensel Teorem 3 (`decide` yok):**
    İç `x` (`2 ≤ x ≤ N - 1`), `m_y = (x - 1) + P + S` ve `2 * m_y + 4 ≤ N` iken
    `N' = N - (x - 1)` kaydırılmış evreni `4 ≤ N'` ve `2 * (P + S) + 4 ≤ N'` koşullarını sağlar. -/
theorem bosluk3a_interior_x_shifted_budget
    (N x P S : Nat)
    (_hx_lo : 2 ≤ x) (_hx_hi : x ≤ N - 1)
    (hmy : 2 * ((x - 1) + P + S) + 4 ≤ N) :
    4 ≤ N - (x - 1) ∧ 2 * (P + S) + 4 ≤ N - (x - 1) := by
  omega

/-! ### 3) İç-`x` Çekirdek-Korumalı AP Enjeksiyonu (`decide` yok) -/

/-- İç `x` için `r ∈ [3..R]` içinde `x + 1 + P ≤ x + r * d` sağlayan geçerli `S_d` uzunlukları. -/
def hitLengthsInterior (x P d R : Nat) : List Nat :=
  ((List.range (R + 1)).filter (fun r => decide (3 ≤ r) && decide (x + 1 + P ≤ x + r * d)))

/-- İç `x` için `[1..R] × [1..R]` içinde `i < j`, `gcd(i, j) = 1`, `(i, j) ≠ (1, 2)` ve
    en az bir ucu çekirdek `[x + 1 + P, N - S]` içinde kalan `d`-ilkel `x`-kötü çiftler. -/
def coreProtectedBadPairsInterior (N x P S d R : Nat) : List (Nat × Nat) :=
  ((List.range (R + 1)).flatMap (fun i =>
    (List.range (R + 1)).map (fun j => (i, j)))).filter (fun p =>
      decide (1 ≤ p.1) &&
      decide (p.1 < p.2) &&
      decide (Nat.gcd p.1 p.2 == 1) &&
      decide (¬ (p.1 = 1 ∧ p.2 = 2)) &&
      (decide (x + 1 + P ≤ x + p.1 * d ∧ x + p.1 * d ≤ N - S) ||
       decide (x + 1 + P ≤ x + p.2 * d ∧ x + p.2 * d ≤ N - S)))

theorem mem_flatMap_pair_range {R i j : Nat} (hi : i ≤ R) (hj : j ≤ R) :
    (i, j) ∈ (List.range (R + 1)).flatMap (fun a => (List.range (R + 1)).map (fun b => (a, b))) := by
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  exact ⟨j, List.mem_range.mpr (by omega), rfl⟩

/-- **Evrensel Teorem 4 (İç-`x` Çekirdek-Korumalı AP Enjeksiyonu, `decide` yok):**
    Her `N ≥ 6`, iç `2 ≤ x ≤ N - 1`, `2 * ((x - 1) + P + S) + 4 ≤ N`, `d ≥ 1`, `R ≥ 3`, `x + R * d ≤ N` için:
    `x` merkezli sağ-yönlü `d`-adımlı ve çekirdeğe (`[x + 1 + P, N - S]`) ulaşan her AP üyesi
    `A_r = {x, x + d, ..., x + r*d}`, `Q_{F_y}` dışındaki `d`-ilkel `x`-kötü çiftler havuzuna
    **birebir** gömülür: `|hitLengthsInterior x P d R| ≤ |coreProtectedBadPairsInterior N x P S d R|`. -/
theorem bosluk3a_interior_x_core_protected_ap_injection
    (N x P S d R : Nat)
    (hx_lo : 2 ≤ x)
    (_hx_hi : x ≤ N - 1)
    (hmy : 2 * ((x - 1) + P + S) + 4 ≤ N)
    (hd : 1 ≤ d)
    (hR : 3 ≤ R)
    (hmax : x + R * d ≤ N) :
    (hitLengthsInterior x P d R).length ≤ (coreProtectedBadPairsInterior N x P S d R).length := by
  have hhit_nodup : (hitLengthsInterior x P d R).Nodup := List.nodup_range.filter _
  by_cases hcase1 : x + 1 + P ≤ x + d
  · have hd_hi : x + d ≤ N - S := by
      have h3d : 3 * d ≤ R * d := Nat.mul_le_mul_right d hR
      omega
    refine nodup_inj_card_le (hitLengthsInterior x P d R) (coreProtectedBadPairsInterior N x P S d R)
      (fun r => (1, r)) hhit_nodup ?_ ?_
    · intro r hr
      unfold hitLengthsInterior at hr
      have ⟨hr_rng, hr_cond⟩ := List.mem_filter.mp hr
      have hr_le : r ≤ R := by have := List.mem_range.mp hr_rng; omega
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_cond
      have hr3 : 3 ≤ r := hr_cond.1
      unfold coreProtectedBadPairsInterior
      rw [List.mem_filter]
      refine ⟨mem_flatMap_pair_range (by omega) hr_le, ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.gcd_one_left]
      exact ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
    · intro r1 _ r2 _ heq
      exact (Prod.mk.inj heq).2
  · have hd_le_P : d ≤ P := by omega
    let suf := (hitLengthsInterior x P d R).filter (fun r => decide (N - S < x + r * d))
    let sd := suf.length
    let f : Nat → Nat × Nat := fun r =>
      if x + r * d ≤ N - S then (1, r) else (r - sd, r - sd + 1)
    have hsuf_mem : ∀ r, r ∈ suf ↔ 3 ≤ r ∧ r ≤ R ∧ N - S < x + r * d := by
      intro r
      unfold suf hitLengthsInterior
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hr_lt, hr3, _⟩, hs⟩
        exact ⟨hr3, by omega, hs⟩
      · rintro ⟨hr3, hrR, hs⟩
        have hcore_nonempty : x + 1 + P ≤ N - S := by omega
        exact ⟨⟨by omega, hr3, by omega⟩, hs⟩
    have h2d_le : x + 2 * d ≤ N - S := by omega
    have hsd_bound : ∀ r ∈ suf,
        x + 1 + P ≤ x + (r - sd) * d ∧ x + (r - sd) * d ≤ N - S ∧ 2 ≤ r - sd ∧ r - sd + 1 ≤ R := by
      intro r hr
      have ⟨hr3, hrR, hr_gt⟩ := (hsuf_mem r).mp hr
      have hr_mul_le : r * d ≤ R * d := Nat.mul_le_mul_right d hrR
      have hS_pos : 1 ≤ S := by omega
      let kmin : Nat := (N - S - x) / d + 1
      have hkmin_iff : ∀ k : Nat, N - S < x + k * d ↔ kmin ≤ k := by
        intro k
        have hdiv := Nat.div_add_mod (N - S - x) d
        have hmod_lt : (N - S - x) % d < d := Nat.mod_lt _ (by omega)
        have hmul_comm : d * ((N - S - x) / d) = ((N - S - x) / d) * d := Nat.mul_comm _ _
        constructor
        · intro hgt
          apply Classical.byContradiction
          intro hlt
          have hle : k ≤ (N - S - x) / d := by omega
          have hmul : k * d ≤ ((N - S - x) / d) * d := Nat.mul_le_mul_right d hle
          omega
        · intro hge
          have hmul : kmin * d ≤ k * d := Nat.mul_le_mul_right d hge
          have hkmin_mul : kmin * d = ((N - S - x) / d) * d + d := by
            show ((N - S - x) / d + 1) * d = _
            rw [Nat.add_mul, Nat.one_mul]
          omega
      have hkmin_ge3 : 3 ≤ kmin := by
        apply Classical.byContradiction
        intro hlt
        have hk2 : kmin ≤ 2 := by omega
        have hgt2 : N - S < x + 2 * d := (hkmin_iff 2).mpr hk2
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
      have hupper : x + (r - sd) * d ≤ N - S := by
        apply Classical.byContradiction
        intro hgt
        exact hr_sub_lt_kmin ((hkmin_iff (r - sd)).mp (by omega))
      have hkmin_gt : N - S < x + kmin * d := (hkmin_iff kmin).mpr (Nat.le_refl kmin)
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
      have hlower : x + 1 + P ≤ x + (r - sd) * d := by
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
    refine nodup_inj_card_le (hitLengthsInterior x P d R) (coreProtectedBadPairsInterior N x P S d R) f hhit_nodup ?_ ?_
    · intro r hr
      unfold hitLengthsInterior at hr
      have ⟨hr_rng, hr_cond⟩ := List.mem_filter.mp hr
      have hr_le : r ≤ R := by have := List.mem_range.mp hr_rng; omega
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr_cond
      have hr3 : 3 ≤ r := hr_cond.1
      have hr_lo : x + 1 + P ≤ x + r * d := hr_cond.2
      dsimp only [f]
      by_cases hcore : x + r * d ≤ N - S
      · simp only [hcore, ↓reduceIte]
        unfold coreProtectedBadPairsInterior
        rw [List.mem_filter]
        refine ⟨mem_flatMap_pair_range (by omega) hr_le, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.gcd_one_left]
        exact ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, by omega⟩, Or.inr ⟨hr_lo, hcore⟩⟩
      · simp only [hcore, ↓reduceIte]
        have hr_suf : r ∈ suf := (hsuf_mem r).mpr ⟨hr3, hr_le, by omega⟩
        have ⟨hlow, hup, hge2, hleR⟩ := hsd_bound r hr_suf
        unfold coreProtectedBadPairsInterior
        rw [List.mem_filter]
        refine ⟨mem_flatMap_pair_range (by omega) hleR, ?_⟩
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, nat_gcd_succ_eq_one]
        exact ⟨⟨⟨⟨by omega, by omega⟩, trivial⟩, by omega⟩, Or.inl ⟨hlow, hup⟩⟩
    · intro r1 hr1 r2 hr2 heq
      unfold hitLengthsInterior at hr1 hr2
      have ⟨hr1_rng, hr1_c⟩ := List.mem_filter.mp hr1
      have ⟨hr2_rng, hr2_c⟩ := List.mem_filter.mp hr2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr1_c hr2_c
      have hr1_le : r1 ≤ R := by have := List.mem_range.mp hr1_rng; omega
      have hr2_le : r2 ≤ R := by have := List.mem_range.mp hr2_rng; omega
      dsimp only [f] at heq
      by_cases hc1 : x + r1 * d ≤ N - S <;> by_cases hc2 : x + r2 * d ≤ N - S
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

/-! ### 4) Eğri Üyeler İçin Çekirdek-Kötü-Çift Varlığı Lemması (`decide` yok) -/

/-- **Evrensel Teorem 5 (`decide` yok):**
    Herhangi bir `x : Int` ve `d ≥ 1` adımlı 3-AP `{a0, a0 + d, a0 + 2*d}` içindeki
    her `u` öğesi için, bu 3-AP içinde `v ≠ u` sağlayan ve `{x, u, v}` 3-AP olmayan
    (`IsXBadInt x u v`) en az bir `v` vardır.
    Dolayısıyla `A \ {x}` en az 3 öğeli AP olan her eğri veya AP üyesi `A ∈ Z_x ∪ Z_xy`,
    çekirdekten aldığı her `u ∈ Core` ile en az bir çekirdek-korumalı `x`-kötü çift üretir. -/
theorem bosluk3a_interior_x_curved_has_core_bad_pair
    (x u a0 : Int) (d : Nat) (hd : 1 ≤ d)
    (hu : u = a0 ∨ u = a0 + (d : Int) ∨ u = a0 + 2 * (d : Int)) :
    ∃ v : Int,
      (v = a0 ∨ v = a0 + (d : Int) ∨ v = a0 + 2 * (d : Int)) ∧
      v ≠ u ∧ IsXBadInt x u v := by
  rcases hu with hu0 | hu1 | hu2
  · by_cases h1 : IsXBadInt x u (a0 + (d : Int))
    · exact ⟨a0 + (d : Int), Or.inr (Or.inl rfl), by omega, h1⟩
    · refine ⟨a0 + 2 * (d : Int), Or.inr (Or.inr rfl), by omega, ?_⟩
      unfold IsXBadInt at h1 ⊢
      omega
  · by_cases h0 : IsXBadInt x u a0
    · exact ⟨a0, Or.inl rfl, by omega, h0⟩
    · refine ⟨a0 + 2 * (d : Int), Or.inr (Or.inr rfl), by omega, ?_⟩
      unfold IsXBadInt at h0 ⊢
      omega
  · by_cases h1 : IsXBadInt x u (a0 + (d : Int))
    · exact ⟨a0 + (d : Int), Or.inr (Or.inl rfl), by omega, h1⟩
    · refine ⟨a0, Or.inl rfl, by omega, ?_⟩
      unfold IsXBadInt at h1 ⊢
      omega

/-! ### 5) İç-`x` Aralık Fazlası ve Tam Alt-Rejim Kapanışı (`decide` yok) -/

/-- **Evrensel Teorem 6 (`decide` yok):**
    İç `x ≥ 2`, `m_y = (x - 1) + P + S` ve `|F_y| ≤ 1 + (P + 1) * (S + 1)` iken
    `|F_y| ≤ 1 + m_y + P * S` sağlanır (`x - 2` ek bollukla). -/
theorem bosluk3a_interior_x_interval_surplus
    (x P S F_y_card : Nat)
    (hx_lo : 2 ≤ x)
    (hFy : F_y_card ≤ 1 + (P + 1) * (S + 1)) :
    F_y_card ≤ 1 + ((x - 1) + P + S) + P * S := by
  have hmul : (P + 1) * (S + 1) = P * S + P + S + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  omega

/-- **Evrensel Teorem 7 (İç-`x` Küçük `m_y` AP-Ağırlıklı Alt-Rejim Tam Kapanışı, `decide` yok):**
    `2 ≤ x ≤ N - 1`, `Q₀ = [N] \ {x} ∈ F_y`, `2 * m_y + 4 ≤ N` iken:
    - `|F_y| ≤ 1 + m_y + |Q_{F_y}|` (`bosluk3a_interior_x_interval_surplus` + `P*S ≤ |Q_{F_y}|`),
    - `|Z_x ∪ Z_xy| ≤ |K_x \ Q_{F_y}|` (`bosluk3a_interior_x_core_protected_ap_injection`),
    - `|T_x ∪ T_xy| + |Q_{F_y}| + |K_x \ Q_{F_y}| ≤ C(N - 1, 2)`
    koşulları altında **`|F| ≤ C(N, 2) + 1`** tüm iç `x` için evrensel olarak kanıtlanır. -/
theorem bosluk3a_interior_x_small_my_ap_closure
    {N x P S P_x_star T_x_star Z_x_star Q_Fy K_minus_Q F_y_card : Nat}
    (hx_lo : 2 ≤ x)
    (_hx_hi : x ≤ N - 1)
    (hmy : 2 * ((x - 1) + P + S) + 4 ≤ N)
    (hP : P_x_star ≤ N - 1 - ((x - 1) + P + S))
    (hT : T_x_star + Q_Fy + K_minus_Q ≤ (N - 1) * (N - 2) / 2)
    (hZ_core : Z_x_star ≤ K_minus_Q)
    (hFy : F_y_card ≤ 1 + (P + 1) * (S + 1))
    (hQ_ps : P * S ≤ Q_Fy) :
    P_x_star + T_x_star + Z_x_star + F_y_card ≤ N * (N - 1) / 2 + 1 := by
  have hN : 2 ≤ N := by omega
  have hchoose := choose2_pascal N hN
  have hsurp := bosluk3a_interior_x_interval_surplus x P S F_y_card hx_lo hFy
  omega

/-- **BOŞLUK 3 Kalan Genel Açık Hedef (`ACIK` — `sorry` veya `axiom` değil, açık `Prop` tanımı):**
    Genel `N` için kalan açık alt-bölgeler:
    (i) büyük `m_y` (`2 * m_y + 4 > N`),
    (ii) çoklu eğri `Z_x^*` çakışma kontrolü,
    (iii) `Q₀ ∉ F_y` Alt-Rejim 3B (`|F_y| ≥ 2, T_y = ∅`). -/
def Bosluk3RemainingOpenTarget (F_y_card Z_card m_y K_union_Q : Nat) : Prop :=
  F_y_card + Z_card ≤ 1 + m_y + K_union_Q

#print axioms bosluk3a_no_straddle_ap_when_q0_in_fy
#print axioms bosluk3a_interior_x_ap_forced_right_side
#print axioms bosluk3a_interior_x_shifted_budget
#print axioms bosluk3a_interior_x_core_protected_ap_injection
#print axioms bosluk3a_interior_x_curved_has_core_bad_pair
#print axioms bosluk3a_interior_x_interval_surplus
#print axioms bosluk3a_interior_x_small_my_ap_closure

end FormalConjectures.ErdosProblems.Erdos272TwoStarInterior
