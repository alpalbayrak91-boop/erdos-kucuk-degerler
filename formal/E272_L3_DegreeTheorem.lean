import FormalConjectures.ErdosProblems.«272»

/-!
# Erdős 272 — Hedef L3 (Derece Teoremi: `card_le_choose_two_of_avoider` ve `card_filter_mem_le_choose_two`)

Neyi kanıtlar?
Her `N, z : ℕ`, `Q ⊆ {1..N}` (`z ∉ Q`) ve her üyesi `z`'yi içerip `Q`'yu boş olmayan bir aritmetik dizide kesen
AP-kesişimli `G` ailesi için `G.card ≤ N.choose 2` olduğunu (`card_le_choose_two_of_avoider`) ve bunun sonucu
olarak yıldızsız AP-kesişimli her `A` ailesinde her `z` öğesinin en çok `C(N,2)` üyede bulunduğunu
(`card_filter_mem_le_choose_two`) genel `N` için kanıtlar.
Yang'ın Lemma 3.3'ü bu dosyada 500x500 dinamik programlama yerine doğrudan temel totient alt sınırı
(`M ≥ 2` için `M^2 + 2M ≤ 4 * Φ(M)`) üzerinden tamamen öz-yeterli biçimde kanıtlanmıştır; `M ∈ [2, 179]`
sonlu taban aralığı `decide`, `M ≥ 180` kuyruğu ise rasyonel teleskopik toplamla kapatılır.

Neyi kanıtlamaz?
- Çoklu kaçınıcılı `t_ns(N) ≤ C(N,2) + 1` üst sınırını veya `t(N) = B(N)` ana sanısını kanıtlamaz.
- `HEDEFLER.lean`'daki `IsStarred`, `card_le_choose_two_of_avoider` ve `card_filter_mem_le_choose_two`
  tanım ve ifadeleri değiştirilmeden birebir korunmuştur.
-/

open Finset

namespace Erdos272

/-- Bir aile yıldızlıdır: bütün üyelerde ortak bir öğe var. -/
def IsStarred (A : Finset (Finset ℕ)) : Prop := ∃ x, ∀ S ∈ A, x ∈ S

section L3Helpers

/- ### Bölüm 1: Temel Totient Toplamı Alt Sınırı (4 * Φ(M) ≥ M^2 + 2M) -/

private def phiSum (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sum Nat.totient

private lemma card_filter_coprime_Icc {b : ℕ} (hb : 1 ≤ b) :
    ((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)).card = Nat.totient b := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · decide
  · rw [Nat.totient]
    congr 1
    ext a
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨ha1, hab⟩, hcop⟩
      refine ⟨?_, hcop.symm⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exfalso
        have := hcop.gcd_eq_one
        rw [Nat.gcd_self] at this
        omega
      · exact hlt
    · rintro ⟨hab, hcop⟩
      refine ⟨⟨?_, le_of_lt hab⟩, hcop.symm⟩
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      have := hcop.gcd_eq_one
      rw [Nat.gcd_zero_right] at this
      omega

private lemma sum_phiSum_div (M : ℕ) :
    (Finset.Icc 1 M).sum (fun d ↦ phiSum (M / d)) = M * (M + 1) / 2 := by
  classical
  let T : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p ↦ p.1 ≤ p.2)
  have hTcard : T.card = M * (M + 1) / 2 := by
    have h1 : T.card = (Finset.Icc 1 M).sum (fun b ↦ b) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := T) (t := Finset.Icc 1 M)
        (f := Prod.snd) (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
      have hbM : b ≤ M := (mem_Icc.mp hb).2
      have heq : T.filter (fun p ↦ p.2 = b) = (Finset.Icc 1 b).image (fun a ↦ (a, b)) := by
        ext ⟨a, b'⟩
        simp only [T, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨ha1, _⟩, _⟩, hab⟩, rfl⟩
          exact ⟨a, ⟨ha1, hab⟩, rfl, rfl⟩
        · rintro ⟨a', ⟨ha1, hab⟩, rfl, rfl⟩
          exact ⟨⟨⟨⟨ha1, le_trans hab hbM⟩, ⟨hb1, hbM⟩⟩, hab⟩, rfl⟩
      rw [heq, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
      omega
    rw [h1]
    have h2 : (Finset.Icc 1 M).sum (fun b ↦ b) = (Finset.range (M + 1)).sum (fun b ↦ b) := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos M)]
      simp only [zero_add]
      rfl
    rw [h2, Finset.sum_range_id]
    simp [mul_comm]
  rw [← hTcard]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := T) (t := Finset.Icc 1 M)
    (f := fun p ↦ Nat.gcd p.1 p.2) (by
      intro p hp
      have hp1 := mem_product.mp (mem_filter.mp hp).1
      have ha1 := (mem_Icc.mp hp1.1).1
      have hb1 := (mem_Icc.mp hp1.2).1
      have hbM := (mem_Icc.mp hp1.2).2
      have hpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
      have hle : Nat.gcd p.1 p.2 ≤ p.2 := Nat.gcd_le_right p.1 (by omega)
      exact mem_Icc.mpr ⟨hpos, le_trans hle hbM⟩)
  rw [hfib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hdpos : 0 < d := by omega
  let S_d : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 (M / d)) ×ˢ (Finset.Icc 1 (M / d))).filter
      (fun q ↦ q.1 ≤ q.2 ∧ Nat.Coprime q.1 q.2)
  have hbij : T.filter (fun p ↦ Nat.gcd p.1 p.2 = d) = S_d.image (fun q ↦ (d * q.1, d * q.2)) := by
    ext ⟨x, y⟩
    simp only [T, S_d, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hx1, hxM⟩, ⟨hy1, hyM⟩⟩, hxy⟩, hgcd⟩
      have hdx : d ∣ x := hgcd ▸ Nat.gcd_dvd_left x y
      have hdy : d ∣ y := hgcd ▸ Nat.gcd_dvd_right x y
      obtain ⟨a, rfl⟩ := hdx
      obtain ⟨b, rfl⟩ := hdy
      refine ⟨(a, b), ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, ?_⟩, rfl, rfl⟩
      · rcases Nat.eq_zero_or_pos a with rfl | hpos
        · simp at hx1
        · exact hpos
      · exact (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm]; exact hxM)
      · rcases Nat.eq_zero_or_pos b with rfl | hpos
        · simp at hy1
        · exact hpos
      · exact (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm]; exact hyM)
      · exact Nat.le_of_mul_le_mul_left hxy hdpos
      · rw [Nat.gcd_mul_left] at hgcd
        have : d * Nat.gcd a b = d * 1 := by simpa using hgcd
        exact Nat.eq_of_mul_eq_mul_left hdpos this
    · rintro ⟨⟨a, b⟩, ⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hab, hcop⟩, rfl, rfl⟩
      refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Nat.mul_le_mul_left d hab⟩, ?_⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · have := (Nat.le_div_iff_mul_le hdpos).mp haM; linarith
      · exact Nat.mul_pos (by omega) (by omega)
      · have := (Nat.le_div_iff_mul_le hdpos).mp hbM; linarith
      · rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  rw [hbij, card_image_of_injective _ (fun q₁ q₂ h ↦ by
    have h1 := Prod.mk.inj h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hdpos h1.1) (Nat.eq_of_mul_eq_mul_left hdpos h1.2))]
  have hfib2 := Finset.card_eq_sum_card_fiberwise (s := S_d) (t := Finset.Icc 1 (M / d))
    (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
  rw [hfib2, phiSum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
  have hbM : b ≤ M / d := (mem_Icc.mp hb).2
  have heq : S_d.filter (fun q ↦ q.2 = b) =
      ((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)).image (fun a ↦ (a, b)) := by
    ext ⟨a, b'⟩
    simp only [S_d, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨ha1, _⟩, _⟩, hab, hcop⟩, rfl⟩
      exact ⟨a, ⟨⟨ha1, hab⟩, hcop⟩, rfl, rfl⟩
    · rintro ⟨a', ⟨⟨ha1, hab⟩, hcop⟩, rfl, rfl⟩
      exact ⟨⟨⟨⟨ha1, le_trans hab hbM⟩, ⟨hb1, hbM⟩⟩, hab, hcop⟩, rfl⟩
  rw [heq, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), card_filter_coprime_Icc hb1]

private lemma totient_le_half_of_even {k : ℕ} (h2 : 2 ∣ k) : 2 * Nat.totient k ≤ k := by
  obtain ⟨m, rfl⟩ := h2
  have hsub : (Finset.range (2 * m)).filter (2 * m).Coprime ⊆
      (Finset.range m).image (fun j ↦ 2 * j + 1) := by
    intro a ha
    simp only [mem_filter, mem_range, mem_image] at ha ⊢
    have hodd : a % 2 = 1 := by
      by_contra hne
      have h0 : a % 2 = 0 := by omega
      have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero h0
      have h2g : 2 ∣ Nat.gcd (2 * m) a := Nat.dvd_gcd (dvd_mul_right 2 m) h2a
      rw [ha.2.gcd_eq_one] at h2g
      omega
    exact ⟨a / 2, by omega, by omega⟩
  have hle := card_le_card hsub
  rw [← Nat.totient] at hle
  have himg : ((Finset.range m).image (fun j ↦ 2 * j + 1)).card ≤ m := by
    simpa using (card_image_le (s := Finset.range m) (f := fun j ↦ 2 * j + 1))
  omega

private lemma totient_le_two_thirds_of_dvd_three {k : ℕ} (h3 : 3 ∣ k) : 3 * Nat.totient k ≤ 2 * k := by
  obtain ⟨m, rfl⟩ := h3
  have hsub : (Finset.range (3 * m)).filter (3 * m).Coprime ⊆
      (Finset.range m).image (fun j ↦ 3 * j + 1) ∪ (Finset.range m).image (fun j ↦ 3 * j + 2) := by
    intro a ha
    simp only [mem_filter, mem_range, mem_union, mem_image] at ha ⊢
    have hmod : a % 3 ≠ 0 := by
      intro h0
      have h3a : 3 ∣ a := Nat.dvd_of_mod_eq_zero h0
      have h3g : 3 ∣ Nat.gcd (3 * m) a := Nat.dvd_gcd (dvd_mul_right 3 m) h3a
      rw [ha.2.gcd_eq_one] at h3g
      omega
    have hcases : a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hcases with h1 | h2
    · left; exact ⟨a / 3, by omega, by omega⟩
    · right; exact ⟨a / 3, by omega, by omega⟩
  have hle := card_le_card hsub
  rw [← Nat.totient] at hle
  have hu := card_union_le ((Finset.range m).image (fun j ↦ 3 * j + 1))
    ((Finset.range m).image (fun j ↦ 3 * j + 2))
  have h1 : ((Finset.range m).image (fun j ↦ 3 * j + 1)).card ≤ m := by simpa using (card_image_le (s := Finset.range m) (f := fun j ↦ 3 * j + 1))
  have h2 : ((Finset.range m).image (fun j ↦ 3 * j + 2)).card ≤ m := by simpa using (card_image_le (s := Finset.range m) (f := fun j ↦ 3 * j + 2))
  omega

private lemma totient_le_third_of_dvd_six {k : ℕ} (h6 : 6 ∣ k) : 3 * Nat.totient k ≤ k := by
  obtain ⟨m, rfl⟩ := h6
  have hsub : (Finset.range (6 * m)).filter (6 * m).Coprime ⊆
      (Finset.range m).image (fun j ↦ 6 * j + 1) ∪ (Finset.range m).image (fun j ↦ 6 * j + 5) := by
    intro a ha
    simp only [mem_filter, mem_range, mem_union, mem_image] at ha ⊢
    have h2 : a % 2 ≠ 0 := by
      intro h0
      have h2g : 2 ∣ Nat.gcd (6 * m) a := Nat.dvd_gcd ⟨3 * m, by omega⟩ (Nat.dvd_of_mod_eq_zero h0)
      rw [ha.2.gcd_eq_one] at h2g; omega
    have h3 : a % 3 ≠ 0 := by
      intro h0
      have h3g : 3 ∣ Nat.gcd (6 * m) a := Nat.dvd_gcd ⟨2 * m, by omega⟩ (Nat.dvd_of_mod_eq_zero h0)
      rw [ha.2.gcd_eq_one] at h3g; omega
    have hcases : a % 6 = 1 ∨ a % 6 = 5 := by omega
    rcases hcases with h1 | h5
    · left; exact ⟨a / 6, by omega, by omega⟩
    · right; exact ⟨a / 6, by omega, by omega⟩
  have hle := card_le_card hsub
  rw [← Nat.totient] at hle
  have hu := card_union_le ((Finset.range m).image (fun j ↦ 6 * j + 1))
    ((Finset.range m).image (fun j ↦ 6 * j + 5))
  have h1 : ((Finset.range m).image (fun j ↦ 6 * j + 1)).card ≤ m := by simpa using (card_image_le (s := Finset.range m) (f := fun j ↦ 6 * j + 1))
  have h2 : ((Finset.range m).image (fun j ↦ 6 * j + 5)).card ≤ m := by simpa using (card_image_le (s := Finset.range m) (f := fun j ↦ 6 * j + 5))
  omega

private lemma phiSum_succ (n : ℕ) : phiSum (n + 1) = phiSum n + Nat.totient (n + 1) := by
  simp only [phiSum]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), add_comm]

private lemma three_mul_phiSum_six_mul (q : ℕ) : 3 * phiSum (6 * q) ≤ 36 * q ^ 2 + 3 * q := by
  induction q with
  | zero => simp [phiSum]
  | succ q ih =>
    have hstep : phiSum (6 * (q + 1)) =
        phiSum (6 * q) + Nat.totient (6 * q + 1) + Nat.totient (6 * q + 2) +
        Nat.totient (6 * q + 3) + Nat.totient (6 * q + 4) +
        Nat.totient (6 * q + 5) + Nat.totient (6 * q + 6) := by
      have : 6 * (q + 1) = 6 * q + 6 := by omega
      rw [this]
      simp only [phiSum_succ]
    have h1 := Nat.totient_le (6 * q + 1)
    have h2 := totient_le_half_of_even (k := 6 * q + 2) ⟨3 * q + 1, by omega⟩
    have h3 := totient_le_two_thirds_of_dvd_three (k := 6 * q + 3) ⟨2 * q + 1, by omega⟩
    have h4 := totient_le_half_of_even (k := 6 * q + 4) ⟨3 * q + 2, by omega⟩
    have h5 := Nat.totient_le (6 * q + 5)
    have h6 := totient_le_third_of_dvd_six (k := 6 * q + 6) ⟨q + 1, by omega⟩
    nlinarith

private lemma three_mul_phiSum_le (n : ℕ) : 3 * phiSum n ≤ n ^ 2 + 2 * n := by
  set q := n / 6
  set r := n % 6
  have hqr : n = 6 * q + r := by omega
  have hr : r < 6 := Nat.mod_lt n (by omega)
  have hbase := three_mul_phiSum_six_mul q
  have h1 := Nat.totient_le (6 * q + 1)
  have h2 := totient_le_half_of_even (k := 6 * q + 2) ⟨3 * q + 1, by omega⟩
  have h3 := totient_le_two_thirds_of_dvd_three (k := 6 * q + 3) ⟨2 * q + 1, by omega⟩
  have h4 := totient_le_half_of_even (k := 6 * q + 4) ⟨3 * q + 2, by omega⟩
  have h5 := Nat.totient_le (6 * q + 5)
  interval_cases r <;> rw [hqr]
  · simp only [add_zero]; nlinarith
  · rw [phiSum_succ]; nlinarith
  · rw [show 6 * q + 2 = (6 * q + 1) + 1 from rfl, phiSum_succ, phiSum_succ]; nlinarith
  · rw [show 6 * q + 3 = (6 * q + 2) + 1 from rfl, phiSum_succ,
      show 6 * q + 2 = (6 * q + 1) + 1 from rfl, phiSum_succ, phiSum_succ]; nlinarith
  · rw [show 6 * q + 4 = (6 * q + 3) + 1 from rfl, phiSum_succ,
      show 6 * q + 3 = (6 * q + 2) + 1 from rfl, phiSum_succ,
      show 6 * q + 2 = (6 * q + 1) + 1 from rfl, phiSum_succ, phiSum_succ]; nlinarith
  · rw [show 6 * q + 5 = (6 * q + 4) + 1 from rfl, phiSum_succ,
      show 6 * q + 4 = (6 * q + 3) + 1 from rfl, phiSum_succ,
      show 6 * q + 3 = (6 * q + 2) + 1 from rfl, phiSum_succ,
      show 6 * q + 2 = (6 * q + 1) + 1 from rfl, phiSum_succ, phiSum_succ]; nlinarith

private lemma sum_inv_mul_pred (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    (Finset.Icc (a + 1) b).sum (fun d ↦ (1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1))) =
      (1 : ℚ) / (a : ℚ) - (1 : ℚ) / (b : ℚ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with heq | hlt
    · subst heq
      have hempty : Finset.Icc (b + 1 + 1) (b + 1) = ∅ := by ext x; simp
      rw [hempty, sum_empty, sub_self]
    · have hab' : a ≤ b := by omega
      have hb_pos : 0 < b := by omega
      have hIcc : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih hab']
      have ha0 : (a : ℚ) ≠ 0 := by positivity
      have hb0 : (b : ℚ) ≠ 0 := by positivity
      have hb1 : ((b : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [ha0, hb0, hb1]
      ring

private def totientFast (n : ℕ) : ℕ :=
  (List.range n).countP (fun a ↦ Nat.gcd n a == 1)

private lemma totientFast_eq (n : ℕ) : totientFast n = Nat.totient n := by
  simp only [totientFast, Nat.totient, Nat.Coprime]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext a
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
    Finset.mem_filter, Finset.mem_range]

private def checkPhiRangeAux (k acc : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    let acc' := acc + totientFast k
    decide (k < 2 ∨ k ^ 2 + 2 * k ≤ 4 * acc') && checkPhiRangeAux (k + 1) acc' fuel

private lemma checkPhiRangeAux_sound (fuel : ℕ) :
    ∀ k acc : ℕ, 1 ≤ k → acc = phiSum (k - 1) →
      checkPhiRangeAux k acc fuel = true →
      ∀ M, k ≤ M → M < k + fuel → 2 ≤ M → M ^ 2 + 2 * M ≤ 4 * phiSum M := by
  induction fuel with
  | zero => intro k acc _ _ _ M h1 h2; omega
  | succ fuel ih =>
    intro k acc hk hacc hcheck M h1 h2 hM2
    simp only [checkPhiRangeAux, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hacc' : acc + totientFast k = phiSum k := by
      rw [hacc, totientFast_eq]
      have hk1 : k - 1 + 1 = k := by omega
      calc phiSum (k - 1) + Nat.totient k
          = phiSum (k - 1) + Nat.totient (k - 1 + 1) := by rw [hk1]
        _ = phiSum (k - 1 + 1) := (phiSum_succ (k - 1)).symm
        _ = phiSum k := by rw [hk1]
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · rw [← hacc']
      rcases hcheck.1 with hlt2 | hok
      · omega
      · exact hok
    · exact ih (k + 1) (acc + totientFast k) (by omega)
        (by simpa [Nat.add_sub_cancel] using hacc') hcheck.2 M (by omega) (by omega) hM2

private def phiSumFastAux (k acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | fuel + 1 => phiSumFastAux (k + 1) (acc + totientFast k) fuel

private lemma phiSumFastAux_eq (fuel : ℕ) :
    ∀ k acc : ℕ, 1 ≤ k → acc = phiSum (k - 1) →
      phiSumFastAux k acc fuel = phiSum (k + fuel - 1) := by
  induction fuel with
  | zero => intro k acc _ hacc; simpa [phiSumFastAux] using hacc
  | succ fuel ih =>
    intro k acc hk hacc
    simp only [phiSumFastAux]
    have hacc' : acc + totientFast k = phiSum k := by
      rw [hacc, totientFast_eq]
      have hk1 : k - 1 + 1 = k := by omega
      calc phiSum (k - 1) + Nat.totient k
          = phiSum (k - 1) + Nat.totient (k - 1 + 1) := by rw [hk1]
        _ = phiSum (k - 1 + 1) := (phiSum_succ (k - 1)).symm
        _ = phiSum k := by rw [hk1]
    have h := ih (k + 1) (acc + totientFast k) (by omega) (by simpa [Nat.add_sub_cancel] using hacc')
    have hidx : k + 1 + fuel - 1 = k + (fuel + 1) - 1 := by omega
    simpa [hidx] using h

private lemma checkPhiRangeAux_split (f1 f2 k acc : ℕ)
    (h1 : checkPhiRangeAux k acc f1 = true)
    (h2 : checkPhiRangeAux (k + f1) (phiSumFastAux k acc f1) f2 = true) :
    checkPhiRangeAux k acc (f1 + f2) = true := by
  induction f1 generalizing k acc with
  | zero => simpa [phiSumFastAux, checkPhiRangeAux] using h2
  | succ f1 ih =>
    have hadd : f1 + 1 + f2 = (f1 + f2) + 1 := by omega
    rw [hadd]
    simp only [checkPhiRangeAux, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have h2' : checkPhiRangeAux (k + 1 + f1) (phiSumFastAux (k + 1) (acc + totientFast k) f1) f2 = true := by
      have hk : k + 1 + f1 = k + (f1 + 1) := by omega
      rw [hk]
      simpa [phiSumFastAux] using h2
    exact ih (k + 1) (acc + totientFast k) h1.2 h2'

set_option maxRecDepth 2000 in
private lemma chk_1_30 : checkPhiRangeAux 1 0 30 = true := by decide
set_option maxRecDepth 2000 in
private lemma acc_30 : phiSumFastAux 1 0 30 = 278 := by decide
set_option maxRecDepth 2000 in
private lemma chk_31_60 : checkPhiRangeAux 31 278 30 = true := by decide
set_option maxRecDepth 2000 in
private lemma acc_60 : phiSumFastAux 31 278 30 = 1102 := by decide
set_option maxRecDepth 2000 in
private lemma chk_61_90 : checkPhiRangeAux 61 1102 30 = true := by decide
set_option maxRecDepth 2000 in
private lemma acc_90 : phiSumFastAux 61 1102 30 = 2480 := by decide
set_option maxRecDepth 2000 in
private lemma chk_91_120 : checkPhiRangeAux 91 2480 30 = true := by decide
set_option maxRecDepth 2000 in
private lemma acc_120 : phiSumFastAux 91 2480 30 = 4386 := by decide
set_option maxRecDepth 2000 in
private lemma chk_121_150 : checkPhiRangeAux 121 4386 30 = true := by decide
set_option maxRecDepth 2000 in
private lemma acc_150 : phiSumFastAux 121 4386 30 = 6858 := by decide
set_option maxRecDepth 2000 in
private lemma chk_151_179 : checkPhiRangeAux 151 6858 29 = true := by decide

private lemma phiSum_lower_small :
    ∀ M ∈ Finset.Icc 2 179, M ^ 2 + 2 * M ≤ 4 * phiSum M := by
  intro M hM
  have h := mem_Icc.mp hM
  have h30 : phiSum 30 = 278 := by
    have := phiSumFastAux_eq 30 1 0 le_rfl (by simp [phiSum])
    simpa [acc_30] using this.symm
  have h60 : phiSum 60 = 1102 := by
    have := phiSumFastAux_eq 30 31 278 (by omega) (by simpa using h30.symm)
    simpa [acc_60] using this.symm
  have h90 : phiSum 90 = 2480 := by
    have := phiSumFastAux_eq 30 61 1102 (by omega) (by simpa using h60.symm)
    simpa [acc_90] using this.symm
  have h120 : phiSum 120 = 4386 := by
    have := phiSumFastAux_eq 30 91 2480 (by omega) (by simpa using h90.symm)
    simpa [acc_120] using this.symm
  have h150 : phiSum 150 = 6858 := by
    have := phiSumFastAux_eq 30 121 4386 (by omega) (by simpa using h120.symm)
    simpa [acc_150] using this.symm
  by_cases hm30 : M ≤ 30
  · exact checkPhiRangeAux_sound 30 1 0 le_rfl (by simp [phiSum]) chk_1_30 M (by omega) (by omega) h.1
  · by_cases hm60 : M ≤ 60
    · exact checkPhiRangeAux_sound 30 31 278 (by omega) (by simpa using h30.symm) chk_31_60 M (by omega) (by omega) h.1
    · by_cases hm90 : M ≤ 90
      · exact checkPhiRangeAux_sound 30 61 1102 (by omega) (by simpa using h60.symm) chk_61_90 M (by omega) (by omega) h.1
      · by_cases hm120 : M ≤ 120
        · exact checkPhiRangeAux_sound 30 91 2480 (by omega) (by simpa using h90.symm) chk_91_120 M (by omega) (by omega) h.1
        · by_cases hm150 : M ≤ 150
          · exact checkPhiRangeAux_sound 30 121 4386 (by omega) (by simpa using h120.symm) chk_121_150 M (by omega) (by omega) h.1
          · exact checkPhiRangeAux_sound 29 151 6858 (by omega) (by simpa using h150.symm) chk_151_179 M (by omega) (by omega) h.1

private lemma phiSum_lower_bound {M : ℕ} (hM : 2 ≤ M) : M ^ 2 + 2 * M ≤ 4 * phiSum M := by
  by_cases hsmall : M ≤ 179
  · exact phiSum_lower_small M (mem_Icc.mpr ⟨hM, hsmall⟩)
  · have hM180 : 180 ≤ M := by omega
    have hid := sum_phiSum_div M
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega), Nat.div_one] at hid
    have h2even : 2 ∣ M * (M + 1) := Nat.even_mul_succ_self M |>.two_dvd
    have hidQ : (phiSum M : ℚ) + (Finset.Icc 2 M).sum (fun d ↦ (phiSum (M / d) : ℚ)) =
        (M : ℚ) * ((M : ℚ) + 1) / 2 := by
      have h2id : 2 * (phiSum M + (Finset.Icc 2 M).sum (fun d ↦ phiSum (M / d))) = M * (M + 1) := by
        rw [hid, Nat.mul_div_cancel' h2even]
      have h2Q : (2 : ℚ) * ((phiSum M : ℚ) + (Finset.Icc 2 M).sum (fun d ↦ (phiSum (M / d) : ℚ))) =
          (M : ℚ) * ((M : ℚ) + 1) := by
        exact_mod_cast h2id
      linarith
    have hsplit2 : Finset.Icc 2 M = Finset.Icc 2 40 ∪ Finset.Icc 41 M := by
      ext x; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 2 40) (Finset.Icc 41 M) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc] at hx1 hx2; omega
    have hsum_split : (Finset.Icc 2 M).sum (fun d ↦ (phiSum (M / d) : ℚ)) =
        (Finset.Icc 2 40).sum (fun d ↦ (phiSum (M / d) : ℚ)) +
        (Finset.Icc 41 M).sum (fun d ↦ (phiSum (M / d) : ℚ)) := by
      rw [hsplit2, sum_union hdisj]
    have hterm : ∀ d : ℕ, 1 ≤ d →
        (phiSum (M / d) : ℚ) ≤ (M : ℚ) ^ 2 / (3 * (d : ℚ) ^ 2) + 2 * (M : ℚ) / (3 * (d : ℚ)) := by
      intro d hd
      have h3 := three_mul_phiSum_le (M / d)
      have h3Q : (3 : ℚ) * (phiSum (M / d) : ℚ) ≤ ((M / d : ℕ) : ℚ) ^ 2 + 2 * ((M / d : ℕ) : ℚ) := by
        exact_mod_cast h3
      have hdivQ : ((M / d : ℕ) : ℚ) ≤ (M : ℚ) / (d : ℚ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℚ) < (d : ℚ))]
        exact_mod_cast Nat.div_mul_le_self M d
      have hsq : ((M / d : ℕ) : ℚ) ^ 2 ≤ ((M : ℚ) / (d : ℚ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdivQ 2
      have hlin : (phiSum (M / d) : ℚ) ≤ (((M : ℚ) / (d : ℚ)) ^ 2 + 2 * ((M : ℚ) / (d : ℚ))) / 3 := by
        linarith
      calc (phiSum (M / d) : ℚ) ≤ (((M : ℚ) / (d : ℚ)) ^ 2 + 2 * ((M : ℚ) / (d : ℚ))) / 3 := hlin
        _ = (M : ℚ) ^ 2 / (3 * (d : ℚ) ^ 2) + 2 * (M : ℚ) / (3 * (d : ℚ)) := by ring
    have hhead : (Finset.Icc 2 40).sum (fun d ↦ (phiSum (M / d) : ℚ)) ≤
        (M : ℚ) ^ 2 * ((Finset.Icc 2 40).sum (fun d : ℕ ↦ (1 : ℚ) / (3 * (d : ℚ) ^ 2))) +
        (M : ℚ) * ((Finset.Icc 2 40).sum (fun d : ℕ ↦ (2 : ℚ) / (3 * (d : ℚ)))) := by
      calc (Finset.Icc 2 40).sum (fun d ↦ (phiSum (M / d) : ℚ))
          ≤ (Finset.Icc 2 40).sum (fun d : ℕ ↦
              (M : ℚ) ^ 2 / (3 * (d : ℚ) ^ 2) + 2 * (M : ℚ) / (3 * (d : ℚ))) :=
            sum_le_sum fun d hd ↦ hterm d (by have := (mem_Icc.mp hd).1; omega)
        _ = (Finset.Icc 2 40).sum (fun d : ℕ ↦ (M : ℚ) ^ 2 * ((1 : ℚ) / (3 * (d : ℚ) ^ 2))) +
            (Finset.Icc 2 40).sum (fun d : ℕ ↦ (M : ℚ) * ((2 : ℚ) / (3 * (d : ℚ)))) := by
            rw [sum_add_distrib]
            congr 1 <;> refine sum_congr rfl fun d _ ↦ by ring
        _ = _ := by rw [← mul_sum, ← mul_sum]
    have htail : (Finset.Icc 41 M).sum (fun d ↦ (phiSum (M / d) : ℚ)) ≤ (M : ℚ) ^ 2 / 40 := by
      have h1 : (Finset.Icc 41 M).sum (fun d ↦ (phiSum (M / d) : ℚ)) ≤
          (Finset.Icc 41 M).sum (fun d ↦
            (M : ℚ) ^ 2 / 3 * ((1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1))) + (M : ℚ) / 60) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hd41 : 41 ≤ d := (mem_Icc.mp hd).1
        have hdQ : (41 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd41
        have hbase := hterm d (by omega)
        have hsq_le : (M : ℚ) ^ 2 / (3 * (d : ℚ) ^ 2) ≤
            (M : ℚ) ^ 2 / 3 * ((1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1))) := by
          have hden : (0 : ℚ) < (d : ℚ) * ((d : ℚ) - 1) := by nlinarith
          have hden2 : (d : ℚ) * ((d : ℚ) - 1) ≤ (d : ℚ) ^ 2 := by nlinarith
          have hinv : (1 : ℚ) / (d : ℚ) ^ 2 ≤ (1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1)) :=
            one_div_le_one_div_of_le hden hden2
          have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℚ) ≤ (M : ℚ) ^ 2 / 3)
          calc (M : ℚ) ^ 2 / (3 * (d : ℚ) ^ 2) = (M : ℚ) ^ 2 / 3 * (1 / (d : ℚ) ^ 2) := by ring
            _ ≤ _ := hmul
        have hlin_le : 2 * (M : ℚ) / (3 * (d : ℚ)) ≤ (M : ℚ) / 60 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        linarith
      have htele := sum_inv_mul_pred 40 M (by omega) (by omega)
      have hcard_tail : ((Finset.Icc 41 M).card : ℚ) ≤ (M : ℚ) := by
        have : (Finset.Icc 41 M).card ≤ M := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
      calc (Finset.Icc 41 M).sum (fun d ↦ (phiSum (M / d) : ℚ))
          ≤ (Finset.Icc 41 M).sum (fun d ↦
              (M : ℚ) ^ 2 / 3 * ((1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1))) + (M : ℚ) / 60) := h1
        _ = (M : ℚ) ^ 2 / 3 * ((Finset.Icc 41 M).sum (fun d ↦ (1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1)))) +
            ((Finset.Icc 41 M).card : ℚ) * ((M : ℚ) / 60) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        _ = (M : ℚ) ^ 2 / 3 * ((1 : ℚ) / 40 - (1 : ℚ) / (M : ℚ)) +
            ((Finset.Icc 41 M).card : ℚ) * ((M : ℚ) / 60) := by
            rw [htele]; norm_num
        _ ≤ (M : ℚ) ^ 2 / 3 * ((1 : ℚ) / 40) + (M : ℚ) * ((M : ℚ) / 60) := by
            have h1M : (0 : ℚ) ≤ (1 : ℚ) / (M : ℚ) := by positivity
            have hp1 : (M : ℚ) ^ 2 / 3 * ((1 : ℚ) / 40 - 1 / (M : ℚ)) ≤ (M : ℚ) ^ 2 / 3 * (1 / 40) := by
              nlinarith
            have hp2 : ((Finset.Icc 41 M).card : ℚ) * ((M : ℚ) / 60) ≤ (M : ℚ) * ((M : ℚ) / 60) :=
              mul_le_mul_of_nonneg_right hcard_tail (by positivity)
            linarith
        _ = (M : ℚ) ^ 2 / 40 := by ring
    have hc2_bound : (Finset.Icc 2 40).sum (fun d : ℕ ↦ (1 : ℚ) / (3 * (d : ℚ) ^ 2)) ≤ 210 / 1000 := by
      have hsp : (Finset.Icc 2 40 : Finset ℕ) = Finset.Icc 2 8 ∪ Finset.Icc 9 40 := by decide
      have hdj : Disjoint (Finset.Icc 2 8 : Finset ℕ) (Finset.Icc 9 40 : Finset ℕ) := by decide
      rw [hsp, sum_union hdj]
      have h1 : (Finset.Icc 2 8).sum (fun d : ℕ ↦ (1 : ℚ) / (3 * (d : ℚ) ^ 2)) ≤ 176 / 1000 := by
        have : (Finset.Icc 2 8 : Finset ℕ) = {2, 3, 4, 5, 6, 7, 8} := by decide
        rw [this]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        norm_num
      have h2 : (Finset.Icc 9 40).sum (fun d : ℕ ↦ (1 : ℚ) / (3 * (d : ℚ) ^ 2)) ≤ 1 / 30 := by
        calc (Finset.Icc 9 40).sum (fun d : ℕ ↦ (1 : ℚ) / (3 * (d : ℚ) ^ 2))
            ≤ (Finset.Icc 9 40).sum (fun d : ℕ ↦ (1 : ℚ) / 3 * ((1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1)))) := by
              refine sum_le_sum fun d hd ↦ ?_
              have hd9 : (9 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (mem_Icc.mp hd).1
              have hden : (0 : ℚ) < (d : ℚ) * ((d : ℚ) - 1) := by nlinarith
              have hinv : (1 : ℚ) / (d : ℚ) ^ 2 ≤ (1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1)) :=
                one_div_le_one_div_of_le hden (by nlinarith)
              calc (1 : ℚ) / (3 * (d : ℚ) ^ 2) = (1 : ℚ) / 3 * (1 / (d : ℚ) ^ 2) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = (1 : ℚ) / 3 * ((Finset.Icc 9 40).sum (fun d : ℕ ↦ (1 : ℚ) / ((d : ℚ) * ((d : ℚ) - 1)))) := by
              rw [← mul_sum]
          _ = (1 : ℚ) / 3 * ((1 : ℚ) / 8 - (1 : ℚ) / 40) := by
              rw [sum_inv_mul_pred 8 40 (by omega) (by omega)]; norm_num
          _ = 1 / 30 := by norm_num
      linarith
    have hc1_bound : (Finset.Icc 2 40).sum (fun d : ℕ ↦ (2 : ℚ) / (3 * (d : ℚ))) ≤ 27 / 10 := by
      have hsp : (Finset.Icc 2 40 : Finset ℕ) = (Finset.Icc 2 8 ∪ Finset.Icc 9 16) ∪ Finset.Icc 17 40 := by decide
      have hdj1 : Disjoint (Finset.Icc 2 8 : Finset ℕ) (Finset.Icc 9 16 : Finset ℕ) := by decide
      have hdj2 : Disjoint (Finset.Icc 2 8 ∪ Finset.Icc 9 16 : Finset ℕ) (Finset.Icc 17 40 : Finset ℕ) := by decide
      rw [hsp, sum_union hdj2, sum_union hdj1]
      have h1 : (Finset.Icc 2 8).sum (fun d : ℕ ↦ (2 : ℚ) / (3 * (d : ℚ))) ≤ 115 / 100 := by
        have : (Finset.Icc 2 8 : Finset ℕ) = {2, 3, 4, 5, 6, 7, 8} := by decide
        rw [this]
        simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
          Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
        norm_num
      have h2 : (Finset.Icc 9 16).sum (fun d : ℕ ↦ (2 : ℚ) / (3 * (d : ℚ))) ≤ 16 / 27 := by
        calc (Finset.Icc 9 16).sum (fun d : ℕ ↦ (2 : ℚ) / (3 * (d : ℚ)))
            ≤ (Finset.Icc 9 16 : Finset ℕ).sum (fun _ ↦ (2 : ℚ) / 27) := by
              refine sum_le_sum fun d hd ↦ ?_
              have hd9 : (9 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (mem_Icc.mp hd).1
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          _ = 16 / 27 := by norm_num
      have h3 : (Finset.Icc 17 40).sum (fun d : ℕ ↦ (2 : ℚ) / (3 * (d : ℚ))) ≤ 48 / 51 := by
        calc (Finset.Icc 17 40).sum (fun d : ℕ ↦ (2 : ℚ) / (3 * (d : ℚ)))
            ≤ (Finset.Icc 17 40 : Finset ℕ).sum (fun _ ↦ (2 : ℚ) / 51) := by
              refine sum_le_sum fun d hd ↦ ?_
              have hd17 : (17 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (mem_Icc.mp hd).1
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          _ = 48 / 51 := by norm_num
      linarith
    have hMQ : (180 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM180
    have hQ : (M : ℚ) ^ 2 + 2 * (M : ℚ) ≤ 4 * (phiSum M : ℚ) := by
      nlinarith
    exact_mod_cast hQ

/- ### Bölüm 2: Tam Sayı Aritmetik Dizileri ve Kötü Çiftler -/

private def IsZAP (A : Finset ℤ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), 0 < d ∧ A = (Finset.range A.card).image (fun k : ℕ ↦ a + (k : ℤ) * (d : ℤ))

private def shiftZ (z : ℕ) (S : Finset ℕ) : Finset ℤ :=
  S.image (fun x : ℕ ↦ (x : ℤ) - (z : ℤ))

private lemma shiftZ_inj (z : ℕ) : Function.Injective (shiftZ z) := by
  intro S T h
  ext x
  have hmem : (x : ℤ) - (z : ℤ) ∈ shiftZ z S ↔ (x : ℤ) - (z : ℤ) ∈ shiftZ z T := by rw [h]
  simp only [shiftZ, mem_image] at hmem
  constructor
  · intro hx
    obtain ⟨y, hyT, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩
    have : y = x := by omega
    rwa [← this]
  · intro hx
    obtain ⟨y, hyS, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩
    have : y = x := by omega
    rwa [← this]

private lemma shiftZ_card (z : ℕ) (S : Finset ℕ) : (shiftZ z S).card = S.card := by
  apply card_image_of_injective
  intro x y h; dsimp at h; omega

private lemma shiftZ_inter (z : ℕ) (S T : Finset ℕ) :
    shiftZ z (S ∩ T) = shiftZ z S ∩ shiftZ z T := by
  ext w
  simp only [shiftZ, mem_image, mem_inter]
  constructor
  · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
    exact ⟨⟨x, hxS, rfl⟩, ⟨x, hxT, rfl⟩⟩
  · rintro ⟨⟨x, hxS, rfl⟩, ⟨y, hyT, hyx⟩⟩
    have : x = y := by omega
    subst this
    exact ⟨x, ⟨hxS, hyT⟩, rfl⟩

private lemma isZAP_shiftZ_of_isAPOfLength {z : ℕ} {S : Finset ℕ}
    (h : ∃ l > 0, (SetLike.coe S).IsAPOfLength l) : IsZAP (shiftZ z S) := by
  obtain ⟨l, hlpos, a, d, hcard, hset⟩ := h
  have hl_eq : l = (S.card : ℕ∞) := by
    rw [← hcard]; simp
  have hScard_pos : 0 < S.card := by
    rw [hl_eq] at hlpos
    exact_mod_cast hlpos
  by_cases h1 : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨(x : ℤ) - (z : ℤ), 1, zero_lt_one, ?_⟩
    simp [shiftZ]
  · have hdpos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have hsub : S ⊆ {a} := by
        intro x hx
        have hx' : x ∈ (SetLike.coe S : Set ℕ) := hx
        rw [hset] at hx'
        obtain ⟨n, _, rfl⟩ := hx'
        simp
      have := card_le_card hsub
      simp at this
      omega
    refine ⟨(a : ℤ) - (z : ℤ), d, hdpos, ?_⟩
    rw [shiftZ_card]
    ext w
    simp only [shiftZ, mem_image, mem_range]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      have hx' : x ∈ (SetLike.coe S : Set ℕ) := hxS
      rw [hset] at hx'
      obtain ⟨n, hn, rfl⟩ := hx'
      rw [hl_eq] at hn
      have hn' : n < S.card := by exact_mod_cast hn
      refine ⟨n, hn', ?_⟩
      simp only [smul_eq_mul]; push_cast; ring
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n * d, ?_, ?_⟩
      · change a + n * d ∈ (SetLike.coe S : Set ℕ)
        rw [hset]
        exact ⟨n, by rw [hl_eq]; exact_mod_cast hn, by simp [smul_eq_mul]⟩
      · push_cast; ring

private def IsBadPair (u v : ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ v ≠ -u ∧ v ≠ 2 * u ∧ u ≠ 2 * v

private lemma not_isZAP_triple_of_isBadPair {u v : ℤ} (h : IsBadPair u v) :
    ¬ IsZAP ({0, u, v} : Finset ℤ) := by
  rcases h with ⟨hu0, hv0, huv, hneg, h2u, h2v⟩
  rintro ⟨a, d, hdpos, heq⟩
  have hcard : ({0, u, v} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem (by simp [hu0.symm, hv0.symm]),
      card_insert_of_notMem (by simp [huv]), card_singleton]
  rw [hcard] at heq
  have hmem : ∀ x ∈ ({0, u, v} : Finset ℤ), x = a ∨ x = a + d ∨ x = a + 2 * d := by
    intro x hx
    rw [heq] at hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hk
    interval_cases k
    · left; simp
    · right; left; simp
    · right; right; simp
  have h0 := hmem 0 (by simp)
  have hu := hmem u (by simp)
  have hv := hmem v (by simp)
  rcases h0 with h0 | h0 | h0 <;> rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> omega

private lemma exists_badPair_of_card_ge_four {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) (hcard : 4 ≤ A.card) :
    ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v := by
  have hcard' : 3 ≤ (A.erase 0).card := by
    rw [card_erase_of_mem h0]; omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcard'
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
  have ha : a ∈ A ∧ a ≠ 0 := by
    have := hTsub (by simp : a ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  have hb : b ∈ A ∧ b ≠ 0 := by
    have := hTsub (by simp : b ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  have hc : c ∈ A ∧ c ≠ 0 := by
    have := hTsub (by simp : c ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  by_contra hnone
  have hrel : ∀ u v : ℤ, u ∈ A → v ∈ A → u ≠ 0 → v ≠ 0 → u ≠ v →
      v = -u ∨ v = 2 * u ∨ u = 2 * v := by
    intro u v hu hv hu0 hv0 huv
    have hnb : ¬ IsBadPair u v := fun hb ↦ hnone ⟨u, hu, v, hv, hb⟩
    by_cases h1 : v = -u
    · exact Or.inl h1
    · by_cases h2 : v = 2 * u
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : u = 2 * v
        · exact Or.inr (Or.inr h3)
        · exact (hnb ⟨hu0, hv0, huv, h1, h2, h3⟩).elim
  have hab_r := hrel a b ha.1 hb.1 ha.2 hb.2 hab
  have hbc_r := hrel b c hb.1 hc.1 hb.2 hc.2 hbc
  have hac_r := hrel a c ha.1 hc.1 ha.2 hc.2 hac
  rcases hab_r with h1 | h1 | h1 <;>
    rcases hbc_r with h2 | h2 | h2 <;>
    rcases hac_r with h3 | h3 | h3 <;> omega

/- ### Bölüm 3: Yang Lemma 5.1 ve Teorem 5.2 (Özel Kötü Çift Teoremi) -/

private def SpannedAt (A : Finset ℤ) (u v : ℤ) (δ : ℕ) : Prop :=
  0 < δ ∧ (δ : ℤ) ∣ u ∧ (δ : ℤ) ∣ v ∧
    ∀ k : ℤ, min 0 (min u v) ≤ k * (δ : ℤ) → k * (δ : ℤ) ≤ max 0 (max u v) → k * (δ : ℤ) ∈ A

private lemma spannedAt_of_inter_isZAP {A B : Finset ℤ} {u v : ℤ}
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B) (hAP : IsZAP (A ∩ B))
    (huA : u ∈ A) (huB : u ∈ B) (hvA : v ∈ A) (hvB : v ∈ B) :
    ∃ δ, SpannedAt A u v δ := by
  obtain ⟨a, d, hdpos, heq⟩ := hAP
  have h0in : (0 : ℤ) ∈ A ∩ B := mem_inter.mpr ⟨h0A, h0B⟩
  have huin : u ∈ A ∩ B := mem_inter.mpr ⟨huA, huB⟩
  have hvin : v ∈ A ∩ B := mem_inter.mpr ⟨hvA, hvB⟩
  rw [heq] at h0in huin hvin
  obtain ⟨k0, hk0, h0eq⟩ := mem_image.mp h0in
  obtain ⟨ku, hku, hueq⟩ := mem_image.mp huin
  obtain ⟨kv, hkv, hveq⟩ := mem_image.mp hvin
  rw [mem_range] at hk0 hku hkv
  refine ⟨d, hdpos, ?_, ?_, ?_⟩
  · refine ⟨(ku : ℤ) - (k0 : ℤ), ?_⟩; linarith
  · refine ⟨(kv : ℤ) - (k0 : ℤ), ?_⟩; linarith
  · intro k hlo hhi
    have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
    have hlo' : min (k0 : ℤ) (min (ku : ℤ) (kv : ℤ)) ≤ k + (k0 : ℤ) := by
      by_contra hgt
      have h1 : k + (k0 : ℤ) < (k0 : ℤ) := lt_of_lt_of_le (not_le.mp hgt) (min_le_left _ _)
      have h2 : k + (k0 : ℤ) < (ku : ℤ) := lt_of_lt_of_le (not_le.mp hgt) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : k + (k0 : ℤ) < (kv : ℤ) := lt_of_lt_of_le (not_le.mp hgt) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1' : k * (d : ℤ) < 0 := by nlinarith
      have h2' : k * (d : ℤ) < u := by nlinarith
      have h3' : k * (d : ℤ) < v := by nlinarith
      have : k * (d : ℤ) < min 0 (min u v) := by omega
      omega
    have h0_le : (0 : ℤ) ≤ k + (k0 : ℤ) := by
      have : (0 : ℤ) ≤ min (k0 : ℤ) (min (ku : ℤ) (kv : ℤ)) := by omega
      omega
    have hlt_card : k + (k0 : ℤ) < ((A ∩ B).card : ℤ) := by
      have hmax_le : max (k0 : ℤ) (max (ku : ℤ) (kv : ℤ)) < ((A ∩ B).card : ℤ) := by omega
      have hkd : k * (d : ℤ) ≤ max 0 (max u v) := hhi
      have hk0d : a + (k0 : ℤ) * d = 0 := h0eq
      have hkud : a + (ku : ℤ) * d = u := hueq
      have hkvd : a + (kv : ℤ) * d = v := hveq
      have hle_max : k + (k0 : ℤ) ≤ max (k0 : ℤ) (max (ku : ℤ) (kv : ℤ)) := by
        by_contra hgt
        push Not at hgt
        have h1 : (k0 : ℤ) < k + k0 := lt_of_le_of_lt (le_max_left _ _) hgt
        have h2 : (ku : ℤ) < k + k0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
        have h3 : (kv : ℤ) < k + k0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt
        have h1' : 0 < k * (d : ℤ) := by nlinarith
        have h2' : u < k * (d : ℤ) := by nlinarith
        have h3' : v < k * (d : ℤ) := by nlinarith
        have : max 0 (max u v) < k * (d : ℤ) := by omega
        omega
      omega
    set idx : ℕ := (k + (k0 : ℤ)).toNat
    have hidx_eq : (idx : ℤ) = k + (k0 : ℤ) := Int.toNat_of_nonneg h0_le
    have hidx_lt : idx < (A ∩ B).card := by omega
    have hmemAB : a + (idx : ℤ) * (d : ℤ) ∈ A ∩ B := by
      rw [heq]
      exact mem_image.mpr ⟨idx, mem_range.mpr hidx_lt, rfl⟩
    have hval : a + (idx : ℤ) * (d : ℤ) = k * (d : ℤ) := by rw [hidx_eq]; linarith
    rw [hval] at hmemAB
    exact (mem_inter.mp hmemAB).1

private lemma isZAP_of_all_badPair_spanned {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) (hcard : 4 ≤ A.card)
    (hspan : ∀ u ∈ A, ∀ v ∈ A, IsBadPair u v → ∃ δ, SpannedAt A u v δ) : IsZAP A := by
  classical
  obtain ⟨u₀, hu₀, v₀, hv₀, hbad₀⟩ := exists_badPair_of_card_ge_four h0 hcard
  obtain ⟨δ_init, hδ_init⟩ := hspan u₀ hu₀ v₀ hv₀ hbad₀
  have hex : ∃ δ : ℕ, ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ SpannedAt A u v δ :=
    ⟨δ_init, u₀, hu₀, v₀, hv₀, hbad₀, hδ_init⟩
  let δ₀ := Nat.find hex
  have hδ₀_spec := Nat.find_spec hex
  have hδ₀_min : ∀ δ < δ₀, ¬ ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ SpannedAt A u v δ :=
    fun δ hlt ↦ Nat.find_min hex hlt
  obtain ⟨u₁, hu₁, v₁, hv₁, hbad₁, hδ₀_pos, hdu₁, hdv₁, hfill₁⟩ := hδ₀_spec
  obtain ⟨a₁, ha₁⟩ := hdu₁
  obtain ⟨b₁, hb₁⟩ := hdv₁
  have hδ₀Z : (0 : ℤ) < (δ₀ : ℤ) := by exact_mod_cast hδ₀_pos
  -- a₁ ve b₁'den en az birinin mutlak değeri ≥ 2
  have hge2 : 2 ≤ a₁ ∨ a₁ ≤ -2 ∨ 2 ≤ b₁ ∨ b₁ ≤ -2 := by
    by_contra hlt
    push Not at hlt
    rcases hbad₁ with ⟨hu10, hv10, huv1, hneg1, _, _⟩
    have ha_ne : a₁ ≠ 0 := by intro h; subst h; simp at ha₁; exact hu10 ha₁
    have hb_ne : b₁ ≠ 0 := by intro h; subst h; simp at hb₁; exact hv10 hb₁
    have ha_pm : a₁ = 1 ∨ a₁ = -1 := by omega
    have hb_pm : b₁ = 1 ∨ b₁ = -1 := by omega
    rcases ha_pm with rfl | rfl <;> rcases hb_pm with rfl | rfl <;> simp_all
  -- İşaret s ∈ {1, -1} öyle ki s * δ₀ ∈ A ve 2 * s * δ₀ ∈ A
  have hs_ex : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * (δ₀ : ℤ) ∈ A ∧ 2 * s * (δ₀ : ℤ) ∈ A := by
    rcases hge2 with h | h | h | h
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · exact hfill₁ 1 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ 2 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · exact hfill₁ (-1) (by nlinarith [min_le_left u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ (-2) (by nlinarith [min_le_left u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · exact hfill₁ 1 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_right u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ 2 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_right u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · exact hfill₁ (-1) (by nlinarith [min_le_right u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ (-2) (by nlinarith [min_le_right u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
  obtain ⟨s, hs_pm, hs_mem, h2s_mem⟩ := hs_ex
  -- Adım 1: ∀ w ∈ A, (δ₀ : ℤ) ∣ w
  have hdvd_all : ∀ w ∈ A, (δ₀ : ℤ) ∣ w := by
    intro w hw
    by_contra hndvd
    have hw0 : w ≠ 0 := by intro h; subst h; exact hndvd (dvd_zero _)
    by_cases hhalf : 2 * w = s * (δ₀ : ℤ)
    · -- Çift {w, 2*s*δ₀} = {w, 4*w} kötüdür ve δ ∣ w => δ ≤ |w| < δ₀
      have hbadw : IsBadPair w (2 * s * (δ₀ : ℤ)) := by
        refine ⟨hw0, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases hs_pm with rfl | rfl <;> omega
      obtain ⟨δ, hδ_sp⟩ := hspan w hw (2 * s * (δ₀ : ℤ)) h2s_mem hbadw
      have hδ_lt : δ < δ₀ := by
        have hdvdw : (δ : ℤ) ∣ w := hδ_sp.2.1
        have hle : (δ : ℤ) ≤ |w| := by
          rw [← Int.natCast_natAbs w]
          exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hw0) (Int.ofNat_dvd_left.mp hdvdw)
        have hw_abs : |w| < (δ₀ : ℤ) := by
          rw [abs_lt]
          rcases hs_pm with rfl | rfl <;> omega
        omega
      exact hδ₀_min δ hδ_lt ⟨w, hw, 2 * s * (δ₀ : ℤ), h2s_mem, hbadw, hδ_sp⟩
    · -- Çift {s*δ₀, w} kötüdür ve δ ∣ s*δ₀, δ ∣ w => δ < δ₀
      have hbadw : IsBadPair (s * (δ₀ : ℤ)) w := by
        refine ⟨?_, hw0, ?_, ?_, ?_, ?_⟩
        · rcases hs_pm with rfl | rfl <;> omega
        · intro h; exact hndvd (h ▸ ⟨s, by ring⟩)
        · intro h; exact hndvd (h ▸ ⟨-s, by ring⟩)
        · intro h; exact hndvd (h ▸ ⟨2 * s, by ring⟩)
        · exact fun h ↦ hhalf h.symm
      obtain ⟨δ, hδ_sp⟩ := hspan (s * (δ₀ : ℤ)) hs_mem w hw hbadw
      have hδ_dvd_δ₀ : (δ : ℤ) ∣ (δ₀ : ℤ) := by
        have := hδ_sp.2.1
        rcases hs_pm with rfl | rfl
        · simpa using this
        · simpa using this
      have hδ_ne : δ ≠ δ₀ := by
        intro h; subst h; exact hndvd hδ_sp.2.2.1
      have hδ_le : (δ : ℤ) ≤ (δ₀ : ℤ) := Int.le_of_dvd hδ₀Z hδ_dvd_δ₀
      have hδ_lt : δ < δ₀ := by omega
      exact hδ₀_min δ hδ_lt ⟨s * (δ₀ : ℤ), hs_mem, w, hw, hbadw, hδ_sp⟩
  -- Adım 2: A'daki her w için 0 ile w arasındaki tüm δ₀ katları A'dadır
  have hinterval : ∀ w ∈ A, ∀ k : ℤ, min 0 w ≤ k * (δ₀ : ℤ) → k * (δ₀ : ℤ) ≤ max 0 w →
      k * (δ₀ : ℤ) ∈ A := by
    intro w hw k hlo hhi
    obtain ⟨m, hm⟩ := hdvd_all w hw
    -- w = δ₀ * m = m * δ₀
    have hwm : w = m * (δ₀ : ℤ) := by linarith
    have hk_bounds : min 0 m ≤ k ∧ k ≤ max 0 m := by
      rw [hwm] at hlo hhi
      constructor
      · by_contra hlt
        have hlt' : k < min 0 m := not_le.mp hlt
        have h1 : k < 0 := lt_of_lt_of_le hlt' (min_le_left _ _)
        have h2 : k < m := lt_of_lt_of_le hlt' (min_le_right _ _)
        have : k * (δ₀ : ℤ) < min 0 (m * (δ₀ : ℤ)) := by
          rw [lt_min_iff]; exact ⟨by nlinarith, by nlinarith⟩
        omega
      · by_contra hgt
        have hgt' : max 0 m < k := not_le.mp hgt
        have h1 : 0 < k := lt_of_le_of_lt (le_max_left _ _) hgt'
        have h2 : m < k := lt_of_le_of_lt (le_max_right _ _) hgt'
        have : max 0 (m * (δ₀ : ℤ)) < k * (δ₀ : ℤ) := by
          rw [max_lt_iff]; exact ⟨by nlinarith, by nlinarith⟩
        omega
    by_cases hsmall_m : m = 0 ∨ m = s ∨ m = 2 * s ∨ m = -s
    · rcases hsmall_m with rfl | rfl | rfl | rfl
      · have hk0 : k = 0 := by omega
        subst hk0; simpa using h0
      · rcases hs_pm with rfl | rfl
        · have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa using hs_mem
        · have : k = 0 ∨ k = -1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa using hs_mem
      · rcases hs_pm with rfl | rfl
        · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl
          · simpa using h0
          · simpa using hs_mem
          · simpa using h2s_mem
        · have : k = 0 ∨ k = -1 ∨ k = -2 := by omega
          rcases this with rfl | rfl | rfl
          · simpa using h0
          · simpa using hs_mem
          · simpa using h2s_mem
      · rcases hs_pm with rfl | rfl
        · have : k = 0 ∨ k = -1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa [hwm] using hw
        · have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa [hwm] using hw
    · -- {s*δ₀, w} kötü çifttir; δ ∣ s*δ₀ ve minimallik => δ = δ₀
      have hbadw : IsBadPair (s * (δ₀ : ℤ)) w := by
        push Not at hsmall_m
        rcases hsmall_m with ⟨hm0, hms, hm2s, hmns⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
        · rcases hs_pm with rfl | rfl <;> omega
        · rw [hwm] at h; rcases mul_eq_zero.mp h with h1 | h2
          · exact hm0 h1
          · omega
        · rw [hwm] at h; have : (s - m) * (δ₀ : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · exact hms (by linarith)
          · omega
        · rw [hwm] at h; have : (m + s) * (δ₀ : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · exact hmns (by linarith)
          · omega
        · rw [hwm] at h; have : (m - 2 * s) * (δ₀ : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · exact hm2s (by linarith)
          · omega
        · rw [hwm] at h; have : (2 * m - s) * (δ₀ : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | h2
          · rcases hs_pm with rfl | rfl <;> omega
          · omega
      obtain ⟨δ, hδ_pos, hδ_s, hδ_w, hδ_fill⟩ := hspan (s * (δ₀ : ℤ)) hs_mem w hw hbadw
      have hδ_dvd_δ₀ : (δ : ℤ) ∣ (δ₀ : ℤ) := by
        rcases hs_pm with rfl | rfl <;> simpa using hδ_s
      have hδ_le : δ ≤ δ₀ := by
        have := Int.le_of_dvd hδ₀Z hδ_dvd_δ₀; omega
      have hδ_ge : δ₀ ≤ δ := by
        by_contra hlt
        exact hδ₀_min δ (by omega) ⟨s * (δ₀ : ℤ), hs_mem, w, hw, hbadw,
          ⟨hδ_pos, hδ_s, hδ_w, hδ_fill⟩⟩
      have hδ_eq : δ = δ₀ := by omega
      subst hδ_eq
      exact hδ_fill k (le_trans (by omega) hlo) (le_trans hhi (by omega))
  -- Artık A, [min A, max A] içindeki tüm δ₀ katlarıdır
  have hAne : A.Nonempty := ⟨0, h0⟩
  let lo := A.min' hAne
  let hi := A.max' hAne
  have hlo_mem : lo ∈ A := min'_mem A hAne
  have hhi_mem : hi ∈ A := max'_mem A hAne
  obtain ⟨mlo, hmlo⟩ := hdvd_all lo hlo_mem
  obtain ⟨mhi, hmhi⟩ := hdvd_all hi hhi_mem
  have hlo_le0 : lo ≤ 0 := min'_le A 0 h0
  have h0_lehi : 0 ≤ hi := le_max' A 0 h0
  have hmlo_le : mlo ≤ 0 := by nlinarith
  have hmhi_ge : 0 ≤ mhi := by nlinarith
  have hAeq : A = (Finset.range (mhi - mlo + 1).toNat).image (fun k : ℕ ↦ lo + (k : ℤ) * (δ₀ : ℤ)) := by
    ext x
    simp only [mem_image, mem_range]
    constructor
    · intro hx
      obtain ⟨mx, hmx⟩ := hdvd_all x hx
      have hx_lo : lo ≤ x := min'_le A x hx
      have hx_hi : x ≤ hi := le_max' A x hx
      have hmx_lo : mlo ≤ mx := by nlinarith
      have hmx_hi : mx ≤ mhi := by nlinarith
      refine ⟨(mx - mlo).toNat, by omega, ?_⟩
      have : ((mx - mlo).toNat : ℤ) = mx - mlo := Int.toNat_of_nonneg (by omega)
      rw [this]; linarith
    · rintro ⟨k, hk, rfl⟩
      have hk_le : (k : ℤ) ≤ mhi - mlo := by omega
      have hval : lo + (k : ℤ) * (δ₀ : ℤ) = (mlo + (k : ℤ)) * (δ₀ : ℤ) := by linarith
      rw [hval]
      by_cases hneg : mlo + (k : ℤ) ≤ 0
      · exact hinterval lo hlo_mem (mlo + k) (by nlinarith [min_le_right (0 : ℤ) lo])
          (by nlinarith [le_max_left (0 : ℤ) lo])
      · exact hinterval hi hhi_mem (mlo + k) (by nlinarith [min_le_left (0 : ℤ) hi])
          (by nlinarith [le_max_right (0 : ℤ) hi])
  have hcard_eq : A.card = (mhi - mlo + 1).toNat := by
    rw [hAeq, card_image_of_injective _ (fun k₁ k₂ h ↦ by
      have : ((k₁ : ℤ) - (k₂ : ℤ)) * (δ₀ : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · omega
      · omega), card_range]
  exact ⟨lo, δ₀, hδ₀_pos, by rwa [hcard_eq]⟩

/- ### Bölüm 4: Yang Lemma 3.3 ve Tek-Yönlü Lemma 4.1 -/

private def IsPrimBad (u v : ℤ) : Prop :=
  u < v ∧ IsBadPair u v ∧ Nat.Coprime u.natAbs v.natAbs

private lemma card_interval_family_onesided (S : Finset (ℕ × ℕ)) (P : Finset (ℤ × ℤ))
    (hS3 : ∀ p ∈ S, 3 ≤ p.1 + p.2)
    (h1 : ∀ p ∈ S, p.1 ≤ 1 ∨ p.2 ≤ 1)
    (hcov : ∀ p ∈ S, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P) :
    S.card ≤ P.card := by
  let f : ℕ × ℕ → ℤ × ℤ := fun p ↦
    if p.2 = 0 then (-(p.1 : ℤ), -1)
    else if p.2 = 1 then (-(p.1 : ℤ), 1)
    else if p.1 = 0 then (1, (p.2 : ℤ))
    else (-1, (p.2 : ℤ))
  have hf_mem : ∀ p ∈ S, f p ∈ P := by
    intro ⟨l, r⟩ hp
    have h3 := hS3 (l, r) hp
    have hmin := h1 (l, r) hp
    dsimp only [f]
    split_ifs with hr0 hr1 hl0
    · subst hr0
      refine hcov (l, 0) hp (-(l : ℤ)) (-1) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp
    · subst hr1
      refine hcov (l, 1) hp (-(l : ℤ)) 1 ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp
    · subst hl0
      refine hcov (0, r) hp 1 (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp
    · have hl1 : l = 1 := by omega
      subst hl1
      refine hcov (1, r) hp (-1) (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
      simp
  have hf_inj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro ⟨l₁, r₁⟩ hp₁ ⟨l₂, r₂⟩ hp₂ heq
    have h3₁ := hS3 (l₁, r₁) hp₁
    have h3₂ := hS3 (l₂, r₂) hp₂
    have hm₁ := h1 (l₁, r₁) hp₁
    have hm₂ := h1 (l₂, r₂) hp₂
    dsimp only [f] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> ext <;> omega
  calc S.card = (S.image f).card := (card_image_of_injOn hf_inj).symm
    _ ≤ P.card := card_le_card (image_subset_iff.mpr hf_mem)

private lemma card_coprime_pairs_two (M : ℕ) (hM : 2 ≤ M) :
    (((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).card =
      phiSum M - M := by
  classical
  let C := ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)
  have hfib := Finset.card_eq_sum_card_fiberwise (s := C) (t := Finset.Icc 2 M)
    (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
  rw [hfib]
  have hsum : (Finset.Icc 2 M).sum (fun b ↦ (C.filter (fun q ↦ q.2 = b)).card) =
      (Finset.Icc 2 M).sum (fun b ↦ Nat.totient b - 1) := by
    refine sum_congr rfl fun b hb ↦ ?_
    have hb2 : 2 ≤ b := (mem_Icc.mp hb).1
    have hbM : b ≤ M := (mem_Icc.mp hb).2
    have heq : C.filter (fun q ↦ q.2 = b) =
        (((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)).erase 1).image (fun a ↦ (a, b)) := by
      ext ⟨a, b'⟩
      simp only [C, mem_filter, mem_product, mem_Icc, mem_image, mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨ha2, _⟩, _⟩, hab, hcop⟩, rfl⟩
        exact ⟨a, ⟨by omega, ⟨by omega, by omega⟩, hcop⟩, rfl, rfl⟩
      · rintro ⟨a', ⟨ha1, ⟨ha1', hab⟩, hcop⟩, rfl, rfl⟩
        have hlt : a' < b := by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exfalso; have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega
          · exact hlt
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨hb2, hbM⟩⟩, hlt, hcop⟩, rfl⟩
    rw [heq, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1)]
    have h1in : 1 ∈ (Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b) := by
      simp only [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_left b⟩
    rw [card_erase_of_mem h1in, card_filter_coprime_Icc (by omega)]
  rw [hsum]
  have hphi_ge : ∀ b ∈ Finset.Icc 2 M, 1 ≤ Nat.totient b := fun b hb ↦
    Nat.totient_pos.mpr (by have := (mem_Icc.mp hb).1; omega)
  have hadd : (Finset.Icc 2 M).sum (fun b ↦ Nat.totient b - 1) + (M - 1) =
      (Finset.Icc 2 M).sum Nat.totient := by
    have h1 : (Finset.Icc 2 M).sum (fun b ↦ (Nat.totient b - 1) + 1) =
        (Finset.Icc 2 M).sum Nat.totient := sum_congr rfl fun b hb ↦ Nat.sub_add_cancel (hphi_ge b hb)
    rw [sum_add_distrib, sum_const, Nat.card_Icc] at h1
    simpa [smul_eq_mul] using h1
  have hphi_split : phiSum M = 1 + (Finset.Icc 2 M).sum Nat.totient := by
    simp only [phiSum]
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), Nat.totient_one]
  omega

private lemma card_noncoprime_le_coprime (M : ℕ) (hM : 2 ≤ M) :
    2 * (((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter
      (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2)).card + (M - 2) ≤
    2 * (((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter
      (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).card := by
  classical
  let All := ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2)
  let C := All.filter (fun q ↦ Nat.Coprime q.1 q.2)
  let NC := All.filter (fun q ↦ ¬ Nat.Coprime q.1 q.2)
  have hCeq : C = ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter
      (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2) := by
    ext q; simp [C, All, and_assoc]
  have hNCeq : NC = ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter
      (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2) := by
    ext q; simp [NC, All, and_assoc]
  rw [← hCeq, ← hNCeq]
  have hsplit : C.card + NC.card = All.card := card_filter_add_card_filter_not _
  have hAll : 2 * All.card = (M - 1) * (M - 2) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := All) (t := Finset.Icc 2 M)
      (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
    rw [hfib]
    have hsum : (Finset.Icc 2 M).sum (fun b ↦ (All.filter (fun q ↦ q.2 = b)).card) =
        (Finset.Icc 2 M).sum (fun b ↦ b - 2) := by
      refine sum_congr rfl fun b hb ↦ ?_
      have hb2 : 2 ≤ b := (mem_Icc.mp hb).1
      have hbM : b ≤ M := (mem_Icc.mp hb).2
      have heq : All.filter (fun q ↦ q.2 = b) = (Finset.Icc 2 (b - 1)).image (fun a ↦ (a, b)) := by
        ext ⟨a, b'⟩
        simp only [All, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨ha2, _⟩, _⟩, hab⟩, rfl⟩; exact ⟨a, ⟨ha2, by omega⟩, rfl, rfl⟩
        · rintro ⟨a', ⟨ha2, hab⟩, rfl, rfl⟩; exact ⟨⟨⟨⟨ha2, by omega⟩, ⟨hb2, hbM⟩⟩, by omega⟩, rfl⟩
      rw [heq, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), Nat.card_Icc]
      omega
    rw [hsum]
    have hshift : (Finset.Icc 2 M).sum (fun b ↦ b - 2) = (Finset.range (M - 1)).sum (fun i ↦ i) := by
      refine Finset.sum_bij (fun b _ ↦ b - 2) ?_ ?_ ?_ ?_
      · intro b hb; simp only [mem_Icc, mem_range] at hb ⊢; omega
      · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
      · intro k hk; simp only [mem_range] at hk; exact ⟨k + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro b _; rfl
    rw [hshift, mul_comm, Finset.sum_range_id_mul_two]
    have : M - 1 - 1 = M - 2 := by omega
    rw [this]
  have hCcard : C.card = phiSum M - M := by rw [hCeq, card_coprime_pairs_two M hM]
  have hlb := phiSum_lower_bound hM
  have hphi_ge_M : M ≤ phiSum M := by nlinarith
  have hM1 : 1 ≤ M := by omega
  zify [hM, hM1, hphi_ge_M] at hlb hCcard hsplit hAll ⊢
  nlinarith

private lemma card_interval_family_general (S : Finset (ℕ × ℕ)) (P : Finset (ℤ × ℤ))
    (hS3 : ∀ p ∈ S, 3 ≤ p.1 + p.2)
    (hcov : ∀ p ∈ S, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P) :
    S.card ≤ P.card + 1 := by
  classical
  by_cases h1 : ∀ p ∈ S, p.1 ≤ 1 ∨ p.2 ≤ 1
  · exact le_trans (card_interval_family_onesided S P hS3 h1 hcov) (Nat.le_succ _)
  · push Not at h1
    obtain ⟨⟨l_w, r_w⟩, hwS, hlw2, hrw2⟩ := h1
    have hSne : S.Nonempty := ⟨(l_w, r_w), hwS⟩
    let Λ : ℕ := S.sup Prod.fst
    let R : ℕ := S.sup Prod.snd
    have hΛ2 : 2 ≤ Λ := le_trans (by omega : 2 ≤ l_w) (Finset.le_sup (f := Prod.fst) hwS)
    have hR2 : 2 ≤ R := le_trans (by omega : 2 ≤ r_w) (Finset.le_sup (f := Prod.snd) hwS)
    obtain ⟨pΛ, hpΛS, hpΛeq⟩ := Finset.exists_mem_eq_sup S hSne Prod.fst
    obtain ⟨pR, hpRS, hpReq⟩ := Finset.exists_mem_eq_sup S hSne Prod.snd
    -- S'yi 4 ayrık parçaya böl
    let S_L := S.filter (fun p ↦ p.2 = 0)
    let S_R := S.filter (fun p ↦ p.1 = 0)
    let S_cop := S.filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
    let S_bad := S.filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ Nat.Coprime p.1 p.2)
    have hS_sub : S ⊆ S_L ∪ S_R ∪ S_cop ∪ S_bad := by
      intro ⟨l, r⟩ hp
      have h3 := hS3 (l, r) hp
      simp only [S_L, S_R, S_cop, S_bad, mem_union, mem_filter]
      by_cases hr0 : r = 0
      · left; left; left; exact ⟨hp, hr0⟩
      · by_cases hl0 : l = 0
        · left; left; right; exact ⟨hp, hl0⟩
        · by_cases hcop : Nat.Coprime l r
          · left; right; exact ⟨hp, by omega, by omega, hcop⟩
          · right; exact ⟨hp, by omega, by omega, hcop⟩
    have hS_le : S.card ≤ S_L.card + S_R.card + S_cop.card + S_bad.card := by
      calc S.card ≤ (S_L ∪ S_R ∪ S_cop ∪ S_bad).card := card_le_card hS_sub
        _ ≤ (S_L ∪ S_R ∪ S_cop).card + S_bad.card := card_union_le _ _
        _ ≤ (S_L ∪ S_R).card + S_cop.card + S_bad.card := by linarith [card_union_le (S_L ∪ S_R) S_cop]
        _ ≤ S_L.card + S_R.card + S_cop.card + S_bad.card := by linarith [card_union_le S_L S_R]
    -- P içinde 5 ayrık çift kümesi tanımla
    let P_L1 := (Finset.Icc 3 Λ).image (fun a : ℕ ↦ (-(a : ℤ), (-1 : ℤ)))
    let P_L2 := (((Finset.Icc 2 Λ) ×ˢ (Finset.Icc 2 Λ)).filter
      (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).image (fun q ↦ (-(q.2 : ℤ), -(q.1 : ℤ)))
    let P_R1 := (Finset.Icc 3 R).image (fun b : ℕ ↦ ((1 : ℤ), (b : ℤ)))
    let P_R2 := (((Finset.Icc 2 R) ×ˢ (Finset.Icc 2 R)).filter
      (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).image (fun q ↦ ((q.1 : ℤ), (q.2 : ℤ)))
    let P_mix := S_cop.image (fun p ↦ (-(p.1 : ℤ), (p.2 : ℤ)))
    have hPL1_sub : P_L1 ⊆ P := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; simp only [mem_Icc] at ha
      refine hcov pΛ hpΛS (-(a : ℤ)) (-1) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    have hPL2_sub : P_L2 ⊆ P := by
      intro x hx; obtain ⟨⟨a', a⟩, hq, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_product, mem_Icc] at hq
      refine hcov pΛ hpΛS (-(a : ℤ)) (-(a' : ℤ)) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
      · omega
      · intro h2
        have ha2 : a = 2 * a' := by omega
        rw [ha2] at hq
        have : a' ∣ Nat.gcd a' (2 * a') := Nat.dvd_gcd dvd_rfl (dvd_mul_left a' 2)
        rw [hq.2.2.gcd_eq_one] at this; have := Nat.dvd_one.mp this; omega
      · simpa [Int.natAbs_neg] using hq.2.2.symm
    have hPR1_sub : P_R1 ⊆ P := by
      intro x hx; obtain ⟨b, hb, rfl⟩ := mem_image.mp hx; simp only [mem_Icc] at hb
      refine hcov pR hpRS 1 (b : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    have hPR2_sub : P_R2 ⊆ P := by
      intro x hx; obtain ⟨⟨b', b⟩, hq, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_product, mem_Icc] at hq
      refine hcov pR hpRS (b' : ℤ) (b : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩, ?_⟩
      · intro h2
        have hb2 : b = 2 * b' := by omega
        rw [hb2] at hq
        have : b' ∣ Nat.gcd b' (2 * b') := Nat.dvd_gcd dvd_rfl (dvd_mul_left b' 2)
        rw [hq.2.2.gcd_eq_one] at this; have := Nat.dvd_one.mp this; omega
      · omega
      · simpa using hq.2.2
    have hPmix_sub : P_mix ⊆ P := by
      intro x hx; obtain ⟨⟨l, r⟩, hp, rfl⟩ := mem_image.mp hx
      simp only [S_cop, mem_filter] at hp
      have h3 := hS3 (l, r) hp.1
      refine hcov (l, r) hp.1 (-(l : ℤ)) (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩, ?_⟩
      · intro hneg
        have hlr : l = r := by omega
        subst hlr
        have := hp.2.2.2.gcd_eq_one
        rw [Nat.gcd_self] at this
        omega
      · simpa [Int.natAbs_neg] using hp.2.2.2
    -- 5 kümenin ikili ayrıklığı
    have hdisj_L : Disjoint P_L1 P_L2 := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨⟨a', _⟩, hq, heq⟩ := mem_image.mp hx2
      simp only [mem_filter, mem_product, mem_Icc] at hq
      simp only [Prod.mk.injEq] at heq; omega
    have hdisj_R : Disjoint P_R1 P_R2 := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨⟨b', _⟩, hq, heq⟩ := mem_image.mp hx2
      simp only [mem_filter, mem_product, mem_Icc] at hq
      simp only [Prod.mk.injEq] at heq; omega
    have hdisj_LR : Disjoint (P_L1 ∪ P_L2) (P_R1 ∪ P_R2) := by
      rw [disjoint_left]; intro x hx1 hx2
      have hneg : x.2 < 0 := by
        rcases mem_union.mp hx1 with h | h
        · obtain ⟨_, _, rfl⟩ := mem_image.mp h; omega
        · obtain ⟨⟨a', _⟩, hq, rfl⟩ := mem_image.mp h
          simp only [mem_filter, mem_product, mem_Icc] at hq; omega
      have hpos : 0 < x.2 := by
        rcases mem_union.mp hx2 with h | h
        · obtain ⟨b, hb, rfl⟩ := mem_image.mp h; simp only [mem_Icc] at hb; omega
        · obtain ⟨⟨_, b⟩, hq, rfl⟩ := mem_image.mp h
          simp only [mem_filter, mem_product, mem_Icc] at hq; omega
      omega
    have hdisj_mix : Disjoint ((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) P_mix := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨⟨l, r⟩, hp, rfl⟩ := mem_image.mp hx2
      simp only [S_cop, mem_filter] at hp
      rcases mem_union.mp hx1 with hL | hR
      · rcases mem_union.mp hL with h | h
        · obtain ⟨_, _, heq⟩ := mem_image.mp h; simp only [Prod.mk.injEq] at heq; omega
        · obtain ⟨⟨a', _⟩, hq, heq⟩ := mem_image.mp h
          simp only [mem_filter, mem_product, mem_Icc] at hq
          simp only [Prod.mk.injEq] at heq; omega
      · rcases mem_union.mp hR with h | h
        · obtain ⟨_, _, heq⟩ := mem_image.mp h; simp only [Prod.mk.injEq] at heq; omega
        · obtain ⟨⟨b', _⟩, hq, heq⟩ := mem_image.mp h
          simp only [mem_filter, mem_product, mem_Icc] at hq
          simp only [Prod.mk.injEq] at heq; omega
    have hP_ge : P_L1.card + P_L2.card + P_R1.card + P_R2.card + P_mix.card ≤ P.card := by
      have hsub : ((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) ∪ P_mix ⊆ P :=
        union_subset (union_subset (union_subset hPL1_sub hPL2_sub) (union_subset hPR1_sub hPR2_sub)) hPmix_sub
      calc P_L1.card + P_L2.card + P_R1.card + P_R2.card + P_mix.card
          = (((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) ∪ P_mix).card := by
            rw [card_union_of_disjoint hdisj_mix, card_union_of_disjoint hdisj_LR,
              card_union_of_disjoint hdisj_L, card_union_of_disjoint hdisj_R]; ring
        _ ≤ P.card := card_le_card hsub
    -- S_L, S_R, S_cop sayımları
    have hSL_le : S_L.card ≤ P_L1.card := by
      have hsub : S_L.image Prod.fst ⊆ Finset.Icc 3 Λ := by
        intro l hl; obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
        simp only [S_L, mem_filter] at hp
        have h3 := hS3 p hp.1
        exact mem_Icc.mpr ⟨by omega, Finset.le_sup (f := Prod.fst) hp.1⟩
      have hinj : Set.InjOn Prod.fst (S_L : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_coe, S_L, mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      rw [← card_image_of_injOn hinj]
      calc (S_L.image Prod.fst).card ≤ (Finset.Icc 3 Λ).card := card_le_card hsub
        _ = P_L1.card := (card_image_of_injective _ (fun a b h ↦ by simp at h; omega)).symm
    have hSR_le : S_R.card ≤ P_R1.card := by
      have hsub : S_R.image Prod.snd ⊆ Finset.Icc 3 R := by
        intro r hr; obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
        simp only [S_R, mem_filter] at hp
        have h3 := hS3 p hp.1
        exact mem_Icc.mpr ⟨by omega, Finset.le_sup (f := Prod.snd) hp.1⟩
      have hinj : Set.InjOn Prod.snd (S_R : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_coe, S_R, mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      rw [← card_image_of_injOn hinj]
      calc (S_R.image Prod.snd).card ≤ (Finset.Icc 3 R).card := card_le_card hsub
        _ = P_R1.card := (card_image_of_injective _ (fun a b h ↦ by simp at h; omega)).symm
    have hScop_eq : S_cop.card = P_mix.card :=
      (card_image_of_injective _ (fun p₁ p₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)).symm
    -- S_bad sayımı: NC(Λ) + NC(R) + (min Λ R - 1)
    let NC_L := ((Finset.Icc 2 Λ) ×ˢ (Finset.Icc 2 Λ)).filter (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2)
    let NC_R := ((Finset.Icc 2 R) ×ˢ (Finset.Icc 2 R)).filter (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2)
    let Diag := Finset.Icc 2 (min Λ R)
    have hSbad_le : S_bad.card ≤ NC_L.card + NC_R.card + Diag.card := by
      let B_lt := S_bad.filter (fun p ↦ p.1 < p.2)
      let B_gt := S_bad.filter (fun p ↦ p.2 < p.1)
      let B_eq := S_bad.filter (fun p ↦ p.1 = p.2)
      have hsub : S_bad ⊆ B_lt ∪ B_gt ∪ B_eq := by
        intro p hp; simp only [B_lt, B_gt, B_eq, mem_union, mem_filter]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · left; left; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
        · left; right; exact ⟨hp, h⟩
      have h2ge : ∀ p ∈ S_bad, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 ≤ Λ ∧ p.2 ≤ R := by
        intro ⟨l, r⟩ hp
        simp only [S_bad, mem_filter] at hp
        rcases hp with ⟨hpS, hl1, hr1, hnc⟩
        have hl2 : 2 ≤ l := by
          by_contra h; have hl_eq : l = 1 := by omega
          rw [hl_eq] at hnc; exact hnc (Nat.coprime_one_left r)
        have hr2 : 2 ≤ r := by
          by_contra h; have hr_eq : r = 1 := by omega
          rw [hr_eq] at hnc; exact hnc (Nat.coprime_one_right l)
        exact ⟨hl2, hr2, Finset.le_sup (f := Prod.fst) hpS, Finset.le_sup (f := Prod.snd) hpS⟩
      have hlt_le : B_lt.card ≤ NC_R.card := by
        refine card_le_card fun p hp ↦ ?_
        simp only [B_lt, NC_R, mem_filter, mem_product, mem_Icc] at hp ⊢
        have hg := h2ge p hp.1
        have hnc := (mem_filter.mp hp.1).2.2.2
        exact ⟨⟨⟨hg.1, by omega⟩, ⟨hg.2.1, hg.2.2.2⟩⟩, hp.2, hnc⟩
      have hgt_le : B_gt.card ≤ NC_L.card := by
        have hsub' : B_gt.image Prod.swap ⊆ NC_L := by
          intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          simp only [B_gt, NC_L, mem_filter, mem_product, mem_Icc, Prod.swap] at hp ⊢
          have hg := h2ge p hp.1
          have hnc := (mem_filter.mp hp.1).2.2.2
          exact ⟨⟨⟨hg.2.1, by omega⟩, ⟨hg.1, hg.2.2.1⟩⟩, hp.2, fun hc ↦ hnc hc.symm⟩
        rw [← card_image_of_injective B_gt Prod.swap_injective]
        exact card_le_card hsub'
      have heq_le : B_eq.card ≤ Diag.card := by
        have hsub' : B_eq.image Prod.fst ⊆ Diag := by
          intro k hk; obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
          simp only [B_eq, Diag, mem_filter, mem_Icc] at hp ⊢
          have hg := h2ge p hp.1
          exact ⟨hg.1, le_min hg.2.2.1 (by omega)⟩
        have hinj : Set.InjOn Prod.fst (B_eq : Set (ℕ × ℕ)) := by
          intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_coe, B_eq, mem_filter] at hp₁ hp₂
          exact Prod.ext h (by rw [← hp₁.2, ← hp₂.2, h])
        rw [← card_image_of_injOn hinj]
        exact card_le_card hsub'
      calc S_bad.card ≤ (B_lt ∪ B_gt ∪ B_eq).card := card_le_card hsub
        _ ≤ B_lt.card + B_gt.card + B_eq.card := by
            linarith [card_union_le (B_lt ∪ B_gt) B_eq, card_union_le B_lt B_gt]
        _ ≤ NC_L.card + NC_R.card + Diag.card := by omega
    have hPL2_card : P_L2.card = (((Finset.Icc 2 Λ) ×ˢ (Finset.Icc 2 Λ)).filter
        (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).card :=
      card_image_of_injective _ (fun q₁ q₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    have hPR2_card : P_R2.card = (((Finset.Icc 2 R) ×ˢ (Finset.Icc 2 R)).filter
        (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)).card :=
      card_image_of_injective _ (fun q₁ q₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    have hDiag_card : Diag.card = min Λ R - 1 := by
      simp only [Diag, Nat.card_Icc]; omega
    have hncL := card_noncoprime_le_coprime Λ hΛ2
    have hncR := card_noncoprime_le_coprime R hR2
    rw [← hPL2_card] at hncL
    rw [← hPR2_card] at hncR
    change 2 * NC_L.card + (Λ - 2) ≤ 2 * P_L2.card at hncL
    change 2 * NC_R.card + (R - 2) ≤ 2 * P_R2.card at hncR
    omega

/- ### Bölüm 5: Adım 4 (Çift-Yönlü Geniş AP Sayısı g ≤ c) -/

private lemma card_inter_Wd_le_two {R : Finset ℤ} {d : ℕ} (hd : 0 < d)
    (hAP : IsZAP R) (h0notR : (0 : ℤ) ∉ R) (hdvd : ∀ x ∈ R, (d : ℤ) ∣ x) :
    (R ∩ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ)).card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ (R ∩ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h3
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hx₁ : x₁ ∈ R ∧ x₁ ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) :=
    mem_inter.mp (hTsub (by simp))
  have hx₂ : x₂ ∈ R ∧ x₂ ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) :=
    mem_inter.mp (hTsub (by simp))
  have hx₃ : x₃ ∈ R ∧ x₃ ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) :=
    mem_inter.mp (hTsub (by simp))
  obtain ⟨a, δ, hδpos, hReq⟩ := hAP
  have hRcard : 3 ≤ R.card := by
    have := card_le_card (subset_trans hTsub inter_subset_left)
    rw [hTcard] at this; exact this
  -- δ, d'nin katıdır (R'de ardışık iki öğe d'nin katıdır)
  have h0inR : a ∈ R := by
    rw [hReq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have h1inR : a + (δ : ℤ) ∈ R := by
    rw [hReq]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  have hd_dvd_δ : (d : ℤ) ∣ (δ : ℤ) := by
    have hsub := dvd_sub (hdvd _ h1inR) (hdvd _ h0inR)
    simpa using hsub
  obtain ⟨k, hk⟩ := hd_dvd_δ
  have hkpos : 0 < k := by nlinarith
  -- R'deki herhangi iki öğenin farkı k*d'nin katıdır, ve zıt işaretli iki öğe varsa k onların katsayılarını bölmez
  have hdiff : ∀ u ∈ R, ∀ v ∈ R, (δ : ℤ) ∣ (v - u) := by
    intro u hu v hv
    rw [hReq] at hu hv
    obtain ⟨iu, _, rfl⟩ := mem_image.mp hu
    obtain ⟨iv, _, rfl⟩ := mem_image.mp hv
    exact ⟨(iv : ℤ) - (iu : ℤ), by ring⟩
  have hno0 : ∀ u ∈ R, ∀ v ∈ R, u < 0 → 0 < v → ¬ ((δ : ℤ) ∣ u) := by
    intro u hu v hv hu0 hv0 hdvd_u
    rw [hReq] at hu hv
    obtain ⟨iu, hiu, rfl⟩ := mem_image.mp hu
    obtain ⟨iv, hiv, rfl⟩ := mem_image.mp hv
    rw [mem_range] at hiu hiv
    obtain ⟨t, ht⟩ := hdvd_u
    have ht_neg : t < 0 := by nlinarith
    have hidx_lt : (iu : ℤ) - t < (iv : ℤ) := by nlinarith
    have h0mem : a + (((iu : ℤ) - t).toNat : ℤ) * (δ : ℤ) ∈ R := by
      rw [hReq]
      refine mem_image.mpr ⟨((iu : ℤ) - t).toNat, mem_range.mpr (by omega), rfl⟩
    have hval : a + (((iu : ℤ) - t).toNat : ℤ) * (δ : ℤ) = 0 := by
      have : (((iu : ℤ) - t).toNat : ℤ) = (iu : ℤ) - t := Int.toNat_of_nonneg (by omega)
      rw [this]; linarith
    rw [hval] at h0mem
    exact h0notR h0mem
  -- x₁, x₂, x₃'ün W_d'deki 4 elemandan 3'ü olması durumunda k için çelişki
  have hmem_W : ∀ x ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ),
      ∃ c : ℤ, (c = -2 ∨ c = -1 ∨ c = 1 ∨ c = 2) ∧ x = c * (d : ℤ) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨-2, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr rfl)), by ring⟩
  obtain ⟨c₁, hc₁, rfl⟩ := hmem_W x₁ hx₁.2
  obtain ⟨c₂, hc₂, rfl⟩ := hmem_W x₂ hx₂.2
  obtain ⟨c₃, hc₃, rfl⟩ := hmem_W x₃ hx₃.2
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hk_dvd : ∀ ci cj : ℤ, ci * (d : ℤ) ∈ R → cj * (d : ℤ) ∈ R → k ∣ (cj - ci) := by
    intro ci cj hci hcj
    obtain ⟨q, hq⟩ := hdiff _ hci _ hcj
    refine ⟨q, ?_⟩
    have : (cj - ci - k * q) * (d : ℤ) = 0 := by
      rw [hk] at hq
      linarith
    rcases mul_eq_zero.mp this with h | h <;> linarith
  have hk_ndvd : ∀ ci cj : ℤ, ci * (d : ℤ) ∈ R → cj * (d : ℤ) ∈ R → ci < 0 → 0 < cj → ¬ (k ∣ ci) := by
    intro ci cj hci hcj hneg hpos hdvd_c
    apply hno0 (ci * d) hci (cj * d) hcj (by nlinarith) (by nlinarith)
    obtain ⟨q, hq⟩ := hdvd_c
    exact ⟨q, by nlinarith⟩
  have h12' : c₁ ≠ c₂ := fun h ↦ h12 (by rw [h])
  have h13' : c₁ ≠ c₃ := fun h ↦ h13 (by rw [h])
  have h23' : c₂ ≠ c₃ := fun h ↦ h23 (by rw [h])
  -- Any 3 distinct elements of {-2, -1, 1, 2} contain a pair differing by 1 (so k ∣ 1)
  -- and a negative + positive pair (so ¬ k ∣ c_neg), contradiction since k ∣ 1 → k ∣ c_neg.
  have hk_dvd_one : k ∣ 1 := by
    have hd12 := hk_dvd c₁ c₂ hx₁.1 hx₂.1
    have hd21 := hk_dvd c₂ c₁ hx₂.1 hx₁.1
    have hd13 := hk_dvd c₁ c₃ hx₁.1 hx₃.1
    have hd31 := hk_dvd c₃ c₁ hx₃.1 hx₁.1
    have hd23 := hk_dvd c₂ c₃ hx₂.1 hx₃.1
    have hd32 := hk_dvd c₃ c₂ hx₃.1 hx₂.1
    rcases hc₁ with rfl | rfl | rfl | rfl <;>
      rcases hc₂ with rfl | rfl | rfl | rfl <;>
      rcases hc₃ with rfl | rfl | rfl | rfl <;>
      first
      | contradiction
      | (norm_num at hd12; exact hd12)
      | (norm_num at hd21; exact hd21)
      | (norm_num at hd13; exact hd13)
      | (norm_num at hd31; exact hd31)
      | (norm_num at hd23; exact hd23)
  have hneg_pos : ∃ cneg cpos : ℤ, cneg * (d : ℤ) ∈ R ∧ cpos * (d : ℤ) ∈ R ∧ cneg < 0 ∧ 0 < cpos := by
    rcases hc₁ with rfl | rfl | rfl | rfl <;>
      rcases hc₂ with rfl | rfl | rfl | rfl <;>
      rcases hc₃ with rfl | rfl | rfl | rfl <;>
      first
      | contradiction
      | exact ⟨_, _, hx₁.1, hx₂.1, by omega, by omega⟩
      | exact ⟨_, _, hx₁.1, hx₃.1, by omega, by omega⟩
      | exact ⟨_, _, hx₂.1, hx₁.1, by omega, by omega⟩
      | exact ⟨_, _, hx₂.1, hx₃.1, by omega, by omega⟩
      | exact ⟨_, _, hx₃.1, hx₁.1, by omega, by omega⟩
  obtain ⟨cneg, cpos, hcn, hcp, hneg, hpos⟩ := hneg_pos
  exact hk_ndvd cneg cpos hcn hcp hneg hpos (hk_dvd_one.trans (one_dvd cneg))

/- ### Bölüm 6: Ana Derece Teoreminin Birleştirilmesi (Adım 1-5) -/

private lemma isZAP_step_unique {A : Finset ℤ} {a₁ a₂ : ℤ} {d₁ d₂ : ℕ}
    (hcard : 2 ≤ A.card) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (heq₁ : A = (Finset.range A.card).image (fun k : ℕ ↦ a₁ + (k : ℤ) * (d₁ : ℤ)))
    (heq₂ : A = (Finset.range A.card).image (fun k : ℕ ↦ a₂ + (k : ℤ) * (d₂ : ℤ))) :
    a₁ = a₂ ∧ d₁ = d₂ := by
  have hmin1 : ∀ x ∈ A, a₁ ≤ x := by
    intro x hx; rw [heq₁] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx; nlinarith
  have hmin2 : ∀ x ∈ A, a₂ ≤ x := by
    intro x hx; rw [heq₂] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx; nlinarith
  have ha1_mem : a₁ ∈ A := by rw [heq₁]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have ha2_mem : a₂ ∈ A := by rw [heq₂]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have ha_eq : a₁ = a₂ := le_antisymm (hmin1 a₂ ha2_mem) (hmin2 a₁ ha1_mem)
  subst ha_eq
  have h1_mem1 : a₁ + (d₁ : ℤ) ∈ A := by
    rw [heq₁]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  have h1_mem2 : a₁ + (d₂ : ℤ) ∈ A := by
    rw [heq₂]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  rw [heq₂] at h1_mem1
  obtain ⟨k₂, _, hk₂⟩ := mem_image.mp h1_mem1
  rw [heq₁] at h1_mem2
  obtain ⟨k₁, _, hk₁⟩ := mem_image.mp h1_mem2
  have hk₂_pos : 1 ≤ k₂ := by
    rcases Nat.eq_zero_or_pos k₂ with rfl | hpos
    · simp at hk₂; omega
    · exact hpos
  have hk₁_pos : 1 ≤ k₁ := by
    rcases Nat.eq_zero_or_pos k₁ with rfl | hpos
    · simp at hk₁; omega
    · exact hpos
  have hd_le1 : (d₂ : ℤ) ≤ (d₁ : ℤ) := by nlinarith
  have hd_le2 : (d₁ : ℤ) ≤ (d₂ : ℤ) := by nlinarith
  exact ⟨rfl, by omega⟩

end L3Helpers

set_option maxHeartbeats 800000 in
/-- HEDEF L3 (orta-zor; kanıt taslağı `projects/e272/teslim/A_claude_*.md`). Derece teoremi:
z'yi içeren üyelerden oluşan AP-kesişimli bir aile, z'yi içermeyen bir Q kümesini boş olmayan AP'lerde kesiyorsa
en çok C(N,2) üyelidir. (Yang'ın Lemma 3.3 ve Teorem 5.2'sine dayanır; bunların Lean karşılığı
github.com/lixiang90/Erdos272 deposunda, `Erdos272/Resources/StarBound30.lean` ve komşu modüllerde, farklı tanımlarla.) -/
theorem card_le_choose_two_of_avoider (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 := by
  classical
  by_cases hGempty : G = ∅
  · rw [hGempty, card_empty]; exact Nat.zero_le _
  obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGempty
  have hz_mem_Icc : z ∈ Finset.Icc 1 N := (mem_powerset.mp (hG.1 hS₀)) (hz S₀ hS₀)
  have hQne : Q.Nonempty := by
    obtain ⟨l, hlpos, a, d, hcard, hset⟩ := hmeet S₀ hS₀
    have hne : (S₀ ∩ Q).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, coe_empty] at hcard; simp at hcard
      rw [← hcard] at hlpos; exact lt_irrefl 0 hlpos
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (mem_inter.mp hx).2⟩
  have hN2 : 2 ≤ N := by
    obtain ⟨q₀, hq₀⟩ := hQne
    have hq_Icc := mem_Icc.mp (hQ hq₀)
    have hz_Icc := mem_Icc.mp hz_mem_Icc
    have hne : q₀ ≠ z := fun h ↦ hzQ (h ▸ hq₀)
    omega
  -- Öteleme: I = shiftZ z (Icc 1 N \ {z}), QZ = shiftZ z Q, CZ = I \ QZ, GZ = G.image (shiftZ z)
  let Ω : Finset ℕ := Finset.Icc 1 N
  let I : Finset ℤ := shiftZ z (Ω.erase z)
  let QZ : Finset ℤ := shiftZ z Q
  let CZ : Finset ℤ := I \ QZ
  let GZ : Finset (Finset ℤ) := G.image (shiftZ z)
  have hGZ_card : GZ.card = G.card := card_image_of_injective G (shiftZ_inj z)
  have hI_card : I.card = N - 1 := by
    rw [shiftZ_card, card_erase_of_mem hz_mem_Icc, Nat.card_Icc]; omega
  have hQZ_sub_I : QZ ⊆ I := by
    intro w hw
    obtain ⟨x, hxQ, rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨x, mem_erase.mpr ⟨fun h ↦ hzQ (h ▸ hxQ), hQ hxQ⟩, rfl⟩
  have h0_not_I : (0 : ℤ) ∉ I := by
    intro h0; obtain ⟨x, hx, hxeq⟩ := mem_image.mp h0
    have := (mem_erase.mp hx).1; omega
  have h0_not_QZ : (0 : ℤ) ∉ QZ := fun h ↦ h0_not_I (hQZ_sub_I h)
  have h0_not_CZ : (0 : ℤ) ∉ CZ := fun h ↦ h0_not_I (sdiff_subset h)
  have hqc : QZ.card + CZ.card = N - 1 := by
    have hcs : CZ.card + QZ.card = I.card := card_sdiff_add_card_eq_card hQZ_sub_I
    omega
  -- GZ özellikleri
  have hGZ_sub : ∀ A ∈ GZ, A ⊆ insert 0 I ∧ (0 : ℤ) ∈ A := by
    intro A hA
    obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA
    refine ⟨?_, mem_image.mpr ⟨z, hz S hSG, by omega⟩⟩
    intro w hw
    obtain ⟨x, hxS, rfl⟩ := mem_image.mp hw
    by_cases hxz : x = z
    · subst hxz; exact mem_insert.mpr (Or.inl (by omega))
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨x, mem_erase.mpr ⟨hxz, (mem_powerset.mp (hG.1 hSG)) hxS⟩, rfl⟩))
  have hGZ_inter : ∀ A ∈ GZ, ∀ B ∈ GZ, A ≠ B → IsZAP (A ∩ B) := by
    intro A hA B hB hne
    obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA
    obtain ⟨T, hTG, rfl⟩ := mem_image.mp hB
    have hST : S ≠ T := fun h ↦ hne (h ▸ rfl)
    rw [← shiftZ_inter]
    exact isZAP_shiftZ_of_isAPOfLength (hG.2 hSG hTG hST)
  have hGZ_meet : ∀ A ∈ GZ, IsZAP (A ∩ QZ) ∧ (A ∩ QZ).Nonempty := by
    intro A hA
    obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA
    rw [← shiftZ_inter]
    have hm := hmeet S hSG
    refine ⟨isZAP_shiftZ_of_isAPOfLength hm, ?_⟩
    obtain ⟨l, hlpos, a, d, hcard, _⟩ := hm
    have hne : (S ∩ Q).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, coe_empty] at hcard; simp at hcard
      rw [← hcard] at hlpos; exact lt_irrefl 0 hlpos
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x : ℤ) - (z : ℤ), mem_image.mpr ⟨x, hx, rfl⟩⟩
  -- GZ = X ∪ Y ∪ Z
  let X := GZ.filter (fun A ↦ A.card ≤ 2)
  let Y := GZ.filter (fun A ↦ A.card = 3)
  let Z := GZ.filter (fun A ↦ 4 ≤ A.card)
  have hGZ_split : GZ.card = X.card + Y.card + Z.card := by
    have hXY : Disjoint X Y := by
      rw [disjoint_left]; intro A h1 h2; simp only [X, Y, mem_filter] at h1 h2; omega
    have hXYZ : Disjoint (X ∪ Y) Z := by
      rw [disjoint_left]; intro A h1 h2; simp only [X, Y, Z, mem_union, mem_filter] at h1 h2; omega
    have hunion : GZ = (X ∪ Y) ∪ Z := by
      ext A; simp only [X, Y, Z, mem_union, mem_filter]; constructor
      · intro hA; by_cases h2 : A.card ≤ 2; · left; left; exact ⟨hA, h2⟩
        · by_cases h3 : A.card = 3; · left; right; exact ⟨hA, h3⟩
          · right; exact ⟨hA, by omega⟩
      · rintro ((⟨hA, _⟩ | ⟨hA, _⟩) | ⟨hA, _⟩) <;> exact hA
    rw [hunion, card_union_of_disjoint hXYZ, card_union_of_disjoint hXY]
  -- K = Z'deki bir üyede bulunan kötü çiftler (2 elemanlı altkümeler olarak: I.powersetCard 2)
  let K : Finset (Finset ℤ) := (I.powersetCard 2).filter (fun P ↦
    ∃ u v : ℤ, P = {u, v} ∧ IsBadPair u v ∧ ∃ A ∈ Z, P ⊆ A)
  let K_C := K.filter (fun P ↦ P ⊆ CZ)
  let K_Q := K.filter (fun P ↦ ¬ P ⊆ CZ)
  have hK_split : K_C.card + K_Q.card = K.card := card_filter_add_card_filter_not _
  have hKC_le : K_C.card ≤ CZ.card.choose 2 := by
    have hsub : K_C ⊆ CZ.powersetCard 2 := by
      intro P hP; simp only [K_C, K, mem_filter, mem_powersetCard] at hP ⊢
      exact ⟨hP.2, hP.1.1.2⟩
    calc K_C.card ≤ (CZ.powersetCard 2).card := card_le_card hsub
      _ = CZ.card.choose 2 := card_powersetCard 2 CZ
  -- Adım 1: X.card ≤ QZ.card
  have hStep1 : X.card ≤ QZ.card := by
    have hX_map : ∀ A ∈ X, ∃ u ∈ QZ, A = {0, u} := by
      intro A hA
      have hAGZ := (mem_filter.mp hA).1
      have hle2 := (mem_filter.mp hA).2
      have h0A := (hGZ_sub A hAGZ).2
      obtain ⟨u, hu⟩ := (hGZ_meet A hAGZ).2
      have huA := (mem_inter.mp hu).1
      have huQ := (mem_inter.mp hu).2
      have hu0 : u ≠ 0 := fun h ↦ h0_not_QZ (h ▸ huQ)
      have hsub : ({0, u} : Finset ℤ) ⊆ A := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl; exact h0A; exact huA
      have hcard2 : ({0, u} : Finset ℤ).card = 2 := by
        rw [card_insert_of_notMem (by simp [hu0.symm]), card_singleton]
      exact ⟨u, huQ, (eq_of_subset_of_card_le hsub (by omega)).symm⟩
    have hsub : X ⊆ QZ.image (fun u ↦ ({0, u} : Finset ℤ)) := by
      intro A hA; obtain ⟨u, huQ, rfl⟩ := hX_map A hA
      exact mem_image.mpr ⟨u, huQ, rfl⟩
    exact le_trans (card_le_card hsub) card_image_le
  -- Adım 2: Y.card + K_Q.card + CZ.card.choose 2 ≤ (N - 1).choose 2
  have hStep2 : Y.card + K_Q.card + CZ.card.choose 2 ≤ (N - 1).choose 2 := by
    let YP : Finset (Finset ℤ) := Y.image (fun A ↦ A.erase 0)
    have hYP_card : YP.card = Y.card := by
      apply card_image_of_injOn
      intro A hA B hB hAB
      have h0A := (hGZ_sub A (mem_filter.mp hA).1).2
      have h0B := (hGZ_sub B (mem_filter.mp hB).1).2
      dsimp only at hAB
      calc A = insert 0 (A.erase 0) := (insert_erase h0A).symm
        _ = insert 0 (B.erase 0) := by rw [hAB]
        _ = B := insert_erase h0B
    have hYP_sub : YP ⊆ I.powersetCard 2 := by
      intro P hP; obtain ⟨A, hAY, rfl⟩ := mem_image.mp hP
      have hAGZ := (mem_filter.mp hAY).1
      have hc3 := (mem_filter.mp hAY).2
      have hsubI := (hGZ_sub A hAGZ).1
      have h0A := (hGZ_sub A hAGZ).2
      rw [mem_powersetCard]
      refine ⟨?_, by rw [card_erase_of_mem h0A, hc3]⟩
      intro x hx
      have hxA := mem_of_mem_erase hx
      have hx0 := ne_of_mem_erase hx
      rcases mem_insert.mp (hsubI hxA) with rfl | hxI
      · exact (hx0 rfl).elim
      · exact hxI
    have hYP_disj_CZ : Disjoint YP (CZ.powersetCard 2) := by
      rw [disjoint_left]; intro P hPY hPC
      obtain ⟨A, hAY, rfl⟩ := mem_image.mp hPY
      have hAGZ := (mem_filter.mp hAY).1
      obtain ⟨u, hu⟩ := (hGZ_meet A hAGZ).2
      have huA := (mem_inter.mp hu).1
      have huQ := (mem_inter.mp hu).2
      have hu0 : u ≠ 0 := fun h ↦ h0_not_QZ (h ▸ huQ)
      have huC : u ∈ CZ := (mem_powersetCard.mp hPC).1 (mem_erase.mpr ⟨hu0, huA⟩)
      exact (mem_sdiff.mp huC).2 huQ
    have hYP_disj_KQ : Disjoint YP K_Q := by
      rw [disjoint_left]; intro P hPY hPK
      obtain ⟨A, hAY, rfl⟩ := mem_image.mp hPY
      have hAGZ := (mem_filter.mp hAY).1
      have h0A := (hGZ_sub A hAGZ).2
      simp only [K_Q, K, mem_filter] at hPK
      obtain ⟨u, v, hPuv, hbad, B, hBZ, hPB⟩ := hPK.1.2
      have hBGZ := (mem_filter.mp hBZ).1
      have hB4 := (mem_filter.mp hBZ).2
      have h0B := (hGZ_sub B hBGZ).2
      have hAB_ne : A ≠ B := by
        intro h; subst h; have := (mem_filter.mp hAY).2; omega
      have hA_sub_B : A ⊆ B := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0; exact h0B
        · exact hPB (mem_erase.mpr ⟨hx0, hx⟩)
      have hinter_eq : A ∩ B = A := inter_eq_left.mpr hA_sub_B
      have hAP_A : IsZAP A := by rw [← hinter_eq]; exact hGZ_inter A hAGZ B hBGZ hAB_ne
      have hA_eq : A = {0, u, v} := by
        calc A = insert 0 (A.erase 0) := (insert_erase h0A).symm
          _ = insert 0 {u, v} := by rw [hPuv]
          _ = {0, u, v} := rfl
      rw [hA_eq] at hAP_A
      exact not_isZAP_triple_of_isBadPair hbad hAP_A
    have hKQ_disj_CZ : Disjoint K_Q (CZ.powersetCard 2) := by
      rw [disjoint_left]; intro P hPK hPC
      exact (mem_filter.mp hPK).2 (mem_powersetCard.mp hPC).1
    have hsub_all : (YP ∪ K_Q) ∪ CZ.powersetCard 2 ⊆ I.powersetCard 2 := by
      refine union_subset (union_subset hYP_sub ?_) ?_
      · intro P hP; exact (mem_filter.mp (mem_filter.mp hP).1).1
      · intro P hP; rw [mem_powersetCard] at hP ⊢; exact ⟨subset_trans hP.1 sdiff_subset, hP.2⟩
    calc Y.card + K_Q.card + CZ.card.choose 2
        = YP.card + K_Q.card + (CZ.powersetCard 2).card := by rw [hYP_card, card_powersetCard]
      _ = ((YP ∪ K_Q) ∪ CZ.powersetCard 2).card := by
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hYP_disj_CZ, hKQ_disj_CZ⟩),
            card_union_of_disjoint hYP_disj_KQ]
      _ ≤ (I.powersetCard 2).card := card_le_card hsub_all
      _ = (N - 1).choose 2 := by rw [card_powersetCard, hI_card]
  -- Adım 3 & 4: Z'yi AP olanlar (Z_AP) ve eğri olanlar (Z_cr) olarak ayır
  let Z_AP := Z.filter IsZAP
  let Z_cr := Z.filter (fun A ↦ ¬ IsZAP A)
  have hZ_split : Z_AP.card + Z_cr.card = Z.card := card_filter_add_card_filter_not _
  -- K_cr: Z_cr'deki her eğri A için özel bir kötü çift seç (Theorem 5.2 + Lemma 5.1)
  have hcr_priv : ∀ A ∈ Z_cr, ∃ P ∈ K, P ⊆ A ∧ ∀ B ∈ Z, B ≠ A → ¬ P ⊆ B := by
    intro A hA
    have hAZ := (mem_filter.mp hA).1
    have hnotAP := (mem_filter.mp hA).2
    have hAGZ := (mem_filter.mp hAZ).1
    have hA4 := (mem_filter.mp hAZ).2
    have h0A := (hGZ_sub A hAGZ).2
    have hex : ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ ¬ ∃ δ, SpannedAt A u v δ := by
      by_contra hall
      push Not at hall
      exact hnotAP (isZAP_of_all_badPair_spanned h0A hA4 hall)
    obtain ⟨u, huA, v, hvA, hbad, hnspan⟩ := hex
    have hsubI := (hGZ_sub A hAGZ).1
    have huI : u ∈ I := by
      rcases mem_insert.mp (hsubI huA) with h0 | hi
      · exact (hbad.1 h0).elim
      · exact hi
    have hvI : v ∈ I := by
      rcases mem_insert.mp (hsubI hvA) with h0 | hi
      · exact (hbad.2.1 h0).elim
      · exact hi
    refine ⟨{u, v}, ?_, ?_, ?_⟩
    · simp only [K, mem_filter, mem_powersetCard]
      refine ⟨⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huI; exact hvI,
        by rw [card_insert_of_notMem (by simp [hbad.2.2.1]), card_singleton]⟩,
        u, v, rfl, hbad, A, hAZ, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huA; exact hvA⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huA; exact hvA
    · intro B hBZ hBA hPB
      have hBGZ := (mem_filter.mp hBZ).1
      have h0B := (hGZ_sub B hBGZ).2
      have hAP_AB := hGZ_inter A hAGZ B hBGZ hBA.symm
      exact hnspan (spannedAt_of_inter_isZAP h0A h0B hAP_AB huA (hPB (by simp)) hvA (hPB (by simp)))
  -- Eğri üyelerden K'ya enjeksiyon, görüntüsü Z_AP tarafından kapsanan çiftlerden ayrık!
  let K_AP : Finset (Finset ℤ) := K.filter (fun P ↦ ∃ A ∈ Z_AP, P ⊆ A)
  let K_only_cr : Finset (Finset ℤ) := K.filter (fun P ↦ ¬ ∃ A ∈ Z_AP, P ⊆ A)
  have hK_ap_split : K_AP.card + K_only_cr.card = K.card := card_filter_add_card_filter_not _
  have hZcr_le : Z_cr.card ≤ K_only_cr.card := by
    choose fP hfP using hcr_priv
    let g : Finset ℤ → Finset ℤ := fun A ↦ if h : A ∈ Z_cr then fP A h else ∅
    have hg_mem : ∀ A ∈ Z_cr, g A ∈ K_only_cr := by
      intro A hA
      dsimp only [g]; rw [dif_pos hA]
      obtain ⟨hPK, _, hpriv⟩ := hfP A hA
      refine mem_filter.mpr ⟨hPK, ?_⟩
      rintro ⟨B, hBAP, hPB⟩
      have hBZ := (mem_filter.mp hBAP).1
      have hBA : B ≠ A := by
        intro h; subst h; exact (mem_filter.mp hA).2 (mem_filter.mp hBAP).2
      exact hpriv B hBZ hBA hPB
    have hg_inj : Set.InjOn g (Z_cr : Set (Finset ℤ)) := by
      intro A hA B hB heq
      have hA' : A ∈ Z_cr := Finset.mem_coe.mp hA
      have hB' : B ∈ Z_cr := Finset.mem_coe.mp hB
      dsimp only [g] at heq
      rw [dif_pos hA', dif_pos hB'] at heq
      by_contra hne
      have hPB : fP A hA' ⊆ B := heq ▸ (hfP B hB').2.1
      exact (hfP A hA').2.2 B (mem_filter.mp hB').1 (Ne.symm hne) hPB
    calc Z_cr.card = (Z_cr.image g).card := (card_image_of_injOn hg_inj).symm
      _ ≤ K_only_cr.card := card_le_card (image_subset_iff.mpr hg_mem)
  -- Şimdi Z_AP'yi adım d ∈ Finset.Icc 1 N'ye göre grupla
  have hZAP_param : ∀ A ∈ Z_AP, ∃ d ∈ Finset.Icc 1 N, ∃ l r : ℕ,
      3 ≤ l + r ∧ A = (Finset.range (l + r + 1)).image (fun k : ℕ ↦ (-(l : ℤ) + (k : ℤ)) * (d : ℤ)) := by
    intro A hA
    have hAZ := (mem_filter.mp hA).1
    have hAP := (mem_filter.mp hA).2
    have hAGZ := (mem_filter.mp hAZ).1
    have hA4 := (mem_filter.mp hAZ).2
    have h0A := (hGZ_sub A hAGZ).2
    obtain ⟨a, d, hdpos, hAeq⟩ := hAP
    have h0in : (0 : ℤ) ∈ (Finset.range A.card).image (fun k : ℕ ↦ a + (k : ℤ) * (d : ℤ)) := hAeq ▸ h0A
    obtain ⟨l, hl, hleq⟩ := mem_image.mp h0in
    rw [mem_range] at hl
    let r : ℕ := A.card - 1 - l
    have hlr : l + r + 1 = A.card := by omega
    have hdN : d ≤ N := by
      -- A'da a ve a + d var; her ikisi insert 0 I içinde, yani -(N-1) .. N-1 aralığında, aslında farkları ≤ N-1
      have ha_mem : a ∈ A := by rw [hAeq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
      have ha1_mem : a + (d : ℤ) ∈ A := by rw [hAeq]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
      have hbd : ∀ w ∈ A, 1 - (z : ℤ) ≤ w ∧ w ≤ (N : ℤ) - (z : ℤ) := by
        intro w hw
        rcases mem_insert.mp ((hGZ_sub A hAGZ).1 hw) with rfl | hwI
        · have := mem_Icc.mp hz_mem_Icc; omega
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hwI
          have := mem_Icc.mp (mem_erase.mp hx).2; omega
      have h1 := hbd a ha_mem
      have h2 := hbd (a + (d : ℤ)) ha1_mem
      omega
    refine ⟨d, mem_Icc.mpr ⟨hdpos, hdN⟩, l, r, by omega, ?_⟩
    rw [hlr]
    conv_lhs => rw [hAeq]
    ext w
    simp only [mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by linarith⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by linarith⟩
  -- Her d ∈ Icc 1 N için Z_d ve S_d tanımla
  let Z_d (d : ℕ) : Finset (Finset ℤ) := Z_AP.filter (fun A ↦
    ∃ l r : ℕ, 3 ≤ l + r ∧ A = (Finset.range (l + r + 1)).image (fun k : ℕ ↦ (-(l : ℤ) + (k : ℤ)) * (d : ℤ)))
  have hZAP_disj : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N, d₁ ≠ d₂ → Disjoint (Z_d d₁) (Z_d d₂) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [disjoint_left]; intro A h1 h2
    simp only [Z_d, mem_filter] at h1 h2
    obtain ⟨l₁, r₁, h3₁, heq₁⟩ := h1.2
    obtain ⟨l₂, r₂, h3₂, heq₂⟩ := h2.2
    have hA4 := (mem_filter.mp (mem_filter.mp h1.1).1).2
    have hd1pos : 0 < d₁ := (mem_Icc.mp hd₁).1
    have hd2pos : 0 < d₂ := (mem_Icc.mp hd₂).1
    have hc1 : A.card = l₁ + r₁ + 1 := by
      rw [heq₁, card_image_of_injective _ (fun x y h ↦ by
        have h0 : ((x : ℤ) - (y : ℤ)) * (d₁ : ℤ) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h' | h' <;> omega), card_range]
    have hc2 : A.card = l₂ + r₂ + 1 := by
      rw [heq₂, card_image_of_injective _ (fun x y h ↦ by
        have h0 : ((x : ℤ) - (y : ℤ)) * (d₂ : ℤ) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with h' | h' <;> omega), card_range]
    have hrew1 : A = (Finset.range A.card).image (fun k : ℕ ↦ -(l₁ : ℤ) * (d₁ : ℤ) + (k : ℤ) * (d₁ : ℤ)) := by
      rw [hc1, heq₁]; ext w; simp only [mem_image]
      constructor <;> (rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by ring⟩)
    have hrew2 : A = (Finset.range A.card).image (fun k : ℕ ↦ -(l₂ : ℤ) * (d₂ : ℤ) + (k : ℤ) * (d₂ : ℤ)) := by
      rw [hc2, heq₂]; ext w; simp only [mem_image]
      constructor <;> (rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, by ring⟩)
    exact hne (isZAP_step_unique (by omega) hd1pos hd2pos hrew1 hrew2).2
  have hZAP_card : Z_AP.card = (Finset.Icc 1 N).sum (fun d ↦ (Z_d d).card) := by
    have hunion : Z_AP = (Finset.Icc 1 N).biUnion Z_d := by
      ext A; simp only [mem_biUnion, Z_d, mem_filter]; constructor
      · intro hA; obtain ⟨d, hd, l, r, h3, heq⟩ := hZAP_param A hA
        exact ⟨d, hd, hA, l, r, h3, heq⟩
      · rintro ⟨_, _, hA, _⟩; exact hA
    rw [hunion, card_biUnion (fun d₁ hd₁ d₂ hd₂ hne ↦ hZAP_disj d₁ hd₁ d₂ hd₂ hne)]
  -- K_AP içinde gcd = d olan kötü çiftler P_d
  let K_d (d : ℕ) : Finset (Finset ℤ) := K_AP.filter (fun P ↦
    ∃ u v : ℤ, P = {u, v} ∧ Nat.gcd u.natAbs v.natAbs = d)
  have hKd_disj : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N, d₁ ≠ d₂ → Disjoint (K_d d₁) (K_d d₂) := by
    intro d₁ _ d₂ _ hne
    rw [disjoint_left]; intro P h1 h2
    simp only [K_d, mem_filter] at h1 h2
    obtain ⟨u₁, v₁, hP1, hg1⟩ := h1.2
    obtain ⟨u₂, v₂, hP2, hg2⟩ := h2.2
    have heq : ({u₁, v₁} : Finset ℤ) = {u₂, v₂} := hP1.symm.trans hP2
    have hmem1 : u₁ ∈ ({u₂, v₂} : Finset ℤ) := by rw [← heq]; simp
    have hmem2 : v₁ ∈ ({u₂, v₂} : Finset ℤ) := by rw [← heq]; simp
    have hmem3 : u₂ ∈ ({u₁, v₁} : Finset ℤ) := by rw [heq]; simp
    have hmem4 : v₂ ∈ ({u₁, v₁} : Finset ℤ) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at hmem1 hmem2 hmem3 hmem4
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
    · rcases hmem4 with rfl | rfl <;> exact hne (hg1.symm.trans hg2)
    · exact hne (hg1.symm.trans hg2)
    · exact hne (hg1.symm.trans ((Nat.gcd_comm _ _).trans hg2))
    · rcases hmem3 with rfl | rfl <;> exact hne (hg1.symm.trans hg2)
  have hKAP_ge : (Finset.Icc 1 N).sum (fun d ↦ (K_d d).card) ≤ K_AP.card := by
    rw [← card_biUnion (fun d₁ hd₁ d₂ hd₂ hne ↦ hKd_disj d₁ hd₁ d₂ hd₂ hne)]
    exact card_le_card (biUnion_subset.mpr fun d _ ↦ filter_subset _ _)
  -- D_wide: çift-yönlü geniş AP içeren d'ler
  let D_wide : Finset ℕ := (Finset.Icc 1 N).filter (fun d ↦
    ∃ A ∈ Z_d d, {-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} ⊆ A)
  -- Her d ∈ Icc 1 N için: (Z_d d).card ≤ (K_d d).card + (if d ∈ D_wide then 1 else 0)
  have hZd_le : ∀ d ∈ Finset.Icc 1 N,
      (Z_d d).card ≤ (K_d d).card + (if d ∈ D_wide then 1 else 0) := by
    intro d hd
    have hdpos : 0 < d := (mem_Icc.mp hd).1
    -- Z_d d'den (l, r) çiftlerine enjeksiyon
    have hlr_ex : ∀ A ∈ Z_d d, ∃ p : ℕ × ℕ, 3 ≤ p.1 + p.2 ∧
        A = (Finset.range (p.1 + p.2 + 1)).image (fun k : ℕ ↦ (-(p.1 : ℤ) + (k : ℤ)) * (d : ℤ)) := by
      intro A hA; obtain ⟨l, r, h3, heq⟩ := (mem_filter.mp hA).2; exact ⟨(l, r), h3, heq⟩
    choose fp hfp using hlr_ex
    let gS : Finset ℤ → ℕ × ℕ := fun A ↦ if h : A ∈ Z_d d then fp A h else (0, 0)
    let S_d : Finset (ℕ × ℕ) := (Z_d d).image gS
    have hgS_inj : Set.InjOn gS (Z_d d : Set (Finset ℤ)) := by
      intro A hA B hB heq
      have hA' : A ∈ Z_d d := Finset.mem_coe.mp hA
      have hB' : B ∈ Z_d d := Finset.mem_coe.mp hB
      dsimp only [gS] at heq; rw [dif_pos hA', dif_pos hB'] at heq
      rw [(hfp A hA').2, (hfp B hB').2, heq]
    have hSd_card : S_d.card = (Z_d d).card := card_image_of_injOn hgS_inj
    have hSd3 : ∀ p ∈ S_d, 3 ≤ p.1 + p.2 := by
      intro p hp; obtain ⟨A, hA, rfl⟩ := mem_image.mp hp
      dsimp only [gS]; rw [dif_pos hA]; exact (hfp A hA).1
    -- K_d d'den ilkel çiftlere (u, v) (u < v) geçiş
    let P_d : Finset (ℤ × ℤ) := (K_d d).biUnion (fun P ↦
      (P ×ˢ P).filter (fun q ↦ q.1 < q.2) |>.image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ))))
    have hPd_le : P_d.card ≤ (K_d d).card := by
      have hcard_each : ∀ P ∈ K_d d,
          (((P ×ˢ P).filter (fun q ↦ q.1 < q.2)).image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ)))).card ≤ 1 := by
        intro P hP
        have hP2 : P.card = 2 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hP).1).1).1).2
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP2
        have hfilt_le : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)).card ≤ 1 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)) = {(a, b)} := by
              ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hxy⟩ <;> omega
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hlt⟩
            rw [this, card_singleton]
          · have : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)) = {(b, a)} := by
              ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hxy⟩ <;> omega
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hgt⟩
            rw [this, card_singleton]
        exact le_trans card_image_le hfilt_le
      calc P_d.card ≤ (K_d d).sum (fun P ↦
            (((P ×ˢ P).filter (fun q ↦ q.1 < q.2)).image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ)))).card) :=
            card_biUnion_le
        _ ≤ (K_d d).sum (fun _ ↦ 1) := sum_le_sum hcard_each
        _ = (K_d d).card := by simp
    have hcov : ∀ p ∈ S_d, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P_d := by
      intro p hp u v ⟨huv_lt, hbad_uv, hcop_uv⟩ hlo hhi
      obtain ⟨A, hAZd, rfl⟩ := mem_image.mp hp
      dsimp only [gS] at hlo hhi; rw [dif_pos hAZd] at hlo hhi
      have hAeq := (hfp A hAZd).2
      have hAZAP := (mem_filter.mp hAZd).1
      have hAZ := (mem_filter.mp hAZAP).1
      have hAGZ := (mem_filter.mp hAZ).1
      have hud_mem : u * (d : ℤ) ∈ A := by
        rw [hAeq]
        refine mem_image.mpr ⟨(u + ((fp A hAZd).1 : ℤ)).toNat, mem_range.mpr (by omega), ?_⟩
        have : ((u + ((fp A hAZd).1 : ℤ)).toNat : ℤ) = u + ((fp A hAZd).1 : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        rw [this]; ring
      have hvd_mem : v * (d : ℤ) ∈ A := by
        rw [hAeq]
        refine mem_image.mpr ⟨(v + ((fp A hAZd).1 : ℤ)).toNat, mem_range.mpr (by omega), ?_⟩
        have : ((v + ((fp A hAZd).1 : ℤ)).toNat : ℤ) = v + ((fp A hAZd).1 : ℤ) :=
          Int.toNat_of_nonneg (by omega)
        rw [this]; ring
      have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
      have hbad_d : IsBadPair (u * (d : ℤ)) (v * (d : ℤ)) := by
        rcases hbad_uv with ⟨h1, h2, h3, h4, h5, h6⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
        · rcases mul_eq_zero.mp h with hu | hd0; exact h1 hu; omega
        · rcases mul_eq_zero.mp h with hv | hd0; exact h2 hv; omega
        · have : (u - v) * (d : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with huv | hd0; exact h3 (by linarith); omega
        · have : (v + u) * (d : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with hvu | hd0; exact h4 (by linarith); omega
        · have : (v - 2 * u) * (d : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with hvu | hd0; exact h5 (by linarith); omega
        · have : (u - 2 * v) * (d : ℤ) = 0 := by linarith
          rcases mul_eq_zero.mp this with huv | hd0; exact h6 (by linarith); omega
      have hsubI := (hGZ_sub A hAGZ).1
      have hudI : u * (d : ℤ) ∈ I := by
        rcases mem_insert.mp (hsubI hud_mem) with h0 | hi
        · exact (hbad_d.1 h0).elim
        · exact hi
      have hvdI : v * (d : ℤ) ∈ I := by
        rcases mem_insert.mp (hsubI hvd_mem) with h0 | hi
        · exact (hbad_d.2.1 h0).elim
        · exact hi
      have hPKd : ({u * (d : ℤ), v * (d : ℤ)} : Finset ℤ) ∈ K_d d := by
        simp only [K_d, K_AP, K, mem_filter, mem_powersetCard]
        refine ⟨⟨⟨⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hudI; exact hvdI,
          by rw [card_insert_of_notMem (by simp [hbad_d.2.2.1]), card_singleton]⟩,
          u * d, v * d, rfl, hbad_d, A, hAZ,
          by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hud_mem; exact hvd_mem⟩,
          A, hAZAP, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hud_mem; exact hvd_mem⟩,
          u * d, v * d, rfl, ?_⟩
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right, hcop_uv.gcd_eq_one, one_mul]
      refine mem_biUnion.mpr ⟨{u * (d : ℤ), v * (d : ℤ)}, hPKd, ?_⟩
      refine mem_image.mpr ⟨(u * d, v * d), mem_filter.mpr ⟨mem_product.mpr ⟨by simp, by simp⟩, by nlinarith⟩, ?_⟩
      simp [Int.mul_ediv_cancel _ (by omega : (d : ℤ) ≠ 0)]
    by_cases hwide : d ∈ D_wide
    · rw [if_pos hwide, ← hSd_card]
      exact le_trans (card_interval_family_general S_d P_d hSd3 hcov) (Nat.add_le_add_right hPd_le 1)
    · rw [if_neg hwide, add_zero, ← hSd_card]
      have h1 : ∀ p ∈ S_d, p.1 ≤ 1 ∨ p.2 ≤ 1 := by
        intro p hp; by_contra h2; push Not at h2
        obtain ⟨A, hAZd, rfl⟩ := mem_image.mp hp
        dsimp only [gS] at h2; rw [dif_pos hAZd] at h2
        have hAeq := (hfp A hAZd).2
        apply hwide
        refine mem_filter.mpr ⟨hd, A, hAZd, ?_⟩
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rw [hAeq]
        rcases hx with rfl | rfl | rfl | rfl
        · refine mem_image.mpr ⟨(fp A hAZd).1 - 2, mem_range.mpr (by omega), ?_⟩; push_cast [show 2 ≤ (fp A hAZd).1 by omega]; ring
        · refine mem_image.mpr ⟨(fp A hAZd).1 - 1, mem_range.mpr (by omega), ?_⟩; push_cast [show 1 ≤ (fp A hAZd).1 by omega]; ring
        · refine mem_image.mpr ⟨(fp A hAZd).1 + 1, mem_range.mpr (by omega), ?_⟩; push_cast; ring
        · refine mem_image.mpr ⟨(fp A hAZd).1 + 2, mem_range.mpr (by omega), ?_⟩; push_cast; ring
      exact le_trans (card_interval_family_onesided S_d P_d hSd3 h1 hcov) hPd_le
  -- Adım 3 toplamı: Z_AP.card ≤ K_AP.card + D_wide.card
  have hZAP_le : Z_AP.card ≤ K_AP.card + D_wide.card := by
    have hsum := sum_le_sum hZd_le
    rw [← hZAP_card, sum_add_distrib, sum_boole] at hsum
    have hfilt : (Finset.Icc 1 N).filter (fun d ↦ d ∈ D_wide) = D_wide := by
      ext d; simp only [mem_filter, D_wide]; tauto
    rw [hfilt] at hsum
    simp only [Nat.cast_id] at hsum
    omega
  -- Adım 4: D_wide.card ≤ CZ.card
  have hStep4 : D_wide.card ≤ CZ.card := by
    let pairs : Finset (ℤ × ℕ) :=
      (CZ ×ˢ D_wide).filter (fun q ↦ q.1 ∈ ({-2 * (q.2 : ℤ), -(q.2 : ℤ), (q.2 : ℤ), 2 * (q.2 : ℤ)} : Finset ℤ))
    have hlo : 2 * D_wide.card ≤ pairs.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := pairs) (t := D_wide)
        (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
      rw [hfib]
      have hge2 : ∀ d ∈ D_wide, 2 ≤ (pairs.filter (fun q ↦ q.2 = d)).card := by
        intro d hd
        have hdIcc := (mem_filter.mp hd).1
        have hdpos : 0 < d := (mem_Icc.mp hdIcc).1
        obtain ⟨A, hAZd, hWdA⟩ := (mem_filter.mp hd).2
        have hAZAP := (mem_filter.mp hAZd).1
        have hAZ := (mem_filter.mp hAZAP).1
        have hAGZ := (mem_filter.mp hAZ).1
        obtain ⟨l, r, _, hAeq⟩ := (mem_filter.mp hAZd).2
        have hAdvd : ∀ x ∈ A, (d : ℤ) ∣ x := by
          intro x hx; rw [hAeq] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx
          exact ⟨-(l : ℤ) + (k : ℤ), by ring⟩
        let Wd : Finset ℤ := {-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)}
        have hWd_card : Wd.card = 4 := by
          rw [card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega),
            card_insert_of_notMem (by simp; omega), card_singleton]
        have hR_le2 : ((A ∩ QZ) ∩ Wd).card ≤ 2 :=
          card_inter_Wd_le_two hdpos (hGZ_meet A hAGZ).1
            (fun h ↦ h0_not_QZ (mem_inter.mp h).2) (fun x hx ↦ hAdvd x (mem_inter.mp hx).1)
        have hWd_sub_I : Wd ⊆ I := by
          intro x hx
          rcases mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA hx)) with h0 | hi
          · simp only [Wd, mem_insert, mem_singleton] at hx; omega
          · exact hi
        have hWd_split : (Wd ∩ QZ).card + (Wd ∩ CZ).card = Wd.card := by
          have hdisj : Disjoint (Wd ∩ QZ) (Wd ∩ CZ) := by
            rw [disjoint_left]; intro x h1 h2
            exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          have hunion : (Wd ∩ QZ) ∪ (Wd ∩ CZ) = Wd := by
            ext x; simp only [CZ, mem_union, mem_inter, mem_sdiff]
            constructor
            · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
            · intro hx
              by_cases hq : x ∈ QZ
              · left; exact ⟨hx, hq⟩
              · right; exact ⟨hx, hWd_sub_I hx, hq⟩
          rw [← card_union_of_disjoint hdisj, hunion]
        have hWdQZ_eq : Wd ∩ QZ = (A ∩ QZ) ∩ Wd := by
          ext x; simp only [mem_inter]; constructor
          · rintro ⟨hxW, hxQ⟩; exact ⟨⟨hWdA hxW, hxQ⟩, hxW⟩
          · rintro ⟨⟨_, hxQ⟩, hxW⟩; exact ⟨hxW, hxQ⟩
        have hWdCZ_ge2 : 2 ≤ (Wd ∩ CZ).card := by rw [hWdQZ_eq] at hWd_split; omega
        have hmap : (Wd ∩ CZ).image (fun x ↦ (x, d)) ⊆ pairs.filter (fun q ↦ q.2 = d) := by
          intro q hq; obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
          simp only [pairs, mem_filter, mem_product, mem_inter] at hx ⊢
          exact ⟨⟨⟨hx.2, hd⟩, hx.1⟩, trivial⟩
        calc 2 ≤ (Wd ∩ CZ).card := hWdCZ_ge2
          _ = ((Wd ∩ CZ).image (fun x ↦ (x, d))).card :=
              (card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1)).symm
          _ ≤ (pairs.filter (fun q ↦ q.2 = d)).card := card_le_card hmap
      calc 2 * D_wide.card = D_wide.sum (fun _ ↦ 2) := by simp [mul_comm]
        _ ≤ D_wide.sum (fun d ↦ (pairs.filter (fun q ↦ q.2 = d)).card) := sum_le_sum hge2
    have hhi : pairs.card ≤ 2 * CZ.card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := pairs) (t := CZ)
        (f := Prod.fst) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).1)
      rw [hfib]
      have hle2 : ∀ x ∈ CZ, (pairs.filter (fun q ↦ q.1 = x)).card ≤ 2 := by
        intro x hx
        have hsub : (pairs.filter (fun q ↦ q.1 = x)).image Prod.snd ⊆ {x.natAbs, x.natAbs / 2} := by
          intro d hd; obtain ⟨⟨x', d'⟩, hq, rfl⟩ := mem_image.mp hd
          simp only [pairs, mem_filter, mem_product, mem_insert, mem_singleton] at hq ⊢
          rcases hq with ⟨⟨⟨_, _⟩, hxW⟩, rfl⟩
          rcases hxW with h | h | h | h
          · right
            have h2d : x'.natAbs = 2 * d' := by omega
            omega
          · left; omega
          · left; omega
          · right
            have h2d : x'.natAbs = 2 * d' := by omega
            omega
        have hinj : Set.InjOn Prod.snd ((pairs.filter (fun q ↦ q.1 = x)) : Set (ℤ × ℕ)) := by
          intro q₁ hq₁ q₂ hq₂ h
          have h1 := (mem_filter.mp hq₁).2
          have h2 := (mem_filter.mp hq₂).2
          exact Prod.ext (h1.trans h2.symm) h
        calc (pairs.filter (fun q ↦ q.1 = x)).card
            = ((pairs.filter (fun q ↦ q.1 = x)).image Prod.snd).card := (card_image_of_injOn hinj).symm
          _ ≤ ({x.natAbs, x.natAbs / 2} : Finset ℕ).card := card_le_card hsub
          _ ≤ 2 := card_le_two
      calc CZ.sum (fun x ↦ (pairs.filter (fun q ↦ q.1 = x)).card)
          ≤ CZ.sum (fun _ ↦ 2) := sum_le_sum hle2
        _ = 2 * CZ.card := by simp [mul_comm]
    omega
  -- Adım 5: Hepsini topla
  have hN_choose : N.choose 2 = (N - 1).choose 2 + (N - 1) := by
    have hN1 : (N - 1) + 1 = N := by omega
    conv_lhs => rw [← hN1, Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [Nat.reduceAdd]
    omega
  omega

/-- HEDEF L3'ün sonucu: yıldızsız ailede her öğe en çok C(N,2) üyede bulunur. -/
theorem card_filter_mem_le_choose_two (N z : ℕ) (A : Finset (Finset ℕ))
    (hA : IsArithInterSet N A) (hns : ¬ IsStarred A) :
    (A.filter fun S ↦ z ∈ S).card ≤ N.choose 2 := by
  have hex : ∃ Q ∈ A, z ∉ Q := by
    by_contra hall
    push Not at hall
    exact hns ⟨z, hall⟩
  obtain ⟨Q, hQA, hzQ⟩ := hex
  let G := A.filter (fun S ↦ z ∈ S)
  refine card_le_choose_two_of_avoider N z Q G ?_ ?_ ?_ hzQ ?_
  · refine ⟨subset_trans (filter_subset _ _) hA.1, ?_⟩
    intro S hS T hT hne
    exact hA.2 (mem_filter.mp hS).1 (mem_filter.mp hT).1 hne
  · intro S hS; exact (mem_filter.mp hS).2
  · exact mem_powerset.mp (hA.1 hQA)
  · intro S hS
    have hSA := (mem_filter.mp hS).1
    have hzS := (mem_filter.mp hS).2
    have hne : S ≠ Q := fun h ↦ hzQ (h ▸ hzS)
    exact hA.2 hSA hQA hne

#print axioms Erdos272.card_le_choose_two_of_avoider
#print axioms Erdos272.card_filter_mem_le_choose_two

end Erdos272
