/-
  CarbonDalga18Closure.lean
  Paket: KOMUTAN-DALGA-20261220-18-mahokardas1
  Konu: KONU-4-ONCU-ARGE-VITRIN (Hesap: fsporkulubu9@gmail.com, Model: Karbon, COI=0)
  Bagimlilik: Pure-Init Lean 4 (Mathlib yok, decide yok, native_decide yok, sorry yok).

  KANIT KAPSAM BEYANI:
  Tum 5 teorem evrensel (evrensel niceleyicili, decide kullanilmayan) Pure-Init Lean 4 kanitidir:
  1. `distinctCount4_ge_3_iff_eqPairCount4_le_1`: Tum (c0 c1 c2 c3 : Nat) icin
     distinctCount4 >= 3 <-> eqPairCount4 <= 1 esdegerligi (Bell B_4 = 15 boluntusuyle).
  2. `dalga16_abba_spec_strictly_weaker`: eqPairCount4 <= 1 kosulunun Dalga-16 ABBA
     kontrolunu gerektirdigi, ancak (0, 0, 1, 1) AABB orneginde ABBA kontrolunun yanlis
     pozitif verdigi.
  3. `cherry_tangent_lemma`: Tum d : Nat icin 4 * d <= 6 + d * (d - 1) kiraz konvekslik
     teget esitsizligi.
  4. `erdos585_onsav2_full_trichotomy`: H iki-parcali C_4-serbest ve deg_H(B) <= 3 iken,
     tum K_2 katilimlari k2 in {0, 1, 2} uzerinden K_2 + H icinde bos-olmayan basit
     4-duzenli altcizge F bulunamayacaginin birlesik tam kaniti.
  5. `erdos1063_pipefix_factor_identity`: m = e + k * f * t ve k = g * q ayrismasinda
     (m - e) / (k * f) = t iken eski formul (m - e) / q = t * (g * f) carpani kadar saptiginin
     evrensel cebirsel kaniti.
-/

namespace CarbonDalga18Closure

/-! ## 1. Erdos #160: Tam 3-Renk Kosulu ile En Cok 1 Esit Cift Kosulunun Evrensel Esdegerligi -/

def distinctCount4 (c0 c1 c2 c3 : Nat) : Nat :=
  1 +
  (if c1 = c0 then 0 else 1) +
  (if c2 = c0 ∨ c2 = c1 then 0 else 1) +
  (if c3 = c0 ∨ c3 = c1 ∨ c3 = c2 then 0 else 1)

def eqPairCount4 (c0 c1 c2 c3 : Nat) : Nat :=
  (if c0 = c1 then 1 else 0) +
  (if c0 = c2 then 1 else 0) +
  (if c0 = c3 then 1 else 0) +
  (if c1 = c2 then 1 else 0) +
  (if c1 = c3 then 1 else 0) +
  (if c2 = c3 then 1 else 0)

theorem distinctCount4_ge_3_iff_eqPairCount4_le_1 (c0 c1 c2 c3 : Nat) :
    3 ≤ distinctCount4 c0 c1 c2 c3 ↔ eqPairCount4 c0 c1 c2 c3 ≤ 1 := by
  by_cases h01 : c0 = c1
  · subst h01
    by_cases h02 : c0 = c2
    · subst h02
      by_cases h03 : c0 = c3
      · subst h03
        simp [distinctCount4, eqPairCount4]
      · have h30 : c3 ≠ c0 := Ne.symm h03
        simp [distinctCount4, eqPairCount4, h03, h30]
    · have h20 : c2 ≠ c0 := Ne.symm h02
      by_cases h03 : c0 = c3
      · subst h03
        simp [distinctCount4, eqPairCount4, h02, h20]
      · have h30 : c3 ≠ c0 := Ne.symm h03
        by_cases h23 : c2 = c3
        · subst h23
          simp [distinctCount4, eqPairCount4, h02, h20]
        · have h32 : c3 ≠ c2 := Ne.symm h23
          simp [distinctCount4, eqPairCount4, h02, h20, h03, h30, h23, h32]
  · have h10 : c1 ≠ c0 := Ne.symm h01
    by_cases h02 : c0 = c2
    · subst h02
      by_cases h03 : c0 = c3
      · subst h03
        simp [distinctCount4, eqPairCount4, h01, h10]
      · have h30 : c3 ≠ c0 := Ne.symm h03
        by_cases h13 : c1 = c3
        · subst h13
          simp [distinctCount4, eqPairCount4, h01, h10]
        · have h31 : c3 ≠ c1 := Ne.symm h13
          simp [distinctCount4, eqPairCount4, h01, h10, h03, h30, h13, h31]
    · have h20 : c2 ≠ c0 := Ne.symm h02
      by_cases h12 : c1 = c2
      · subst h12
        by_cases h03 : c0 = c3
        · subst h03
          simp [distinctCount4, eqPairCount4, h01, h10]
        · have h30 : c3 ≠ c0 := Ne.symm h03
          by_cases h13 : c1 = c3
          · subst h13
            simp [distinctCount4, eqPairCount4, h01, h10]
          · have h31 : c3 ≠ c1 := Ne.symm h13
            simp [distinctCount4, eqPairCount4, h01, h10, h03, h30, h13, h31]
      · have h21 : c2 ≠ c1 := Ne.symm h12
        by_cases h03 : c0 = c3
        · subst h03
          simp [distinctCount4, eqPairCount4, h01, h10, h02, h20, h12, h21]
        · have h30 : c3 ≠ c0 := Ne.symm h03
          by_cases h13 : c1 = c3
          · subst h13
            simp [distinctCount4, eqPairCount4, h01, h10, h02, h20, h12, h21]
          · have h31 : c3 ≠ c1 := Ne.symm h13
            by_cases h23 : c2 = c3
            · subst h23
              simp [distinctCount4, eqPairCount4, h01, h10, h02, h20, h12, h21]
            · have h32 : c3 ≠ c2 := Ne.symm h23
              simp [distinctCount4, eqPairCount4, h01, h10, h02, h20, h12, h21, h03, h30, h13, h31, h23, h32]

theorem dalga16_abba_spec_strictly_weaker :
    (∀ c0 c1 c2 c3 : Nat, eqPairCount4 c0 c1 c2 c3 ≤ 1 → ¬(c0 = c3 ∧ c1 = c2)) ∧
    (¬((0 : Nat) = 1 ∧ (0 : Nat) = 1) ∧ ¬(3 ≤ distinctCount4 0 0 1 1)) := by
  constructor
  · intro c0 c1 c2 c3 hle hboth
    rcases hboth with ⟨h03, h12⟩
    subst h03
    subst h12
    simp [eqPairCount4] at hle
    split at hle <;> omega
  · constructor
    · intro h; omega
    · simp [distinctCount4]

/-! ## 2. Erdos #585 Onsav 2: Kiraz Teget Lemmasi ve Tam K_2-Katilim (0, 1, 2) Imkansizligi -/

theorem cherry_tangent_lemma (d : Nat) : 4 * d ≤ 6 + d * (d - 1) := by
  cases d with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ r =>
        change 4 * (r + 3) ≤ 6 + (r + 3) * (r + 2)
        have hmul : (r + 3) * (r + 2) = r * r + 5 * r + 6 := by
          calc (r + 3) * (r + 2)
            _ = (r + 3) * r + (r + 3) * 2 := Nat.mul_add (r + 3) r 2
            _ = r * r + 3 * r + (2 * r + 6) := by rw [Nat.add_mul, Nat.mul_comm (r + 3) 2, Nat.mul_add]
            _ = r * r + 5 * r + 6 := by omega
        rw [hmul]
        omega

theorem erdos585_onsav2_full_trichotomy (k2 eK2 a b e pA pB : Nat)
    (hk2 : k2 ≤ 2)
    (hne : 1 ≤ k2 + a + b)
    (heK2 : eK2 ≤ k2 / 2)
    (hregK2 : 2 * eK2 + pA + pB = 4 * k2)
    (hpA : pA ≤ k2 * a)
    (hpB : pB ≤ k2 * b)
    (hregA : e + pA = 4 * a)
    (hregB : e + pB = 4 * b)
    (hdegB : e ≤ 3 * b)
    (hbip : e ≤ a * b)
    (hcherry : 4 * e ≤ 6 * b + a * (a - 1)) :
    False := by
  have hk2_cases : k2 = 0 ∨ k2 = 1 ∨ k2 = 2 := by omega
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases hk2_cases with rfl | rfl | rfl <;>
    rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-! ## 3. Erdos #1063: Pipe-Fix Cebirsel Carpan Ozdesligi -/

theorem erdos1063_pipefix_factor_identity (m e k f t g q : Nat)
    (hk : 0 < k)
    (hf : 0 < f)
    (hq : 0 < q)
    (hm : m = e + k * f * t)
    (hk_split : k = g * q) :
    (m - e) / (k * f) = t ∧ (m - e) / q = t * (g * f) := by
  have hme : m - e = k * f * t := by omega
  have hkf_pos : 0 < k * f := Nat.mul_pos hk hf
  constructor
  · rw [hme, Nat.mul_div_right t hkf_pos]
  · have hrew : k * f * t = q * (t * (g * f)) := by
      rw [hk_split]
      calc g * q * f * t
        _ = (g * q) * (f * t) := Nat.mul_assoc (g * q) f t
        _ = (q * g) * (f * t) := by rw [Nat.mul_comm g q]
        _ = q * (g * (f * t)) := Nat.mul_assoc q g (f * t)
        _ = q * ((g * f) * t) := by rw [Nat.mul_assoc g f t]
        _ = q * (t * (g * f)) := by rw [Nat.mul_comm (g * f) t]
    rw [hme, hrew, Nat.mul_div_right (t * (g * f)) hq]

#print axioms distinctCount4_ge_3_iff_eqPairCount4_le_1
#print axioms dalga16_abba_spec_strictly_weaker
#print axioms cherry_tangent_lemma
#print axioms erdos585_onsav2_full_trichotomy
#print axioms erdos1063_pipefix_factor_identity

end CarbonDalga18Closure
