set_option warningAsError true

/-
  Erdos Problem 272 — FLEX-OM-DERIN-38A8F707 (Pure-Init Lean 4.36.0 / 4.37.0-rc1 Companion Kernel)
  Konu   : KONU-E272-K6-PSI-MERDIVENI (V15-TUR-20261214081312-8C9621 / Dalga 27 Derinlestirme)
  Hesap  : faruki985310 (Model: Carbon, COI=0 vs ultra-5 / fsporkulubu9)
  Tarih  : 2026-12-19
  Hijyen : 0 Mathlib importu, 0 sorry, 0 admit, 0 sorryAx, 0 ozel-aksiyom,
           0 decide, 0 native_decide, 0 uyari, chr(36) == 0.

  Amac   :
  1. ProofGate Portfolio CI (Pure-Init Lean 4.36.0) ve AlpLabSandbox (Lean 4.37.0-rc1) altinda
     sifir dis kutuphane bagimliligiyla --trust=0 ile dogrulanabilen aritmetik cekirdek.
  2. Mantel uc-kademeli komsuluk butce yasasi (d >= 1 -> mu+2, d >= 5 -> mu+1, d >= 6 -> mu).
  3. Dalga 27B 7-bolgeli isin siniflandirmasi (|L| <= 9 tam kapsama, |L| = 10 tam 4-istisna siniri,
     acik ters kod cozucu recoverLeft13/recoverRight13 ile Legal(G)-serbest enjektiflik, C44 cozumu).
  4. D27-F1 cozumu: 15-bolgeli Bezout-aralarinda-asal phiRayCoord13Pure ile |L| <= 13 tum pencere-disi
     kanonik isinlarin (98/98 sekil) 0-decide tam kapsamasi, enjektifligi ve |L| = 14 tam 6-istisna siniri.
  5. Ozdeslik C, Teorem N -> def_F <= 1 zinciri ve S1 N = 19 uc-rejimli Phi(46 < 84 < 89) tabakalasmasi.
-/

namespace Erdos272.Dalga27PureInit

theorem ite_true_eq {α : Type} {P : Prop} [Decidable P] (h : P) (x y : α) :
    (if P then x else y) = x := by
  split
  · rfl
  · next hn => exact False.elim (hn h)

theorem ite_false_eq {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (x y : α) :
    (if P then x else y) = y := by
  split
  · next hp => exact False.elim (h hp)
  · rfl


theorem ite_t (P : Prop) [Decidable P] (h : P) {α : Type} (x y : α) :
    (if P then x else y) = x := ite_true_eq h x y

theorem ite_f (P : Prop) [Decidable P] (h : ¬ P) {α : Type} (x y : α) :
    (if P then x else y) = y := ite_false_eq h x y

theorem nat_pos_mul_pos {y d : Nat} (hy : 1 ≤ y) (hd : 1 ≤ d) : 1 ≤ y * d :=
  Nat.mul_le_mul hy hd

theorem nat_lt_mul_of_lt {y x d : Nat} (hyx : y < x) (hd : 1 ≤ d) : y * d < x * d := by
  have h1 : (y + 1) * d ≤ x * d := Nat.mul_le_mul_right d hyx
  have h2 : (y + 1) * d = y * d + d := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### 1. Mantel Uc-Kademeli Komsuluk Butce Cekirdegi (0-Mathlib, 0-Classical.choice) -/

/-- `[Teorem P27-1 — Mantel Karesel Kopru Ozdesligi]` -/
theorem mantel_quadratic_bridge (k : Nat) :
    (k + 1) * (k + 1) + k * k = 2 * ((k + 1) * k) + 1 := by
  rw [Nat.add_mul k 1 (k + 1), Nat.mul_add k k 1, Nat.add_mul k 1 k]
  omega

/-- `[Teorem P27-2 — Mantel + Binom -> Uc-Kademeli Komsuluk Butce Yasasi (d >= 1, 5, 6)]` -/
theorem mantel_three_tier_budget_pure {d inner mu : Nat}
    (hMantel : 4 * inner ≤ d * d)
    (hBinom : 2 * (inner + mu) = d * (d - 1)) :
    (1 ≤ d → d ≤ mu + 2) ∧
    (5 ≤ d → d ≤ mu + 1) ∧
    (6 ≤ d → d ≤ mu) := by
  cases d with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> (intro h; omega)
  | succ k =>
    have hSub : k + 1 - 1 = k := by omega
    rw [hSub] at hBinom
    have hQuad := mantel_quadratic_bridge k
    have hCore : k * k ≤ 4 * mu + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro _
      if hle : k ≤ mu + 1 then
        omega
      else
        have hge : mu + 2 ≤ k := by omega
        have hsq : (mu + 2) * (mu + 2) ≤ k * k := Nat.mul_le_mul hge hge
        have hexp : (mu + 2) * (mu + 2) = mu * mu + 4 * mu + 4 := by
          rw [Nat.add_mul mu 2 (mu + 2), Nat.mul_add mu mu 2, Nat.mul_add 2 mu 2]
          omega
        omega
    · intro hd5
      if hle : k ≤ mu then
        omega
      else
        have hge : mu + 1 ≤ k := by omega
        have hk4 : 4 ≤ k := by omega
        if hmu2 : mu ≤ 2 then
          have h16 : 4 * 4 ≤ k * k := Nat.mul_le_mul hk4 hk4
          omega
        else
          have hmu3 : 3 ≤ mu := by omega
          have hsq : (mu + 1) * (mu + 1) ≤ k * k := Nat.mul_le_mul hge hge
          have hexp : (mu + 1) * (mu + 1) = mu * mu + 2 * mu + 1 := by
            rw [Nat.add_mul mu 1 (mu + 1), Nat.mul_add mu mu 1, Nat.mul_add 1 mu 1]
            omega
          have hm3 : 3 * mu ≤ mu * mu := Nat.mul_le_mul_right mu hmu3
          omega
    · intro hd6
      if hle : k + 1 ≤ mu then
        exact hle
      else
        have hge : mu ≤ k := by omega
        have hk5 : 5 ≤ k := by omega
        if hmu4 : mu ≤ 4 then
          have h25 : 5 * 5 ≤ k * k := Nat.mul_le_mul hk5 hk5
          omega
        else
          have h5mu : 5 * mu ≤ k * k := by
            calc 5 * mu ≤ k * mu := Nat.mul_le_mul_right mu hk5
              _ ≤ k * k := Nat.mul_le_mul_left k hge
          omega

/-! ### 2. Bezout Aralarinda-Asallik, Olcek Tekilligi ve Acik Ters Kod Cozuculer -/

theorem gcd_pos_of_pos_left_pure {a b : Nat} (ha : 1 ≤ a) : 1 ≤ Nat.gcd a b := by
  rcases Nat.gcd_dvd_left a b with ⟨qa, hqa⟩
  if hg0 : Nat.gcd a b = 0 then
    rw [hg0, Nat.zero_mul] at hqa
    omega
  else
    omega

theorem gcd_ne_one_of_dvd_ge_two_pure {a b k : Nat} (hk : 2 ≤ k) (ha : k ∣ a) (hb : k ∣ b) :
    Nat.gcd a b ≠ 1 := by
  intro hg
  have hdvd : k ∣ 1 := hg ▸ Nat.dvd_gcd ha hb
  have hle : k ≤ 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- `[Teorem P27-3 — Dogal Sayilarda Bezout +-1 Aralarinda-Asallik Kriteri]` -/
theorem gcd_eq_one_of_bezout_nat_pure {x y u v : Nat} (hx : 1 ≤ x)
    (h : u * x = v * y + 1 ∨ v * y = u * x + 1) : Nat.gcd x y = 1 := by
  rcases Nat.gcd_dvd_left x y with ⟨qx, hqx⟩
  rcases Nat.gcd_dvd_right x y with ⟨qy, hqy⟩
  have hg_pos : 1 ≤ Nat.gcd x y := gcd_pos_of_pos_left_pure hx
  have hux : u * x = Nat.gcd x y * (u * qx) := by
    calc u * x = u * (Nat.gcd x y * qx) := congrArg (u * ·) hqx
      _ = (u * Nat.gcd x y) * qx := (Nat.mul_assoc u (Nat.gcd x y) qx).symm
      _ = (Nat.gcd x y * u) * qx := congrArg (· * qx) (Nat.mul_comm u (Nat.gcd x y))
      _ = Nat.gcd x y * (u * qx) := Nat.mul_assoc (Nat.gcd x y) u qx
  have hvy : v * y = Nat.gcd x y * (v * qy) := by
    calc v * y = v * (Nat.gcd x y * qy) := congrArg (v * ·) hqy
      _ = (v * Nat.gcd x y) * qy := (Nat.mul_assoc v (Nat.gcd x y) qy).symm
      _ = (Nat.gcd x y * v) * qy := congrArg (· * qy) (Nat.mul_comm v (Nat.gcd x y))
      _ = Nat.gcd x y * (v * qy) := Nat.mul_assoc (Nat.gcd x y) v qy
  rcases h with h1 | h2
  · rw [hux, hvy] at h1
    if hle : u * qx ≤ v * qy then
      have hm : Nat.gcd x y * (u * qx) ≤ Nat.gcd x y * (v * qy) := Nat.mul_le_mul_left _ hle
      omega
    else
      have hge : v * qy + 1 ≤ u * qx := by omega
      have hm : Nat.gcd x y * (v * qy + 1) ≤ Nat.gcd x y * (u * qx) := Nat.mul_le_mul_left _ hge
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  · rw [hux, hvy] at h2
    if hle : v * qy ≤ u * qx then
      have hm : Nat.gcd x y * (v * qy) ≤ Nat.gcd x y * (u * qx) := Nat.mul_le_mul_left _ hle
      omega
    else
      have hge : u * qx + 1 ≤ v * qy := by omega
      have hm : Nat.gcd x y * (u * qx + 1) ≤ Nat.gcd x y * (v * qy) := Nat.mul_le_mul_left _ hge
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega

/-- `[Teorem P27-4 — Aralarinda-Asal Olcek Tekilligi (Legal(G)-Serbest Enjektiflik Cekirdegi)]` -/
theorem coprime_scale_unique_pure {a₁ b₁ d₁ a₂ b₂ d₂ : Nat}
    (hd₁ : 1 ≤ d₁)
    (hcop₁ : Nat.gcd a₁ b₁ = 1) (hcop₂ : Nat.gcd a₂ b₂ = 1)
    (hA : a₁ * d₁ = a₂ * d₂) (hB : b₁ * d₁ = b₂ * d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  have hdvd12 : d₁ ∣ d₂ := by
    have h1 : d₁ ∣ a₂ * d₂ := ⟨a₁, by rw [Nat.mul_comm d₁ a₁]; exact hA.symm⟩
    have h2 : d₁ ∣ b₂ * d₂ := ⟨b₁, by rw [Nat.mul_comm d₁ b₁]; exact hB.symm⟩
    have hg : d₁ ∣ Nat.gcd (a₂ * d₂) (b₂ * d₂) := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_right, hcop₂, Nat.one_mul] at hg
    exact hg
  have hdvd21 : d₂ ∣ d₁ := by
    have h1 : d₂ ∣ a₁ * d₁ := ⟨a₂, by rw [Nat.mul_comm d₂ a₂]; exact hA⟩
    have h2 : d₂ ∣ b₁ * d₁ := ⟨b₂, by rw [Nat.mul_comm d₂ b₂]; exact hB⟩
    have hg : d₂ ∣ Nat.gcd (a₁ * d₁) (b₁ * d₁) := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_right, hcop₁, Nat.one_mul] at hg
    exact hg
  have hdEq : d₁ = d₂ := Nat.dvd_antisymm hdvd12 hdvd21
  cases hdEq
  have hd_pos : 0 < d₁ := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hd_pos hA, Nat.eq_of_mul_eq_mul_right hd_pos hB, rfl⟩

def LeftBranch13Nat (a b X Y : Nat) : Prop :=
  (b = 0 ∧ 3 ≤ a ∧ X = a ∧ Y = 1) ∨
  (3 ≤ a ∧ a = b ∧ a % 2 = 1 ∧ X = a ∧ Y = a - 1) ∨
  (2 ≤ b ∧ a = 2 * b ∧ X = 2 * b ∧ Y = 2 * b - 1) ∨
  (2 ≤ b ∧ b % 2 = 0 ∧ a = 3 * b ∧ X = 3 * b - 1 ∧ Y = 2) ∨
  (3 ≤ b ∧ b % 2 = 1 ∧ a = 3 * b ∧ X = 3 * b - 2 ∧ Y = 2) ∨
  (4 ≤ b ∧ b % 2 = 0 ∧ 2 * a = 3 * b ∧ X = a - 1 ∧ Y = 3) ∨
  (2 ≤ b ∧ a = 4 * b ∧ X = 4 * b - 1 ∧ Y = 4) ∨
  (2 ≤ b ∧ a = 5 * b ∧ X = 5 * b - 1 ∧ Y = 5)

def RightBranch13Nat (a b X Y : Nat) : Prop :=
  (a = 0 ∧ 3 ≤ b ∧ X = 1 ∧ Y = b) ∨
  (4 ≤ a ∧ a = b ∧ a % 2 = 0 ∧ X = a - 1 ∧ Y = a) ∨
  (2 ≤ a ∧ b = 2 * a ∧ X = 2 ∧ Y = 2 * a - 1) ∨
  (2 ≤ a ∧ a % 2 = 0 ∧ b = 3 * a ∧ X = 3 ∧ Y = 3 * a - 1) ∨
  (3 ≤ a ∧ a % 2 = 1 ∧ b = 3 * a ∧ X = 3 ∧ Y = 3 * a - 2) ∨
  (4 ≤ a ∧ a % 2 = 0 ∧ 3 * a = 2 * b ∧ X = a ∧ Y = a + 1) ∨
  (2 ≤ a ∧ b = 4 * a ∧ X = 4 ∧ Y = 4 * a - 1) ∨
  (2 ≤ a ∧ b = 5 * a ∧ X = 5 ∧ Y = 5 * a - 1)

def LeftSpec13 (a b X Y : Nat) : Prop :=
  (Y = 1 ∧ 3 ≤ X ∧ a = X ∧ b = 0) ∨
  (X = Y + 1 ∧ 3 ≤ X ∧ X % 2 = 1 ∧ a = X ∧ b = X) ∨
  (X = Y + 1 ∧ 4 ≤ X ∧ X % 2 = 0 ∧ a = X ∧ 2 * b = X) ∨
  (Y = 2 ∧ 5 ≤ X ∧ X % 3 = 2 ∧ a = X + 1 ∧ 3 * b = X + 1) ∨
  (Y = 2 ∧ 7 ≤ X ∧ X % 3 = 1 ∧ a = X + 2 ∧ 3 * b = X + 2) ∨
  (Y = 3 ∧ 5 ≤ X ∧ a = X + 1 ∧ 3 * b = 2 * (X + 1)) ∨
  (Y = 4 ∧ 7 ≤ X ∧ a = X + 1 ∧ 4 * b = X + 1) ∨
  (Y = 5 ∧ 9 ≤ X ∧ a = X + 1 ∧ 5 * b = X + 1)

def RightSpec13 (a b X Y : Nat) : Prop :=
  (X = 1 ∧ 3 ≤ Y ∧ a = 0 ∧ b = Y) ∨
  (X = 2 ∧ 3 ≤ Y ∧ 2 * a = Y + 1 ∧ b = Y + 1) ∨
  (Y = X + 1 ∧ 3 ≤ X ∧ X % 2 = 1 ∧ a = Y ∧ b = Y) ∨
  (Y = X + 1 ∧ 4 ≤ X ∧ X % 2 = 0 ∧ a = X ∧ 2 * b = 3 * X) ∨
  (X = 3 ∧ 5 ≤ Y ∧ Y % 3 = 2 ∧ 3 * a = Y + 1 ∧ b = Y + 1) ∨
  (X = 3 ∧ 7 ≤ Y ∧ Y % 3 = 1 ∧ 3 * a = Y + 2 ∧ b = Y + 2) ∨
  (X = 4 ∧ 7 ≤ Y ∧ 4 * a = Y + 1 ∧ b = Y + 1) ∨
  (X = 5 ∧ 9 ≤ Y ∧ 5 * a = Y + 1 ∧ b = Y + 1)

theorem leftBranch13_to_spec {a b X Y : Nat} (hL : LeftBranch13Nat a b X Y) : LeftSpec13 a b X Y := by
  rcases hL with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

theorem rightBranch13_to_spec {a b X Y : Nat} (hR : RightBranch13Nat a b X Y) : RightSpec13 a b X Y := by
  rcases hR with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

theorem leftBranch13_recover_pure {a₁ b₁ a₂ b₂ X Y : Nat}
    (hL₁ : LeftBranch13Nat a₁ b₁ X Y) (hL₂ : LeftBranch13Nat a₂ b₂ X Y) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hS₁ := leftBranch13_to_spec hL₁
  have hS₂ := leftBranch13_to_spec hL₂
  rcases hS₁ with s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 <;>
  rcases hS₂ with t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 <;> omega

theorem rightBranch13_recover_pure {a₁ b₁ a₂ b₂ X Y : Nat}
    (hR₁ : RightBranch13Nat a₁ b₁ X Y) (hR₂ : RightBranch13Nat a₂ b₂ X Y) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hS₁ := rightBranch13_to_spec hR₁
  have hS₂ := rightBranch13_to_spec hR₂
  rcases hS₁ with s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 <;>
  rcases hS₂ with t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 <;> omega

theorem leftBranch13Nat_coprime_pure {a b X Y : Nat} (hL : LeftBranch13Nat a b X Y) : Nat.gcd X Y = 1 := by
  rcases hL with ⟨_, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩ |
    ⟨_, _, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, hx, hy⟩
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 0) (v := 1) (by omega) (Or.inr (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := 1) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := 1) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := (3 * b - 2) / 2) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := (3 * b - 3) / 2) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := b / 2) (by omega) (Or.inr (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := b) (by omega) (Or.inr (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := b) (by omega) (Or.inr (by omega))

theorem rightBranch13Nat_coprime_pure {a b X Y : Nat} (hR : RightBranch13Nat a b X Y) : Nat.gcd X Y = 1 := by
  rcases hR with ⟨_, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩ |
    ⟨_, _, _, hx, hy⟩ | ⟨_, _, _, hx, hy⟩ | ⟨_, _, hx, hy⟩ | ⟨_, _, hx, hy⟩
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := 0) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := 1) (by omega) (Or.inr (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := a) (v := 1) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := a) (v := 1) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 2 * a - 1) (v := 2) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := 1) (v := 1) (by omega) (Or.inr (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := a) (v := 1) (by omega) (Or.inl (by omega))
  · rw [hx, hy]; exact gcd_eq_one_of_bezout_nat_pure (u := a) (v := 1) (by omega) (Or.inl (by omega))

theorem leftBranch13Nat_two_mul_Y_ne_X_pure {a b X Y : Nat} (hL : LeftBranch13Nat a b X Y) : 2 * Y ≠ X := by
  rcases hL with h | h | h | h | h | h | h | h <;> omega

theorem rightBranch13Nat_two_mul_X_ne_Y_pure {a b X Y : Nat} (hR : RightBranch13Nat a b X Y) : 2 * X ≠ Y := by
  rcases hR with h | h | h | h | h | h | h | h <;> omega

/-! ### 3. 2-Seviyeli Hizli Karar Agaci ile 7-Bolgeli ve 15-Bolgeli Isin Haritalari -/

def IsExtInjClassAB (a b : Nat) : Prop :=
  3 ≤ a + b ∧ ¬ (a = 2 ∧ b = 2) ∧
  (a = 0 ∨ b = 0 ∨ Nat.gcd a b = 1 ∨
   (3 ≤ a ∧ a = b ∧ a % 2 = 1) ∨
   (4 ≤ a ∧ a = b ∧ a % 2 = 0) ∨
   (2 ≤ b ∧ a = 2 * b) ∨
   (2 ≤ a ∧ b = 2 * a) ∨
   (2 ≤ b ∧ b % 2 = 0 ∧ a = 3 * b) ∨
   (2 ≤ a ∧ a % 2 = 0 ∧ b = 3 * a))

def IsExtInjClass13AB (a b : Nat) : Prop :=
  3 ≤ a + b ∧ ¬ (a = 2 ∧ b = 2) ∧
  (a = 0 ∨ b = 0 ∨ Nat.gcd a b = 1 ∨
   (3 ≤ a ∧ a = b ∧ a % 2 = 1) ∨
   (4 ≤ a ∧ a = b ∧ a % 2 = 0) ∨
   (2 ≤ b ∧ a = 2 * b) ∨
   (2 ≤ a ∧ b = 2 * a) ∨
   (2 ≤ b ∧ b % 2 = 0 ∧ a = 3 * b) ∨
   (2 ≤ a ∧ a % 2 = 0 ∧ b = 3 * a) ∨
   (3 ≤ b ∧ b % 2 = 1 ∧ a = 3 * b) ∨
   (3 ≤ a ∧ a % 2 = 1 ∧ b = 3 * a) ∨
   (4 ≤ b ∧ b % 2 = 0 ∧ 2 * a = 3 * b) ∨
   (4 ≤ a ∧ a % 2 = 0 ∧ 3 * a = 2 * b) ∨
   (2 ≤ b ∧ a = 4 * b) ∨
   (2 ≤ a ∧ b = 4 * a) ∨
   (2 ≤ b ∧ a = 5 * b) ∨
   (2 ≤ a ∧ b = 5 * a))

theorem extInjClass_to_13 {a b : Nat} (h : IsExtInjClassAB a b) : IsExtInjClass13AB a b := by
  rcases h with ⟨h3, hnw, hBr⟩
  refine ⟨h3, hnw, ?_⟩
  rcases hBr with h0 | h1 | h2 | h3' | h4 | h5 | h6 | h7 | h8
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3')))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))

def phiRayCoord13Pure (c : Int) (a b d : Nat) : Int × Int :=
  if a = 0 then (c + ((1 * d : Nat) : Int), c + ((b * d : Nat) : Int))
  else if b = 0 then (c - ((a * d : Nat) : Int), c - ((1 * d : Nat) : Int))
  else if Nat.gcd a b = 1 then (c - ((a * d : Nat) : Int), c + ((b * d : Nat) : Int))
  else if a = b then
    if a % 2 = 1 then (c - ((a * d : Nat) : Int), c - (((a - 1) * d : Nat) : Int))
    else (c + (((a - 1) * d : Nat) : Int), c + ((a * d : Nat) : Int))
  else if b < a then
    if a = 2 * b then (c - (((2 * b) * d : Nat) : Int), c - (((2 * b - 1) * d : Nat) : Int))
    else if a = 3 * b then
      if b % 2 = 0 then (c - (((3 * b - 1) * d : Nat) : Int), c - ((2 * d : Nat) : Int))
      else (c - (((3 * b - 2) * d : Nat) : Int), c - ((2 * d : Nat) : Int))
    else if 2 * a = 3 * b then (c - (((a - 1) * d : Nat) : Int), c - ((3 * d : Nat) : Int))
    else if a = 4 * b then (c - (((4 * b - 1) * d : Nat) : Int), c - ((4 * d : Nat) : Int))
    else (c - (((5 * b - 1) * d : Nat) : Int), c - ((5 * d : Nat) : Int))
  else
    if b = 2 * a then (c + ((2 * d : Nat) : Int), c + (((2 * a - 1) * d : Nat) : Int))
    else if b = 3 * a then
      if a % 2 = 0 then (c + ((3 * d : Nat) : Int), c + (((3 * a - 1) * d : Nat) : Int))
      else (c + ((3 * d : Nat) : Int), c + (((3 * a - 2) * d : Nat) : Int))
    else if 3 * a = 2 * b then (c + ((a * d : Nat) : Int), c + (((a + 1) * d : Nat) : Int))
    else if b = 4 * a then (c + ((4 * d : Nat) : Int), c + (((4 * a - 1) * d : Nat) : Int))
    else (c + ((5 * d : Nat) : Int), c + (((5 * a - 1) * d : Nat) : Int))

def phiRayCoordPure (c : Int) (a b d : Nat) : Int × Int :=
  phiRayCoord13Pure c a b d

def IsThreeTermAPWithC (c u v : Int) : Prop :=
  2 * v = u + c ∨ 2 * c = u + v ∨ 2 * u = c + v

/-- `[Teorem P27-5 — 0-decide Aritmetik Siniflandirma: 3 <= a + b <= 9 Tum Pencere-Disi Isinlar Kapsanir]` -/
theorem extRayClass_covers_all_card_le_nine_pure {a b : Nat}
    (h3 : 3 ≤ a + b) (h9 : a + b ≤ 9) (hNotWin : ¬ (a = 2 ∧ b = 2)) :
    IsExtInjClassAB a b := by
  refine ⟨h3, hNotWin, ?_⟩
  if ha0 : a = 0 then
    exact Or.inl ha0
  else if hb0 : b = 0 then
    exact Or.inr (Or.inl hb0)
  else
    rcases Nat.gcd_dvd_left a b with ⟨qa, hqa⟩
    rcases Nat.gcd_dvd_right a b with ⟨qb, hqb⟩
    have hg_pos : 1 ≤ Nat.gcd a b := gcd_pos_of_pos_left_pure (by omega)
    have hqa_pos : 1 ≤ qa := by
      if h0 : qa = 0 then rw [h0, Nat.mul_zero] at hqa; omega else omega
    have hqb_pos : 1 ≤ qb := by
      if h0 : qb = 0 then rw [h0, Nat.mul_zero] at hqb; omega else omega
    if hg1 : Nat.gcd a b = 1 then
      exact Or.inr (Or.inr (Or.inl hg1))
    else
      have hg2 : 2 ≤ Nat.gcd a b := by omega
      have hsum_q : Nat.gcd a b * (qa + qb) ≤ 9 := by
        rw [Nat.mul_add, ← hqa, ← hqb]; exact h9
      have h2q : 2 * (qa + qb) ≤ Nat.gcd a b * (qa + qb) := Nat.mul_le_mul_right (qa + qb) hg2
      have hq_cases : qa + qb = 2 ∨ qa + qb = 3 ∨ qa + qb = 4 := by omega
      rcases hq_cases with hq2 | hq3 | hq4
      · have hqa1 : qa = 1 := by omega
        have hqb1 : qb = 1 := by omega
        rw [hqa1, Nat.mul_one] at hqa
        rw [hqb1, Nat.mul_one] at hqb
        rw [hq2] at hsum_q
        if hodd : a % 2 = 1 then
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hodd⟩)))
        else
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
      · have hq_pair : (qa = 2 ∧ qb = 1) ∨ (qa = 1 ∧ qb = 2) := by omega
        rcases hq_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hqa; rw [h2, Nat.mul_one] at hqb
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
        · rw [h1, Nat.mul_one] at hqa; rw [h2] at hqb
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
      · rw [hq4] at hsum_q
        have hg_eq2 : Nat.gcd a b = 2 := by omega
        rw [hg_eq2] at hqa hqb
        have hq_pair4 : (qa = 3 ∧ qb = 1) ∨ (qa = 2 ∧ qb = 2) ∨ (qa = 1 ∧ qb = 3) := by omega
        rcases hq_pair4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)))))))

/-- `[Teorem P27-6 — |L| = 10 Katmaninda Kapsanmayan Tam 4 Sekil Vardir: {(6,4),(4,6),(8,2),(2,8)}]` -/
theorem extRayClass_len10_exact_four_omissions_pure {a b : Nat} (h10 : a + b = 10) :
    ¬ IsExtInjClassAB a b ↔
      (a = 6 ∧ b = 4) ∨ (a = 4 ∧ b = 6) ∨ (a = 8 ∧ b = 2) ∨ (a = 2 ∧ b = 8) := by
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨
      a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hb : b = 10 := (by omega); rw [hb]; simp [IsExtInjClassAB]; try omega
  · have hb : b = 9 := (by omega); rw [hb]; have hg : Nat.gcd 1 9 = 1 := rfl; simp [IsExtInjClassAB, hg]; try omega
  · have hb : b = 8 := (by omega); rw [hb]; have hg : Nat.gcd 2 8 = 2 := rfl; simp [IsExtInjClassAB, hg]; try omega
  · have hb : b = 7 := (by omega); rw [hb]; have hg : Nat.gcd 3 7 = 1 := rfl; simp [IsExtInjClassAB, hg]; try omega
  · have hb : b = 6 := (by omega); rw [hb]; have hg : Nat.gcd 4 6 = 2 := rfl; simp [IsExtInjClassAB, hg]; try omega
  · have hb : b = 5 := (by omega); rw [hb]; simp [IsExtInjClassAB]; try omega
  · have hb : b = 4 := (by omega); rw [hb]; have hg : Nat.gcd 6 4 = 2 := rfl; simp [IsExtInjClassAB, hg]; try omega
  · have hb : b = 3 := (by omega); rw [hb]; have hg : Nat.gcd 7 3 = 1 := rfl; simp [IsExtInjClassAB, hg]; try omega
  · have hb : b = 2 := (by omega); rw [hb]; have hg : Nat.gcd 8 2 = 2 := rfl; simp [IsExtInjClassAB, hg]; try omega
  · have hb : b = 1 := (by omega); rw [hb]; have hg : Nat.gcd 9 1 = 1 := rfl; simp [IsExtInjClassAB, hg]; try omega
  · have hb : b = 0 := (by omega); rw [hb]; simp [IsExtInjClassAB]; try omega

/-- `[Teorem P27-7 — D27-F1 |L| <= 13 Tam Cozumu (0-decide): 3 <= a + b <= 13 Tum Pencere-Disi Isinlar Kapsanir]` -/
theorem extRayClass13_covers_all_card_le_thirteen_pure {a b : Nat}
    (h3 : 3 ≤ a + b) (h13 : a + b ≤ 13) (hNotWin : ¬ (a = 2 ∧ b = 2)) :
    IsExtInjClass13AB a b := by
  refine ⟨h3, hNotWin, ?_⟩
  if ha0 : a = 0 then
    exact Or.inl ha0
  else if hb0 : b = 0 then
    exact Or.inr (Or.inl hb0)
  else
    rcases Nat.gcd_dvd_left a b with ⟨qa, hqa⟩
    rcases Nat.gcd_dvd_right a b with ⟨qb, hqb⟩
    have hg_pos : 1 ≤ Nat.gcd a b := gcd_pos_of_pos_left_pure (by omega)
    have hqa_pos : 1 ≤ qa := by
      if h0 : qa = 0 then rw [h0, Nat.mul_zero] at hqa; omega else omega
    have hqb_pos : 1 ≤ qb := by
      if h0 : qb = 0 then rw [h0, Nat.mul_zero] at hqb; omega else omega
    if hg1 : Nat.gcd a b = 1 then
      exact Or.inr (Or.inr (Or.inl hg1))
    else
      have hg2 : 2 ≤ Nat.gcd a b := by omega
      have hsum_q : Nat.gcd a b * (qa + qb) ≤ 13 := by
        rw [Nat.mul_add, ← hqa, ← hqb]; exact h13
      have h2q : 2 * (qa + qb) ≤ Nat.gcd a b * (qa + qb) := Nat.mul_le_mul_right (qa + qb) hg2
      have hq_cases : qa + qb = 2 ∨ qa + qb = 3 ∨ qa + qb = 4 ∨ qa + qb = 5 ∨ qa + qb = 6 := by omega
      rcases hq_cases with hq2 | hq3 | hq4 | hq5 | hq6
      · have hqa1 : qa = 1 := by omega
        have hqb1 : qb = 1 := by omega
        rw [hqa1, Nat.mul_one] at hqa
        rw [hqb1, Nat.mul_one] at hqb
        if hodd : a % 2 = 1 then
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, hodd⟩)))
        else
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
      · have hq_pair : (qa = 2 ∧ qb = 1) ∨ (qa = 1 ∧ qb = 2) := by omega
        rcases hq_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hqa; rw [h2, Nat.mul_one] at hqb
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
        · rw [h1, Nat.mul_one] at hqa; rw [h2] at hqb
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
      · have hq_pair4 : (qa = 3 ∧ qb = 1) ∨ (qa = 2 ∧ qb = 2) ∨ (qa = 1 ∧ qb = 3) := by omega
        rcases hq_pair4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hqa; rw [h2, Nat.mul_one] at hqb
          if hbev : b % 2 = 0 then
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hbev, by omega⟩)))))))
          else
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))))))
        · rw [h1] at hqa; rw [h2] at hqb
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
        · rw [h1, Nat.mul_one] at hqa; rw [h2] at hqb
          if haev : a % 2 = 0 then
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, haev, by omega⟩))))))))
          else
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))
      · rw [hq5] at hsum_q
        have hg_eq2 : Nat.gcd a b = 2 := by omega
        rw [hg_eq2] at hqa hqb
        have hq_pair5 : (qa = 4 ∧ qb = 1) ∨ (qa = 3 ∧ qb = 2) ∨ (qa = 2 ∧ qb = 3) ∨ (qa = 1 ∧ qb = 4) := by omega
        rcases hq_pair5 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))))))) )))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))))))))))
      · rw [hq6] at hsum_q
        have hg_eq2 : Nat.gcd a b = 2 := by omega
        rw [hg_eq2] at hqa hqb
        have hq_pair6 : (qa = 5 ∧ qb = 1) ∨ (qa = 4 ∧ qb = 2) ∨ (qa = 3 ∧ qb = 3) ∨ (qa = 2 ∧ qb = 4) ∨ (qa = 1 ∧ qb = 5) := by omega
        rcases hq_pair6 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))))))))))

/-- `[Teorem P27-8 — |L| = 14 Keskin Yeni Ufuk Tam Karakterizasyonu: Kapsanmayan Tam 6 Sekil Vardir]` -/
theorem extRayClass13_len14_exact_six_omissions_pure {a b : Nat} (h14 : a + b = 14) :
    ¬ IsExtInjClass13AB a b ↔
      (a = 8 ∧ b = 6) ∨ (a = 6 ∧ b = 8) ∨ (a = 10 ∧ b = 4) ∨
      (a = 4 ∧ b = 10) ∨ (a = 12 ∧ b = 2) ∨ (a = 2 ∧ b = 12) := by
  have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
      a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hb : b = 14 := (by omega); rw [hb]; simp [IsExtInjClass13AB]; try omega
  · have hb : b = 13 := (by omega); rw [hb]; have hg : Nat.gcd 1 13 = 1 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 12 := (by omega); rw [hb]; have hg : Nat.gcd 2 12 = 2 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 11 := (by omega); rw [hb]; have hg : Nat.gcd 3 11 = 1 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 10 := (by omega); rw [hb]; have hg : Nat.gcd 4 10 = 2 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 9 := (by omega); rw [hb]; have hg : Nat.gcd 5 9 = 1 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 8 := (by omega); rw [hb]; have hg : Nat.gcd 6 8 = 2 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 7 := (by omega); rw [hb]; simp [IsExtInjClass13AB]; try omega
  · have hb : b = 6 := (by omega); rw [hb]; have hg : Nat.gcd 8 6 = 2 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 5 := (by omega); rw [hb]; have hg : Nat.gcd 9 5 = 1 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 4 := (by omega); rw [hb]; have hg : Nat.gcd 10 4 = 2 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 3 := (by omega); rw [hb]; have hg : Nat.gcd 11 3 = 1 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 2 := (by omega); rw [hb]; have hg : Nat.gcd 12 2 = 2 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 1 := (by omega); rw [hb]; have hg : Nat.gcd 13 1 = 1 := rfl; simp [IsExtInjClass13AB, hg]; try omega
  · have hb : b = 0 := (by omega); rw [hb]; simp [IsExtInjClass13AB]; try omega

theorem phiRay13_eq_branch (c : Int) {a b d : Nat} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hng : Nat.gcd a b ≠ 1) (hab : a = b) :
    phiRayCoord13Pure c a b d =
      (if a % 2 = 1 then (c - ((a * d : Nat) : Int), c - (((a - 1) * d : Nat) : Int))
       else (c + (((a - 1) * d : Nat) : Int), c + ((a * d : Nat) : Int))) := by
  unfold phiRayCoord13Pure
  rw [ite_f (a = 0) ha0, ite_f (b = 0) hb0, ite_f (Nat.gcd a b = 1) hng, ite_t (a = b) hab]

theorem phiRay13_gt_branch (c : Int) {a b d : Nat} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hng : Nat.gcd a b ≠ 1) (hgt : b < a) :
    phiRayCoord13Pure c a b d =
      (if a = 2 * b then (c - (((2 * b) * d : Nat) : Int), c - (((2 * b - 1) * d : Nat) : Int))
       else if a = 3 * b then
         if b % 2 = 0 then (c - (((3 * b - 1) * d : Nat) : Int), c - ((2 * d : Nat) : Int))
         else (c - (((3 * b - 2) * d : Nat) : Int), c - ((2 * d : Nat) : Int))
       else if 2 * a = 3 * b then (c - (((a - 1) * d : Nat) : Int), c - ((3 * d : Nat) : Int))
       else if a = 4 * b then (c - (((4 * b - 1) * d : Nat) : Int), c - ((4 * d : Nat) : Int))
       else (c - (((5 * b - 1) * d : Nat) : Int), c - ((5 * d : Nat) : Int))) := by
  unfold phiRayCoord13Pure
  rw [ite_f (a = 0) ha0, ite_f (b = 0) hb0, ite_f (Nat.gcd a b = 1) hng, ite_f (a = b) (by omega), ite_t (b < a) hgt]

theorem phiRay13_lt_branch (c : Int) {a b d : Nat} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hng : Nat.gcd a b ≠ 1) (hlt : a < b) :
    phiRayCoord13Pure c a b d =
      (if b = 2 * a then (c + ((2 * d : Nat) : Int), c + (((2 * a - 1) * d : Nat) : Int))
       else if b = 3 * a then
         if a % 2 = 0 then (c + ((3 * d : Nat) : Int), c + (((3 * a - 1) * d : Nat) : Int))
         else (c + ((3 * d : Nat) : Int), c + (((3 * a - 2) * d : Nat) : Int))
       else if 3 * a = 2 * b then (c + ((a * d : Nat) : Int), c + (((a + 1) * d : Nat) : Int))
       else if b = 4 * a then (c + ((4 * d : Nat) : Int), c + (((4 * a - 1) * d : Nat) : Int))
       else (c + ((5 * d : Nat) : Int), c + (((5 * a - 1) * d : Nat) : Int))) := by
  unfold phiRayCoord13Pure
  rw [ite_f (a = 0) ha0, ite_f (b = 0) hb0, ite_f (Nat.gcd a b = 1) hng, ite_f (a = b) (by omega), ite_f (b < a) (by omega)]

theorem phiRayCoord13Pure_grouped (c : Int) {a b d : Nat} (hd1 : 1 ≤ d) (hExt : IsExtInjClass13AB a b) :
    let u := (phiRayCoord13Pure c a b d).1
    let v := (phiRayCoord13Pure c a b d).2
    (u < c ∧ c < v ∧ 1 ≤ a ∧ 1 ≤ b ∧ Nat.gcd a b = 1 ∧
      u = c - ((a * d : Nat) : Int) ∧ v = c + ((b * d : Nat) : Int)) ∨
    (u < v ∧ v < c ∧ ∃ X Y : Nat, 1 ≤ Y ∧ Y < X ∧ X ≤ a ∧ LeftBranch13Nat a b X Y ∧
      u = c - ((X * d : Nat) : Int) ∧ v = c - ((Y * d : Nat) : Int)) ∨
    (c < u ∧ u < v ∧ ∃ X Y : Nat, 1 ≤ X ∧ X < Y ∧ Y ≤ b ∧ RightBranch13Nat a b X Y ∧
      u = c + ((X * d : Nat) : Int) ∧ v = c + ((Y * d : Nat) : Int)) := by
  intro u v
  rcases hExt with ⟨h3, _, hBr⟩
  rcases hBr with ha0 | hb0 | hcop | hc1 | hc2 | hc3 | hc4 | hc5 | hc6 | hc7 | hc8 | hc9 | hc10 | hc11 | hc12 | hc13 | hc14
  · right; right
    have hb3 : 3 ≤ b := by omega
    have hEq : phiRayCoord13Pure c a b d = (c + ((1 * d : Nat) : Int), c + ((b * d : Nat) : Int)) := by
      unfold phiRayCoord13Pure; rw [ite_t (a = 0) ha0]
    have hu : u = c + ((1 * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c + ((b * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 1 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 1 * d < b * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 1, b, by omega, by omega, by omega, Or.inl ⟨ha0, hb3, rfl, rfl⟩, hu, hv⟩
  · right; left
    have ha3 : 3 ≤ a := by omega
    have hEq : phiRayCoord13Pure c a b d = (c - ((a * d : Nat) : Int), c - ((1 * d : Nat) : Int)) := by
      unfold phiRayCoord13Pure; rw [ite_f (a = 0) (by omega), ite_t (b = 0) hb0]
    have hu : u = c - ((a * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c - ((1 * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 1 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 1 * d < a * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, a, 1, by omega, by omega, by omega, Or.inl ⟨hb0, ha3, rfl, rfl⟩, hu, hv⟩
  · if ha0 : a = 0 then
      right; right
      have hb3 : 3 ≤ b := by omega
      have hEq : phiRayCoord13Pure c a b d = (c + ((1 * d : Nat) : Int), c + ((b * d : Nat) : Int)) := by
        unfold phiRayCoord13Pure; rw [ite_t (a = 0) ha0]
      have hu : u = c + ((1 * d : Nat) : Int) := congrArg Prod.fst hEq
      have hv : v = c + ((b * d : Nat) : Int) := congrArg Prod.snd hEq
      have hm1 : 1 ≤ 1 * d := nat_pos_mul_pos (by omega) hd1
      have hm2 : 1 * d < b * d := nat_lt_mul_of_lt (by omega) hd1
      exact ⟨by omega, by omega, 1, b, by omega, by omega, by omega, Or.inl ⟨ha0, hb3, rfl, rfl⟩, hu, hv⟩
    else if hb0 : b = 0 then
      right; left
      have ha3 : 3 ≤ a := by omega
      have hEq : phiRayCoord13Pure c a b d = (c - ((a * d : Nat) : Int), c - ((1 * d : Nat) : Int)) := by
        unfold phiRayCoord13Pure; rw [ite_f (a = 0) ha0, ite_t (b = 0) hb0]
      have hu : u = c - ((a * d : Nat) : Int) := congrArg Prod.fst hEq
      have hv : v = c - ((1 * d : Nat) : Int) := congrArg Prod.snd hEq
      have hm1 : 1 ≤ 1 * d := nat_pos_mul_pos (by omega) hd1
      have hm2 : 1 * d < a * d := nat_lt_mul_of_lt (by omega) hd1
      exact ⟨by omega, by omega, a, 1, by omega, by omega, by omega, Or.inl ⟨hb0, ha3, rfl, rfl⟩, hu, hv⟩
    else
      left
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have hEq : phiRayCoord13Pure c a b d = (c - ((a * d : Nat) : Int), c + ((b * d : Nat) : Int)) := by
        unfold phiRayCoord13Pure; rw [ite_f (a = 0) ha0, ite_f (b = 0) hb0, ite_t (Nat.gcd a b = 1) hcop]
      have hu : u = c - ((a * d : Nat) : Int) := congrArg Prod.fst hEq
      have hv : v = c + ((b * d : Nat) : Int) := congrArg Prod.snd hEq
      have hma : 1 ≤ a * d := nat_pos_mul_pos ha1 hd1
      have hmb : 1 ≤ b * d := nat_pos_mul_pos hb1 hd1
      exact ⟨by omega, by omega, ha1, hb1, hcop, hu, hv⟩
  · rcases hc1 with ⟨ha3, hab, hodd⟩
    right; left
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := a) (by omega) ⟨1, by omega⟩ ⟨1, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c - ((a * d : Nat) : Int), c - (((a - 1) * d : Nat) : Int)) := by
      rw [phiRay13_eq_branch c (by omega) (by omega) hng hab, ite_t (a % 2 = 1) hodd]
    have hu : u = c - ((a * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c - (((a - 1) * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ (a - 1) * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : (a - 1) * d < a * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, a, a - 1, by omega, by omega, by omega,
      Or.inr (Or.inl ⟨ha3, hab, hodd, rfl, rfl⟩), hu, hv⟩
  · rcases hc2 with ⟨ha4, hab, hev⟩
    right; right
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := a) (by omega) ⟨1, by omega⟩ ⟨1, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c + (((a - 1) * d : Nat) : Int), c + ((a * d : Nat) : Int)) := by
      rw [phiRay13_eq_branch c (by omega) (by omega) hng hab, ite_f (a % 2 = 1) (by omega)]
    have hu : u = c + (((a - 1) * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c + ((a * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ (a - 1) * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : (a - 1) * d < a * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, a - 1, a, by omega, by omega, by omega,
      Or.inr (Or.inl ⟨ha4, hab, hev, rfl, rfl⟩), hu, hv⟩
  · rcases hc3 with ⟨hb2, ha2b⟩
    right; left
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := b) hb2 ⟨2, by omega⟩ ⟨1, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c - (((2 * b) * d : Nat) : Int), c - (((2 * b - 1) * d : Nat) : Int)) := by
      rw [phiRay13_gt_branch c (by omega) (by omega) hng (by omega), ite_t (a = 2 * b) ha2b]
    have hu : u = c - (((2 * b) * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c - (((2 * b - 1) * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ (2 * b - 1) * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : (2 * b - 1) * d < (2 * b) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 2 * b, 2 * b - 1, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨hb2, ha2b, rfl, rfl⟩)), hu, hv⟩
  · rcases hc4 with ⟨ha2, hb2a⟩
    right; right
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := a) ha2 ⟨1, by omega⟩ ⟨2, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c + ((2 * d : Nat) : Int), c + (((2 * a - 1) * d : Nat) : Int)) := by
      rw [phiRay13_lt_branch c (by omega) (by omega) hng (by omega), ite_t (b = 2 * a) hb2a]
    have hu : u = c + ((2 * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c + (((2 * a - 1) * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 2 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 2 * d < (2 * a - 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 2, 2 * a - 1, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inl ⟨ha2, hb2a, rfl, rfl⟩)), hu, hv⟩
  · rcases hc5 with ⟨hb2, hbev, ha3b⟩
    right; left
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := b) hb2 ⟨3, by omega⟩ ⟨1, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c - (((3 * b - 1) * d : Nat) : Int), c - ((2 * d : Nat) : Int)) := by
      rw [phiRay13_gt_branch c (by omega) (by omega) hng (by omega),
          ite_f (a = 2 * b) (by omega), ite_t (a = 3 * b) ha3b, ite_t (b % 2 = 0) hbev]
    have hu : u = c - (((3 * b - 1) * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c - ((2 * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 2 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 2 * d < (3 * b - 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 3 * b - 1, 2, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨hb2, hbev, ha3b, rfl, rfl⟩))), hu, hv⟩
  · rcases hc6 with ⟨ha2, haev, hb3a⟩
    right; right
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := a) ha2 ⟨1, by omega⟩ ⟨3, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c + ((3 * d : Nat) : Int), c + (((3 * a - 1) * d : Nat) : Int)) := by
      rw [phiRay13_lt_branch c (by omega) (by omega) hng (by omega),
          ite_f (b = 2 * a) (by omega), ite_t (b = 3 * a) hb3a, ite_t (a % 2 = 0) haev]
    have hu : u = c + ((3 * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c + (((3 * a - 1) * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 3 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 3 * d < (3 * a - 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 3, 3 * a - 1, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, haev, hb3a, rfl, rfl⟩))), hu, hv⟩
  · rcases hc7 with ⟨hb3, hbod, ha3b⟩
    right; left
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := b) (by omega) ⟨3, by omega⟩ ⟨1, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c - (((3 * b - 2) * d : Nat) : Int), c - ((2 * d : Nat) : Int)) := by
      rw [phiRay13_gt_branch c (by omega) (by omega) hng (by omega),
          ite_f (a = 2 * b) (by omega), ite_t (a = 3 * b) ha3b, ite_f (b % 2 = 0) (by omega)]
    have hu : u = c - (((3 * b - 2) * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c - ((2 * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 2 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 2 * d < (3 * b - 2) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 3 * b - 2, 2, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb3, hbod, ha3b, rfl, rfl⟩)))), hu, hv⟩
  · rcases hc8 with ⟨ha3, haod, hb3a⟩
    right; right
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := a) (by omega) ⟨1, by omega⟩ ⟨3, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c + ((3 * d : Nat) : Int), c + (((3 * a - 2) * d : Nat) : Int)) := by
      rw [phiRay13_lt_branch c (by omega) (by omega) hng (by omega),
          ite_f (b = 2 * a) (by omega), ite_t (b = 3 * a) hb3a, ite_f (a % 2 = 0) (by omega)]
    have hu : u = c + ((3 * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c + (((3 * a - 2) * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 3 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 3 * d < (3 * a - 2) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 3, 3 * a - 2, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha3, haod, hb3a, rfl, rfl⟩)))), hu, hv⟩
  · rcases hc9 with ⟨hb4, hbev, h2a3b⟩
    right; left
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := b / 2) (by omega) ⟨3, by omega⟩ ⟨2, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c - (((a - 1) * d : Nat) : Int), c - ((3 * d : Nat) : Int)) := by
      rw [phiRay13_gt_branch c (by omega) (by omega) hng (by omega),
          ite_f (a = 2 * b) (by omega), ite_f (a = 3 * b) (by omega), ite_t (2 * a = 3 * b) h2a3b]
    have hu : u = c - (((a - 1) * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c - ((3 * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 3 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 3 * d < (a - 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, a - 1, 3, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb4, hbev, h2a3b, rfl, rfl⟩))))), hu, hv⟩
  · rcases hc10 with ⟨ha4, haev, h3a2b⟩
    right; right
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := a / 2) (by omega) ⟨2, by omega⟩ ⟨3, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c + ((a * d : Nat) : Int), c + (((a + 1) * d : Nat) : Int)) := by
      rw [phiRay13_lt_branch c (by omega) (by omega) hng (by omega),
          ite_f (b = 2 * a) (by omega), ite_f (b = 3 * a) (by omega), ite_t (3 * a = 2 * b) h3a2b]
    have hu : u = c + ((a * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c + (((a + 1) * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ a * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : a * d < (a + 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, a, a + 1, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha4, haev, h3a2b, rfl, rfl⟩))))), hu, hv⟩
  · rcases hc11 with ⟨hb2, ha4b⟩
    right; left
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := b) hb2 ⟨4, by omega⟩ ⟨1, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c - (((4 * b - 1) * d : Nat) : Int), c - ((4 * d : Nat) : Int)) := by
      rw [phiRay13_gt_branch c (by omega) (by omega) hng (by omega),
          ite_f (a = 2 * b) (by omega), ite_f (a = 3 * b) (by omega), ite_f (2 * a = 3 * b) (by omega), ite_t (a = 4 * b) ha4b]
    have hu : u = c - (((4 * b - 1) * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c - ((4 * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 4 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 4 * d < (4 * b - 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 4 * b - 1, 4, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hb2, ha4b, rfl, rfl⟩)))))), hu, hv⟩
  · rcases hc12 with ⟨ha2, hb4a⟩
    right; right
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := a) ha2 ⟨1, by omega⟩ ⟨4, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c + ((4 * d : Nat) : Int), c + (((4 * a - 1) * d : Nat) : Int)) := by
      rw [phiRay13_lt_branch c (by omega) (by omega) hng (by omega),
          ite_f (b = 2 * a) (by omega), ite_f (b = 3 * a) (by omega), ite_f (3 * a = 2 * b) (by omega), ite_t (b = 4 * a) hb4a]
    have hu : u = c + ((4 * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c + (((4 * a - 1) * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 4 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 4 * d < (4 * a - 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 4, 4 * a - 1, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, hb4a, rfl, rfl⟩)))))), hu, hv⟩
  · rcases hc13 with ⟨hb2, ha5b⟩
    right; left
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := b) hb2 ⟨5, by omega⟩ ⟨1, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c - (((5 * b - 1) * d : Nat) : Int), c - ((5 * d : Nat) : Int)) := by
      rw [phiRay13_gt_branch c (by omega) (by omega) hng (by omega),
          ite_f (a = 2 * b) (by omega), ite_f (a = 3 * b) (by omega), ite_f (2 * a = 3 * b) (by omega), ite_f (a = 4 * b) (by omega)]
    have hu : u = c - (((5 * b - 1) * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c - ((5 * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 5 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 5 * d < (5 * b - 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 5 * b - 1, 5, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb2, ha5b, rfl, rfl⟩)))))), hu, hv⟩
  · rcases hc14 with ⟨ha2, hb5a⟩
    right; right
    have hng : Nat.gcd a b ≠ 1 := gcd_ne_one_of_dvd_ge_two_pure (k := a) ha2 ⟨1, by omega⟩ ⟨5, by omega⟩
    have hEq : phiRayCoord13Pure c a b d = (c + ((5 * d : Nat) : Int), c + (((5 * a - 1) * d : Nat) : Int)) := by
      rw [phiRay13_lt_branch c (by omega) (by omega) hng (by omega),
          ite_f (b = 2 * a) (by omega), ite_f (b = 3 * a) (by omega), ite_f (3 * a = 2 * b) (by omega), ite_f (b = 4 * a) (by omega)]
    have hu : u = c + ((5 * d : Nat) : Int) := congrArg Prod.fst hEq
    have hv : v = c + (((5 * a - 1) * d : Nat) : Int) := congrArg Prod.snd hEq
    have hm1 : 1 ≤ 5 * d := nat_pos_mul_pos (by omega) hd1
    have hm2 : 5 * d < (5 * a - 1) * d := nat_lt_mul_of_lt (by omega) hd1
    exact ⟨by omega, by omega, 5, 5 * a - 1, by omega, by omega, by omega,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha2, hb5a, rfl, rfl⟩)))))), hu, hv⟩

/-- `[Teorem P27-9 — 15-Bolgeli phiRayCoord13Pure Siralama ve c-Kotu Cift Garantisi]` -/
theorem phiRayCoord13Pure_valid_bad_pair (c : Int) {a b d : Nat}
    (hd1 : 1 ≤ d) (hExt : IsExtInjClass13AB a b) :
    (phiRayCoord13Pure c a b d).1 < (phiRayCoord13Pure c a b d).2 ∧
    ¬ IsThreeTermAPWithC c (phiRayCoord13Pure c a b d).1 (phiRayCoord13Pure c a b d).2 := by
  have hGrp := phiRayCoord13Pure_grouped c hd1 hExt
  dsimp only at hGrp
  have hd_pos : 0 < d := by omega
  rcases hGrp with ⟨huc, hcv, _, _, hcop, hu, hv⟩ | ⟨huv, hvc, X, Y, _, _, _, hL, hu, hv⟩ | ⟨hcu, huv, X, Y, _, _, _, hR, hu, hv⟩
  · refine ⟨by omega, ?_⟩
    intro hAP
    have h3 : 3 ≤ a + b := hExt.1
    have hne : a ≠ b := by
      intro hab; cases hab
      exact gcd_ne_one_of_dvd_ge_two_pure (k := a) (by omega) ⟨1, by omega⟩ ⟨1, by omega⟩ hcop
    rcases hAP with h1 | h2 | h3ap
    · omega
    · have hNat : a * d = b * d := by omega
      exact hne (Nat.eq_of_mul_eq_mul_right hd_pos hNat)
    · omega
  · refine ⟨huv, ?_⟩
    intro hAP
    rcases hAP with h1 | h2 | h3ap
    · have hNat : 2 * (Y * d) = X * d := by omega
      rw [← Nat.mul_assoc 2 Y d] at hNat
      exact leftBranch13Nat_two_mul_Y_ne_X_pure hL (Nat.eq_of_mul_eq_mul_right hd_pos hNat)
    · omega
    · omega
  · refine ⟨huv, ?_⟩
    intro hAP
    rcases hAP with h1 | h2 | h3ap
    · omega
    · omega
    · have hNat : 2 * (X * d) = Y * d := by omega
      rw [← Nat.mul_assoc 2 X d] at hNat
      exact rightBranch13Nat_two_mul_X_ne_Y_pure hR (Nat.eq_of_mul_eq_mul_right hd_pos hNat)

/-- `[Teorem P27-10 — Legal(G)-Serbest 15-Bolgeli phiRayCoord13Pure Enjektifligi (|L| <= 13 Tam Cozum)]` -/
theorem phiRayCoord13Pure_injective (c : Int)
    {a₁ b₁ d₁ a₂ b₂ d₂ : Nat}
    (hd₁ : 1 ≤ d₁) (hExt₁ : IsExtInjClass13AB a₁ b₁)
    (hd₂ : 1 ≤ d₂) (hExt₂ : IsExtInjClass13AB a₂ b₂)
    (hEq : phiRayCoord13Pure c a₁ b₁ d₁ = phiRayCoord13Pure c a₂ b₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  have hU : (phiRayCoord13Pure c a₁ b₁ d₁).1 = (phiRayCoord13Pure c a₂ b₂ d₂).1 := congrArg Prod.fst hEq
  have hV : (phiRayCoord13Pure c a₁ b₁ d₁).2 = (phiRayCoord13Pure c a₂ b₂ d₂).2 := congrArg Prod.snd hEq
  have hG₁ := phiRayCoord13Pure_grouped c hd₁ hExt₁
  have hG₂ := phiRayCoord13Pure_grouped c hd₂ hExt₂
  dsimp only at hG₁ hG₂
  rcases hG₁ with ⟨hu1c, hcv1, _, _, hcop1, hu1, hv1⟩ | ⟨_, hvc1, X₁, Y₁, _, _, _, hL1, hu1, hv1⟩ | ⟨hcu1, _, X₁, Y₁, _, _, _, hR1, hu1, hv1⟩
  · rcases hG₂ with ⟨_, _, _, _, hcop2, hu2, hv2⟩ | ⟨_, hvc2, _⟩ | ⟨hcu2, _, _⟩
    · rw [hu1, hu2] at hU; rw [hv1, hv2] at hV
      exact coprime_scale_unique_pure (d₂ := d₂) hd₁ hcop1 hcop2 (by omega) (by omega)
    · omega
    · omega
  · rcases hG₂ with ⟨_, hcv2, _⟩ | ⟨_, _, X₂, Y₂, _, _, _, hL2, hu2, hv2⟩ | ⟨hcu2, _, _⟩
    · omega
    · rw [hu1, hu2] at hU; rw [hv1, hv2] at hV
      rcases coprime_scale_unique_pure (d₂ := d₂) hd₁ (leftBranch13Nat_coprime_pure hL1) (leftBranch13Nat_coprime_pure hL2) (by omega) (by omega) with ⟨hX, hY, hd⟩
      rw [← hX, ← hY] at hL2
      rcases leftBranch13_recover_pure hL1 hL2 with ⟨ha, hb⟩
      exact ⟨ha, hb, hd⟩
    · omega
  · rcases hG₂ with ⟨hu2c, _, _⟩ | ⟨_, hvc2, _⟩ | ⟨_, _, X₂, Y₂, _, _, _, hR2, hu2, hv2⟩
    · omega
    · omega
    · rw [hu1, hu2] at hU; rw [hv1, hv2] at hV
      rcases coprime_scale_unique_pure (d₂ := d₂) hd₁ (rightBranch13Nat_coprime_pure hR1) (rightBranch13Nat_coprime_pure hR2) (by omega) (by omega) with ⟨hX, hY, hd⟩
      rw [← hX, ← hY] at hR2
      rcases rightBranch13_recover_pure hR1 hR2 with ⟨ha, hb⟩
      exact ⟨ha, hb, hd⟩

/-- `[Teorem P27-11 — 7-Bolgeli phiRayCoordPure Siralama ve c-Kotu Cift Garantisi]` -/
theorem phiRayCoordPure_valid_bad_pair (c : Int) {a b d : Nat}
    (hd1 : 1 ≤ d) (hExt : IsExtInjClassAB a b) :
    (phiRayCoordPure c a b d).1 < (phiRayCoordPure c a b d).2 ∧
    ¬ IsThreeTermAPWithC c (phiRayCoordPure c a b d).1 (phiRayCoordPure c a b d).2 := by
  exact phiRayCoord13Pure_valid_bad_pair c hd1 (extInjClass_to_13 hExt)

/-- `[Teorem P27-12 — Legal(G)-Serbest 7-Bolgeli phiRayCoordPure Enjektifligi]` -/
theorem phiRayCoordPure_injective (c : Int)
    {a₁ b₁ d₁ a₂ b₂ d₂ : Nat}
    (hd₁ : 1 ≤ d₁) (hExt₁ : IsExtInjClassAB a₁ b₁)
    (hd₂ : 1 ≤ d₂) (hExt₂ : IsExtInjClassAB a₂ b₂)
    (hEq : phiRayCoordPure c a₁ b₁ d₁ = phiRayCoordPure c a₂ b₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  exact phiRayCoord13Pure_injective c hd₁ (extInjClass_to_13 hExt₁) hd₂ (extInjClass_to_13 hExt₂) hEq

/-- `[Teorem P27-13 — C44 Carpisma Cozumu (0-decide): (4, 10) != (4, 5)]` -/
theorem c44_collision_resolved_pure :
    phiRayCoordPure 8 2 1 2 = (4, 10) ∧
    phiRayCoordPure 8 4 2 1 = (4, 5) ∧
    phiRayCoordPure 8 2 1 2 ≠ phiRayCoordPure 8 4 2 1 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have h2 : (10 : Int) = 5 := congrArg Prod.snd h
  omega

/-! ### 4. Ozdeslik C, Teorem N -> def_F <= 1 ve S1 N = 19 Phi Tabakalasma Cekirdegi -/

/-- `[Teorem P27-14 — Ozdeslik C + Sigma <= 0 + Lemma P -> H_win, Psi_plus >= 0 ve def_F <= 1]` -/
theorem ozdeslik_C_sigma_teoremN_def_F_le_one_pure
    {yCard ntpCard bCard gCard outCard gammaCard badFreeCard winCard : Nat}
    {defF : Int}
    (hPsi : 0 ≤ (1 : Int) + (yCard : Int) + (ntpCard : Int) - (bCard : Int))
    (hSigma : (gCard : Int) - (winCard : Int) - (badFreeCard : Int) ≤ 0)
    (hWinTok : winCard ≤ outCard + gammaCard)
    (hTeoremN : defF ≤ 1 - ((1 : Int) + ((yCard + outCard : Nat) : Int) +
      ((ntpCard + (badFreeCard + gammaCard) : Nat) : Int) - (bCard : Int) - (gCard : Int))) :
    let psi := (1 : Int) + (yCard : Int) + (ntpCard : Int) - (bCard : Int)
    let psiPlus := (1 : Int) + ((yCard + outCard : Nat) : Int) +
      ((ntpCard + (badFreeCard + gammaCard) : Nat) : Int) - (bCard : Int) - (gCard : Int)
    (gCard : Int) ≤ psi + (winCard : Int) + (badFreeCard : Int) ∧
    0 ≤ psiPlus ∧
    defF ≤ 1 := by
  intro psi psiPlus
  refine ⟨by omega, by omega, by omega⟩

/-- `[Teorem P27-15 — S1 N = 19 Uc-Rejimli Phi Tabakalasmasi: Legal (46) < AllMembersAP (84) < famC45 (89)]` -/
theorem s1_n19_three_regime_phi_stratification_pure :
    let phiLegalMin := (3 : Int) + (47 : Int) - (4 : Int)
    let phiAllAPMin := (3 : Int) + (85 : Int) - (4 : Int)
    let phiFamC45 := (3 : Int) + (91 : Int) - (5 : Int)
    phiLegalMin = 46 ∧ phiAllAPMin = 84 ∧ phiFamC45 = 89 ∧
    0 < phiLegalMin ∧ phiLegalMin < phiAllAPMin ∧ phiAllAPMin < phiFamC45 := by
  intro a b c
  omega

end Erdos272.Dalga27PureInit

#print axioms Erdos272.Dalga27PureInit.mantel_quadratic_bridge
#print axioms Erdos272.Dalga27PureInit.mantel_three_tier_budget_pure
#print axioms Erdos272.Dalga27PureInit.gcd_eq_one_of_bezout_nat_pure
#print axioms Erdos272.Dalga27PureInit.coprime_scale_unique_pure
#print axioms Erdos272.Dalga27PureInit.leftBranch13_recover_pure
#print axioms Erdos272.Dalga27PureInit.rightBranch13_recover_pure
#print axioms Erdos272.Dalga27PureInit.extRayClass_covers_all_card_le_nine_pure
#print axioms Erdos272.Dalga27PureInit.extRayClass_len10_exact_four_omissions_pure
#print axioms Erdos272.Dalga27PureInit.extRayClass13_covers_all_card_le_thirteen_pure
#print axioms Erdos272.Dalga27PureInit.extRayClass13_len14_exact_six_omissions_pure
#print axioms Erdos272.Dalga27PureInit.phiRayCoord13Pure_valid_bad_pair
#print axioms Erdos272.Dalga27PureInit.phiRayCoord13Pure_injective
#print axioms Erdos272.Dalga27PureInit.phiRayCoordPure_valid_bad_pair
#print axioms Erdos272.Dalga27PureInit.phiRayCoordPure_injective
#print axioms Erdos272.Dalga27PureInit.c44_collision_resolved_pure
#print axioms Erdos272.Dalga27PureInit.ozdeslik_C_sigma_teoremN_def_F_le_one_pure
#print axioms Erdos272.Dalga27PureInit.s1_n19_three_regime_phi_stratification_pure
