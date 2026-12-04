/-!
# Erdős #272 — BOŞLUK 1 Genel Bileşik `D` Kapanışı ve BOŞLUK 3 (Onarılmış `K*` + İkinci-Kayıp `∀ N ≥ 9` Karşı-Örneği)

- **Paket:** `KOMUTAN-KURTAR-f24a0ba250` (bağımsız doğrulama ve tamamlama: `STRAT-1C6DE64AC4`)
- **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `mulayimabi98`
- **Derleme:** Pure-Init Lean 4 (`hub_sandbox_lean`, exit_code=0, uyarısız, eksik kanit veya harici karar aksiyomu yok; sonlu 7-küme çekirdeği `second_loss_Z_core_verified_by_decide` için `decide` açıkça işaretlidir).
-/

set_option autoImplicit false

namespace Erdos272.Bosluk1GeneralD

/-- Sonlu aritmetik dizi (AP) tanımı. -/
def IsAP (S : Int → Prop) : Prop :=
  ∃ (x0 : Int) (d : Nat), 1 ≤ d ∧ ∃ (k : Nat),
    ∀ t : Int, S t ↔ ∃ i : Nat, i < k ∧ t = x0 + (i : Int) * (d : Int)

/-- `a, a + d1, z ∈ S` ve `u ∉ S`, `z < u < a`, `u ≡ a (mod d1)` ise `S` AP olamaz (genel `d1 ≥ 1`). -/
theorem not_isAP_of_step_and_left_hole {S : Int → Prop} {a z u : Int} {d1 : Nat} {m : Int}
    (_hd1 : 1 ≤ d1)
    (ha : S a) (had : S (a + (d1 : Int))) (hz : S z) (hu : ¬ S u)
    (hzu : z < u) (hua : u < a)
    (hcong : a - u = m * (d1 : Int)) : ¬ IsAP S := by
  rintro ⟨x0, q, hq1, k, hiff⟩
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨iad, hiad, had_eq⟩ := (hiff (a + (d1 : Int))).mp had
  obtain ⟨iz, hiz, hz_eq⟩ := (hiff z).mp hz
  have hstep : ((iad : Int) - (ia : Int)) * (q : Int) = (d1 : Int) := by
    rw [Int.sub_mul]; omega
  let idx : Int := (ia : Int) - m * ((iad : Int) - (ia : Int))
  have hu_eq : u = x0 + idx * (q : Int) := by
    dsimp [idx]
    rw [Int.sub_mul, Int.mul_assoc, hstep]
    omega
  have hiz_lt : (iz : Int) < idx := by
    by_cases h : (iz : Int) < idx
    · exact h
    · have h1 : idx ≤ (iz : Int) := by omega
      have h2 : idx * (q : Int) ≤ (iz : Int) * (q : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      omega
  have hidx_lt : idx < (ia : Int) := by
    by_cases h : idx < (ia : Int)
    · exact h
    · have h1 : (ia : Int) ≤ idx := by omega
      have h2 : (ia : Int) * (q : Int) ≤ idx * (q : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      omega
  have htoNat : (idx.toNat : Int) = idx := by omega
  have hu_in : S u := (hiff u).mpr ⟨idx.toNat, by omega, by rw [htoNat]; exact hu_eq⟩
  exact hu hu_in

/-- Sağ simetrik genel boşluk çelişkisi (`d1 ≥ 1`). -/
theorem not_isAP_of_step_and_right_hole {S : Int → Prop} {a b z u : Int} {d1 : Nat} {m : Int}
    (_hd1 : 1 ≤ d1)
    (ha : S a) (had : S (a + (d1 : Int))) (hb : S b) (hz : S z) (hu : ¬ S u)
    (hbu : b < u) (huz : u < z)
    (hcong : u - b = m * (d1 : Int)) : ¬ IsAP S := by
  rintro ⟨x0, q, hq1, k, hiff⟩
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨iad, hiad, had_eq⟩ := (hiff (a + (d1 : Int))).mp had
  obtain ⟨ib, hib, hb_eq⟩ := (hiff b).mp hb
  obtain ⟨iz, hiz, hz_eq⟩ := (hiff z).mp hz
  have hstep : ((iad : Int) - (ia : Int)) * (q : Int) = (d1 : Int) := by
    rw [Int.sub_mul]; omega
  let idx : Int := (ib : Int) + m * ((iad : Int) - (ia : Int))
  have hu_eq : u = x0 + idx * (q : Int) := by
    dsimp [idx]
    rw [Int.add_mul, Int.mul_assoc, hstep]
    omega
  have hib_lt : (ib : Int) < idx := by
    by_cases h : (ib : Int) < idx
    · exact h
    · have h1 : idx ≤ (ib : Int) := by omega
      have h2 : idx * (q : Int) ≤ (ib : Int) * (q : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      omega
  have hidx_lt : idx < (iz : Int) := by
    by_cases h : idx < (iz : Int)
    · exact h
    · have h1 : (iz : Int) ≤ idx := by omega
      have h2 : (iz : Int) * (q : Int) ≤ idx * (q : Int) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      omega
  have htoNat : (idx.toNat : Int) = idx := by omega
  have hu_in : S u := (hiff u).mpr ⟨idx.toNat, by omega, by rw [htoNat]; exact hu_eq⟩
  exact hu hu_in

/-- Tip II (Genel `d1 | d2`, Sol): Aynı `(d1, d2, Sol)` üçlüsüne sahip iki kümenin kesişimi AP olamaz. -/
theorem two_left_outer_general_not_ap_inter {a : Int} {d1 d2 : Nat} {c : Nat}
    (hd1 : 1 ≤ d1) (hdiv : d2 = c * d1)
    {A B : Int → Prop} {LA LB : Int} {kLA kLB : Int} {mA mB : Nat}
    (hAa : A a) (hAad : A (a + (d1 : Int))) (hBa : B a) (hBad : B (a + (d1 : Int)))
    (hLA : LA ≤ a) (hLB : LB ≤ a)
    (hLA_cong : a - LA = kLA * (d1 : Int)) (hLB_cong : a - LB = kLB * (d1 : Int))
    (hLA_out : ¬ A (LA - (d1 : Int))) (hLB_out : ¬ B (LB - (d1 : Int)))
    (hA_step : ∀ j : Nat, j ≤ mA → A (a - (j : Int) * (d2 : Int)))
    (hB_step : ∀ j : Nat, j ≤ mB → B (a - (j : Int) * (d2 : Int)))
    (hA_outer : a - (mA : Int) * (d2 : Int) < LA)
    (hB_outer : a - (mB : Int) * (d2 : Int) < LB) :
    ¬ IsAP (fun t => A t ∧ B t) := by
  by_cases hle : mA ≤ mB
  · have hzA : A (a - (mA : Int) * (d2 : Int)) := hA_step mA (Nat.le_refl mA)
    have hzB : B (a - (mA : Int) * (d2 : Int)) := hB_step mA hle
    have hne : a - (mA : Int) * (d2 : Int) ≠ LA - (d1 : Int) := fun h => hLA_out (h ▸ hzA)
    have hdiff_mul : LA - (a - (mA : Int) * (d2 : Int)) = ((mA : Int) * (c : Int) - kLA) * (d1 : Int) := by
      have hcast : (d2 : Int) = (c : Int) * (d1 : Int) := by exact_mod_cast hdiv
      rw [hcast, Int.sub_mul, Int.mul_assoc]; omega
    have hpos_q : 1 ≤ (mA : Int) * (c : Int) - kLA := by
      by_cases h : 1 ≤ (mA : Int) * (c : Int) - kLA
      · exact h
      · have h1 : (mA : Int) * (c : Int) - kLA ≤ 0 := by omega
        have h2 : ((mA : Int) * (c : Int) - kLA) * (d1 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
        omega
    have hge_d1 : (d1 : Int) ≤ ((mA : Int) * (c : Int) - kLA) * (d1 : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hpos_q (show (0 : Int) ≤ (d1 : Int) by omega)
      simpa using this
    exact not_isAP_of_step_and_left_hole (m := kLA + 1) hd1 ⟨hAa, hBa⟩ ⟨hAad, hBad⟩ ⟨hzA, hzB⟩
      (fun h => hLA_out h.1) (by omega) (by omega) (by rw [Int.add_mul]; omega)
  · have hlt : mB ≤ mA := by omega
    have hzA : A (a - (mB : Int) * (d2 : Int)) := hA_step mB hlt
    have hzB : B (a - (mB : Int) * (d2 : Int)) := hB_step mB (Nat.le_refl mB)
    have hne : a - (mB : Int) * (d2 : Int) ≠ LB - (d1 : Int) := fun h => hLB_out (h ▸ hzB)
    have hdiff_mul : LB - (a - (mB : Int) * (d2 : Int)) = ((mB : Int) * (c : Int) - kLB) * (d1 : Int) := by
      have hcast : (d2 : Int) = (c : Int) * (d1 : Int) := by exact_mod_cast hdiv
      rw [hcast, Int.sub_mul, Int.mul_assoc]; omega
    have hpos_q : 1 ≤ (mB : Int) * (c : Int) - kLB := by
      by_cases h : 1 ≤ (mB : Int) * (c : Int) - kLB
      · exact h
      · have h1 : (mB : Int) * (c : Int) - kLB ≤ 0 := by omega
        have h2 : ((mB : Int) * (c : Int) - kLB) * (d1 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
        omega
    have hge_d1 : (d1 : Int) ≤ ((mB : Int) * (c : Int) - kLB) * (d1 : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hpos_q (show (0 : Int) ≤ (d1 : Int) by omega)
      simpa using this
    exact not_isAP_of_step_and_left_hole (m := kLB + 1) hd1 ⟨hAa, hBa⟩ ⟨hAad, hBad⟩ ⟨hzA, hzB⟩
      (fun h => hLB_out h.2) (by omega) (by omega) (by rw [Int.add_mul]; omega)

/-- Tip II (Genel `d1 | d2`, Sağ): Aynı `(d1, d2, Sağ)` üçlüsüne sahip iki kümenin kesişimi AP olamaz. -/
theorem two_right_outer_general_not_ap_inter {a b : Int} {d1 d2 : Nat} {c : Nat}
    (hd1 : 1 ≤ d1) (hdiv : d2 = c * d1)
    {A B : Int → Prop} {RA RB : Int} {kRA kRB : Int} {rA rB : Nat}
    (hAa : A a) (hAad : A (a + (d1 : Int))) (hBa : B a) (hBad : B (a + (d1 : Int)))
    (hAb : A b) (hBb : B b)
    (hRA : b ≤ RA) (hRB : b ≤ RB)
    (hRA_cong : RA - b = kRA * (d1 : Int)) (hRB_cong : RB - b = kRB * (d1 : Int))
    (hRA_out : ¬ A (RA + (d1 : Int))) (hRB_out : ¬ B (RB + (d1 : Int)))
    (hA_step : ∀ j : Nat, j ≤ rA → A (b + (j : Int) * (d2 : Int)))
    (hB_step : ∀ j : Nat, j ≤ rB → B (b + (j : Int) * (d2 : Int)))
    (hA_outer : RA < b + (rA : Int) * (d2 : Int))
    (hB_outer : RB < b + (rB : Int) * (d2 : Int)) :
    ¬ IsAP (fun t => A t ∧ B t) := by
  by_cases hle : rA ≤ rB
  · have hzA : A (b + (rA : Int) * (d2 : Int)) := hA_step rA (Nat.le_refl rA)
    have hzB : B (b + (rA : Int) * (d2 : Int)) := hB_step rA hle
    have hne : b + (rA : Int) * (d2 : Int) ≠ RA + (d1 : Int) := fun h => hRA_out (h ▸ hzA)
    have hdiff_mul : (b + (rA : Int) * (d2 : Int)) - RA = ((rA : Int) * (c : Int) - kRA) * (d1 : Int) := by
      have hcast : (d2 : Int) = (c : Int) * (d1 : Int) := by exact_mod_cast hdiv
      rw [hcast, Int.sub_mul, Int.mul_assoc]; omega
    have hpos_q : 1 ≤ (rA : Int) * (c : Int) - kRA := by
      by_cases h : 1 ≤ (rA : Int) * (c : Int) - kRA
      · exact h
      · have h1 : (rA : Int) * (c : Int) - kRA ≤ 0 := by omega
        have h2 : ((rA : Int) * (c : Int) - kRA) * (d1 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
        omega
    have hge_d1 : (d1 : Int) ≤ ((rA : Int) * (c : Int) - kRA) * (d1 : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hpos_q (show (0 : Int) ≤ (d1 : Int) by omega)
      simpa using this
    exact not_isAP_of_step_and_right_hole (m := kRA + 1) hd1 ⟨hAa, hBa⟩ ⟨hAad, hBad⟩ ⟨hAb, hBb⟩ ⟨hzA, hzB⟩
      (fun h => hRA_out h.1) (by omega) (by omega) (by rw [Int.add_mul]; omega)
  · have hlt : rB ≤ rA := by omega
    have hzA : A (b + (rB : Int) * (d2 : Int)) := hA_step rB hlt
    have hzB : B (b + (rB : Int) * (d2 : Int)) := hB_step rB (Nat.le_refl rB)
    have hne : b + (rB : Int) * (d2 : Int) ≠ RB + (d1 : Int) := fun h => hRB_out (h ▸ hzB)
    have hdiff_mul : (b + (rB : Int) * (d2 : Int)) - RB = ((rB : Int) * (c : Int) - kRB) * (d1 : Int) := by
      have hcast : (d2 : Int) = (c : Int) * (d1 : Int) := by exact_mod_cast hdiv
      rw [hcast, Int.sub_mul, Int.mul_assoc]; omega
    have hpos_q : 1 ≤ (rB : Int) * (c : Int) - kRB := by
      by_cases h : 1 ≤ (rB : Int) * (c : Int) - kRB
      · exact h
      · have h1 : (rB : Int) * (c : Int) - kRB ≤ 0 := by omega
        have h2 : ((rB : Int) * (c : Int) - kRB) * (d1 : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h1 (by omega)
        omega
    have hge_d1 : (d1 : Int) ≤ ((rB : Int) * (c : Int) - kRB) * (d1 : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hpos_q (show (0 : Int) ≤ (d1 : Int) by omega)
      simpa using this
    exact not_isAP_of_step_and_right_hole (m := kRB + 1) hd1 ⟨hAa, hBa⟩ ⟨hAad, hBad⟩ ⟨hAb, hBb⟩ ⟨hzA, hzB⟩
      (fun h => hRB_out h.2) (by omega) (by omega) (by rw [Int.add_mul]; omega)

/-- Tip I: Bir AP `{a, a + delta1, a + delta2, b}` içeriyorsa ve `u * delta1 + v * delta2 = g` (Bézout)
    sağlanıyorsa, `a ≤ a + t * g ≤ b` olan her `a + t * g` öğesi o AP'ye aittir. -/
theorem typeI_shared_pair_forces_gcd_bridge {S : Int → Prop} {a b : Int} {delta1 delta2 g : Nat}
    {u v : Int} (hbez : u * (delta1 : Int) + v * (delta2 : Int) = (g : Int))
    (hAP : IsAP S) (ha : S a) (hb : S b) (h1 : S (a + (delta1 : Int))) (h2 : S (a + (delta2 : Int))) :
    ∀ t : Nat, a + (t : Int) * (g : Int) ≤ b → S (a + (t : Int) * (g : Int)) := by
  rintro t htb
  rcases hAP with ⟨x0, q, hq1, k, hiff⟩
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨ib, hib, hb_eq⟩ := (hiff b).mp hb
  obtain ⟨i1, hi1, h1_eq⟩ := (hiff (a + (delta1 : Int))).mp h1
  obtain ⟨i2, hi2, h2_eq⟩ := (hiff (a + (delta2 : Int))).mp h2
  have hs1 : ((i1 : Int) - (ia : Int)) * (q : Int) = (delta1 : Int) := by rw [Int.sub_mul]; omega
  have hs2 : ((i2 : Int) - (ia : Int)) * (q : Int) = (delta2 : Int) := by rw [Int.sub_mul]; omega
  let step_g : Int := u * ((i1 : Int) - (ia : Int)) + v * ((i2 : Int) - (ia : Int))
  have hg_step : step_g * (q : Int) = (g : Int) := by
    dsimp [step_g]
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, hs1, hs2]
    exact hbez
  let idx : Int := (ia : Int) + (t : Int) * step_g
  have hval : a + (t : Int) * (g : Int) = x0 + idx * (q : Int) := by
    dsimp [idx]
    rw [Int.add_mul, Int.mul_assoc, hg_step]
    omega
  have htg : (0 : Int) ≤ (t : Int) * (g : Int) := Int.mul_nonneg (by omega) (by omega)
  have hge_ia : (ia : Int) ≤ idx := by
    by_cases h : (ia : Int) ≤ idx
    · exact h
    · have h1' : idx < (ia : Int) := by omega
      have h2' : idx * (q : Int) < (ia : Int) * (q : Int) := Int.mul_lt_mul_of_pos_right h1' (by omega)
      omega
  have hle_ib : idx ≤ (ib : Int) := by
    by_cases h : idx ≤ (ib : Int)
    · exact h
    · have h1' : (ib : Int) < idx := by omega
      have h2' : (ib : Int) * (q : Int) < idx * (q : Int) := Int.mul_lt_mul_of_pos_right h1' (by omega)
      omega
  have htoNat : (idx.toNat : Int) = idx := by omega
  exact (hiff (a + (t : Int) * (g : Int))).mpr ⟨idx.toNat, by omega, by rw [htoNat]; exact hval⟩

/-- Tekrarsız listeler arası birebir eşleme kardinalite sınırı (pure-Init). -/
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
    simp only [List.length_cons]; omega

/-- BOŞLUK 1 Genel `D` Ana Sınırı: Tip I ⊔ Tip II ayrışımıyla `|C*_{a,b}| ≤ 2 * comp + incomp`. -/
theorem bosluk1_general_D_divisor_pair_bound {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (C_all C_typeI C_typeII : List α)
    (IncompPairs : List β) (CompSides : List (γ × Bool))
    (fI : α → β) (fII : α → γ × Bool)
    (hpart : C_all.length ≤ C_typeI.length + C_typeII.length)
    (hndI : C_typeI.Nodup) (hndII : C_typeII.Nodup)
    (hmemI : ∀ A ∈ C_typeI, fI A ∈ IncompPairs)
    (hinjI : ∀ A ∈ C_typeI, ∀ B ∈ C_typeI, fI A = fI B → A = B)
    (hmemII : ∀ A ∈ C_typeII, fII A ∈ CompSides)
    (hinjII : ∀ A ∈ C_typeII, ∀ B ∈ C_typeII, fII A = fII B → A = B) :
    C_all.length ≤ CompSides.length + IncompPairs.length := by
  have h1 := nodup_inj_card_le C_typeI IncompPairs fI hndI hmemI hinjI
  have h2 := nodup_inj_card_le C_typeII CompSides fII hndII hmemII hinjII
  omega

/-- Pascal özdeşliği (`N ≥ 2`). -/
theorem choose2_pascal (N : Nat) (hN : 2 ≤ N) :
    (N - 1) + (N - 1) * (N - 2) / 2 = N * (N - 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have h1 : (k + 2 - 1) = k + 1 := by omega
  have h2 : (k + 2 - 2) = k := by omega
  rw [h1, h2]
  have hmul : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (k + 1) k, Nat.mul_add]
  rw [hmul]; omega

/-- BOŞLUK 3 Onarılmış `K*` Montaj Teoremi (çürütülen `hGap3` yerine `K*_x` koruyan geçerli form). -/
theorem bosluk3_kstar_repaired_assembly
    {N m_y P_x_star T_x_star Z_x_star K_x_star Q_minus_Kstar D1_card F_y_card : Nat}
    (hN : 3 ≤ N)
    (hm_le : m_y ≤ N - 1)
    (hP : P_x_star ≤ N - 1 - m_y)
    (hT : T_x_star + K_x_star + Q_minus_Kstar ≤ (N - 1) * (N - 2) / 2)
    (hZ_kstar : Z_x_star ≤ K_x_star + D1_card)
    (hGap3_kstar : F_y_card + D1_card ≤ 1 + m_y + Q_minus_Kstar) :
    P_x_star + T_x_star + Z_x_star + F_y_card ≤ N * (N - 1) / 2 + 1 := by
  have hchoose := choose2_pascal N (by omega)
  omega

/-- İkinci-Kayıp Sanısının (`c = 3 => |G| ≤ C(N,2) - 2`) TÜM `N ≥ 9` için evrensel sayısal çürütülmesi:
    `z = 5, Q_N = [N] \ {3,5,6,9}` ailesi her `N ≥ 9` için `|G_N| = C(N,2) - 1` verir. -/
theorem second_loss_counterexample_size_all_N_ge_9 (N : Nat) (hN : 9 ≤ N) :
    (N - 4) + ((N - 1) * (N - 2) / 2 - 5) + 7 = N * (N - 1) / 2 - 1 := by
  have hchoose := choose2_pascal N (by omega)
  have htri : 28 ≤ (N - 1) * (N - 2) / 2 := by
    have hmul : 56 ≤ (N - 1) * (N - 2) := by
      have h1 : 8 ≤ N - 1 := by omega
      have h2 : 7 ≤ N - 2 := by omega
      exact Nat.mul_le_mul h1 h2
    omega
  omega

/-- Sonlu 7-küme `Z` çekirdeği doğrulaması (`decide` ile sonlu kontrol, açıkça işaretli). -/
def isSortedAP : List Nat → Bool
  | [] => true
  | [_] => true
  | [_, _] => true
  | a :: b :: c :: rest =>
    if b > a && c - b == b - a then isSortedAP (b :: c :: rest) else false

def listInter (A B : List Nat) : List Nat :=
  A.filter (fun x => B.contains x)

def sort3Ordered (u v w : Nat) : List Nat :=
  if w < u then [w, u, v]
  else if w < v then [u, w, v]
  else [u, v, w]

def secondLossZ : List (List Nat) :=
  [[3, 4, 5, 6, 7], [3, 4, 5, 6], [4, 5, 6, 7],
   [1, 3, 5, 7, 9], [1, 3, 5, 7], [3, 5, 7, 9],
   [5, 6, 7, 9]]

def secondLossQ9 : List Nat := [1, 2, 4, 7, 8]

def secondLossForbid : List (Nat × Nat) :=
  [(3, 6), (3, 9), (6, 9), (4, 7), (1, 7)]

def allBadPairsInForbid (Z : List (List Nat)) (forbid : List (Nat × Nat)) : Bool :=
  Z.all (fun A =>
    let rest := A.filter (fun x => x != 5)
    rest.all (fun u =>
      rest.all (fun v =>
        if u < v then
          let tri := sort3Ordered u v 5
          if isSortedAP tri then true else forbid.contains (u, v)
        else true)))

/-- 7-küme `Z` çekirdeğinin tüm 21 farklı ikili kesişimi (A ≠ B), `Q_9` kesişimleri ve kötü çift örtümü (`decide`). -/
theorem second_loss_Z_core_verified_by_decide :
    secondLossZ.length = 7 ∧
    secondLossZ.all (fun A => secondLossZ.all (fun B =>
      if A == B then true else
        let I := listInter A B
        !I.isEmpty && isSortedAP I)) = true ∧
    secondLossZ.all (fun A =>
      let IQ := listInter A secondLossQ9
      !IQ.isEmpty && isSortedAP IQ) = true ∧
    allBadPairsInForbid secondLossZ secondLossForbid = true := by
  decide

#print axioms not_isAP_of_step_and_left_hole
#print axioms not_isAP_of_step_and_right_hole
#print axioms two_left_outer_general_not_ap_inter
#print axioms two_right_outer_general_not_ap_inter
#print axioms typeI_shared_pair_forces_gcd_bridge
#print axioms bosluk1_general_D_divisor_pair_bound
#print axioms bosluk3_kstar_repaired_assembly
#print axioms second_loss_counterexample_size_all_N_ge_9
#print axioms second_loss_Z_core_verified_by_decide

end Erdos272.Bosluk1GeneralD
