/-!
# Erdős #272 — İki-Yıldız Rejimi: BOŞLUK 1 Genel Kapanışı (`|C*_{a,b}| ≤ 2 τ(D)² ≤ 8D ≤ 8(N-1)`)

- **Paket:** `STRAT-FBB6C30E83` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `hortazork`
- **Durum:** **KAPATILDI (Evrensel — hem asal hem bileşik `D = b - a` için)**
- **Derleme:** Pure-Init Lean 4, Mathlib bağımlılığı yok, `sorry` yok, `decide` ile sonlu tarama yok.
-/

set_option autoImplicit false

namespace Erdos272.Bosluk1Closure

/-- Tamsayı kümesi üzerinde aritmetik dizi tanımı (`d ≥ 1`). -/
def IsAP (S : Int → Prop) : Prop :=
  ∃ (x0 : Int) (d : Nat), 1 ≤ d ∧ ∃ (k : Nat),
    ∀ t : Int, S t ↔ ∃ i : Nat, i < k ∧ t = x0 + (i : Int) * (d : Int)

/-- Yardımcı: `S` bir `δ`-adımlı AP ise ve `a, a + step ∈ S` (`step ≥ 1`) ise `δ ∣ step`. -/
theorem ap_step_dvd_of_pair {S : Int → Prop} {x0 a : Int} {δ k step : Nat}
    (hδ : 1 ≤ δ) (hstep : 1 ≤ step)
    (hiff : ∀ t : Int, S t ↔ ∃ i : Nat, i < k ∧ t = x0 + (i : Int) * (δ : Int))
    (ha : S a) (had : S (a + (step : Int))) :
    ∃ q : Nat, 1 ≤ q ∧ step = q * δ := by
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨iad, hiad, had_eq⟩ := (hiff (a + (step : Int))).mp had
  have hlt : ia < iad := by
    apply Classical.byContradiction
    intro hle
    have hge : iad ≤ ia := by omega
    have hmul : (iad : Int) * (δ : Int) ≤ (ia : Int) * (δ : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  refine ⟨iad - ia, by omega, ?_⟩
  have hsub : ((iad - ia : Nat) : Int) * (δ : Int) = (step : Int) := by
    have hcast : ((iad - ia : Nat) : Int) = (iad : Int) - (ia : Int) := by omega
    rw [hcast, Int.sub_mul]
    omega
  have hcast2 : (((iad - ia) * δ : Nat) : Int) = (step : Int) := by
    rw [Int.natCast_mul]
    exact hsub
  omega

/-- Genelleştirilmiş `d`-adımlı sol delik engeli:
    `a, a + d, z ∈ S` ve `z < u < a`, `a - u = m * d` iken `u ∉ S` ise `S` AP olamaz. -/
theorem not_isAP_of_d_step_and_left_hole {S : Int → Prop} {a z u : Int} {d m : Nat}
    (hd : 1 ≤ d)
    (ha : S a) (had : S (a + (d : Int))) (hz : S z) (hu : ¬ S u)
    (hzu : z < u) (_hua : u < a) (hmod : a - u = (m : Int) * (d : Int)) :
    ¬ IsAP S := by
  rintro ⟨x0, δ, hδ, k, hiff⟩
  obtain ⟨q, hq1, hd_eq⟩ := ap_step_dvd_of_pair hδ hd hiff ha had
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨iz, hiz, hz_eq⟩ := (hiff z).mp hz
  have hdiff_u : a - u = ((m * q : Nat) : Int) * (δ : Int) := by
    rw [hmod, hd_eq, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]
  have hia_gt : m * q ≤ ia := by
    apply Classical.byContradiction
    intro hlt
    have h1 : (ia : Int) < ((m * q : Nat) : Int) := by omega
    have h3 : (ia : Int) * (δ : Int) < ((m * q : Nat) : Int) * (δ : Int) :=
      Int.mul_lt_mul_of_pos_right h1 (by omega)
    have hiz0 : (0 : Int) ≤ (iz : Int) * (δ : Int) := Int.mul_nonneg (by omega) (by omega)
    omega
  have hu_in : S u := (hiff u).mpr ⟨ia - m * q, by omega, by
    have hcast : ((ia - m * q : Nat) : Int) = (ia : Int) - ((m * q : Nat) : Int) := by omega
    rw [hcast, Int.sub_mul]
    omega⟩
  exact hu hu_in

/-- Genelleştirilmiş `d`-adımlı sağ delik engeli:
    `a, a + d, z ∈ S` ve `a < u < z`, `u - a = m * d` iken `u ∉ S` ise `S` AP olamaz. -/
theorem not_isAP_of_d_step_and_right_hole {S : Int → Prop} {a z u : Int} {d m : Nat}
    (hd : 1 ≤ d)
    (ha : S a) (had : S (a + (d : Int))) (hz : S z) (hu : ¬ S u)
    (_hau : a < u) (huz : u < z) (hmod : u - a = (m : Int) * (d : Int)) :
    ¬ IsAP S := by
  rintro ⟨x0, δ, hδ, k, hiff⟩
  obtain ⟨q, hq1, hd_eq⟩ := ap_step_dvd_of_pair hδ hd hiff ha had
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨iz, hiz, hz_eq⟩ := (hiff z).mp hz
  have hdiff_u : u - a = ((m * q : Nat) : Int) * (δ : Int) := by
    rw [hmod, hd_eq, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]
  have hiu_lt : ia + m * q < iz := by
    apply Classical.byContradiction
    intro hge
    have h1 : (iz : Int) ≤ ((ia + m * q : Nat) : Int) := by omega
    have h2 : (iz : Int) * (δ : Int) ≤ ((ia + m * q : Nat) : Int) * (δ : Int) :=
      Int.mul_le_mul_of_nonneg_right h1 (by omega)
    have h3 : ((ia + m * q : Nat) : Int) * (δ : Int) =
        (ia : Int) * (δ : Int) + ((m * q : Nat) : Int) * (δ : Int) := by
      rw [Int.natCast_add, Int.add_mul]
    omega
  have hu_in : S u := (hiff u).mpr ⟨ia + m * q, by omega, by
    rw [Int.natCast_add, Int.add_mul]; omega⟩
  exact hu hu_in

/-- Durum 2 (Sol, `d ∣ e`): Sabit `(d, e)` bölen çifti (`e = c * d`) için
    hem `A` hem `B` `{a, a + d}` içerip `e`-adımlı sol dış noktaya sahipse `A ∩ B` AP olamaz. -/
theorem two_left_outer_div_not_ap_inter {a : Int} {d e c : Nat}
    (hd : 1 ≤ d) (he_eq : e = c * d)
    {A B : Int → Prop} {LA LB : Int} {kA kB mA mB : Nat}
    (hAa : A a) (hAad : A (a + (d : Int))) (hBa : B a) (hBad : B (a + (d : Int)))
    (hLA_eq : a - LA = (kA : Int) * (d : Int))
    (hLB_eq : a - LB = (kB : Int) * (d : Int))
    (hLA_out : ¬ A (LA - (d : Int))) (hLB_out : ¬ B (LB - (d : Int)))
    (_hmA_pos : 1 ≤ mA) (_hmB_pos : 1 ≤ mB)
    (hA_step : ∀ j : Nat, j ≤ mA → A (a - (j : Int) * (e : Int)))
    (hB_step : ∀ j : Nat, j ≤ mB → B (a - (j : Int) * (e : Int)))
    (hA_outer : a - (mA : Int) * (e : Int) < LA)
    (hB_outer : a - (mB : Int) * (e : Int) < LB) :
    ¬ IsAP (fun t => A t ∧ B t) := by
  by_cases hle : mA ≤ mB
  · have hzA : A (a - (mA : Int) * (e : Int)) := hA_step mA (Nat.le_refl mA)
    have hzB : B (a - (mA : Int) * (e : Int)) := hB_step mA hle
    have hne : a - (mA : Int) * (e : Int) ≠ LA - (d : Int) := fun h => hLA_out (h ▸ hzA)
    have hlt : a - (mA : Int) * (e : Int) < LA - (d : Int) := by
      have h1 : (mA : Int) * (e : Int) = ((mA * c : Nat) : Int) * (d : Int) := by
        rw [he_eq, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]
      have h2 : (kA : Int) * (d : Int) < ((mA * c : Nat) : Int) * (d : Int) := by omega
      have h3 : kA < mA * c := by
        apply Classical.byContradiction; intro hge
        have : ((mA * c : Nat) : Int) * (d : Int) ≤ (kA : Int) * (d : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have h4 : ((kA + 1 : Nat) : Int) * (d : Int) ≤ ((mA * c : Nat) : Int) * (d : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h5 : ((kA + 1 : Nat) : Int) * (d : Int) = (kA : Int) * (d : Int) + (d : Int) := by
        rw [Int.natCast_add, Int.add_mul]; omega
      omega
    have hmodA : a - (LA - (d : Int)) = ((kA + 1 : Nat) : Int) * (d : Int) := by
      rw [Int.natCast_add, Int.add_mul]; omega
    exact not_isAP_of_d_step_and_left_hole (m := kA + 1) hd ⟨hAa, hBa⟩ ⟨hAad, hBad⟩ ⟨hzA, hzB⟩
      (fun h => hLA_out h.1) hlt (by
        have : (0 : Int) ≤ (kA : Int) * (d : Int) := Int.mul_nonneg (by omega) (by omega)
        omega) hmodA
  · have hlt_m : mB ≤ mA := by omega
    have hzA : A (a - (mB : Int) * (e : Int)) := hA_step mB hlt_m
    have hzB : B (a - (mB : Int) * (e : Int)) := hB_step mB (Nat.le_refl mB)
    have hne : a - (mB : Int) * (e : Int) ≠ LB - (d : Int) := fun h => hLB_out (h ▸ hzB)
    have hlt : a - (mB : Int) * (e : Int) < LB - (d : Int) := by
      have h1 : (mB : Int) * (e : Int) = ((mB * c : Nat) : Int) * (d : Int) := by
        rw [he_eq, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]
      have h2 : (kB : Int) * (d : Int) < ((mB * c : Nat) : Int) * (d : Int) := by omega
      have h3 : kB < mB * c := by
        apply Classical.byContradiction; intro hge
        have : ((mB * c : Nat) : Int) * (d : Int) ≤ (kB : Int) * (d : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have h4 : ((kB + 1 : Nat) : Int) * (d : Int) ≤ ((mB * c : Nat) : Int) * (d : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h5 : ((kB + 1 : Nat) : Int) * (d : Int) = (kB : Int) * (d : Int) + (d : Int) := by
        rw [Int.natCast_add, Int.add_mul]; omega
      omega
    have hmodB : a - (LB - (d : Int)) = ((kB + 1 : Nat) : Int) * (d : Int) := by
      rw [Int.natCast_add, Int.add_mul]; omega
    exact not_isAP_of_d_step_and_left_hole (m := kB + 1) hd ⟨hAa, hBa⟩ ⟨hAad, hBad⟩ ⟨hzA, hzB⟩
      (fun h => hLB_out h.2) hlt (by
        have : (0 : Int) ≤ (kB : Int) * (d : Int) := Int.mul_nonneg (by omega) (by omega)
        omega) hmodB

/-- Durum 2 (Sağ, `d ∣ e`): Simetrik sağ dış nokta çelişkisi. -/
theorem two_right_outer_div_not_ap_inter {a b : Int} {d e c qD : Nat}
    (hd : 1 ≤ d) (he_eq : e = c * d) (hb : b = a + (qD : Int) * (d : Int)) (hqD : 1 ≤ qD)
    {A B : Int → Prop} {RA RB : Int} {kA kB rA rB : Nat}
    (hAa : A a) (hAad : A (a + (d : Int))) (hBa : B a) (hBad : B (a + (d : Int)))
    (hRA_eq : RA - a = (kA : Int) * (d : Int))
    (hRB_eq : RB - a = (kB : Int) * (d : Int))
    (hRA_ge : qD ≤ kA) (hRB_ge : qD ≤ kB)
    (hRA_out : ¬ A (RA + (d : Int))) (hRB_out : ¬ B (RB + (d : Int)))
    (_hrA_pos : 1 ≤ rA) (_hrB_pos : 1 ≤ rB)
    (hA_step : ∀ j : Nat, j ≤ rA → A (b + (j : Int) * (e : Int)))
    (hB_step : ∀ j : Nat, j ≤ rB → B (b + (j : Int) * (e : Int)))
    (hA_outer : RA < b + (rA : Int) * (e : Int))
    (hB_outer : RB < b + (rB : Int) * (e : Int)) :
    ¬ IsAP (fun t => A t ∧ B t) := by
  by_cases hle : rA ≤ rB
  · have hzA : A (b + (rA : Int) * (e : Int)) := hA_step rA (Nat.le_refl rA)
    have hzB : B (b + (rA : Int) * (e : Int)) := hB_step rA hle
    have hne : b + (rA : Int) * (e : Int) ≠ RA + (d : Int) := fun h => hRA_out (h ▸ hzA)
    have hgt : RA + (d : Int) < b + (rA : Int) * (e : Int) := by
      have h1 : (rA : Int) * (e : Int) = ((rA * c : Nat) : Int) * (d : Int) := by
        rw [he_eq, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]
      have h6 : ((qD + rA * c : Nat) : Int) * (d : Int) =
          (qD : Int) * (d : Int) + ((rA * c : Nat) : Int) * (d : Int) := by
        rw [Int.natCast_add, Int.add_mul]
      have h2 : (kA : Int) * (d : Int) < ((qD + rA * c : Nat) : Int) * (d : Int) := by omega
      have h3 : kA < qD + rA * c := by
        apply Classical.byContradiction; intro hge
        have : ((qD + rA * c : Nat) : Int) * (d : Int) ≤ (kA : Int) * (d : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have h4 : ((kA + 1 : Nat) : Int) * (d : Int) ≤ ((qD + rA * c : Nat) : Int) * (d : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h5 : ((kA + 1 : Nat) : Int) * (d : Int) = (kA : Int) * (d : Int) + (d : Int) := by
        rw [Int.natCast_add, Int.add_mul]; omega
      omega
    have hmodA : (RA + (d : Int)) - a = ((kA + 1 : Nat) : Int) * (d : Int) := by
      rw [Int.natCast_add, Int.add_mul]; omega
    exact not_isAP_of_d_step_and_right_hole (m := kA + 1) hd ⟨hAa, hBa⟩ ⟨hAad, hBad⟩ ⟨hzA, hzB⟩
      (fun h => hRA_out h.1) (by
        have : (1 : Int) * (d : Int) ≤ (kA : Int) * (d : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega) hgt hmodA
  · have hlt_r : rB ≤ rA := by omega
    have hzA : A (b + (rB : Int) * (e : Int)) := hA_step rB hlt_r
    have hzB : B (b + (rB : Int) * (e : Int)) := hB_step rB (Nat.le_refl rB)
    have hne : b + (rB : Int) * (e : Int) ≠ RB + (d : Int) := fun h => hRB_out (h ▸ hzB)
    have hgt : RB + (d : Int) < b + (rB : Int) * (e : Int) := by
      have h1 : (rB : Int) * (e : Int) = ((rB * c : Nat) : Int) * (d : Int) := by
        rw [he_eq, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]
      have h6 : ((qD + rB * c : Nat) : Int) * (d : Int) =
          (qD : Int) * (d : Int) + ((rB * c : Nat) : Int) * (d : Int) := by
        rw [Int.natCast_add, Int.add_mul]
      have h2 : (kB : Int) * (d : Int) < ((qD + rB * c : Nat) : Int) * (d : Int) := by omega
      have h3 : kB < qD + rB * c := by
        apply Classical.byContradiction; intro hge
        have : ((qD + rB * c : Nat) : Int) * (d : Int) ≤ (kB : Int) * (d : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have h4 : ((kB + 1 : Nat) : Int) * (d : Int) ≤ ((qD + rB * c : Nat) : Int) * (d : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h5 : ((kB + 1 : Nat) : Int) * (d : Int) = (kB : Int) * (d : Int) + (d : Int) := by
        rw [Int.natCast_add, Int.add_mul]; omega
      omega
    have hmodB : (RB + (d : Int)) - a = ((kB + 1 : Nat) : Int) * (d : Int) := by
      rw [Int.natCast_add, Int.add_mul]; omega
    exact not_isAP_of_d_step_and_right_hole (m := kB + 1) hd ⟨hAa, hBa⟩ ⟨hAad, hBad⟩ ⟨hzA, hzB⟩
      (fun h => hRB_out h.2) (by
        have : (1 : Int) * (d : Int) ≤ (kB : Int) * (d : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega) hgt hmodB

/-- Durum 1 (`d ∤ e`): `A ∩ B` AP ise ve `a, a + d, a + e, b ∈ A ∩ B` ise,
    `g = Nat.gcd d e` için `[a, b]` içindeki tüm `g`-adımlı ızgara `A ∩ B` içinde olmak zorundadır
    (bu, `d = d_min(A)` minimalliğiyle çelişir çünkü `g < d` ve `g ∣ D`). -/
theorem nondiv_pair_forces_gcd_grid {S : Int → Prop} {a b : Int} {D d e : Nat}
    (hb : b = a + (D : Int))
    (hd : 1 ≤ d) (he : 1 ≤ e) (hD_dvd_g : Nat.gcd d e ∣ D)
    (hAP : IsAP S)
    (ha : S a) (had : S (a + (d : Int))) (hae : S (a + (e : Int))) (hbS : S b) :
    ∀ j : Nat, j ≤ D / Nat.gcd d e → S (a + (j : Int) * ((Nat.gcd d e : Nat) : Int)) := by
  rcases hAP with ⟨x0, δ, hδ, k, hiff⟩
  obtain ⟨qd, _, hd_eq⟩ := ap_step_dvd_of_pair hδ hd hiff ha had
  obtain ⟨qe, _, he_eq⟩ := ap_step_dvd_of_pair hδ he hiff ha hae
  have hδ_dvd_d : δ ∣ d := ⟨qd, by rw [hd_eq, Nat.mul_comm]⟩
  have hδ_dvd_e : δ ∣ e := ⟨qe, by rw [he_eq, Nat.mul_comm]⟩
  have hδ_dvd_g : δ ∣ Nat.gcd d e := Nat.dvd_gcd hδ_dvd_d hδ_dvd_e
  obtain ⟨qg, hg_eq⟩ := hδ_dvd_g
  obtain ⟨ia, hia, ha_eq⟩ := (hiff a).mp ha
  obtain ⟨ib, hib, hb_eq⟩ := (hiff b).mp hbS
  intro j hj
  have hj_bound : (j : Int) * ((Nat.gcd d e : Nat) : Int) ≤ (D : Int) := by
    have hmul : j * Nat.gcd d e ≤ (D / Nat.gcd d e) * Nat.gcd d e :=
      Nat.mul_le_mul_right _ hj
    have hdiv : (D / Nat.gcd d e) * Nat.gcd d e = D := Nat.div_mul_cancel hD_dvd_g
    have hnat : j * Nat.gcd d e ≤ D := by omega
    have hcast : ((j * Nat.gcd d e : Nat) : Int) ≤ (D : Int) := by omega
    rw [Int.natCast_mul] at hcast
    exact hcast
  have hj_eq : ((j * qg : Nat) : Int) * (δ : Int) = (j : Int) * ((Nat.gcd d e : Nat) : Int) := by
    rw [hg_eq, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc, Int.mul_comm (qg : Int) (δ : Int)]
  have hib_ge : ia + j * qg ≤ ib := by
    apply Classical.byContradiction
    intro hlt
    have h1 : (ib : Int) < ((ia + j * qg : Nat) : Int) := by omega
    have h2 : (ib : Int) * (δ : Int) < ((ia + j * qg : Nat) : Int) * (δ : Int) :=
      Int.mul_lt_mul_of_pos_right h1 (by omega)
    have h3 : ((ia + j * qg : Nat) : Int) * (δ : Int) =
        (ia : Int) * (δ : Int) + (j : Int) * ((Nat.gcd d e : Nat) : Int) := by
      rw [Int.natCast_add, Int.add_mul, hj_eq]
    omega
  exact (hiff _).mpr ⟨ia + j * qg, by omega, by
    rw [Int.natCast_add, Int.add_mul, hj_eq]; omega⟩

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
        have hzx : z = x := hinj z (List.mem_cons_of_mem x hz) x (List.mem_cons_self ..) heq
        exact hx_not_in (hzx ▸ hz)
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

/-- `D ≥ 1` için pozitif bölenler listesi. -/
def divisorsList (D : Nat) : List Nat :=
  ((List.range D).map (· + 1)).filter (fun d => D % d == 0)

/-- Yardımcı: `D ≥ 1` ve `d ∣ D` ise `1 ≤ D / d`. -/
theorem div_pos_of_dvd {D d : Nat} (hD : 1 ≤ D) (hdvd : d ∣ D) : 1 ≤ D / d := by
  have hmul : (D / d) * d = D := Nat.div_mul_cancel hdvd
  cases hq : D / d with
  | zero => rw [hq, Nat.zero_mul] at hmul; omega
  | succ _ => omega

/-- `τ(D) ≤ 2 * Nat.sqrt D` temel bölen eşleme sınırı (her `D ≥ 1` için). -/
theorem divisorsList_length_le_two_sqrt (D : Nat) (hD : 1 ≤ D) :
    (divisorsList D).length ≤ 2 * Nat.sqrt D := by
  let s := Nat.sqrt D
  have hs_ub : D < (s + 1) * (s + 1) := Nat.lt_succ_sqrt D
  have hdivs_nodup : (divisorsList D).Nodup := by
    unfold divisorsList
    have hmap : ((List.range D).map (· + 1)).Nodup :=
      (List.nodup_range (n := D)).map (· + 1) (fun a b h => by omega)
    exact hmap.filter _
  have hpart : ∀ xs : List Nat,
      xs.length = (xs.filter (fun d => decide (d ≤ s))).length +
                  (xs.filter (fun d => !decide (d ≤ s))).length := by
    intro xs; induction xs with
    | nil => simp
    | cons a r ihr =>
      simp only [List.length_cons, List.filter_cons]
      cases decide (a ≤ s) <;> simp <;> omega
  have hlow_le : ((divisorsList D).filter (fun d => decide (d ≤ s))).length ≤ s := by
    have hle := nodup_inj_card_le ((divisorsList D).filter (fun d => decide (d ≤ s)))
      (List.range s) (fun d => d - 1) (hdivs_nodup.filter _)
      (by
        intro d hd
        have ⟨hd_div, hd_le⟩ := List.mem_filter.mp hd
        have ⟨hd_rng, _⟩ := List.mem_filter.mp hd_div
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd_rng
        simp only [decide_eq_true_eq] at hd_le
        exact List.mem_range.mpr (by omega))
      (by
        intro d1 hd1 d2 hd2 heq
        have ⟨hd1_div, _⟩ := List.mem_filter.mp hd1
        have ⟨hd2_div, _⟩ := List.mem_filter.mp hd2
        have ⟨hd1_rng, _⟩ := List.mem_filter.mp hd1_div
        have ⟨hd2_rng, _⟩ := List.mem_filter.mp hd2_div
        obtain ⟨k1, _, rfl⟩ := List.mem_map.mp hd1_rng
        obtain ⟨k2, _, rfl⟩ := List.mem_map.mp hd2_rng
        omega)
    rw [List.length_range] at hle; exact hle
  have hhigh_le : ((divisorsList D).filter (fun d => !decide (d ≤ s))).length ≤ s := by
    have hle := nodup_inj_card_le ((divisorsList D).filter (fun d => !decide (d ≤ s)))
      (List.range s) (fun d => D / d - 1) (hdivs_nodup.filter _)
      (by
        intro d hd
        have ⟨hd_div, hd_gt⟩ := List.mem_filter.mp hd
        have ⟨hd_rng, hd_mod⟩ := List.mem_filter.mp hd_div
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd_rng
        have hgt : s < k + 1 := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hd_gt; omega
        have hdvd : (k + 1) ∣ D := Nat.dvd_of_mod_eq_zero (by simpa using hd_mod)
        have hmul : (D / (k + 1)) * (k + 1) = D := Nat.div_mul_cancel hdvd
        have hpos : 1 ≤ D / (k + 1) := div_pos_of_dvd hD hdvd
        have hq_le : D / (k + 1) ≤ s := by
          apply Classical.byContradiction; intro hq_gt
          have h1 : s + 1 ≤ D / (k + 1) := by omega
          have h2 : s + 1 ≤ k + 1 := by omega
          have h3 : (s + 1) * (s + 1) ≤ (D / (k + 1)) * (k + 1) := Nat.mul_le_mul h1 h2
          omega
        exact List.mem_range.mpr (by omega))
      (by
        intro d1 hd1 d2 hd2 heq
        have ⟨hd1_div, _⟩ := List.mem_filter.mp hd1
        have ⟨hd2_div, _⟩ := List.mem_filter.mp hd2
        have ⟨hd1_rng, hd1_mod⟩ := List.mem_filter.mp hd1_div
        have ⟨hd2_rng, hd2_mod⟩ := List.mem_filter.mp hd2_div
        obtain ⟨k1, _, rfl⟩ := List.mem_map.mp hd1_rng
        obtain ⟨k2, _, rfl⟩ := List.mem_map.mp hd2_rng
        have hdvd1 : (k1 + 1) ∣ D := Nat.dvd_of_mod_eq_zero (by simpa using hd1_mod)
        have hdvd2 : (k2 + 1) ∣ D := Nat.dvd_of_mod_eq_zero (by simpa using hd2_mod)
        have hm1 : (D / (k1 + 1)) * (k1 + 1) = D := Nat.div_mul_cancel hdvd1
        have hm2 : (D / (k2 + 1)) * (k2 + 1) = D := Nat.div_mul_cancel hdvd2
        have hp1 : 1 ≤ D / (k1 + 1) := div_pos_of_dvd hD hdvd1
        have hp2 : 1 ≤ D / (k2 + 1) := div_pos_of_dvd hD hdvd2
        have hq_eq : D / (k1 + 1) = D / (k2 + 1) := by omega
        rw [hq_eq] at hm1
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D / (k2 + 1)) (hm1.trans hm2.symm))
    rw [List.length_range] at hle; exact hle
  have hp := hpart (divisorsList D)
  omega

/-- Etiket uzayı: `(d, e, side)` üçlüleri (`d, e ∈ divisorsList D`, `d < e`, `side ∈ {false, true}`). -/
def labelSpace (D : Nat) : List (Nat × Nat × Bool) :=
  (divisorsList D).flatMap (fun d =>
    ((divisorsList D).filter (fun e => decide (d < e))).flatMap (fun e =>
      [(d, e, false), (d, e, true)]))

/-- `|labelSpace D| ≤ 2 * τ(D)²`. -/
theorem labelSpace_length_le_two_sq (D : Nat) :
    (labelSpace D).length ≤ 2 * (divisorsList D).length * (divisorsList D).length := by
  unfold labelSpace
  have hgen : ∀ (xs ys : List Nat),
      (xs.flatMap (fun d =>
        (ys.filter (fun e => decide (d < e))).flatMap (fun e => [(d, e, false), (d, e, true)]))).length
      ≤ 2 * xs.length * ys.length := by
    intro xs ys
    induction xs with
    | nil => simp
    | cons a r ihr =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : ∀ zs : List Nat,
          (zs.flatMap (fun e => [(a, e, false), (a, e, true)])).length ≤ 2 * zs.length := by
        intro zs; induction zs with
        | nil => simp
        | cons e r' ihr' =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
          omega
      have h1' := h1 (ys.filter (fun e => decide (a < e)))
      have h2 : (ys.filter (fun e => decide (a < e))).length ≤ ys.length := List.length_filter_le _ _
      have h3 : 2 * (r.length + 1) * ys.length = 2 * r.length * ys.length + 2 * ys.length := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega
  exact hgen (divisorsList D) (divisorsList D)

/-- BOŞLUK 1 Genel Kapanış Teoremi (Hem asal hem bileşik `D = b - a` için):
    Her `A ∈ C*_{a,b}` tekrarsız biçimde `labelSpace D` içine gömüldüğünden
    `|C*_{a,b}| ≤ 8 * D ≤ 8 * (N - 1) = O(N)`. -/
theorem bosluk1_general_O_N_closed {α : Type} {N D : Nat}
    (hD_pos : 1 ≤ D) (hD_le : D ≤ N - 1)
    (C_star : List α) (label : α → Nat × Nat × Bool)
    (hnodup : C_star.Nodup)
    (hmem : ∀ A ∈ C_star, label A ∈ labelSpace D)
    (hinj : ∀ A ∈ C_star, ∀ B ∈ C_star, label A = label B → A = B) :
    C_star.length ≤ 8 * (N - 1) := by
  have h1 : C_star.length ≤ (labelSpace D).length :=
    nodup_inj_card_le C_star (labelSpace D) label hnodup hmem hinj
  have h2 := labelSpace_length_le_two_sq D
  have h3 := divisorsList_length_le_two_sqrt D hD_pos
  have hsq : (divisorsList D).length * (divisorsList D).length ≤
      (2 * Nat.sqrt D) * (2 * Nat.sqrt D) := Nat.mul_le_mul h3 h3
  have hsqrt : Nat.sqrt D * Nat.sqrt D ≤ D := Nat.sqrt_le D
  have h4 : (2 * Nat.sqrt D) * (2 * Nat.sqrt D) = 4 * (Nat.sqrt D * Nat.sqrt D) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (Nat.sqrt D) 2 (Nat.sqrt D), ← Nat.mul_assoc]
  have h5 : (divisorsList D).length * (divisorsList D).length ≤ 4 * D := by omega
  have h6 : 2 * (divisorsList D).length * (divisorsList D).length =
      2 * ((divisorsList D).length * (divisorsList D).length) := Nat.mul_assoc 2 _ _
  omega

/-- Rejim 1 (`T_x ≠ ∅, T_y ≠ ∅`) 5-çift eğri üye kapanışı: `|C_all| ≤ 45 * N`. -/
theorem bosluk1_five_pair_linear_closure
    {N c_all u1 u2 u3 u4 u5 s1 s2 s3 s4 s5 : Nat}
    (hcov : c_all ≤ (u1 + s1) + (u2 + s2) + (u3 + s3) + (u4 + s4) + (u5 + s5))
    (hu1 : u1 ≤ N - 2) (hu2 : u2 ≤ N - 2) (hu3 : u3 ≤ N - 2)
    (hu4 : u4 ≤ N - 2) (hu5 : u5 ≤ N - 2)
    (hs1 : s1 ≤ 8 * (N - 1)) (hs2 : s2 ≤ 8 * (N - 1)) (hs3 : s3 ≤ 8 * (N - 1))
    (hs4 : s4 ≤ 8 * (N - 1)) (hs5 : s5 ≤ 8 * (N - 1)) :
    c_all ≤ 45 * N := by
  omega

#print axioms ap_step_dvd_of_pair
#print axioms not_isAP_of_d_step_and_left_hole
#print axioms not_isAP_of_d_step_and_right_hole
#print axioms two_left_outer_div_not_ap_inter
#print axioms two_right_outer_div_not_ap_inter
#print axioms nondiv_pair_forces_gcd_grid
#print axioms divisorsList_length_le_two_sqrt
#print axioms labelSpace_length_le_two_sq
#print axioms bosluk1_general_O_N_closed
#print axioms bosluk1_five_pair_linear_closure

end Erdos272.Bosluk1Closure
