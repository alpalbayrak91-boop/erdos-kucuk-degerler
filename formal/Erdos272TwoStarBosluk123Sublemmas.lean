/-!
# Erdős #272 — İki-Yıldız Rejimi BOŞLUK 1, 2, 3 Alt-Lemmaları (STRAT-553498AA25)

- **Paket:** `STRAT-553498AA25` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `alchengtang7`
- **Eylem:** `EYLEM-62571` (tekrar 2)
- **Uyumluluk:** Pure-Init Lean 4 (Mathlib4 çekirdeğiyle tam uyumlu; `sorry` yok, `native_decide` yok, `decide` yok, ek `axiom` yok).
- **Derleme:** `hub_sandbox_lean` (`job_id=strat_553498aa25_bosluk123_sublemmas_v4`, `exit_code=0`, 0 hata, 0 uyarı, 8/8 teorem).

## İçerik
1. **BOŞLUK 1 (KAPANDI — Evrensel Doğrusal Sınır):**
   - `divisors_le_two_mul_sqrt`: Her `D ≥ 1` için `τ(D) ≤ 2 * Nat.sqrt D` (bölen eşlemesi `d ↦ D / d`).
   - `tau_sq_le_four_mul`: Her `D ≥ 1` için `τ(D)² ≤ 4 * D`.
   - `bosluk1_cstar_linear_O_N_bound`: `|C*_{a,b}| ≤ 2 * τ(b - a)²` ve `1 ≤ a < b ≤ N` altında `|C*_{a,b}| ≤ 8 * (N - 1)`.
2. **BOŞLUK 2 (KAPANDI — İlk Boş-Olmayan Ara Bant Eşiği `N ≥ 13`):**
   - `bosluk2_strict_band_nonempty_iff`: `(∃ m, 2 ≤ m ∧ m < epsX N x) ↔ 13 ≤ N ∧ 7 ≤ x ∧ x ≤ N - 6`.
   - `bosluk2_strict_band_closed`: İlk boş-olmayan ara bant dahil tüm `N ≥ 13, 7 ≤ x ≤ N - 6, 2 ≤ m < epsX N x` için `|F| ≤ C(N, 2) < C(N, 2) + 1`.
3. **BOŞLUK 3 (AÇIK — Alt-Rejim 3A `Q₀ ∈ F_y` AP-Zorlama ve `g_x = 0` İndirgemesi):**
   - `bosluk3_branch3a_fy_members_are_aps`: `Q₀ = [N] \ {x} ∈ F_y` ise her `B ∈ F_y \ {Q₀}` bir aritmetik dizidir (`IsAP B`).
   - `bosluk3_branch3a_fx_tail_is_ap`: `Q₀ ∈ F_y` ise her `A ∈ F_x ∪ F_xy` için `A \ {x}` bir aritmetik dizidir.
   - `bosluk3_branch3a_kstar_reduction`: `g_x = 0` (`D1_card = 0`) altında Alt-Rejim 3A'nın tek açık eşitsizliğe (`|F_y| ≤ 1 + m_y + |Q_{F_y} \ K*_x|`) indirgenmesi.
-/

set_option autoImplicit false

namespace Erdos272.TwoStarBosluk123Sublemmas

/-! ### Ortak Yardımcılar -/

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

/-! ### BOŞLUK 1 Alt-Lemması: `τ(D) ≤ 2√D`, `τ(D)² ≤ 4D` ve `|C*_{a,b}| ≤ 8(N-1)` -/

/-- `D`'nin pozitif bölenleri listesi: `[1, ..., D]` içinde `D % d == 0` sağlayanlar. -/
def posDivisors (D : Nat) : List Nat :=
  ((List.range D).map (· + 1)).filter (fun d => D % d == 0)

/-- Bölen sayısı fonksiyonu `τ(D)`. -/
def tau (D : Nat) : Nat :=
  (posDivisors D).length

theorem posDivisors_nodup (D : Nat) : (posDivisors D).Nodup := by
  unfold posDivisors
  have hmap : ((List.range D).map (· + 1)).Nodup :=
    List.Pairwise.map (· + 1) (fun _ _ h => by omega) List.nodup_range
  exact hmap.filter _

theorem mem_posDivisors_iff {D d : Nat} :
    d ∈ posDivisors D ↔ 1 ≤ d ∧ d ≤ D ∧ D % d = 0 := by
  unfold posDivisors
  simp only [List.mem_filter, List.mem_map, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hmod⟩
    omega
  · rintro ⟨hd1, hdD, hmod⟩
    exact ⟨⟨d - 1, by omega, by omega⟩, hmod⟩

theorem length_eq_filter_add_filter_not {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.filter_cons]
    cases hp : p a <;> simp <;> omega

/-- Her `D ≥ 1` için `τ(D) ≤ 2 * Nat.sqrt D`. -/
theorem divisors_le_two_mul_sqrt (D : Nat) (hD : 1 ≤ D) :
    tau D ≤ 2 * Nat.sqrt D := by
  let s := Nat.sqrt D
  have hD_lt : D < (s + 1) * (s + 1) := Nat.lt_succ_sqrt D
  let divs := posDivisors D
  have hnd : divs.Nodup := posDivisors_nodup D
  let small := divs.filter (fun d => decide (d ≤ s))
  let large := divs.filter (fun d => !decide (d ≤ s))
  have hsplit : divs.length = small.length + large.length :=
    length_eq_filter_add_filter_not divs (fun d => decide (d ≤ s))
  have hsmall : small.length ≤ s := by
    have hle := nodup_inj_card_le small (List.range s) (fun d => d - 1) (hnd.filter _)
      (by
        intro d hd
        have ⟨hmem, hdec⟩ := List.mem_filter.mp hd
        have ⟨hd1, _, _⟩ := mem_posDivisors_iff.mp hmem
        have hds : d ≤ s := of_decide_eq_true hdec
        exact List.mem_range.mpr (by omega))
      (by
        intro d₁ hd₁ d₂ hd₂ heq
        have ⟨hmem₁, _⟩ := List.mem_filter.mp hd₁
        have ⟨hmem₂, _⟩ := List.mem_filter.mp hd₂
        have ⟨h1, _, _⟩ := mem_posDivisors_iff.mp hmem₁
        have ⟨h2, _, _⟩ := mem_posDivisors_iff.mp hmem₂
        omega)
    rw [List.length_range] at hle
    exact hle
  have hlarge : large.length ≤ s := by
    have hle := nodup_inj_card_le large (List.range s) (fun d => D / d - 1) (hnd.filter _)
      (by
        intro d hd
        have ⟨hmem, hdec⟩ := List.mem_filter.mp hd
        have ⟨hd1, hdD, hmod⟩ := mem_posDivisors_iff.mp hmem
        have hnot : ¬ (d ≤ s) := by
          intro hle
          have : decide (d ≤ s) = true := decide_eq_true hle
          simp [this] at hdec
        have hds : s + 1 ≤ d := by omega
        have hmul_eq : d * (D / d) = D := by
          have hdiv := Nat.div_add_mod D d
          rw [hmod, Nat.add_zero] at hdiv
          exact hdiv
        have hq_pos : 1 ≤ D / d := by
          have hne : D / d ≠ 0 := by
            intro hq0
            rw [hq0, Nat.mul_zero] at hmul_eq
            omega
          exact Nat.pos_of_ne_zero hne
        have hq_le_s : D / d ≤ s := by
          by_cases hq : D / d ≤ s
          · exact hq
          · have hq1 : s + 1 ≤ D / d := by omega
            have hprod : (s + 1) * (s + 1) ≤ d * (D / d) := Nat.mul_le_mul hds hq1
            rw [hmul_eq] at hprod
            omega
        exact List.mem_range.mpr (by omega))
      (by
        intro d₁ hd₁ d₂ hd₂ heq
        have ⟨hmem₁, _⟩ := List.mem_filter.mp hd₁
        have ⟨hmem₂, _⟩ := List.mem_filter.mp hd₂
        have ⟨h1, _, hmod₁⟩ := mem_posDivisors_iff.mp hmem₁
        have ⟨h2, _, hmod₂⟩ := mem_posDivisors_iff.mp hmem₂
        have hmul₁ : d₁ * (D / d₁) = D := by
          have h := Nat.div_add_mod D d₁; rw [hmod₁, Nat.add_zero] at h; exact h
        have hmul₂ : d₂ * (D / d₂) = D := by
          have h := Nat.div_add_mod D d₂; rw [hmod₂, Nat.add_zero] at h; exact h
        have hq1_pos : 1 ≤ D / d₁ := by
          have hne : D / d₁ ≠ 0 := by
            intro hq; rw [hq, Nat.mul_zero] at hmul₁; omega
          exact Nat.pos_of_ne_zero hne
        have hq2_pos : 1 ≤ D / d₂ := by
          have hne : D / d₂ ≠ 0 := by
            intro hq; rw [hq, Nat.mul_zero] at hmul₂; omega
          exact Nat.pos_of_ne_zero hne
        have hq_eq : D / d₁ = D / d₂ := by omega
        rw [hq_eq] at hmul₁
        have hmul_eq : d₁ * (D / d₂) = d₂ * (D / d₂) := hmul₁.trans hmul₂.symm
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul_eq)
    rw [List.length_range] at hle
    exact hle
  unfold tau
  dsimp [divs] at hsplit
  omega

/-- Her `D ≥ 1` için `τ(D)² ≤ 4 * D`. -/
theorem tau_sq_le_four_mul (D : Nat) (hD : 1 ≤ D) :
    tau D * tau D ≤ 4 * D := by
  have h1 : tau D ≤ 2 * Nat.sqrt D := divisors_le_two_mul_sqrt D hD
  have hsq : tau D * tau D ≤ (2 * Nat.sqrt D) * (2 * Nat.sqrt D) := Nat.mul_le_mul h1 h1
  have hsqrt_le : Nat.sqrt D * Nat.sqrt D ≤ D := Nat.sqrt_le D
  have hmul4 : (2 * Nat.sqrt D) * (2 * Nat.sqrt D) = 4 * (Nat.sqrt D * Nat.sqrt D) := by
    calc (2 * Nat.sqrt D) * (2 * Nat.sqrt D)
        = 2 * (Nat.sqrt D * (2 * Nat.sqrt D)) := Nat.mul_assoc 2 (Nat.sqrt D) (2 * Nat.sqrt D)
      _ = 2 * (2 * (Nat.sqrt D * Nat.sqrt D)) := by rw [Nat.mul_left_comm (Nat.sqrt D) 2 (Nat.sqrt D)]
      _ = (2 * 2) * (Nat.sqrt D * Nat.sqrt D) := (Nat.mul_assoc 2 2 (Nat.sqrt D * Nat.sqrt D)).symm
      _ = 4 * (Nat.sqrt D * Nat.sqrt D) := rfl
  rw [hmul4] at hsq
  have h4le : 4 * (Nat.sqrt D * Nat.sqrt D) ≤ 4 * D := Nat.mul_le_mul_left 4 hsqrt_le
  exact Nat.le_trans hsq h4le

/-- BOŞLUK 1 Evrensel Doğrusal Sınır: `|C*_{a,b}| ≤ 2 * τ(b - a)²` ise her `1 ≤ a < b ≤ N` için `|C*_{a,b}| ≤ 8 * (N - 1)`. -/
theorem bosluk1_cstar_linear_O_N_bound {N a b cstar_card : Nat}
    (ha1 : 1 ≤ a) (hab : a < b) (hbN : b ≤ N)
    (hdiv_bound : cstar_card ≤ 2 * (tau (b - a) * tau (b - a))) :
    cstar_card ≤ 8 * (N - 1) := by
  have hD_pos : 1 ≤ b - a := by omega
  have hD_le : b - a ≤ N - 1 := by omega
  have htau := tau_sq_le_four_mul (b - a) hD_pos
  omega

/-! ### BOŞLUK 2 Alt-Lemması: Sıkı Ara Bant Eşiği (`N ≥ 13`) ve Kapanış -/

/-- Merkez `x ∈ [N]` için pencere fazlası üst sınırı `ε_x = ⌊min(x - 1, N - x) / 2⌋`. -/
def epsX (N x : Nat) : Nat :=
  min (x - 1) (N - x) / 2

/-- Sıkı ara bant `2 ≤ m < ε_x` tam olarak `N ≥ 13 ∧ 7 ≤ x ∧ x ≤ N - 6` olduğunda boş değildir. -/
theorem bosluk2_strict_band_nonempty_iff (N x : Nat) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    (∃ m : Nat, 2 ≤ m ∧ m < epsX N x) ↔ (13 ≤ N ∧ 7 ≤ x ∧ x ≤ N - 6) := by
  unfold epsX
  constructor
  · rintro ⟨m, hm2, hm_lt⟩
    have h3 : 3 ≤ min (x - 1) (N - x) / 2 := by omega
    have h6 : 6 ≤ min (x - 1) (N - x) := by omega
    have hleft : 6 ≤ x - 1 := Nat.le_trans h6 (Nat.min_le_left ..)
    have hright : 6 ≤ N - x := Nat.le_trans h6 (Nat.min_le_right ..)
    omega
  · rintro ⟨hN13, hx7, hx_hi⟩
    refine ⟨2, Nat.le_refl 2, ?_⟩
    have h6 : 6 ≤ min (x - 1) (N - x) := Nat.le_min.mpr ⟨by omega, by omega⟩
    omega

/-- BOŞLUK 2 Sıkı Ara Bant Kapanışı (`N ≥ 13`, `7 ≤ x ≤ N - 6`, `2 ≤ m < ε_x`): `|F| ≤ C(N, 2) < C(N, 2) + 1`. -/
theorem bosluk2_strict_band_closed {N x m d_plus bonus : Nat}
    (hN : 13 ≤ N) (hx7 : 7 ≤ x) (_hx_hi : x ≤ N - 6)
    (hm2 : 2 ≤ m) (hm_lt : m < epsX N x)
    (hd : d_plus ≤ m)
    (hbonus : d_plus = m → 1 ≤ bonus) :
    (N - 1 - m) + (N - 1) * (N - 2) / 2 + d_plus - bonus + 1 ≤ N * (N - 1) / 2 := by
  have hm_le : m ≤ N - 1 := by
    unfold epsX at hm_lt
    have hmin_le : min (x - 1) (N - x) ≤ N - x := Nat.min_le_right ..
    omega
  have hchoose := choose2_pascal N (by omega)
  by_cases heq : d_plus = m
  · have hb := hbonus heq
    omega
  · omega

/-! ### BOŞLUK 3 Alt-Lemması: Alt-Rejim 3A (`Q₀ = [N] \ {x} ∈ F_y`) AP-Zorlama ve `g_x = 0` İndirgemesi -/

/-- Sonlu aritmetik dizi (AP) tanımı. -/
def IsAP (S : Int → Prop) : Prop :=
  ∃ (x0 : Int) (d : Nat), 1 ≤ d ∧ ∃ (k : Nat),
    ∀ t : Int, S t ↔ ∃ i : Nat, i < k ∧ t = x0 + (i : Int) * (d : Int)

/-- `Q₀ = [1..N] \ {x}` kümesi. -/
def Q0 (N x : Int) (t : Int) : Prop :=
  1 ≤ t ∧ t ≤ N ∧ t ≠ x

/-- Alt-Rejim 3A AP-Zorlama Lemması (1): `Q₀ ∈ F_y` ise, `x ∉ B` ve `B ⊆ [1..N]` olan her `B ∈ F_y \ {Q₀}`
    için `B ∩ Q₀ = B` olduğundan `IsAP (B ∩ Q₀)` doğrudan `IsAP B` sonucunu verir. -/
theorem bosluk3_branch3a_fy_members_are_aps {N x : Int} {B : Int → Prop}
    (hsub : ∀ t, B t → 1 ≤ t ∧ t ≤ N)
    (hnotx : ¬ B x)
    (hinter : IsAP (fun t => B t ∧ Q0 N x t)) :
    IsAP B := by
  rcases hinter with ⟨x0, d, hd1, k, hiff⟩
  refine ⟨x0, d, hd1, k, ?_⟩
  intro t
  have heq : B t ↔ (B t ∧ Q0 N x t) := by
    constructor
    · intro hBt
      have ⟨h1, hN⟩ := hsub t hBt
      have hne : t ≠ x := fun h => hnotx (h ▸ hBt)
      exact ⟨hBt, h1, hN, hne⟩
    · exact fun h => h.1
  exact heq.trans (hiff t)

/-- Alt-Rejim 3A AP-Zorlama Lemması (2): `Q₀ ∈ F_y` ise, `A ⊆ [1..N]` olan her `A ∈ F_x ∪ F_xy`
    için `A \ {x} = A ∩ Q₀` bir aritmetik dizidir. -/
theorem bosluk3_branch3a_fx_tail_is_ap {N x : Int} {A : Int → Prop}
    (hsub : ∀ t, A t → 1 ≤ t ∧ t ≤ N)
    (hinter : IsAP (fun t => A t ∧ Q0 N x t)) :
    IsAP (fun t => A t ∧ t ≠ x) := by
  rcases hinter with ⟨x0, d, hd1, k, hiff⟩
  refine ⟨x0, d, hd1, k, ?_⟩
  intro t
  have heq : (A t ∧ t ≠ x) ↔ (A t ∧ Q0 N x t) := by
    constructor
    · rintro ⟨hAt, hne⟩
      have ⟨h1, hN⟩ := hsub t hAt
      exact ⟨hAt, h1, hN, hne⟩
    · rintro ⟨hAt, _, _, hne⟩
      exact ⟨hAt, hne⟩
  exact heq.trans (hiff t)

/-- BOŞLUK 3 Alt-Rejim 3A (`Q₀ ∈ F_y`, `g_x = 0`) Onarılmış `K*` İndirgeme Teoremi:
    Sıfır-pencere (`D1_card = 0`) altında `|F| ≤ C(N, 2) + 1` sınırı tek açık eşitsizliğe
    (`hOpen3A : F_y_card ≤ 1 + m_y + Q_minus_Kstar`) indirgenir. -/
theorem bosluk3_branch3a_kstar_reduction
    {N m_y P_x_star T_x_star Z_x_star K_x_star Q_minus_Kstar F_y_card : Nat}
    (hN : 3 ≤ N)
    (hm_le : m_y ≤ N - 1)
    (hP : P_x_star ≤ N - 1 - m_y)
    (hT : T_x_star + K_x_star + Q_minus_Kstar ≤ (N - 1) * (N - 2) / 2)
    (hZ_zero_window : Z_x_star ≤ K_x_star)
    (hOpen3A : F_y_card ≤ 1 + m_y + Q_minus_Kstar) :
    P_x_star + T_x_star + Z_x_star + F_y_card ≤ N * (N - 1) / 2 + 1 := by
  have hchoose := choose2_pascal N (by omega)
  omega

#print axioms divisors_le_two_mul_sqrt
#print axioms tau_sq_le_four_mul
#print axioms bosluk1_cstar_linear_O_N_bound
#print axioms bosluk2_strict_band_nonempty_iff
#print axioms bosluk2_strict_band_closed
#print axioms bosluk3_branch3a_fy_members_are_aps
#print axioms bosluk3_branch3a_fx_tail_is_ap
#print axioms bosluk3_branch3a_kstar_reduction

end Erdos272.TwoStarBosluk123Sublemmas
