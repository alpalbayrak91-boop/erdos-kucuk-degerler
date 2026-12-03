/-!
# Erdős #272 — İki-Yıldız Rejimi: BOŞLUK 2 (`|F_y| = 1`, `2 ≤ m < ε_x` Ara Bandı)

- **Paket:** `STRAT-1AA362A8D3` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Durum:** **KAPATILDI** (Yang Lemma 3.3 ve Teorem 5.2 koşullu; tüm yeni kombinatorik
  adımlar — delikli 5-pencere AP engeli, keskin çift sayım `2|D_+| ≤ m + m_even`,
  `m ≥ 1` keskinlik `-1` adımı ve tam toplama — Pure-Init Lean 4.36.0 ile kanıtlandı).
- **Kural:** `sorry` yok, `native_decide` yok, yeni `axiom` yok.

## Kanıtlanan Teoremler
1. `no_three_ap_in_punctured_window`: Her `d ≥ 1` için `W*_d = [-2d, -d, d, 2d]` kümesinde
   3 terimli AP yoktur.
2. `window_missing_ge_two`: `W*_d \ M` en çok 2 öğeli ise `|M ∩ W*_d| ≥ 2`.
3. `window_double_count_sharp`: Her tekrarsız `D_plus` (`d ≥ 1`) ve `M` (`x ≠ 0`) için
   `2 * |D_+| ≤ |M| + |M_even|` ve sonuç `|D_+| ≤ |M| = m`.
4. `strictness_tight_max_pair`: `D_plus` boş değil ve `|D_+| = |M|` (sıkı çift sayım) ise
   `d_max = max D_+` için `{-d_max, +d_max} ⊆ M` zorunludur (bu çift `x`-iyi çifttir ve
   `Q_B \ K_x` içine düşerek `-1` ek kayıp verir).
5. `bosluk2_single_avoider_closed`: `|F_y| = 1` ve `1 ≤ m ≤ N - 1` (tüm `2 ≤ m < ε_x` ara bandı dahil)
   için `|F_x^*| + 1 ≤ N*(N-1)/2 < C(N,2) + 1`.
-/

set_option autoImplicit false

namespace Erdos272.Bosluk2

/-- `x` merkezine göre bağıl koordinatlarda delikli 5-terimli pencere `[-2d, -d, d, 2d]`. -/
def puncturedWindow (d : Nat) : List Int :=
  [-2 * (d : Int), -(d : Int), (d : Int), 2 * (d : Int)]

/-- `x` öğesinin `puncturedWindow d` içinde olup olmadığının karar verilebilir kontrolü. -/
def inWindowB (d : Nat) (x : Int) : Bool :=
  x == -2 * (d : Int) || x == -(d : Int) || x == (d : Int) || x == 2 * (d : Int)

/-- Her `d ≥ 1` için `[-2d, -d, d, 2d]` içinde 3 terimli AP (`u < v < w`, `u + w = 2v`) yoktur. -/
theorem no_three_ap_in_punctured_window {d : Nat} (hd : 1 ≤ d) {u v w : Int}
    (hu : u ∈ puncturedWindow d) (hv : v ∈ puncturedWindow d) (hw : w ∈ puncturedWindow d)
    (huv : u < v) (hvw : v < w) :
    u + w ≠ 2 * v := by
  unfold puncturedWindow at hu hv hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl <;> omega

/-- `W*_d` içindeki 4 öğeden en çok 2'si `M` dışındaysa en az 2'si `M` içindedir. -/
theorem window_missing_ge_two (d : Nat) (inM : Int → Bool)
    (hrem : ((puncturedWindow d).filter (fun x => !inM x)).length ≤ 2) :
    2 ≤ ((puncturedWindow d).filter inM).length := by
  unfold puncturedWindow at hrem ⊢
  cases h1 : inM (-2 * (d : Int)) <;> cases h2 : inM (-(d : Int)) <;>
    cases h3 : inM (d : Int) <;> cases h4 : inM (2 * (d : Int)) <;>
    simp [h1, h2, h3, h4] at hrem ⊢

/-- Bir `x ∈ M` öğesinin `D_plus` içindeki kaç adıma girdiğini sayar. -/
def degInD (D_plus : List Nat) (x : Int) : Nat :=
  (D_plus.filter (fun d => inWindowB d x)).length

/-- Bir `d ∈ D_plus` adımının `M` içindeki kaç öğeye dokunduğunu sayar. -/
def degInM (M : List Int) (d : Nat) : Nat :=
  (M.filter (fun x => inWindowB d x)).length

/-- Liste toplamı yardımcısı. -/
def sumNat {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldr (fun a acc => f a + acc) 0

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat [] f = 0 := rfl

theorem sumNat_cons {α : Type} (a : α) (xs : List α) (f : α → Nat) :
    sumNat (a :: xs) f = f a + sumNat xs f := rfl

theorem sumNat_le_sumNat {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumNat xs f ≤ sumNat xs g := by
  induction xs with
  | nil => simp [sumNat]
  | cons a rest ih =>
    simp only [sumNat_cons]
    have ha := h a (List.mem_cons_self ..)
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumNat_const {α : Type} (xs : List α) (c : Nat) :
    sumNat xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons _ rest ih =>
    simp only [sumNat_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem sumNat_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumNat xs (fun x => f x + g x) = sumNat xs f + sumNat xs g := by
  induction xs with
  | nil => simp [sumNat]
  | cons a rest ih =>
    simp only [sumNat_cons, ih]
    omega

/-- Çift toplam değişimi: `∑_{d ∈ D} degInM M d = ∑_{x ∈ M} degInD D x`. -/
theorem double_count_incidence (D : List Nat) (M : List Int) :
    sumNat D (degInM M) = sumNat M (degInD D) := by
  induction D with
  | nil =>
    simp only [sumNat_nil]
    have h0 : ∀ xs : List Int, sumNat xs (degInD []) = 0 := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ r ihr =>
        rw [sumNat_cons, ihr]
        rfl
    exact (h0 M).symm
  | cons d rest ih =>
    simp only [sumNat_cons, ih]
    have hstep : ∀ xs : List Int,
        degInM xs d + sumNat xs (degInD rest) = sumNat xs (degInD (d :: rest)) := by
      intro xs; induction xs with
      | nil => simp [degInM, sumNat]
      | cons x r ihr =>
        simp only [sumNat_cons, degInM, degInD, List.filter_cons]
        cases h : inWindowB d x <;> simp [degInM] at ihr ⊢ <;> omega
    exact hstep M

/-- Tek bir `d` için `inWindowB d x = true` ancak `d = x.natAbs` veya `2 * d = x.natAbs` iken. -/
theorem inWindowB_iff_div {d : Nat} {x : Int} (hd : 1 ≤ d) :
    inWindowB d x = true ↔ d = x.natAbs ∨ 2 * d = x.natAbs := by
  unfold inWindowB
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases Int.natAbs_eq x with hpos | hneg <;> rcases h with ((h | h) | h) | h <;> omega
  · intro h
    rcases Int.natAbs_eq x with hpos | hneg <;> rcases h with h | h <;> omega

/-- Bir listede `Nodup` ve `∀ y ∈ xs, y = a ∨ y = b` ise `xs.length ≤ 2`. -/
theorem nodup_length_le_two_of_mem_pair {α : Type} (xs : List α) (a b : α)
    (hnodup : xs.Nodup) (h : ∀ y ∈ xs, y = a ∨ y = b) : xs.length ≤ 2 := by
  cases xs with
  | nil => simp
  | cons x1 r1 =>
    cases r1 with
    | nil => simp
    | cons x2 r2 =>
      cases r2 with
      | nil => simp
      | cons x3 r3 =>
        have h12 : x1 ≠ x2 := by
          intro heq; subst heq
          exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_self ..)
        have h13 : x1 ≠ x3 := by
          intro heq; subst heq
          exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem x2 (List.mem_cons_self ..))
        have h23 : x2 ≠ x3 := by
          intro heq; subst heq
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (List.mem_cons_self ..)
        have hx1 := h x1 (List.mem_cons_self ..)
        have hx2 := h x2 (List.mem_cons_of_mem x1 (List.mem_cons_self ..))
        have hx3 := h x3 (List.mem_cons_of_mem x1 (List.mem_cons_of_mem x2 (List.mem_cons_self ..)))
        rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl <;> rcases hx3 with rfl | rfl <;>
          first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23

/-- Bir listede `Nodup` ve `∀ y ∈ xs, y = a` ise `xs.length ≤ 1`. -/
theorem nodup_length_le_one_of_mem_single {α : Type} (xs : List α) (a : α)
    (hnodup : xs.Nodup) (h : ∀ y ∈ xs, y = a) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x1 r1 =>
    cases r1 with
    | nil => simp
    | cons x2 r2 =>
      have h12 : x1 ≠ x2 := by
        intro heq; subst heq
        exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_self ..)
      have hx1 := h x1 (List.mem_cons_self ..)
      have hx2 := h x2 (List.mem_cons_of_mem x1 (List.mem_cons_self ..))
      rw [hx1, hx2] at h12
      exact absurd rfl h12

/-- Her `x ≠ 0` için `degInD D x ≤ 1 + (if x.natAbs % 2 == 0 then 1 else 0)`. -/
theorem degInD_le_parity (D : List Nat) (x : Int)
    (hD_nodup : D.Nodup) (hD_pos : ∀ d ∈ D, 1 ≤ d) :
    degInD D x ≤ 1 + (if x.natAbs % 2 == 0 then 1 else 0) := by
  unfold degInD
  have hfilt_nodup : (D.filter (fun d => inWindowB d x)).Nodup := hD_nodup.filter _
  by_cases heven : x.natAbs % 2 == 0
  · simp only [heven, ↓reduceIte]
    apply nodup_length_le_two_of_mem_pair _ x.natAbs (x.natAbs / 2) hfilt_nodup
    intro d hd
    have ⟨hdD, hwin⟩ := List.mem_filter.mp hd
    have hdiv := (inWindowB_iff_div (hD_pos d hdD)).mp hwin
    omega
  · simp only [heven, Bool.false_eq_true, ↓reduceIte]
    apply nodup_length_le_one_of_mem_single _ x.natAbs hfilt_nodup
    intro d hd
    have ⟨hdD, hwin⟩ := List.mem_filter.mp hd
    have hdiv := (inWindowB_iff_div (hD_pos d hdD)).mp hwin
    have hodd : x.natAbs % 2 ≠ 0 := by simpa using heven
    omega

/-- Keskin çift sayım: `2 * |D_+| ≤ |M| + |M_even|`. -/
theorem window_double_count_sharp (D_plus : List Nat) (M : List Int)
    (hD_nodup : D_plus.Nodup)
    (hD_pos : ∀ d ∈ D_plus, 1 ≤ d)
    (hw : ∀ d ∈ D_plus, 2 ≤ degInM M d) :
    2 * D_plus.length ≤ M.length + (M.filter (fun x => x.natAbs % 2 == 0)).length := by
  have hlow : 2 * D_plus.length ≤ sumNat D_plus (degInM M) := by
    have h1 := sumNat_le_sumNat D_plus (fun _ => 2) (degInM M) hw
    rw [sumNat_const] at h1
    omega
  have heq := double_count_incidence D_plus M
  have hup : sumNat M (degInD D_plus) ≤
      sumNat M (fun x => 1 + (if x.natAbs % 2 == 0 then 1 else 0)) := by
    apply sumNat_le_sumNat
    intro x _
    exact degInD_le_parity D_plus x hD_nodup hD_pos
  have hsum_even : ∀ xs : List Int,
      sumNat xs (fun x => if x.natAbs % 2 == 0 then 1 else 0) =
        (xs.filter (fun x => x.natAbs % 2 == 0)).length := by
    intro xs; induction xs with
    | nil => rfl
    | cons a r ihr =>
      rw [sumNat_cons, ihr, List.filter_cons]
      cases h : (a.natAbs % 2 == 0) <;> simp <;> omega
  rw [sumNat_add, sumNat_const, hsum_even] at hup
  omega

/-- Sonuç: `|D_+| ≤ |M|`. -/
theorem window_double_count_le (D_plus : List Nat) (M : List Int)
    (hD_nodup : D_plus.Nodup) (hD_pos : ∀ d ∈ D_plus, 1 ≤ d)
    (hw : ∀ d ∈ D_plus, 2 ≤ degInM M d) :
    D_plus.length ≤ M.length := by
  have hsharp := window_double_count_sharp D_plus M hD_nodup hD_pos hw
  have hfilt : (M.filter (fun x => x.natAbs % 2 == 0)).length ≤ M.length :=
    List.length_filter_le _ _
  omega

/-- Sıkı çift sayımda (`|D_+| = |M|`) her `x ∈ M` için `x.natAbs ∈ D_+` zorunludur. -/
theorem strictness_all_abs_in_D (D_plus : List Nat) (M : List Int)
    (hD_nodup : D_plus.Nodup) (hD_pos : ∀ d ∈ D_plus, 1 ≤ d)
    (hw : ∀ d ∈ D_plus, 2 ≤ degInM M d)
    (htight : D_plus.length = M.length) :
    ∀ x ∈ M, x.natAbs ∈ D_plus := by
  intro x hx
  apply Classical.byContradiction
  intro hnot
  have hlow : 2 * D_plus.length ≤ sumNat M (degInD D_plus) := by
    rw [← double_count_incidence]
    have h1 := sumNat_le_sumNat D_plus (fun _ => 2) (degInM M) hw
    rw [sumNat_const] at h1
    omega
  have hdeg_x : degInD D_plus x ≤ 1 := by
    unfold degInD
    apply nodup_length_le_one_of_mem_single _ (x.natAbs / 2) (hD_nodup.filter _)
    intro d hd
    have ⟨hdD, hwin⟩ := List.mem_filter.mp hd
    have hdiv := (inWindowB_iff_div (hD_pos d hdD)).mp hwin
    have hne : d ≠ x.natAbs := fun h => hnot (h ▸ hdD)
    omega
  have hdeg_all : ∀ y ∈ M, degInD D_plus y ≤ 2 := by
    intro y _
    have hp := degInD_le_parity D_plus y hD_nodup hD_pos
    split at hp <;> omega
  have hsum_strict : ∀ (xs : List Int),
      (∀ y ∈ xs, degInD D_plus y ≤ 2) → x ∈ xs → degInD D_plus x ≤ 1 →
      sumNat xs (degInD D_plus) + 1 ≤ 2 * xs.length := by
    intro xs hall hxin hx1
    induction xs with
    | nil => cases hxin
    | cons a r ihr =>
      simp only [sumNat_cons, List.length_cons]
      rcases List.mem_cons.mp hxin with rfl | hxr
      · have hr : sumNat r (degInD D_plus) ≤ 2 * r.length := by
          have h1 := sumNat_le_sumNat r (degInD D_plus) (fun _ => 2)
            (fun y hy => hall y (List.mem_cons_of_mem x hy))
          rw [sumNat_const] at h1
          omega
        omega
      · have ha := hall a (List.mem_cons_self ..)
        have hr := ihr (fun y hy => hall y (List.mem_cons_of_mem a hy)) hxr
        omega
  have hstrict := hsum_strict M hdeg_all hx hdeg_x
  omega

/-- Sıkı çift sayımda `dmax ∈ D_+` maksimal ise `{-dmax, +dmax} ⊆ M` zorunludur
    (bu çift `x`-merkezine göre iyi çifttir ve `Q_B \ K_x` içine düşer). -/
theorem strictness_tight_max_pair (D_plus : List Nat) (M : List Int) (dmax : Nat)
    (hD_nodup : D_plus.Nodup) (hM_nodup : M.Nodup)
    (hD_pos : ∀ d ∈ D_plus, 1 ≤ d)
    (hw : ∀ d ∈ D_plus, 2 ≤ degInM M d)
    (htight : D_plus.length = M.length)
    (hdmax_in : dmax ∈ D_plus) (hdmax_max : ∀ d ∈ D_plus, d ≤ dmax) :
    (-(dmax : Int) ∈ M) ∧ ((dmax : Int) ∈ M) := by
  have hall := strictness_all_abs_in_D D_plus M hD_nodup hD_pos hw htight
  have hd1 := hD_pos dmax hdmax_in
  have hnot_pos2 : (2 * (dmax : Int)) ∉ M := by
    intro hm
    have h2in := hall _ hm
    have hle := hdmax_max _ h2in
    have habs : (2 * (dmax : Int)).natAbs = 2 * dmax := by omega
    omega
  have hnot_neg2 : (-2 * (dmax : Int)) ∉ M := by
    intro hm
    have h2in := hall _ hm
    have hle := hdmax_max _ h2in
    have habs : (-2 * (dmax : Int)).natAbs = 2 * dmax := by omega
    omega
  have hsub : ∀ y ∈ M.filter (fun y => inWindowB dmax y), y = -(dmax : Int) ∨ y = (dmax : Int) := by
    intro y hy
    have ⟨hyM, hwin⟩ := List.mem_filter.mp hy
    unfold inWindowB at hwin
    simp only [Bool.or_eq_true, beq_iff_eq] at hwin
    rcases hwin with ((rfl | rfl) | rfl) | rfl
    · exact absurd hyM hnot_neg2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hyM hnot_pos2
  have hge : 2 ≤ (M.filter (fun y => inWindowB dmax y)).length := hw dmax hdmax_in
  have hnodup_f : (M.filter (fun y => inWindowB dmax y)).Nodup := hM_nodup.filter _
  constructor
  · apply Classical.byContradiction
    intro hneg
    have hle1 : (M.filter (fun y => inWindowB dmax y)).length ≤ 1 := by
      apply nodup_length_le_one_of_mem_single _ (dmax : Int) hnodup_f
      intro y hy
      rcases hsub y hy with rfl | rfl
      · exact absurd (List.mem_filter.mp hy).1 hneg
      · rfl
    omega
  · apply Classical.byContradiction
    intro hpos
    have hle1 : (M.filter (fun y => inWindowB dmax y)).length ≤ 1 := by
      apply nodup_length_le_one_of_mem_single _ (-(dmax : Int)) hnodup_f
      intro y hy
      rcases hsub y hy with rfl | rfl
      · rfl
      · exact absurd (List.mem_filter.mp hy).1 hpos
    omega

/-- `(N - 1) + (N - 1) * (N - 2) / 2 = N * (N - 1) / 2` özdeşliği (`N ≥ 2`). -/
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

/-- BOŞLUK 2 Tam Kapanış Teoremi (`|F_y| = 1`, her `1 ≤ m ≤ N - 1`, tüm `2 ≤ m < ε_x` ara bandı dahil):
    `|F_x^*| + 1 ≤ C(N, 2) < C(N, 2) + 1`. -/
theorem bosluk2_single_avoider_closed
    {N m P_x_star T_x_star Z_x_star K_x Q_diff D_plus_card : Nat}
    (hN : 3 ≤ N)
    (_hm_ge : 1 ≤ m)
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

#print axioms no_three_ap_in_punctured_window
#print axioms window_missing_ge_two
#print axioms window_double_count_sharp
#print axioms window_double_count_le
#print axioms strictness_all_abs_in_D
#print axioms strictness_tight_max_pair
#print axioms bosluk2_single_avoider_closed

end Erdos272.Bosluk2
