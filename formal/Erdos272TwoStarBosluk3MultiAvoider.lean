/-!
# Erdős #272 — İki-Yıldız Rejimi: BOŞLUK 3 (`|F_y| ≥ 2`, `T_y = ∅` veya `m_y ≥ 3`)

- **Paket:** `STRAT-1AA362A8D3` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Durum:** **KISMİ / AÇIK BOŞLUK (`BOSLUK 3: ACIK`)**
- **Derleme:** Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), Mathlib bağımlılığı yok.
- **Kural:** `sorry` yok, `native_decide` yok, yeni `axiom` yok.

## Kanıtlanan Alt-Rejimler ve İndirgemeler
1. `multi_avoider_window_min_bound`: Çoklu kaçınıcı ailesinde `|D_1(x; F_y)| ≤ m_y`.
2. `small_missing_sets_closed`: Her `B ∈ F_y` için eksik küme `M_B` en çok 2 öğeli ise
   (`|M_B| ≤ 2`), herhangi bir `m_y ≥ 0` (tüm `m_y ≥ 3` dahil) için `|F_y| ≤ 1 + m_y + |F_2|`.
3. `prefix_suffix_interval_avoider_closed`: Önek-sonek aralık kaçınıcı modelinde
   her `P, S ≥ 0` (`m_y = P + S ≥ 3` dahil) için `|F_idx| ≤ 1 + (P + S) + |Q_cross|`.
4. `bosluk3_conditional_assembly`: Genel `|F_y| ≥ 2` rejiminin tek hedef eşitsizliğe
   (`|F_y| + |D_1| ≤ 1 + m_y + |Q_{F_y} \ K_x|`) indirgenmesi.

## AÇIK BOŞLUK Gerekçesi (`BOSLUK 3: ACIK`)
Aralık olmayan kaçınıcıların (`|M_B| ≥ 3`) bulunduğu ve `Z_x` üyelerinin eşzamanlı olarak
`Q_{F_y}` çiftlerini `K_x` ile örttüğü (`K_x ∩ Q_{F_y} ≠ ∅`) genel durumda
`|F_y| + |D_1| ≤ 1 + m_y + |Q_{F_y} \ K_x|` eşitsizliği tüm `N` için henüz kanıtlanmamıştır
(N ≤ 8 tam taramasında 0 ihlal; bkz. `D_dorg5525` ve `TRIYAJ_20261203.md`).
-/

set_option autoImplicit false

namespace Erdos272.Bosluk3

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

/-- Çoklu kaçınıcı ailesinde `|D_1(x; F_y)| ≤ |M_B| ≤ m_y`. -/
theorem multi_avoider_window_min_bound {D1_card m_y : Nat}
    (M_B M_y : List Int)
    (hMB_nodup : M_B.Nodup)
    (hsub : ∀ x ∈ M_B, x ∈ M_y)
    (hm : M_y.length = m_y)
    (hD : D1_card ≤ M_B.length) :
    D1_card ≤ m_y := by
  have hle : M_B.length ≤ M_y.length :=
    nodup_inj_card_le M_B M_y id hMB_nodup hsub (fun _ _ _ _ h => h)
  omega

/-- Alt-rejim 3a: Her `B ∈ F_y` için eksik liste `M_B` en çok 2 öğeli ve `M_y` içinde ise,
    herhangi bir `m_y ≥ 0` (tüm `m_y ≥ 3` dahil) için `|F_y| ≤ 1 + m_y + |F_2|`. -/
theorem small_missing_sets_closed {α : Type} [DecidableEq α]
    (M_y : List α)
    (F_missing : List (List α))
    (hnodup : F_missing.Nodup)
    (hsub : ∀ S ∈ F_missing, ∀ u ∈ S, u ∈ M_y)
    (hcard : ∀ S ∈ F_missing, S.length ≤ 2) :
    F_missing.length ≤ 1 + M_y.length + (F_missing.filter (fun S => S.length == 2)).length := by
  have hpart : ∀ (xs : List (List α)), (∀ S ∈ xs, S.length ≤ 2) →
      xs.length = (xs.filter (fun S => S.length == 0)).length +
                  (xs.filter (fun S => S.length == 1)).length +
                  (xs.filter (fun S => S.length == 2)).length := by
    intro xs hc
    induction xs with
    | nil => simp
    | cons s r ihr =>
      have hs := hc s (List.mem_cons_self ..)
      have hr := ihr (fun t ht => hc t (List.mem_cons_of_mem s ht))
      simp only [List.length_cons, List.filter_cons]
      cases hlen : s.length with
      | zero => simp; omega
      | succ n =>
        cases n with
        | zero => simp; omega
        | succ m =>
          cases m with
          | zero => simp; omega
          | succ k => omega
  have hF0 : (F_missing.filter (fun S => S.length == 0)).length ≤ 1 := by
    have h0sub : ∀ S ∈ F_missing.filter (fun S => S.length == 0), S ∈ ([[]] : List (List α)) := by
      intro S hS
      have ⟨_, hlen⟩ := List.mem_filter.mp hS
      have h0 : S.length = 0 := by simpa using hlen
      have hnil : S = [] := List.eq_nil_of_length_eq_zero h0
      simp [hnil]
    have hle := nodup_inj_card_le _ [[]] id (hnodup.filter _) h0sub (fun _ _ _ _ h => h)
    simpa using hle
  have hF1 : (F_missing.filter (fun S => S.length == 1)).length ≤ M_y.length := by
    have h1 : (F_missing.filter (fun S => S.length == 1)).length ≤ (M_y.map (fun u => [u])).length := by
      refine nodup_inj_card_le _ (M_y.map (fun u => [u])) id (hnodup.filter _) ?_ (fun _ _ _ _ h => h)
      intro S hS
      have ⟨hSF, hlen⟩ := List.mem_filter.mp hS
      have h1 : S.length = 1 := by simpa using hlen
      cases S with
      | nil => simp at h1
      | cons u rest =>
        cases rest with
        | nil =>
          have hu : u ∈ M_y := hsub [u] hSF u (List.mem_cons_self ..)
          exact List.mem_map.mpr ⟨u, hu, rfl⟩
        | cons _ _ => simp at h1
    simpa using h1
  have htot := hpart F_missing hcard
  omega

/-- Alt-rejim 3b (Önek-Sonek Aralık Kaçınıcı Modeli, her `P + S = m_y ≥ 0` için):
    `F_idx ⊆ [0..P] × [0..S]` iken `|F_idx| ≤ 1 + (P + S) + |Q_cross|`. -/
theorem prefix_suffix_interval_avoider_closed (P S : Nat)
    (F_idx : List (Nat × Nat))
    (hnodup : F_idx.Nodup)
    (hbound : ∀ ps ∈ F_idx, ps.1 ≤ P ∧ ps.2 ≤ S) :
    F_idx.length ≤ 1 + (P + S) + (F_idx.filter (fun ps => decide (1 ≤ ps.1) && decide (1 ≤ ps.2))).length := by
  have hpart : ∀ (xs : List (Nat × Nat)),
      xs.length = (xs.filter (fun ps => ps.1 == 0 && ps.2 == 0)).length +
                  (xs.filter (fun ps => decide (1 ≤ ps.1) && (ps.2 == 0))).length +
                  (xs.filter (fun ps => (ps.1 == 0) && decide (1 ≤ ps.2))).length +
                  (xs.filter (fun ps => decide (1 ≤ ps.1) && decide (1 ≤ ps.2))).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons ps r ihr =>
      rcases ps with ⟨p, s⟩
      simp only [List.length_cons, List.filter_cons]
      cases p <;> cases s <;> simp <;> omega
  have h00 : (F_idx.filter (fun ps => ps.1 == 0 && ps.2 == 0)).length ≤ 1 := by
    have hle := nodup_inj_card_le (F_idx.filter (fun ps => ps.1 == 0 && ps.2 == 0)) [(0, 0)] id (hnodup.filter _) (by
      intro ⟨p, s⟩ h
      have ⟨_, hf⟩ := List.mem_filter.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hf
      simp [hf.1, hf.2]) (fun _ _ _ _ h => h)
    simpa using hle
  have hp0 : (F_idx.filter (fun ps => decide (1 ≤ ps.1) && (ps.2 == 0))).length ≤ P := by
    have hle := nodup_inj_card_le (F_idx.filter (fun ps => decide (1 ≤ ps.1) && (ps.2 == 0))) (List.range P) (fun ps => ps.1 - 1) (hnodup.filter _) (by
      intro ⟨p, s⟩ h
      have ⟨hF, hf⟩ := List.mem_filter.mp h
      have hb := hbound (p, s) hF
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      exact List.mem_range.mpr (by omega)) (by
      intro ⟨p1, s1⟩ h1 ⟨p2, s2⟩ h2 heq
      have ⟨_, hf1⟩ := List.mem_filter.mp h1
      have ⟨_, hf2⟩ := List.mem_filter.mp h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf1 hf2
      dsimp at heq
      have hp : p1 = p2 := by omega
      have hs : s1 = s2 := by omega
      rw [hp, hs])
    rw [List.length_range] at hle; exact hle
  have h0s : (F_idx.filter (fun ps => (ps.1 == 0) && decide (1 ≤ ps.2))).length ≤ S := by
    have hle := nodup_inj_card_le (F_idx.filter (fun ps => (ps.1 == 0) && decide (1 ≤ ps.2))) (List.range S) (fun ps => ps.2 - 1) (hnodup.filter _) (by
      intro ⟨p, s⟩ h
      have ⟨hF, hf⟩ := List.mem_filter.mp h
      have hb := hbound (p, s) hF
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
      exact List.mem_range.mpr (by omega)) (by
      intro ⟨p1, s1⟩ h1 ⟨p2, s2⟩ h2 heq
      have ⟨_, hf1⟩ := List.mem_filter.mp h1
      have ⟨_, hf2⟩ := List.mem_filter.mp h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf1 hf2
      dsimp at heq
      have hp : p1 = p2 := by omega
      have hs : s1 = s2 := by omega
      rw [hp, hs])
    rw [List.length_range] at hle; exact hle
  have htot := hpart F_idx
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

/-- BOŞLUK 3 İndirgeme Teoremi: Genel `|F_y| ≥ 2` rejiminde `|F| ≤ C(N, 2) + 1` sınırı,
    tek bir açık hedef eşitsizliğe (`hGap3`) indirgenir. -/
theorem bosluk3_conditional_assembly
    {N m_y P_x_star T_x_star Z_x_star K_x Q_diff D1_card F_y_card : Nat}
    (hN : 3 ≤ N)
    (hm_le : m_y ≤ N - 1)
    (hP : P_x_star ≤ N - 1 - m_y)
    (hT : T_x_star + K_x + Q_diff ≤ (N - 1) * (N - 2) / 2)
    (hZ : Z_x_star ≤ K_x + D1_card)
    (hGap3 : F_y_card + D1_card ≤ 1 + m_y + Q_diff) :
    P_x_star + T_x_star + Z_x_star + F_y_card ≤ N * (N - 1) / 2 + 1 := by
  have hchoose := choose2_pascal N (by omega)
  omega

#print axioms nodup_inj_card_le
#print axioms multi_avoider_window_min_bound
#print axioms small_missing_sets_closed
#print axioms prefix_suffix_interval_avoider_closed
#print axioms bosluk3_conditional_assembly

end Erdos272.Bosluk3
