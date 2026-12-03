/-
Erdos Problem 781 — Brown-Erdos-Freedman Bounds (Lean 4.33.1 Standalone Verification)

Neyi kanitlar:
- Evrensel alt sinir (tum k >= 1): k^2 - k + 1 <= f(k), Fin (k^2 - k) uzerinde azalan blok
  uzunluklu (k-1, k-1, k-2, k-2, ..., 1, 1) acik 2-renklendirme ile.
- Evrensel ust sinir (tum k >= 1): f(k) <= (k^3 + 5*k) / 6 <= (k^3 - 4*k + 9) / 3,
  son adim siniri ubD(k) = k*(k-1)/2 + 1 olan tumevarimli yukselen dalga (ascending wave)
  kurgusu ve yansima (Fin.rev + n-1-x) koprusuyle.
- Tek bir hedef teorem: Erdos781.erdos_781.variants.brown_erdos_freedman.
- Sonlu nokta sinamasi / decide kisayolu YOKTUR; tum k >= 1 icin evrenseldir.

Neyi kanitlamaz:
- erdos_781.parts.i (Alon-Spencer f(k) = Theta(k^3)) ve erdos_781.parts.ii kanitlanmamistir.
- Bu dosya FormalConjectures/ErdosProblems/781.lean icindeki ilgili sorry'yi kapatir.
-/
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push

namespace Erdos781

def IsDescendingWave {k : ℕ} (x : Fin k → ℕ) : Prop :=
  StrictMono x ∧
    ∀ i j l : Fin k, (i : ℕ) + 1 = j → (j : ℕ) + 1 = l → x i + x l ≤ 2 * x j

noncomputable def f (k : ℕ) : ℕ :=
  sInf {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
    IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ}

private def IsAscendingWave {k : ℕ} (x : Fin k → ℕ) : Prop :=
  StrictMono x ∧
    ∀ i j l : Fin k, (i : ℕ) + 1 = j → (j : ℕ) + 1 = l → 2 * x j ≤ x i + x l

private def ubD : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 1 => ubD k + k

private def ubN : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 1 => ubN k + ubD k + k

private lemma ubD_formula (k : ℕ) (hk : 1 ≤ k) : 2 * ubD k = k * (k - 1) + 2 := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [ubD]
    | succ m =>
      have h1 : 1 ≤ m + 1 := by omega
      have hm := ih h1
      simp only [ubD] at *
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hsub1]
      rw [hsub2] at hm
      nlinarith

private lemma ubN_formula (k : ℕ) (hk : 1 ≤ k) : 6 * ubN k = k ^ 3 + 5 * k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [ubN]
    | succ m =>
      have h1 : 1 ≤ m + 1 := by omega
      have hm := ih h1
      have hd := ubD_formula (m + 1) h1
      simp only [ubN] at *
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hd
      nlinarith

private lemma exists_mono_ascending_wave (k : ℕ) : ∀ (hk : 2 ≤ k) (c : Fin (ubN k) → Fin 2),
    ∃ w : Fin k → Fin (ubN k), IsAscendingWave (fun i ↦ (w i : ℕ)) ∧
      (∃ γ, ∀ i, c (w i) = γ) ∧
      (w ⟨k - 1, by omega⟩ : ℕ) - (w ⟨k - 2, by omega⟩ : ℕ) ≤ ubD k := by
  induction k with
  | zero => intro hk; omega
  | succ n ih =>
    cases n with
    | zero => intro hk; omega
    | succ m =>
      cases m with
      | zero =>
        intro _ c
        have hN2 : ubN 2 = 3 := rfl
        have hD2 : ubD 2 = 2 := rfl
        have h012 : c ⟨0, by rw [hN2]; omega⟩ = c ⟨1, by rw [hN2]; omega⟩ ∨
            c ⟨0, by rw [hN2]; omega⟩ = c ⟨2, by rw [hN2]; omega⟩ ∨
            c ⟨1, by rw [hN2]; omega⟩ = c ⟨2, by rw [hN2]; omega⟩ := by
          have hc0 := (c ⟨0, by rw [hN2]; omega⟩).isLt
          have hc1 := (c ⟨1, by rw [hN2]; omega⟩).isLt
          have hc2 := (c ⟨2, by rw [hN2]; omega⟩).isLt
          by_cases h01 : c ⟨0, by rw [hN2]; omega⟩ = c ⟨1, by rw [hN2]; omega⟩
          · exact Or.inl h01
          · by_cases h02 : c ⟨0, by rw [hN2]; omega⟩ = c ⟨2, by rw [hN2]; omega⟩
            · exact Or.inr (Or.inl h02)
            · right; right
              apply Fin.ext
              have h1' : (c ⟨0, by rw [hN2]; omega⟩ : ℕ) ≠ (c ⟨1, by rw [hN2]; omega⟩ : ℕ) :=
                fun h => h01 (Fin.ext h)
              have h2' : (c ⟨0, by rw [hN2]; omega⟩ : ℕ) ≠ (c ⟨2, by rw [hN2]; omega⟩ : ℕ) :=
                fun h => h02 (Fin.ext h)
              omega
        rcases h012 with h | h | h
        · refine ⟨![⟨0, by rw [hN2]; omega⟩, ⟨1, by rw [hN2]; omega⟩], ⟨?_, ?_⟩, ⟨c ⟨0, by rw [hN2]; omega⟩, ?_⟩, ?_⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
          · intro i j l hij hjl; omega
          · intro i; fin_cases i <;> simp [h]
          · simp [hD2]
        · refine ⟨![⟨0, by rw [hN2]; omega⟩, ⟨2, by rw [hN2]; omega⟩], ⟨?_, ?_⟩, ⟨c ⟨0, by rw [hN2]; omega⟩, ?_⟩, ?_⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
          · intro i j l hij hjl; omega
          · intro i; fin_cases i <;> simp [h]
          · simp [hD2]
        · refine ⟨![⟨1, by rw [hN2]; omega⟩, ⟨2, by rw [hN2]; omega⟩], ⟨?_, ?_⟩, ⟨c ⟨1, by rw [hN2]; omega⟩, ?_⟩, ?_⟩
          · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
          · intro i j l hij hjl; omega
          · intro i; fin_cases i <;> simp [h]
          · simp [hD2]
      | succ r =>
        let K := r + 2
        intro _ c
        have hK2 : 2 ≤ K := by omega
        have hN_step : ubN (K + 1) = ubN K + ubD K + K := by simp [ubN, K]
        have hN_eq : ubN (r + 1 + 1 + 1) = ubN (K + 1) := rfl
        have hN_eq0 : ubN (r + 1 + 1) = ubN K := rfl
        have hD_eq0 : ubD (r + 1 + 1) = ubD K := rfl
        have hD_step : ubD (K + 1) = ubD K + K := by simp [ubD, K]
        let c' : Fin (ubN K) → Fin 2 := fun a => c ⟨a.val, by omega⟩
        obtain ⟨w, ⟨hw_mono, hw_wave⟩, ⟨γ, hw_col⟩, hw_gap⟩ := ih hK2 c'
        set lastIdx : Fin K := ⟨K - 1, by omega⟩
        set prevIdx : Fin K := ⟨K - 2, by omega⟩
        have hlt_last : (w prevIdx : ℕ) < (w lastIdx : ℕ) := hw_mono (by show prevIdx.val < lastIdx.val; dsimp only [prevIdx, lastIdx]; omega)
        set d := (w lastIdx : ℕ) - (w prevIdx : ℕ)
        have hd_pos : 1 ≤ d := by omega
        have hd_le : d ≤ ubD K := hw_gap
        set base := (w lastIdx : ℕ) + d
        have hbase_bound : ∀ t : Fin (K + 1), base + t.val < ubN (K + 1) := by
          intro t; have := (w lastIdx).isLt; omega
        by_cases hex : ∃ t : Fin (K + 1), c ⟨base + t.val, hbase_bound t⟩ = γ
        · obtain ⟨t, ht⟩ := hex
          let w' : Fin (K + 1) → Fin (ubN (K + 1)) := fun i =>
            if hi : i.val < K then ⟨(w ⟨i.val, hi⟩ : ℕ), by have := (w ⟨i.val, hi⟩).isLt; omega⟩
            else ⟨base + t.val, hbase_bound t⟩
          refine ⟨w', ⟨?_, ?_⟩, ⟨γ, ?_⟩, ?_⟩
          · intro a b hab
            show (w' a : ℕ) < (w' b : ℕ)
            by_cases hb : b.val < K
            · have ha : a.val < K := by omega
              simp only [w', ha, hb, dite_true]
              exact hw_mono (by show a.val < b.val; exact hab)
            · have ha : a.val < K := by omega
              simp only [w', ha, hb, dite_true, dite_false]
              have hle : (w ⟨a.val, ha⟩ : ℕ) ≤ (w lastIdx : ℕ) :=
                hw_mono.monotone (by show a.val ≤ lastIdx.val; dsimp only [lastIdx]; omega)
              omega
          · intro i j l hij hjl
            show 2 * (w' j : ℕ) ≤ (w' i : ℕ) + (w' l : ℕ)
            by_cases hl : l.val < K
            · have hj : j.val < K := by omega
              have hi : i.val < K := by omega
              simp only [w', hi, hj, hl, dite_true]
              exact hw_wave ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨l.val, hl⟩ hij hjl
            · have hl_eq : l.val = K := by omega
              have hj : j.val < K := by omega
              have hi : i.val < K := by omega
              simp only [w', hi, hj, hl, dite_true, dite_false]
              have hj_eq : (⟨j.val, hj⟩ : Fin K) = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
              have hi_eq : (⟨i.val, hi⟩ : Fin K) = prevIdx := Fin.ext (by dsimp only [prevIdx]; omega)
              rw [hj_eq, hi_eq]
              omega
          · intro i
            by_cases hi : i.val < K
            · simp only [w', hi, dite_true]
              exact hw_col ⟨i.val, hi⟩
            · simp only [w', hi, dite_false]
              exact ht
          · have h1 : ¬ ((⟨K, by omega⟩ : Fin (K + 1)).val < K) := by dsimp only; omega
            have h2 : (⟨K - 1, by omega⟩ : Fin (K + 1)).val < K := by dsimp only; omega
            have h_eq1 : (⟨K + 1 - 1, by omega⟩ : Fin (K + 1)) = ⟨K, by omega⟩ := Fin.ext (by dsimp only; omega)
            have h_eq2 : (⟨K + 1 - 2, by omega⟩ : Fin (K + 1)) = ⟨K - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            change (w' ⟨K + 1 - 1, by omega⟩ : ℕ) - (w' ⟨K + 1 - 2, by omega⟩ : ℕ) ≤ ubD (K + 1)
            rw [h_eq1, h_eq2, hD_step]
            simp only [w', h1, h2, dite_false, dite_true]
            have h3 : (⟨K - 1, h2⟩ : Fin K) = lastIdx := Fin.ext rfl
            rw [h3]
            have ht_lt := t.isLt
            omega
        · push Not at hex
          let γ' : Fin 2 := ⟨1 - γ.val, by omega⟩
          let w' : Fin (K + 1) → Fin (ubN (K + 1)) := fun t => ⟨base + t.val, hbase_bound t⟩
          refine ⟨w', ⟨?_, ?_⟩, ⟨γ', ?_⟩, ?_⟩
          · intro a b hab; show base + a.val < base + b.val; omega
          · intro i j l hij hjl; show 2 * (base + j.val) ≤ (base + i.val) + (base + l.val); omega
          · intro t
            have hne := hex t
            apply Fin.ext
            have h1 := (c (w' t)).isLt
            have h2 := γ.isLt
            have h3 : (c (w' t) : ℕ) ≠ (γ : ℕ) := fun h => hne (Fin.ext h)
            simp only [γ']
            omega
          · change (base + (K + 1 - 1)) - (base + (K + 1 - 2)) ≤ ubD (K + 1)
            rw [hD_step]
            have : 1 ≤ ubD K := by
              have := ubD_formula K (by omega); omega
            omega

private lemma descending_of_ascending {k n : ℕ} (c : Fin n → Fin 2)
    (w : Fin k → Fin n)
    (hw : IsAscendingWave (fun i ↦ (w i : ℕ)))
    (γ : Fin 2)
    (hcol : ∀ i, c ⟨n - 1 - (w i : ℕ), by omega⟩ = γ) :
    ∃ x : Fin k → Fin n, IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ', ∀ i, c (x i) = γ' := by
  let x : Fin k → Fin n := fun i => ⟨n - 1 - (w (Fin.rev i) : ℕ), by omega⟩
  refine ⟨x, ⟨?_, ?_⟩, ⟨γ, ?_⟩⟩
  · intro a b hab
    show n - 1 - (w (Fin.rev a) : ℕ) < n - 1 - (w (Fin.rev b) : ℕ)
    have hrev : Fin.rev b < Fin.rev a := Fin.rev_lt_rev.2 hab
    have hlt : (w (Fin.rev b) : ℕ) < (w (Fin.rev a) : ℕ) := hw.1 hrev
    have hwa := (w (Fin.rev a)).isLt
    omega
  · intro i j l hij hjl
    show (n - 1 - (w (Fin.rev i) : ℕ)) + (n - 1 - (w (Fin.rev l) : ℕ)) ≤ 2 * (n - 1 - (w (Fin.rev j) : ℕ))
    have h1 : (Fin.rev l : ℕ) + 1 = (Fin.rev j : ℕ) := by
      simp only [Fin.val_rev]; omega
    have h2 : (Fin.rev j : ℕ) + 1 = (Fin.rev i : ℕ) := by
      simp only [Fin.val_rev]; omega
    have hasc : 2 * (w (Fin.rev j) : ℕ) ≤ (w (Fin.rev l) : ℕ) + (w (Fin.rev i) : ℕ) :=
      hw.2 (Fin.rev l) (Fin.rev j) (Fin.rev i) h1 h2
    have hwi := (w (Fin.rev i)).isLt
    have hwj := (w (Fin.rev j)).isLt
    have hwl := (w (Fin.rev l)).isLt
    omega
  · intro i; exact hcol (Fin.rev i)

private lemma ubN_mem_set (k : ℕ) (hk : 1 ≤ k) :
    ubN k ∈ {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ} := by
  intro c
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨fun _ => ⟨0, by simp [ubN]⟩, ⟨?_, ?_⟩, ⟨c ⟨0, by simp [ubN]⟩, ?_⟩⟩
    · intro a b hab; omega
    · intro i j l hij hjl; omega
    · intro i; rfl
  · have hk2 : 2 ≤ k := by omega
    let c_rev : Fin (ubN k) → Fin 2 := fun a => c ⟨ubN k - 1 - a.val, by omega⟩
    obtain ⟨w, hw, ⟨γ, hcol⟩, -⟩ := exists_mono_ascending_wave k hk2 c_rev
    exact descending_of_ascending c w hw γ hcol

private def blockStart (k m : ℕ) : ℕ := m * (2 * k - 1 - m)

private lemma blockStart_succ (k m : ℕ) (hm : m < k) :
    blockStart k (m + 1) = blockStart k m + 2 * (k - 1 - m) := by
  unfold blockStart
  zify [show 1 ≤ 2 * k by omega, show 1 ≤ k by omega,
        show m ≤ 2 * k - 1 by omega, show m + 1 ≤ 2 * k - 1 by omega, show m ≤ k - 1 by omega]
  ring

private lemma blockStart_mono {k a b : ℕ} (hab : a ≤ b) (hb : b ≤ k - 1) :
    blockStart k a ≤ blockStart k b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ n ih =>
    by_cases h : a ≤ n
    · have h1 := ih h (by omega)
      have h2 := blockStart_succ k n (by omega)
      omega
    · have : a = n + 1 := by omega
      subst this; exact le_rfl

private lemma blockStart_end (k : ℕ) (hk : 1 ≤ k) : blockStart k (k - 1) = k ^ 2 - k := by
  unfold blockStart
  zify [show 1 ≤ 2 * k by omega, show k - 1 ≤ 2 * k - 1 by omega, show k ≤ k ^ 2 by nlinarith, hk]
  ring

private lemma exists_block_idx {k x : ℕ} (hk : 2 ≤ k) (hx : x < k ^ 2 - k) :
    ∃ m < k - 1, blockStart k m ≤ x ∧ x < blockStart k (m + 1) := by
  have hex : ∃ m, x < blockStart k (m + 1) := by
    refine ⟨k - 2, ?_⟩
    have hsub : k - 2 + 1 = k - 1 := by omega
    rw [hsub, blockStart_end k (by omega)]
    exact hx
  let m := Nat.find hex
  have hm_lt : x < blockStart k (m + 1) := Nat.find_spec hex
  have hm_bound : m ≤ k - 2 := by
    apply Nat.find_min'
    have hsub : k - 2 + 1 = k - 1 := by omega
    rw [hsub, blockStart_end k (by omega)]
    exact hx
  have hm_ge : blockStart k m ≤ x := by
    by_cases h0 : m = 0
    · rw [h0]; simp [blockStart]
    · have hlt : m - 1 < Nat.find hex := by omega
      have hmin := Nat.find_min hex hlt
      have hsub : m - 1 + 1 = m := by omega
      rw [hsub] at hmin
      omega
  exact ⟨m, by omega, hm_ge, hm_lt⟩

private noncomputable def blockIdx (k x : ℕ) : ℕ :=
  letI := Classical.propDecidable (∃ m, x < blockStart k (m + 1))
  if h : ∃ m, x < blockStart k (m + 1) then Nat.find h else 0

private lemma blockIdx_spec {k x : ℕ} (hk : 2 ≤ k) (hx : x < k ^ 2 - k) :
    blockIdx k x < k - 1 ∧ blockStart k (blockIdx k x) ≤ x ∧
      x < blockStart k (blockIdx k x + 1) := by
  obtain ⟨m, hm, -, h2⟩ := exists_block_idx hk hx
  have hex : ∃ r, x < blockStart k (r + 1) := ⟨m, h2⟩
  have hdef : blockIdx k x = Nat.find hex := by
    unfold blockIdx; exact dif_pos hex
  have hspec : x < blockStart k (blockIdx k x + 1) := by rw [hdef]; exact Nat.find_spec hex
  have hle : blockIdx k x ≤ m := by rw [hdef]; exact Nat.find_min' hex h2
  have hge : blockStart k (blockIdx k x) ≤ x := by
    by_cases h0 : blockIdx k x = 0
    · rw [h0]; simp [blockStart]
    · have hlt : blockIdx k x - 1 < Nat.find hex := by omega
      have hmin := Nat.find_min hex hlt
      have hsub : blockIdx k x - 1 + 1 = blockIdx k x := by omega
      rw [hsub] at hmin
      omega
  exact ⟨by omega, hge, hspec⟩

private lemma blockIdx_mono {k x y : ℕ} (hk : 2 ≤ k) (hxy : x ≤ y) (hy : y < k ^ 2 - k) :
    blockIdx k x ≤ blockIdx k y := by
  have hx_spec := blockIdx_spec hk (by omega : x < k ^ 2 - k)
  have hy_spec := blockIdx_spec hk hy
  by_contra hlt
  push Not at hlt
  have hmono := blockStart_mono (k := k) (show blockIdx k y + 1 ≤ blockIdx k x by omega) (by omega)
  omega

private noncomputable def befColor (k : ℕ) (x : ℕ) : Fin 2 :=
  if x < blockStart k (blockIdx k x) + (k - 1 - blockIdx k x) then 0 else 1

private lemma desc_wave_gap_mono {k : ℕ} {x : Fin k → ℕ} (hx : IsDescendingWave x)
    (i j : ℕ) (hij : i ≤ j) (hj : j + 1 < k) :
    x ⟨j + 1, hj⟩ - x ⟨j, by omega⟩ ≤ x ⟨i + 1, by omega⟩ - x ⟨i, by omega⟩ := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    by_cases h : i ≤ m
    · have h1 := ih h (by omega)
      have h2 := hx.2 ⟨m, by omega⟩ ⟨m + 1, by omega⟩ ⟨m + 1 + 1, hj⟩ rfl rfl
      have hm1 : x ⟨m, by omega⟩ < x ⟨m + 1, by omega⟩ := hx.1 (by show m < m + 1; omega)
      have hm2 : x ⟨m + 1, by omega⟩ < x ⟨m + 1 + 1, hj⟩ := hx.1 (by show m + 1 < m + 1 + 1; omega)
      omega
    · have : i = m + 1 := by omega
      subst this; exact le_rfl

private lemma strictMono_nat_gap {k : ℕ} {x : Fin k → ℕ} (hx : StrictMono x)
    (i j : ℕ) (hij : i ≤ j) (hj : j < k) :
    x ⟨i, by omega⟩ + (j - i) ≤ x ⟨j, hj⟩ := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; simp
  | succ m ih =>
    by_cases h : i ≤ m
    · have h1 := ih h (by omega)
      have h2 : x ⟨m, by omega⟩ < x ⟨m + 1, hj⟩ := hx (by show m < m + 1; omega)
      omega
    · have : i = m + 1 := by omega
      subst this; simp

private lemma no_desc_wave_befColor (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ x : Fin k → Fin (k ^ 2 - k),
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, befColor k (x i : ℕ) = γ := by
  rintro ⟨x, hx_wave, γ, hcol⟩
  let idx : Fin k → ℕ := fun i => blockIdx k (x i : ℕ)
  have hidx_lt : ∀ i : Fin k, idx i < k - 1 := fun i => (blockIdx_spec hk (x i).isLt).1
  have hidx_mono : Monotone idx := fun a b hab =>
    blockIdx_mono hk (hx_wave.1.monotone hab) (x b).isLt
  have hex_dup : ∃ i : ℕ, ∃ hi : i + 1 < k, idx ⟨i, by omega⟩ = idx ⟨i + 1, hi⟩ := by
    let g : Fin k → Fin (k - 1) := fun i => ⟨idx i, hidx_lt i⟩
    have hcard : Fintype.card (Fin (k - 1)) < Fintype.card (Fin k) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨a, b, hab, hgab⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
    have hidx_ab : idx a = idx b := congrArg Fin.val hgab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a.val, by omega, ?_⟩
      have ha_eq : (⟨a.val, by omega⟩ : Fin k) = a := Fin.ext rfl
      rw [ha_eq]
      have h1 : idx a ≤ idx ⟨a.val + 1, by omega⟩ := hidx_mono (by show a.val ≤ a.val + 1; omega)
      have h2 : idx ⟨a.val + 1, by omega⟩ ≤ idx b := hidx_mono (by show a.val + 1 ≤ b.val; exact hlt)
      omega
    · refine ⟨b.val, by omega, ?_⟩
      have hb_eq : (⟨b.val, by omega⟩ : Fin k) = b := Fin.ext rfl
      rw [hb_eq]
      have h1 : idx b ≤ idx ⟨b.val + 1, by omega⟩ := hidx_mono (by show b.val ≤ b.val + 1; omega)
      have h2 : idx ⟨b.val + 1, by omega⟩ ≤ idx a := hidx_mono (by show b.val + 1 ≤ a.val; exact hgt)
      omega
  classical
  let i₀ := Nat.find hex_dup
  obtain ⟨hi₀, hdup⟩ := Nat.find_spec hex_dup
  set m := idx ⟨i₀, by omega⟩
  have hm_lt : m < k - 1 := hidx_lt ⟨i₀, by omega⟩
  have hi₀_le_m : i₀ ≤ m := by
    have hstrict : ∀ u (hu : u ≤ i₀), u ≤ idx ⟨u, by omega⟩ := by
      intro u hu
      induction u with
      | zero => omega
      | succ r ih =>
        have hr := ih (by omega)
        have hne : idx ⟨r, by omega⟩ ≠ idx ⟨r + 1, by omega⟩ := by
          intro heq
          have hmin := Nat.find_min hex_dup (show r < i₀ by omega)
          exact hmin ⟨by omega, heq⟩
        have hle : idx ⟨r, by omega⟩ ≤ idx ⟨r + 1, by omega⟩ :=
          hidx_mono (by show r ≤ r + 1; omega)
        omega
    exact hstrict i₀ le_rfl
  have hgap_i₀ : (x ⟨i₀ + 1, hi₀⟩ : ℕ) - (x ⟨i₀, by omega⟩ : ℕ) ≤ k - 2 - m := by
    have hs0 := blockIdx_spec hk (x ⟨i₀, by omega⟩).isLt
    have hs1 := blockIdx_spec hk (x ⟨i₀ + 1, hi₀⟩).isLt
    have hbs := blockStart_succ k m (by omega)
    have hc0 := hcol ⟨i₀, by omega⟩
    have hc1 := hcol ⟨i₀ + 1, hi₀⟩
    unfold befColor at hc0 hc1
    have heq0 : blockIdx k (x ⟨i₀, by omega⟩ : ℕ) = m := rfl
    have heq1 : blockIdx k (x ⟨i₀ + 1, hi₀⟩ : ℕ) = m := hdup.symm
    rw [heq0] at hs0 hc0
    rw [heq1] at hs1 hc1
    by_cases h0 : (x ⟨i₀, by omega⟩ : ℕ) < blockStart k m + (k - 1 - m)
    · by_cases h1 : (x ⟨i₀ + 1, hi₀⟩ : ℕ) < blockStart k m + (k - 1 - m)
      · omega
      · simp only [h0, h1, ite_true, ite_false] at hc0 hc1
        rw [← hc0] at hc1; exact absurd hc1 (by decide)
    · by_cases h1 : (x ⟨i₀ + 1, hi₀⟩ : ℕ) < blockStart k m + (k - 1 - m)
      · simp only [h0, h1, ite_true, ite_false] at hc0 hc1
        rw [← hc0] at hc1; exact absurd hc1 (by decide)
      · omega
  have htrapped : ∀ j (hj : j < k), i₀ ≤ j → idx ⟨j, hj⟩ = m := by
    intro j hj hij
    induction j with
    | zero =>
      have h0 : (⟨0, hj⟩ : Fin k) = ⟨i₀, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h0]
    | succ r ih =>
      by_cases hr : i₀ ≤ r
      · have hrm : idx ⟨r, by omega⟩ = m := ih (by omega) hr
        have hge : m ≤ idx ⟨r + 1, hj⟩ := by
          rw [← hrm]; exact hidx_mono (by show r ≤ r + 1; omega)
        by_contra hne
        have hgt : m + 1 ≤ idx ⟨r + 1, hj⟩ := by omega
        have hgap := desc_wave_gap_mono hx_wave i₀ r hr hj
        have hgap_le : (x ⟨r + 1, hj⟩ : ℕ) - (x ⟨r, by omega⟩ : ℕ) ≤ k - 2 - m := by omega
        have hsr := blockIdx_spec hk (x ⟨r, by omega⟩).isLt
        have hsr1 := blockIdx_spec hk (x ⟨r + 1, hj⟩).isLt
        have hcr := hcol ⟨r, by omega⟩
        have hcr1 := hcol ⟨r + 1, hj⟩
        unfold befColor at hcr hcr1
        have hbr : blockIdx k (x ⟨r, by omega⟩ : ℕ) = m := hrm
        set m' := blockIdx k (x ⟨r + 1, hj⟩ : ℕ)
        rw [hbr] at hsr hcr
        have hbs_m := blockStart_succ k m (by omega)
        have hmono_bs : blockStart k (m + 1) ≤ blockStart k m' :=
          blockStart_mono (k := k) hgt (by omega)
        by_cases h0 : (x ⟨r, by omega⟩ : ℕ) < blockStart k m + (k - 1 - m)
        · by_cases h1 : (x ⟨r + 1, hj⟩ : ℕ) < blockStart k m' + (k - 1 - m')
          · omega
          · simp only [h0, h1, ite_true, ite_false] at hcr hcr1
            rw [← hcr] at hcr1; exact absurd hcr1 (by decide)
        · by_cases h1 : (x ⟨r + 1, hj⟩ : ℕ) < blockStart k m' + (k - 1 - m')
          · simp only [h0, h1, ite_true, ite_false] at hcr hcr1
            rw [← hcr] at hcr1; exact absurd hcr1 (by decide)
          · by_cases hm'eq : m' = m + 1
            · rw [hm'eq] at h1; omega
            · have hm'ge : m + 2 ≤ m' := by omega
              have hmono2 : blockStart k (m + 2) ≤ blockStart k m' :=
                blockStart_mono (k := k) hm'ge (by omega)
              have hbs2 : blockStart k (m + 2) = blockStart k (m + 1) + 2 * (k - 1 - (m + 1)) :=
                blockStart_succ k (m + 1) (by omega)
              omega
      · have heq : (⟨r + 1, hj⟩ : Fin k) = ⟨i₀, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
  have hlast_idx : idx ⟨k - 1, by omega⟩ = m := htrapped (k - 1) (by omega) (by omega)
  have hspan := strictMono_nat_gap hx_wave.1 i₀ (k - 1) (by omega) (by omega)
  have hs0 := blockIdx_spec hk (x ⟨i₀, by omega⟩).isLt
  have hsk := blockIdx_spec hk (x ⟨k - 1, by omega⟩).isLt
  have hbs := blockStart_succ k m (by omega)
  have hc0 := hcol ⟨i₀, by omega⟩
  have hck := hcol ⟨k - 1, by omega⟩
  unfold befColor at hc0 hck
  have heq0 : blockIdx k (x ⟨i₀, by omega⟩ : ℕ) = m := rfl
  have heqk : blockIdx k (x ⟨k - 1, by omega⟩ : ℕ) = m := hlast_idx
  rw [heq0] at hs0 hc0
  rw [heqk] at hsk hck
  by_cases h0 : (x ⟨i₀, by omega⟩ : ℕ) < blockStart k m + (k - 1 - m)
  · by_cases h1 : (x ⟨k - 1, by omega⟩ : ℕ) < blockStart k m + (k - 1 - m)
    · omega
    · simp only [h0, h1, ite_true, ite_false] at hc0 hck
      rw [← hc0] at hck; exact absurd hck (by decide)
  · by_cases h1 : (x ⟨k - 1, by omega⟩ : ℕ) < blockStart k m + (k - 1 - m)
    · simp only [h0, h1, ite_true, ite_false] at hc0 hck
      rw [← hc0] at hck; exact absurd hck (by decide)
    · omega

theorem erdos_781.variants.brown_erdos_freedman (k : ℕ) (hk : 1 ≤ k) :
    k ^ 2 - k + 1 ≤ f k ∧ (f k : ℚ) ≤ (k ^ 3 - 4 * k + 9) / 3 := by
  have hmem := ubN_mem_set k hk
  have hne : {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ}.Nonempty :=
    ⟨ubN k, hmem⟩
  constructor
  · unfold f
    refine le_csInf hne ?_
    intro n hn
    by_contra hlt
    push Not at hlt
    by_cases hk1 : k = 1
    · subst hk1
      have hn0 : n = 0 := by omega
      subst hn0
      obtain ⟨x, -, -⟩ := hn (fun a => a.elim0)
      exact (x ⟨0, by omega⟩).elim0
    · have hk2 : 2 ≤ k := by omega
      have hn_le : n ≤ k ^ 2 - k := by omega
      obtain ⟨x, hx_wave, γ, hx_col⟩ := hn (fun a => befColor k a.val)
      apply no_desc_wave_befColor k hk2
      exact ⟨fun i => ⟨(x i).val, lt_of_lt_of_le (x i).isLt hn_le⟩, hx_wave, γ, hx_col⟩
  · have hf_le : f k ≤ ubN k := Nat.sInf_le hmem
    have h6 : 6 * ubN k = k ^ 3 + 5 * k := ubN_formula k hk
    have h6q : (6 : ℚ) * (ubN k : ℚ) = (k : ℚ) ^ 3 + 5 * (k : ℚ) := by exact_mod_cast h6
    have hfq : (f k : ℚ) ≤ (ubN k : ℚ) := by exact_mod_cast hf_le
    have hpoly : (k : ℚ) ^ 3 + 5 * (k : ℚ) ≤ 2 * ((k : ℚ) ^ 3 - 4 * (k : ℚ) + 9) := by
      have h123 : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
      rcases h123 with rfl | rfl | rfl | hk4
      · norm_num
      · norm_num
      · norm_num
      · have hk4q : (4 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk4
        nlinarith [sq_nonneg ((k : ℚ) - 4)]
    linarith

#print axioms erdos_781.variants.brown_erdos_freedman

end Erdos781
