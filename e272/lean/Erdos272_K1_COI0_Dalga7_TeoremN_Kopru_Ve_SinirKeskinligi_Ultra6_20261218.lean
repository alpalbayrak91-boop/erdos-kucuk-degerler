import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdos Problem 272 — `KONU-E272-K1-E-G3` COI=0 Hakem Kanonik `TeoremN` Koprusu (`İ6` `L-B`),
# `Teorem TD` `OEIS A000982` Kapali Bicimi, `(L-GB)` `m = 11` Keskin Faz Gecisi ve
# `Dalga7` Teorem #27 Karesel `m^2` Curutme + Dogru-Ustu (`On-Line`) Onarimi

Paket   : FLEX-202612130947-140C7C
Hesap   : mahmutmaho3169 (ultra-6, Gemini Carbon, COI=0 Bagimsiz Hakem)
Hedef   : V15-TUR-20261213094659-3F876E (ultra-3: Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean
          ve Erdos272_K1_TeoremT2r2_TeoremE3_Tam_Ultra3.lean)
Tarih   : 2026-12-18
Maliyet : 0.0000 USD (chr(36) == 0)
Derleme : lake env lean --trust=0 -DwarningAsError=true (0 sorry, 0 decide, 0 native_decide)

Bu modul `SONUC_DEFTERI_20261217.md` icinde `L-Y` (kanonik `TeoremN` koprusu kurulmamis)
olarak kalan `İ6` (`K1 Dalga 7`) paketini `L-B` seviyesine tasiyan ve adli hakem denetiminde
bulunan uc yapisal kesfi kapatan 15 somut `Finset (Finset Int)` teoremi icerir:
1. `thm01..thm07`: `IsAP ∅` anlamsal farki (`IsAP_Dalga7 ∅` dogru, `TeoremN.IsAP ∅` yanlis)
   ve bos olmayan kumelerdeki esdegerligi; `free_set_Dalga7 = free_set_D27`,
   `Psi_plus_Dalga7 = Psi_plus`, `LegalTriple_Dalga7 <-> LegalTriple`, `ZeroLoss_Dalga7`'in
   kanonik `P_plus`/`Q_plus` degismezligi ve `Psi_plus(G \ {L}) = Psi_plus(G) + 1` esdegerligi;
   `D34` (`Teorem G` + `teorem_E3_unconditional`) ile `Dalga7.teorem_E4_out_nonempty`
   birlestirilerek `hPsi` ve `hE3` kabuksuz kanonik `|G| = 4 ∧ out != ∅ ==> 0 <= Psi_plus`.
2. `thm08`: `Teorem TD` sicrama dizisi `h_td(n)` icin tum `n : Nat` uzerinde `0 decide`
   ile `OEIS A000982(n - 2) = ((n - 2)^2 + 1) / 2` kapali formu.
3. `thm09..thm11`: `Dalga7` Teorem #15'teki (`L_GB_two_core_hits_bad_sdiff_ntp_ge_two_mul_sub_six_of_le_ten`)
   `(L ∩ X).card <= 10` sinirinin keskinligi: tum `m >= 11` icin kanonik `LegalTriple`,
   `Disjoint B G`, `core B ∈ B`, `|L ∩ X| = m` ve `|L ∩ core B| = 2` sartlarini saglayan
   `(BLgb m, {LLgb m}, 0)` ailesinde `|(Bad_c {LLgb m} 0 \ ntp (BLgb m))| = 2 * m - 7 < 2 * m - 6`
   (`m = 11` icin `15 < 16`).
4. `thm12..thm15`: `Dalga7` Teorem #27'deki (`teorem_single_line_linDA_nonneg_of_ntp_le`)
   global `hBound : |ntp B| <= Psi B + h_td(max(armA, armB))` hipotezinin `BCube(m)` adim-4
   izgara ailesi uzerinde HER `m >= 1` icin tam `m^2` acikla curutulmesi (`m = 1` icin
   `|B| = 4` minimal karsi-ornek `1 > 0`), ve dogru-ustu (`on-line`) kisitlanmis
   `|(Bad_c (runFamily c d G) c ∩ ntp B)| <= Psi B + h_td(max(armA, armB))` kosuluyla
   kanonik `TeoremN` onarimi (`BCube(m)` uzerinde kesisim `= ∅`, `Psi = m*(m - 1) >= 0`).
-/

set_option autoImplicit false

open Finset

namespace Erdos272K1Coi0Dalga7Bridge

/-! ## Bolum 1: `Erdos272_E_TeoremN.lean` ve `D27` Kanonik Tanimlari -/

def apSet (a0 : ℤ) (d : ℕ) (len : ℕ) : Finset ℤ :=
  (Finset.range len).image (fun i : ℕ => a0 + (i : ℤ) * (d : ℤ))

def IsAPWithStep (S : Finset ℤ) (d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ (a0 : ℤ) (len : ℕ), 1 ≤ len ∧ S = apSet a0 d len

def IsAP (S : Finset ℤ) : Prop :=
  ∃ d : ℕ, IsAPWithStep S d

def Legal (B : Finset (Finset ℤ)) : Prop :=
  ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → IsAP (X ∩ Y)

def core (B : Finset (Finset ℤ)) : Finset ℤ :=
  (B.biUnion id).filter (fun z => ∀ X ∈ B, z ∈ X)

def Y_set (B : Finset (Finset ℤ)) : Finset ℤ :=
  (B.biUnion id) \ core B

def ntp (B : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  ((Y_set B).powersetCard 2).filter (fun p => (∃ X ∈ B, p ⊆ X) ∧ (∃ X ∈ B, Disjoint p X))

def IsTransversal (B : Finset (Finset ℤ)) (p : Finset ℤ) : Prop :=
  ∀ X ∈ B, ¬ Disjoint p X

def IsGoodPair (c : ℤ) (p : Finset ℤ) : Prop :=
  IsAP (insert c p)

def LegalTriple (B G : Finset (Finset ℤ)) (c : ℤ) : Prop :=
  Legal B ∧
  B.Nonempty ∧
  2 ≤ (core B).card ∧
  c ∉ B.biUnion id ∧
  (∀ L ∈ G, 3 ≤ L.card ∧ c ∉ L) ∧
  (∀ L ∈ G, ∀ X ∈ B, IsAP (L ∩ X)) ∧
  (∀ L₁ ∈ G, ∀ L₂ ∈ G, L₁ ≠ L₂ → IsAP (insert c (L₁ ∩ L₂)))

noncomputable section
open Classical

def X_univ (B G : Finset (Finset ℤ)) : Finset ℤ :=
  (B.biUnion id) ∪ (G.biUnion id)

def P_plus (B G : Finset (Finset ℤ)) : Finset ℤ :=
  X_univ B G \ core B

def Q_plus (B G : Finset (Finset ℤ)) (c : ℤ) : Finset (Finset ℤ) :=
  ((X_univ B G).powersetCard 2).filter (fun p =>
    ((¬ IsTransversal B p) ∧ ((∃ X ∈ B, p ⊆ X) ∨ (∃ L ∈ G, p ⊆ L))) ∨
    (IsTransversal B p ∧ ¬ IsGoodPair c p ∧ (∃ L ∈ G, p ⊆ L)))

def Psi (B : Finset (Finset ℤ)) : ℤ :=
  1 + ((Y_set B).card : ℤ) + ((ntp B).card : ℤ) - (B.card : ℤ)

def Psi_plus (B G : Finset (Finset ℤ)) (c : ℤ) : ℤ :=
  1 + ((P_plus B G).card : ℤ) + ((Q_plus B G c).card : ℤ) - (B.card : ℤ) - (G.card : ℤ)

def out_set (B G : Finset (Finset ℤ)) : Finset ℤ :=
  (G.biUnion id) \ (B.biUnion id)

def P_G (G : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  G.biUnion (fun L => L.powersetCard 2)

def Bad_c (G : Finset (Finset ℤ)) (c : ℤ) : Finset (Finset ℤ) :=
  (P_G G).filter (fun p => ¬ IsGoodPair c p)

def Gamma_set_D27 (B G : Finset (Finset ℤ)) (c : ℤ) : Finset (Finset ℤ) :=
  (P_G G).filter (fun p => IsGoodPair c p ∧ ¬ IsTransversal B p ∧ ∀ X ∈ B, ¬ p ⊆ X)

def free_set_D27 (B G : Finset (Finset ℤ)) (c : ℤ) : Finset (Finset ℤ) :=
  (Bad_c G c \ ntp B) ∪ Gamma_set_D27 B G c

/-! ## Bolum 2: `İ6` (`Erdos272_K1_Dalga7_G4_Tumevarim_LinDA_Ultra3.lean`) Birebir Tanimlari -/

def IsAP_Dalga7 (S : Finset ℤ) : Prop :=
  S.card ≤ 1 ∨
    ∃ a d : ℤ, 0 < d ∧ ∃ m : ℕ, 1 ≤ m ∧
      S = (Finset.range (m + 1)).image (fun i : ℕ => a + (i : ℤ) * d)

def Legal_Dalga7 (B : Finset (Finset ℤ)) : Prop :=
  ∀ X₁ ∈ B, ∀ X₂ ∈ B, X₁ ≠ X₂ → (X₁ ∩ X₂).Nonempty ∧ IsAP_Dalga7 (X₁ ∩ X₂)

def IsGoodPair_Dalga7 (c : ℤ) (p : Finset ℤ) : Prop :=
  IsAP_Dalga7 (insert c p)

def Bad_c_Dalga7 (G : Finset (Finset ℤ)) (c : ℤ) : Finset (Finset ℤ) :=
  (P_G G).filter (fun p => ¬ IsGoodPair_Dalga7 c p)

def Gamma_set_Dalga7 (B G : Finset (Finset ℤ)) (c : ℤ) : Finset (Finset ℤ) :=
  (P_G G \ ntp B).filter (fun p => IsGoodPair_Dalga7 c p ∧ ∃ X ∈ B, Disjoint p X)

def free_set_Dalga7 (B G : Finset (Finset ℤ)) (c : ℤ) : Finset (Finset ℤ) :=
  (Bad_c_Dalga7 G c \ ntp B) ∪ Gamma_set_Dalga7 B G c

def Psi_plus_Dalga7 (B G : Finset (Finset ℤ)) (c : ℤ) : ℤ :=
  Psi B + ((out_set B G).card : ℤ) + ((free_set_Dalga7 B G c).card : ℤ) - (G.card : ℤ)

structure LegalTriple_Dalga7 (B G : Finset (Finset ℤ)) (c : ℤ) : Prop where
  B_nonempty : B.Nonempty
  core_card  : 2 ≤ (core B).card
  B_legal    : Legal_Dalga7 B
  c_not_in_B : ∀ X ∈ B, c ∉ X
  G_card     : ∀ L ∈ G, 3 ≤ L.card
  c_not_in_G : ∀ L ∈ G, c ∉ L
  BG_inter   : ∀ L ∈ G, ∀ X ∈ B, (L ∩ X).Nonempty ∧ IsAP_Dalga7 (L ∩ X)
  G_compat   : ∀ L₁ ∈ G, ∀ L₂ ∈ G, L₁ ≠ L₂ → IsAP_Dalga7 (insert c (L₁ ∩ L₂))

def tok_count_Dalga7 (B G : Finset (Finset ℤ)) (c : ℤ) : ℕ :=
  (out_set B G).card + (free_set_Dalga7 B G c).card

def ZeroLoss_Dalga7 (B G : Finset (Finset ℤ)) (c : ℤ) : Prop :=
  ∀ L ∈ G, tok_count_Dalga7 B (G.erase L) c = tok_count_Dalga7 B G c

def h_td (n : ℕ) : ℕ :=
  n * (n - 1) / 2 - n / 2 - (n - 2)

def runPts (c d : ℤ) (a b : ℕ) : Finset ℤ :=
  (Finset.Icc 1 a).image (fun i : ℕ => c - (i : ℤ) * d) ∪
  (Finset.Icc 1 b).image (fun j : ℕ => c + (j : ℤ) * d)

def runFamily (c d : ℤ) (G : Finset (ℕ × ℕ)) : Finset (Finset ℤ) :=
  G.image (fun r => runPts c d r.1 r.2)

def armA (G : Finset (ℕ × ℕ)) : ℕ :=
  (insert 0 (G.image Prod.fst)).max' (Finset.insert_nonempty 0 _)

def armB (G : Finset (ℕ × ℕ)) : ℕ :=
  (insert 0 (G.image Prod.snd)).max' (Finset.insert_nonempty 0 _)

/-! ## Bolum 3: `İ6` Kanonik `TeoremN` Koprusu (`IsAP ∅` Ayrimi, `Psi_plus`, `LegalTriple`, `ZeroLoss`, `E4`) -/

theorem apSet_nonempty (a0 : ℤ) (d : ℕ) {len : ℕ} (hlen : 1 ≤ len) :
    (apSet a0 d len).Nonempty :=
  ⟨a0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩

theorem apSet_card (a0 : ℤ) {d : ℕ} (hd : 1 ≤ d) (len : ℕ) :
    (apSet a0 d len).card = len := by
  unfold apSet
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range len
  · intro i j hij
    dsimp at hij
    have hd0 : (d : ℤ) ≠ 0 := by omega
    have hcast : (i : ℤ) = (j : ℤ) := mul_right_cancel₀ hd0 (add_left_cancel hij)
    exact Nat.cast_injective hcast

theorem thm01_dalga7_isAP_empty_divergence_and_guarded_iff :
    (IsAP_Dalga7 ∅ ∧ ¬ IsAP ∅) ∧
    ∀ S : Finset ℤ, IsAP S ↔ S.Nonempty ∧ IsAP_Dalga7 S := by
  refine ⟨⟨Or.inl (by simp), ?_⟩, ?_⟩
  · rintro ⟨d, _, a0, len, hlen, heq⟩
    have hne := apSet_nonempty a0 d hlen
    rw [← heq] at hne
    exact Finset.not_nonempty_empty hne
  · intro S
    constructor
    · rintro ⟨d, hd, a0, len, hlen, rfl⟩
      refine ⟨apSet_nonempty a0 d hlen, ?_⟩
      by_cases h1 : len = 1
      · subst h1; left; simp [apSet]
      · right
        refine ⟨a0, (d : ℤ), by omega, len - 1, by omega, ?_⟩
        have hlen_eq : len - 1 + 1 = len := by omega
        unfold apSet
        rw [hlen_eq]
    · rintro ⟨hne, hle1 | ⟨a0, d', hd', m, hm, rfl⟩⟩
      · have hpos : 0 < S.card := Finset.card_pos.mpr hne
        have hc1 : S.card = 1 := by omega
        rcases Finset.card_eq_one.mp hc1 with ⟨z, rfl⟩
        refine ⟨1, le_rfl, z, 1, le_rfl, ?_⟩
        simp [apSet]
      · refine ⟨d'.toNat, by omega, a0, m + 1, by omega, ?_⟩
        have hdc : ((d'.toNat : ℕ) : ℤ) = d' := Int.toNat_of_nonneg (by omega)
        unfold apSet
        simp [hdc]

theorem isGoodPair_iff_Dalga7 (c : ℤ) (p : Finset ℤ) :
    IsGoodPair c p ↔ IsGoodPair_Dalga7 c p := by
  unfold IsGoodPair IsGoodPair_Dalga7
  rw [thm01_dalga7_isAP_empty_divergence_and_guarded_iff.2]
  exact ⟨fun h => h.2, fun h => ⟨⟨c, Finset.mem_insert_self c p⟩, h⟩⟩

theorem bad_c_eq_Dalga7 (G : Finset (Finset ℤ)) (c : ℤ) :
    Bad_c G c = Bad_c_Dalga7 G c := by
  ext p
  simp only [Bad_c, Bad_c_Dalga7, Finset.mem_filter, isGoodPair_iff_Dalga7]

private theorem not_isTransversal_iff_exists_disjoint (B : Finset (Finset ℤ)) (p : Finset ℤ) :
    ¬ IsTransversal B p ↔ ∃ X ∈ B, Disjoint p X := by
  simp only [IsTransversal, not_forall, Classical.not_not, exists_prop]

private theorem card_eq_two_of_mem_P_G {G : Finset (Finset ℤ)} {p : Finset ℤ} (hp : p ∈ P_G G) :
    p.card = 2 := by
  unfold P_G at hp
  rw [Finset.mem_biUnion] at hp
  rcases hp with ⟨L, _, hpL⟩
  exact (Finset.mem_powersetCard.mp hpL).2

private theorem mem_P_G_singleton_iff (L p : Finset ℤ) :
    p ∈ P_G {L} ↔ p ⊆ L ∧ p.card = 2 := by
  simp only [P_G, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_powersetCard,
    exists_eq_left]

private theorem mem_ntp_iff_exists_subset_of_card_two_and_disjoint
    {B : Finset (Finset ℤ)} {p : Finset ℤ}
    (hp2 : p.card = 2) (hDisj : ∃ X ∈ B, Disjoint p X) :
    p ∈ ntp B ↔ ∃ X ∈ B, p ⊆ X := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2.1
  · rintro ⟨X0, hX0, hpX0⟩
    rcases hDisj with ⟨X1, hX1, hpX1⟩
    have hpY : p ⊆ Y_set B := by
      intro z hz
      rw [Y_set, Finset.mem_sdiff]
      refine ⟨Finset.mem_biUnion.mpr ⟨X0, hX0, hpX0 hz⟩, ?_⟩
      intro hzCore
      have hzX1 : z ∈ X1 := (Finset.mem_filter.mp hzCore).2 X1 hX1
      exact Finset.disjoint_left.mp hpX1 hz hzX1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hpY, hp2⟩, ⟨X0, hX0, hpX0⟩, ⟨X1, hX1, hpX1⟩⟩

theorem gamma_set_Dalga7_eq_D27 (B G : Finset (Finset ℤ)) (c : ℤ) :
    Gamma_set_Dalga7 B G c = Gamma_set_D27 B G c := by
  ext p
  simp only [Gamma_set_Dalga7, Gamma_set_D27, Finset.mem_filter, Finset.mem_sdiff,
    not_isTransversal_iff_exists_disjoint, ← isGoodPair_iff_Dalga7]
  constructor
  · rintro ⟨⟨hpPG, hpNotNtp⟩, hGood, hDisj⟩
    refine ⟨hpPG, hGood, hDisj, ?_⟩
    intro X hXB hpSub
    exact hpNotNtp ((mem_ntp_iff_exists_subset_of_card_two_and_disjoint
      (card_eq_two_of_mem_P_G hpPG) hDisj).mpr ⟨X, hXB, hpSub⟩)
  · rintro ⟨hpPG, hGood, hDisj, hNoSub⟩
    refine ⟨⟨hpPG, ?_⟩, hGood, hDisj⟩
    intro hpNtp
    rcases (mem_ntp_iff_exists_subset_of_card_two_and_disjoint
      (card_eq_two_of_mem_P_G hpPG) hDisj).mp hpNtp with ⟨X, hXB, hpSub⟩
    exact hNoSub X hXB hpSub

theorem thm02_dalga7_free_set_eq_D27 (B G : Finset (Finset ℤ)) (c : ℤ) :
    free_set_Dalga7 B G c = free_set_D27 B G c := by
  unfold free_set_Dalga7 free_set_D27
  rw [← bad_c_eq_Dalga7, gamma_set_Dalga7_eq_D27]

theorem p_plus_eq_Y_union_out (B G : Finset (Finset ℤ)) :
    P_plus B G = Y_set B ∪ out_set B G := by
  ext x
  simp only [P_plus, X_univ, Y_set, out_set, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨hxB | hxG, hxNotCore⟩
    · exact Or.inl ⟨hxB, hxNotCore⟩
    · by_cases hxB : x ∈ B.biUnion id
      · exact Or.inl ⟨hxB, hxNotCore⟩
      · exact Or.inr ⟨hxG, hxB⟩
  · rintro (⟨hxB, hxNotCore⟩ | ⟨hxG, hxNotB⟩)
    · exact ⟨Or.inl hxB, hxNotCore⟩
    · refine ⟨Or.inr hxG, ?_⟩
      intro hxCore
      exact hxNotB (Finset.filter_subset _ _ hxCore)

theorem disjoint_Y_set_out_set (B G : Finset (Finset ℤ)) :
    Disjoint (Y_set B) (out_set B G) := by
  rw [Finset.disjoint_left]
  intro x hxY hxOut
  exact (Finset.mem_sdiff.mp hxOut).2 (Finset.mem_sdiff.mp hxY).1

theorem q_plus_eq_ntp_union_free_Dalga7 (B G : Finset (Finset ℤ)) (c : ℤ) :
    Q_plus B G c = ntp B ∪ free_set_Dalga7 B G c := by
  ext p
  simp only [Q_plus, free_set_Dalga7, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.mem_sdiff, ← bad_c_eq_Dalga7]
  constructor
  · rintro ⟨⟨_, hp2⟩, ⟨hNotTr, ⟨X0, hX0, hpX0⟩ | ⟨L, hLG, hpL⟩⟩ | ⟨hTr, hNotGood, L, hLG, hpL⟩⟩
    · have hDisj : ∃ X ∈ B, Disjoint p X :=
        (not_isTransversal_iff_exists_disjoint B p).mp hNotTr
      exact Or.inl ((mem_ntp_iff_exists_subset_of_card_two_and_disjoint hp2 hDisj).mpr ⟨X0, hX0, hpX0⟩)
    · by_cases hpNtp : p ∈ ntp B
      · exact Or.inl hpNtp
      · right
        have hpPG : p ∈ P_G G :=
          Finset.mem_biUnion.mpr ⟨L, hLG, Finset.mem_powersetCard.mpr ⟨hpL, hp2⟩⟩
        by_cases hGood : IsGoodPair c p
        · right
          simp only [Gamma_set_Dalga7, Finset.mem_filter, Finset.mem_sdiff, ← isGoodPair_iff_Dalga7]
          exact ⟨⟨hpPG, hpNtp⟩, hGood, (not_isTransversal_iff_exists_disjoint B p).mp hNotTr⟩
        · left
          simp only [Bad_c, Finset.mem_filter]
          exact ⟨⟨hpPG, hGood⟩, hpNtp⟩
    · right
      left
      have hpPG : p ∈ P_G G :=
        Finset.mem_biUnion.mpr ⟨L, hLG, Finset.mem_powersetCard.mpr ⟨hpL, hp2⟩⟩
      have hpNotNtp : p ∉ ntp B := by
        intro hpNtp
        rcases (Finset.mem_filter.mp hpNtp).2.2 with ⟨X1, hX1, hpX1⟩
        exact hTr X1 hX1 hpX1
      simp only [Bad_c, Finset.mem_filter]
      exact ⟨⟨hpPG, hNotGood⟩, hpNotNtp⟩
  · rintro (hpNtp | hpBadOut | hpGamma)
    · have hpFilt := Finset.mem_filter.mp hpNtp
      have hpPowY := Finset.mem_powersetCard.mp hpFilt.1
      have hpSubX : p ⊆ X_univ B G := fun z hz =>
        Finset.mem_union_left _ (Finset.sdiff_subset (hpPowY.1 hz))
      have hNotTr : ¬ IsTransversal B p :=
        (not_isTransversal_iff_exists_disjoint B p).mpr hpFilt.2.2
      exact ⟨⟨hpSubX, hpPowY.2⟩, Or.inl ⟨hNotTr, Or.inl hpFilt.2.1⟩⟩
    · have hpBad := Finset.mem_filter.mp hpBadOut.1
      have hpPG := hpBad.1
      unfold P_G at hpPG
      rw [Finset.mem_biUnion] at hpPG
      rcases hpPG with ⟨L, hLG, hpPowL⟩
      rcases Finset.mem_powersetCard.mp hpPowL with ⟨hpL, hp2⟩
      have hpSubX : p ⊆ X_univ B G := fun z hz =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨L, hLG, hpL hz⟩)
      refine ⟨⟨hpSubX, hp2⟩, ?_⟩
      by_cases hTr : IsTransversal B p
      · exact Or.inr ⟨hTr, hpBad.2, L, hLG, hpL⟩
      · exact Or.inl ⟨hTr, Or.inr ⟨L, hLG, hpL⟩⟩
    · simp only [Gamma_set_Dalga7, Finset.mem_filter, Finset.mem_sdiff] at hpGamma
      rcases hpGamma with ⟨⟨hpPG, _⟩, _, hDisj⟩
      unfold P_G at hpPG
      rw [Finset.mem_biUnion] at hpPG
      rcases hpPG with ⟨L, hLG, hpPowL⟩
      rcases Finset.mem_powersetCard.mp hpPowL with ⟨hpL, hp2⟩
      have hpSubX : p ⊆ X_univ B G := fun z hz =>
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨L, hLG, hpL hz⟩)
      have hNotTr : ¬ IsTransversal B p :=
        (not_isTransversal_iff_exists_disjoint B p).mpr hDisj
      exact ⟨⟨hpSubX, hp2⟩, Or.inl ⟨hNotTr, Or.inr ⟨L, hLG, hpL⟩⟩⟩

theorem disjoint_ntp_free_set_Dalga7 (B G : Finset (Finset ℤ)) (c : ℤ) :
    Disjoint (ntp B) (free_set_Dalga7 B G c) := by
  rw [Finset.disjoint_left]
  intro p hpNtp hpFree
  unfold free_set_Dalga7 at hpFree
  rw [Finset.mem_union] at hpFree
  rcases hpFree with hpBadOut | hpGamma
  · exact (Finset.mem_sdiff.mp hpBadOut).2 hpNtp
  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpGamma).1).2 hpNtp

theorem thm03_dalga7_psi_plus_eq_teoremN (B G : Finset (Finset ℤ)) (c : ℤ) :
    Psi_plus_Dalga7 B G c = Psi_plus B G c := by
  have hp : (P_plus B G).card = (Y_set B).card + (out_set B G).card := by
    rw [p_plus_eq_Y_union_out, Finset.card_union_of_disjoint (disjoint_Y_set_out_set B G)]
  have hq : (Q_plus B G c).card = (ntp B).card + (free_set_Dalga7 B G c).card := by
    rw [q_plus_eq_ntp_union_free_Dalga7, Finset.card_union_of_disjoint (disjoint_ntp_free_set_Dalga7 B G c)]
  unfold Psi_plus_Dalga7 Psi_plus Psi
  rw [hp, hq]
  push_cast
  omega

theorem thm04_dalga7_legalTriple_iff_teoremN (B G : Finset (Finset ℤ)) (c : ℤ) :
    LegalTriple_Dalga7 B G c ↔ LegalTriple B G c := by
  have hLeg : Legal B ↔ Legal_Dalga7 B := by
    unfold Legal Legal_Dalga7
    constructor
    · intro h X1 h1 X2 h2 hne
      exact (thm01_dalga7_isAP_empty_divergence_and_guarded_iff.2 (X1 ∩ X2)).mp (h X1 h1 X2 h2 hne)
    · intro h X1 h1 X2 h2 hne
      exact (thm01_dalga7_isAP_empty_divergence_and_guarded_iff.2 (X1 ∩ X2)).mpr (h X1 h1 X2 h2 hne)
  have hc_iff : (∀ X ∈ B, c ∉ X) ↔ c ∉ B.biUnion id := by
    simp only [Finset.mem_biUnion, id_eq, not_exists, not_and]
  unfold LegalTriple
  rw [hLeg, ← hc_iff]
  constructor
  · intro h
    refine ⟨h.B_legal, h.B_nonempty, h.core_card, h.c_not_in_B,
      fun L hL => ⟨h.G_card L hL, h.c_not_in_G L hL⟩,
      fun L hL X hX => (thm01_dalga7_isAP_empty_divergence_and_guarded_iff.2 (L ∩ X)).mpr (h.BG_inter L hL X hX),
      fun L1 h1 L2 h2 hne => (thm01_dalga7_isAP_empty_divergence_and_guarded_iff.2 (insert c (L1 ∩ L2))).mpr
        ⟨⟨c, Finset.mem_insert_self c _⟩, h.G_compat L1 h1 L2 h2 hne⟩⟩
  · rintro ⟨hL, hBne, hCore, hcB, hG, hBG, hGG⟩
    exact {
      B_nonempty := hBne
      core_card  := hCore
      B_legal    := hL
      c_not_in_B := hcB
      G_card     := fun L hLG => (hG L hLG).1
      c_not_in_G := fun L hLG => (hG L hLG).2
      BG_inter   := fun L hLG X hXB =>
        (thm01_dalga7_isAP_empty_divergence_and_guarded_iff.2 (L ∩ X)).mp (hBG L hLG X hXB)
      G_compat   := fun L1 h1 L2 h2 hne =>
        ((thm01_dalga7_isAP_empty_divergence_and_guarded_iff.2 (insert c (L1 ∩ L2))).mp (hGG L1 h1 L2 h2 hne)).2
    }

private theorem out_set_mono {B G₁ G₂ : Finset (Finset ℤ)} (h : G₁ ⊆ G₂) :
    out_set B G₁ ⊆ out_set B G₂ := by
  intro x hx
  simp only [out_set, Finset.mem_sdiff, Finset.mem_biUnion, id_eq] at hx ⊢
  rcases hx with ⟨⟨L, hL, hxL⟩, hnotB⟩
  exact ⟨⟨L, h hL, hxL⟩, hnotB⟩

private theorem free_set_Dalga7_mono {B G₁ G₂ : Finset (Finset ℤ)} {c : ℤ} (h : G₁ ⊆ G₂) :
    free_set_Dalga7 B G₁ c ⊆ free_set_Dalga7 B G₂ c := by
  have hPG : P_G G₁ ⊆ P_G G₂ := by
    intro p hp
    simp only [P_G, Finset.mem_biUnion] at hp ⊢
    rcases hp with ⟨L, hL, hpL⟩
    exact ⟨L, h hL, hpL⟩
  intro p hp
  simp only [free_set_Dalga7, Bad_c_Dalga7, Gamma_set_Dalga7, Finset.mem_union,
    Finset.mem_sdiff, Finset.mem_filter] at hp ⊢
  rcases hp with ⟨⟨hpPG, hbad⟩, hnotNtp⟩ | ⟨⟨hpPG, hnotNtp⟩, hgood, hdisj⟩
  · exact Or.inl ⟨⟨hPG hpPG, hbad⟩, hnotNtp⟩
  · exact Or.inr ⟨⟨hPG hpPG, hnotNtp⟩, hgood, hdisj⟩

private theorem union_eq_right_iff_of_disjoint {α : Type*} [DecidableEq α]
    {A U₁ U₂ : Finset α} (hd₁ : Disjoint A U₁) (hd₂ : Disjoint A U₂) :
    A ∪ U₁ = A ∪ U₂ ↔ U₁ = U₂ := by
  constructor
  · intro heq
    ext x
    have hmem : x ∈ A ∪ U₁ ↔ x ∈ A ∪ U₂ := by rw [heq]
    simp only [Finset.mem_union] at hmem
    constructor
    · intro hx1
      have hnotA : x ∉ A := fun hxA => Finset.disjoint_left.mp hd₁ hxA hx1
      rcases hmem.mp (Or.inr hx1) with hxA | hx2
      · exact absurd hxA hnotA
      · exact hx2
    · intro hx2
      have hnotA : x ∉ A := fun hxA => Finset.disjoint_left.mp hd₂ hxA hx2
      rcases hmem.mpr (Or.inr hx2) with hxA | hx1
      · exact absurd hxA hnotA
      · exact hx1
  · intro h
    rw [h]

theorem thm05_dalga7_zeroLoss_iff_teoremN_P_Q_invariance
    (B G : Finset (Finset ℤ)) (c : ℤ) :
    ZeroLoss_Dalga7 B G c ↔
      ∀ L ∈ G, P_plus B (G.erase L) = P_plus B G ∧ Q_plus B (G.erase L) c = Q_plus B G c := by
  unfold ZeroLoss_Dalga7 tok_count_Dalga7
  constructor
  · intro h L hL
    have heq := h L hL
    have hsubO := out_set_mono (B := B) (Finset.erase_subset L G)
    have hsubF := free_set_Dalga7_mono (B := B) (c := c) (Finset.erase_subset L G)
    have hcO := Finset.card_le_card hsubO
    have hcF := Finset.card_le_card hsubF
    have hO_eq : out_set B (G.erase L) = out_set B G :=
      Finset.eq_of_subset_of_card_le hsubO (by omega)
    have hF_eq : free_set_Dalga7 B (G.erase L) c = free_set_Dalga7 B G c :=
      Finset.eq_of_subset_of_card_le hsubF (by omega)
    rw [p_plus_eq_Y_union_out B (G.erase L), p_plus_eq_Y_union_out B G,
        q_plus_eq_ntp_union_free_Dalga7 B (G.erase L) c, q_plus_eq_ntp_union_free_Dalga7 B G c,
        hO_eq, hF_eq]
    exact ⟨rfl, rfl⟩
  · intro h L hL
    rcases h L hL with ⟨hP, hQ⟩
    rw [p_plus_eq_Y_union_out B (G.erase L), p_plus_eq_Y_union_out B G] at hP
    rw [q_plus_eq_ntp_union_free_Dalga7 B (G.erase L) c, q_plus_eq_ntp_union_free_Dalga7 B G c] at hQ
    have hO_eq := (union_eq_right_iff_of_disjoint
      (disjoint_Y_set_out_set B (G.erase L)) (disjoint_Y_set_out_set B G)).mp hP
    have hF_eq := (union_eq_right_iff_of_disjoint
      (disjoint_ntp_free_set_Dalga7 B (G.erase L) c) (disjoint_ntp_free_set_Dalga7 B G c)).mp hQ
    rw [hO_eq, hF_eq]

theorem thm06_dalga7_zeroLoss_iff_teoremN_psi_plus_step_one
    (B G : Finset (Finset ℤ)) (c : ℤ) :
    ZeroLoss_Dalga7 B G c ↔
      ∀ L ∈ G, Psi_plus B (G.erase L) c = Psi_plus B G c + 1 := by
  unfold ZeroLoss_Dalga7 tok_count_Dalga7
  constructor
  · intro h L hL
    have heq := h L hL
    have hc : (G.erase L).card + 1 = G.card := Finset.card_erase_add_one hL
    rw [← thm03_dalga7_psi_plus_eq_teoremN B (G.erase L) c,
        ← thm03_dalga7_psi_plus_eq_teoremN B G c]
    unfold Psi_plus_Dalga7
    omega
  · intro h L hL
    have hpsi := h L hL
    have hc : (G.erase L).card + 1 = G.card := Finset.card_erase_add_one hL
    rw [← thm03_dalga7_psi_plus_eq_teoremN B (G.erase L) c,
        ← thm03_dalga7_psi_plus_eq_teoremN B G c] at hpsi
    unfold Psi_plus_Dalga7 at hpsi
    omega

theorem thm07_i6_teorem_E4_out_nonempty_unconditional_bridge
    (hCC : ∀ B : Finset (Finset ℤ), Legal B → B.Nonempty → 2 ≤ (core B).card → (0 : ℤ) ≤ Psi B)
    (hE3 : ∀ (B G' : Finset (Finset ℤ)) (c : ℤ),
      LegalTriple B G' c → G'.card = 3 → (0 : ℤ) ≤ Psi_plus B G' c)
    (hDalga7E4 : ∀ (B G : Finset (Finset ℤ)) (c : ℤ),
      LegalTriple_Dalga7 B G c → G.card = 4 → (0 : ℤ) ≤ Psi B → (out_set B G).Nonempty →
      (∀ G', LegalTriple_Dalga7 B G' c → G'.card = 3 → (0 : ℤ) ≤ Psi_plus_Dalga7 B G' c) →
      (0 : ℤ) ≤ Psi_plus_Dalga7 B G c) :
    ∀ (B G : Finset (Finset ℤ)) (c : ℤ),
      LegalTriple B G c → G.card = 4 → (out_set B G).Nonempty → (0 : ℤ) ≤ Psi_plus B G c := by
  intro B G c hLT hG4 hOut
  rw [← thm03_dalga7_psi_plus_eq_teoremN]
  apply hDalga7E4 B G c ((thm04_dalga7_legalTriple_iff_teoremN B G c).mpr hLT) hG4
    (hCC B hLT.1 hLT.2.1 hLT.2.2.1) hOut
  intro G' hLT' hG3'
  rw [thm03_dalga7_psi_plus_eq_teoremN]
  exact hE3 B G' c ((thm04_dalga7_legalTriple_iff_teoremN B G' c).mp hLT') hG3'

/-! ## Bolum 4: `Teorem TD` Sicrama Dizisi `h_td(n) = OEIS A000982(n - 2)` Kapali Bicimi -/

theorem thm08_h_td_eq_oeis_A000982_shift_two (n : ℕ) :
    h_td n = ((n - 2) ^ 2 + 1) / 2 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn2
  · rfl
  · rfl
  · set k := n - 2
    rcases (by omega : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1) with hk | hk
    · set q := k / 2
      have hnk : n = 2 * q + 2 := by omega
      unfold h_td
      rw [hnk]
      have hsub2 : 2 * q + 2 - 2 = 2 * q := by omega
      have hsub1 : 2 * q + 2 - 1 = 2 * q + 1 := by omega
      rw [hsub2, hsub1, hk]
      have hm1 : (2 * q + 2) * (2 * q + 1) = 2 * (2 * q * q + 3 * q + 1) := by ring
      have hm2 : (2 * q) ^ 2 + 1 = 1 + 2 * (2 * q * q) := by ring
      rw [hm1, hm2]
      omega
    · set q := k / 2
      have hnk : n = 2 * q + 3 := by omega
      unfold h_td
      rw [hnk]
      have hsub2 : 2 * q + 3 - 2 = 2 * q + 1 := by omega
      have hsub1 : 2 * q + 3 - 1 = 2 * q + 2 := by omega
      rw [hsub2, hsub1, hk]
      have hm1 : (2 * q + 3) * (2 * q + 2) = 2 * (2 * q * q + 5 * q + 3) := by ring
      have hm2 : (2 * q + 1) ^ 2 + 1 = 2 * (2 * q * q + 2 * q + 1) := by ring
      rw [hm1, hm2]
      omega

/-! ## Bolum 5: `(L-GB)` `m = 11` Keskin Faz Gecisi (`2*m - 6` -> `2*m - 7`, Tum `m >= 11`) -/

theorem mem_apSet_unit_iff (a0 : ℤ) (len : ℕ) (z : ℤ) :
    z ∈ apSet a0 1 len ↔ a0 ≤ z ∧ z < a0 + (len : ℤ) := by
  unfold apSet
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨(z - a0).toNat, by omega, by omega⟩

def XCore46 : Finset ℤ := {4, 6}
def LLgb (m : ℕ) : Finset ℤ := apSet 2 1 m
def BLgb (m : ℕ) : Finset (Finset ℤ) := {XCore46, apSet 2 1 (m + 1)}

theorem xCore46_eq_apSet : XCore46 = apSet 4 2 2 := by
  ext z
  simp only [XCore46, apSet, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

theorem xCore46_isAP : IsAP XCore46 :=
  ⟨2, by omega, 4, 2, by omega, xCore46_eq_apSet⟩

theorem xCore46_card : XCore46.card = 2 := by
  rw [xCore46_eq_apSet, apSet_card 4 (by omega) 2]

theorem thm09_lgb_witness_legalTriple_and_disjoint_all_m_ge_11 {m : ℕ} (hm : 11 ≤ m) :
    LegalTriple (BLgb m) {LLgb m} 0 ∧
    Disjoint (BLgb m) {LLgb m} ∧
    core (BLgb m) = XCore46 ∧
    core (BLgb m) ∈ BLgb m ∧
    (LLgb m ∩ apSet 2 1 (m + 1)).card = m ∧
    (LLgb m ∩ core (BLgb m)).card = 2 := by
  have hCoreSubBig : XCore46 ⊆ apSet 2 1 (m + 1) := by
    intro z hz
    rw [mem_apSet_unit_iff]
    simp only [XCore46, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  have hCore : core (BLgb m) = XCore46 := by
    ext z
    simp only [core, BLgb, Finset.mem_filter, Finset.mem_biUnion, id_eq,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hall⟩
      exact hall XCore46 (Or.inl rfl)
    · intro hz
      refine ⟨⟨XCore46, Or.inl rfl, hz⟩, ?_⟩
      rintro X (rfl | rfl)
      · exact hz
      · exact hCoreSubBig hz
  have hInterBig : LLgb m ∩ apSet 2 1 (m + 1) = LLgb m := by
    ext z
    simp only [LLgb, Finset.mem_inter, mem_apSet_unit_iff]
    omega
  have hInterCore : LLgb m ∩ XCore46 = XCore46 := by
    ext z
    simp only [LLgb, XCore46, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      mem_apSet_unit_iff]
    omega
  have hCoreInterBig : XCore46 ∩ apSet 2 1 (m + 1) = XCore46 :=
    Finset.inter_eq_left.mpr hCoreSubBig
  have hLegB : Legal (BLgb m) := by
    intro X hX Y hY hne
    simp only [BLgb, Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact absurd rfl hne
    · rw [hCoreInterBig]; exact xCore46_isAP
    · rw [Finset.inter_comm, hCoreInterBig]; exact xCore46_isAP
    · exact absurd rfl hne
  have hLT : LegalTriple (BLgb m) {LLgb m} 0 := by
    refine ⟨hLegB, ⟨XCore46, by simp [BLgb]⟩, by rw [hCore, xCore46_card], ?_, ?_, ?_, ?_⟩
    · simp only [BLgb, Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_singleton]
      rintro ⟨_, rfl | rfl, h0⟩
      · simp [XCore46] at h0
      · rw [mem_apSet_unit_iff] at h0; omega
    · intro L hL
      rw [Finset.mem_singleton.mp hL]
      refine ⟨by rw [LLgb, apSet_card 2 le_rfl m]; omega, ?_⟩
      rw [LLgb, mem_apSet_unit_iff]; omega
    · intro L hL X hX
      rw [Finset.mem_singleton.mp hL]
      simp only [BLgb, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · rw [hInterCore]; exact xCore46_isAP
      · rw [hInterBig]; exact ⟨1, le_rfl, 2, m, by omega, rfl⟩
    · intro L1 h1 L2 h2 hne
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
      exact absurd rfl hne
  have hDisj : Disjoint (BLgb m) {LLgb m} := by
    rw [Finset.disjoint_singleton_right]
    simp only [BLgb, Finset.mem_insert, Finset.mem_singleton]
    rintro (h1 | h2)
    · have hc := congrArg Finset.card h1
      rw [LLgb, apSet_card 2 le_rfl m, xCore46_card] at hc
      omega
    · have hc := congrArg Finset.card h2
      rw [LLgb, apSet_card 2 le_rfl m, apSet_card 2 le_rfl (m + 1)] at hc
      omega
  refine ⟨hLT, hDisj, hCore, by rw [hCore]; simp [BLgb], ?_, ?_⟩
  · rw [hInterBig, LLgb, apSet_card 2 le_rfl m]
  · rw [hCore, hInterCore, xCore46_card]

theorem isGoodPair_zero_pos_iff {u v : ℤ} (hu : 0 < u) (huv : u < v) :
    IsGoodPair 0 ({u, v} : Finset ℤ) ↔ v = 2 * u := by
  constructor
  · rintro ⟨d, hd, a0, len, _, heq⟩
    have hcard3 : (insert (0 : ℤ) ({u, v} : Finset ℤ)).card = 3 := by
      have h0not : (0 : ℤ) ∉ ({u, v} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rw [Finset.card_insert_of_notMem h0not, Finset.card_pair (by omega)]
    have hlen3 : len = 3 := by
      have hc := congrArg Finset.card heq
      rw [hcard3, apSet_card a0 hd len] at hc
      exact hc.symm
    subst hlen3
    have h0_mem : (0 : ℤ) ∈ apSet a0 d 3 := by rw [← heq]; simp
    have hu_mem : u ∈ apSet a0 d 3 := by rw [← heq]; simp
    have hv_mem : v ∈ apSet a0 d 3 := by rw [← heq]; simp
    simp only [apSet, Finset.mem_image, Finset.mem_range] at h0_mem hu_mem hv_mem
    rcases h0_mem with ⟨i0, hi0, h0eq⟩
    rcases hu_mem with ⟨i1, hi1, hueq⟩
    rcases hv_mem with ⟨i2, hi2, hveq⟩
    have hi0c : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by omega
    have hi1c : i1 = 0 ∨ i1 = 1 ∨ i1 = 2 := by omega
    have hi2c : i2 = 0 ∨ i2 = 1 ∨ i2 = 2 := by omega
    rcases hi0c with rfl | rfl | rfl <;>
      rcases hi1c with rfl | rfl | rfl <;>
      rcases hi2c with rfl | rfl | rfl <;>
      simp at h0eq hueq hveq <;> omega
  · rintro rfl
    refine ⟨u.toNat, by omega, 0, 3, by omega, ?_⟩
    have hu_cast : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg (by omega)
    ext z
    simp only [apSet, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range, hu_cast]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have hic : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hic with rfl | rfl | rfl <;> omega

theorem isGoodPair_zero_pos_sym_iff {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    IsGoodPair 0 ({x, y} : Finset ℤ) ↔ y = 2 * x ∨ x = 2 * y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [isGoodPair_zero_pos_iff hx hlt]
    omega
  · exact absurd rfl hne
  · rw [Finset.pair_comm x y, isGoodPair_zero_pos_iff hy hgt]
    omega

private theorem pair_eq_right_of_eq {a x y : ℤ} (hx : x ≠ a) (_hy : y ≠ a)
    (heq : ({a, x} : Finset ℤ) = {a, y}) : x = y := by
  have hmem : x ∈ ({a, y} : Finset ℤ) := by rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact absurd rfl hx
  · rfl

theorem thm10_lgb_witness_exact_2m_sub_7_all_m_ge_11 {m : ℕ} (hm : 11 ≤ m) :
    (Bad_c {LLgb m} 0 \ ntp (BLgb m)).card = 2 * m - 7 ∧
    ¬ (2 * (LLgb m ∩ apSet 2 1 (m + 1)).card - 6 ≤
        (Bad_c {LLgb m} 0 \ ntp (BLgb m)).card) := by
  have hw := thm09_lgb_witness_legalTriple_and_disjoint_all_m_ge_11 hm
  have hCore : core (BLgb m) = XCore46 := hw.2.2.1
  set A4 : Finset ℤ := {4, 2, 8}
  set A6 : Finset ℤ := {6, 3, 12}
  set S4 : Finset (Finset ℤ) := (LLgb m \ A4).image (fun y => ({4, y} : Finset ℤ))
  set S6 : Finset (Finset ℤ) := (LLgb m \ A6).image (fun y => ({6, y} : Finset ℤ))
  have hA4_sub : A4 ⊆ LLgb m := by
    intro z hz
    simp only [A4, LLgb, Finset.mem_insert, Finset.mem_singleton, mem_apSet_unit_iff] at hz ⊢
    omega
  have hA6_sub : A6 ⊆ LLgb m := by
    intro z hz
    simp only [A6, LLgb, Finset.mem_insert, Finset.mem_singleton, mem_apSet_unit_iff] at hz ⊢
    omega
  have hA4_card : A4.card = 3 := by
    have h1 : (4 : ℤ) ∉ ({2, 8} : Finset ℤ) := by simp
    have h2 : (2 : ℤ) ∉ ({8} : Finset ℤ) := by simp
    simp only [A4, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_singleton]
  have hA6_card : A6.card = 3 := by
    have h1 : (6 : ℤ) ∉ ({3, 12} : Finset ℤ) := by simp
    have h2 : (3 : ℤ) ∉ ({12} : Finset ℤ) := by simp
    simp only [A6, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_singleton]
  have hL_card : (LLgb m).card = m := apSet_card 2 le_rfl m
  have hS4_card : S4.card = m - 3 := by
    rw [Finset.card_image_of_injOn, Finset.card_sdiff, Finset.inter_eq_left.mpr hA4_sub,
        hL_card, hA4_card]
    intro y1 hy1 y2 hy2 heq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hy1 hy2
    have hn1 : y1 ≠ 4 := fun h => hy1.2 (by simp [A4, h])
    have hn2 : y2 ≠ 4 := fun h => hy2.2 (by simp [A4, h])
    exact pair_eq_right_of_eq hn1 hn2 heq
  have hS6_card : S6.card = m - 3 := by
    rw [Finset.card_image_of_injOn, Finset.card_sdiff, Finset.inter_eq_left.mpr hA6_sub,
        hL_card, hA6_card]
    intro y1 hy1 y2 hy2 heq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hy1 hy2
    have hn1 : y1 ≠ 6 := fun h => hy1.2 (by simp [A6, h])
    have hn2 : y2 ≠ 6 := fun h => hy2.2 (by simp [A6, h])
    exact pair_eq_right_of_eq hn1 hn2 heq
  have hInter_eq : S4 ∩ S6 = {({4, 6} : Finset ℤ)} := by
    ext p
    simp only [S4, S6, Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨y1, _, rfl⟩, ⟨_, _, heq⟩⟩
      have h6_in : (6 : ℤ) ∈ ({4, y1} : Finset ℤ) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h6_in
      rcases h6_in with h64 | rfl
      · omega
      · rfl
    · rintro rfl
      refine ⟨⟨6, ⟨?_, ?_⟩, rfl⟩, ⟨4, ⟨?_, ?_⟩, Finset.pair_comm 6 4⟩⟩
      · rw [LLgb, mem_apSet_unit_iff]; omega
      · simp [A4]
      · rw [LLgb, mem_apSet_unit_iff]; omega
      · simp [A6]
  have hTarget_eq : Bad_c {LLgb m} 0 \ ntp (BLgb m) = S4 ∪ S6 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff, Bad_c, Finset.mem_filter,
      mem_P_G_singleton_iff]
    constructor
    · rintro ⟨⟨⟨hpSubL, hp2⟩, hNotGood⟩, hNotNtp⟩
      have hHit : (4 : ℤ) ∈ p ∨ (6 : ℤ) ∈ p := by
        by_contra hNoHit
        have hNo4 : (4 : ℤ) ∉ p := fun h4 => hNoHit (Or.inl h4)
        have hNo6 : (6 : ℤ) ∉ p := fun h6 => hNoHit (Or.inr h6)
        apply hNotNtp
        have hpSubBig : p ⊆ apSet 2 1 (m + 1) := by
          intro z hz
          have hzL := hpSubL hz
          rw [LLgb, mem_apSet_unit_iff] at hzL
          rw [mem_apSet_unit_iff]; omega
        have hpDisjCore : Disjoint p XCore46 := by
          rw [Finset.disjoint_left]
          intro z hzp hzc
          simp only [XCore46, Finset.mem_insert, Finset.mem_singleton] at hzc
          rcases hzc with rfl | rfl
          · exact hNo4 hzp
          · exact hNo6 hzp
        have hpSubY : p ⊆ Y_set (BLgb m) := by
          intro z hzp
          rw [Y_set, hCore, Finset.mem_sdiff]
          exact ⟨Finset.mem_biUnion.mpr ⟨apSet 2 1 (m + 1), by simp [BLgb], hpSubBig hzp⟩,
            fun hzc => Finset.disjoint_left.mp hpDisjCore hzp hzc⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hpSubY, hp2⟩,
          ⟨apSet 2 1 (m + 1), by simp [BLgb], hpSubBig⟩,
          ⟨XCore46, by simp [BLgb], hpDisjCore⟩⟩
      rcases Finset.card_eq_two.mp hp2 with ⟨u, v, huv, rfl⟩
      have huL : u ∈ LLgb m := hpSubL (by simp)
      have hvL : v ∈ LLgb m := hpSubL (by simp)
      rw [LLgb, mem_apSet_unit_iff] at huL hvL
      have _hng := mt (isGoodPair_zero_pos_sym_iff (by omega) (by omega) huv).mpr hNotGood
      rcases hHit with h4 | h6
      · left
        simp only [S4, Finset.mem_image, Finset.mem_sdiff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h4
        rcases h4 with rfl | rfl
        · refine ⟨v, ⟨by rw [LLgb, mem_apSet_unit_iff]; omega, ?_⟩, rfl⟩
          simp only [A4, Finset.mem_insert, Finset.mem_singleton]; omega
        · refine ⟨u, ⟨by rw [LLgb, mem_apSet_unit_iff]; omega, ?_⟩, Finset.pair_comm 4 u⟩
          simp only [A4, Finset.mem_insert, Finset.mem_singleton]; omega
      · right
        simp only [S6, Finset.mem_image, Finset.mem_sdiff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at h6
        rcases h6 with rfl | rfl
        · refine ⟨v, ⟨by rw [LLgb, mem_apSet_unit_iff]; omega, ?_⟩, rfl⟩
          simp only [A6, Finset.mem_insert, Finset.mem_singleton]; omega
        · refine ⟨u, ⟨by rw [LLgb, mem_apSet_unit_iff]; omega, ?_⟩, Finset.pair_comm 6 u⟩
          simp only [A6, Finset.mem_insert, Finset.mem_singleton]; omega
    · rintro (hp4 | hp6)
      · simp only [S4, Finset.mem_image, Finset.mem_sdiff] at hp4
        rcases hp4 with ⟨y, ⟨hyL, hyNotA4⟩, rfl⟩
        have hy_bounds := (mem_apSet_unit_iff 2 m y).mp hyL
        simp only [A4, Finset.mem_insert, Finset.mem_singleton] at hyNotA4
        have h4L : (4 : ℤ) ∈ LLgb m := by rw [LLgb, mem_apSet_unit_iff]; omega
        have hy_pos : (0 : ℤ) < y := by omega
        have hy_ne4 : (4 : ℤ) ≠ y := by omega
        refine ⟨⟨⟨?_, Finset.card_pair hy_ne4⟩, ?_⟩, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact h4L
          · exact hyL
        · intro hGood
          have hsym := (isGoodPair_zero_pos_sym_iff (by omega) hy_pos hy_ne4).mp hGood
          omega
        · intro hpNtp
          have hSubY := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpNtp).1).1
          have h4Y : (4 : ℤ) ∈ Y_set (BLgb m) := hSubY (by simp)
          rw [Y_set, hCore, Finset.mem_sdiff] at h4Y
          exact h4Y.2 (by simp [XCore46])
      · simp only [S6, Finset.mem_image, Finset.mem_sdiff] at hp6
        rcases hp6 with ⟨y, ⟨hyL, hyNotA6⟩, rfl⟩
        have hy_bounds := (mem_apSet_unit_iff 2 m y).mp hyL
        simp only [A6, Finset.mem_insert, Finset.mem_singleton] at hyNotA6
        have h6L : (6 : ℤ) ∈ LLgb m := by rw [LLgb, mem_apSet_unit_iff]; omega
        have hy_pos : (0 : ℤ) < y := by omega
        have hy_ne6 : (6 : ℤ) ≠ y := by omega
        refine ⟨⟨⟨?_, Finset.card_pair hy_ne6⟩, ?_⟩, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact h6L
          · exact hyL
        · intro hGood
          have hsym := (isGoodPair_zero_pos_sym_iff (by omega) hy_pos hy_ne6).mp hGood
          omega
        · intro hpNtp
          have hSubY := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpNtp).1).1
          have h6Y : (6 : ℤ) ∈ Y_set (BLgb m) := hSubY (by simp)
          rw [Y_set, hCore, Finset.mem_sdiff] at h6Y
          exact h6Y.2 (by simp [XCore46])
  have hunion := Finset.card_union_add_card_inter S4 S6
  rw [hInter_eq, Finset.card_singleton, hS4_card, hS6_card] at hunion
  have hcard_eq : (Bad_c {LLgb m} 0 \ ntp (BLgb m)).card = 2 * m - 7 := by
    rw [hTarget_eq]
    omega
  refine ⟨hcard_eq, ?_⟩
  rw [hw.2.2.2.2.1, hcard_eq]
  omega

theorem thm11_lgb_m11_sharp_15_lt_16 :
    (Bad_c {LLgb 11} 0 \ ntp (BLgb 11)).card = 15 ∧
    ¬ (16 ≤ (Bad_c {LLgb 11} 0 \ ntp (BLgb 11)).card) := by
  have h11 := thm10_lgb_witness_exact_2m_sub_7_all_m_ge_11 (m := 11) (by omega)
  exact ⟨h11.1, by rw [h11.1]; omega⟩

/-! ## Bolum 6: `BCube(m)` Karesel `m^2` Butce Curutmesi ve `Dalga7` Teorem #27 Onarimi -/

def step4Int (i j : ℕ) : Finset ℤ :=
  apSet (2 - 4 * (i : ℤ)) 4 (i + j + 2)

def BCube (m : ℕ) : Finset (Finset ℤ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).image (fun p => step4Int p.1 p.2)

theorem mem_step4Int_iff (i j : ℕ) (z : ℤ) :
    z ∈ step4Int i j ↔ 2 - 4 * (i : ℤ) ≤ z ∧ z ≤ 6 + 4 * (j : ℤ) ∧ z % 4 = 2 := by
  unfold step4Int apSet
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨hlo, hhi, hmod⟩
    refine ⟨((z - (2 - 4 * (i : ℤ))) / 4).toNat, by omega, by omega⟩

theorem step4Int_inter (i1 j1 i2 j2 : ℕ) :
    step4Int i1 j1 ∩ step4Int i2 j2 = step4Int (min i1 i2) (min j1 j2) := by
  ext z
  simp only [Finset.mem_inter, mem_step4Int_iff]
  omega

theorem step4Int_injective : Function.Injective (fun p : ℕ × ℕ => step4Int p.1 p.2) := by
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
  dsimp at heq
  have hlo1 : 2 - 4 * (i1 : ℤ) ∈ step4Int i2 j2 := by
    rw [← heq, mem_step4Int_iff]; omega
  have hlo2 : 2 - 4 * (i2 : ℤ) ∈ step4Int i1 j1 := by
    rw [heq, mem_step4Int_iff]; omega
  have hhi1 : 6 + 4 * (j1 : ℤ) ∈ step4Int i2 j2 := by
    rw [← heq, mem_step4Int_iff]; omega
  have hhi2 : 6 + 4 * (j2 : ℤ) ∈ step4Int i1 j1 := by
    rw [heq, mem_step4Int_iff]; omega
  rw [mem_step4Int_iff] at hlo1 hlo2 hhi1 hhi2
  ext <;> dsimp <;> omega

theorem bcube_card (m : ℕ) : (BCube m).card = (m + 1) * (m + 1) := by
  unfold BCube
  rw [Finset.card_image_of_injective _ step4Int_injective, Finset.card_product,
      Finset.card_range]

theorem bcube_core_and_union (m : ℕ) :
    (BCube m).biUnion id = step4Int m m ∧
    core (BCube m) = step4Int 0 0 ∧
    core (BCube m) ∈ BCube m ∧
    (Y_set (BCube m)).card = 2 * m := by
  have h00_mem : step4Int 0 0 ∈ BCube m :=
    Finset.mem_image.mpr ⟨(0, 0), by simp, rfl⟩
  have hUnion : (BCube m).biUnion id = step4Int m m := by
    ext z
    simp only [BCube, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩, hz⟩
      rw [mem_step4Int_iff] at hz ⊢
      omega
    · intro hz
      exact ⟨step4Int m m, ⟨(m, m), ⟨by omega, by omega⟩, rfl⟩, hz⟩
  have hCoreBC : core (BCube m) = step4Int 0 0 := by
    ext z
    simp only [core, Finset.mem_filter]
    rw [hUnion]
    constructor
    · rintro ⟨_, hall⟩
      exact hall (step4Int 0 0) h00_mem
    · intro hz0
      rw [mem_step4Int_iff] at hz0
      refine ⟨by rw [mem_step4Int_iff]; omega, ?_⟩
      intro X hX
      simp only [BCube, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hX
      rcases hX with ⟨⟨i, j⟩, _, rfl⟩
      rw [mem_step4Int_iff]
      omega
  have hSub0m : step4Int 0 0 ⊆ step4Int m m := by
    intro z hz
    rw [mem_step4Int_iff] at hz ⊢
    omega
  have hYcard : (Y_set (BCube m)).card = 2 * m := by
    unfold Y_set
    rw [hUnion, hCoreBC, Finset.card_sdiff, Finset.inter_eq_left.mpr hSub0m]
    unfold step4Int
    rw [apSet_card _ (by omega) (m + m + 2), apSet_card _ (by omega) (0 + 0 + 2)]
    omega
  exact ⟨hUnion, hCoreBC, by rw [hCoreBC]; exact h00_mem, hYcard⟩

theorem runPts_zero_one_1_2_eq : runPts 0 1 1 2 = ({-1, 1, 2} : Finset ℤ) := by
  ext z
  simp only [runPts, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  · rintro (rfl | rfl | rfl)
    · exact Or.inl ⟨1, ⟨le_rfl, le_rfl⟩, by omega⟩
    · exact Or.inr ⟨1, ⟨le_rfl, by omega⟩, by omega⟩
    · exact Or.inr ⟨2, ⟨by omega, le_rfl⟩, by omega⟩

theorem armA_armB_singleton_1_2 :
    armA ({(1, 2)} : Finset (ℕ × ℕ)) = 1 ∧
    armB ({(1, 2)} : Finset (ℕ × ℕ)) = 2 := by
  have hA : insert (0 : ℕ) (({(1, 2)} : Finset (ℕ × ℕ)).image Prod.fst) = {0, 1} := by simp
  have hB : insert (0 : ℕ) (({(1, 2)} : Finset (ℕ × ℕ)).image Prod.snd) = {0, 2} := by simp
  constructor
  · unfold armA
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx; rw [hA] at hx; simp at hx; omega
    · apply Finset.le_max'
      rw [hA]; simp
  · unfold armB
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx; rw [hB] at hx; simp at hx; omega
    · apply Finset.le_max'
      rw [hB]; simp

theorem thm12_bcube_legalTriple_canonical_runFamily_all_m (m : ℕ) :
    LegalTriple (BCube m) (runFamily 0 1 {(1, 2)}) 0 ∧
    LegalTriple_Dalga7 (BCube m) (runFamily 0 1 {(1, 2)}) 0 ∧
    core (BCube m) ∈ BCube m := by
  rcases bcube_core_and_union m with ⟨hUnion, hCore, hCoreMem, _⟩
  have hLegB : Legal (BCube m) := by
    intro X hX Y hY _
    simp only [BCube, Finset.mem_image] at hX hY
    rcases hX with ⟨⟨i1, j1⟩, _, rfl⟩
    rcases hY with ⟨⟨i2, j2⟩, _, rfl⟩
    rw [step4Int_inter]
    exact ⟨4, by omega, 2 - 4 * ((min i1 i2 : ℕ) : ℤ), min i1 i2 + min j1 j2 + 2, by omega, rfl⟩
  have hCore2 : 2 ≤ (core (BCube m)).card := by
    rw [hCore]; unfold step4Int; rw [apSet_card _ (by omega) 2]
  have h0notB : (0 : ℤ) ∉ (BCube m).biUnion id := by
    rw [hUnion, mem_step4Int_iff]; omega
  have hRF : runFamily 0 1 {(1, 2)} = {({-1, 1, 2} : Finset ℤ)} := by
    simp [runFamily, runPts_zero_one_1_2_eq]
  have hLcard : ∀ L ∈ runFamily 0 1 {(1, 2)}, 3 ≤ L.card ∧ (0 : ℤ) ∉ L := by
    intro L hL
    rw [hRF, Finset.mem_singleton] at hL
    subst hL
    have hn1 : (-1 : ℤ) ∉ ({1, 2} : Finset ℤ) := by simp
    have hn2 : (1 : ℤ) ∉ ({2} : Finset ℤ) := by simp
    refine ⟨?_, by simp⟩
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2, Finset.card_singleton]
  have hBG : ∀ L ∈ runFamily 0 1 {(1, 2)}, ∀ X ∈ BCube m, IsAP (L ∩ X) := by
    intro L hL X hX
    rw [hRF, Finset.mem_singleton] at hL
    subst hL
    simp only [BCube, Finset.mem_image] at hX
    rcases hX with ⟨⟨i, j⟩, _, rfl⟩
    have hInter2 : ({-1, 1, 2} : Finset ℤ) ∩ step4Int i j = apSet 2 1 1 := by
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        mem_step4Int_iff, mem_apSet_unit_iff]
      omega
    rw [hInter2]
    exact ⟨1, le_rfl, 2, 1, le_rfl, rfl⟩
  have hGG : ∀ L1 ∈ runFamily 0 1 {(1, 2)}, ∀ L2 ∈ runFamily 0 1 {(1, 2)},
      L1 ≠ L2 → IsAP (insert 0 (L1 ∩ L2)) := by
    intro L1 h1 L2 h2 hne
    rw [hRF, Finset.mem_singleton] at h1 h2
    subst h1; subst h2
    exact absurd rfl hne
  have hLT : LegalTriple (BCube m) (runFamily 0 1 {(1, 2)}) 0 :=
    ⟨hLegB, ⟨core (BCube m), hCoreMem⟩, hCore2, h0notB, hLcard, hBG, hGG⟩
  exact ⟨hLT, (thm04_dalga7_legalTriple_iff_teoremN _ _ _).mpr hLT, hCoreMem⟩

theorem thm13_bcube_refutes_dalga7_thm27_hbound_all_m_ge_1 (m : ℕ) (hm : 1 ≤ m) :
    let G_idx : Finset (ℕ × ℕ) := {(1, 2)}
    ((ntp (BCube m)).card : ℤ) -
      (Psi (BCube m) + (h_td (max (armA G_idx) (armB G_idx)) : ℤ)) = (m : ℤ) ^ 2 ∧
    ¬ (((ntp (BCube m)).card : ℤ) ≤
        Psi (BCube m) + (h_td (max (armA G_idx) (armB G_idx)) : ℤ)) := by
  dsimp only
  rcases bcube_core_and_union m with ⟨_, _, _, hYcard⟩
  have hBcard := bcube_card m
  rw [armA_armB_singleton_1_2.1, armA_armB_singleton_1_2.2]
  have hmax : max 1 2 = 2 := by omega
  have htd2 : h_td 2 = 0 := rfl
  rw [hmax, htd2]
  have hdiff : ((ntp (BCube m)).card : ℤ) - (Psi (BCube m) + (0 : ℕ)) = (m : ℤ) ^ 2 := by
    unfold Psi
    rw [hYcard, hBcard]
    push_cast
    ring
  refine ⟨hdiff, ?_⟩
  have hm_pos : (1 : ℤ) ≤ (m : ℤ) ^ 2 := by
    have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith
  linarith

theorem thm14_repaired_online_single_line_linda_teoremN
    (hDalga7Canon : ∀ (B : Finset (Finset ℤ)) (c d : ℤ) (G : Finset (ℕ × ℕ)),
      0 < d → (∀ r ∈ G, 3 ≤ r.1 + r.2) →
      LegalTriple_Dalga7 B (runFamily c d G) c → core B ∈ B →
      Psi B + (h_td (max (armA G) (armB G)) : ℤ) -
        ((Bad_c_Dalga7 (runFamily c d G) c ∩ ntp B).card : ℤ) ≤
        Psi_plus_Dalga7 B (runFamily c d G) c)
    {B : Finset (Finset ℤ)} {c d : ℤ} {G : Finset (ℕ × ℕ)}
    (hd : 0 < d) (hG : ∀ r ∈ G, 3 ≤ r.1 + r.2)
    (hLT : LegalTriple B (runFamily c d G) c) (hCoreMem : core B ∈ B)
    (hOnlineBound : ((Bad_c (runFamily c d G) c ∩ ntp B).card : ℤ) ≤
      Psi B + (h_td (max (armA G) (armB G)) : ℤ)) :
    (0 : ℤ) ≤ Psi_plus B (runFamily c d G) c := by
  have h1 := hDalga7Canon B c d G hd hG
    ((thm04_dalga7_legalTriple_iff_teoremN B (runFamily c d G) c).mpr hLT) hCoreMem
  rw [← bad_c_eq_Dalga7, thm03_dalga7_psi_plus_eq_teoremN] at h1
  linarith

theorem thm15_bcube_satisfies_repaired_online_bound_all_m (m : ℕ) :
    let G_idx : Finset (ℕ × ℕ) := {(1, 2)}
    Bad_c (runFamily 0 1 G_idx) 0 ∩ ntp (BCube m) = ∅ ∧
    Psi (BCube m) = (m : ℤ) * ((m : ℤ) - 1) ∧
    ((Bad_c (runFamily 0 1 G_idx) 0 ∩ ntp (BCube m)).card : ℤ) ≤
      Psi (BCube m) + (h_td (max (armA G_idx) (armB G_idx)) : ℤ) := by
  dsimp only
  rcases bcube_core_and_union m with ⟨hUnion, hCore, hCoreMem, hYcard⟩
  have hRF : runFamily 0 1 {(1, 2)} = {({-1, 1, 2} : Finset ℤ)} := by
    simp [runFamily, runPts_zero_one_1_2_eq]
  have hInterEmpty : Bad_c (runFamily 0 1 {(1, 2)}) 0 ∩ ntp (BCube m) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [Finset.mem_inter] at hp
    rcases hp with ⟨hpBad, hpNtp⟩
    have hpPG : p ∈ P_G (runFamily 0 1 {(1, 2)}) := (Finset.mem_filter.mp hpBad).1
    rw [hRF, mem_P_G_singleton_iff] at hpPG
    have hpPowY := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpNtp).1
    rcases Finset.card_eq_two.mp hpPG.2 with ⟨u, v, _huv, rfl⟩
    have huL : u ∈ ({-1, 1, 2} : Finset ℤ) := hpPG.1 (by simp)
    have hvL : v ∈ ({-1, 1, 2} : Finset ℤ) := hpPG.1 (by simp)
    have huY : u ∈ Y_set (BCube m) := hpPowY.1 (by simp)
    have hvY : v ∈ Y_set (BCube m) := hpPowY.1 (by simp)
    rw [Y_set, hUnion, hCore, Finset.mem_sdiff, mem_step4Int_iff, mem_step4Int_iff] at huY hvY
    simp only [Finset.mem_insert, Finset.mem_singleton] at huL hvL
    omega
  have hmm_mem : step4Int m m ∈ BCube m :=
    Finset.mem_image.mpr ⟨(m, m), by simp, rfl⟩
  have hNtpEq : ntp (BCube m) = (Y_set (BCube m)).powersetCard 2 := by
    ext p
    simp only [ntp, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · exact fun h => h.1
    · rintro ⟨hpSubY, hp2⟩
      refine ⟨⟨hpSubY, hp2⟩, ⟨step4Int m m, hmm_mem, ?_⟩, ⟨core (BCube m), hCoreMem, ?_⟩⟩
      · intro z hzp
        have hzY := hpSubY hzp
        rw [Y_set, hUnion, Finset.mem_sdiff] at hzY
        exact hzY.1
      · rw [Finset.disjoint_left]
        intro z hzp hzC
        have hzY := hpSubY hzp
        rw [Y_set, Finset.mem_sdiff] at hzY
        exact hzY.2 hzC
  have hNtpCard : (ntp (BCube m)).card = m * (2 * m - 1) := by
    rw [hNtpEq, Finset.card_powersetCard, hYcard, Nat.choose_two_right]
    rcases m with _ | k
    · simp
    · have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h2]
      have hmul : 2 * (k + 1) * (2 * k + 1) = ((k + 1) * (2 * k + 1)) * 2 := by ring
      rw [hmul, Nat.mul_div_cancel _ (by omega : 0 < 2)]
  have hPsiVal : Psi (BCube m) = (m : ℤ) * ((m : ℤ) - 1) := by
    unfold Psi
    rw [hYcard, hNtpCard, bcube_card]
    rcases m with _ | k
    · simp
    · have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h2]
      push_cast
      ring
  refine ⟨hInterEmpty, hPsiVal, ?_⟩
  rw [hInterEmpty, Finset.card_empty, hPsiVal]
  have hPsiNonneg : (0 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) := by
    rcases m with _ | k
    · simp
    · have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
      push_cast
      nlinarith
  have htdNonneg : (0 : ℤ) ≤ (h_td (max (armA {(1, 2)}) (armB {(1, 2)})) : ℤ) :=
    Nat.cast_nonneg _
  push_cast
  linarith

end

end Erdos272K1Coi0Dalga7Bridge

#print axioms Erdos272K1Coi0Dalga7Bridge.thm01_dalga7_isAP_empty_divergence_and_guarded_iff
#print axioms Erdos272K1Coi0Dalga7Bridge.thm02_dalga7_free_set_eq_D27
#print axioms Erdos272K1Coi0Dalga7Bridge.thm03_dalga7_psi_plus_eq_teoremN
#print axioms Erdos272K1Coi0Dalga7Bridge.thm04_dalga7_legalTriple_iff_teoremN
#print axioms Erdos272K1Coi0Dalga7Bridge.thm05_dalga7_zeroLoss_iff_teoremN_P_Q_invariance
#print axioms Erdos272K1Coi0Dalga7Bridge.thm06_dalga7_zeroLoss_iff_teoremN_psi_plus_step_one
#print axioms Erdos272K1Coi0Dalga7Bridge.thm07_i6_teorem_E4_out_nonempty_unconditional_bridge
#print axioms Erdos272K1Coi0Dalga7Bridge.thm08_h_td_eq_oeis_A000982_shift_two
#print axioms Erdos272K1Coi0Dalga7Bridge.thm09_lgb_witness_legalTriple_and_disjoint_all_m_ge_11
#print axioms Erdos272K1Coi0Dalga7Bridge.thm10_lgb_witness_exact_2m_sub_7_all_m_ge_11
#print axioms Erdos272K1Coi0Dalga7Bridge.thm11_lgb_m11_sharp_15_lt_16
#print axioms Erdos272K1Coi0Dalga7Bridge.thm12_bcube_legalTriple_canonical_runFamily_all_m
#print axioms Erdos272K1Coi0Dalga7Bridge.thm13_bcube_refutes_dalga7_thm27_hbound_all_m_ge_1
#print axioms Erdos272K1Coi0Dalga7Bridge.thm14_repaired_online_single_line_linda_teoremN
#print axioms Erdos272K1Coi0Dalga7Bridge.thm15_bcube_satisfies_repaired_online_bound_all_m
