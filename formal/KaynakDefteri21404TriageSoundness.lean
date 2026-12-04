/-
  SPDX-License-Identifier: MIT
  KaynakDefteri21404TriageSoundness.lean
  Pure-Init Lean 4.36.0 soundness proofs for EYLEM-21404 / EYLEM-16071
  unified citation ledger triage, 4-way non-TEYIT partition completeness,
  dis_yayin_kapisi fallback routing, dual-referee gate lock, and reopen-prevention.
-/
set_option autoImplicit false
set_option warningAsError true

namespace KaynakDefteri21404

/-- Independent verification status for every merged link record. -/
inductive TeyitDurumu where
  | teyit
  | supheli
  | red
  deriving DecidableEq, Repr

/-- Exhaustive 5-way destination partition across all ledger records. -/
inductive TriageHedefi where
  | dogrudanTeyitli
  | agyCmdCf0a1cbe34
  | lean4CaprazDenetim
  | negatifTestKarantina
  | disYayinKapisi
  deriving DecidableEq, Repr

/-- Abstract record metadata audited by `tools/kaynak_defteri_21404_denetci.py`. -/
structure KaynakKaydi where
  kayitId : Nat
  durum : TeyitDurumu
  agyEslesme : Bool
  lean4Eslesme : Bool
  negatifTestMi : Bool
  urlDolu : Bool
  erisimTarihiDolu : Bool
  iddiaOzetiDolu : Bool
  deriving DecidableEq, Repr

/-- Mandatory schema completeness predicate for a single ledger row. -/
def zorunluAlanlarTam (r : KaynakKaydi) : Bool :=
  r.urlDolu && r.erisimTarihiDolu && r.iddiaOzetiDolu

/-- Helper routing on non-`teyit` flags. -/
def teyitsizRota (agy lean4 negTest : Bool) : TriageHedefi :=
  if agy then .agyCmdCf0a1cbe34
  else if lean4 then .lean4CaprazDenetim
  else if negTest then .negatifTestKarantina
  else .disYayinKapisi

/-- Deterministic routing rule implementing GOREV Step (1) and Step (2). -/
def triageHedefi (r : KaynakKaydi) : TriageHedefi :=
  match r.durum with
  | .teyit => .dogrudanTeyitli
  | .supheli => teyitsizRota r.agyEslesme r.lean4Eslesme r.negatifTestMi
  | .red => teyitsizRota r.agyEslesme r.lean4Eslesme r.negatifTestMi

/-- Lemma: `teyitsizRota` never returns `.dogrudanTeyitli` (proved by pure case split). -/
theorem teyitsizRota_ne_dogrudan (agy lean4 negTest : Bool) :
    teyitsizRota agy lean4 negTest ≠ .dogrudanTeyitli := by
  cases agy <;> cases lean4 <;> cases negTest <;> intro h <;> cases h

/-- Theorem 1: A record lands in `dogrudanTeyitli` iff its status is `teyit`. -/
theorem dogrudanTeyitli_iff_teyit (r : KaynakKaydi) :
    triageHedefi r = .dogrudanTeyitli ↔ r.durum = .teyit := by
  cases r with
  | mk id durum agy lean4 neg u t i =>
    cases durum with
    | teyit =>
      simp [triageHedefi]
    | supheli =>
      simp only [triageHedefi]
      constructor
      · intro h
        exact False.elim (teyitsizRota_ne_dogrudan agy lean4 neg h)
      · intro h
        cases h
    | red =>
      simp only [triageHedefi]
      constructor
      · intro h
        exact False.elim (teyitsizRota_ne_dogrudan agy lean4 neg h)
      · intro h
        cases h

/-- Theorem 2: Zero-drop fallback: every non-`teyit` record unmatched by AGY-CMD-CF0A1CBE34,
    Lean 4 cross-audit, or negative-test quarantine is routed to `disYayinKapisi`. -/
theorem eslesmeyen_teyitsiz_disYayinKapisinda
    (r : KaynakKaydi)
    (hDurum : r.durum ≠ .teyit)
    (hAgy : r.agyEslesme = false)
    (hLean : r.lean4Eslesme = false)
    (hNeg : r.negatifTestMi = false) :
    triageHedefi r = .disYayinKapisi := by
  cases r with
  | mk id durum agy lean4 neg u t i =>
    simp only at hDurum hAgy hLean hNeg
    subst hAgy hLean hNeg
    cases durum with
    | teyit => exact False.elim (hDurum rfl)
    | supheli => rfl
    | red => rfl

/-- Theorem 3: Soundness of `disYayinKapisi` membership: only genuinely unmatched
    non-`teyit` records enter `disYayinKapisi`. -/
theorem disYayinKapisi_yalniz_eslesmeyen_teyitsiz
    (r : KaynakKaydi)
    (hRoute : triageHedefi r = .disYayinKapisi) :
    r.durum ≠ .teyit ∧ r.agyEslesme = false ∧ r.lean4Eslesme = false ∧ r.negatifTestMi = false := by
  cases r with
  | mk id durum agy lean4 neg u t i =>
    cases durum with
    | teyit =>
      cases hRoute
    | supheli =>
      simp only [triageHedefi, teyitsizRota] at hRoute
      cases agy with
      | true => cases hRoute
      | false =>
        cases lean4 with
        | true => cases hRoute
        | false =>
          cases neg with
          | true => cases hRoute
          | false =>
            exact ⟨(by intro hc; cases hc), rfl, rfl, rfl⟩
    | red =>
      simp only [triageHedefi, teyitsizRota] at hRoute
      cases agy with
      | true => cases hRoute
      | false =>
        cases lean4 with
        | true => cases hRoute
        | false =>
          cases neg with
          | true => cases hRoute
          | false =>
            exact ⟨(by intro hc; cases hc), rfl, rfl, rfl⟩

/-- Count records matching a specific `TriageHedefi` bucket. -/
def hedefSayisi (hedef : TriageHedefi) : List KaynakKaydi → Nat
  | [] => 0
  | r :: rs => (if triageHedefi r = hedef then 1 else 0) + hedefSayisi hedef rs

/-- Count independently verified (`TEYIT`) records. -/
def teyitSayisi : List KaynakKaydi → Nat
  | [] => 0
  | r :: rs => (if r.durum = .teyit then 1 else 0) + teyitSayisi rs

/-- Count non-`TEYIT` (`SUPHELI` or `RED`) records. -/
def teyitsizSayisi : List KaynakKaydi → Nat
  | [] => 0
  | r :: rs => (if r.durum = .teyit then 0 else 1) + teyitsizSayisi rs

/-- Per-element 2-way indicator sum equals 1 for every record. -/
theorem tek_kayit_ikili_boluntuleme (r : KaynakKaydi) :
    (if r.durum = .teyit then 1 else 0) + (if r.durum = .teyit then 0 else 1) = 1 := by
  cases r with
  | mk _ d _ _ _ _ _ _ =>
    cases d <;> rfl

/-- Theorem 4: `teyitSayisi` and `teyitsizSayisi` partition the full list length. -/
theorem teyit_arti_teyitsiz_esittir_uzunluk (xs : List KaynakKaydi) :
    teyitSayisi xs + teyitsizSayisi xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
      have h2 := tek_kayit_ikili_boluntuleme r
      simp only [teyitSayisi, teyitsizSayisi, List.length_cons]
      omega

/-- Per-element 5-way indicator sum equals 1 for every record. -/
theorem tek_kayit_besli_boluntuleme (r : KaynakKaydi) :
    (if triageHedefi r = .dogrudanTeyitli then 1 else 0) +
    (if triageHedefi r = .agyCmdCf0a1cbe34 then 1 else 0) +
    (if triageHedefi r = .lean4CaprazDenetim then 1 else 0) +
    (if triageHedefi r = .negatifTestKarantina then 1 else 0) +
    (if triageHedefi r = .disYayinKapisi then 1 else 0) = 1 := by
  cases triageHedefi r <;> rfl

/-- Theorem 5: Conservation across all five triage buckets over any ledger list. -/
theorem besli_triage_toplami_korunumu (xs : List KaynakKaydi) :
    hedefSayisi .dogrudanTeyitli xs +
    hedefSayisi .agyCmdCf0a1cbe34 xs +
    hedefSayisi .lean4CaprazDenetim xs +
    hedefSayisi .negatifTestKarantina xs +
    hedefSayisi .disYayinKapisi xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
      have h1 := tek_kayit_besli_boluntuleme r
      simp only [hedefSayisi, List.length_cons]
      omega

/-- Per-element 4-way non-`teyit` indicator sum equals `(if r.durum = .teyit then 0 else 1)`. -/
theorem tek_kayit_dortlu_teyitsiz (r : KaynakKaydi) :
    (if triageHedefi r = .agyCmdCf0a1cbe34 then 1 else 0) +
    (if triageHedefi r = .lean4CaprazDenetim then 1 else 0) +
    (if triageHedefi r = .negatifTestKarantina then 1 else 0) +
    (if triageHedefi r = .disYayinKapisi then 1 else 0) =
    (if r.durum = .teyit then 0 else 1) := by
  cases r with
  | mk _ d a l n _ _ _ =>
    cases d <;> cases a <;> cases l <;> cases n <;> rfl

/-- Theorem 6: Non-`TEYIT` records equal the exact sum of the 4 triage destinations. -/
theorem dortlu_teyitsiz_triage_korunumu (xs : List KaynakKaydi) :
    hedefSayisi .agyCmdCf0a1cbe34 xs +
    hedefSayisi .lean4CaprazDenetim xs +
    hedefSayisi .negatifTestKarantina xs +
    hedefSayisi .disYayinKapisi xs = teyitsizSayisi xs := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
      have h4 := tek_kayit_dortlu_teyitsiz r
      simp only [hedefSayisi, teyitsizSayisi]
      omega

/-- Dual-referee gate (`chk_dis_yayin_cift_onay_kilit` in `alplab_dis_yayin_kapisi`). -/
def yayinaAcilabilir (carbonOnay neonOnay : Bool) : Bool :=
  carbonOnay && neonOnay

/-- Theorem 7: `YAYINA_ACIK` transition holds iff both Carbon and Neon approved. -/
theorem cift_onay_kilidi_saglamlik (carbonOnay neonOnay : Bool) :
    yayinaAcilabilir carbonOnay neonOnay = true ↔ (carbonOnay = true ∧ neonOnay = true) := by
  cases carbonOnay <;> cases neonOnay <;> simp [yayinaAcilabilir]

/-- Reopen-prevention gate for `EYLEM-21404`: all rows complete and >= 5 `TEYIT`. -/
def tumSatirlarTam : List KaynakKaydi → Bool
  | [] => true
  | r :: rs => zorunluAlanlarTam r && tumSatirlarTam rs

def eylem21404KapanisKapisi (xs : List KaynakKaydi) : Bool :=
  tumSatirlarTam xs && Nat.ble 5 (teyitSayisi xs)

/-- Theorem 8: Passing `eylem21404KapanisKapisi` guarantees >= 5 verified records
    and complete mandatory metadata across the entire ledger. -/
theorem eylem21404KapanisKapisi_saglamlik
    (xs : List KaynakKaydi)
    (hGate : eylem21404KapanisKapisi xs = true) :
    5 ≤ teyitSayisi xs ∧ tumSatirlarTam xs = true := by
  simp only [eylem21404KapanisKapisi, Bool.and_eq_true, Nat.ble_eq] at hGate
  exact ⟨hGate.2, hGate.1⟩

end KaynakDefteri21404
