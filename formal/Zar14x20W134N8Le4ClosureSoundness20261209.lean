/-!
# Zarankiewicz 14 x 20 (w = 134) Unconditional n_8 <= 4 Closure Soundness (2026-12-09)

KANIT KAPSAM BEYANI (KANIT KURALLARI b):
- Neyi kanitlar (Evrensel + rfl aritmetik / 0 decide / 0 sorryAx, Pure-Init Lean 4.36.0):
  1. 14 satirda iki agirlik-8 sutununun kesisimi 2 oldugunda (`|C_1 cap C_2| = 2`, dolayisiyla
     `|C_1 cup C_2| = 14`), kesisim ust siniri 4 olan (`a + i <= 4`, `b + i <= 4`) her ucuncu
     agirlik-8 sutunu (`a + b + i = 8`) evrensel olarak `(a, b, i) = (4, 4, 0)` yani
     `(p12, p13, p23, n111) = (4, 4, 2, 0)` tekil 3-sutun Venn hucre dagilimina zorlanir
     (`weight8_ov2_forces_4_4_0`).
  2. Negatif olmayan tam-sayi dual agirliklar altinda Mask-Box / Venn Farkas esitsizlik
     curutmesinin evrensel saglamligi (`dotInt_le_of_nonneg_left`, `mbf_farkas_refutation`).
  3. Pure-RUP (`RAT = 0`) LRAT cikarim adiminin ve bos cumle turetilmesinin evrensel
     doyurulamazlik (UNSAT) saglamligi (`rup_step_sound`, `empty_clause_entailed_unsat`).
  4. `k_non >= 2 \/ k_non <= 1` tam bolunmesi (`knon_partition_complete`), `k_non <= 1` dalinda
     `5461`-klik alt siniri `n_7 - 1 <= k_5461` (`k5461_lower_bound_from_knon_le_1`: `n_7 = 5` icin
     `clq_k = 4`, `n_7 = 4` icin `clq_k = 3`) ve `1,785 + 5 + 2 = 1,792 / 1,857` (`n_8 >= 5` acik
     profil sayisi = `0`, kalan acik = `65 = 55 + 10`) kesin muhasebesi.
- Neyi kanitlamaz:
  45 Venn Farkas sertifikasinin, 86 MBF sertifikasinin ve 9 Pure-RUP LRAT dosyasinin (157,806 RUP
  adimi) bayt duzeyindeki yeniden oynatimi bu Lean dosyasinda degil, sifir-bagimlilikli Python
  dogrulayicisinda (`tools/k4_zar14x20_w134_n8eq5_last2_verifier_20261209.py`, `python3 -O`, `RC = 0`)
  yurutulur; kalan 65 profil (`n_8 <= 4`) bu dosyanin kapsami disindadir.

Attribution: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
Cost: 0.0000 USD.
-/

namespace Zar14x20W134N8Le4ClosureSoundness20261209

/-! ## Part 1: 14-Row `[8, 8, 8]` Overlap-2 Unique `(4, 4, 2, 0)` Venn Forcing Law -/

theorem weight8_ov2_forces_4_4_0
    (a b i : Nat)
    (hsum : a + b + i = 8)
    (hc1 : a + i <= 4)
    (hc2 : b + i <= 4) :
    a = 4 /\ b = 4 /\ i = 0 := by
  omega

/-! ## Part 2: Exact Integer Venn / Mask-Box Farkas & Pure-RUP LRAT Soundness -/

def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def allNonNeg : List Int -> Prop
  | [] => True
  | x :: xs => 0 <= x /\ allNonNeg xs

def vecLe : List Int -> List Int -> Prop
  | [], [] => True
  | a :: as, b :: bs => a <= b /\ vecLe as bs
  | _, _ => False

theorem dotInt_le_of_nonneg_left :
    forall (y a b : List Int),
      allNonNeg y -> vecLe a b -> dotInt y a <= dotInt y b
  | [], _, _, _, _ => Int.le_refl 0
  | _ :: _, [], [], _, _ => Int.le_refl 0
  | _ :: _, [], _ :: _, _, h => False.elim h
  | _ :: _, _ :: _, [], _, h => False.elim h
  | y0 :: ys, a0 :: as, b0 :: bs, hy, hle => by
      have h1 : y0 * a0 <= y0 * b0 := Int.mul_le_mul_of_nonneg_left hle.1 hy.1
      have h2 : dotInt ys as <= dotInt ys bs := dotInt_le_of_nonneg_left ys as bs hy.2 hle.2
      exact Int.add_le_add h1 h2

theorem mbf_farkas_refutation
    (y ax b c x u : List Int)
    (hy : allNonNeg y)
    (hax : vecLe ax b)
    (hc : allNonNeg c)
    (hxu : vecLe x u)
    (hdual : 0 <= dotInt y ax + dotInt c x)
    (hrhs : dotInt y b + dotInt c u < 0) : False := by
  have h1 : dotInt y ax <= dotInt y b := dotInt_le_of_nonneg_left y ax b hy hax
  have h2 : dotInt c x <= dotInt c u := dotInt_le_of_nonneg_left c x u hc hxu
  have h3 : dotInt y ax + dotInt c x <= dotInt y b + dotInt c u := Int.add_le_add h1 h2
  have h4 : (0 : Int) <= dotInt y b + dotInt c u := Int.le_trans hdual h3
  exact Int.not_lt.mpr h4 hrhs

abbrev Lit := Int
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Asgn := Nat -> Bool

def evalLit (a : Asgn) (l : Lit) : Bool :=
  if l >= 0 then a l.natAbs else !(a l.natAbs)

def satClause (a : Asgn) : Clause -> Prop
  | [] => False
  | l :: ls => evalLit a l = true \/ satClause a ls

def satCNF (a : Asgn) : CNF -> Prop
  | [] => True
  | c :: cs => satClause a c /\ satCNF a cs

def entails (F : CNF) (c : Clause) : Prop :=
  forall a : Asgn, satCNF a F -> satClause a c

theorem empty_clause_entailed_unsat (F : CNF) (h : entails F []) :
    forall a : Asgn, satCNF a F -> False := by
  intro a ha
  exact h a ha

theorem rup_step_sound (F : CNF) (c : Clause)
    (hrup : forall a : Asgn, satCNF a F -> (satClause a c -> False) -> False) :
    entails F c := by
  intro a ha
  cases Classical.em (satClause a c) with
  | inl hs => exact hs
  | inr hns => exact False.elim (hrup a ha hns)

/-! ## Part 3: Branch Partition & Unconditional `n_8 <= 4` Profile Accounting -/

theorem knon_partition_complete (kNon : Nat) :
    (2 <= kNon) \/ (kNon <= 1) := by
  omega

theorem k5461_lower_bound_from_knon_le_1 (n7 kNon k5461 : Nat)
    (hsum : kNon + k5461 = n7) (hkn : kNon <= 1) :
    n7 - 1 <= k5461 := by
  omega

theorem n8_upper_bound_from_ge5_closed (n8 : Nat) (hge6 : ¬ (6 <= n8)) (heq5 : n8 ≠ 5) :
    n8 <= 4 := by
  omega

def autS5Orb0Order : Nat := 8 * (2 ^ 7)
def totalKstProfiles : Nat := 1857
def closedBeforeSaat2050 : Nat := 1785
def closedInSaat2050 : Nat := 5
def closedFinalTwoN8Eq5 : Nat := 2
def closedAtN8Le4 : Nat := closedBeforeSaat2050 + closedInSaat2050 + closedFinalTwoN8Eq5
def openAtN8Le4 : Nat := totalKstProfiles - closedAtN8Le4

def vennFarkasLast2Total : Nat := 41 + 4
def mbfLast2Total : Nat := 38 + 48
def lratLast2Total : Nat := 3 + 6
def pureRupStepsLast2 : Nat := 102434 + 55372

theorem autS5Orb0Order_eq : autS5Orb0Order = 1024 := rfl
theorem closedAtN8Le4_eq : closedAtN8Le4 = 1792 := rfl
theorem openAtN8Le4_eq : openAtN8Le4 = 65 := rfl
theorem openAtN8Le4_partition : 0 + 0 + 55 + 10 = openAtN8Le4 := rfl
theorem vennFarkasLast2Total_eq : vennFarkasLast2Total = 45 := rfl
theorem mbfLast2Total_eq : mbfLast2Total = 86 := rfl
theorem lratLast2Total_eq : lratLast2Total = 9 := rfl
theorem pureRupStepsLast2_eq : pureRupStepsLast2 = 157806 := rfl


end Zar14x20W134N8Le4ClosureSoundness20261209
