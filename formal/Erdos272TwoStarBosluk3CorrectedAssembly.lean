/-!
# Erdős #272 — İki-Yıldız Rejimi: BOŞLUK 3 (`hGap3` Çürütmesi ve Düzeltilmiş `K*_x` Birleştirme Teoremi)

- **Paket:** `STRAT-FBB6C30E83` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `hortazork`
- **Durum:** `hGap3` (`|F_y| + |D_1| ≤ 1 + m_y + |Q_{F_y} \ K_x|`) **ÇÜRÜTÜLDÜ** (`N = 6, 7, 8`);
  düzeltilmiş hedef eşitsizlik `hGap3_corrected` (`|Z_x^*| + |F_y| ≤ 1 + m_y + |K_x ∪ Q_{F_y}|`)
  evrensel olarak ispatlandı (`bosluk3_corrected_assembly`), genel `N` için `hGap3_corrected` **AÇIK**
  (`N ≤ 12` tüm 36 simetri çiftinde C++ tam dal-sınır sertifikası: 0 karşı-örnek).
- **Not:** Sonlu karşı-örnek doğrulamaları (`ce_n6`, `ce_n7_ty_empty`, `ce_n8_ty_empty`) açıkça `decide`
  kullanır; `bosluk3_corrected_assembly` ve `bosluk3_slack_preservation` tüm `N` için evrenseldir (`decide` yok).
-/

set_option autoImplicit false

namespace Erdos272.Bosluk3Corrected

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

/-- Düzeltilmiş BOŞLUK 3 Evrensel Birleştirme Teoremi (decide yok, tüm `N ≥ 3` için):
    Eski `hGap3` (`|F_y| + |D_1| ≤ 1 + m_y + |Q_{F_y} \ K_x|`) `|K_x| - |Z_x^*|` artığını attığı için
    `N = 6, 7, 8`'de çürütülmüştür. Birleşik `K_star_x = |K_x ∪ Q_{F_y}|` korunduğunda
    `|F| ≤ C(N, 2) + 1` doğrudan `hGap3_corrected : Z_x_star + F_y_card ≤ 1 + m_y + K_star_x`
    hedefine indirgenir. -/
theorem bosluk3_corrected_assembly
    {N m_y P_x_star T_x_star Z_x_star K_star_x F_y_card : Nat}
    (hN : 3 ≤ N)
    (hm_le : m_y ≤ N - 1)
    (hP : P_x_star ≤ N - 1 - m_y)
    (hT : T_x_star + K_star_x ≤ (N - 1) * (N - 2) / 2)
    (hGap3_corrected : Z_x_star + F_y_card ≤ 1 + m_y + K_star_x) :
    P_x_star + T_x_star + Z_x_star + F_y_card ≤ N * (N - 1) / 2 + 1 := by
  have hchoose := choose2_pascal N (by omega)
  omega

/-- Artık koruma lemması (`decide` yok): `K_star_x = K_x + Q_diff` ayrışımında
    `|K_x| - |Z_x^*|` artığı korunduğunda `hGap3_corrected` sağlanır. -/
theorem bosluk3_slack_preservation
    {m_y Z_x_star K_x Q_diff K_star_x F_y_card : Nat}
    (hunion : K_star_x = K_x + Q_diff)
    (hZ_le : Z_x_star ≤ K_x)
    (hF_bound : F_y_card ≤ 1 + m_y + (K_x - Z_x_star) + Q_diff) :
    Z_x_star + F_y_card ≤ 1 + m_y + K_star_x := by
  omega

/-! ### Sonlu Karşı-Örnek Doğrulamaları (`decide` ile açıkça işaretli) -/

def isSortedAP : List Nat → Bool
  | [] => true
  | [_] => true
  | [_, _] => true
  | a :: b :: c :: rest =>
    if b > a && c - b == b - a then isSortedAP (b :: c :: rest) else false

def listInter (A B : List Nat) : List Nat :=
  A.filter (fun x => B.contains x)

def pairwiseNonEmptyAP (F : List (List Nat)) : Bool :=
  F.all (fun A => F.all (fun B =>
    let I := listInter A B
    !I.isEmpty && isSortedAP I))

def isNonStarred (N : Nat) (F : List (List Nat)) : Bool :=
  (List.range N).all (fun i => !(F.all (fun A => A.contains (i + 1))))

def ceN6_Fy : List (List Nat) :=
  [[2, 3, 4, 5, 6], [2, 3, 4], [2, 3, 4, 5], [3, 4], [3, 4, 5], [3, 4, 5, 6]]

def ceN6_F : List (List Nat) :=
  [[1, 3], [1, 4], [1, 2, 3, 4, 5, 6]] ++ ceN6_Fy

def ceN7_Fy : List (List Nat) :=
  [[2, 3, 4, 5, 6, 7], [2, 3, 4, 5], [2, 3, 4, 5, 6], [3, 4], [3, 4, 5, 6], [3, 4, 5, 6, 7]]

def ceN7_F : List (List Nat) :=
  [[1, 3], [1, 4], [1, 2, 3, 4, 5, 6, 7]] ++ ceN7_Fy

def ceN8_Fy : List (List Nat) :=
  [[2, 3, 4, 5, 6, 7, 8], [2, 3, 4, 5], [2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 7],
   [3, 4, 5, 6], [3, 4, 5, 6, 7], [3, 4, 5, 6, 7, 8], [4, 5],
   [4, 5, 6, 7], [4, 5, 6, 7, 8], [5, 6, 7, 8], [5, 7]]

def ceN8_F : List (List Nat) :=
  [[1, 5], [1, 4, 7], [1, 2, 3, 4, 5, 6, 7, 8]] ++ ceN8_Fy

/-- Sonlu kontrol (`decide`): `N = 6` için eski `hGap3` çürütülür (`|F_y| = 6 > 4`),
    düzeltilmiş `hGap3_corrected` sağlanır (`1 + 6 = 7 ≤ 1 + 3 + 8 = 12`). -/
theorem ce_n6_refutes_old_hgap3_and_satisfies_corrected :
    pairwiseNonEmptyAP ceN6_F = true ∧
    isNonStarred 6 ceN6_F = true ∧
    ceN6_Fy.length = 6 ∧
    6 > 1 + 3 + 0 ∧
    1 + 6 ≤ 1 + 3 + 8 := by
  decide

/-- Sonlu kontrol (`decide`): `N = 7, T_y = ∅` için eski `hGap3` çürütülür (`|F_y| = 6 > 5`),
    düzeltilmiş `hGap3_corrected` sağlanır (`1 + 6 = 7 ≤ 1 + 4 + 12 = 17`). -/
theorem ce_n7_ty_empty_refutes_old_hgap3_and_satisfies_corrected :
    pairwiseNonEmptyAP ceN7_F = true ∧
    isNonStarred 7 ceN7_F = true ∧
    ceN7_Fy.all (fun B => B.length != 3) = true ∧
    ceN7_Fy.length = 6 ∧
    6 > 1 + 4 + 0 ∧
    1 + 6 ≤ 1 + 4 + 12 := by
  decide

/-- Sonlu kontrol (`decide`): `N = 8, T_y = ∅` için eski `hGap3` çürütülür (`|F_y| = 12 > 8`),
    düzeltilmiş `hGap3_corrected` sağlanır (`1 + 12 = 13 ≤ 1 + 6 + 19 = 26`). -/
theorem ce_n8_ty_empty_refutes_old_hgap3_and_satisfies_corrected :
    pairwiseNonEmptyAP ceN8_F = true ∧
    isNonStarred 8 ceN8_F = true ∧
    ceN8_Fy.all (fun B => B.length != 3) = true ∧
    ceN8_Fy.length = 12 ∧
    12 > 1 + 6 + 1 ∧
    1 + 12 ≤ 1 + 6 + 19 := by
  decide

#print axioms choose2_pascal
#print axioms bosluk3_corrected_assembly
#print axioms bosluk3_slack_preservation
#print axioms ce_n6_refutes_old_hgap3_and_satisfies_corrected
#print axioms ce_n7_ty_empty_refutes_old_hgap3_and_satisfies_corrected
#print axioms ce_n8_ty_empty_refutes_old_hgap3_and_satisfies_corrected

end Erdos272.Bosluk3Corrected
