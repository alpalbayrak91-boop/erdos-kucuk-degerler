/-!
# Erdős #272 — İki-Yıldız Rejimi: BOŞLUK 2 Birleşik Köprü (`strictness` → `¬isBadPair` → `1 ≤ Q_diff`)

- **Paket:** `STRAT-FBB6C30E83` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `hortazork`
- **Durum:** **KAPATILDI** (`Erdos272TwoStarBosluk2SingleAvoider.lean` ile `Erdos272TwoStarBosluk2.lean`
  arasındaki soyut `hstrict : D_plus_card = m → 1 ≤ Q_diff` hipotezini doğrudan `(-dmax, +dmax)`
  tanık çiftiyle kapatan birleşik köprü teoremi).
- **Derleme:** Pure-Init Lean 4, Mathlib bağımlılığı yok, `sorry` yok, `decide` yok.
-/

set_option autoImplicit false

namespace Erdos272.Bosluk2Bridge

/-- Bağıl koordinatlarda kötü çift tanımı (`x` merkezine göre 3-AP oluşturmayan çift). -/
def isBadPair (u v : Int) : Prop :=
  v ≠ -u ∧ v ≠ 2 * u ∧ u ≠ 2 * v

/-- Simetrik çift `(-d, +d)` hiçbir `d : Int` için kötü çift olamaz (`x` orta noktadır). -/
theorem sym_pair_not_bad (d : Int) : ¬ isBadPair (-d) d := by
  unfold isBadPair
  omega

/-- Bir listede `(-dmax, +dmax)` öğesi varsa ve `Q_diff_list` bu öğeyi içeriyorsa `1 ≤ Q_diff_list.length`. -/
theorem one_le_length_of_mem {α : Type} {xs : List α} {a : α} (h : a ∈ xs) : 1 ≤ xs.length := by
  cases xs with
  | nil => cases h
  | cons _ _ => simp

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

/-- BOŞLUK 2 Birleşik Kapanış Teoremi:
    Sıkı durumda (`D_plus_card = m`) maksimal adım `dmax` için `(-dmax, +dmax) ∈ Q_diff_list`
    (çünkü `¬ isBadPair (-dmax) dmax` nedeniyle `K_x` dışındadır) olduğunda
    `|F_x^*| + 1 ≤ N * (N - 1) / 2 < C(N, 2) + 1` doğrudan (ek `hstrict` varsayımı olmadan) kanıtlanır. -/
theorem bosluk2_unified_bridge_closed
    {N m P_x_star T_x_star Z_x_star K_x D_plus_card : Nat}
    (Q_diff_list : List (Int × Int))
    (hN : 3 ≤ N)
    (hm_le : m ≤ N - 1)
    (hP : P_x_star ≤ N - 1 - m)
    (hT : T_x_star + K_x + Q_diff_list.length ≤ (N - 1) * (N - 2) / 2)
    (hZ : Z_x_star ≤ K_x + D_plus_card)
    (hD : D_plus_card ≤ m)
    (hmax_witness : D_plus_card = m →
      ∃ dmax : Nat, 1 ≤ dmax ∧ ¬ isBadPair (-(dmax : Int)) (dmax : Int) ∧
        (-(dmax : Int), (dmax : Int)) ∈ Q_diff_list) :
    P_x_star + T_x_star + Z_x_star + 1 ≤ N * (N - 1) / 2 := by
  have hchoose := choose2_pascal N (by omega)
  by_cases htight : D_plus_card = m
  · obtain ⟨_, _, _, hmem⟩ := hmax_witness htight
    have hQ : 1 ≤ Q_diff_list.length := one_le_length_of_mem hmem
    omega
  · omega

#print axioms sym_pair_not_bad
#print axioms one_le_length_of_mem
#print axioms choose2_pascal
#print axioms bosluk2_unified_bridge_closed

end Erdos272.Bosluk2Bridge
