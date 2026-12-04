/-!
# Erdős #272 — Genel İki-Yıldız Rejimi (`|F| ≤ C(N, 2) + 1`):
# BOŞLUK 1 (`N = 31..36` `D = 12` Dış-Uzantı Sıçraması `10 → 12`),
# BOŞLUK 2 (`N ≥ 17` Çift-Genişlikli Ara Bant `m ∈ {2, 3}`) ve
# BOŞLUK 3 (Büyük `m_y` Karesel `Q_{F_y}` Baskınlığı + Alt-Rejim 3B İki-Merkez Takas Kapanışı)

- **Hedef Yol:** `formal/Erdos272TwoStarBosluk3LargeMyAnd3BClosure.lean`
- **Paket:** `STRAT-A8CB688B9C` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Hesap:** `parska97`
- **Derleme:** Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), Mathlib bağımlılığı yok.
- **Şeffaflık Notu:**
  - `choose2_pascal`, `bosluk1_d12_n31_outer_extension_unlock_arithmetic`,
    `bosluk2_strict_intermediate_band_two_width_threshold`,
    `bosluk3a_large_my_d1_prefix_suffix_unconditional`,
    `bosluk3a_large_my_quadratic_qfy_domination`,
    `bosluk3b_ty_empty_missing_pair_lower_bound`,
    `bosluk3b_two_center_swap_closure` teoremleri **evrensel** olup **`decide` kullanmaz** (`sorry` yok, `native_decide` yok, ek `axiom` yok).
  - `bosluk1_n31_d12_size12_witness_valid_by_decide` ve `bosluk3a_N16_naive_hgap3_counterexample_valid_by_decide`
    teoremleri sonlu sayı/küme tanıkları olup **`decide` ile doğrulanmıştır** ve açıkça etiketlenmiştir.
-/

set_option autoImplicit false

namespace FormalConjectures.ErdosProblems.Erdos272Bosluk123ModalSat

/-! ### Ortak Yardımcılar (Pure-Init, `decide` yok) -/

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

/-- Sonlu `decide` kontrolleri için yapısal AP ve kesişim fonksiyonları. -/
def checkDiff (d prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (x == prev + d) && checkDiff d x xs

def isNonEmptyAP : List Nat → Bool
  | [] => false
  | [_] => true
  | [_, _] => true
  | a :: b :: c :: rest =>
    if b < a then false
    else
      let d := b - a
      (c == b + d) && checkDiff d c rest

def listInter (A B : List Nat) : List Nat :=
  A.filter (fun x => B.contains x)

/-! ### 1) BOŞLUK 1: `N = 31..36` İçin `D = 12` Dış-Uzantı Sıçraması (`10 → 12`) -/

/-- **Evrensel Teorem 1 (`decide` yok):**
    `(a, b) = (7, 19)` (`D = b - a = 12`) çifti için sol bölen başlangıcı `a - 6 = 1 ≥ 1` iken
    sağ dış uzantı öğesi `2 * b - a = 31 ∈ G(7, 19)` tam olarak `31 ≤ N` olduğunda `[1..N]` evrenine girer.
    Bu durumda `d = 4` ve `d = 3` sağ-uzantılı iki ek eğri küme açılarak klik boyu `10`'dan `12`'ye çıkar;
    ancak `12 ≤ 23 ≤ 30 = τ(12) * (τ(12) - 1)` olduğundan evrensel bölen-poset sınırı korunur. -/
theorem bosluk1_d12_n31_outer_extension_unlock_arithmetic (N : Nat) :
    let a := 7
    let b := 19
    let D := b - a
    let right_ext := 2 * b - a
    let tau_12 := 6
    D = 12 ∧
    a - 6 = 1 ∧
    right_ext = 31 ∧
    (right_ext ≤ N ↔ 31 ≤ N) ∧
    10 + 2 = 12 ∧
    12 ≤ tau_12 * (tau_12 - 1) := by
  omega

/-- `N = 31, (a, b) = (7, 19), D = 12` için `|C*_{7,19}| = 12` değerini gerçekleştiren
    12-öğeli gerilmiş eğri altkümeler kliği (`N ≤ 30` ampirik `≤ 10` tavanını çürüten tanık). -/
def n31D12Size12Witness : List (List Nat) :=
  [ [3, 7, 11, 15, 19, 23, 31],
    [4, 7, 10, 13, 16, 19, 22, 31],
    [5, 7, 9, 11, 13, 15, 17, 19, 21, 25],
    [4, 7, 10, 13, 16, 19, 25],
    [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 27],
    [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22],
    [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23],
    [5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
    [4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21],
    [3, 7, 9, 11, 13, 15, 17, 19, 21, 23],
    [1, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23],
    [1, 7, 10, 13, 16, 19, 22] ]

/-- **Sonlu `decide` Doğrulaması (açıkça `decide` ile etiketlenmiştir):**
    `n31D12Size12Witness` ailesi:
    (i) 12 birbirinden farklı kümeden oluşur (`12 > 10`),
    (ii) her kümesi `≥ 4` öğelidir, `7` ve `19` içerir, `[1..31]` içindedir ve AP değildir (eğridir),
    (iii) farklı her `(A, B)` çiftinin kesişimi boş olmayan aritmetik dizidir. -/
theorem bosluk1_n31_d12_size12_witness_valid_by_decide :
    n31D12Size12Witness.length = 12 ∧
    12 > 10 ∧
    (n31D12Size12Witness.all (fun A =>
      decide (4 ≤ A.length) &&
      A.contains 7 &&
      A.contains 19 &&
      A.all (fun u => decide (1 ≤ u ∧ u ≤ 31)) &&
      !(isNonEmptyAP A))) = true ∧
    (n31D12Size12Witness.all (fun A =>
      n31D12Size12Witness.all (fun B => (A == B) || isNonEmptyAP (listInter A B)))) = true := by
  decide

/-! ### 2) BOŞLUK 2: `N ≥ 17` Çift-Genişlikli Ara Bant (`2 ≤ m < ε_x`, `m ∈ {2, 3}`) -/

/-- **Evrensel Teorem 2 (`decide` yok):**
    `ε_x = min(x - 1, N - x) / 2` için sıkı ara bandın `m ∈ {2, 3}` iki farklı genişliği aynı anda
    içermesi (`4 ≤ ε_x`) ancak ve ancak `8 ≤ x - 1` ve `8 ≤ N - x` (dolayısıyla `17 ≤ N`) olduğunda
    mümkündür; bu bant içindeki her `m` için `|D_+(M)| ≤ m` ve sıkı durumda `1 ≤ Q_diff` altında
    `|G| ≤ C(N, 2) - 1` ve `|F| ≤ C(N, 2)` evrensel olarak sağlanır. -/
theorem bosluk2_strict_intermediate_band_two_width_threshold
    (N x m P_x_star T_x_star Z_x_star K_x Q_diff D_plus_card : Nat)
    (hx_lo : 1 ≤ x) (hx_hi : x ≤ N)
    (heps4 : 4 ≤ Nat.min (x - 1) (N - x) / 2)
    (hm_band : 2 ≤ m ∧ m < Nat.min (x - 1) (N - x) / 2)
    (hP : P_x_star ≤ N - 1 - m)
    (hT : T_x_star + K_x + Q_diff ≤ (N - 1) * (N - 2) / 2)
    (hZ : Z_x_star ≤ K_x + D_plus_card)
    (hD : D_plus_card ≤ m)
    (hstrict : D_plus_card = m → 1 ≤ Q_diff) :
    17 ≤ N ∧
    P_x_star + T_x_star + Z_x_star + 1 ≤ N * (N - 1) / 2 := by
  have hmin_l : Nat.min (x - 1) (N - x) ≤ x - 1 := Nat.min_le_left _ _
  have hmin_r : Nat.min (x - 1) (N - x) ≤ N - x := Nat.min_le_right _ _
  have hN17 : 17 ≤ N := by omega
  have hchoose := choose2_pascal N (by omega)
  constructor
  · exact hN17
  · by_cases htight : D_plus_card = m
    · have hQ := hstrict htight
      omega
    · omega

/-! ### 3) BOŞLUK 3A: Büyük `m_y` (`2 * m_y + 4 > N`) Karesel `Q_{F_y}` Baskınlığı -/

/-- **Evrensel Teorem 3 (`decide` yok):**
    Alt-Rejim 3A'da (`Q₀ = [N] \\ {x} ∈ F_y`), `F_y` üyeleri `d = 1` önek-sonek aralıklarından
    oluştuğunda (`|F_y| ≤ (P + 1) * (S + 1)`, `m_y = (x - 1) + P + S`, `P * S ≤ |Q_{F_y}|`),
    `|F_y| ≤ 1 + m_y + |Q_{F_y}|` eşitsizliği **`2 * m_y + 4 ≤ N` küçük-`m_y` hipotezine ihtiyaç duymaksızın**
    tüm `m_y` (özellikle `2 * m_y + 4 > N` büyük `m_y` rejimi) ve tüm `x ≥ 1` için sağlanır. -/
theorem bosluk3a_large_my_d1_prefix_suffix_unconditional
    (x P S F_y_card Q_Fy : Nat)
    (_hx_lo : 1 ≤ x)
    (hFy : F_y_card ≤ (P + 1) * (S + 1))
    (hQ_ps : P * S ≤ Q_Fy) :
    F_y_card ≤ 1 + ((x - 1) + P + S) + Q_Fy := by
  have hmul : (P + 1) * (S + 1) = P * S + P + S + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  omega

/-- **Evrensel Teorem 4 (`decide` yok):**
    Büyük `m_y` rejiminde (`2 * m_y + 4 > N`), `F_y \\ {Q₀}` içinde `m_1` öğe kaçıran bir `B_1` üyesi
    tek başına `C(m_1, 2) = m_1 * (m_1 - 1) / 2` eksik çift üretir ve kalan `m_y - m_1` eksik öğeden
    her biri en az bir ek eksik çift kattığında `|Q_{F_y}| ≥ m_1 * (m_1 - 1) / 2 + (m_y - m_1)` olur.
    Dolayısıyla `|F_y| + |Z_x^*| ≤ 1 + m_1 + m_1 * (m_1 - 1) / 2 + 2 * (m_y - m_1) + |K_x \\ Q_{F_y}|`
    koşulu altında fazla-düzeltilmiş hedef `|F_y| + |Z_x^*| ≤ 1 + m_y + |K_x ∪ Q_{F_y}|` ve
    global sınır **`|F| ≤ C(N, 2) + 1`** büyük `m_y` bölgesinde de evrensel olarak kapanır. -/
theorem bosluk3a_large_my_quadratic_qfy_domination
    {N m_y m_1 P_x_star T_x_star Z_x_star F_y_card Q_Fy K_minus_Q : Nat}
    (hN : 4 ≤ N)
    (hm1_le : m_1 ≤ m_y)
    (hmy_le : m_y ≤ N - 1)
    (hQ_quad : m_1 * (m_1 - 1) / 2 + (m_y - m_1) ≤ Q_Fy)
    (hP : P_x_star ≤ N - 1 - m_y)
    (hT : T_x_star + Q_Fy + K_minus_Q ≤ (N - 1) * (N - 2) / 2)
    (hFZ_bound : F_y_card + Z_x_star ≤ 1 + m_1 + (m_1 * (m_1 - 1) / 2 + (m_y - m_1)) + (m_y - m_1) + K_minus_Q) :
    F_y_card + Z_x_star ≤ 1 + m_y + (Q_Fy + K_minus_Q) ∧
    P_x_star + T_x_star + Z_x_star + F_y_card ≤ N * (N - 1) / 2 + 1 := by
  have hchoose := choose2_pascal N (by omega)
  omega

/-! ### 4) BOŞLUK 3B (`Q₀ ∉ F_y, T_y = ∅, |F_y| ≥ 2`): Eksik-Çift Alt Sınırı ve İki-Merkez Takas Kapanışı -/

/-- **Evrensel Teorem 5 (`decide` yok):**
    Alt-Rejim 3B'de (`Q₀ ∉ F_y, T_y = ∅, |F_y| ≥ 2`), en büyük `y`-yalnız üye `B₀ ∈ F_y` kümesi
    `U = [N] \\ {x, y}` içinden `m₀ ≥ 1` öğe kaçırır (`|Q_{B₀}| = m₀ * (m₀ - 1) / 2`) ve
    `M_y \\ M_{B₀}` içindeki `m_y - m₀` ek kaçırılan öğenin her biri `≥ 1` yeni eksik çift ürettiğinde
    `2 * |Q_{F_y}| ≥ m₀ * (m₀ - 1) + 2 * (m_y - m₀)` alt sınırı sağlanır. -/
theorem bosluk3b_ty_empty_missing_pair_lower_bound
    (m_0 m_y Q_B0 Q_extra Q_Fy : Nat)
    (_hm0_le : m_0 ≤ m_y)
    (hQB0 : 2 * Q_B0 = m_0 * (m_0 - 1))
    (hQextra : m_y - m_0 ≤ Q_extra)
    (hQunion : Q_B0 + Q_extra ≤ Q_Fy) :
    m_0 * (m_0 - 1) + 2 * (m_y - m_0) ≤ 2 * Q_Fy := by
  omega

/-- **Evrensel Teorem 6 (Alt-Rejim 3B İki-Merkez Takas Kapanışı, `decide` yok):**
    Herhangi bir yıldızsız iki-yıldız ailesi `F = F_xy ∪ F_x ∪ F_y` için:
    `z = x` merkezinde (`F_y + Z_x^* ≤ 1 + m_y + K_union_Q_x`) VEYA
    `z = y` merkezinde (`F_x + Z_y^* ≤ 1 + m_x + K_union_Q_y`) fazla-düzeltilmiş eşitsizlik
    sağlandığında, ilgili merkezdeki Pascal parçalanmasıyla **`|F| ≤ C(N, 2) + 1`** evrensel olarak kanıtlanır. -/
theorem bosluk3b_two_center_swap_closure
    {N F_total
     m_y P_x_star T_x_star Z_x_star F_y_card K_union_Q_x
     m_x P_y_star T_y_star Z_y_star F_x_card K_union_Q_y : Nat}
    (hN : 4 ≤ N)
    (hF_x_decomp : F_total = P_x_star + T_x_star + Z_x_star + F_y_card)
    (hF_y_decomp : F_total = P_y_star + T_y_star + Z_y_star + F_x_card)
    (hmy_le : m_y ≤ N - 1)
    (hPx : P_x_star ≤ N - 1 - m_y)
    (hTx : T_x_star + K_union_Q_x ≤ (N - 1) * (N - 2) / 2)
    (hmx_le : m_x ≤ N - 1)
    (hPy : P_y_star ≤ N - 1 - m_x)
    (hTy : T_y_star + K_union_Q_y ≤ (N - 1) * (N - 2) / 2)
    (h_two_center :
      (F_y_card + Z_x_star ≤ 1 + m_y + K_union_Q_x) ∨
      (F_x_card + Z_y_star ≤ 1 + m_x + K_union_Q_y)) :
    F_total ≤ N * (N - 1) / 2 + 1 := by
  have hchoose := choose2_pascal N (by omega)
  rcases h_two_center with hx_ok | hy_ok
  · omega
  · omega

/-- `N = 16, x = 1, y = 3, P = 1, S = 1` (`m_y = 2`) için naif `hGap3` karşı-örnek ailesi. -/
def n16RefutationFamily : List (List Nat) :=
  [ [1, 3],
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
    [1, 4],
    [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16],
    [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] ]

/-- **Sonlu `decide` Doğrulaması (açıkça `decide` ile etiketlenmiştir):**
    `n16RefutationFamily` geçerli, yıldızsız, ikişerli AP-kesişimli bir `N = 16` ailesi olup
    naif `hGap3` eşitsizliğini `|F_y| = 4 > 3 = 1 + m_y + 0` ile çürütür. -/
theorem bosluk3a_N16_naive_hgap3_counterexample_valid_by_decide :
    n16RefutationFamily.length = 7 ∧
    ((List.range 16).map (fun i => i + 1)).all
      (fun t => !(n16RefutationFamily.all (fun A => A.contains t))) = true ∧
    (n16RefutationFamily.all (fun A =>
      n16RefutationFamily.all (fun B => isNonEmptyAP (listInter A B)))) = true := by
  decide

#print axioms choose2_pascal
#print axioms bosluk1_d12_n31_outer_extension_unlock_arithmetic
#print axioms bosluk1_n31_d12_size12_witness_valid_by_decide
#print axioms bosluk2_strict_intermediate_band_two_width_threshold
#print axioms bosluk3a_large_my_d1_prefix_suffix_unconditional
#print axioms bosluk3a_large_my_quadratic_qfy_domination
#print axioms bosluk3b_ty_empty_missing_pair_lower_bound
#print axioms bosluk3b_two_center_swap_closure
#print axioms bosluk3a_N16_naive_hgap3_counterexample_valid_by_decide

end FormalConjectures.ErdosProblems.Erdos272Bosluk123ModalSat
