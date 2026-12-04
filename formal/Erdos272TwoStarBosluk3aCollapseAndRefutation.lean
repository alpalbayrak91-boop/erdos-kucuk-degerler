/-!
# Erdős #272 — İki-Yıldız Rejimi: BOŞLUK 3a (`[N] \ {x} ∈ F_y`)
# Küçük `m_y` İçin Evrensel `d = 1` Aralık Çöküşü ve Bağımsız 3a Eşitsizliğinin Çürütülmesi

- **Paket:** `STRAT-EDFB54D3D3` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Derleme:** Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), Mathlib bağımlılığı yok.
- **Kural:** `sorry` yok, `native_decide` yok, yeni `axiom` yok.
- **Şeffaflık Notu:**
  - `ap_step_ge_two_span`, `bosluk3a_small_my_forces_d_eq_1`, `bosluk3a_interior_x_right_missing`,
    `bosluk3a_interior_x_left_missing`, `bosluk3a_interior_x_forces_min_missing`,
    `bosluk3a_d1_prefix_suffix_surplus`, `bosluk3a_nonstar_obstruction_card` teoremleri
    **evrensel** (`decide` kullanmadan, `omega`/tümevarım ile) kanıtlanmıştır.
  - `bosluk3a_standalone_refuted_N10_by_decide`, `bosluk3a_standalone_refuted_N14_by_decide` ve
    `bosluk3a_N10_38sets_pairwise_ap_by_decide` teoremleri sonlu sayı/küme tanıkları olup
    **`decide` ile doğrulanmıştır**.
-/

set_option autoImplicit false

namespace Erdos272.Bosluk3a

/-- 1) Evrensel Lemma: `[1..N]` içinde `k ≥ 1` öğeli ve ortak farkı `d ≥ 2` olan bir AP
    `2 * k ≤ N + 1` sınırını sağlar (`decide` yok). -/
theorem ap_step_ge_two_span (N a k d : Nat)
    (ha : 1 ≤ a) (hk : 1 ≤ k) (hd : 2 ≤ d)
    (hmax : a + (k - 1) * d ≤ N) :
    2 * k ≤ N + 1 := by
  have hmul : (k - 1) * 2 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd
  omega

/-- 2) Evrensel Teorem (BOŞLUK 3a — Küçük `m_y` İçin `d = 1` Aralık Çöküşü, `decide` yok):
    `Q = [N] \ {x} ∈ F_y` iken `B ∈ F_y \ {Q}` kümesi `[1..N]` içinde `k ≥ 2` öğeli, ortak farkı
    `d ≥ 1` olan bir AP olsun. Eksik öğe sayısı `m_B = (N - 1) - k` için `2 * m_B + 4 ≤ N`
    (özellikle `m_B ≤ m_y` ve `2 * m_y + 4 ≤ N`) sağlanıyorsa **`d = 1`** zorunludur. -/
theorem bosluk3a_small_my_forces_d_eq_1 (N a k d m_y : Nat)
    (ha : 1 ≤ a) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hmax : a + (k - 1) * d ≤ N)
    (_hk_le : k ≤ N - 1)
    (hmB_le : (N - 1) - k ≤ m_y)
    (hmy_small : 2 * m_y + 4 ≤ N) :
    d = 1 := by
  by_cases hge2 : 2 ≤ d
  · have hspan := ap_step_ge_two_span N a k d ha (by omega) hge2 hmax
    omega
  · omega

/-- 3a) Evrensel Lemma (İç `x`, `y > x` durumu, `decide` yok):
    `B = [a, a + k - 1] ⊆ [1..N] \ {x}` ardışık aralığı `y > x` içeriyorsa `a ≥ x + 1`
    olmak zorundadır, dolayısıyla `m_B = (N - 1) - k ≥ x - 1`. -/
theorem bosluk3a_interior_x_right_missing (N x y a k : Nat)
    (hx_lo : 2 ≤ x) (_hx_hi : x ≤ N - 1)
    (hy_gt : x < y) (_hy_in_lo : a ≤ y) (hy_in_hi : y ≤ a + k - 1)
    (_hk : 1 ≤ k) (hmax : a + k - 1 ≤ N)
    (hx_not_in : ¬ (a ≤ x ∧ x ≤ a + k - 1)) :
    x - 1 ≤ (N - 1) - k := by
  have ha_gt : x + 1 ≤ a := by omega
  omega

/-- 3b) Evrensel Lemma (İç `x`, `y < x` durumu, `decide` yok):
    `B = [a, a + k - 1] ⊆ [1..N] \ {x}` ardışık aralığı `y < x` içeriyorsa `a + k - 1 ≤ x - 1`
    olmak zorundadır, dolayısıyla `m_B = (N - 1) - k ≥ N - x`. -/
theorem bosluk3a_interior_x_left_missing (N x y a k : Nat)
    (hx_lo : 2 ≤ x) (_hx_hi : x ≤ N - 1)
    (ha : 1 ≤ a) (hy_lt : y < x) (hy_in_lo : a ≤ y) (_hy_in_hi : y ≤ a + k - 1)
    (hk : 1 ≤ k)
    (hx_not_in : ¬ (a ≤ x ∧ x ≤ a + k - 1)) :
    N - x ≤ (N - 1) - k := by
  have hhi_lt : a + k - 1 ≤ x - 1 := by omega
  omega

/-- 3c) Evrensel Sonuç (İç `x` Bileşen Engeli, `decide` yok):
    `2 ≤ x ≤ N - 1` ve `y ≠ x` için `[1..N] \ {x}` içindeki herhangi bir `d = 1` aralığı
    `m_B ≥ min (x - 1) (N - x)` sağlar. -/
theorem bosluk3a_interior_x_forces_min_missing (N x y a k : Nat)
    (hx_lo : 2 ≤ x) (hx_hi : x ≤ N - 1)
    (ha : 1 ≤ a) (_hxy : y ≠ x) (hy_in_lo : a ≤ y) (hy_in_hi : y ≤ a + k - 1)
    (hk : 1 ≤ k) (hmax : a + k - 1 ≤ N)
    (hx_not_in : ¬ (a ≤ x ∧ x ≤ a + k - 1)) :
    Nat.min (x - 1) (N - x) ≤ (N - 1) - k := by
  by_cases hlt : y < x
  · have h := bosluk3a_interior_x_left_missing N x y a k hx_lo hx_hi ha hlt hy_in_lo hy_in_hi hk hx_not_in
    have hmin : Nat.min (x - 1) (N - x) ≤ N - x := Nat.min_le_right _ _
    omega
  · have hgt : x < y := by omega
    have h := bosluk3a_interior_x_right_missing N x y a k hx_lo hx_hi hgt hy_in_lo hy_in_hi hk hmax hx_not_in
    have hmin : Nat.min (x - 1) (N - x) ≤ x - 1 := Nat.min_le_left _ _
    omega

/-- 4) Evrensel Özdeşlik (Önek-Sonek `d = 1` Aralık Artığı, `decide` yok):
    `(P + 1) * (S + 1) = 1 + (P + S) + P * S`. -/
theorem bosluk3a_d1_prefix_suffix_surplus (P S : Nat) :
    (P + 1) * (S + 1) = 1 + (P + S) + P * S := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- Yardımcı: Tekrarsız liste içerme kardinalite sınırı (pure-Init). -/
theorem nodup_subset_length_le {α : Type} [DecidableEq α]
    (xs ys : List α)
    (hnodup : xs.Nodup)
    (hsub : ∀ u ∈ xs, u ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x rest ih =>
    have hx_not_in : x ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hx_in : x ∈ ys := hsub x (List.mem_cons_self ..)
    let ys' := ys.erase x
    have hsub' : ∀ u ∈ rest, u ∈ ys' := by
      intro u hu
      have hu_in : u ∈ ys := hsub u (List.mem_cons_of_mem x hu)
      have hne : u ≠ x := fun heq => hx_not_in (heq ▸ hu)
      exact (List.mem_erase_of_ne hne).mpr hu_in
    have hle := ih ys' hrest_nodup hsub'
    have hlen_erase : ys'.length = ys.length - 1 := List.length_erase_of_mem hx_in
    have hy_pos : 1 ≤ ys.length := by
      cases ys with
      | nil => cases hx_in
      | cons _ _ => simp
    simp only [List.length_cons]
    omega

/-- 5) Evrensel Lemma (Yıldızsızlık Engeli — `F_x ≠ ∅` Koşulunun Zorunluluğu, `decide` yok):
    `A_0 ∈ F_x` (`x ∈ A_0, y ∉ A_0`) için `A0_rest = A_0 \ {x}` olsun.
    `P_y` içindeki her `{y, u}` üyesi `A_0` ile kesişmek zorunda olduğundan `u ∈ A0_rest`,
    dolayısıyla `|P_y| ≤ |A_0 \ {x}|`. -/
theorem bosluk3a_nonstar_obstruction_card
    (P_y A0_rest : List Nat)
    (hnodup : P_y.Nodup)
    (hinter : ∀ u ∈ P_y, u ∈ A0_rest) :
    P_y.length ≤ A0_rest.length :=
  nodup_subset_length_le P_y A0_rest hnodup hinter

/-! ### 6) Sonlu Çürütme Tanıkları (`decide` ile Doğrulanmıştır)
Aşağıdaki teoremler, `F_x ≠ ∅` koşulu olmadan bağımsız BOŞLUK 3a eşitsizliğinin
(`|F_y| ≤ 1 + m_y + |Q_{F_y}|`) `N = 10` (`x = 1, y = 6`) ve `N = 14` (`x = 1, y = 8`)
örneklerinde çürütüldüğünü sonlu **`decide`** kontrolüyle doğrular. -/

/-- `[1..M]` içinde `y'` öğesini içeren `≥ 2` öğeli tüm AP'lerin kesin sayısı. -/
def apStarCount (M y' : Nat) : Nat :=
  (List.range (M - 1)).foldl
    (fun acc idx =>
      let d := idx + 1
      let l := (y' - 1) / d
      let r := (M - y') / d
      acc + ((l + 1) * (r + 1) - 1))
    0

/-- Sonlu `decide` kontrolü: `N = 10` (`M = 9, y' = 5`, yani `x = 1, y = 6`) için
    `|F_y| = 38 > 37 = 1 + 8 + 28 = 1 + m_y + |Q_{F_y}|`. -/
theorem bosluk3a_standalone_refuted_N10_by_decide :
    apStarCount 9 5 = 38 ∧ 38 > 1 + 8 + 8 * 7 / 2 := by
  decide

/-- Sonlu `decide` kontrolü: `N = 14` (`M = 13, y' = 7`, yani `x = 1, y = 8`) için
    `|F_y| = 80 > 79 = 1 + 12 + 66 = 1 + m_y + |Q_{F_y}|`. -/
theorem bosluk3a_standalone_refuted_N14_by_decide :
    apStarCount 13 7 = 80 ∧ 80 > 1 + 12 + 12 * 11 / 2 := by
  decide

/-- Sıralı listenin boş olmayan AP olup olmadığını denetler (yapısal özyineleme). -/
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

/-- Artan sıralı `A` ile `B` listesinin yapısal özyinelemeli kesişimi. -/
def listInter (A B : List Nat) : List Nat :=
  A.filter (fun x => B.contains x)

/-- `[2..10]` içinde `y = 6` içeren `≥ 2` öğeli tüm 38 AP'yi üretir. -/
def addRList (d l : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, cur =>
    if l >= 1 then
      let len := l + 1
      let start := 6 - l * d
      cur ++ [(List.range len).map (fun i => start + i * d)]
    else cur
  | r' + 1, cur =>
    let r := r' + 1
    let len := l + r + 1
    let start := 6 - l * d
    let cur' := cur ++ [(List.range len).map (fun i => start + i * d)]
    addRList d l r' cur'

def addLList (d rmax : Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, cur => addRList d 0 rmax cur
  | l' + 1, cur => addLList d rmax l' (addRList d (l' + 1) rmax cur)

def n10ApStar : List (List Nat) :=
  ([1, 2, 3, 4] : List Nat).foldl (fun acc d =>
    addLList d ((10 - 6) / d) ((6 - 2) / d) acc) []

/-- Sonlu `decide` kontrolü: `N = 10, x = 1, y = 6` için 38 kümenin tamamının
    (i) boyu 38, (ii) `Q = [2..10]` kümesini içerdiği ve (iii) ikişer ikişer boş olmayan
    AP'de kesiştiği doğrulanır. -/
theorem bosluk3a_N10_38sets_pairwise_ap_by_decide :
    n10ApStar.length = 38 ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10] ∈ n10ApStar) ∧
    (n10ApStar.all (fun A => n10ApStar.all (fun B => isNonEmptyAP (listInter A B)))) = true := by
  decide

#print axioms ap_step_ge_two_span
#print axioms bosluk3a_small_my_forces_d_eq_1
#print axioms bosluk3a_interior_x_right_missing
#print axioms bosluk3a_interior_x_left_missing
#print axioms bosluk3a_interior_x_forces_min_missing
#print axioms bosluk3a_d1_prefix_suffix_surplus
#print axioms bosluk3a_nonstar_obstruction_card
#print axioms bosluk3a_standalone_refuted_N10_by_decide
#print axioms bosluk3a_standalone_refuted_N14_by_decide
#print axioms bosluk3a_N10_38sets_pairwise_ap_by_decide

end Erdos272.Bosluk3a
