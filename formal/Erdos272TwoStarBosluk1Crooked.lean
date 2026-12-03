/-!
# Erdős #272 — İki-Yıldız Rejimi: BOŞLUK 1 (`|C*_{a,b}| = O(N)` Genel Sınır)

- **Paket:** `STRAT-1AA362A8D3` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Durum:** **KISMİ / AÇIK BOŞLUK (`BOSLUK 1: ACIK`)**
- **Derleme:** Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), Mathlib bağımlılığı yok.
- **Kural:** `sorry` yok, `native_decide` yok, yeni `axiom` yok.

## Kanıtlanan Yapısal Lemmalar
1. `extensionSetList_length_le_three`: Sabit `{a, b}` için AP genişletme kümesi `G(a, b)` en çok 3 öğelidir.
2. `not_three_ap_of_not_mem_extensionSet`: `w ∉ G(a, b)` ise `{a, b, w}` 3 terimli AP değildir.
3. `spanned_divisor_constraint`: `a, b, w` aynı `δ` adımlı AP içindeyse `δ ∣ (b - a)` ve `δ ∣ (w - a)`.
4. `nodup_inj_card_le` & `unspanned_crooked_card_le`: Gerilmemiş özel öğeli eğri üyeler (`C_unsp`) için
   birebir eşleme sınırı `|C_unsp| ≤ N - 2`.
5. `five_pair_crooked_reduction`: Rejim 1 (`T_x ≠ ∅, T_y ≠ ∅`) 5-çift eğri üye örtümü indirgemesi:
   `|C_all| ≤ 5 * (N - 2) + 5 * K`.

## AÇIK BOŞLUK Gerekçesi (`BOSLUK 1: ACIK`)
Bileşik `b - a` değerleri için `A ∈ C*_{a,b}` üyeleri `δ ∣ (b - a)` bölenlerinin birden çok
aralığını birleştirebilir (ör. `N = 11`, `{a, b} = {3, 7}` için `{3, 4, 5, 6, 7, 9}`).
Tüm `N` ve tüm `{a, b}` çiftleri için `|C*_{a,b}| = O(N)` (veya `o(N^2)`) genel klik üst sınırı
henüz kanıtlanmamıştır; bu nedenle `five_pair_crooked_reduction` teoremi `K` sınırını açık hipotez olarak taşır.
-/

set_option autoImplicit false

namespace Erdos272.Bosluk1

/-- Sabit `{a, b}` çiftini 3-terimli AP'ye tamamlayabilen öğeler listesi `G(a, b)`. -/
def extensionSetList (a b : Int) : List Int :=
  if (a + b) % 2 == 0 then
    [2 * a - b, 2 * b - a, (a + b) / 2]
  else
    [2 * a - b, 2 * b - a]

/-- `|G(a, b)| ≤ 3` her `a, b ∈ ℤ` için. -/
theorem extensionSetList_length_le_three (a b : Int) :
    (extensionSetList a b).length ≤ 3 := by
  unfold extensionSetList
  split <;> simp

/-- `w ∉ G(a, b)` ise `{a, b, w}` üçlüsü 3-terimli AP oluşturamaz. -/
theorem not_three_ap_of_not_mem_extensionSet {a b w : Int}
    (hw : w ∉ extensionSetList a b) :
    a + b ≠ 2 * w ∧ a + w ≠ 2 * b ∧ b + w ≠ 2 * a := by
  unfold extensionSetList at hw
  by_cases heven : (a + b) % 2 == 0
  · simp only [heven, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    have hmod : (a + b) % 2 = 0 := by simpa using heven
    rcases hw with ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · simp only [heven, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    have hmod : (a + b) % 2 ≠ 0 := by simpa using heven
    rcases hw with ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- `a, b, w` aynı `δ` adımlı AP içindeyse `δ ∣ (b - a)` ve `δ ∣ (w - a)`. -/
theorem spanned_divisor_constraint {x₀ δ a b w ka kb kw : Int}
    (ha : a = x₀ + ka * δ) (hb : b = x₀ + kb * δ) (hw : w = x₀ + kw * δ) :
    (∃ q : Int, b - a = q * δ) ∧ (∃ q : Int, w - a = q * δ) := by
  constructor
  · refine ⟨kb - ka, ?_⟩
    rw [hb, ha, Int.sub_mul]
    omega
  · refine ⟨kw - ka, ?_⟩
    rw [hw, ha, Int.sub_mul]
    omega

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

/-- Gerilmemiş özel öğeye sahip eğri üyelerin birebir eşleme sınırı: `|C_unsp| ≤ N - 2`. -/
theorem unspanned_crooked_card_le {α : Type} {N : Nat}
    (C_unsp : List α) (U : List Nat) (witness : α → Nat)
    (hnodup : C_unsp.Nodup)
    (hU_len : U.length = N - 2)
    (hmem : ∀ A ∈ C_unsp, witness A ∈ U)
    (hpriv : ∀ A ∈ C_unsp, ∀ A' ∈ C_unsp, witness A = witness A' → A = A') :
    C_unsp.length ≤ N - 2 := by
  have hle := nodup_inj_card_le C_unsp U witness hnodup hmem hpriv
  omega

/-- Rejim 1 (`T_x ≠ ∅, T_y ≠ ∅`) için 5-çift eğri üye örtümü indirgemesi.
    BOSLUK 1 (açık): her 5 çift için `|C*_{a_i,b_i}| ≤ K` genel `N` için açıktır. -/
theorem five_pair_crooked_reduction
    {N K c_all u1 u2 u3 u4 u5 s1 s2 s3 s4 s5 : Nat}
    (hcov : c_all ≤ (u1 + s1) + (u2 + s2) + (u3 + s3) + (u4 + s4) + (u5 + s5))
    (hu1 : u1 ≤ N - 2) (hu2 : u2 ≤ N - 2) (hu3 : u3 ≤ N - 2)
    (hu4 : u4 ≤ N - 2) (hu5 : u5 ≤ N - 2)
    (hs1 : s1 ≤ K) (hs2 : s2 ≤ K) (hs3 : s3 ≤ K) (hs4 : s4 ≤ K) (hs5 : s5 ≤ K) :
    c_all ≤ 5 * (N - 2) + 5 * K := by
  omega

#print axioms extensionSetList_length_le_three
#print axioms not_three_ap_of_not_mem_extensionSet
#print axioms spanned_divisor_constraint
#print axioms nodup_inj_card_le
#print axioms unspanned_crooked_card_le
#print axioms five_pair_crooked_reduction

end Erdos272.Bosluk1
