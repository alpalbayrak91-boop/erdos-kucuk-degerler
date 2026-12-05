/-!
# Equational Theories Issue #1533: E13102 ve Ikilisi E33273 (Pure-Init Lean 4)

## Bu Modul Neyi Kanitlar?
- `teorth/equational_theories` Issue #1533 kapsamindaki E13102 yasasi
  (`∀ x y z, x = op y (op (op z (op x (op x z))) y)`) ile onun ikilisi (dual / flipOp)
  olan E33273 yasasi (`∀ x y z, x = op (op y (op (op (op z x) x) z)) y`) arasinda
  tam cebirsel ikilik (`IsE13102 (flipOp op) ↔ IsE33273 op`).
- Herhangi bir tasiyici tip `α` uzerinde gecerli (evrensel `∀`) yapisal indirgeme
  teoremleri: sol-ortenlik (ve ikili sag-ortenlik), ic terimlerde birebirlik
  (`phi_injective`, `right_squash_injective`, `square_right_injective`), sabit carpim /
  yutucu eleman / projeksiyon magmasi / iki tarafli birim eleman varliginda
  magmanin tek elemanli (subsingleton) olmaya zorlanmasi ve degismeli durumda
  iki yasanin denkligi.
- Sifir `Mathlib` bagimliligi (yalniz Pure-Init Lean 4), sifir `sorry`, sifir `decide`.

## Bu Modul Neyi Kanitlamaz?
- E13102 veya E33273 yasasini saglayan *tum* sonlu magmalarin tek elemanli (asikar)
  olduguna dair tam sonlu asikarlik (finite triviality) ispati VERMEZ; burada yalnizca
  evrensel cebirsel yapisal kisitlar ve ikilik indirgemeleri resmilestirilmistir.
- Sonsuz modellerin varligi veya yoklugu hakkinda bir sonuc iddia etmez.
-/

namespace Eq13102Dual

universe u

/-- E13102 yasasi: `∀ x y z, x = op y (op (op z (op x (op x z))) y)` -/
def IsE13102 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op y (op (op z (op x (op x z))) y)

/-- E33273 yasasi (E13102'nin ikilisi): `∀ x y z, x = op (op y (op (op (op z x) x) z)) y` -/
def IsE33273 {α : Type u} (op : α → α → α) : Prop :=
  ∀ x y z : α, x = op (op y (op (op (op z x) x) z)) y

/-- Ikili (ters) magma islemi: `flipOp op a b := op b a` -/
def flipOp {α : Type u} (op : α → α → α) (a b : α) : α :=
  op b a

/-- 1. `flipOp` islemi involutiftir. -/
theorem flipOp_involutive {α : Type u} (op : α → α → α) :
    flipOp (flipOp op) = op :=
  rfl

/-- 2. E13102'nin `flipOp` altindaki goruntusu tam olarak E33273'tur. -/
theorem isE13102_flip_iff_isE33273 {α : Type u} (op : α → α → α) :
    IsE13102 (flipOp op) ↔ IsE33273 op :=
  Iff.rfl

/-- 3. E33273'un `flipOp` altindaki goruntusu tam olarak E13102'dir. -/
theorem isE33273_flip_iff_isE13102 {α : Type u} (op : α → α → α) :
    IsE33273 (flipOp op) ↔ IsE13102 op :=
  Iff.rfl

/-- 4. E13102 saglayan her magmada sol carpma ortendir. -/
theorem e13102_left_surjective {α : Type u} {op : α → α → α}
    (h : IsE13102 op) : ∀ y x : α, ∃ u : α, op y u = x :=
  fun y x => ⟨op (op x (op x (op x x))) y, (h x y x).symm⟩

/-- 5. Ikilik yoluyla: E33273 saglayan her magmada sag carpma ortendir. -/
theorem e33273_right_surjective {α : Type u} {op : α → α → α}
    (h : IsE33273 op) : ∀ y x : α, ∃ u : α, op u y = x :=
  e13102_left_surjective ((isE13102_flip_iff_isE33273 op).mpr h)

/-- 6. E13102'de ic `φ_z(x) = op z (op x (op x z))` donusumu `x` degiskeninde birebirdir. -/
theorem e13102_phi_injective {α : Type u} {op : α → α → α}
    (h : IsE13102 op) :
    ∀ z x₁ x₂ : α, op z (op x₁ (op x₁ z)) = op z (op x₂ (op x₂ z)) → x₁ = x₂ := by
  intro z x₁ x₂ heq
  have h1 := h x₁ z z
  have h2 := h x₂ z z
  rw [heq] at h1
  exact h1.trans h2.symm

/-- 7. E13102'de sagdan `y` ile sikistirilmis ic terim `x` degiskeninde birebirdir. -/
theorem e13102_right_squash_injective {α : Type u} {op : α → α → α}
    (h : IsE13102 op) :
    ∀ y z x₁ x₂ : α,
      op (op z (op x₁ (op x₁ z))) y = op (op z (op x₂ (op x₂ z))) y → x₁ = x₂ := by
  intro y z x₁ x₂ heq
  have h1 := h x₁ y z
  have h2 := h x₂ y z
  rw [heq] at h1
  exact h1.trans h2.symm

/-- 8. E13102'de `x ↦ op x (op x z)` donusumu her `z` icin birebirdir. -/
theorem e13102_square_right_injective {α : Type u} {op : α → α → α}
    (h : IsE13102 op) :
    ∀ z x₁ x₂ : α, op x₁ (op x₁ z) = op x₂ (op x₂ z) → x₁ = x₂ := by
  intro z x₁ x₂ heq
  exact e13102_phi_injective h z x₁ x₂ (congrArg (op z) heq)

/-- 9a. E13102'de sol-yutucu eleman (`∀ u, op a u = a`) varsa magma tek elemanlidir. -/
theorem e13102_left_absorbing_subsingleton {α : Type u} {op : α → α → α}
    (h : IsE13102 op) (a : α) (ha : ∀ u : α, op a u = a) :
    ∀ x y : α, x = y := by
  intro x y
  have hx : x = a := (h x a x).trans (ha _)
  have hy : y = a := (h y a y).trans (ha _)
  exact hx.trans hy.symm

/-- 9b. E13102'de sag-yutucu eleman (`∀ u, op u a = a`) varsa magma tek elemanlidir. -/
theorem e13102_right_absorbing_subsingleton {α : Type u} {op : α → α → α}
    (h : IsE13102 op) (a : α) (ha : ∀ u : α, op u a = a) :
    ∀ x y : α, x = y := by
  intro x y
  have hx : x = a := by
    have h1 := h x a x
    rw [ha, ha] at h1
    exact h1
  have hy : y = a := by
    have h2 := h y a y
    rw [ha, ha] at h2
    exact h2
  exact hx.trans hy.symm

/-- 9c. E13102'de sabit carpim (`∃ c, ∀ u v, op u v = c`) varsa magma tek elemanlidir. -/
theorem e13102_const_implies_subsingleton {α : Type u} {op : α → α → α}
    (h : IsE13102 op) (hconst : ∃ c : α, ∀ u v : α, op u v = c) :
    ∀ a b : α, a = b := by
  rcases hconst with ⟨c, hc⟩
  exact e13102_left_absorbing_subsingleton h c (fun u => hc c u)

/-- 10. Sol veya sag projeksiyon magmasi (`op a b = a` veya `op a b = b`)
    E13102 sagliyorsa magma tek elemanlidir. -/
theorem e13102_idempotent_left_zero_trivial {α : Type u} {op : α → α → α}
    (h : IsE13102 op)
    (hproj : (∀ a b : α, op a b = a) ∨ (∀ a b : α, op a b = b)) :
    ∀ a b : α, a = b := by
  intro a b
  cases hproj with
  | inl hleft =>
      exact e13102_left_absorbing_subsingleton h a (fun u => hleft a u) a b
  | inr hright =>
      exact e13102_right_absorbing_subsingleton h a (fun u => hright u a) a b

/-- 11. E13102'de iki tarafli birim eleman (`op e u = u` ve `op u e = u`) varsa
    once her eleman idempotent olur (`op x x = x`), ardindan magma tek elemanliya coker. -/
theorem e13102_two_sided_identity_subsingleton {α : Type u} {op : α → α → α}
    (h : IsE13102 op) (e : α)
    (hl : ∀ u : α, op e u = u) (hr : ∀ u : α, op u e = u) :
    ∀ a b : α, a = b := by
  have hidem : ∀ x : α, x = op x x := by
    intro x
    have h1 := h x e e
    rw [hl, hr, hl, hr] at h1
    exact h1
  have hall : ∀ z : α, e = z := by
    intro z
    have h2 := h e e z
    rw [hl, hr, hl, hl] at h2
    exact h2.trans (hidem z).symm
  intro a b
  exact (hall a).symm.trans (hall b)

/-- 12. Ikilik yoluyla: E33273'te de iki tarafli birim eleman varsa magma tek elemanlidir. -/
theorem e33273_two_sided_identity_subsingleton {α : Type u} {op : α → α → α}
    (h : IsE33273 op) (e : α)
    (hl : ∀ u : α, op e u = u) (hr : ∀ u : α, op u e = u) :
    ∀ a b : α, a = b :=
  e13102_two_sided_identity_subsingleton
    ((isE13102_flip_iff_isE33273 op).mpr h) e hr hl

/-- 13. Degismeli bir magmada E13102 ve E33273 yasalari birebir denktir. -/
theorem e13102_commutative_iff_e33273 {α : Type u} {op : α → α → α}
    (hcomm : ∀ a b : α, op a b = op b a) :
    IsE13102 op ↔ IsE33273 op := by
  have hflip : flipOp op = op := by
    funext a b
    exact hcomm b a
  rw [← isE13102_flip_iff_isE33273 op, hflip]

/-- 14. Ikilik yoluyla: E33273'te ic terim `x ↦ op (op (op z x) x) z` birebirdir. -/
theorem e33273_phi_injective {α : Type u} {op : α → α → α}
    (h : IsE33273 op) :
    ∀ z x₁ x₂ : α, op (op (op z x₁) x₁) z = op (op (op z x₂) x₂) z → x₁ = x₂ :=
  e13102_phi_injective ((isE13102_flip_iff_isE33273 op).mpr h)

/-- 15. Ikilik yoluyla: E33273'te `x ↦ op (op z x) x` donusumu her `z` icin birebirdir. -/
theorem e33273_square_left_injective {α : Type u} {op : α → α → α}
    (h : IsE33273 op) :
    ∀ z x₁ x₂ : α, op (op z x₁) x₁ = op (op z x₂) x₂ → x₁ = x₂ :=
  e13102_square_right_injective ((isE13102_flip_iff_isE33273 op).mpr h)

#print axioms flipOp_involutive
#print axioms isE13102_flip_iff_isE33273
#print axioms isE33273_flip_iff_isE13102
#print axioms e13102_left_surjective
#print axioms e33273_right_surjective
#print axioms e13102_phi_injective
#print axioms e13102_right_squash_injective
#print axioms e13102_square_right_injective
#print axioms e13102_left_absorbing_subsingleton
#print axioms e13102_right_absorbing_subsingleton
#print axioms e13102_const_implies_subsingleton
#print axioms e13102_idempotent_left_zero_trivial
#print axioms e13102_two_sided_identity_subsingleton
#print axioms e33273_two_sided_identity_subsingleton
#print axioms e13102_commutative_iff_e33273
#print axioms e33273_phi_injective
#print axioms e33273_square_left_injective

end Eq13102Dual
