# Lean 4 İfade Sadakati Düzeltmeleri: pnv-079, pnv-092 ve pnv-073

- **Etiket:** `lean-sadakat-duzeltme`
- **Paket:** `STRAT-C038AF6AD0`
- **Yazar:** Alp Albayrak (Istanbul, Turkiye)
- **Toolchain ve Mathlib Sabitlemesi:** `leanprover/lean4:v4.37.0-rc1`, Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030` (ek olarak `formal/LeanSadakatPnv079Pnv092Pnv073PureInit.lean` için `leanprover/lean4:v4.36.0` ve `leanprover/lean4:v4.37.0-rc1` `--trust=0 -DwarningAsError=true` çekirdek doğrulaması)

Bu belge ve eşlik eden Lean 4 modülleri, üç `RAPORDA_KALDI` ifade sadakati kök nedenini kapatır.

## 1. `pnv-079` — Tekillik (`ExistsUnique` / `∃!`) ve Kesilmeyen Tam Sayı Çıkarması

- **Doğal dil problemi:** `a^(n+1) - (a+1)^n = 2001` eşitliğini sağlayan pozitif `a, n` tam sayılarının **tek (unique)** olduğunu kanıtlayın.

### Önce (Sadakatsiz Lean 4 İfadesi)

```lean
theorem dummy : ∃ a n : ℕ, 0 < a ∧ 0 < n ∧ a^(n+1) - (a+1)^n = 2001 := sorry
```

### Sonra (Sadık Lean 4 İfadeleri — `formal/Pnv079UniquePosIntFaithful.lean`)

```lean
import Mathlib.Basic.ExistsUnique

set_option autoImplicit false

theorem pnv_079_faithful :
    ∃! p : Nat × Nat,
      0 < p.1 ∧ 0 < p.2 ∧ ((p.1 : Int) ^ (p.2 + 1) - ((p.1 : Int) + 1) ^ p.2 = 2001) := by
  refine ⟨(13, 2), ⟨by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨a, n⟩ ⟨ha, hn, heqZ⟩
  have heqN : a ^ (n + 1) = (a + 1) ^ n + 2001 := (int_sub_eq_2001_iff_nat_add a n).mp heqZ
  obtain ⟨rfl, rfl⟩ := pnv_079_unique_solution a n ha hn heqN
  rfl

theorem pnv_079_faithful_nat_sub :
    ∃! p : Nat × Nat,
      0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ (p.2 + 1) - (p.1 + 1) ^ p.2 = 2001

theorem pnv_079_faithful_nat_add :
    ∃! p : Nat × Nat,
      0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ (p.2 + 1) = (p.1 + 1) ^ p.2 + 2001
```

Aynı modülde açık ikili tekillik biçimi (`pnv_079_faithful_explicit_pair_uniqueness`), iç içe `∃! a, ∃! n` niceleyicisinin neden çift tekilliğinden zayıf olduğunun resmi kanıtı (`pnv_079_nested_exists_unique_weaker`) ve sıfır sağ tarafta `Nat` kesmeli çıkarmanın ürettiği sahte kök (`pnv_079_trunc_sub_hazard_at_zero`, `(1, 1)`) kanıtlanmıştır.

### Derleme Çıktısı

- **Mathlib derlemesi (`formal/Pnv079UniquePosIntFaithful.lean`, `-DwarningAsError=true`):** `exit_code = 0`, `stderr = ""`
  ```text
  'LeanSadakatPnv079.pnv_079_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv079.pnv_079_faithful_nat_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv079.pnv_079_faithful_nat_add' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv079.pnv_079_faithful_explicit_pair_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv079.pnv_079_nested_exists_unique_weaker' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Pure-Init seçimsiz çekirdek eşliği (`formal/LeanSadakatPnv079Pnv092Pnv073PureInit.lean`, `v4.36.0` ve `v4.37.0-rc1` `--trust=0 -DwarningAsError=true`):** `exit_code = 0`, `stderr = ""`
  ```text
  'LeanSadakatPureInit.pnv_079_pure_faithful' depends on axioms: [propext, Quot.sound]
  'LeanSadakatPureInit.pnv_079_nested_unique_not_pair_unique' does not depend on any axioms
  ```

### Kısa Gerekçe

Önceki ifade yalnızca varlık (`∃ a n`) iddia ettiği için `(13, 2)` tanığını vermekle kapanıyor, başka hiçbir pozitif `(a, n)` ikilisinin denklemi sağlamadığını (tekillik) dışarıda bırakıyordu; ayrıca iç içe `∃! a, ∃! n` yazımı başka bir `a'` için iki farklı `n₁ ≠ n₂` bulunmasını engellemediğinden (`pnv_079_nested_exists_unique_weaker`) sadık kodlama ikili üzerinde `∃! p : Nat × Nat` olarak kuruldu. Kanıtta tüm `n` değerleri için mod `a`, mod `a + 1`, mod `3`, mod `8` elemeleri ve `a * (a + 1) ≤ 2002` (çift `n`) ile `a * (a + 1) ≤ 2002 + 2 * a` (tek `n`) yapısal bölen çarpımı sınırları (`a < 64`) cebirsel olarak kanıtlanmış; `decide` yalnızca `[0, 64)` aralığındaki 64 yapraklı sonlu bölen ağacı (`checkBin`) ve somut aritmetik sabitlerde kullanılmıştır.

## 2. `pnv-092` — Çift Yönlü Denklik (`↔`), Kapsama Ayrışımı (`∨`) ve Kafes Join (`⊔`) / Birleşim Köprüsü

- **Doğal dil problemi:** Bir `V` vektör uzayının iki alt uzayının birleşiminin yine bir alt uzay olması için gerek ve yeter koşulun biri diğerinin içinde kalması olduğunu kanıtlayın.

### Önce (Sadakatsiz Lean 4 İfadesi)

```lean
theorem dummy {V : Type*} [AddCommGroup V] [Module ℤ V] (W₁ W₂ : Submodule ℤ V) :
    (W₁ ≤ W₂) ∧ (W₂ ≤ W₁) → (W₁ ⊔ W₂ = W₁) ∨ (W₁ ⊔ W₂ = W₂) := sorry
```

### Sonra (Sadık Lean 4 İfadeleri — `formal/Pnv092SubspaceUnionIff.lean`)

```lean
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Lattice

set_option autoImplicit false

theorem pnv_092_join_eq_or_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W₁ W₂ : Submodule K V) :
    (W₁ ⊔ W₂ = W₁ ∨ W₁ ⊔ W₂ = W₂) ↔ (W₁ ≤ W₂ ∨ W₂ ≤ W₁)

theorem pnv_092_join_carrier_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W₁ W₂ : Submodule K V) :
    (((W₁ ⊔ W₂ : Submodule K V) : Set V) = (W₁ : Set V) ∪ (W₂ : Set V)) ↔
      (W₁ ≤ W₂ ∨ W₂ ≤ W₁)

theorem pnv_092_faithful {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W₁ W₂ : Submodule K V) :
    (∃ W : Submodule K V, (W : Set V) = (W₁ : Set V) ∪ (W₂ : Set V)) ↔
      (W₁ ≤ W₂ ∨ W₂ ≤ W₁)

theorem pnv_092_union_subspace_iff_join_eq_or {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W₁ W₂ : Submodule K V) :
    (∃ W : Submodule K V, (W : Set V) = (W₁ : Set V) ∪ (W₂ : Set V)) ↔
      (W₁ ⊔ W₂ = W₁ ∨ W₁ ⊔ W₂ = W₂)
```

### Derleme Çıktısı

- **Mathlib derlemesi (`formal/Pnv092SubspaceUnionIff.lean`, `-DwarningAsError=true`):** `exit_code = 0`, `stderr = ""`
  ```text
  'LeanSadakatPnv092.pnv_092_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv092.pnv_092_join_carrier_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv092.pnv_092_join_eq_or_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv092.pnv_092_union_subspace_iff_join_eq_or' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv092.pnv_092_unfaithful_mutual_containment_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Pure-Init aksiyomsuz yapısal çekirdek (`formal/LeanSadakatPnv079Pnv092Pnv073PureInit.lean`):** `exit_code = 0`, `stderr = ""`
  ```text
  'LeanSadakatPureInit.pnv_092_pure_noncontainment_obstruction' does not depend on any axioms
  'LeanSadakatPureInit.pnv_092_pure_containment_union_closed' does not depend on any axioms
  ```

### Kısa Gerekçe

Önceki bildirimde çift yönlü denklik (`↔`) yerine tek yönlü gerektirme (`→`) yazılmış, kapsama koşulu `W₁ ≤ W₂ ∨ W₂ ≤ W₁` yerine karşılıklı eşitlik dayatan `(W₁ ≤ W₂) ∧ (W₂ ≤ W₁)` yapılmış (`pnv_092_unfaithful_mutual_containment_refuted` teoremi `⊥` ve `⊤` üzerinde bunun `↔` altında yanlış olduğunu kanıtlar) ve `Submodule` üzerinde küme birleşimi (`∪`) yerine kafes join (`W₁ ⊔ W₂`) ile kurulan denklik yarım bırakılmıştı. Düzeltilmiş modülde hem kafes join (`⊔`) çift yönlü denklikleri (`pnv_092_join_eq_or_iff`, `pnv_092_join_carrier_iff`) hem de kümesel birleşimin alt uzay olması (`pnv_092_faithful`) ve aralarındaki birebir eşdeğerlik (`pnv_092_union_subspace_iff_join_eq_or`) genel `[Field K] [Module K V]` (ve `[Ring R] [Module R M]`) üzerinde hiç `decide` kullanılmadan kanıtlanmıştır.

## 3. `pnv-073` — `p ∣ 56` Bölünebilirlik Koşulu ve Mathlib Sylow API Sabitlemesi

- **Doğal dil problemi:** Mertebesi `56` olan her grubun, mertebesini bölen bir `p` asal sayısı için normal bir Sylow `p`-alt grubuna sahip olduğunu kanıtlayın.

### Önce (Sadakatsiz Lean 4 İfadesi)

```lean
theorem dummy {G : Type*} [Group G] [Fintype G] :
    (56 : ℕ) = Fintype.card G → ∃ (p : Nat) (hp : Nat.Prime p) (P : Sylow p G), P.Normal := sorry
```

### Sonra (Sadık Lean 4 İfadeleri — `formal/Pnv073SylowOrder56Faithful.lean`)

```lean
import Mathlib.GroupTheory.Sylow

set_option autoImplicit false

theorem pnv_073_faithful_dvd_56 {G : Type*} [Group G] [Fintype G] :
    (56 : ℕ) = Fintype.card G →
      ∃ (p : ℕ) (_ : Nat.Prime p) (_ : p ∣ 56) (P : Sylow p G), P.Normal

theorem pnv_073_faithful {G : Type*} [Group G] [Fintype G] :
    (56 : ℕ) = Fintype.card G →
      ∃ (p : ℕ) (_ : Nat.Prime p) (_ : p ∣ Fintype.card G) (P : Sylow p G), P.Normal

theorem pnv_073_faithful_nat_card {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 56) :
    ∃ (p : ℕ) (_ : Nat.Prime p) (_ : p ∣ Nat.card G) (P : Sylow p G), P.Normal
```

### Derleme Çıktısı

- **Mathlib derlemesi (`formal/Pnv073SylowOrder56Faithful.lean`, `-DwarningAsError=true`):** `exit_code = 0`, `stderr = ""`
  ```text
  'LeanSadakatPnv073.pnv_073_unfaithful_trivial_at_p3' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv073.pnv_073_faithful_nat_card' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv073.pnv_073_faithful' depends on axioms: [propext, Classical.choice, Quot.sound]
  'LeanSadakatPnv073.pnv_073_faithful_dvd_56' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Pure-Init Sylow sayma çekirdeği (`formal/LeanSadakatPnv079Pnv092Pnv073PureInit.lean`):** `exit_code = 0`, `stderr = ""`
  ```text
  'LeanSadakatPureInit.pnv_073_sylow56_counting_dichotomy' does not depend on any axioms
  ```

### Kısa Gerekçe

Mathlib'de `¬ p ∣ Nat.card G` olduğunda önemsiz alt grup `⊥`, `IsPGroup.of_bot.toSylow` üzerinden normal bir `Sylow p G` oluşturur; `pnv_073_unfaithful_trivial_at_p3` teoremi `p = 3` (`3 ∤ 56`) seçildiğinde önceki ifadenin grup yapısına hiç bakmadan `⊥` ile boş biçimde sağlandığını resmi olarak kanıtlar (aynı kusur basit `A₅` grubunda `p = 7` için bile geçerlidir). `p ∣ 56` (ve `p ∣ Fintype.card G`) koşulu eklendiğinde `p ∈ {2, 7}` zorunlu olur (`AGL(1, F_8)` grubunda yalnızca `p = 2`, `D_28 × C_2` grubunda yalnızca `p = 7` normaldir); `n₇ ∣ 8` ve `n₇ ≡ 1 (mod 7)` kısıtlarından `n₇ = 1` veya `8 * (7 - 1) = 48` mertebesi `7` olan eleman çıktıktan sonra kalan `56 - 48 = 8` elemanın tek normal Sylow `2`-alt grubunu oluşturduğu kanıtlanmıştır. Sylow API çağrıları `leanprover/lean4:v4.37.0-rc1` ve Mathlib `6ebcce37335bcb6bca64596e5d57bb3035648030` sürümündeki `Nat.card`, `[Finite G]`, `[Fact p.Prime]`, `card_sylow_modEq_one`, `Sylow.card_dvd_index` ve `Sylow.normal_of_subsingleton` imzalarına sabitlenmiş; `decide` yalnızca somut asal/bölünebilirlik sabitlerinde kullanılmıştır.
