import FormalConjectures.ErdosProblems.«272»
import Erdos272L8Sub17SharpnessAll9LeNLe16
import Erdos272L9FiveAvoidersSharpnessAllNGe25

/-!
# Erdos Problem 272: Katman L10 — Bes-Kacinicili Ara Pencere Kapanisi (`17 <= N <= 24`, `M_5(N) = C(N, 2) - 3`) ve Tam `N >= 13` Faz Gecisi

## Neyi kanitlar?
`FormalConjectures.ErdosProblems.«272»` icindeki `Erdos272.IsArithInterSet` tanimi hic
degistirilmeden:
1. `card_le_choose_two_sub_three_of_avoider_card_ge_five_le_twentyfour` ve
   `card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_five_le_twentyfour`:
   Tum `N <= 24`, `z : ℕ`, `Q : Finset ℕ`, `G : Finset (Finset ℕ)` icin
   `5 <= ((Finset.Icc 1 N \ {z}) \ Q).card` kosulu altinda `G.card <= N.choose 2 - 3`.
2. `five_avoider_degree_le_choose_two_sub_three_le_twentyfour`:
   `N <= 24`, `Q ∈ A`, `z ∉ Q` ve `5 <= ((Finset.Icc 1 N \ {z}) \ Q).card` ise
   `(A.filter fun S ↦ z ∈ S).card <= N.choose 2 - 3`.
3. `five_avoider_sharp_extremal_all_17_to_24`:
   Katman L8 (`13 <= N <= 16`) ile Katman L9 (`N >= 25`) arasindaki acik `17 <= N <= 24`
   boslugunu tam olarak kapatan kesin esitlik `M_5(N) = N.choose 2 - 3`
   (`133, 150, 168, 187, 207, 228, 250, 273`).
4. `five_avoider_sharp_extremal_all_13_to_24` ve `five_avoider_complete_phase_transition_all_ge_13`:
   `N >= 13` uzerinde `c = 5` kacinici rejiminin tam ikiligi:
   `13 <= N <= 24` icin `M_5(N) = N.choose 2 - 3` ve `N >= 25` icin `M_5(N) = N.choose 2 - 2`.

## Neyi kanitlamaz ve `decide` kapsami
- Yildizsiz genel `t_ns(N) <= C(N, 2) + 1` ust sinirini veya Erdos Problem 272 ana sanisini
  (`t(N) = B(N)`) kanitlamaz.
- Hicbir eksik ispat adimi, cekirdek disi hesaplama taktigi veya yeni aksiyom kullanilmaz.
- `decide` yalnizca `2 <= M <= 23` sonlu Euler totient toplami tablosunda (`phiSum_val_le23`) ve
  sabit kucuk sonlu tam sayi kumelerinin (`[-6, 6]`, `[-4, 4]`, `{1,2,3,4,5}`) kardinalitesinde
  kullanilir; tum `N <= 24, z, Q, G` ust sinirlari ve faz gecisi teoremleri tamamen yapisaldir.
-/

open Finset

namespace Erdos272

section ThresholdLe24Helpers
private def IsZAP (A : Finset ℤ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), 0 < d ∧ A = (Finset.range A.card).image (fun (k : ℕ) ↦ a + (k : ℤ) * (d : ℤ))

private def shiftZ (z : ℕ) (S : Finset ℕ) : Finset ℤ :=
  S.image (fun (x : ℕ) ↦ (x : ℤ) - (z : ℤ))

private lemma shiftZ_inj (z : ℕ) : Function.Injective (shiftZ z) := by
  intro S T h
  ext x
  have hmem : (x : ℤ) - (z : ℤ) ∈ shiftZ z S ↔ (x : ℤ) - (z : ℤ) ∈ shiftZ z T := by rw [h]
  simp only [shiftZ, mem_image] at hmem
  constructor
  · intro hx
    obtain ⟨y, hyT, hyx⟩ := hmem.mp ⟨x, hx, rfl⟩
    have : y = x := by omega
    rwa [← this]
  · intro hx
    obtain ⟨y, hyS, hyx⟩ := hmem.mpr ⟨x, hx, rfl⟩
    have : y = x := by omega
    rwa [← this]

private lemma shiftZ_card (z : ℕ) (S : Finset ℕ) : (shiftZ z S).card = S.card := by
  apply card_image_of_injective
  intro x y h; dsimp at h; omega

private lemma shiftZ_inter (z : ℕ) (S T : Finset ℕ) :
    shiftZ z (S ∩ T) = shiftZ z S ∩ shiftZ z T := by
  ext w
  simp only [shiftZ, mem_image, mem_inter]
  constructor
  · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
    exact ⟨⟨x, hxS, rfl⟩, ⟨x, hxT, rfl⟩⟩
  · rintro ⟨⟨x, hxS, rfl⟩, ⟨y, hyT, hyx⟩⟩
    have hyx_eq : y = x := by omega
    exact ⟨x, ⟨hxS, hyx_eq ▸ hyT⟩, rfl⟩

private lemma isZAP_shiftZ_of_isAPOfLength {z : ℕ} {S : Finset ℕ}
    (h : ∃ l > 0, (SetLike.coe S).IsAPOfLength l) : IsZAP (shiftZ z S) := by
  obtain ⟨l, hlpos, a, d, hcard, hset⟩ := h
  have hl_eq : l = (S.card : ℕ∞) := by
    rw [← hcard, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
  have hScard_pos : 0 < S.card := by
    rw [hl_eq] at hlpos
    exact_mod_cast hlpos
  by_cases h1 : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨(x : ℤ) - (z : ℤ), 1, zero_lt_one, ?_⟩
    simp [shiftZ]
  · have hdpos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have hsub : S ⊆ {a} := by
        intro x hx
        have hx' : x ∈ (SetLike.coe S : Set ℕ) := hx
        rw [hset] at hx'
        obtain ⟨n, _, rfl⟩ := hx'
        simp
      have := card_le_card hsub
      simp at this
      omega
    refine ⟨(a : ℤ) - (z : ℤ), d, hdpos, ?_⟩
    rw [shiftZ_card]
    ext w
    simp only [shiftZ, mem_image, mem_range]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      have hx' : x ∈ (SetLike.coe S : Set ℕ) := hxS
      rw [hset] at hx'
      obtain ⟨n, hn, rfl⟩ := hx'
      rw [hl_eq] at hn
      have hn' : n < S.card := by exact_mod_cast hn
      refine ⟨n, hn', ?_⟩
      simp only [smul_eq_mul]; push_cast; ring
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a + n * d, ?_, ?_⟩
      · change a + n * d ∈ (SetLike.coe S : Set ℕ)
        rw [hset]
        exact ⟨n, by rw [hl_eq]; exact_mod_cast hn, by simp [smul_eq_mul]⟩
      · push_cast; ring

private def IsBadPair (u v : ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ v ≠ -u ∧ v ≠ 2 * u ∧ u ≠ 2 * v

private lemma isBadPair_symm {u v : ℤ} (h : IsBadPair u v) : IsBadPair v u := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h2, h1, h3.symm, by omega, h6, h5⟩

private lemma isBadPair_mul_pos {u v : ℤ} {d : ℕ} (hd : 0 < d) (h : IsBadPair u v) :
    IsBadPair (u * (d : ℤ)) (v * (d : ℤ)) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  have hd0 : (d : ℤ) ≠ 0 := by omega
  have hcancel : ∀ c : ℤ, c * (d : ℤ) = 0 → c = 0 := fun c hc ↦
    (mul_eq_zero.mp hc).resolve_right hd0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; exact h1 (hcancel u heq)
  · intro heq; exact h2 (hcancel v heq)
  · intro heq; exact h3 (by have := hcancel (u - v) (by linarith); omega)
  · intro heq; exact h4 (by have := hcancel (v + u) (by linarith); omega)
  · intro heq; exact h5 (by have := hcancel (v - 2 * u) (by linarith); omega)
  · intro heq; exact h6 (by have := hcancel (u - 2 * v) (by linarith); omega)

private lemma not_isZAP_triple_of_isBadPair {u v : ℤ} (h : IsBadPair u v) :
    ¬ IsZAP ({0, u, v} : Finset ℤ) := by
  rcases h with ⟨hu0, hv0, huv, hneg, h2u, h2v⟩
  rintro ⟨a, d, hdpos, heq⟩
  have hcard : ({0, u, v} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem (by simp [hu0.symm, hv0.symm]),
      card_insert_of_notMem (by simp [huv]), card_singleton]
  rw [hcard] at heq
  have hmem : ∀ x ∈ ({0, u, v} : Finset ℤ), x = a ∨ x = a + d ∨ x = a + 2 * d := by
    intro x hx
    rw [heq] at hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hk
    interval_cases k
    · left; simp
    · right; left; simp
    · right; right; simp
  have h0 := hmem 0 (by simp)
  have hu := hmem u (by simp)
  have hv := hmem v (by simp)
  rcases h0 with h0 | h0 | h0 <;> rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> omega

private lemma exists_badPair_of_card_ge_four {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) (hcard : 4 ≤ A.card) :
    ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v := by
  have hcard' : 3 ≤ (A.erase 0).card := by
    rw [card_erase_of_mem h0]; omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcard'
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hTcard
  have ha : a ∈ A ∧ a ≠ 0 := by
    have := hTsub (by simp : a ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  have hb : b ∈ A ∧ b ≠ 0 := by
    have := hTsub (by simp : b ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  have hc : c ∈ A ∧ c ≠ 0 := by
    have := hTsub (by simp : c ∈ ({a, b, c} : Finset ℤ))
    exact ⟨mem_of_mem_erase this, ne_of_mem_erase this⟩
  by_contra hnone
  push Not at hnone
  have h1 := hnone a ha.1 b hb.1
  have h2 := hnone b hb.1 c hc.1
  have h3 := hnone a ha.1 c hc.1
  have hab_r : b = -a ∨ b = 2 * a ∨ a = 2 * b := by
    by_contra h; push Not at h; exact h1 ⟨ha.2, hb.2, hab, h.1, h.2.1, h.2.2⟩
  have hbc_r : c = -b ∨ c = 2 * b ∨ b = 2 * c := by
    by_contra h; push Not at h; exact h2 ⟨hb.2, hc.2, hbc, h.1, h.2.1, h.2.2⟩
  have hac_r : c = -a ∨ c = 2 * a ∨ a = 2 * c := by
    by_contra h; push Not at h; exact h3 ⟨ha.2, hc.2, hac, h.1, h.2.1, h.2.2⟩
  rcases hab_r with rfl | rfl | rfl
  · rcases hbc_r with rfl | rfl | hbc'
    · exact hac (by omega)
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega
  · rcases hbc_r with rfl | rfl | hbc'
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega
  · rcases hbc_r with rfl | rfl | hbc'
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega
    · rcases hac_r with h' | h' | h' <;> omega

private def SpannedAt (A : Finset ℤ) (u v : ℤ) (δ : ℕ) : Prop :=
  0 < δ ∧ (δ : ℤ) ∣ u ∧ (δ : ℤ) ∣ v ∧
    ∀ k : ℤ, min 0 (min u v) ≤ k * (δ : ℤ) → k * (δ : ℤ) ≤ max 0 (max u v) → k * (δ : ℤ) ∈ A

private lemma spannedAt_of_inter_isZAP {A B : Finset ℤ} {u v : ℤ}
    (h0A : (0 : ℤ) ∈ A) (h0B : (0 : ℤ) ∈ B) (hAP : IsZAP (A ∩ B))
    (huA : u ∈ A) (huB : u ∈ B) (hvA : v ∈ A) (hvB : v ∈ B) :
    ∃ δ, SpannedAt A u v δ := by
  obtain ⟨a, d, hdpos, heq⟩ := hAP
  have h0in : (0 : ℤ) ∈ A ∩ B := mem_inter.mpr ⟨h0A, h0B⟩
  have huin : u ∈ A ∩ B := mem_inter.mpr ⟨huA, huB⟩
  have hvin : v ∈ A ∩ B := mem_inter.mpr ⟨hvA, hvB⟩
  rw [heq] at h0in huin hvin
  obtain ⟨k0, hk0, h0eq⟩ := mem_image.mp h0in
  obtain ⟨ku, hku, hueq⟩ := mem_image.mp huin
  obtain ⟨kv, hkv, hveq⟩ := mem_image.mp hvin
  rw [mem_range] at hk0 hku hkv
  refine ⟨d, hdpos, ?_, ?_, ?_⟩
  · refine ⟨(ku : ℤ) - (k0 : ℤ), ?_⟩; linarith
  · refine ⟨(kv : ℤ) - (k0 : ℤ), ?_⟩; linarith
  · intro k hlo hhi
    have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
    have hlo' : min (k0 : ℤ) (min (ku : ℤ) (kv : ℤ)) ≤ k + (k0 : ℤ) := by
      by_contra hlt
      push Not at hlt
      have h1 : k + (k0 : ℤ) < (k0 : ℤ) := lt_of_lt_of_le hlt (min_le_left _ _)
      have h2 : k + (k0 : ℤ) < (ku : ℤ) := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
      have h3 : k + (k0 : ℤ) < (kv : ℤ) := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1' : k * (d : ℤ) < 0 := by nlinarith
      have h2' : k * (d : ℤ) < u := by nlinarith
      have h3' : k * (d : ℤ) < v := by nlinarith
      have : k * (d : ℤ) < min 0 (min u v) := lt_min h1' (lt_min h2' h3')
      omega
    have h0_le : (0 : ℤ) ≤ k + (k0 : ℤ) := by
      have : (0 : ℤ) ≤ min (k0 : ℤ) (min (ku : ℤ) (kv : ℤ)) := by omega
      omega
    have hlt_card : k + (k0 : ℤ) < ((A ∩ B).card : ℤ) := by
      have hmax_le : max (k0 : ℤ) (max (ku : ℤ) (kv : ℤ)) < ((A ∩ B).card : ℤ) := by omega
      have hkd : k * (d : ℤ) ≤ max 0 (max u v) := hhi
      have hk0d : a + (k0 : ℤ) * d = 0 := h0eq
      have hkud : a + (ku : ℤ) * d = u := hueq
      have hkvd : a + (kv : ℤ) * d = v := hveq
      have hle_max : k + (k0 : ℤ) ≤ max (k0 : ℤ) (max (ku : ℤ) (kv : ℤ)) := by
        by_contra hgt
        push Not at hgt
        have h1 : (k0 : ℤ) < k + k0 := lt_of_le_of_lt (le_max_left _ _) hgt
        have h2 : (ku : ℤ) < k + k0 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
        have h3 : (kv : ℤ) < k + k0 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt
        have h1' : 0 < k * (d : ℤ) := by nlinarith
        have h2' : u < k * (d : ℤ) := by nlinarith
        have h3' : v < k * (d : ℤ) := by nlinarith
        have : max 0 (max u v) < k * (d : ℤ) := by omega
        omega
      omega
    set idx : ℕ := (k + (k0 : ℤ)).toNat
    have hidx_eq : (idx : ℤ) = k + (k0 : ℤ) := Int.toNat_of_nonneg h0_le
    have hidx_lt : idx < (A ∩ B).card := by omega
    have hmemAB : a + (idx : ℤ) * (d : ℤ) ∈ A ∩ B := by
      rw [heq]
      exact mem_image.mpr ⟨idx, mem_range.mpr hidx_lt, rfl⟩
    have hval : a + (idx : ℤ) * (d : ℤ) = k * (d : ℤ) := by rw [hidx_eq]; linarith
    rw [hval] at hmemAB
    exact (mem_inter.mp hmemAB).1

private lemma isZAP_of_all_badPair_spanned {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) (hcard : 4 ≤ A.card)
    (hspan : ∀ u ∈ A, ∀ v ∈ A, IsBadPair u v → ∃ δ, SpannedAt A u v δ) : IsZAP A := by
  classical
  obtain ⟨u₀, hu₀, v₀, hv₀, hbad₀⟩ := exists_badPair_of_card_ge_four h0 hcard
  obtain ⟨δ_init, hδ_init⟩ := hspan u₀ hu₀ v₀ hv₀ hbad₀
  have hex : ∃ δ : ℕ, ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ SpannedAt A u v δ :=
    ⟨δ_init, u₀, hu₀, v₀, hv₀, hbad₀, hδ_init⟩
  let δ₀ := Nat.find hex
  have hδ₀_spec := Nat.find_spec hex
  have hδ₀_min : ∀ δ < δ₀, ¬ ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ SpannedAt A u v δ :=
    fun δ hlt ↦ Nat.find_min hex hlt
  obtain ⟨u₁, hu₁, v₁, hv₁, hbad₁, hδ₀_pos, hdu₁, hdv₁, hfill₁⟩ := hδ₀_spec
  obtain ⟨a₁, ha₁⟩ := hdu₁
  obtain ⟨b₁, hb₁⟩ := hdv₁
  have hδ₀Z : (0 : ℤ) < (δ₀ : ℤ) := by exact_mod_cast hδ₀_pos
  have hge2 : 2 ≤ a₁ ∨ a₁ ≤ -2 ∨ 2 ≤ b₁ ∨ b₁ ≤ -2 := by
    by_contra hlt
    push Not at hlt
    rcases hbad₁ with ⟨hu10, hv10, huv1, hneg1, _, _⟩
    have ha_ne : a₁ ≠ 0 := by intro h; subst h; simp at ha₁; exact hu10 ha₁
    have hb_ne : b₁ ≠ 0 := by intro h; subst h; simp at hb₁; exact hv10 hb₁
    have ha_pm : a₁ = 1 ∨ a₁ = -1 := by omega
    have hb_pm : b₁ = 1 ∨ b₁ = -1 := by omega
    rcases ha_pm with rfl | rfl <;> rcases hb_pm with rfl | rfl <;> simp_all
  have hs_ex : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ s * (δ₀ : ℤ) ∈ A ∧ 2 * s * (δ₀ : ℤ) ∈ A := by
    rcases hge2 with h | h | h | h
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · exact hfill₁ 1 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ 2 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · exact hfill₁ (-1) (by nlinarith [min_le_left u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ (-2) (by nlinarith [min_le_left u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · exact hfill₁ 1 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_right u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ 2 (by nlinarith [min_le_left (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_right u₁ v₁, le_max_right (0 : ℤ) (max u₁ v₁)])
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · exact hfill₁ (-1) (by nlinarith [min_le_right u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
      · simpa using hfill₁ (-2) (by nlinarith [min_le_right u₁ v₁, min_le_right (0 : ℤ) (min u₁ v₁)])
          (by nlinarith [le_max_left (0 : ℤ) (max u₁ v₁)])
  obtain ⟨s, hs_pm, hs_mem, h2s_mem⟩ := hs_ex
  have hdvd_all : ∀ w ∈ A, (δ₀ : ℤ) ∣ w := by
    intro w hw
    by_contra hndvd
    have hw0 : w ≠ 0 := by intro h; subst h; exact hndvd (dvd_zero _)
    by_cases hhalf : 2 * w = s * (δ₀ : ℤ)
    · have hbadw : IsBadPair w (2 * s * (δ₀ : ℤ)) := by
        refine ⟨hw0, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases hs_pm with rfl | rfl <;> omega
      obtain ⟨δ, hδ_sp⟩ := hspan w hw (2 * s * (δ₀ : ℤ)) h2s_mem hbadw
      have hδ_lt : δ < δ₀ := by
        have hdvdw : (δ : ℤ) ∣ w := hδ_sp.2.1
        rcases lt_or_gt_of_ne hw0 with hwneg | hwpos
        · have hle : (δ : ℤ) ≤ -w := Int.le_of_dvd (by omega) (dvd_neg.mpr hdvdw)
          rcases hs_pm with rfl | rfl <;> omega
        · have hle : (δ : ℤ) ≤ w := Int.le_of_dvd hwpos hdvdw
          rcases hs_pm with rfl | rfl <;> omega
      exact hδ₀_min δ hδ_lt ⟨w, hw, 2 * s * (δ₀ : ℤ), h2s_mem, hbadw, hδ_sp⟩
    · have hbadw : IsBadPair (s * (δ₀ : ℤ)) w := by
        refine ⟨?_, hw0, ?_, ?_, ?_, ?_⟩
        · rcases hs_pm with rfl | rfl <;> omega
        · intro h; exact hndvd (h ▸ ⟨s, by ring⟩)
        · intro h; exact hndvd (h ▸ ⟨-s, by ring⟩)
        · intro h; exact hndvd (h ▸ ⟨2 * s, by ring⟩)
        · exact fun h ↦ hhalf h.symm
      obtain ⟨δ, hδ_sp⟩ := hspan (s * (δ₀ : ℤ)) hs_mem w hw hbadw
      have hδ_dvd_δ₀ : (δ : ℤ) ∣ (δ₀ : ℤ) := by
        have := hδ_sp.2.1
        rcases hs_pm with rfl | rfl <;> simpa using this
      have hδ_ne : δ ≠ δ₀ := by
        intro h; subst h; exact hndvd hδ_sp.2.2.1
      have hδ_le : (δ : ℤ) ≤ (δ₀ : ℤ) := Int.le_of_dvd hδ₀Z hδ_dvd_δ₀
      exact hδ₀_min δ (by omega) ⟨s * (δ₀ : ℤ), hs_mem, w, hw, hbadw, hδ_sp⟩
  have hinterval : ∀ w ∈ A, ∀ k : ℤ, min 0 w ≤ k * (δ₀ : ℤ) → k * (δ₀ : ℤ) ≤ max 0 w →
      k * (δ₀ : ℤ) ∈ A := by
    intro w hw k hlo hhi
    obtain ⟨m, hm⟩ := hdvd_all w hw
    have hwm : w = m * (δ₀ : ℤ) := by linarith
    by_cases hsmall_m : m = 0 ∨ m = s ∨ m = 2 * s ∨ m = -s
    · rcases hsmall_m with rfl | rfl | rfl | rfl
      · have hk0 : k = 0 := by
          have h1 : 0 ≤ k * (δ₀ : ℤ) := by simpa [hwm] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 0 := by simpa [hwm] using hhi
          nlinarith
        subst hk0; simpa using h0
      · rcases hs_pm with rfl | rfl
        · have h1 : 0 ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_left (le_of_lt hδ₀Z)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ (δ₀ : ℤ) := by simpa [hwm, max_eq_right (le_of_lt hδ₀Z)] using hhi
          have hklo : 0 ≤ k := by nlinarith
          have hkhi : k ≤ 1 := by nlinarith
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa using hs_mem
        · have h1 : -(δ₀ : ℤ) ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_right (by omega : -(δ₀ : ℤ) ≤ 0)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 0 := by simpa [hwm, max_eq_left (by omega : -(δ₀ : ℤ) ≤ 0)] using hhi
          have hklo : -1 ≤ k := by nlinarith
          have hkhi : k ≤ 0 := by nlinarith
          have : k = 0 ∨ k = -1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa using hs_mem
      · rcases hs_pm with rfl | rfl
        · have h1 : 0 ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_left (by omega : (0 : ℤ) ≤ 2 * (δ₀ : ℤ))] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 2 * (δ₀ : ℤ) := by simpa [hwm, max_eq_right (by omega : (0 : ℤ) ≤ 2 * (δ₀ : ℤ))] using hhi
          have hklo : 0 ≤ k := by nlinarith
          have hkhi : k ≤ 2 := by nlinarith
          have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl | rfl
          · simpa using h0
          · simpa using hs_mem
          · simpa using h2s_mem
        · have h1 : -2 * (δ₀ : ℤ) ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_right (by omega : -(2 * (δ₀ : ℤ)) ≤ 0)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 0 := by simpa [hwm, max_eq_left (by omega : -(2 * (δ₀ : ℤ)) ≤ 0)] using hhi
          have hklo : -2 ≤ k := by nlinarith
          have hkhi : k ≤ 0 := by nlinarith
          have : k = 0 ∨ k = -1 ∨ k = -2 := by omega
          rcases this with rfl | rfl | rfl
          · simpa using h0
          · simpa using hs_mem
          · simpa using h2s_mem
      · rcases hs_pm with rfl | rfl
        · have h1 : -(δ₀ : ℤ) ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_right (by omega : -(δ₀ : ℤ) ≤ 0)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ 0 := by simpa [hwm, max_eq_left (by omega : -(δ₀ : ℤ) ≤ 0)] using hhi
          have hklo : -1 ≤ k := by nlinarith
          have hkhi : k ≤ 0 := by nlinarith
          have : k = 0 ∨ k = -1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa [hwm] using hw
        · have h1 : 0 ≤ k * (δ₀ : ℤ) := by simpa [hwm, min_eq_left (le_of_lt hδ₀Z)] using hlo
          have h2 : k * (δ₀ : ℤ) ≤ (δ₀ : ℤ) := by simpa [hwm, max_eq_right (le_of_lt hδ₀Z)] using hhi
          have hklo : 0 ≤ k := by nlinarith
          have hkhi : k ≤ 1 := by nlinarith
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · simpa using h0
          · simpa [hwm] using hw
    · have hbadw : IsBadPair (s * (δ₀ : ℤ)) w := by
        push Not at hsmall_m
        rcases hsmall_m with ⟨hm0, hms, hm2s, hmns⟩
        have hcancel : ∀ c : ℤ, c * (δ₀ : ℤ) = 0 → c = 0 := fun c hc ↦ by
          rcases mul_eq_zero.mp hc with h | h <;> [exact h; omega]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have := hcancel s h; rcases hs_pm with rfl | rfl <;> omega
        · intro h; exact hm0 (hcancel m (by linarith))
        · intro h; exact hms (by have := hcancel (m - s) (by linarith); omega)
        · intro h; exact hmns (by have := hcancel (m + s) (by linarith); omega)
        · intro h; exact hm2s (by have := hcancel (m - 2 * s) (by linarith); omega)
        · intro h; have := hcancel (2 * m - s) (by linarith); rcases hs_pm with rfl | rfl <;> omega
      obtain ⟨δ, hδ_pos, hδ_s, hδ_w, hδ_fill⟩ := hspan (s * (δ₀ : ℤ)) hs_mem w hw hbadw
      have hδ_dvd_δ₀ : (δ : ℤ) ∣ (δ₀ : ℤ) := by rcases hs_pm with rfl | rfl <;> simpa using hδ_s
      have hδ_le : δ ≤ δ₀ := by have := Int.le_of_dvd hδ₀Z hδ_dvd_δ₀; omega
      have hδ_ge : δ₀ ≤ δ := by
        by_contra hlt
        exact hδ₀_min δ (by omega) ⟨s * (δ₀ : ℤ), hs_mem, w, hw, hbadw, ⟨hδ_pos, hδ_s, hδ_w, hδ_fill⟩⟩
      have hδ_eq : δ = δ₀ := by omega
      subst hδ_eq
      exact hδ_fill k (le_trans (by omega) hlo) (le_trans hhi (by omega))
  have hAne : A.Nonempty := ⟨0, h0⟩
  let lo := A.min' hAne
  let hi := A.max' hAne
  have hlo_mem : lo ∈ A := min'_mem A hAne
  have hhi_mem : hi ∈ A := max'_mem A hAne
  obtain ⟨mlo, hmlo⟩ := hdvd_all lo hlo_mem
  obtain ⟨mhi, hmhi⟩ := hdvd_all hi hhi_mem
  have hlo_le0 : lo ≤ 0 := min'_le A 0 h0
  have h0_lehi : 0 ≤ hi := le_max' A 0 h0
  have hmlo_le : mlo ≤ 0 := by nlinarith
  have hmhi_ge : 0 ≤ mhi := by nlinarith
  have hAeq : A = (Finset.range (mhi - mlo + 1).toNat).image (fun (k : ℕ) ↦ lo + (k : ℤ) * (δ₀ : ℤ)) := by
    ext x
    simp only [mem_image, mem_range]
    constructor
    · intro hx
      obtain ⟨mx, hmx⟩ := hdvd_all x hx
      have hx_lo : lo ≤ x := min'_le A x hx
      have hx_hi : x ≤ hi := le_max' A x hx
      have hmx_lo : mlo ≤ mx := by nlinarith
      have hmx_hi : mx ≤ mhi := by nlinarith
      refine ⟨(mx - mlo).toNat, by omega, ?_⟩
      have : ((mx - mlo).toNat : ℤ) = mx - mlo := Int.toNat_of_nonneg (by omega)
      rw [this]; linarith
    · rintro ⟨k, hk, rfl⟩
      have hk_le : (k : ℤ) ≤ mhi - mlo := by omega
      have hval : lo + (k : ℤ) * (δ₀ : ℤ) = (mlo + (k : ℤ)) * (δ₀ : ℤ) := by linarith
      rw [hval]
      by_cases hneg : mlo + (k : ℤ) ≤ 0
      · refine hinterval lo hlo_mem (mlo + k) ?_ ?_
        · have h1 : lo ≤ (mlo + (k : ℤ)) * (δ₀ : ℤ) := by
            rw [hmlo, mul_comm (δ₀ : ℤ) mlo]
            exact mul_le_mul_of_nonneg_right (by omega : mlo ≤ mlo + (k : ℤ)) (le_of_lt hδ₀Z)
          exact le_trans (min_le_right (0 : ℤ) lo) h1
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hδ₀Z)) (le_max_left (0 : ℤ) lo)
      · refine hinterval hi hhi_mem (mlo + k) ?_ ?_
        · exact le_trans (min_le_left (0 : ℤ) hi) (mul_nonneg (by omega) (le_of_lt hδ₀Z))
        · have h2 : (mlo + (k : ℤ)) * (δ₀ : ℤ) ≤ hi := by
            rw [hmhi, mul_comm (δ₀ : ℤ) mhi]
            exact mul_le_mul_of_nonneg_right (by omega : mlo + (k : ℤ) ≤ mhi) (le_of_lt hδ₀Z)
          exact le_trans h2 (le_max_right (0 : ℤ) hi)
  have hcard_eq : A.card = (mhi - mlo + 1).toNat := by
    rw [hAeq, card_image_of_injective _ (fun k₁ k₂ h ↦ by
      have : ((k₁ : ℤ) - (k₂ : ℤ)) * (δ₀ : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2 <;> omega), card_range]
  exact ⟨lo, δ₀, hδ₀_pos, by rwa [hcard_eq]⟩

private def IsPrimBad (u v : ℤ) : Prop :=
  u < v ∧ IsBadPair u v ∧ Nat.Coprime u.natAbs v.natAbs

private lemma card_interval_family_onesided (S : Finset (ℕ × ℕ)) (P : Finset (ℤ × ℤ))
    (hS3 : ∀ p ∈ S, 3 ≤ p.1 + p.2)
    (h1 : ∀ p ∈ S, p.1 ≤ 1 ∨ p.2 ≤ 1)
    (hcov : ∀ p ∈ S, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P) :
    S.card ≤ P.card := by
  let f : ℕ × ℕ → ℤ × ℤ := fun p ↦
    if p.2 = 0 then (-(p.1 : ℤ), -1)
    else if p.2 = 1 then (-(p.1 : ℤ), 1)
    else if p.1 = 0 then (1, (p.2 : ℤ))
    else (-1, (p.2 : ℤ))
  have hf_mem : ∀ p ∈ S, f p ∈ P := by
    intro ⟨l, r⟩ hp
    have h3 := hS3 (l, r) hp
    have hmin := h1 (l, r) hp
    dsimp only [f]
    split_ifs with hr0 hr1 hl0
    · subst hr0
      refine hcov (l, 0) hp (-(l : ℤ)) (-1) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    · subst hr1
      refine hcov (l, 1) hp (-(l : ℤ)) 1 ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    · subst hl0
      refine hcov (0, r) hp 1 (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    · have hl1 : l = 1 := by omega
      subst hl1
      refine hcov (1, r) hp (-1) (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
  have hf_inj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro ⟨l₁, r₁⟩ hp₁ ⟨l₂, r₂⟩ hp₂ heq
    have h3₁ := hS3 (l₁, r₁) hp₁
    have h3₂ := hS3 (l₂, r₂) hp₂
    have hm₁ := h1 (l₁, r₁) hp₁
    have hm₂ := h1 (l₂, r₂) hp₂
    dsimp only [f] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;> ext <;> omega
  calc S.card = (S.image f).card := (card_image_of_injOn hf_inj).symm
    _ ≤ P.card := card_le_card (image_subset_iff.mpr hf_mem)

/- ### Bölüm 1: `M ≤ 15` İçin Keskin Aralarında-Asal / Ortak-Bölenli Çift Sayımı -/

private def copPairs (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2 ∧ Nat.Coprime q.1 q.2)

private def ncopPairs (M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2 ∧ ¬ Nat.Coprime q.1 q.2)

private def phiSum (n : ℕ) : ℕ := (Finset.Icc 1 n).sum Nat.totient

private lemma card_filter_coprime_Icc {b : ℕ} (hb : 1 ≤ b) :
    ((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)).card = Nat.totient b := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · decide
  · rw [Nat.totient]; congr 1; ext a; simp only [mem_filter, mem_Icc, mem_range]; constructor
    · rintro ⟨⟨ha1, hab⟩, hcop⟩; refine ⟨?_, hcop.symm⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exfalso; have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega
      · exact hlt
    · rintro ⟨hab, hcop⟩; refine ⟨⟨?_, le_of_lt hab⟩, hcop.symm⟩
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      have := hcop.gcd_eq_one; rw [Nat.gcd_zero_right] at this; omega

private lemma card_copPairs_eq (M : ℕ) (hM : 2 ≤ M) : (copPairs M).card = phiSum M - M := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise (s := copPairs M) (t := Finset.Icc 2 M)
    (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
  rw [hfib]
  have hsum : (Finset.Icc 2 M).sum (fun b ↦ ((copPairs M).filter (fun q ↦ q.2 = b)).card) =
      (Finset.Icc 2 M).sum (fun b ↦ Nat.totient b - 1) := by
    refine sum_congr rfl fun b hb ↦ ?_
    have hb2 := (mem_Icc.mp hb).1; have hbM := (mem_Icc.mp hb).2
    have heq : (copPairs M).filter (fun q ↦ q.2 = b) =
        (((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)).erase 1).image (fun a ↦ (a, b)) := by
      ext ⟨a, b'⟩; simp only [copPairs, mem_filter, mem_product, mem_Icc, mem_image, mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨ha2, _⟩, _⟩, hab, hcop⟩, rfl⟩; exact ⟨a, ⟨by omega, ⟨by omega, by omega⟩, hcop⟩, rfl, rfl⟩
      · rintro ⟨a', ⟨ha1, ⟨ha1', hab⟩, hcop⟩, rfl, rfl⟩
        have hlt : a' < b := by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exfalso; have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega
          · exact hlt
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨hb2, hbM⟩⟩, hlt, hcop⟩, rfl⟩
    rw [heq, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1)]
    have h1in : 1 ∈ (Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b) := by
      simp only [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_left b⟩
    rw [card_erase_of_mem h1in, card_filter_coprime_Icc (by omega)]
  rw [hsum]
  have hadd : (Finset.Icc 2 M).sum (fun b ↦ Nat.totient b - 1) + (M - 1) = (Finset.Icc 2 M).sum Nat.totient := by
    have h1 : (Finset.Icc 2 M).sum (fun b ↦ (Nat.totient b - 1) + 1) = (Finset.Icc 2 M).sum Nat.totient :=
      sum_congr rfl fun b hb ↦ Nat.sub_add_cancel (Nat.totient_pos.mpr (by have := (mem_Icc.mp hb).1; omega))
    rw [sum_add_distrib, sum_const, Nat.card_Icc] at h1; simpa [smul_eq_mul] using h1
  have hphi_split : phiSum M = 1 + (Finset.Icc 2 M).sum Nat.totient := by
    simp only [phiSum]
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), Nat.totient_one]
  omega

private lemma card_cop_add_ncop (M : ℕ) (hM : 2 ≤ M) :
    2 * ((copPairs M).card + (ncopPairs M).card) = (M - 1) * (M - 2) := by
  classical
  let All := ((Finset.Icc 2 M) ×ˢ (Finset.Icc 2 M)).filter (fun q ↦ q.1 < q.2)
  have hC : copPairs M = All.filter (fun q ↦ Nat.Coprime q.1 q.2) := by ext q; simp [copPairs, All, and_assoc]
  have hNC : ncopPairs M = All.filter (fun q ↦ ¬ Nat.Coprime q.1 q.2) := by ext q; simp [ncopPairs, All, and_assoc]
  rw [hC, hNC, card_filter_add_card_filter_not]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := All) (t := Finset.Icc 2 M)
    (f := Prod.snd) (fun q hq ↦ (mem_product.mp (mem_filter.mp hq).1).2)
  rw [hfib]
  have hsum : (Finset.Icc 2 M).sum (fun b ↦ (All.filter (fun q ↦ q.2 = b)).card) =
      (Finset.Icc 2 M).sum (fun b ↦ b - 2) := by
    refine sum_congr rfl fun b hb ↦ ?_
    have hb2 := (mem_Icc.mp hb).1; have hbM := (mem_Icc.mp hb).2
    have heq : All.filter (fun q ↦ q.2 = b) = (Finset.Icc 2 (b - 1)).image (fun a ↦ (a, b)) := by
      ext ⟨a, b'⟩; simp only [All, mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq]; constructor
      · rintro ⟨⟨⟨⟨ha2, _⟩, _⟩, hab⟩, rfl⟩; exact ⟨a, ⟨ha2, by omega⟩, rfl, rfl⟩
      · rintro ⟨a', ⟨ha2, hab⟩, rfl, rfl⟩; exact ⟨⟨⟨⟨ha2, by omega⟩, ⟨hb2, hbM⟩⟩, by omega⟩, rfl⟩
    rw [heq, card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), Nat.card_Icc]; omega
  rw [hsum]
  have hshift : (Finset.Icc 2 M).sum (fun b ↦ b - 2) = (Finset.range (M - 1)).sum (fun i ↦ i) := by
    refine Finset.sum_bij (fun b _ ↦ b - 2) ?_ ?_ ?_ ?_
    · intro b hb; simp only [mem_Icc, mem_range] at hb ⊢; omega
    · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
    · intro k hk; simp only [mem_range] at hk; exact ⟨k + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro b _; rfl
  rw [hshift, mul_comm, Finset.sum_range_id_mul_two]
  have : M - 1 - 1 = M - 2 := by omega
  rw [this]

private def gcdFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, a, b => if a = 0 then b else gcdFuel fuel (b % a) a

private theorem gcdFuel_eq_gcd (fuel a b : Nat) (hf : a < fuel) : gcdFuel fuel a b = Nat.gcd a b := by
  induction fuel generalizing a b with
  | zero => omega
  | succ fuel ih =>
    simp only [gcdFuel]
    by_cases ha : a = 0
    · subst ha; simp
    · simp only [ha, ↓reduceIte]
      have hlt : b % a < a := Nat.mod_lt b (by omega)
      rw [ih (b % a) a (by omega), ← Nat.gcd_rec a b]

private def countCoprimeFast (b : Nat) : Nat :=
  (List.range b).countP (fun i => gcdFuel (i + 2) (i + 1) b == 1)

private def phiSumFast : Nat → Nat
  | 0 => 0
  | n + 1 => phiSumFast n + countCoprimeFast (n + 1)

private lemma countCoprimeFast_eq_totient {b : ℕ} (hb : 1 ≤ b) :
    countCoprimeFast b = Nat.totient b := by
  rw [← card_filter_coprime_Icc hb, countCoprimeFast]
  have hcongr : (List.range b).countP (fun i => gcdFuel (i + 2) (i + 1) b == 1) =
      (List.range b).countP (fun i => Nat.gcd (i + 1) b == 1) := by
    apply List.countP_congr
    intro i hi; rw [gcdFuel_eq_gcd (i + 2) (i + 1) b (by omega)]
  rw [hcongr, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hbij : ((Finset.Icc 1 b).filter (fun a ↦ Nat.Coprime a b)) =
      ((List.range b).filter (fun i ↦ Nat.gcd (i + 1) b == 1)).toFinset.image (fun i ↦ i + 1) := by
    ext a; simp only [mem_filter, mem_Icc, mem_image, List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq, Nat.Coprime]
    constructor
    · rintro ⟨⟨ha1, hab⟩, hcop⟩; exact ⟨a - 1, ⟨by omega, by rwa [Nat.sub_add_cancel ha1]⟩, Nat.sub_add_cancel ha1⟩
    · rintro ⟨i, ⟨hi, hcop⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, hcop⟩
  rw [hbij, card_image_of_injective _ (fun x y h ↦ by omega)]

private lemma phiSum_eq_fast (n : ℕ) : phiSum n = phiSumFast n := by
  induction n with
  | zero => simp [phiSum, phiSumFast]
  | succ n ih =>
    simp only [phiSum, phiSumFast]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), add_comm, ← countCoprimeFast_eq_totient (by omega)]
    exact congrArg (· + countCoprimeFast (n + 1)) ih

private lemma phiSum_val_le23 (M : ℕ) (hM2 : 2 ≤ M) (hM23 : M ≤ 23) :
    (M = 2 → phiSum M = 2) ∧ (M = 3 → phiSum M = 4) ∧ (M = 4 → phiSum M = 6) ∧
    (M = 5 → phiSum M = 10) ∧ (M = 6 → phiSum M = 12) ∧ (M = 7 → phiSum M = 18) ∧
    (M = 8 → phiSum M = 22) ∧ (M = 9 → phiSum M = 28) ∧ (M = 10 → phiSum M = 32) ∧
    (M = 11 → phiSum M = 42) ∧ (M = 12 → phiSum M = 46) ∧ (M = 13 → phiSum M = 58) ∧
    (M = 14 → phiSum M = 64) ∧ (M = 15 → phiSum M = 72) ∧ (M = 16 → phiSum M = 80) ∧
    (M = 17 → phiSum M = 96) ∧ (M = 18 → phiSum M = 102) ∧ (M = 19 → phiSum M = 120) ∧
    (M = 20 → phiSum M = 128) ∧ (M = 21 → phiSum M = 140) ∧ (M = 22 → phiSum M = 150) ∧
    (M = 23 → phiSum M = 172) := by
  rw [phiSum_eq_fast]
  interval_cases M <;> decide

private lemma cop_ncop_bounds_le23 (M : ℕ) (hM2 : 2 ≤ M) (hM23 : M ≤ 23) :
    (2 * (ncopPairs M).card + (M - 2) ≤ 2 * (copPairs M).card) ∧
    (M ≠ 2 → M ≠ 4 → M ≠ 6 → 2 * (ncopPairs M).card + (M - 1) ≤ 2 * (copPairs M).card) ∧
    (M = 2 → (ncopPairs M).card = 0 ∧ (copPairs M).card = 0) ∧
    (M = 4 → (ncopPairs M).card = 1 ∧ (copPairs M).card = 2) ∧
    (M = 6 → (ncopPairs M).card = 4 ∧ (copPairs M).card = 6) := by
  by_cases hM2eq : M = 2
  · subst hM2eq
    have hnc : (ncopPairs 2).card = 0 := by decide
    have hcp : (copPairs 2).card = 0 := by decide
    omega
  · have hc := card_copPairs_eq M hM2
    have htot := card_cop_add_ncop M hM2
    have hphi := phiSum_val_le23 M hM2 hM23
    interval_cases M <;> (norm_num at hphi hc htot; omega)

private lemma ncop_pair_sharp_le23 (L R : ℕ) (hL2 : 2 ≤ L) (hL23 : L ≤ 23) (hR2 : 2 ≤ R) (hR23 : R ≤ 23) :
    (ncopPairs L).card + (ncopPairs R).card + (min L R - 1) ≤ (copPairs L).card + (copPairs R).card + 1 ∧
    ((copPairs L).card + (copPairs R).card < (ncopPairs L).card + (ncopPairs R).card + (min L R - 1) →
      (L = 2 ∧ R = 2) ∨ (L = 4 ∧ R = 4) ∨ (L = 6 ∧ R = 6)) := by
  have hL := cop_ncop_bounds_le23 L hL2 hL23
  have hR := cop_ncop_bounds_le23 R hR2 hR23
  constructor
  · omega
  · intro hgt
    have hLR : L = R := by omega
    subst hLR
    by_cases h2 : L = 2
    · left; exact ⟨h2, h2⟩
    · by_cases h4 : L = 4
      · right; left; exact ⟨h4, h4⟩
      · by_cases h6 : L = 6
        · right; right; exact ⟨h6, h6⟩
        · exfalso
          have hstrict := hL.2.1 h2 h4 h6
          omega

private lemma card_interval_family_sharp_le_23 (S : Finset (ℕ × ℕ)) (P : Finset (ℤ × ℤ))
    (hS3 : ∀ p ∈ S, 3 ≤ p.1 + p.2)
    (hS23 : ∀ p ∈ S, p.1 ≤ 23 ∧ p.2 ≤ 23)
    (hcov : ∀ p ∈ S, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P) :
    S.card ≤ P.card + 1 ∧
    (P.card < S.card →
      (S.sup Prod.fst = 2 ∧ S.sup Prod.snd = 2) ∨
      (S.sup Prod.fst = 4 ∧ S.sup Prod.snd = 4 ∧ (4, 4) ∈ S) ∨
      (S.sup Prod.fst = 6 ∧ S.sup Prod.snd = 6 ∧ (6, 6) ∈ S)) := by
  classical
  by_cases h1 : ∀ p ∈ S, p.1 ≤ 1 ∨ p.2 ≤ 1
  · have hle := card_interval_family_onesided S P hS3 h1 hcov
    exact ⟨Nat.le_succ_of_le hle, fun hlt ↦ (by omega)⟩
  · push Not at h1
    obtain ⟨⟨l_w, r_w⟩, hwS, hlw2, hrw2⟩ := h1
    have hSne : S.Nonempty := ⟨(l_w, r_w), hwS⟩
    let Λ : ℕ := S.sup Prod.fst
    let R : ℕ := S.sup Prod.snd
    have hΛ2 : 2 ≤ Λ := le_trans (by omega : 2 ≤ l_w) (Finset.le_sup (f := Prod.fst) hwS)
    have hR2 : 2 ≤ R := le_trans (by omega : 2 ≤ r_w) (Finset.le_sup (f := Prod.snd) hwS)
    obtain ⟨pΛ, hpΛS, hpΛeq⟩ := Finset.exists_mem_eq_sup S hSne Prod.fst
    obtain ⟨pR, hpRS, hpReq⟩ := Finset.exists_mem_eq_sup S hSne Prod.snd
    have hΛ23 : Λ ≤ 23 := by change S.sup Prod.fst ≤ 23; rw [hpΛeq]; exact (hS23 pΛ hpΛS).1
    have hR23 : R ≤ 23 := by change S.sup Prod.snd ≤ 23; rw [hpReq]; exact (hS23 pR hpRS).2
    let S_L := S.filter (fun p ↦ p.2 = 0)
    let S_R := S.filter (fun p ↦ p.1 = 0)
    let S_cop := S.filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
    let S_bad := S.filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ¬ Nat.Coprime p.1 p.2)
    have hS_sub : S ⊆ S_L ∪ S_R ∪ S_cop ∪ S_bad := by
      intro ⟨l, r⟩ hp
      have h3 := hS3 (l, r) hp
      simp only [S_L, S_R, S_cop, S_bad, mem_union, mem_filter]
      by_cases hr0 : r = 0
      · left; left; left; exact ⟨hp, hr0⟩
      · by_cases hl0 : l = 0
        · left; left; right; exact ⟨hp, hl0⟩
        · by_cases hcop : Nat.Coprime l r
          · left; right; exact ⟨hp, by omega, by omega, hcop⟩
          · right; exact ⟨hp, by omega, by omega, hcop⟩
    have hS_le : S.card ≤ S_L.card + S_R.card + S_cop.card + S_bad.card := by
      calc S.card ≤ (S_L ∪ S_R ∪ S_cop ∪ S_bad).card := card_le_card hS_sub
        _ ≤ (S_L ∪ S_R ∪ S_cop).card + S_bad.card := card_union_le _ _
        _ ≤ (S_L ∪ S_R).card + S_cop.card + S_bad.card := by linarith [card_union_le (S_L ∪ S_R) S_cop]
        _ ≤ S_L.card + S_R.card + S_cop.card + S_bad.card := by linarith [card_union_le S_L S_R]
    let P_L1 := (Finset.Icc 3 Λ).image (fun (a : ℕ) ↦ (-(a : ℤ), (-1 : ℤ)))
    let P_L2 := (copPairs Λ).image (fun q ↦ (-(q.2 : ℤ), -(q.1 : ℤ)))
    let P_R1 := (Finset.Icc 3 R).image (fun (b : ℕ) ↦ ((1 : ℤ), (b : ℤ)))
    let P_R2 := (copPairs R).image (fun q ↦ ((q.1 : ℤ), (q.2 : ℤ)))
    let P_mix := S_cop.image (fun p ↦ (-(p.1 : ℤ), (p.2 : ℤ)))
    have hPL1_sub : P_L1 ⊆ P := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; simp only [mem_Icc] at ha
      refine hcov pΛ hpΛS (-(a : ℤ)) (-1) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    have hPL2_sub : P_L2 ⊆ P := by
      intro x hx; obtain ⟨⟨a', a⟩, hq, rfl⟩ := mem_image.mp hx
      simp only [copPairs, mem_filter, mem_product, mem_Icc] at hq
      refine hcov pΛ hpΛS (-(a : ℤ)) (-(a' : ℤ)) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩, ?_⟩
      · intro h2
        have ha2 : a = 2 * a' := by omega
        rw [ha2] at hq
        have : a' ∣ Nat.gcd a' (2 * a') := Nat.dvd_gcd dvd_rfl (dvd_mul_left a' 2)
        rw [hq.2.2.gcd_eq_one] at this; have := Nat.le_of_dvd one_pos this; omega
      · simpa [Int.natAbs_neg] using hq.2.2.symm
    have hPR1_sub : P_R1 ⊆ P := by
      intro x hx; obtain ⟨b, hb, rfl⟩ := mem_image.mp hx; simp only [mem_Icc] at hb
      refine hcov pR hpRS 1 (b : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by simp⟩
    have hPR2_sub : P_R2 ⊆ P := by
      intro x hx; obtain ⟨⟨b', b⟩, hq, rfl⟩ := mem_image.mp hx
      simp only [copPairs, mem_filter, mem_product, mem_Icc] at hq
      refine hcov pR hpRS (b' : ℤ) (b : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, ?_, by omega⟩, ?_⟩
      · intro h2
        have hb2 : b = 2 * b' := by omega
        rw [hb2] at hq
        have : b' ∣ Nat.gcd b' (2 * b') := Nat.dvd_gcd dvd_rfl (dvd_mul_left b' 2)
        rw [hq.2.2.gcd_eq_one] at this; have := Nat.le_of_dvd one_pos this; omega
      · simpa using hq.2.2
    have hPmix_sub : P_mix ⊆ P := by
      intro x hx; obtain ⟨⟨l, r⟩, hp, rfl⟩ := mem_image.mp hx
      simp only [S_cop, mem_filter] at hp
      have h3 := hS3 (l, r) hp.1
      refine hcov (l, r) hp.1 (-(l : ℤ)) (r : ℤ) ?_ (by omega) (by omega)
      refine ⟨by omega, ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩, ?_⟩
      · intro hneg
        have hlr : l = r := by omega
        subst hlr
        have := hp.2.2.2.gcd_eq_one; rw [Nat.gcd_self] at this; omega
      · simpa [Int.natAbs_neg] using hp.2.2.2
    have hdisj_L : Disjoint P_L1 P_L2 := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨⟨a', _⟩, hq, heq⟩ := mem_image.mp hx2
      simp only [copPairs, mem_filter, mem_product, mem_Icc] at hq
      simp only [Prod.mk.injEq] at heq; omega
    have hdisj_R : Disjoint P_R1 P_R2 := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨⟨b', _⟩, hq, heq⟩ := mem_image.mp hx2
      simp only [copPairs, mem_filter, mem_product, mem_Icc] at hq
      simp only [Prod.mk.injEq] at heq; omega
    have hdisj_LR : Disjoint (P_L1 ∪ P_L2) (P_R1 ∪ P_R2) := by
      rw [disjoint_left]; intro x hx1 hx2
      have hneg : x.2 < 0 := by
        rcases mem_union.mp hx1 with h | h
        · obtain ⟨_, _, rfl⟩ := mem_image.mp h; omega
        · obtain ⟨⟨a', _⟩, hq, rfl⟩ := mem_image.mp h
          simp only [copPairs, mem_filter, mem_product, mem_Icc] at hq; omega
      have hpos : 0 < x.2 := by
        rcases mem_union.mp hx2 with h | h
        · obtain ⟨b, hb, rfl⟩ := mem_image.mp h; simp only [mem_Icc] at hb; omega
        · obtain ⟨⟨_, b⟩, hq, rfl⟩ := mem_image.mp h
          simp only [copPairs, mem_filter, mem_product, mem_Icc] at hq; omega
      omega
    have hdisj_mix : Disjoint ((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) P_mix := by
      rw [disjoint_left]; intro x hx1 hx2
      obtain ⟨⟨l, r⟩, hp, rfl⟩ := mem_image.mp hx2
      simp only [S_cop, mem_filter] at hp
      rcases mem_union.mp hx1 with hL | hR
      · rcases mem_union.mp hL with h | h
        · obtain ⟨_, _, heq⟩ := mem_image.mp h; simp only [Prod.mk.injEq] at heq; omega
        · obtain ⟨⟨a', _⟩, hq, heq⟩ := mem_image.mp h
          simp only [copPairs, mem_filter, mem_product, mem_Icc] at hq
          simp only [Prod.mk.injEq] at heq; omega
      · rcases mem_union.mp hR with h | h
        · obtain ⟨_, _, heq⟩ := mem_image.mp h; simp only [Prod.mk.injEq] at heq; omega
        · obtain ⟨⟨b', _⟩, hq, heq⟩ := mem_image.mp h
          simp only [copPairs, mem_filter, mem_product, mem_Icc] at hq
          simp only [Prod.mk.injEq] at heq; omega
    have hP_ge : P_L1.card + P_L2.card + P_R1.card + P_R2.card + P_mix.card ≤ P.card := by
      have hsub : ((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) ∪ P_mix ⊆ P :=
        union_subset (union_subset (union_subset hPL1_sub hPL2_sub) (union_subset hPR1_sub hPR2_sub)) hPmix_sub
      calc P_L1.card + P_L2.card + P_R1.card + P_R2.card + P_mix.card
          = (((P_L1 ∪ P_L2) ∪ (P_R1 ∪ P_R2)) ∪ P_mix).card := by
            rw [card_union_of_disjoint hdisj_mix, card_union_of_disjoint hdisj_LR,
              card_union_of_disjoint hdisj_L, card_union_of_disjoint hdisj_R]; ring
        _ ≤ P.card := card_le_card hsub
    have hSL_le : S_L.card ≤ P_L1.card := by
      have hsub : S_L.image Prod.fst ⊆ Finset.Icc 3 Λ := by
        intro l hl; obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
        simp only [S_L, mem_filter] at hp
        have h3 := hS3 p hp.1
        exact mem_Icc.mpr ⟨by omega, Finset.le_sup (f := Prod.fst) hp.1⟩
      have hinj : Set.InjOn Prod.fst (S_L : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ h; simp only [mem_coe, S_L, mem_filter] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.trans hp₂.2.symm)
      rw [← card_image_of_injOn hinj]
      calc (S_L.image Prod.fst).card ≤ (Finset.Icc 3 Λ).card := card_le_card hsub
        _ = P_L1.card := (card_image_of_injective _ (fun a b h ↦ by simp at h; omega)).symm
    have hSR_le : S_R.card ≤ P_R1.card := by
      have hsub : S_R.image Prod.snd ⊆ Finset.Icc 3 R := by
        intro r hr; obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
        simp only [S_R, mem_filter] at hp
        have h3 := hS3 p hp.1
        exact mem_Icc.mpr ⟨by omega, Finset.le_sup (f := Prod.snd) hp.1⟩
      have hinj : Set.InjOn Prod.snd (S_R : Set (ℕ × ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ h; simp only [mem_coe, S_R, mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      rw [← card_image_of_injOn hinj]
      calc (S_R.image Prod.snd).card ≤ (Finset.Icc 3 R).card := card_le_card hsub
        _ = P_R1.card := (card_image_of_injective _ (fun a b h ↦ by simp at h; omega)).symm
    have hScop_eq : S_cop.card = P_mix.card :=
      (card_image_of_injective _ (fun p₁ p₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)).symm
    let B_lt := S_bad.filter (fun p ↦ p.1 < p.2)
    let B_gt := S_bad.filter (fun p ↦ p.2 < p.1)
    let B_eq := S_bad.filter (fun p ↦ p.1 = p.2)
    let Diag := Finset.Icc 2 (min Λ R)
    have h2ge : ∀ p ∈ S_bad, 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 ≤ Λ ∧ p.2 ≤ R := by
      intro ⟨l, r⟩ hp
      simp only [S_bad, mem_filter] at hp
      have hl2 : 2 ≤ l := by
        by_contra h
        have hl1 : l = 1 := by omega
        rw [hl1] at hp; exact hp.2.2.2 (Nat.coprime_one_left r)
      have hr2 : 2 ≤ r := by
        by_contra h
        have hr1 : r = 1 := by omega
        rw [hr1] at hp; exact hp.2.2.2 (Nat.coprime_one_right l)
      exact ⟨hl2, hr2, Finset.le_sup (f := Prod.fst) hp.1, Finset.le_sup (f := Prod.snd) hp.1⟩
    have hlt_le : B_lt.card ≤ (ncopPairs R).card := by
      refine card_le_card fun p hp ↦ ?_
      simp only [B_lt, ncopPairs, mem_filter, mem_product, mem_Icc] at hp ⊢
      have hg := h2ge p hp.1
      exact ⟨⟨⟨hg.1, by omega⟩, ⟨hg.2.1, hg.2.2.2⟩⟩, hp.2, (mem_filter.mp hp.1).2.2.2⟩
    have hgt_le : B_gt.card ≤ (ncopPairs Λ).card := by
      have hsub' : B_gt.image Prod.swap ⊆ ncopPairs Λ := by
        intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        simp only [B_gt, ncopPairs, mem_filter, mem_product, mem_Icc, Prod.swap] at hp ⊢
        have hg := h2ge p hp.1
        exact ⟨⟨⟨hg.2.1, by omega⟩, ⟨hg.1, hg.2.2.1⟩⟩, hp.2, fun hc ↦ (mem_filter.mp hp.1).2.2.2 hc.symm⟩
      rw [← card_image_of_injective B_gt Prod.swap_injective]
      exact card_le_card hsub'
    have hBeq_sub : B_eq.image Prod.fst ⊆ Diag := by
      intro k hk; obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
      simp only [B_eq, Diag, mem_filter, mem_Icc] at hp ⊢
      have hg := h2ge p hp.1
      exact ⟨hg.1, le_min hg.2.2.1 (by omega)⟩
    have hBeq_inj : Set.InjOn Prod.fst (B_eq : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ h; simp only [mem_coe, B_eq, mem_filter] at hp₁ hp₂
      exact Prod.ext h (by rw [← hp₁.2, ← hp₂.2, h])
    have heq_le : B_eq.card ≤ Diag.card := by
      rw [← card_image_of_injOn hBeq_inj]; exact card_le_card hBeq_sub
    have hSbad_le : S_bad.card ≤ B_lt.card + B_gt.card + B_eq.card := by
      have hsub : S_bad ⊆ B_lt ∪ B_gt ∪ B_eq := by
        intro p hp; simp only [B_lt, B_gt, B_eq, mem_union, mem_filter]
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · left; left; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
        · left; right; exact ⟨hp, h⟩
      calc S_bad.card ≤ (B_lt ∪ B_gt ∪ B_eq).card := card_le_card hsub
        _ ≤ B_lt.card + B_gt.card + B_eq.card := by
          linarith [card_union_le (B_lt ∪ B_gt) B_eq, card_union_le B_lt B_gt]
    have hPL2_card : P_L2.card = (copPairs Λ).card :=
      card_image_of_injective _ (fun q₁ q₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    have hPR2_card : P_R2.card = (copPairs R).card :=
      card_image_of_injective _ (fun q₁ q₂ h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega)
    have hDiag_card : Diag.card = min Λ R - 1 := by simp only [Diag, Nat.card_Icc]; omega
    have hsharp := ncop_pair_sharp_le23 Λ R hΛ2 hΛ23 hR2 hR23
    constructor
    · omega
    · intro hgt
      have hstrict : (copPairs Λ).card + (copPairs R).card < (ncopPairs Λ).card + (ncopPairs R).card + (min Λ R - 1) := by
        omega
      rcases hsharp.2 hstrict with ⟨hL2, hR2'⟩ | ⟨hL4, hR4⟩ | ⟨hL6, hR6⟩
      · left; exact ⟨hL2, hR2'⟩
      · right; left
        refine ⟨hL4, hR4, ?_⟩
        by_contra hnot44
        have h4not : 4 ∉ B_eq.image Prod.fst := by
          intro hm; obtain ⟨⟨a, b⟩, hab, ha4⟩ := mem_image.mp hm
          simp only [B_eq, S_bad, mem_filter] at hab
          have hb4 : b = 4 := by omega
          have ha4' : a = 4 := ha4
          subst ha4'; subst hb4; exact hnot44 hab.1.1
        have hsub4 : B_eq.image Prod.fst ⊆ Diag.erase 4 := by
          intro k hk; exact mem_erase.mpr ⟨fun h ↦ h4not (h ▸ hk), hBeq_sub hk⟩
        have h4in : 4 ∈ Diag := by simp only [Diag, mem_Icc]; omega
        have hBeq_lt : B_eq.card ≤ Diag.card - 1 := by
          rw [← card_image_of_injOn hBeq_inj]
          calc (B_eq.image Prod.fst).card ≤ (Diag.erase 4).card := card_le_card hsub4
            _ = Diag.card - 1 := card_erase_of_mem h4in
        have h4vals := (cop_ncop_bounds_le23 4 (by omega) (by omega)).2.2.2.1 rfl
        rw [hL4] at hPL2_card hgt_le; rw [hR4] at hPR2_card hlt_le
        omega
      · right; right
        refine ⟨hL6, hR6, ?_⟩
        by_contra hnot66
        have h6not : 6 ∉ B_eq.image Prod.fst := by
          intro hm; obtain ⟨⟨a, b⟩, hab, ha6⟩ := mem_image.mp hm
          simp only [B_eq, S_bad, mem_filter] at hab
          have hb6 : b = 6 := by omega
          have ha6' : a = 6 := ha6
          subst ha6'; subst hb6; exact hnot66 hab.1.1
        have hsub6 : B_eq.image Prod.fst ⊆ Diag.erase 6 := by
          intro k hk; exact mem_erase.mpr ⟨fun h ↦ h6not (h ▸ hk), hBeq_sub hk⟩
        have h6in : 6 ∈ Diag := by simp only [Diag, mem_Icc]; omega
        have hBeq_lt : B_eq.card ≤ Diag.card - 1 := by
          rw [← card_image_of_injOn hBeq_inj]
          calc (B_eq.image Prod.fst).card ≤ (Diag.erase 6).card := card_le_card hsub6
            _ = Diag.card - 1 := card_erase_of_mem h6in
        have h6vals := (cop_ncop_bounds_le23 6 (by omega) (by omega)).2.2.2.2 rfl
        rw [hL6] at hPL2_card hgt_le; rw [hR6] at hPR2_card hlt_le
        omega

private lemma card_inter_Icc6_le_six {R : Finset ℤ} (hsub : R ⊆ Finset.Icc (-6 : ℤ) 6)
    (hAP : IsZAP R) (h0 : (0 : ℤ) ∉ R) : R.card ≤ 6 := by
  by_contra hgt
  have h7 : 7 ≤ R.card := by omega
  obtain ⟨a, d, hdpos, hReq⟩ := hAP
  have h0in : a ∈ R := by rw [hReq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have h6in : a + 6 * (d : ℤ) ∈ R := by
    rw [hReq]; exact mem_image.mpr ⟨6, mem_range.mpr (by omega), by ring⟩
  have ha_lo := (mem_Icc.mp (hsub h0in)).1
  have h6_hi := (mem_Icc.mp (hsub h6in)).2
  have hd12 : d = 1 ∨ d = 2 := by omega
  rcases hd12 with rfl | rfl
  · have ha_le0 : a ≤ 0 := by omega
    have hk_lt : (-a).toNat < R.card := by omega
    have h0mem : (0 : ℤ) ∈ R := by
      rw [hReq]; refine mem_image.mpr ⟨(-a).toNat, mem_range.mpr hk_lt, ?_⟩
      have : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      rw [this]; ring
    exact h0 h0mem
  · have ha_eq : a = -6 := by omega
    have h0mem : (0 : ℤ) ∈ R := by
      rw [hReq]; refine mem_image.mpr ⟨3, mem_range.mpr (by omega), ?_⟩
      rw [ha_eq]; ring
    exact h0 h0mem

private lemma card_inter_Icc4_le_four {R : Finset ℤ} (hsub : R ⊆ Finset.Icc (-4 : ℤ) 4)
    (hAP : IsZAP R) (h0 : (0 : ℤ) ∉ R) : R.card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ R.card := by omega
  obtain ⟨a, d, hdpos, hReq⟩ := hAP
  have h0in : a ∈ R := by rw [hReq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have h4in : a + 4 * (d : ℤ) ∈ R := by
    rw [hReq]; exact mem_image.mpr ⟨4, mem_range.mpr (by omega), by ring⟩
  have ha_lo := (mem_Icc.mp (hsub h0in)).1
  have h4_hi := (mem_Icc.mp (hsub h4in)).2
  have hd12 : d = 1 ∨ d = 2 := by omega
  rcases hd12 with rfl | rfl
  · have ha_le0 : a ≤ 0 := by omega
    have h0mem : (0 : ℤ) ∈ R := by
      rw [hReq]; refine mem_image.mpr ⟨(-a).toNat, mem_range.mpr (by omega), ?_⟩
      have : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      rw [this]; ring
    exact h0 h0mem
  · have ha_eq : a = -4 := by omega
    have h0mem : (0 : ℤ) ∈ R := by
      rw [hReq]; refine mem_image.mpr ⟨2, mem_range.mpr (by omega), ?_⟩
      rw [ha_eq]; ring
    exact h0 h0mem

private lemma Icc4_card_four_has_two_good_pairs {R : Finset ℤ}
    (hsub : R ⊆ (Finset.Icc (-4 : ℤ) 4).erase 0) (hAP : IsZAP R) (hcard : R.card = 4) :
    let C0 := (Finset.Icc (-4 : ℤ) 4).erase 0 \ R
    ∃ P1 ∈ C0.powersetCard 2, ∃ P2 ∈ C0.powersetCard 2, P1 ≠ P2 ∧
      (∀ u v : ℤ, P1 = {u, v} → ¬ IsBadPair u v) ∧ (∀ u v : ℤ, P2 = {u, v} → ¬ IsBadPair u v) := by
  intro C0
  obtain ⟨a, d, hdpos, hReq⟩ := hAP
  have h0in : a ∈ R := by rw [hReq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have h3in : a + 3 * (d : ℤ) ∈ R := by rw [hReq]; exact mem_image.mpr ⟨3, mem_range.mpr (by omega), by ring⟩
  have ha_lo := (mem_Icc.mp (mem_erase.mp (hsub h0in)).2).1
  have h3_hi := (mem_Icc.mp (mem_erase.mp (hsub h3in)).2).2
  have h0not : (0 : ℤ) ∉ R := fun h ↦ (mem_erase.mp (hsub h)).1 rfl
  have hd12 : d = 1 ∨ d = 2 := by omega
  have hmk : ∀ u v : ℤ, u ≠ v → u ∈ C0 → v ∈ C0 → ¬ IsBadPair u v →
      ({u, v} : Finset ℤ) ∈ C0.powersetCard 2 ∧ ∀ x y : ℤ, ({u, v} : Finset ℤ) = {x, y} → ¬ IsBadPair x y := by
    intro u v huv hu hv hnb
    refine ⟨mem_powersetCard.mpr ⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
      by rw [card_insert_of_notMem (by simp [huv]), card_singleton]⟩, ?_⟩
    intro x y heq hbad
    have hx : x ∈ ({u, v} : Finset ℤ) := by rw [heq]; simp
    have hy : y ∈ ({u, v} : Finset ℤ) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hbad.2.2.1 rfl
    · exact hnb hbad
    · exact hnb (isBadPair_symm hbad)
    · exact hbad.2.2.1 rfl
  rcases hd12 with rfl | rfl
  · have ha_cases : a = -4 ∨ a = 1 := by
      by_contra h; push Not at h
      have h0mem : (0 : ℤ) ∈ R := by
        rw [hReq]; refine mem_image.mpr ⟨(-a).toNat, mem_range.mpr (by omega), ?_⟩
        have : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
        rw [this]; ring
      exact h0not h0mem
    rcases ha_cases with rfl | rfl
    · have hnotR : ∀ x : ℤ, 1 ≤ x → x ∉ R := by
        intro x hx hxR; rw [hReq] at hxR; obtain ⟨k, hk, hke⟩ := mem_image.mp hxR; rw [mem_range] at hk; omega
      have h1C : (1 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR 1 (by omega)⟩
      have h2C : (2 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR 2 (by omega)⟩
      have h4C : (4 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR 4 (by omega)⟩
      have hm1 := hmk 1 2 (by omega) h1C h2C (fun h ↦ h.2.2.2.2.1 (by omega))
      have hm2 := hmk 2 4 (by omega) h2C h4C (fun h ↦ h.2.2.2.2.1 (by omega))
      refine ⟨{1, 2}, hm1.1, {2, 4}, hm2.1, ?_, hm1.2, hm2.2⟩
      intro heq; have : (1 : ℤ) ∈ ({2, 4} : Finset ℤ) := by rw [← heq]; simp
      simp at this
    · have hnotR : ∀ x : ℤ, x ≤ -1 → x ∉ R := by
        intro x hx hxR; rw [hReq] at hxR; obtain ⟨k, hk, hke⟩ := mem_image.mp hxR; rw [mem_range] at hk; omega
      have hm1C : (-1 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR (-1) (by omega)⟩
      have hm2C : (-2 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR (-2) (by omega)⟩
      have hm4C : (-4 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR (-4) (by omega)⟩
      have hm1 := hmk (-2) (-1) (by omega) hm2C hm1C (fun h ↦ h.2.2.2.2.2 (by omega))
      have hm2 := hmk (-4) (-2) (by omega) hm4C hm2C (fun h ↦ h.2.2.2.2.2 (by omega))
      refine ⟨{-2, -1}, hm1.1, {-4, -2}, hm2.1, ?_, hm1.2, hm2.2⟩
      intro heq; have : (-1 : ℤ) ∈ ({-4, -2} : Finset ℤ) := by rw [← heq]; simp
      simp at this
  · have ha_eq : a = -3 := by
      by_contra h
      have ha_cases : a = -4 ∨ a = -2 := by omega
      rcases ha_cases with rfl | rfl
      · exact h0not (by rw [hReq]; exact mem_image.mpr ⟨2, mem_range.mpr (by omega), by ring⟩)
      · exact h0not (by rw [hReq]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by ring⟩)
    have hnotR : ∀ x : ℤ, x = -4 ∨ x = -2 ∨ x = 2 ∨ x = 4 → x ∉ R := by
      intro x hx hxR; rw [hReq] at hxR; obtain ⟨k, hk, hke⟩ := mem_image.mp hxR; rw [mem_range] at hk
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    have hm4C : (-4 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR (-4) (by omega)⟩
    have hm2C : (-2 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR (-2) (by omega)⟩
    have hp2C : (2 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR 2 (by omega)⟩
    have hp4C : (4 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, hnotR 4 (by omega)⟩
    have hm1 := hmk (-2) 2 (by omega) hm2C hp2C (fun h ↦ h.2.2.2.1 (by omega))
    have hm2 := hmk (-4) 4 (by omega) hm4C hp4C (fun h ↦ h.2.2.2.1 (by omega))
    refine ⟨{-2, 2}, hm1.1, {-4, 4}, hm2.1, ?_, hm1.2, hm2.2⟩
    intro heq; have : (2 : ℤ) ∈ ({-4, 4} : Finset ℤ) := by rw [← heq]; simp
    simp at this

/- ### Bölüm 3: Çift-Yönlü Geniş AP ve Zikzak Zinciri Yardımcıları -/

private lemma card_inter_Wd_le_two {R : Finset ℤ} {d : ℕ} (hd : 0 < d)
    (hAP : IsZAP R) (h0notR : (0 : ℤ) ∉ R) (hdvd : ∀ x ∈ R, (d : ℤ) ∣ x) :
    (R ∩ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ)).card ≤ 2 := by
  classical
  by_contra hgt
  have h3 : 3 ≤ (R ∩ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h3
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hx₁ := mem_inter.mp (hTsub (by simp : x₁ ∈ ({x₁, x₂, x₃} : Finset ℤ)))
  have hx₂ := mem_inter.mp (hTsub (by simp : x₂ ∈ ({x₁, x₂, x₃} : Finset ℤ)))
  have hx₃ := mem_inter.mp (hTsub (by simp : x₃ ∈ ({x₁, x₂, x₃} : Finset ℤ)))
  obtain ⟨a, δ, hδpos, hReq⟩ := hAP
  have hRcard : 3 ≤ R.card := by
    have := card_le_card (subset_trans hTsub inter_subset_left); rw [hTcard] at this; exact this
  have h0inR : a ∈ R := by rw [hReq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have h1inR : a + (δ : ℤ) ∈ R := by rw [hReq]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  have hd_dvd_δ : (d : ℤ) ∣ (δ : ℤ) := by simpa using dvd_sub (hdvd _ h1inR) (hdvd _ h0inR)
  obtain ⟨k, hk⟩ := hd_dvd_δ
  have hkpos : 0 < k := by nlinarith
  have hdiff : ∀ u ∈ R, ∀ v ∈ R, (δ : ℤ) ∣ (v - u) := by
    intro u hu v hv; rw [hReq] at hu hv
    obtain ⟨iu, _, rfl⟩ := mem_image.mp hu; obtain ⟨iv, _, rfl⟩ := mem_image.mp hv
    exact ⟨(iv : ℤ) - (iu : ℤ), by ring⟩
  have hno0 : ∀ u ∈ R, ∀ v ∈ R, u < 0 → 0 < v → ¬ ((δ : ℤ) ∣ u) := by
    intro u hu v hv hu0 hv0 hdvd_u
    rw [hReq] at hu hv
    obtain ⟨iu, hiu, rfl⟩ := mem_image.mp hu; obtain ⟨iv, hiv, rfl⟩ := mem_image.mp hv
    rw [mem_range] at hiu hiv
    obtain ⟨t, ht⟩ := hdvd_u
    have ht_neg : t < 0 := by nlinarith
    have hidx_lt : (iu : ℤ) - t < (iv : ℤ) := by nlinarith
    have h0mem : a + (((iu : ℤ) - t).toNat : ℤ) * (δ : ℤ) ∈ R := by
      rw [hReq]; exact mem_image.mpr ⟨((iu : ℤ) - t).toNat, mem_range.mpr (by omega), rfl⟩
    have hval : a + (((iu : ℤ) - t).toNat : ℤ) * (δ : ℤ) = 0 := by
      have : (((iu : ℤ) - t).toNat : ℤ) = (iu : ℤ) - t := Int.toNat_of_nonneg (by omega)
      rw [this]; linarith
    rw [hval] at h0mem; exact h0notR h0mem
  have hmem_W : ∀ x ∈ ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ),
      ∃ c : ℤ, (c = -2 ∨ c = -1 ∨ c = 1 ∨ c = 2) ∧ x = c * (d : ℤ) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨-2, Or.inl rfl, by ring⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨1, Or.inr (Or.inr (Or.inl rfl)), by ring⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inr rfl)), by ring⟩
  obtain ⟨c₁, hc₁, rfl⟩ := hmem_W x₁ hx₁.2
  obtain ⟨c₂, hc₂, rfl⟩ := hmem_W x₂ hx₂.2
  obtain ⟨c₃, hc₃, rfl⟩ := hmem_W x₃ hx₃.2
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hk_dvd : ∀ ci cj : ℤ, ci * (d : ℤ) ∈ R → cj * (d : ℤ) ∈ R → k ∣ (cj - ci) := by
    intro ci cj hci hcj; obtain ⟨q, hq⟩ := hdiff _ hci _ hcj; refine ⟨q, ?_⟩
    have h0 : (cj - ci - k * q) * (d : ℤ) = 0 := by
      calc (cj - ci - k * q) * (d : ℤ) = cj * (d : ℤ) - ci * (d : ℤ) - ((d : ℤ) * k) * q := by ring
        _ = cj * (d : ℤ) - ci * (d : ℤ) - (δ : ℤ) * q := by rw [← hk]
        _ = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h <;> linarith
  have hk_ndvd : ∀ ci cj : ℤ, ci * (d : ℤ) ∈ R → cj * (d : ℤ) ∈ R → ci < 0 → 0 < cj → ¬ (k ∣ ci) := by
    intro ci cj hci hcj hneg hpos hdvd_c
    apply hno0 (ci * d) hci (cj * d) hcj (mul_neg_of_neg_of_pos hneg hdZ) (mul_pos hpos hdZ)
    obtain ⟨q, hq⟩ := hdvd_c
    exact ⟨q, by calc ci * (d : ℤ) = (k * q) * (d : ℤ) := by rw [hq]
      _ = ((d : ℤ) * k) * q := by ring
      _ = (δ : ℤ) * q := by rw [← hk]⟩
  have h12' : c₁ ≠ c₂ := fun h ↦ h12 (by rw [h])
  have h13' : c₁ ≠ c₃ := fun h ↦ h13 (by rw [h])
  have h23' : c₂ ≠ c₃ := fun h ↦ h23 (by rw [h])
  have hC_card : ({c₁, c₂, c₃} : Finset ℤ).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12', h13']), card_insert_of_notMem (by simp [h23']), card_singleton]
  have hC_sub : ({c₁, c₂, c₃} : Finset ℤ) ⊆ {-2, -1, 1, 2} := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl <;> assumption
  have hC_R : ∀ v ∈ ({c₁, c₂, c₃} : Finset ℤ), v * (d : ℤ) ∈ R := by
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exact hx₁.1; exact hx₂.1; exact hx₃.1
  have hk1_of_dvd1 : k ∣ 1 → k = 1 := fun hd1 ↦ le_antisymm (Int.le_of_dvd one_pos hd1) (by omega)
  by_cases hm2 : (-2 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ)
  · by_cases hm1 : (-1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ)
    · have hk1 : k = 1 := hk1_of_dvd1 (by simpa using hk_dvd (-2) (-1) (hC_R _ hm2) (hC_R _ hm1))
      by_cases hp1 : (1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ)
      · exact hk_ndvd (-1) 1 (hC_R _ hm1) (hC_R _ hp1) (by omega) (by omega) (by rw [hk1]; exact one_dvd _)
      · by_cases hp2 : (2 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ)
        · exact hk_ndvd (-1) 2 (hC_R _ hm1) (hC_R _ hp2) (by omega) (by omega) (by rw [hk1]; exact one_dvd _)
        · have hle : ({c₁, c₂, c₃} : Finset ℤ) ⊆ {-2, -1} := by
            intro v hv; have := hC_sub hv; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · left; rfl
            · right; rfl
            · exact (hp1 hv).elim
            · exact (hp2 hv).elim
          have hle' := card_le_card hle; have h2c : ({-2, -1} : Finset ℤ).card ≤ 2 := card_le_two; omega
    · have hle : ({c₁, c₂, c₃} : Finset ℤ) ⊆ {-2, 1, 2} := by
        intro v hv; have := hC_sub hv; simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl
        · left; rfl
        · exact (hm1 hv).elim
        · right; left; rfl
        · right; right; rfl
      have h3c : ({-2, 1, 2} : Finset ℤ).card = 3 := by decide
      have heq : ({c₁, c₂, c₃} : Finset ℤ) = {-2, 1, 2} := eq_of_subset_of_card_le hle (by omega)
      have hp1 : (1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
      have hp2 : (2 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
      have hk1 : k = 1 := hk1_of_dvd1 (by simpa using hk_dvd 1 2 (hC_R _ hp1) (hC_R _ hp2))
      exact hk_ndvd (-2) 1 (hC_R _ hm2) (hC_R _ hp1) (by omega) (by omega) (by rw [hk1]; exact one_dvd _)
  · have hle : ({c₁, c₂, c₃} : Finset ℤ) ⊆ {-1, 1, 2} := by
      intro v hv; have := hC_sub hv; simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact (hm2 hv).elim
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    have h3c : ({-1, 1, 2} : Finset ℤ).card = 3 := by decide
    have heq : ({c₁, c₂, c₃} : Finset ℤ) = {-1, 1, 2} := eq_of_subset_of_card_le hle (by omega)
    have hm1 : (-1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
    have hp1 : (1 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
    have hp2 : (2 : ℤ) ∈ ({c₁, c₂, c₃} : Finset ℤ) := by rw [heq]; simp
    have hk1 : k = 1 := hk1_of_dvd1 (by simpa using hk_dvd 1 2 (hC_R _ hp1) (hC_R _ hp2))
    exact hk_ndvd (-1) 1 (hC_R _ hm1) (hC_R _ hp1) (by omega) (by omega) (by rw [hk1]; exact one_dvd _)

private lemma isZAP_step_unique {A : Finset ℤ} {a₁ a₂ : ℤ} {d₁ d₂ : ℕ}
    (hcard : 2 ≤ A.card) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (heq₁ : A = (Finset.range A.card).image (fun (k : ℕ) ↦ a₁ + (k : ℤ) * (d₁ : ℤ)))
    (heq₂ : A = (Finset.range A.card).image (fun (k : ℕ) ↦ a₂ + (k : ℤ) * (d₂ : ℤ))) :
    a₁ = a₂ ∧ d₁ = d₂ := by
  have hmin1 : ∀ x ∈ A, a₁ ≤ x := by
    intro x hx; rw [heq₁] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx; nlinarith
  have hmin2 : ∀ x ∈ A, a₂ ≤ x := by
    intro x hx; rw [heq₂] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx; nlinarith
  have ha1_mem : a₁ ∈ A := by rw [heq₁]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have ha2_mem : a₂ ∈ A := by rw [heq₂]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have ha_eq : a₁ = a₂ := le_antisymm (hmin1 a₂ ha2_mem) (hmin2 a₁ ha1_mem)
  subst ha_eq
  have h1_mem1 : a₁ + (d₁ : ℤ) ∈ A := by rw [heq₁]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  have h1_mem2 : a₁ + (d₂ : ℤ) ∈ A := by rw [heq₂]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
  rw [heq₂] at h1_mem1; obtain ⟨k₂, _, hk₂⟩ := mem_image.mp h1_mem1
  rw [heq₁] at h1_mem2; obtain ⟨k₁, _, hk₁⟩ := mem_image.mp h1_mem2
  have hk₂_pos : 1 ≤ k₂ := by
    by_contra h
    have hk0 : k₂ = 0 := by omega
    rw [hk0, Nat.cast_zero, zero_mul, add_zero] at hk₂; omega
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h
    have hk0 : k₁ = 0 := by omega
    rw [hk0, Nat.cast_zero, zero_mul, add_zero] at hk₁; omega
  have hd_le1 : (d₂ : ℤ) ≤ (d₁ : ℤ) := by nlinarith
  have hd_le2 : (d₁ : ℤ) ≤ (d₂ : ℤ) := by nlinarith
  exact ⟨rfl, by omega⟩

private lemma isZAP_neg {A : Finset ℤ} (hA : IsZAP A) : IsZAP (A.image (fun x ↦ -x)) := by
  obtain ⟨a, d, hd, hAeq⟩ := hA
  have hcard : (A.image (fun x ↦ -x)).card = A.card := card_image_of_injective A neg_injective
  by_cases h0 : A.card = 0
  · refine ⟨0, 1, by omega, ?_⟩
    rw [hcard, h0]; have hAe : A = ∅ := card_eq_zero.mp h0; simp [hAe]
  · refine ⟨-(a + ((A.card - 1 : ℕ) : ℤ) * (d : ℤ)), d, hd, ?_⟩
    rw [hcard]; ext y; simp only [mem_image, mem_range]; constructor
    · rintro ⟨x, hx, rfl⟩; rw [hAeq] at hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx; rw [mem_range] at hk
      refine ⟨A.card - 1 - k, by omega, ?_⟩
      have hcast : ((A.card - 1 - k : ℕ) : ℤ) = ((A.card - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
      rw [hcast]; ring
    · rintro ⟨k, hk, rfl⟩
      refine ⟨a + ((A.card - 1 - k : ℕ) : ℤ) * (d : ℤ), ?_, ?_⟩
      · have hm : a + ((A.card - 1 - k : ℕ) : ℤ) * (d : ℤ) ∈ (Finset.range A.card).image (fun (j : ℕ) ↦ a + (j : ℤ) * (d : ℤ)) :=
          mem_image.mpr ⟨A.card - 1 - k, mem_range.mpr (by omega), rfl⟩
        rwa [← hAeq] at hm
      · have hcast : ((A.card - 1 - k : ℕ) : ℤ) = ((A.card - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
        rw [hcast]; ring

private lemma dvd_of_mem_isZAP_zero {B : Finset ℤ} {a : ℤ} {d : ℕ}
    (hBeq : B = (Finset.range B.card).image (fun (k : ℕ) ↦ a + (k : ℤ) * (d : ℤ)))
    {u : ℤ} (h0 : (0 : ℤ) ∈ B) (hu : u ∈ B) : (d : ℤ) ∣ u := by
  rw [hBeq] at h0 hu
  obtain ⟨k0, _, hk0_eq⟩ := mem_image.mp h0
  obtain ⟨ku, _, hku_eq⟩ := mem_image.mp hu
  exact ⟨(ku : ℤ) - (k0 : ℤ), by linarith⟩

private lemma Wd_bad_pair_of_all_bad {CZ : Finset ℤ} {d : ℕ} (hd : 0 < d)
    (hAllBad : ∀ u ∈ CZ, ∀ v ∈ CZ, u ≠ v → IsBadPair u v)
    (hWd2 : 2 ≤ (({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) ∩ CZ).card) :
    ((d : ℤ) ∈ CZ ∧ -2 * (d : ℤ) ∈ CZ) ∨ (-(d : ℤ) ∈ CZ ∧ 2 * (d : ℤ) ∈ CZ) := by
  by_cases hp1 : (d : ℤ) ∈ CZ
  · by_cases hm2 : -2 * (d : ℤ) ∈ CZ
    · left; exact ⟨hp1, hm2⟩
    · exfalso
      have hm1 : -(d : ℤ) ∉ CZ := fun h ↦ (hAllBad (d : ℤ) hp1 (-(d : ℤ)) h (by omega)).2.2.2.1 (by omega)
      have hp2 : 2 * (d : ℤ) ∉ CZ := fun h ↦ (hAllBad (d : ℤ) hp1 (2 * (d : ℤ)) h (by omega)).2.2.2.2.1 (by omega)
      have hsub : ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) ∩ CZ ⊆ {(d : ℤ)} := by
        intro x hx; simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
        rcases hx with ⟨h | h | h | h, hxC⟩
        · exfalso; exact hm2 (h ▸ hxC)
        · exfalso; exact hm1 (h ▸ hxC)
        · exact h
        · exfalso; exact hp2 (h ▸ hxC)
      have := card_le_card hsub; rw [card_singleton] at this; omega
  · by_cases hm1 : -(d : ℤ) ∈ CZ
    · by_cases hp2 : 2 * (d : ℤ) ∈ CZ
      · right; exact ⟨hm1, hp2⟩
      · exfalso
        have hm2 : -2 * (d : ℤ) ∉ CZ := fun h ↦ (hAllBad (-(d : ℤ)) hm1 (-2 * (d : ℤ)) h (by omega)).2.2.2.2.1 (by omega)
        have hsub : ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) ∩ CZ ⊆ {-(d : ℤ)} := by
          intro x hx; simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          rcases hx with ⟨h | h | h | h, hxC⟩
          · exfalso; exact hm2 (h ▸ hxC)
          · exact h
          · exfalso; exact hp1 (h ▸ hxC)
          · exfalso; exact hp2 (h ▸ hxC)
        have := card_le_card hsub; rw [card_singleton] at this; omega
    · exfalso
      by_cases hm2 : -2 * (d : ℤ) ∈ CZ
      · have hp2 : 2 * (d : ℤ) ∉ CZ := fun h ↦ (hAllBad (-2 * (d : ℤ)) hm2 (2 * (d : ℤ)) h (by omega)).2.2.2.1 (by omega)
        have hsub : ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) ∩ CZ ⊆ {-2 * (d : ℤ)} := by
          intro x hx; simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          rcases hx with ⟨h | h | h | h, hxC⟩
          · exact h
          · exfalso; exact hm1 (h ▸ hxC)
          · exfalso; exact hp1 (h ▸ hxC)
          · exfalso; exact hp2 (h ▸ hxC)
        have := card_le_card hsub; rw [card_singleton] at this; omega
      · have hsub : ({-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} : Finset ℤ) ∩ CZ ⊆ {2 * (d : ℤ)} := by
          intro x hx; simp only [mem_inter, mem_insert, mem_singleton] at hx ⊢
          rcases hx with ⟨h | h | h | h, hxC⟩
          · exfalso; exact hm2 (h ▸ hxC)
          · exfalso; exact hm1 (h ▸ hxC)
          · exfalso; exact hp1 (h ▸ hxC)
          · exact h
        have := card_le_card hsub; rw [card_singleton] at this; omega

private lemma not_isZAP_of_adj_and_hole {S : Finset ℤ} (hS : IsZAP S)
    {m w h : ℤ} (hm : m ∈ S) (hm1 : m + 1 ∈ S) (hw : w ∈ S) (hh : h ∉ S)
    (hlo : min m w ≤ h) (hhi : h ≤ max (m + 1) w) : False := by
  obtain ⟨a, d, hdpos, hSeq⟩ := hS
  rw [hSeq] at hm hm1 hw
  obtain ⟨km, hkm, hkm_eq⟩ := mem_image.mp hm
  obtain ⟨km1, hkm1, hkm1_eq⟩ := mem_image.mp hm1
  obtain ⟨kw, hkw, hkw_eq⟩ := mem_image.mp hw
  rw [mem_range] at hkm hkm1 hkw
  have hd_dvd_one : (d : ℤ) ∣ 1 := ⟨(km1 : ℤ) - (km : ℤ), by linarith⟩
  have hd1 : d = 1 := by
    have hle : (d : ℤ) ≤ 1 := Int.le_of_dvd (by omega) hd_dvd_one
    omega
  subst hd1
  simp only [Nat.cast_one, mul_one] at hkm_eq hkm1_eq hkw_eq
  have ha_le : a ≤ h := by omega
  have hh_lt : h < a + (S.card : ℤ) := by omega
  apply hh
  rw [hSeq]
  refine mem_image.mpr ⟨(h - a).toNat, mem_range.mpr (by omega), ?_⟩
  have hcast : ((h - a).toNat : ℤ) = h - a := Int.toNat_of_nonneg (by omega)
  simp only [Nat.cast_one, mul_one, hcast]
  ring

private def box4Z (d : ℕ) : Finset ℤ :=
  (Finset.Icc (-4 : ℤ) 4).image (fun x ↦ x * (d : ℤ))

private lemma isZAP_unscale_of_dvd {T : Finset ℤ} {d : ℕ} (hd : 0 < d)
    (hAP : IsZAP T) (hdvd : ∀ y ∈ T, (d : ℤ) ∣ y) :
    IsZAP (T.image (fun y ↦ y / (d : ℤ))) := by
  obtain ⟨a, δ, hδ, hTeq⟩ := hAP
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hinj : Set.InjOn (fun y : ℤ ↦ y / (d : ℤ)) (T : Set ℤ) := by
    intro y₁ hy₁ y₂ hy₂ heq
    obtain ⟨q₁, rfl⟩ := hdvd y₁ hy₁
    obtain ⟨q₂, rfl⟩ := hdvd y₂ hy₂
    rw [Int.mul_ediv_cancel_left _ (by omega), Int.mul_ediv_cancel_left _ (by omega)] at heq
    rw [heq]
  have hcard : (T.image (fun y ↦ y / (d : ℤ))).card = T.card := card_image_of_injOn hinj
  by_cases h0 : T.card = 0
  · refine ⟨0, 1, zero_lt_one, ?_⟩
    rw [hcard, h0]; have hTe : T = ∅ := card_eq_zero.mp h0; simp [hTe]
  · by_cases h1 : T.card = 1
    · obtain ⟨y₀, rfl⟩ := card_eq_one.mp h1
      refine ⟨y₀ / (d : ℤ), 1, zero_lt_one, ?_⟩; simp
    · have h0in : a ∈ T := by rw [hTeq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
      have h1in : a + (δ : ℤ) ∈ T := by rw [hTeq]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
      obtain ⟨qa, hqa⟩ := hdvd a h0in
      obtain ⟨qb, hqb⟩ := hdvd (a + (δ : ℤ)) h1in
      have hδ_eq : (δ : ℤ) = (d : ℤ) * (qb - qa) := by linarith
      have hqb_gt : 0 < qb - qa := by nlinarith
      let δ' : ℕ := (qb - qa).toNat
      have hδ'_pos : 0 < δ' := by omega
      have hδ'_cast : (δ' : ℤ) = qb - qa := Int.toNat_of_nonneg (by omega)
      refine ⟨qa, δ', hδ'_pos, ?_⟩
      rw [hcard]
      ext z
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨y, hyT, rfl⟩
        rw [hTeq] at hyT; obtain ⟨k, hk, rfl⟩ := mem_image.mp hyT; rw [mem_range] at hk
        refine ⟨k, hk, ?_⟩
        have hval : a + (k : ℤ) * (δ : ℤ) = (d : ℤ) * (qa + (k : ℤ) * (δ' : ℤ)) := by
          rw [hqa, hδ_eq, hδ'_cast]; ring
        rw [hval, Int.mul_ediv_cancel_left _ (by omega)]
      · rintro ⟨k, hk, rfl⟩
        refine ⟨a + (k : ℤ) * (δ : ℤ), ?_, ?_⟩
        · rw [hTeq]; exact mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩
        · have hval : a + (k : ℤ) * (δ : ℤ) = (d : ℤ) * (qa + (k : ℤ) * (δ' : ℤ)) := by
            rw [hqa, hδ_eq, hδ'_cast]; ring
          rw [hval, Int.mul_ediv_cancel_left _ (by omega)]

private lemma no_box4_of_allBad {CZ QZ I : Finset ℤ} {d : ℕ} (hd : 0 < d)
    (h0_not_QZ : (0 : ℤ) ∉ QZ) (hQZ_eq : QZ = I \ CZ)
    (hAllBad : ∀ u ∈ CZ, ∀ v ∈ CZ, u ≠ v → IsBadPair u v)
    (hsub : box4Z d ⊆ insert 0 I)
    (hAP : IsZAP (box4Z d ∩ QZ)) : False := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hdvd : ∀ y ∈ box4Z d ∩ QZ, (d : ℤ) ∣ y := by
    intro y hy; obtain ⟨x, _, rfl⟩ := mem_image.mp (mem_inter.mp hy).1; exact ⟨x, by ring⟩
  let R : Finset ℤ := (box4Z d ∩ QZ).image (fun y ↦ y / (d : ℤ))
  have hR_AP : IsZAP R := isZAP_unscale_of_dvd hd hAP hdvd
  have hR_sub : R ⊆ (Finset.Icc (-4 : ℤ) 4).erase 0 := by
    intro z hz; obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨x, hxIcc, rfl⟩ := mem_image.mp (mem_inter.mp hy).1
    rw [Int.mul_ediv_cancel _ (by omega)]
    refine mem_erase.mpr ⟨?_, hxIcc⟩
    intro hx0; subst hx0; exact h0_not_QZ (by simpa using (mem_inter.mp hy).2)
  have h0_not_R : (0 : ℤ) ∉ R := fun h ↦ (mem_erase.mp (hR_sub h)).1 rfl
  have hR_le4 : R.card ≤ 4 := card_inter_Icc4_le_four (subset_trans hR_sub (erase_subset _ _)) hR_AP h0_not_R
  let B0 : Finset ℤ := (Finset.Icc (-4 : ℤ) 4).erase 0
  let C0 : Finset ℤ := B0 \ R
  have hB0_card : B0.card = 8 := by decide
  have hC0_add : C0.card + R.card = 8 := by rw [card_sdiff_add_card_eq_card hR_sub, hB0_card]
  have hC0_to_CZ : ∀ x ∈ C0, x * (d : ℤ) ∈ CZ := by
    intro x hx; obtain ⟨hxB0, hxnotR⟩ := mem_sdiff.mp hx
    have hx0 : x ≠ 0 := (mem_erase.mp hxB0).1
    have hxIcc : x ∈ Finset.Icc (-4 : ℤ) 4 := (mem_erase.mp hxB0).2
    have hxd_box : x * (d : ℤ) ∈ box4Z d := mem_image.mpr ⟨x, hxIcc, rfl⟩
    have hxd_I : x * (d : ℤ) ∈ I := (mem_insert.mp (hsub hxd_box)).resolve_left (by nlinarith)
    have hxd_notQ : x * (d : ℤ) ∉ QZ := by
      intro hq; apply hxnotR
      have : (x * (d : ℤ)) / (d : ℤ) ∈ R := mem_image.mpr ⟨x * (d : ℤ), mem_inter.mpr ⟨hxd_box, hq⟩, rfl⟩
      rwa [Int.mul_ediv_cancel _ (by omega)] at this
    by_contra hnotC
    exact hxd_notQ (hQZ_eq ▸ mem_sdiff.mpr ⟨hxd_I, hnotC⟩)
  have hC0_bad : ∀ u ∈ C0, ∀ v ∈ C0, u ≠ v → IsBadPair u v := by
    intro u hu v hv huv
    have hbd := hAllBad (u * (d : ℤ)) (hC0_to_CZ u hu) (v * (d : ℤ)) (hC0_to_CZ v hv) (by nlinarith)
    rcases hbd with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by intro h; apply h1; nlinarith, by intro h; apply h2; nlinarith, huv,
           by intro h; apply h4; nlinarith, by intro h; apply h5; nlinarith, by intro h; apply h6; nlinarith⟩
  have hinj_abs : Set.InjOn Int.natAbs (C0 : Set ℤ) := by
    intro u hu v hv heq; rw [mem_coe] at hu hv
    by_contra huv
    have hneg : v = -u := by omega
    exact (hC0_bad u hu v hv huv).2.2.2.1 hneg
  have himg_sub : C0.image Int.natAbs ⊆ Finset.Icc 1 4 := by
    intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    have hxB := (mem_sdiff.mp hx).1; have hx0 := (mem_erase.mp hxB).1; have hxI := mem_Icc.mp (mem_erase.mp hxB).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hC0_le4 : C0.card ≤ 4 := by
    rw [← card_image_of_injOn hinj_abs]
    exact le_trans (card_le_card himg_sub) (by decide)
  have hR_eq4 : R.card = 4 := by omega
  obtain ⟨P1, hP1, _, _, _, hnb1, _⟩ := Icc4_card_four_has_two_good_pairs hR_sub hR_AP hR_eq4
  obtain ⟨u, v, huv, hP1eq⟩ := card_eq_two.mp (mem_powersetCard.mp hP1).2
  have huC0 : u ∈ C0 := (mem_powersetCard.mp hP1).1 (hP1eq ▸ by simp)
  have hvC0 : v ∈ C0 := (mem_powersetCard.mp hP1).1 (hP1eq ▸ by simp)
  exact hnb1 u v hP1eq (hC0_bad u huC0 v hvC0 huv)

private lemma no_icc6_of_allBad {CZ QZ I : Finset ℤ}
    (h0_not_QZ : (0 : ℤ) ∉ QZ) (hQZ_eq : QZ = I \ CZ)
    (hAllBad : ∀ u ∈ CZ, ∀ v ∈ CZ, u ≠ v → IsBadPair u v)
    (hsub : Finset.Icc (-6 : ℤ) 6 ⊆ insert 0 I)
    (hAP : IsZAP (Finset.Icc (-6 : ℤ) 6 ∩ QZ)) : False := by
  let R : Finset ℤ := Finset.Icc (-6 : ℤ) 6 ∩ QZ
  have hR_sub : R ⊆ (Finset.Icc (-6 : ℤ) 6).erase 0 := by
    intro x hx; exact mem_erase.mpr ⟨fun h ↦ h0_not_QZ (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
  have hR_le6 : R.card ≤ 6 := card_inter_Icc6_le_six inter_subset_left hAP (fun h ↦ h0_not_QZ (mem_inter.mp h).2)
  let B0 : Finset ℤ := (Finset.Icc (-6 : ℤ) 6).erase 0
  let C0 : Finset ℤ := B0 \ R
  have hB0_card : B0.card = 12 := by decide
  have hC0_add : C0.card + R.card = 12 := by rw [card_sdiff_add_card_eq_card hR_sub, hB0_card]
  have hC0_sub : C0 ⊆ CZ := by
    intro x hx; obtain ⟨hxB0, hxnotR⟩ := mem_sdiff.mp hx
    have hxI : x ∈ I := (mem_insert.mp (hsub (mem_of_mem_erase hxB0))).resolve_left (ne_of_mem_erase hxB0)
    by_contra hnotC
    exact hxnotR (mem_inter.mpr ⟨mem_of_mem_erase hxB0, hQZ_eq ▸ mem_sdiff.mpr ⟨hxI, hnotC⟩⟩)
  have hinj_abs : Set.InjOn Int.natAbs (C0 : Set ℤ) := by
    intro u hu v hv heq; rw [mem_coe] at hu hv
    by_contra huv
    exact (hAllBad u (hC0_sub hu) v (hC0_sub hv) huv).2.2.2.1 (by omega)
  have himg_sub : C0.image Int.natAbs ⊆ Finset.Icc 1 6 := by
    intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
    have hxB := (mem_sdiff.mp hx).1; have hx0 := ne_of_mem_erase hxB; have hxI := mem_Icc.mp (mem_of_mem_erase hxB)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hC0_le6 : C0.card ≤ 6 := by
    rw [← card_image_of_injOn hinj_abs]
    exact le_trans (card_le_card himg_sub) (by decide)
  have hR_eq6 : R.card = 6 := by omega
  change IsZAP R at hAP
  obtain ⟨a, δ, hδ, hReq⟩ := hAP
  have h0in : a ∈ R := by rw [hReq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
  have h5in : a + 5 * (δ : ℤ) ∈ R := by rw [hReq]; exact mem_image.mpr ⟨5, mem_range.mpr (by omega), by ring⟩
  have ha_lo := (mem_Icc.mp (mem_of_mem_erase (hR_sub h0in))).1
  have h5_hi := (mem_Icc.mp (mem_of_mem_erase (hR_sub h5in))).2
  have h0not : (0 : ℤ) ∉ R := fun h ↦ (mem_erase.mp (hR_sub h)).1 rfl
  have hδ12 : δ = 1 ∨ δ = 2 := by omega
  rcases hδ12 with rfl | rfl
  · have ha_cases : a = -6 ∨ a = 1 := by
      by_contra h; push Not at h
      apply h0not; rw [hReq]; refine mem_image.mpr ⟨(-a).toNat, mem_range.mpr (by omega), ?_⟩
      have : ((-a).toNat : ℤ) = -a := Int.toNat_of_nonneg (by omega)
      rw [this]; ring
    rcases ha_cases with rfl | rfl
    · have h1C : (1 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        fun h ↦ by rw [hReq] at h; obtain ⟨k, hk, hke⟩ := mem_image.mp h; rw [mem_range] at hk; omega⟩
      have h2C : (2 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        fun h ↦ by rw [hReq] at h; obtain ⟨k, hk, hke⟩ := mem_image.mp h; rw [mem_range] at hk; omega⟩
      exact (hAllBad 1 (hC0_sub h1C) 2 (hC0_sub h2C) (by omega)).2.2.2.2.1 (by omega)
    · have hm2C : (-2 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        fun h ↦ by rw [hReq] at h; obtain ⟨k, hk, hke⟩ := mem_image.mp h; rw [mem_range] at hk; omega⟩
      have hm1C : (-1 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        fun h ↦ by rw [hReq] at h; obtain ⟨k, hk, hke⟩ := mem_image.mp h; rw [mem_range] at hk; omega⟩
      exact (hAllBad (-2) (hC0_sub hm2C) (-1) (hC0_sub hm1C) (by omega)).2.2.2.2.2 (by omega)
  · have ha_eq : a = -5 := by
      by_contra h
      have hc : a = -6 ∨ a = -4 := by omega
      rcases hc with rfl | rfl
      · exact h0not (by rw [hReq]; exact mem_image.mpr ⟨3, mem_range.mpr (by omega), by ring⟩)
      · exact h0not (by rw [hReq]; exact mem_image.mpr ⟨2, mem_range.mpr (by omega), by ring⟩)
    have hm2C : (-2 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      fun h ↦ by rw [hReq] at h; obtain ⟨k, hk, hke⟩ := mem_image.mp h; rw [mem_range] at hk; omega⟩
    have hp2C : (2 : ℤ) ∈ C0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      fun h ↦ by rw [hReq] at h; obtain ⟨k, hk, hke⟩ := mem_image.mp h; rw [mem_range] at hk; omega⟩
    exact (hAllBad (-2) (hC0_sub hm2C) 2 (hC0_sub hp2C) (by omega)).2.2.2.1 (by omega)

end ThresholdLe24Helpers

set_option maxHeartbeats 6400000 in
/-- **Teorem L10.1 (`N <= 24, c >= 5` Keskin Ust Sinir Teoremi — `|G| <= C(N, 2) - 3`)**:
`N <= 24` ve `|([1, N].erase z) \ Q| >= 5` iken `G.card <= N.choose 2 - 3`. -/
theorem card_le_choose_two_sub_three_of_avoider_card_ge_five_le_twentyfour
    (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hN24 : N ≤ 24)
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hC5 : 5 ≤ ((Finset.Icc 1 N).erase z \ Q).card)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 - 3 := by
  classical
  by_cases hGempty : G = ∅
  · rw [hGempty, card_empty]; exact Nat.zero_le _
  obtain ⟨S₀, hS₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGempty
  have hz_mem_Icc : z ∈ Finset.Icc 1 N := (mem_powerset.mp (hG.1 hS₀)) (hz S₀ hS₀)
  have hQne : Q.Nonempty := by
    obtain ⟨l, hlpos, a, d, hcard, _⟩ := hmeet S₀ hS₀
    have hne : (S₀ ∩ Q).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, coe_empty] at hcard; simp at hcard
      rw [← hcard] at hlpos; exact lt_irrefl 0 hlpos
    obtain ⟨x, hx⟩ := hne; exact ⟨x, (mem_inter.mp hx).2⟩
  have hN2 : 2 ≤ N := by
    obtain ⟨q₀, hq₀⟩ := hQne
    have hq_Icc := mem_Icc.mp (hQ hq₀); have hz_Icc := mem_Icc.mp hz_mem_Icc
    have hne : q₀ ≠ z := fun h ↦ hzQ (h ▸ hq₀); omega
  let Ω : Finset ℕ := Finset.Icc 1 N
  let I : Finset ℤ := shiftZ z (Ω.erase z)
  let QZ : Finset ℤ := shiftZ z Q
  let CZ : Finset ℤ := I \ QZ
  let GZ : Finset (Finset ℤ) := G.image (shiftZ z)
  have hGZ_card : GZ.card = G.card := card_image_of_injective G (shiftZ_inj z)
  have hI_card : I.card = N - 1 := by
    rw [shiftZ_card, card_erase_of_mem hz_mem_Icc, Nat.card_Icc]; omega
  have hQZ_sub_I : QZ ⊆ I := by
    intro w hw; obtain ⟨x, hxQ, rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨x, mem_erase.mpr ⟨fun h ↦ hzQ (h ▸ hxQ), hQ hxQ⟩, rfl⟩
  have h0_not_I : (0 : ℤ) ∉ I := by
    intro h0; obtain ⟨x, hx, hxeq⟩ := mem_image.mp h0; have := (mem_erase.mp hx).1; omega
  have h0_not_QZ : (0 : ℤ) ∉ QZ := fun h ↦ h0_not_I (hQZ_sub_I h)
  have h0_not_CZ : (0 : ℤ) ∉ CZ := fun h ↦ h0_not_I (sdiff_subset h)
  have hqc : QZ.card + CZ.card = N - 1 := by
    have hsd : CZ.card + QZ.card = I.card := card_sdiff_add_card_eq_card hQZ_sub_I; omega
  have hI_bounds : ∀ w ∈ I, 1 - (z : ℤ) ≤ w ∧ w ≤ (N : ℤ) - (z : ℤ) := by
    intro w hw; obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    have := mem_Icc.mp (mem_erase.mp hx).2; omega
  have hI_conv : ∀ u ∈ I, ∀ v ∈ I, ∀ w : ℤ, u ≤ w → w ≤ v → w ≠ 0 → w ∈ I := by
    intro u hu v hv w huw hwv hw0
    have hu' := hI_bounds u hu; have hv' := hI_bounds v hv
    let k : ℕ := (w + (z : ℤ)).toNat
    refine mem_image.mpr ⟨k, mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega⟩
  have hQZ_eq_sdiff : QZ = I \ CZ := by
    ext x; simp only [CZ, mem_sdiff]; constructor
    · intro hx; exact ⟨hQZ_sub_I hx, fun h ↦ h.2 hx⟩
    · rintro ⟨hxI, hnot⟩; by_contra hq; exact hnot ⟨hxI, hq⟩
  have hGZ_sub : ∀ A ∈ GZ, A ⊆ insert 0 I ∧ (0 : ℤ) ∈ A := by
    intro A hA; obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA
    refine ⟨?_, mem_image.mpr ⟨z, hz S hSG, by omega⟩⟩
    intro w hw; obtain ⟨x, hxS, rfl⟩ := mem_image.mp hw
    by_cases hxz : x = z
    · subst hxz; exact mem_insert.mpr (Or.inl (by omega))
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨x, mem_erase.mpr ⟨hxz, (mem_powerset.mp (hG.1 hSG)) hxS⟩, rfl⟩))
  have hGZ_inter : ∀ A ∈ GZ, ∀ B ∈ GZ, A ≠ B → IsZAP (A ∩ B) := by
    intro A hA B hB hne
    obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA; obtain ⟨T, hTG, rfl⟩ := mem_image.mp hB
    rw [← shiftZ_inter]; exact isZAP_shiftZ_of_isAPOfLength (hG.2 hSG hTG (fun h ↦ hne (h ▸ rfl)))
  have hGZ_meet : ∀ A ∈ GZ, IsZAP (A ∩ QZ) ∧ (A ∩ QZ).Nonempty := by
    intro A hA; obtain ⟨S, hSG, rfl⟩ := mem_image.mp hA; rw [← shiftZ_inter]
    have hm := hmeet S hSG
    refine ⟨isZAP_shiftZ_of_isAPOfLength hm, ?_⟩
    obtain ⟨l, hlpos, _, _, hcard, _⟩ := hm
    have hne : (S ∩ Q).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      rw [hempty, coe_empty] at hcard; simp at hcard; rw [← hcard] at hlpos; exact lt_irrefl 0 hlpos
    obtain ⟨x, hx⟩ := hne; exact ⟨(x : ℤ) - (z : ℤ), mem_image.mpr ⟨x, hx, rfl⟩⟩
  let X := GZ.filter (fun A ↦ A.card ≤ 2)
  let Y := GZ.filter (fun A ↦ A.card = 3)
  let Z := GZ.filter (fun A ↦ 4 ≤ A.card)
  have hGZ_split : GZ.card = X.card + Y.card + Z.card := by
    have hXY : Disjoint X Y := by rw [disjoint_left]; intro A h1 h2; simp only [X, Y, mem_filter] at h1 h2; omega
    have hXYZ : Disjoint (X ∪ Y) Z := by rw [disjoint_left]; intro A h1 h2; simp only [X, Y, Z, mem_union, mem_filter] at h1 h2; omega
    have hunion : GZ = (X ∪ Y) ∪ Z := by
      ext A; simp only [X, Y, Z, mem_union, mem_filter]; constructor
      · intro hA; by_cases h2 : A.card ≤ 2; · left; left; exact ⟨hA, h2⟩
        · by_cases h3 : A.card = 3; · left; right; exact ⟨hA, h3⟩
          · right; exact ⟨hA, by omega⟩
      · rintro ((⟨hA, _⟩ | ⟨hA, _⟩) | ⟨hA, _⟩) <;> exact hA
    rw [hunion, card_union_of_disjoint hXYZ, card_union_of_disjoint hXY]
  let K : Finset (Finset ℤ) := (I.powersetCard 2).filter (fun P ↦
    ∃ u v : ℤ, P = {u, v} ∧ IsBadPair u v ∧ ∃ A ∈ Z, P ⊆ A)
  let K_C := K.filter (fun P ↦ P ⊆ CZ)
  let K_Q := K.filter (fun P ↦ ¬ P ⊆ CZ)
  have hK_split : K_C.card + K_Q.card = K.card := card_filter_add_card_filter_not _
  have hKC_sub : K_C ⊆ CZ.powersetCard 2 := by
    intro P hP; simp only [K_C, K, mem_filter, mem_powersetCard] at hP ⊢; exact ⟨hP.2, hP.1.1.2⟩
  have hKC_le : K_C.card ≤ CZ.card.choose 2 := by
    calc K_C.card ≤ (CZ.powersetCard 2).card := card_le_card hKC_sub
      _ = CZ.card.choose 2 := card_powersetCard 2 CZ
  have hStep1 : X.card ≤ QZ.card := by
    have hX_map : ∀ A ∈ X, ∃ u ∈ QZ, A = {0, u} := by
      intro A hA; have hAGZ := (mem_filter.mp hA).1; have hle2 := (mem_filter.mp hA).2
      have h0A := (hGZ_sub A hAGZ).2; obtain ⟨u, hu⟩ := (hGZ_meet A hAGZ).2
      have huA := (mem_inter.mp hu).1; have huQ := (mem_inter.mp hu).2
      have hu0 : u ≠ 0 := fun h ↦ h0_not_QZ (h ▸ huQ)
      have hsub : ({0, u} : Finset ℤ) ⊆ A := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact h0A; exact huA
      have hcard2 : ({0, u} : Finset ℤ).card = 2 := by rw [card_insert_of_notMem (by simp [hu0.symm]), card_singleton]
      exact ⟨u, huQ, (eq_of_subset_of_card_le hsub (by omega)).symm⟩
    have hsub : X ⊆ QZ.image (fun u ↦ ({0, u} : Finset ℤ)) := by
      intro A hA; obtain ⟨u, huQ, rfl⟩ := hX_map A hA; exact mem_image.mpr ⟨u, huQ, rfl⟩
    exact le_trans (card_le_card hsub) card_image_le
  have hStep2 : Y.card + K_Q.card + CZ.card.choose 2 ≤ (N - 1).choose 2 := by
    let YP : Finset (Finset ℤ) := Y.image (fun A ↦ A.erase 0)
    have hYP_card : YP.card = Y.card := by
      apply card_image_of_injOn; intro A hA B hB hAB
      have h0A := (hGZ_sub A (mem_filter.mp hA).1).2; have h0B := (hGZ_sub B (mem_filter.mp hB).1).2
      calc A = insert 0 (A.erase 0) := (insert_erase h0A).symm
        _ = insert 0 (B.erase 0) := by dsimp at hAB; rw [hAB]
        _ = B := insert_erase h0B
    have hYP_sub : YP ⊆ I.powersetCard 2 := by
      intro P hP; obtain ⟨A, hAY, rfl⟩ := mem_image.mp hP
      have hAGZ := (mem_filter.mp hAY).1; have hc3 := (mem_filter.mp hAY).2
      have hsubI := (hGZ_sub A hAGZ).1; have h0A := (hGZ_sub A hAGZ).2
      rw [mem_powersetCard]; refine ⟨?_, by rw [card_erase_of_mem h0A, hc3]⟩
      intro x hx; rcases mem_insert.mp (hsubI (mem_of_mem_erase hx)) with rfl | hxI
      · exact (ne_of_mem_erase hx rfl).elim
      · exact hxI
    have hYP_disj_CZ : Disjoint YP (CZ.powersetCard 2) := by
      rw [disjoint_left]; intro P hPY hPC; obtain ⟨A, hAY, rfl⟩ := mem_image.mp hPY
      obtain ⟨u, hu⟩ := (hGZ_meet A (mem_filter.mp hAY).1).2
      have hu0 : u ≠ 0 := fun h ↦ h0_not_QZ (h ▸ (mem_inter.mp hu).2)
      exact (mem_sdiff.mp ((mem_powersetCard.mp hPC).1 (mem_erase.mpr ⟨hu0, (mem_inter.mp hu).1⟩))).2 (mem_inter.mp hu).2
    have hYP_disj_KQ : Disjoint YP K_Q := by
      rw [disjoint_left]; intro P hPY hPK; obtain ⟨A, hAY, rfl⟩ := mem_image.mp hPY
      have hAGZ := (mem_filter.mp hAY).1; have h0A := (hGZ_sub A hAGZ).2
      simp only [K_Q, K, mem_filter] at hPK
      obtain ⟨u, v, hPuv, hbad, B, hBZ, hPB⟩ := hPK.1.2
      have hBGZ := (mem_filter.mp hBZ).1; have hB4 := (mem_filter.mp hBZ).2; have h0B := (hGZ_sub B hBGZ).2
      have hAB_ne : A ≠ B := by intro h; subst h; have := (mem_filter.mp hAY).2; omega
      have hA_sub_B : A ⊆ B := by
        intro x hx; by_cases hx0 : x = 0; · subst hx0; exact h0B
        · exact hPB (mem_erase.mpr ⟨hx0, hx⟩)
      have hAP_A : IsZAP A := by rw [← inter_eq_left.mpr hA_sub_B]; exact hGZ_inter A hAGZ B hBGZ hAB_ne
      have hA_eq : A = {0, u, v} := by calc A = insert 0 (A.erase 0) := (insert_erase h0A).symm
        _ = insert 0 {u, v} := by rw [hPuv]
        _ = {0, u, v} := rfl
      rw [hA_eq] at hAP_A; exact not_isZAP_triple_of_isBadPair hbad hAP_A
    have hKQ_disj_CZ : Disjoint K_Q (CZ.powersetCard 2) := by
      rw [disjoint_left]; intro P hPK hPC; exact (mem_filter.mp hPK).2 (mem_powersetCard.mp hPC).1
    have hsub_all : (YP ∪ K_Q) ∪ CZ.powersetCard 2 ⊆ I.powersetCard 2 := by
      refine union_subset (union_subset hYP_sub ?_) ?_
      · intro P hP; exact (mem_filter.mp (mem_filter.mp hP).1).1
      · intro P hP; rw [mem_powersetCard] at hP ⊢; exact ⟨subset_trans hP.1 sdiff_subset, hP.2⟩
    calc Y.card + K_Q.card + CZ.card.choose 2
        = YP.card + K_Q.card + (CZ.powersetCard 2).card := by rw [hYP_card, card_powersetCard]
      _ = ((YP ∪ K_Q) ∪ CZ.powersetCard 2).card := by
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hYP_disj_CZ, hKQ_disj_CZ⟩),
            card_union_of_disjoint hYP_disj_KQ]
      _ ≤ (I.powersetCard 2).card := card_le_card hsub_all
      _ = (N - 1).choose 2 := by rw [card_powersetCard, hI_card]
  let Z_AP := Z.filter IsZAP
  let Z_cr := Z.filter (fun A ↦ ¬ IsZAP A)
  have hZ_split : Z_AP.card + Z_cr.card = Z.card := card_filter_add_card_filter_not _
  have hcr_priv : ∀ A ∈ Z_cr, ∃ P ∈ K, P ⊆ A ∧ ∀ B ∈ Z, B ≠ A → ¬ P ⊆ B := by
    intro A hA; have hAZ := (mem_filter.mp hA).1; have hnotAP := (mem_filter.mp hA).2
    have hAGZ := (mem_filter.mp hAZ).1; have hA4 := (mem_filter.mp hAZ).2; have h0A := (hGZ_sub A hAGZ).2
    have hex : ∃ u ∈ A, ∃ v ∈ A, IsBadPair u v ∧ ¬ ∃ δ, SpannedAt A u v δ := by
      by_contra hall; push Not at hall; exact hnotAP (isZAP_of_all_badPair_spanned h0A hA4 hall)
    obtain ⟨u, huA, v, hvA, hbad, hnspan⟩ := hex
    have hsubI := (hGZ_sub A hAGZ).1
    have huI : u ∈ I := (mem_insert.mp (hsubI huA)).resolve_left hbad.1
    have hvI : v ∈ I := (mem_insert.mp (hsubI hvA)).resolve_left hbad.2.1
    refine ⟨{u, v}, ?_, ?_, ?_⟩
    · simp only [K, mem_filter, mem_powersetCard]
      refine ⟨⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huI; exact hvI,
        by rw [card_insert_of_notMem (by simp [hbad.2.2.1]), card_singleton]⟩,
        u, v, rfl, hbad, A, hAZ, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huA; exact hvA⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact huA; exact hvA
    · intro B hBZ hBA hPB; have hBGZ := (mem_filter.mp hBZ).1
      exact hnspan (spannedAt_of_inter_isZAP h0A (hGZ_sub B hBGZ).2 (hGZ_inter A hAGZ B hBGZ hBA.symm)
        huA (hPB (by simp)) hvA (hPB (by simp)))
  let K_AP : Finset (Finset ℤ) := K.filter (fun P ↦ ∃ A ∈ Z_AP, P ⊆ A)
  let K_only_cr : Finset (Finset ℤ) := K.filter (fun P ↦ ¬ ∃ A ∈ Z_AP, P ⊆ A)
  have hK_ap_split : K_AP.card + K_only_cr.card = K.card := card_filter_add_card_filter_not _
  choose fP hfP using hcr_priv
  let g : Finset ℤ → Finset ℤ := fun A ↦ if h : A ∈ Z_cr then fP A h else ∅
  have hg_mem : ∀ A ∈ Z_cr, g A ∈ K_only_cr := by
    intro A hA; dsimp only [g]; rw [dif_pos hA]; obtain ⟨hPK, _, hpriv⟩ := hfP A hA
    refine mem_filter.mpr ⟨hPK, ?_⟩; rintro ⟨B, hBAP, hPB⟩
    exact hpriv B (mem_filter.mp hBAP).1 (fun h ↦ (mem_filter.mp hA).2 (h ▸ (mem_filter.mp hBAP).2)) hPB
  have hg_inj : Set.InjOn g (Z_cr : Set (Finset ℤ)) := by
    intro A hA B hB heq; rw [mem_coe] at hA hB; dsimp only [g] at heq; rw [dif_pos hA, dif_pos hB] at heq
    by_contra hne; exact (hfP A hA).2.2 B (mem_filter.mp hB).1 (Ne.symm hne) (heq ▸ (hfP B hB).2.1)
  have hZcr_le : Z_cr.card ≤ K_only_cr.card := by
    calc Z_cr.card = (Z_cr.image g).card := (card_image_of_injOn hg_inj).symm
      _ ≤ K_only_cr.card := card_le_card (image_subset_iff.mpr hg_mem)
  have hZAP_param : ∀ A ∈ Z_AP, ∃ d ∈ Finset.Icc 1 N, ∃ l r : ℕ,
      3 ≤ l + r ∧ A = (Finset.range (l + r + 1)).image (fun (k : ℕ) ↦ (-(l : ℤ) + (k : ℤ)) * (d : ℤ)) := by
    intro A hA; have hAZ := (mem_filter.mp hA).1; have hAP := (mem_filter.mp hA).2
    have hAGZ := (mem_filter.mp hAZ).1; have hA4 := (mem_filter.mp hAZ).2; have h0A := (hGZ_sub A hAGZ).2
    obtain ⟨a, d, hdpos, hAeq⟩ := hAP
    obtain ⟨l, hl, hleq⟩ := mem_image.mp (hAeq ▸ h0A); rw [mem_range] at hl
    let r : ℕ := A.card - 1 - l; have hlr : l + r + 1 = A.card := by omega
    have hdN : d ≤ N := by
      have ha_mem : a ∈ A := by rw [hAeq]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
      have ha1_mem : a + (d : ℤ) ∈ A := by rw [hAeq]; exact mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
      have hbd : ∀ w ∈ A, 1 - (z : ℤ) ≤ w ∧ w ≤ (N : ℤ) - (z : ℤ) := by
        intro w hw; rcases mem_insert.mp ((hGZ_sub A hAGZ).1 hw) with rfl | hwI
        · have := mem_Icc.mp hz_mem_Icc; omega
        · exact hI_bounds w hwI
      have h1 := hbd a ha_mem; have h2 := hbd (a + (d : ℤ)) ha1_mem; omega
    refine ⟨d, mem_Icc.mpr ⟨hdpos, hdN⟩, l, r, by omega, ?_⟩
    rw [hlr]; conv_lhs => rw [hAeq]
    ext w; simp only [mem_image, mem_range]; constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, by linarith⟩
  let Z_d (d : ℕ) : Finset (Finset ℤ) := Z_AP.filter (fun A ↦
    ∃ l r : ℕ, 3 ≤ l + r ∧ A = (Finset.range (l + r + 1)).image (fun (k : ℕ) ↦ (-(l : ℤ) + (k : ℤ)) * (d : ℤ)))
  have hZAP_disj : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N, d₁ ≠ d₂ → Disjoint (Z_d d₁) (Z_d d₂) := by
    intro d₁ hd₁ d₂ hd₂ hne; rw [disjoint_left]; intro A h1 h2
    simp only [Z_d, mem_filter] at h1 h2
    obtain ⟨l₁, r₁, h3₁, heq₁⟩ := h1.2; obtain ⟨l₂, r₂, h3₂, heq₂⟩ := h2.2
    have hA4 := (mem_filter.mp (mem_filter.mp h1.1).1).2
    have hd1pos : 0 < d₁ := (mem_Icc.mp hd₁).1; have hd2pos : 0 < d₂ := (mem_Icc.mp hd₂).1
    have hc1 : A.card = l₁ + r₁ + 1 := by
      rw [heq₁, card_image_of_injective _ (fun x y h ↦ by
        have : ((x : ℤ) - (y : ℤ)) * (d₁ : ℤ) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0 <;> omega), card_range]
    have hc2 : A.card = l₂ + r₂ + 1 := by
      rw [heq₂, card_image_of_injective _ (fun x y h ↦ by
        have : ((x : ℤ) - (y : ℤ)) * (d₂ : ℤ) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0 <;> omega), card_range]
    have hrew1 : A = (Finset.range A.card).image (fun (k : ℕ) ↦ -(l₁ : ℤ) * (d₁ : ℤ) + (k : ℤ) * (d₁ : ℤ)) := by
      rw [hc1, heq₁]; ext w; simp only [mem_image, mem_range]; constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, by ring⟩
    have hrew2 : A = (Finset.range A.card).image (fun (k : ℕ) ↦ -(l₂ : ℤ) * (d₂ : ℤ) + (k : ℤ) * (d₂ : ℤ)) := by
      rw [hc2, heq₂]; ext w; simp only [mem_image, mem_range]; constructor <;> rintro ⟨k, hk, rfl⟩ <;> exact ⟨k, hk, by ring⟩
    exact hne (isZAP_step_unique (by omega) hd1pos hd2pos hrew1 hrew2).2
  have hZAP_card : Z_AP.card = (Finset.Icc 1 N).sum (fun d ↦ (Z_d d).card) := by
    have hunion : Z_AP = (Finset.Icc 1 N).biUnion Z_d := by
      ext A; simp only [mem_biUnion, Z_d, mem_filter]; constructor
      · intro hA; obtain ⟨d, hd, l, r, h3, heq⟩ := hZAP_param A hA; exact ⟨d, hd, hA, l, r, h3, heq⟩
      · rintro ⟨_, _, hA, _⟩; exact hA
    rw [hunion, card_biUnion (fun d₁ hd₁ d₂ hd₂ hne ↦ hZAP_disj d₁ hd₁ d₂ hd₂ hne)]
  let K_d (d : ℕ) : Finset (Finset ℤ) := K_AP.filter (fun P ↦
    ∃ u v : ℤ, P = {u, v} ∧ Nat.gcd u.natAbs v.natAbs = d)
  have hKd_disj : ∀ d₁ ∈ Finset.Icc 1 N, ∀ d₂ ∈ Finset.Icc 1 N, d₁ ≠ d₂ → Disjoint (K_d d₁) (K_d d₂) := by
    intro d₁ _ d₂ _ hne; rw [disjoint_left]; intro P h1 h2; simp only [K_d, mem_filter] at h1 h2
    obtain ⟨u₁, v₁, hP1, hg1⟩ := h1.2; obtain ⟨u₂, v₂, hP2, hg2⟩ := h2.2
    have heq : ({u₁, v₁} : Finset ℤ) = {u₂, v₂} := hP1.symm.trans hP2
    have hmem1 : u₁ ∈ ({u₂, v₂} : Finset ℤ) := by rw [← heq]; simp
    have hmem2 : v₁ ∈ ({u₂, v₂} : Finset ℤ) := by rw [← heq]; simp
    have hmem3 : u₂ ∈ ({u₁, v₁} : Finset ℤ) := by rw [heq]; simp
    have hmem4 : v₂ ∈ ({u₁, v₁} : Finset ℤ) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at hmem1 hmem2 hmem3 hmem4
    rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
    · rcases hmem4 with rfl | rfl <;> exact hne (hg1.symm.trans hg2)
    · exact hne (hg1.symm.trans hg2)
    · exact hne (hg1.symm.trans ((Nat.gcd_comm _ _).trans hg2))
    · rcases hmem3 with rfl | rfl <;> exact hne (hg1.symm.trans hg2)
  have hKAP_ge : (Finset.Icc 1 N).sum (fun d ↦ (K_d d).card) ≤ K_AP.card := by
    rw [← card_biUnion (fun d₁ hd₁ d₂ hd₂ hne ↦ hKd_disj d₁ hd₁ d₂ hd₂ hne)]
    exact card_le_card (biUnion_subset.mpr fun d _ ↦ filter_subset _ _)
  -- D_strict: (K_d d).card < (Z_d d).card sağlayan adımlar
  let D_strict : Finset ℕ := (Finset.Icc 1 N).filter (fun d ↦ (K_d d).card < (Z_d d).card)
  have hZd_sharp : ∀ d ∈ Finset.Icc 1 N,
      (Z_d d).card ≤ (K_d d).card + (if d ∈ D_strict then 1 else 0) ∧
      (d ∈ D_strict →
        (∃ A ∈ Z_d d, {-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} ⊆ A) ∧
        ((∀ A ∈ Z_d d, ∀ x ∈ A, -2 * (d : ℤ) ≤ x ∧ x ≤ 2 * (d : ℤ)) ∨
         (box4Z d ∈ Z_d d) ∨
         (d = 1 ∧ Finset.Icc (-6 : ℤ) 6 ∈ Z_d 1))) := by
    intro d hd
    have hdpos : 0 < d := (mem_Icc.mp hd).1
    have hlr_ex : ∀ A ∈ Z_d d, ∃ p : ℕ × ℕ, 3 ≤ p.1 + p.2 ∧
        A = (Finset.range (p.1 + p.2 + 1)).image (fun (k : ℕ) ↦ (-(p.1 : ℤ) + (k : ℤ)) * (d : ℤ)) := by
      intro A hA; obtain ⟨l, r, h3, heq⟩ := (mem_filter.mp hA).2; exact ⟨(l, r), h3, heq⟩
    choose fp hfp using hlr_ex
    let gS : Finset ℤ → ℕ × ℕ := fun A ↦ if h : A ∈ Z_d d then fp A h else (0, 0)
    let S_d : Finset (ℕ × ℕ) := (Z_d d).image gS
    have hgS_inj : Set.InjOn gS (Z_d d : Set (Finset ℤ)) := by
      intro A hA B hB heq; rw [mem_coe] at hA hB; dsimp only [gS] at heq; rw [dif_pos hA, dif_pos hB] at heq
      rw [(hfp A hA).2, (hfp B hB).2, heq]
    have hSd_card : S_d.card = (Z_d d).card := card_image_of_injOn hgS_inj
    have hSd3 : ∀ p ∈ S_d, 3 ≤ p.1 + p.2 := by
      intro p hp; obtain ⟨A, hA, rfl⟩ := mem_image.mp hp; dsimp only [gS]; rw [dif_pos hA]; exact (hfp A hA).1
    have hSd_bounds : ∀ p ∈ S_d, (p.1 : ℤ) * (d : ℤ) ≤ (z : ℤ) - 1 ∧ (p.2 : ℤ) * (d : ℤ) ≤ (N : ℤ) - (z : ℤ) := by
      intro p hp; obtain ⟨A, hAZd, rfl⟩ := mem_image.mp hp; dsimp only [gS]; rw [dif_pos hAZd]
      have hAeq := (hfp A hAZd).2; have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hAZd).1).1).1
      have hbd : ∀ w ∈ A, 1 - (z : ℤ) ≤ w ∧ w ≤ (N : ℤ) - (z : ℤ) := by
        intro w hw; rcases mem_insert.mp ((hGZ_sub A hAGZ).1 hw) with rfl | hwI
        · have := mem_Icc.mp hz_mem_Icc; omega
        · exact hI_bounds w hwI
      have hlo_mem : -((fp A hAZd).1 : ℤ) * (d : ℤ) ∈ A := by
        have hmem : -((fp A hAZd).1 : ℤ) * (d : ℤ) ∈ (Finset.range ((fp A hAZd).1 + (fp A hAZd).2 + 1)).image
            (fun (k : ℕ) ↦ (-((fp A hAZd).1 : ℤ) + (k : ℤ)) * (d : ℤ)) :=
          mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
        exact Eq.mp (congrArg (fun S ↦ -((fp A hAZd).1 : ℤ) * (d : ℤ) ∈ S) hAeq.symm) hmem
      have hhi_mem : ((fp A hAZd).2 : ℤ) * (d : ℤ) ∈ A := by
        have hmem : ((fp A hAZd).2 : ℤ) * (d : ℤ) ∈ (Finset.range ((fp A hAZd).1 + (fp A hAZd).2 + 1)).image
            (fun (k : ℕ) ↦ (-((fp A hAZd).1 : ℤ) + (k : ℤ)) * (d : ℤ)) :=
          mem_image.mpr ⟨(fp A hAZd).1 + (fp A hAZd).2, mem_range.mpr (by omega), by push_cast; ring⟩
        exact Eq.mp (congrArg (fun S ↦ ((fp A hAZd).2 : ℤ) * (d : ℤ) ∈ S) hAeq.symm) hmem
      have h1 := hbd _ hlo_mem
      have h2 := hbd _ hhi_mem
      exact ⟨by linarith, by linarith⟩
    have hSd23 : ∀ p ∈ S_d, p.1 ≤ 23 ∧ p.2 ≤ 23 := by
      intro p hp; have hb := hSd_bounds p hp
      have h1 : (p.1 : ℤ) ≤ (p.1 : ℤ) * (d : ℤ) := le_mul_of_one_le_right (by omega) (by omega)
      have h2 : (p.2 : ℤ) ≤ (p.2 : ℤ) * (d : ℤ) := le_mul_of_one_le_right (by omega) (by omega)
      have := mem_Icc.mp hz_mem_Icc; omega
    let P_d : Finset (ℤ × ℤ) := (K_d d).biUnion (fun P ↦
      (P ×ˢ P).filter (fun q ↦ q.1 < q.2) |>.image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ))))
    have hPd_le : P_d.card ≤ (K_d d).card := by
      have hcard_each : ∀ P ∈ K_d d,
          (((P ×ˢ P).filter (fun q ↦ q.1 < q.2)).image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ)))).card ≤ 1 := by
        intro P hP
        have hP2 : P.card = 2 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hP).1).1).1).2
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP2
        have hfilt_le : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)).card ≤ 1 := by
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)) = {(a, b)} := by
              ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor; · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hxy⟩ <;> omega
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hlt⟩
            rw [this, card_singleton]
          · have : (({a, b} ×ˢ {a, b} : Finset (ℤ × ℤ)).filter (fun q ↦ q.1 < q.2)) = {(b, a)} := by
              ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
              constructor; · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hxy⟩ <;> omega
              · rintro ⟨rfl, rfl⟩; exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hgt⟩
            rw [this, card_singleton]
        exact le_trans card_image_le hfilt_le
      calc P_d.card ≤ (K_d d).sum (fun P ↦
            (((P ×ˢ P).filter (fun q ↦ q.1 < q.2)).image (fun q ↦ (q.1 / (d : ℤ), q.2 / (d : ℤ)))).card) := card_biUnion_le
        _ ≤ (K_d d).sum (fun _ ↦ 1) := sum_le_sum hcard_each
        _ = (K_d d).card := by simp
    have hcov : ∀ p ∈ S_d, ∀ u v : ℤ, IsPrimBad u v → -(p.1 : ℤ) ≤ u → v ≤ (p.2 : ℤ) → (u, v) ∈ P_d := by
      intro p hp u v ⟨huv_lt, hbad_uv, hcop_uv⟩ hlo hhi
      obtain ⟨A, hAZd, rfl⟩ := mem_image.mp hp; dsimp only [gS] at hlo hhi; rw [dif_pos hAZd] at hlo hhi
      have hAeq := (hfp A hAZd).2; have hAZAP := (mem_filter.mp hAZd).1
      have hAZ := (mem_filter.mp hAZAP).1; have hAGZ := (mem_filter.mp hAZ).1
      have hud_mem : u * (d : ℤ) ∈ A := by
        rw [hAeq]; refine mem_image.mpr ⟨(u + ((fp A hAZd).1 : ℤ)).toNat, mem_range.mpr (by omega), ?_⟩
        have : ((u + ((fp A hAZd).1 : ℤ)).toNat : ℤ) = u + ((fp A hAZd).1 : ℤ) := Int.toNat_of_nonneg (by omega)
        rw [this]; ring
      have hvd_mem : v * (d : ℤ) ∈ A := by
        rw [hAeq]; refine mem_image.mpr ⟨(v + ((fp A hAZd).1 : ℤ)).toNat, mem_range.mpr (by omega), ?_⟩
        have : ((v + ((fp A hAZd).1 : ℤ)).toNat : ℤ) = v + ((fp A hAZd).1 : ℤ) := Int.toNat_of_nonneg (by omega)
        rw [this]; ring
      have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hdpos
      have hbad_d := isBadPair_mul_pos hdpos hbad_uv
      have hsubI := (hGZ_sub A hAGZ).1
      have hudI : u * (d : ℤ) ∈ I := (mem_insert.mp (hsubI hud_mem)).resolve_left hbad_d.1
      have hvdI : v * (d : ℤ) ∈ I := (mem_insert.mp (hsubI hvd_mem)).resolve_left hbad_d.2.1
      have hPKd : ({u * (d : ℤ), v * (d : ℤ)} : Finset ℤ) ∈ K_d d := by
        simp only [K_d, K_AP, K, mem_filter, mem_powersetCard]
        refine ⟨⟨⟨⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hudI; exact hvdI,
          by rw [card_insert_of_notMem (by simp [hbad_d.2.2.1]), card_singleton]⟩,
          u * d, v * d, rfl, hbad_d, A, hAZ,
          by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hud_mem; exact hvd_mem⟩,
          A, hAZAP, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hud_mem; exact hvd_mem⟩,
          u * d, v * d, rfl, ?_⟩
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right, hcop_uv.gcd_eq_one, one_mul]
      refine mem_biUnion.mpr ⟨{u * (d : ℤ), v * (d : ℤ)}, hPKd, ?_⟩
      refine mem_image.mpr ⟨(u * d, v * d), mem_filter.mpr ⟨mem_product.mpr ⟨by simp, by simp⟩, mul_lt_mul_of_pos_right huv_lt hdZ⟩, ?_⟩
      simp [Int.mul_ediv_cancel _ (by omega : (d : ℤ) ≠ 0)]
    have hsharp := card_interval_family_sharp_le_23 S_d P_d hSd3 hSd23 hcov
    constructor
    · by_cases hmem : d ∈ D_strict
      · rw [if_pos hmem]; omega
      · rw [if_neg hmem, add_zero]
        have : ¬ (K_d d).card < (Z_d d).card := fun h ↦ hmem (mem_filter.mpr ⟨hd, h⟩)
        omega
    · intro hmem
      have hlt : P_d.card < S_d.card := by have := (mem_filter.mp hmem).2; omega
      have hwide : ∃ A ∈ Z_d d, {-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)} ⊆ A := by
        by_contra hnotw
        have h1 : ∀ p ∈ S_d, p.1 ≤ 1 ∨ p.2 ≤ 1 := by
          intro p hp; by_contra h2; push Not at h2
          obtain ⟨A, hAZd, rfl⟩ := mem_image.mp hp; dsimp only [gS] at h2; rw [dif_pos hAZd] at h2
          have hAeq := (hfp A hAZd).2
          apply hnotw; refine ⟨A, hAZd, ?_⟩
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [hAeq]
          rcases hx with rfl | rfl | rfl | rfl
          · refine mem_image.mpr ⟨(fp A hAZd).1 - 2, mem_range.mpr (by omega), ?_⟩; push_cast [show 2 ≤ (fp A hAZd).1 by omega]; ring
          · refine mem_image.mpr ⟨(fp A hAZd).1 - 1, mem_range.mpr (by omega), ?_⟩; push_cast [show 1 ≤ (fp A hAZd).1 by omega]; ring
          · refine mem_image.mpr ⟨(fp A hAZd).1 + 1, mem_range.mpr (by omega), ?_⟩; push_cast; ring
          · refine mem_image.mpr ⟨(fp A hAZd).1 + 2, mem_range.mpr (by omega), ?_⟩; push_cast; ring
        have := card_interval_family_onesided S_d P_d hSd3 h1 hcov; omega
      refine ⟨hwide, ?_⟩
      rcases hsharp.2 hlt with ⟨hL2, hR2⟩ | ⟨hL4, hR4, h44⟩ | ⟨hL6, hR6, h66⟩
      · left; intro A hAZd x hx
        have hpS : gS A ∈ S_d := mem_image.mpr ⟨A, hAZd, rfl⟩
        have hp1 : (fp A hAZd).1 ≤ 2 := by
          have := Finset.le_sup (f := Prod.fst) hpS; dsimp only [gS] at this; rw [dif_pos hAZd] at this; omega
        have hp2 : (fp A hAZd).2 ≤ 2 := by
          have := Finset.le_sup (f := Prod.snd) hpS; dsimp only [gS] at this; rw [dif_pos hAZd] at this; omega
        rw [(hfp A hAZd).2] at hx; obtain ⟨k, hk, rfl⟩ := mem_image.mp hx; rw [mem_range] at hk
        constructor <;> nlinarith
      · right; left
        obtain ⟨A, hAZd, hA44⟩ := mem_image.mp h44
        dsimp only [gS] at hA44; rw [dif_pos hAZd] at hA44
        have hAeq : A = box4Z d := by
          rw [(hfp A hAZd).2, hA44]; ext x; simp only [box4Z, mem_image, mem_range, mem_Icc]; constructor
          · rintro ⟨k, hk, rfl⟩; exact ⟨-(4 : ℤ) + (k : ℤ), ⟨by omega, by omega⟩, rfl⟩
          · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; refine ⟨(j + 4).toNat, by omega, ?_⟩
            have hcast : ((j + 4).toNat : ℤ) = j + 4 := Int.toNat_of_nonneg (by omega)
            rw [hcast]; ring
        exact hAeq ▸ hAZd
      · right; right
        have hb6 := hSd_bounds (6, 6) h66
        have hd1 : d = 1 := by omega
        subst hd1
        obtain ⟨A, hAZd, hA66⟩ := mem_image.mp h66
        dsimp only [gS] at hA66; rw [dif_pos hAZd] at hA66
        have hAeq : A = Finset.Icc (-6 : ℤ) 6 := by
          rw [(hfp A hAZd).2, hA66]; ext x; simp only [mem_image, mem_range, mem_Icc]; constructor
          · rintro ⟨k, hk, rfl⟩; omega
          · rintro ⟨h1, h2⟩; exact ⟨(x + 6).toNat, by omega, by omega⟩
        exact ⟨rfl, hAeq ▸ hAZd⟩
  have hZAP_le : Z_AP.card ≤ K_AP.card + D_strict.card := by
    have hsum := sum_le_sum (fun d hd ↦ (hZd_sharp d hd).1)
    rw [← hZAP_card, sum_add_distrib, sum_boole] at hsum
    have hfilt : (Finset.Icc 1 N).filter (fun d ↦ d ∈ D_strict) = D_strict := by
      ext d; simp only [mem_filter, D_strict]; tauto
    rw [hfilt, Nat.cast_id] at hsum; omega
  have hN_choose : N.choose 2 = (N - 1).choose 2 + (N - 1) := by
    have hN1 : (N - 1) + 1 = N := by omega
    conv_lhs => rw [← hN1, Nat.choose_succ_succ', Nat.choose_one_right]
    simp only [Nat.reduceAdd]; omega
  suffices hStep4_24 : D_strict.card + K_C.card + Z_cr.card + 3 ≤ CZ.card + CZ.card.choose 2 + K_only_cr.card by omega
  have hCZ_ge5 : 5 ≤ CZ.card := by
    have hCZ_eq : CZ = shiftZ z (Ω.erase z \ Q) := by
      ext x; simp only [CZ, I, QZ, shiftZ, mem_sdiff, mem_image]; constructor
      · rintro ⟨⟨a, ha, rfl⟩, hnot⟩; exact ⟨a, ⟨ha, fun haQ ↦ hnot ⟨a, haQ, rfl⟩⟩, rfl⟩
      · rintro ⟨a, ⟨ha, haQ⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, fun ⟨b, hbQ, hba⟩ ↦ haQ ((by omega : b = a) ▸ hbQ)⟩
    rw [hCZ_eq, shiftZ_card]; exact hC5
  -- Her d in D_strict icin 1 <= d <= 5 ve |W_d cap CZ| >= 2
  let W (d : ℕ) : Finset ℤ := {-2 * (d : ℤ), -(d : ℤ), (d : ℤ), 2 * (d : ℤ)}
  have hD_sub_15 : D_strict ⊆ {1, 2, 3, 4, 5} := by
    intro d hd
    have hdIcc := (mem_filter.mp hd).1
    have hdpos : 0 < d := (mem_Icc.mp hdIcc).1
    obtain ⟨A, hAZd, hWdA⟩ := ((hZd_sharp d hdIcc).2 hd).1
    have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hAZd).1).1).1
    have hm2I : -2 * (d : ℤ) ∈ I := (mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA (by simp)))).resolve_left (by omega)
    have hp2I : 2 * (d : ℤ) ∈ I := (mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA (by simp)))).resolve_left (by omega)
    have h1 := hI_bounds _ hm2I; have h2 := hI_bounds _ hp2I
    simp only [mem_insert, mem_singleton]; omega
  have hWd_ge2_all : ∀ d ∈ D_strict, 2 ≤ (W d ∩ CZ).card := by
    intro d hd
    have hdIcc := (mem_filter.mp hd).1; have hdpos : 0 < d := (mem_Icc.mp hdIcc).1
    obtain ⟨A, hAZd, hWdA⟩ := ((hZd_sharp d hdIcc).2 hd).1
    have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hAZd).1).1).1
    obtain ⟨l, r, _, hAeq⟩ := (mem_filter.mp hAZd).2
    have hAdvd : ∀ x ∈ A, (d : ℤ) ∣ x := by
      intro x hx; rw [hAeq] at hx; obtain ⟨k, _, rfl⟩ := mem_image.mp hx; exact ⟨-(l : ℤ) + (k : ℤ), by ring⟩
    have hWd_card : (W d).card = 4 := by
      dsimp only [W]
      rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_singleton]
    have hR_le2 : ((A ∩ QZ) ∩ W d).card ≤ 2 :=
      card_inter_Wd_le_two hdpos (hGZ_meet A hAGZ).1 (fun h ↦ h0_not_QZ (mem_inter.mp h).2)
        (fun x hx ↦ hAdvd x (mem_inter.mp hx).1)
    have hWd_sub_I : W d ⊆ I := by
      intro x hx; rcases mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA hx)) with h0 | hi
      · simp only [W, mem_insert, mem_singleton] at hx; omega
      · exact hi
    have hWd_split : (W d ∩ QZ).card + (W d ∩ CZ).card = (W d).card := by
      have hdisj : Disjoint (W d ∩ QZ) (W d ∩ CZ) := by
        rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      have hunion : (W d ∩ QZ) ∪ (W d ∩ CZ) = W d := by
        ext x; simp only [CZ, mem_union, mem_inter, mem_sdiff]; constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; by_cases hq : x ∈ QZ; · left; exact ⟨hx, hq⟩
          · right; exact ⟨hx, hWd_sub_I hx, hq⟩
      rw [← card_union_of_disjoint hdisj, hunion]
    have hWdQZ_eq : W d ∩ QZ = (A ∩ QZ) ∩ W d := by
      ext x; simp only [mem_inter]; constructor
      · rintro ⟨hxW, hxQ⟩; exact ⟨⟨hWdA hxW, hxQ⟩, hxW⟩
      · rintro ⟨⟨_, hxQ⟩, hxW⟩; exact ⟨hxW, hxQ⟩
    rw [hWdQZ_eq, hWd_card] at hWd_split; omega
  -- Ayrik pencereler T1345 = D_strict \ {2} ⊆ {1, 3, 4, 5}: 2 * T1345.card <= CZ.card
  let T1345 : Finset ℕ := D_strict.erase 2
  have hT_mem : ∀ d ∈ T1345, d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
    intro d hd; have hne2 := (mem_erase.mp hd).1; have hd5 := hD_sub_15 (mem_erase.mp hd).2
    simp only [mem_insert, mem_singleton] at hd5; omega
  have hT_disj : ∀ d₁ ∈ T1345, ∀ d₂ ∈ T1345, d₁ ≠ d₂ → Disjoint (W d₁ ∩ CZ) (W d₂ ∩ CZ) := by
    intro d₁ hd₁ d₂ hd₂ hne; rw [disjoint_left]; intro x hx1 hx2
    have h1 := (mem_inter.mp hx1).1; have h2 := (mem_inter.mp hx2).1
    rcases hT_mem d₁ hd₁ with rfl | rfl | rfl | rfl <;>
      rcases hT_mem d₂ hd₂ with rfl | rfl | rfl | rfl <;>
      (try exact hne rfl) <;>
      (simp only [W, mem_insert, mem_singleton] at h1 h2; omega)
  have h2T_le_CZ : 2 * T1345.card ≤ CZ.card := by
    have hsub : T1345.biUnion (fun d ↦ W d ∩ CZ) ⊆ CZ := biUnion_subset.mpr fun _ _ ↦ inter_subset_right
    have hle := card_le_card hsub
    rw [card_biUnion (fun d₁ hd₁ d₂ hd₂ hne ↦ hT_disj d₁ hd₁ d₂ hd₂ hne)] at hle
    have hsum : T1345.sum (fun _ ↦ 2) ≤ T1345.sum (fun d ↦ (W d ∩ CZ).card) :=
      sum_le_sum (fun d hd ↦ hWd_ge2_all d (mem_of_mem_erase hd))
    simp only [sum_const, smul_eq_mul] at hsum; omega
  have hD_le_T1 : D_strict.card ≤ T1345.card + 1 := by
    have hsub : D_strict ⊆ insert 2 T1345 := fun d hd ↦ by
      by_cases h2 : d = 2; · subst h2; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨h2, hd⟩)
    exact le_trans (card_le_card hsub) (card_insert_le _ _)
  -- Eger K_C.card < CZ.card.choose 2 veya D_strict.card + 3 <= CZ.card ise dogrudan biter!
  by_cases hKC_lt : K_C.card < CZ.card.choose 2
  · omega
  by_cases hgap3 : D_strict.card + 3 ≤ CZ.card
  · omega
  have hgap2 : D_strict.card + 2 = CZ.card := by omega
  have h2D : 2 ∈ D_strict := by
    by_contra h2not
    have heq : T1345 = D_strict := erase_eq_of_notMem h2not
    rw [heq] at h2T_le_CZ; omega
  have hKC_eq : K_C = CZ.powersetCard 2 := eq_of_subset_of_card_le hKC_sub (by rw [card_powersetCard]; omega)
  have hAllBad : ∀ u ∈ CZ, ∀ v ∈ CZ, u ≠ v → IsBadPair u v := by
    intro u hu v hv huv
    have hmem : ({u, v} : Finset ℤ) ∈ K_C := by
      rw [hKC_eq, mem_powersetCard]
      exact ⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hu; exact hv,
        by rw [card_insert_of_notMem (by simp [huv]), card_singleton]⟩
    obtain ⟨u', v', hPuv, hbad, _, _, _⟩ := (mem_filter.mp (mem_filter.mp hmem).1).2
    have hu' : u ∈ ({u', v'} : Finset ℤ) := by rw [← hPuv]; simp
    have hv' : v ∈ ({u', v'} : Finset ℤ) := by rw [← hPuv]; simp
    simp only [mem_insert, mem_singleton] at hu' hv'
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact (huv rfl).elim
    · exact hbad
    · exact isBadPair_symm hbad
    · exact (huv rfl).elim
  have hpair_in_KC : ∀ u ∈ CZ, ∀ v ∈ CZ, u ≠ v → ({u, v} : Finset ℤ) ∈ K_C := by
    intro u hu v hv huv; rw [hKC_eq, mem_powersetCard]
    exact ⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hu; exact hv,
      by rw [card_insert_of_notMem (by simp [huv]), card_singleton]⟩
  -- hAllBad altinda box4Z d ve Icc (-6) 6 elenir => hD_bound2
  have hD_bound2 : ∀ d ∈ D_strict, ∀ A ∈ Z_d d, ∀ x ∈ A, -2 * (d : ℤ) ≤ x ∧ x ≤ 2 * (d : ℤ) := by
    intro d hd
    have hdIcc := (mem_filter.mp hd).1
    have hdpos : 0 < d := (mem_Icc.mp hdIcc).1
    rcases ((hZd_sharp d hdIcc).2 hd).2 with h2 | h4in | ⟨rfl, h6in⟩
    · exact h2
    · have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp h4in).1).1).1
      exact (no_box4_of_allBad hdpos h0_not_QZ hQZ_eq_sdiff hAllBad (hGZ_sub _ hAGZ).1 (hGZ_meet _ hAGZ).1).elim
    · have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp h6in).1).1).1
      exact (no_icc6_of_allBad h0_not_QZ hQZ_eq_sdiff hAllBad (hGZ_sub _ hAGZ).1 (hGZ_meet _ hAGZ).1).elim
  have h_not_KAP : ∀ x y : ℤ,
      (∀ d : ℕ, 0 < d → (d : ℤ) ∣ x → (d : ℤ) ∣ y →
        (d ∈ D_strict ∧ (x < -2 * (d : ℤ) ∨ 2 * (d : ℤ) < x ∨ y < -2 * (d : ℤ) ∨ 2 * (d : ℤ) < y)) ∨
        (∀ B ∈ Z_d d, x ∈ B → y ∈ B → False)) →
      ({x, y} : Finset ℤ) ∉ K_AP := by
    intro x y hcond hmem
    obtain ⟨B, hBAP, hPB⟩ := (mem_filter.mp hmem).2
    obtain ⟨d, hdIcc, l, r, h3, hBeq⟩ := hZAP_param B hBAP
    have hBZd : B ∈ Z_d d := mem_filter.mpr ⟨hBAP, l, r, h3, hBeq⟩
    have hdpos : 0 < d := (mem_Icc.mp hdIcc).1
    have hxB : x ∈ B := hPB (by simp); have hyB : y ∈ B := hPB (by simp)
    have hdx : (d : ℤ) ∣ x := by
      rw [hBeq] at hxB; obtain ⟨k, _, rfl⟩ := mem_image.mp hxB; exact ⟨-(l : ℤ) + (k : ℤ), by ring⟩
    have hdy : (d : ℤ) ∣ y := by
      rw [hBeq] at hyB; obtain ⟨k, _, rfl⟩ := mem_image.mp hyB; exact ⟨-(l : ℤ) + (k : ℤ), by ring⟩
    rcases hcond d hdpos hdx hdy with ⟨hdS, hout⟩ | hnoB
    · have hx2 := hD_bound2 d hdS B hBZd x hxB
      have hy2 := hD_bound2 d hdS B hBZd y hyB
      omega
    · exact hnoB B hBZd hxB hyB
  -- Yardımcı 2: P0 = {u, v} ∈ K_C \ K_AP ve her q ∈ QZ için {q, u} veya {q, v} ∈ K_only_cr ise Z_cr.card < K_only_cr.card
  have h_zcr_lt_of_pair : ∀ u v : ℤ, ({u, v} : Finset ℤ) ∈ K_C → ({u, v} : Finset ℤ) ∉ K_AP →
      (∀ q ∈ QZ,
        (IsBadPair q u ∧ ({q, u} : Finset ℤ) ∉ K_AP) ∨
        (IsBadPair q v ∧ ({q, v} : Finset ℤ) ∉ K_AP)) →
      Z_cr.card < K_only_cr.card := by
    intro u v hP0_KC hP0_not_KAP hq_cond
    let P0 : Finset ℤ := {u, v}
    have hP0_K : P0 ∈ K := (mem_filter.mp hP0_KC).1
    have hP0_only_cr : P0 ∈ K_only_cr := mem_filter.mpr ⟨hP0_K, fun h ↦ hP0_not_KAP (mem_filter.mpr ⟨hP0_K, h⟩)⟩
    obtain ⟨_, _, _, _, A, hAZ, hP0A⟩ := (mem_filter.mp hP0_K).2
    have hAGZ := (mem_filter.mp hAZ).1
    have hA_cr : A ∈ Z_cr := mem_filter.mpr ⟨hAZ, fun hAAP ↦ hP0_not_KAP (mem_filter.mpr ⟨hP0_K, A, mem_filter.mpr ⟨hAZ, hAAP⟩, hP0A⟩)⟩
    obtain ⟨q, hqAQ⟩ := (hGZ_meet A hAGZ).2
    have hqA := (mem_inter.mp hqAQ).1; have hqQ := (mem_inter.mp hqAQ).2; have hqI := hQZ_sub_I hqQ
    have huC : u ∈ CZ := (mem_filter.mp hP0_KC).2 (by simp)
    have hvC : v ∈ CZ := (mem_filter.mp hP0_KC).2 (by simp)
    have hex_P1 : ∃ P1 ∈ K_only_cr, P1 ⊆ A ∧ P1 ≠ P0 := by
      rcases hq_cond q hqQ with ⟨hbad, hnotKAP⟩ | ⟨hbad, hnotKAP⟩
      · have hPK : ({q, u} : Finset ℤ) ∈ K := by
          simp only [K, mem_filter, mem_powersetCard]
          refine ⟨⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hqI; exact sdiff_subset huC,
            by rw [card_insert_of_notMem (by simp [hbad.2.2.1]), card_singleton]⟩,
            q, u, rfl, hbad, A, hAZ, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hqA; exact hP0A (by simp [P0])⟩
        refine ⟨{q, u}, mem_filter.mpr ⟨hPK, fun h ↦ hnotKAP (mem_filter.mpr ⟨hPK, h⟩)⟩,
          by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hqA; exact hP0A (by simp [P0]), ?_⟩
        intro heq; have hqP0 : q ∈ P0 := by rw [← heq]; simp
        have hqC : q ∈ CZ := (mem_filter.mp hP0_KC).2 hqP0
        exact (mem_sdiff.mp hqC).2 hqQ
      · have hPK : ({q, v} : Finset ℤ) ∈ K := by
          simp only [K, mem_filter, mem_powersetCard]
          refine ⟨⟨by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hqI; exact sdiff_subset hvC,
            by rw [card_insert_of_notMem (by simp [hbad.2.2.1]), card_singleton]⟩,
            q, v, rfl, hbad, A, hAZ, by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hqA; exact hP0A (by simp [P0])⟩
        refine ⟨{q, v}, mem_filter.mpr ⟨hPK, fun h ↦ hnotKAP (mem_filter.mpr ⟨hPK, h⟩)⟩,
          by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hqA; exact hP0A (by simp [P0]), ?_⟩
        intro heq; have hqP0 : q ∈ P0 := by rw [← heq]; simp
        have hqC : q ∈ CZ := (mem_filter.mp hP0_KC).2 hqP0
        exact (mem_sdiff.mp hqC).2 hqQ
    obtain ⟨P1, hP1_only_cr, hP1A, hP1_ne_P0⟩ := hex_P1
    have hnot_other : ∀ P : Finset ℤ, P ⊆ A → P ≠ g A → P ∉ Z_cr.image g := by
      intro P hPA hPne hmem; obtain ⟨B, hBcr, hBg⟩ := mem_image.mp hmem
      have hBA : B ≠ A := fun h ↦ hPne (h ▸ hBg.symm)
      dsimp only [g] at hBg; rw [dif_pos hBcr] at hBg
      exact (hfP B hBcr).2.2 A hAZ hBA.symm (hBg ▸ hPA)
    have hstrict : (Z_cr.image g) ⊂ K_only_cr := by
      rw [Finset.ssubset_iff_of_subset]
      · by_cases h0eq : P0 = g A
        · exact ⟨P1, hP1_only_cr, hnot_other P1 hP1A (fun h ↦ hP1_ne_P0 (h.trans h0eq.symm))⟩
        · exact ⟨P0, hP0_only_cr, hnot_other P0 hP0A h0eq⟩
      · exact image_subset_iff.mpr hg_mem
    rw [← card_image_of_injOn hg_inj]; exact card_lt_card hstrict
  -- Durum A: 1 ∈ D_strict (ve 2 ∈ D_strict zaten biliniyor!) => h_one_case dogrudan kapatir!
  by_cases h1D : 1 ∈ D_strict
  · have hW1 := Wd_bad_pair_of_all_bad (d := 1) (by omega) hAllBad (by simpa [W] using hWd_ge2_all 1 h1D)
    norm_num at hW1
    have h_one_case : ∀ s w : ℤ, (s = 1 ∨ s = -1) → s ∈ CZ → -2 * s ∈ CZ → w ∈ CZ →
        3 ≤ w.natAbs → (2 ∈ D_strict ∨ ¬ ((2 : ℤ) ∣ w)) → (2 ∈ D_strict → w ≠ 4 * s ∧ w ≠ -4 * s) →
        Z_cr.card < K_only_cr.card := by
      intro s w hs hsC hm2sC hwC hw3 h2or hwne4
      have hsw_ne : s ≠ w := by omega
      have hP0_not : ({s, w} : Finset ℤ) ∉ K_AP := by
        apply h_not_KAP s w; intro d hd hds hdw
        have hd1 : d = 1 := by
          rcases hs with rfl | rfl
          · have := Int.le_of_dvd (by omega) hds; omega
          · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hds); omega
        subst hd1; left; exact ⟨h1D, by omega⟩
      refine h_zcr_lt_of_pair s w (hpair_in_KC s hsC w hwC hsw_ne) hP0_not fun q hqQ ↦ ?_
      have hq0 : q ≠ 0 := fun h ↦ h0_not_QZ (h ▸ hqQ)
      have hq_not_C : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2
      by_cases hq_small : q = -s ∨ q = 2 * s
      · right
        have hbad_qw : IsBadPair q w := by
          rcases hq_small with rfl | rfl
          · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · have hw_ne4s : w ≠ 4 * s := by
              by_cases h2D' : 2 ∈ D_strict
              · exact (hwne4 h2D').1
              · intro heq; have h2dvd : (2 : ℤ) ∣ w := ⟨2 * s, by omega⟩
                exact (h2or.resolve_left h2D') h2dvd
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        refine ⟨hbad_qw, ?_⟩
        apply h_not_KAP q w; intro d hd hdq hdw
        rcases hq_small with rfl | rfl
        · have hd1 : d = 1 := by
            rcases hs with rfl | rfl
            · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hdq); omega
            · have := Int.le_of_dvd (by omega) hdq; omega
          subst hd1; left; exact ⟨h1D, by omega⟩
        · have hd12 : d = 1 ∨ d = 2 := by
            rcases hs with rfl | rfl
            · have := Int.le_of_dvd (by omega) hdq; omega
            · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hdq); omega
          rcases hd12 with rfl | rfl
          · left; exact ⟨h1D, by omega⟩
          · by_cases h2D' : 2 ∈ D_strict
            · left; refine ⟨h2D', ?_⟩
              have h4 := hwne4 h2D'
              obtain ⟨k, hk⟩ := hdw; rcases hs with rfl | rfl <;> omega
            · exfalso; exact (h2or.resolve_left h2D') hdw
      · left
        have hq_ge3 : 3 ≤ q.natAbs := by
          by_contra hlt
          have hcases : q = s ∨ q = -s ∨ q = 2 * s ∨ q = -2 * s := by rcases hs with rfl | rfl <;> omega
          rcases hcases with rfl | rfl | rfl | rfl
          · exact hq_not_C hsC
          · exact hq_small (Or.inl rfl)
          · exact hq_small (Or.inr rfl)
          · exact hq_not_C hm2sC
        refine ⟨⟨hq0, by omega, by omega, by omega, by omega, by omega⟩, ?_⟩
        apply h_not_KAP q s; intro d hd hdq hds
        have hd1 : d = 1 := by
          rcases hs with rfl | rfl
          · have := Int.le_of_dvd (by omega) hds; omega
          · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hds); omega
        subst hd1; left; exact ⟨h1D, by omega⟩
    have hW2 := Wd_bad_pair_of_all_bad (d := 2) (by omega) hAllBad (by simpa [W] using hWd_ge2_all 2 h2D)
    norm_num at hW2
    rcases hW1 with ⟨h1C, hm2C⟩ | ⟨hm1C, hp2C⟩
    · have h4C : (4 : ℤ) ∈ CZ := by
        rcases hW2 with ⟨h2C, _⟩ | ⟨_, h4C⟩
        · exfalso; exact (hAllBad 1 h1C 2 h2C (by omega)).2.2.2.2.1 (by omega)
        · exact h4C
      have hsub3 : ({1, -2, 4} : Finset ℤ) ⊆ CZ := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({1, -2, 4} : Finset ℤ).card = 3 := by decide
      have hrem : (CZ \ {1, -2, 4}).Nonempty := by
        rw [← card_pos]; have := card_sdiff_add_card_eq_card hsub3; omega
      obtain ⟨w, hw⟩ := hrem
      have hwC := (mem_sdiff.mp hw).1; have hw_not := (mem_sdiff.mp hw).2
      have hw3 : 3 ≤ w.natAbs := by
        rcases hAllBad 1 h1C w hwC (fun h ↦ hw_not (by simp [h])) with ⟨_, _, _, _, _, _⟩
        rcases hAllBad (-2) hm2C w hwC (fun h ↦ hw_not (by simp [h])) with ⟨_, _, _, _, _, _⟩
        omega
      have hwne4 : w ≠ 4 ∧ w ≠ -4 := by
        refine ⟨fun h ↦ hw_not (by simp [h]), fun h ↦ (hAllBad 4 h4C w hwC (by omega)).2.2.2.1 (by omega)⟩
      have := h_one_case 1 w (Or.inl rfl) h1C (by simpa using hm2C) hwC hw3 (Or.inl h2D) (fun _ ↦ by simpa using hwne4)
      omega
    · have hm4C : (-4 : ℤ) ∈ CZ := by
        rcases hW2 with ⟨_, hm4C⟩ | ⟨hm2C, _⟩
        · exact hm4C
        · exfalso; exact (hAllBad (-1) hm1C (-2) hm2C (by omega)).2.2.2.2.1 (by omega)
      have hsub3 : ({-1, 2, -4} : Finset ℤ) ⊆ CZ := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({-1, 2, -4} : Finset ℤ).card = 3 := by decide
      have hrem : (CZ \ {-1, 2, -4}).Nonempty := by
        rw [← card_pos]; have := card_sdiff_add_card_eq_card hsub3; omega
      obtain ⟨w, hw⟩ := hrem
      have hwC := (mem_sdiff.mp hw).1; have hw_not := (mem_sdiff.mp hw).2
      have hw3 : 3 ≤ w.natAbs := by
        rcases hAllBad (-1) hm1C w hwC (fun h ↦ hw_not (by simp [h])) with ⟨_, _, _, _, _, _⟩
        rcases hAllBad 2 hp2C w hwC (fun h ↦ hw_not (by simp [h])) with ⟨_, _, _, _, _, _⟩
        omega
      have hwne4 : w ≠ -4 ∧ w ≠ 4 := by
        refine ⟨fun h ↦ hw_not (by simp [h]), fun h ↦ (hAllBad (-4) hm4C w hwC (by omega)).2.2.2.1 (by omega)⟩
      have := h_one_case (-1) w (Or.inr rfl) hm1C (by simpa using hp2C) hwC hw3 (Or.inl h2D) (fun _ ↦ by simpa using hwne4)
      omega
  · -- Durum B: 1 ∉ D_strict => T1345 ⊆ {3, 4, 5}, 2 ∈ D_strict, 4 ∈ D_strict, CZ.card = 5, D_strict ∈ {{2,3,4}, {2,4,5}}
    have hT_sub345 : ∀ d ∈ T1345, d = 3 ∨ d = 4 ∨ d = 5 := by
      intro d hd; rcases hT_mem d hd with rfl | h3 | h4 | h5
      · exact (h1D (mem_of_mem_erase hd)).elim
      · exact Or.inl h3
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr h5)
    have h4D : 4 ∈ D_strict := by
      by_contra h4not
      have hsub35 : T1345 ⊆ {3, 5} := by
        intro d hd; simp only [mem_insert, mem_singleton]
        rcases hT_sub345 d hd with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (h4not (mem_of_mem_erase hd)).elim
        · exact Or.inr rfl
      have hT_le2 : T1345.card ≤ 2 := le_trans (card_le_card hsub35) (by decide)
      have hT_eq2 : T1345.card = 2 := by omega
      have hTeq : T1345 = {3, 5} := eq_of_subset_of_card_le hsub35 (by rw [hT_eq2]; decide)
      have h3D : 3 ∈ D_strict := mem_of_mem_erase (by rw [hTeq]; simp : 3 ∈ T1345)
      have h5D : 5 ∈ D_strict := mem_of_mem_erase (by rw [hTeq]; simp : 5 ∈ T1345)
      have hd23 : Disjoint (W 2 ∩ CZ) (W 3 ∩ CZ) := by
        rw [disjoint_left]; intro x h1 h2; have a1 := (mem_inter.mp h1).1; have a2 := (mem_inter.mp h2).1
        simp only [W, mem_insert, mem_singleton] at a1 a2; omega
      have hd25 : Disjoint (W 2 ∩ CZ) (W 5 ∩ CZ) := by
        rw [disjoint_left]; intro x h1 h2; have a1 := (mem_inter.mp h1).1; have a2 := (mem_inter.mp h2).1
        simp only [W, mem_insert, mem_singleton] at a1 a2; omega
      have hd35 : Disjoint (W 3 ∩ CZ) (W 5 ∩ CZ) := by
        rw [disjoint_left]; intro x h1 h2; have a1 := (mem_inter.mp h1).1; have a2 := (mem_inter.mp h2).1
        simp only [W, mem_insert, mem_singleton] at a1 a2; omega
      have hsub6 : ((W 2 ∩ CZ) ∪ (W 3 ∩ CZ)) ∪ (W 5 ∩ CZ) ⊆ CZ :=
        union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
      have hle6 := card_le_card hsub6
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd25, hd35⟩), card_union_of_disjoint hd23] at hle6
      have := hWd_ge2_all 2 h2D; have := hWd_ge2_all 3 h3D; have := hWd_ge2_all 5 h5D
      omega
    have hW2 := Wd_bad_pair_of_all_bad (d := 2) (by omega) hAllBad (by simpa [W] using hWd_ge2_all 2 h2D)
    have hW4 := Wd_bad_pair_of_all_bad (d := 4) (by omega) hAllBad (by simpa [W] using hWd_ge2_all 4 h4D)
    norm_num at hW2 hW4
    have h24_chain : ((2 : ℤ) ∈ CZ ∧ (-4 : ℤ) ∈ CZ ∧ (8 : ℤ) ∈ CZ) ∨
        ((-2 : ℤ) ∈ CZ ∧ (4 : ℤ) ∈ CZ ∧ (-8 : ℤ) ∈ CZ) := by
      rcases hW2 with ⟨hp2, hm4⟩ | ⟨hm2, hp4⟩
      · rcases hW4 with ⟨hp4, _⟩ | ⟨_, hp8⟩
        · exfalso; exact (hAllBad (-4) hm4 4 hp4 (by omega)).2.2.2.1 (by omega)
        · exact Or.inl ⟨hp2, hm4, hp8⟩
      · rcases hW4 with ⟨_, hm8⟩ | ⟨hm4, _⟩
        · exact Or.inr ⟨hm2, hp4, hm8⟩
        · exfalso; exact (hAllBad (-4) hm4 4 hp4 (by omega)).2.2.2.1 (by omega)
    -- 2, 3, 4, 5 hepsi birden D_strict'te olamaz (3 + 2 + 2 = 7 > 6 = CZ.card)
    have hnot_35_both : ¬ (3 ∈ D_strict ∧ 5 ∈ D_strict) := by
      rintro ⟨h3D, h5D⟩
      have hsub345 : T1345 ⊆ {3, 4, 5} := by
        intro d hd; simp only [mem_insert, mem_singleton]; exact hT_sub345 d hd
      have hT_le3 : T1345.card ≤ 3 := le_trans (card_le_card hsub345) (by decide)
      let U24 : Finset ℤ := (W 2 ∪ W 4) ∩ CZ
      have hU24_ge3 : 3 ≤ U24.card := by
        rcases h24_chain with ⟨hp2, hm4, hp8⟩ | ⟨hm2, hp4, hm8⟩
        · have hsub : ({2, -4, 8} : Finset ℤ) ⊆ U24 := by
            intro x hx; simp only [U24, W, mem_inter, mem_union, mem_insert, mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl <;> [exact ⟨by omega, hp2⟩; exact ⟨by omega, hm4⟩; exact ⟨by omega, hp8⟩]
          exact le_trans (by decide : 3 ≤ ({2, -4, 8} : Finset ℤ).card) (card_le_card hsub)
        · have hsub : ({-2, 4, -8} : Finset ℤ) ⊆ U24 := by
            intro x hx; simp only [U24, W, mem_inter, mem_union, mem_insert, mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl <;> [exact ⟨by omega, hm2⟩; exact ⟨by omega, hp4⟩; exact ⟨by omega, hm8⟩]
          exact le_trans (by decide : 3 ≤ ({-2, 4, -8} : Finset ℤ).card) (card_le_card hsub)
      have hdU3 : Disjoint U24 (W 3 ∩ CZ) := by
        rw [disjoint_left]; intro x h1 h2; have a1 := (mem_inter.mp h1).1; have a2 := (mem_inter.mp h2).1
        simp only [W, mem_union, mem_insert, mem_singleton] at a1 a2; omega
      have hdU5 : Disjoint U24 (W 5 ∩ CZ) := by
        rw [disjoint_left]; intro x h1 h2; have a1 := (mem_inter.mp h1).1; have a2 := (mem_inter.mp h2).1
        simp only [W, mem_union, mem_insert, mem_singleton] at a1 a2; omega
      have hd35 : Disjoint (W 3 ∩ CZ) (W 5 ∩ CZ) := by
        rw [disjoint_left]; intro x h1 h2; have a1 := (mem_inter.mp h1).1; have a2 := (mem_inter.mp h2).1
        simp only [W, mem_insert, mem_singleton] at a1 a2; omega
      have hsub7 : (U24 ∪ (W 3 ∩ CZ)) ∪ (W 5 ∩ CZ) ⊆ CZ :=
        union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
      have hle7 := card_le_card hsub7
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdU5, hd35⟩), card_union_of_disjoint hdU3] at hle7
      have := hWd_ge2_all 3 h3D; have := hWd_ge2_all 5 h5D
      omega
    have hCZ5 : CZ.card = 5 := by
      have hT_le2 : T1345.card ≤ 2 := by
        by_cases h3D : 3 ∈ D_strict
        · have h5not : 5 ∉ D_strict := fun h5D ↦ hnot_35_both ⟨h3D, h5D⟩
          have hsub : T1345 ⊆ {3, 4} := by
            intro d hd; simp only [mem_insert, mem_singleton]
            rcases hT_sub345 d hd with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (h5not (mem_of_mem_erase hd)).elim
          exact le_trans (card_le_card hsub) (by decide)
        · have hsub : T1345 ⊆ {4, 5} := by
            intro d hd; simp only [mem_insert, mem_singleton]
            rcases hT_sub345 d hd with rfl | rfl | rfl
            · exact (h3D (mem_of_mem_erase hd)).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          exact le_trans (card_le_card hsub) (by decide)
      omega
    have h3_or_5 : 3 ∈ D_strict ∨ 5 ∈ D_strict := by
      by_contra hneither; push Not at hneither
      have hsub4 : T1345 ⊆ {4} := by
        intro d hd; simp only [mem_singleton]
        rcases hT_sub345 d hd with rfl | rfl | rfl
        · exact (hneither.1 (mem_of_mem_erase hd)).elim
        · rfl
        · exact (hneither.2 (mem_of_mem_erase hd)).elim
      have : T1345.card ≤ 1 := le_trans (card_le_card hsub4) (by decide)
      omega
    have h_5elem_eq : ∀ a b c d e : ℤ, a ∈ CZ → b ∈ CZ → c ∈ CZ → d ∈ CZ → e ∈ CZ →
        a < b → b < c → c < d → d < e → CZ = {a, b, c, d, e} := by
      intro a b c d e ha hb hc hd he h1 h2 h3 h4
      symm; refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
          card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega), card_singleton]
        omega
    have hZ1_mem : ∀ {B : Finset ℤ}, B ∈ Z_d 1 → ∀ {x y w : ℤ}, x ∈ B → y ∈ B →
        min 0 (min x y) ≤ w → w ≤ max 0 (max x y) → w ∈ B := by
      intro B hBZ1 x y w hxB hyB hlo hhi
      have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hBZ1).1).1).1
      obtain ⟨l, r, _, hBeq⟩ := (mem_filter.mp hBZ1).2
      have h0B := (hGZ_sub B hAGZ).2
      rw [hBeq] at hxB hyB h0B ⊢
      obtain ⟨kx, hkx, hkx_eq⟩ := mem_image.mp hxB; obtain ⟨ky, hky, hky_eq⟩ := mem_image.mp hyB
      rw [mem_range] at hkx hky
      refine mem_image.mpr ⟨(w + (l : ℤ)).toNat, mem_range.mpr (by omega), by omega⟩
    have h_not_KAP_adj : ∀ (x y m w h : ℤ),
        m ∈ QZ → m + 1 ∈ QZ → w ∈ QZ → h ∉ QZ →
        min 0 (min x y) ≤ min m w → max (m + 1) w ≤ max 0 (max x y) →
        min m w ≤ h → h ≤ max (m + 1) w →
        (∀ d : ℕ, 2 ≤ d → (d : ℤ) ∣ x → (d : ℤ) ∣ y →
          d ∈ D_strict ∧ (x < -2 * (d : ℤ) ∨ 2 * (d : ℤ) < x ∨ y < -2 * (d : ℤ) ∨ 2 * (d : ℤ) < y)) →
        ({x, y} : Finset ℤ) ∉ K_AP := by
      intro x y m w h hmQ hm1Q hwQ hhQ hlo hhi hmlo hmhi hdiv
      apply h_not_KAP x y; intro d hd hdx hdy
      by_cases hd1 : d = 1
      · subst hd1; right
        intro B hBZ1 hxB hyB
        have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hBZ1).1).1).1
        exact not_isZAP_of_adj_and_hole (hGZ_meet B hAGZ).1
          (mem_inter.mpr ⟨hZ1_mem hBZ1 hxB hyB (by omega) (by omega), hmQ⟩)
          (mem_inter.mpr ⟨hZ1_mem hBZ1 hxB hyB (by omega) (by omega), hm1Q⟩)
          (mem_inter.mpr ⟨hZ1_mem hBZ1 hxB hyB (by omega) (by omega), hwQ⟩)
          (fun hh ↦ hhQ (mem_inter.mp hh).2) hmlo hmhi
      · left; exact hdiv d (by omega) hdx hdy
    -- Tek birlestirilmis oldurucu lemma: p in {3, 5}, a24 in {-4,-2,2,4} cap CZ, b2p in {-2p, 2p} cap CZ
    have h_kill_24p : ∀ (p : ℕ) (a24 b2p : ℤ)
        (m0 w0 h0 mnd wnd hnd mdn wdn hdn mdp wdp hdp : ℤ),
        (p = 3 ∨ p = 5) →
        (a24 = -4 ∨ a24 = -2 ∨ a24 = 2 ∨ a24 = 4) →
        (b2p = 2 * (p : ℤ) ∨ b2p = -2 * (p : ℤ)) →
        a24 ∈ CZ → b2p ∈ CZ →
        m0 ∈ QZ → m0 + 1 ∈ QZ → w0 ∈ QZ → h0 ∉ QZ →
        min 0 (min a24 b2p) ≤ min m0 w0 → max (m0 + 1) w0 ≤ max 0 (max a24 b2p) →
        min m0 w0 ≤ h0 → h0 ≤ max (m0 + 1) w0 →
        mnd ∈ QZ → mnd + 1 ∈ QZ → wnd ∈ QZ → hnd ∉ QZ →
        min 0 b2p ≤ min mnd wnd → max (mnd + 1) wnd ≤ max 0 b2p →
        min mnd wnd ≤ hnd → hnd ≤ max (mnd + 1) wnd →
        mdn ∈ QZ → mdn + 1 ∈ QZ → wdn ∈ QZ → hdn ∉ QZ →
        (∀ q ∈ QZ, (p : ℤ) ∣ q → q < 0 →
          min 0 (min q a24) ≤ min mdn wdn ∧ max (mdn + 1) wdn ≤ max 0 (max q a24)) →
        min mdn wdn ≤ hdn → hdn ≤ max (mdn + 1) wdn →
        mdp ∈ QZ → mdp + 1 ∈ QZ → wdp ∈ QZ → hdp ∉ QZ →
        (∀ q ∈ QZ, (p : ℤ) ∣ q → 0 < q →
          min 0 (min q a24) ≤ min mdp wdp ∧ max (mdp + 1) wdp ≤ max 0 (max q a24)) →
        min mdp wdp ≤ hdp → hdp ≤ max (mdp + 1) wdp →
        Z_cr.card < K_only_cr.card := by
      intro p a24 b2p m0 w0 h0 mnd wnd hnd mdn wdn hdn mdp wdp hdp
        hp_or ha24_or hb2p_or ha24C hb2pC
        hm0Q hm01Q hw0Q hh0Q h0lo h0hi h0mlo h0mhi
        hmndQ hmnd1Q hwndQ hhndQ hndlo hndhi hndmlo hndmhi
        hmdnQ hmdn1Q hwdnQ hhdnQ hdn_q hdnmlo hdn_mhi
        hmdpQ hmdp1Q hwdpQ hhdpQ hdp_q hdpmlo hdp_mhi
      have hne_ab : a24 ≠ b2p := by
        rcases hp_or with rfl | rfl <;> rcases ha24_or with rfl | rfl | rfl | rfl <;>
          rcases hb2p_or with rfl | rfl <;> omega
      have hP0_not : ({a24, b2p} : Finset ℤ) ∉ K_AP := by
        refine h_not_KAP_adj a24 b2p m0 w0 h0 hm0Q hm01Q hw0Q hh0Q h0lo h0hi h0mlo h0mhi ?_
        intro d hd2 hda hdb
        have hd24 : d = 2 := by
          have hle4 : (d : ℤ) ≤ 4 := by
            rcases ha24_or with rfl | rfl | rfl | rfl
            · exact le_trans (Int.le_of_dvd (by omega) (dvd_neg.mpr hda)) (by omega)
            · exact le_trans (Int.le_of_dvd (by omega) (dvd_neg.mpr hda)) (by omega)
            · exact le_trans (Int.le_of_dvd (by omega) hda) (by omega)
            · exact Int.le_of_dvd (by omega) hda
          have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
          rcases hcases with rfl | rfl | rfl
          · rfl
          · exfalso; obtain ⟨k, hk⟩ := hda; rcases ha24_or with rfl | rfl | rfl | rfl <;> omega
          · exfalso; obtain ⟨k, hk⟩ := hdb; rcases hp_or with rfl | rfl <;> rcases hb2p_or with rfl | rfl <;> omega
        subst hd24
        exact ⟨h2D, by rcases hp_or with rfl | rfl <;> rcases hb2p_or with rfl | rfl <;> omega⟩
      refine h_zcr_lt_of_pair a24 b2p (hpair_in_KC a24 ha24C b2p hb2pC hne_ab) hP0_not fun q hqQ ↦ ?_
      have hq0 : q ≠ 0 := fun h ↦ h0_not_QZ (h ▸ hqQ)
      by_cases hpq : (p : ℤ) ∣ q
      · left
        obtain ⟨k, hqk⟩ := hpq
        have hk0 : k ≠ 0 := fun h ↦ hq0 (by rw [hqk, h]; ring)
        have hbad_qa : IsBadPair q a24 := by
          rw [hqk]
          rcases hp_or with rfl | rfl <;> rcases ha24_or with rfl | rfl | rfl | rfl <;>
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        refine ⟨hbad_qa, ?_⟩
        have hdiv_qa : ∀ d : ℕ, 2 ≤ d → (d : ℤ) ∣ q → (d : ℤ) ∣ a24 →
            d ∈ D_strict ∧ (q < -2 * (d : ℤ) ∨ 2 * (d : ℤ) < q ∨ a24 < -2 * (d : ℤ) ∨ 2 * (d : ℤ) < a24) := by
          intro d hd2 hdq hda
          have hd24 : d = 2 ∨ d = 4 := by
            have hle4 : (d : ℤ) ≤ 4 := by
              rcases ha24_or with rfl | rfl | rfl | rfl
              · exact le_trans (Int.le_of_dvd (by omega) (dvd_neg.mpr hda)) (by omega)
              · exact le_trans (Int.le_of_dvd (by omega) (dvd_neg.mpr hda)) (by omega)
              · exact le_trans (Int.le_of_dvd (by omega) hda) (by omega)
              · exact Int.le_of_dvd (by omega) hda
            have hcases : d = 2 ∨ d = 3 ∨ d = 4 := by omega
            rcases hcases with rfl | rfl | rfl
            · exact Or.inl rfl
            · exfalso; obtain ⟨m, hm⟩ := hda; rcases ha24_or with rfl | rfl | rfl | rfl <;> omega
            · exact Or.inr rfl
          rcases hd24 with rfl | rfl
          · refine ⟨h2D, ?_⟩; obtain ⟨m, hm⟩ := hdq; rcases hp_or with rfl | rfl <;> omega
          · refine ⟨h4D, ?_⟩; obtain ⟨m, hm⟩ := hdq; rcases hp_or with rfl | rfl <;> omega
        rcases lt_or_gt_of_ne hq0 with hqneg | hqpos
        · have hbd := hdn_q q hqQ ⟨k, hqk⟩ hqneg
          exact h_not_KAP_adj q a24 mdn wdn hdn hmdnQ hmdn1Q hwdnQ hhdnQ hbd.1 hbd.2 hdnmlo hdn_mhi hdiv_qa
        · have hbd := hdp_q q hqQ ⟨k, hqk⟩ hqpos
          exact h_not_KAP_adj q a24 mdp wdp hdp hmdpQ hmdp1Q hwdpQ hhdpQ hbd.1 hbd.2 hdpmlo hdp_mhi hdiv_qa
      · right
        have hbad_qb : IsBadPair q b2p := by
          refine ⟨hq0, ?_, ?_, ?_, ?_, ?_⟩
          · rcases hp_or with rfl | rfl <;> rcases hb2p_or with rfl | rfl <;> omega
          · intro heq; apply hpq; rcases hb2p_or with rfl | rfl <;> [exact ⟨2, by omega⟩; exact ⟨-2, by omega⟩]
          · intro heq; apply hpq; rcases hb2p_or with rfl | rfl <;> [exact ⟨-2, by omega⟩; exact ⟨2, by omega⟩]
          · intro heq; apply hpq; rcases hb2p_or with rfl | rfl <;> [exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩]
          · intro heq; apply hpq; rcases hb2p_or with rfl | rfl <;> [exact ⟨4, by omega⟩; exact ⟨-4, by omega⟩]
        refine ⟨hbad_qb, ?_⟩
        refine h_not_KAP_adj q b2p mnd wnd hnd hmndQ hmnd1Q hwndQ hhndQ
          (le_trans (min_le_min_left 0 (min_le_right q b2p)) hndlo)
          (le_trans hndhi (max_le_max_left 0 (le_max_right q b2p)))
          hndmlo hndmhi ?_
        intro d hd2 hdq hdb
        have hd2_eq : d = 2 := by
          have h2p_pos : (0 : ℤ) < 2 * (p : ℤ) := by rcases hp_or with rfl | rfl <;> omega
          have hle2p : (d : ℤ) ≤ 2 * (p : ℤ) := by
            rcases hb2p_or with rfl | rfl
            · exact Int.le_of_dvd h2p_pos hdb
            · obtain ⟨k, hk⟩ := hdb; exact Int.le_of_dvd h2p_pos ⟨-k, by linarith⟩
          rcases hp_or with rfl | rfl
          · have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl
            · rfl
            · exfalso; exact hpq hdq
            · exfalso; obtain ⟨m, hm⟩ := hdb; rcases hb2p_or with rfl | rfl <;> omega
            · exfalso; obtain ⟨m, hm⟩ := hdb; rcases hb2p_or with rfl | rfl <;> omega
            · exfalso; obtain ⟨m, hm⟩ := hdq; exact hpq ⟨2 * m, by omega⟩
          · have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rfl
            · exfalso; obtain ⟨m, hm⟩ := hdb; rcases hb2p_or with rfl | rfl <;> omega
            · exfalso; obtain ⟨m, hm⟩ := hdb; rcases hb2p_or with rfl | rfl <;> omega
            · exfalso; exact hpq hdq
            · exfalso; obtain ⟨m, hm⟩ := hdb; rcases hb2p_or with rfl | rfl <;> omega
            · exfalso; obtain ⟨m, hm⟩ := hdb; rcases hb2p_or with rfl | rfl <;> omega
            · exfalso; obtain ⟨m, hm⟩ := hdb; rcases hb2p_or with rfl | rfl <;> omega
            · exfalso; obtain ⟨m, hm⟩ := hdb; rcases hb2p_or with rfl | rfl <;> omega
            · exfalso; obtain ⟨m, hm⟩ := hdq; exact hpq ⟨2 * m, by omega⟩
        subst hd2_eq
        exact ⟨h2D, by rcases hp_or with rfl | rfl <;> rcases hb2p_or with rfl | rfl <;> omega⟩
    have hI_pm8 : (-8 : ℤ) ∈ I ∧ (8 : ℤ) ∈ I := by
      obtain ⟨A, hAZd, hWdA⟩ := ((hZd_sharp 4 (mem_filter.mp h4D).1).2 h4D).1
      have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hAZd).1).1).1
      exact ⟨(mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA (by simp)))).resolve_left (by omega),
             (mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA (by simp)))).resolve_left (by omega)⟩
    have hI_of_le8 : ∀ x : ℤ, -8 ≤ x → x ≤ 8 → x ≠ 0 → x ∈ I := fun x h1 h2 h0 ↦
      hI_conv (-8) hI_pm8.1 8 hI_pm8.2 x h1 h2 h0
    rcases h3_or_5 with h3D | h5D
    · have hW3 := Wd_bad_pair_of_all_bad (d := 3) (by omega) hAllBad (by simpa [W] using hWd_ge2_all 3 h3D)
      norm_num at hW3
      rcases h24_chain with ⟨hp2, hm4, hp8⟩ | ⟨hm2, hp4, hm8⟩ <;> rcases hW3 with ⟨hp3, hm6⟩ | ⟨hm3, hp6⟩
      · have hCZeq := h_5elem_eq (-6) (-4) (2) (3) (8) hm6 hm4 hp2 hp3 hp8 (by omega) (by omega) (by omega) (by omega)
        have hQZ_of : ∀ x : ℤ, -8 ≤ x → x ≤ 8 → x ≠ 0 → x ∉ ({-6, -4, 2, 3, 8} : Finset ℤ) → x ∈ QZ := by
          intro x h1 h2 h0 hnc; rw [hQZ_eq_sdiff, hCZeq]; exact mem_sdiff.mpr ⟨hI_of_le8 x h1 h2 h0, hnc⟩
        have hnotQ_of : ∀ x : ℤ, x = 0 ∨ x ∈ CZ → x ∉ QZ := by
          rintro x (rfl | hxC); exact h0_not_QZ; exact fun hq ↦ (mem_sdiff.mp (hQZ_eq_sdiff ▸ hq)).2 hxC
        have hlt := h_kill_24p 3 (2) (-6) (-3) (-5) (-4) (-3) (-5) (-4) (-3) (1) (0) (4) (1) (2)
          (Or.inl rfl) (by omega) (by omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqneg; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqpos; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
        omega
      · have hCZeq := h_5elem_eq (-4) (-3) (2) (6) (8) hm4 hm3 hp2 hp6 hp8 (by omega) (by omega) (by omega) (by omega)
        have hQZ_of : ∀ x : ℤ, -8 ≤ x → x ≤ 8 → x ≠ 0 → x ∉ ({-4, -3, 2, 6, 8} : Finset ℤ) → x ∈ QZ := by
          intro x h1 h2 h0 hnc; rw [hQZ_eq_sdiff, hCZeq]; exact mem_sdiff.mpr ⟨hI_of_le8 x h1 h2 h0, hnc⟩
        have hnotQ_of : ∀ x : ℤ, x = 0 ∨ x ∈ CZ → x ∉ QZ := by
          rintro x (rfl | hxC); exact h0_not_QZ; exact fun hq ↦ (mem_sdiff.mp (hQZ_eq_sdiff ▸ hq)).2 hxC
        have hlt := h_kill_24p 3 (-4) (6) (-2) (1) (0) (3) (1) (2) (-6) (-2) (-4) (-2) (1) (0)
          (Or.inl rfl) (by omega) (by omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqneg; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqpos; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
        omega
      · have hCZeq := h_5elem_eq (-8) (-6) (-2) (3) (4) hm8 hm6 hm2 hp3 hp4 (by omega) (by omega) (by omega) (by omega)
        have hQZ_of : ∀ x : ℤ, -8 ≤ x → x ≤ 8 → x ≠ 0 → x ∉ ({-8, -6, -2, 3, 4} : Finset ℤ) → x ∈ QZ := by
          intro x h1 h2 h0 hnc; rw [hQZ_eq_sdiff, hCZeq]; exact mem_sdiff.mpr ⟨hI_of_le8 x h1 h2 h0, hnc⟩
        have hnotQ_of : ∀ x : ℤ, x = 0 ∨ x ∈ CZ → x ∉ QZ := by
          rintro x (rfl | hxC); exact h0_not_QZ; exact fun hq ↦ (mem_sdiff.mp (hQZ_eq_sdiff ▸ hq)).2 hxC
        have hlt := h_kill_24p 3 (4) (-6) (-5) (-1) (-2) (-5) (-1) (-2) (1) (-3) (-2) (1) (5) (3)
          (Or.inl rfl) (by omega) (by omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqneg; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqpos; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
        omega
      · have hCZeq := h_5elem_eq (-8) (-3) (-2) (4) (6) hm8 hm3 hm2 hp4 hp6 (by omega) (by omega) (by omega) (by omega)
        have hQZ_of : ∀ x : ℤ, -8 ≤ x → x ≤ 8 → x ≠ 0 → x ∉ ({-8, -3, -2, 4, 6} : Finset ℤ) → x ∈ QZ := by
          intro x h1 h2 h0 hnc; rw [hQZ_eq_sdiff, hCZeq]; exact mem_sdiff.mpr ⟨hI_of_le8 x h1 h2 h0, hnc⟩
        have hnotQ_of : ∀ x : ℤ, x = 0 ∨ x ∈ CZ → x ∉ QZ := by
          rintro x (rfl | hxC); exact h0_not_QZ; exact fun hq ↦ (mem_sdiff.mp (hQZ_eq_sdiff ▸ hq)).2 hxC
        have hlt := h_kill_24p 3 (-2) (6) (1) (-1) (0) (1) (5) (4) (-6) (-1) (-3) (1) (-1) (0)
          (Or.inl rfl) (by omega) (by omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqneg; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqpos; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
        omega
    · have hI_pm10 : (-10 : ℤ) ∈ I ∧ (10 : ℤ) ∈ I := by
        obtain ⟨A, hAZd, hWdA⟩ := ((hZd_sharp 5 (mem_filter.mp h5D).1).2 h5D).1
        have hAGZ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hAZd).1).1).1
        exact ⟨(mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA (by simp)))).resolve_left (by omega),
               (mem_insert.mp ((hGZ_sub A hAGZ).1 (hWdA (by simp)))).resolve_left (by omega)⟩
      have hI_of_le10 : ∀ x : ℤ, -10 ≤ x → x ≤ 10 → x ≠ 0 → x ∈ I := fun x h1 h2 h0 ↦
        hI_conv (-10) hI_pm10.1 10 hI_pm10.2 x h1 h2 h0
      have hW5 := Wd_bad_pair_of_all_bad (d := 5) (by omega) hAllBad (by simpa [W] using hWd_ge2_all 5 h5D)
      norm_num at hW5
      rcases h24_chain with ⟨hp2, hm4, hp8⟩ | ⟨hm2, hp4, hm8⟩ <;> rcases hW5 with ⟨hp5, hm10⟩ | ⟨hm5, hp10⟩
      · have hCZeq := h_5elem_eq (-10) (-4) (2) (5) (8) hm10 hm4 hp2 hp5 hp8 (by omega) (by omega) (by omega) (by omega)
        have hQZ_of : ∀ x : ℤ, -10 ≤ x → x ≤ 10 → x ≠ 0 → x ∉ ({-10, -4, 2, 5, 8} : Finset ℤ) → x ∈ QZ := by
          intro x h1 h2 h0 hnc; rw [hQZ_eq_sdiff, hCZeq]; exact mem_sdiff.mpr ⟨hI_of_le10 x h1 h2 h0, hnc⟩
        have hnotQ_of : ∀ x : ℤ, x = 0 ∨ x ∈ CZ → x ∉ QZ := by
          rintro x (rfl | hxC); exact h0_not_QZ; exact fun hq ↦ (mem_sdiff.mp (hQZ_eq_sdiff ▸ hq)).2 hxC
        have hlt := h_kill_24p 5 (2) (-10) (-9) (-3) (-4) (-9) (-3) (-4) (-3) (-5) (-4) (3) (1) (2)
          (Or.inr rfl) (by omega) (by omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqneg; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqpos; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
        omega
      · have hCZeq := h_5elem_eq (-5) (-4) (2) (8) (10) hm5 hm4 hp2 hp8 hp10 (by omega) (by omega) (by omega) (by omega)
        have hQZ_of : ∀ x : ℤ, -10 ≤ x → x ≤ 10 → x ≠ 0 → x ∉ ({-5, -4, 2, 8, 10} : Finset ℤ) → x ∈ QZ := by
          intro x h1 h2 h0 hnc; rw [hQZ_eq_sdiff, hCZeq]; exact mem_sdiff.mpr ⟨hI_of_le10 x h1 h2 h0, hnc⟩
        have hnotQ_of : ∀ x : ℤ, x = 0 ∨ x ∈ CZ → x ∉ QZ := by
          rintro x (rfl | hxC); exact h0_not_QZ; exact fun hq ↦ (mem_sdiff.mp (hQZ_eq_sdiff ▸ hq)).2 hxC
        have hlt := h_kill_24p 5 (-4) (10) (-3) (1) (0) (3) (1) (2) (-10) (-3) (-5) (-3) (1) (0)
          (Or.inr rfl) (by omega) (by omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqneg; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqpos; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
        omega
      · have hCZeq := h_5elem_eq (-10) (-8) (-2) (4) (5) hm10 hm8 hm2 hp4 hp5 (by omega) (by omega) (by omega) (by omega)
        have hQZ_of : ∀ x : ℤ, -10 ≤ x → x ≤ 10 → x ≠ 0 → x ∉ ({-10, -8, -2, 4, 5} : Finset ℤ) → x ∈ QZ := by
          intro x h1 h2 h0 hnc; rw [hQZ_eq_sdiff, hCZeq]; exact mem_sdiff.mpr ⟨hI_of_le10 x h1 h2 h0, hnc⟩
        have hnotQ_of : ∀ x : ℤ, x = 0 ∨ x ∈ CZ → x ∉ QZ := by
          rintro x (rfl | hxC); exact h0_not_QZ; exact fun hq ↦ (mem_sdiff.mp (hQZ_eq_sdiff ▸ hq)).2 hxC
        have hlt := h_kill_24p 5 (4) (-10) (-7) (-9) (-8) (-7) (-9) (-8) (-5) (-1) (-2) (1) (6) (4)
          (Or.inr rfl) (by omega) (by omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqneg; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqpos; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
        omega
      · have hCZeq := h_5elem_eq (-8) (-5) (-2) (4) (10) hm8 hm5 hm2 hp4 hp10 (by omega) (by omega) (by omega) (by omega)
        have hQZ_of : ∀ x : ℤ, -10 ≤ x → x ≤ 10 → x ≠ 0 → x ∉ ({-8, -5, -2, 4, 10} : Finset ℤ) → x ∈ QZ := by
          intro x h1 h2 h0 hnc; rw [hQZ_eq_sdiff, hCZeq]; exact mem_sdiff.mpr ⟨hI_of_le10 x h1 h2 h0, hnc⟩
        have hnotQ_of : ∀ x : ℤ, x = 0 ∨ x ∈ CZ → x ∉ QZ := by
          rintro x (rfl | hxC); exact h0_not_QZ; exact fun hq ↦ (mem_sdiff.mp (hQZ_eq_sdiff ▸ hq)).2 hxC
        have hlt := h_kill_24p 5 (-2) (10) (1) (-1) (0) (1) (5) (4) (-10) (-7) (-8) (1) (-1) (0)
          (Or.inr rfl) (by omega) (by omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega) (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega)) (by omega) (by omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqneg; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
          (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hQZ_of _ (by omega) (by omega) (by omega) (by simp only [mem_insert, mem_singleton]; omega)) (hnotQ_of _ (by rw [hCZeq]; simp only [mem_insert, mem_singleton]; omega))
          (by intro q hqQ ⟨k, hqk⟩ hqpos; have hnotC : q ∉ CZ := (mem_sdiff.mp (hQZ_eq_sdiff ▸ hqQ)).2; rw [hCZeq] at hnotC; simp only [mem_insert, mem_singleton] at hnotC; omega) (by omega) (by omega)
        omega

/-- **Teorem L10.2 (`sdiff` Bicimi — `N <= 24, c >= 5` Icin `|G| <= C(N, 2) - 3`)**:
`N <= 24` ve `|((Finset.Icc 1 N \ {z}) \ Q)| >= 5` kosulu altinda `G.card <= N.choose 2 - 3`. -/
theorem card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_five_le_twentyfour
    (N z : ℕ) (Q : Finset ℕ) (G : Finset (Finset ℕ))
    (hN24 : N ≤ 24)
    (hG : IsArithInterSet N G) (hz : ∀ S ∈ G, z ∈ S)
    (hQ : Q ⊆ Finset.Icc 1 N) (hzQ : z ∉ Q)
    (hC5 : 5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card)
    (hmeet : ∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) :
    G.card ≤ N.choose 2 - 3 := by
  have heq : Finset.Icc 1 N \ {z} = (Finset.Icc 1 N).erase z := by
    ext x; simp only [mem_sdiff, mem_singleton, mem_erase, and_comm]
  rw [heq] at hC5
  exact card_le_choose_two_sub_three_of_avoider_card_ge_five_le_twentyfour N z Q G hN24 hG hz hQ hzQ hC5 hmeet

/-- **Teorem L10.3 (Derece Sonucu — `N <= 24, c >= 5`)**:
`N <= 24`, `Q ∈ A`, `z ∉ Q` ve `|((Finset.Icc 1 N \ {z}) \ Q)| >= 5` ise
`z` ogesi `A` ailesinin en cok `N.choose 2 - 3` uyesinde bulunur. -/
theorem five_avoider_degree_le_choose_two_sub_three_le_twentyfour
    (N z : ℕ) (A : Finset (Finset ℕ)) (Q : Finset ℕ)
    (hN24 : N ≤ 24)
    (hA : IsArithInterSet N A) (hQA : Q ∈ A) (hzQ : z ∉ Q)
    (hC5 : 5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card) :
    (A.filter fun S ↦ z ∈ S).card ≤ N.choose 2 - 3 := by
  let G := A.filter (fun S ↦ z ∈ S)
  refine card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_five_le_twentyfour N z Q G hN24 ?_ ?_ ?_ hzQ hC5 ?_
  · refine ⟨subset_trans (filter_subset _ _) hA.1, ?_⟩
    intro S hS T hT hne; exact hA.2 (mem_filter.mp hS).1 (mem_filter.mp hT).1 hne
  · intro S hS; exact (mem_filter.mp hS).2
  · exact mem_powerset.mp (hA.1 hQA)
  · intro S hS
    exact hA.2 (mem_filter.mp hS).1 hQA (fun h ↦ hzQ (h ▸ (mem_filter.mp hS).2))

/-- **Teorem L10.4 (Katman L10 Ana Hedefi — `17 <= N <= 24` Icin Kesin `M_5(N) = C(N, 2) - 3`)**:
Her `17 <= N <= 24` icin `c >= 5` olan tum kacinici konfigurasyonlar `G.card <= N.choose 2 - 3`
ust sinirina uyar ve acik bir `c = 5` konfigurasyonu (`133, 150, 168, 187, 207, 228, 250, 273`)
`G.card = N.choose 2 - 3` degerine ulasir. -/
theorem five_avoider_sharp_extremal_all_17_to_24 (N : ℕ) (hN17 : 17 ≤ N) (hN24 : N ≤ 24) :
    (∀ z Q G,
      IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
      Q ⊆ Finset.Icc 1 N → z ∉ Q →
      5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
      G.card ≤ N.choose 2 - 3) ∧
    (∃ z Q G,
      z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
      ((Finset.Icc 1 N \ {z}) \ Q).card = 5 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3) := by
  refine ⟨?_, ?_⟩
  · intro z Q G hG hz hQ hzQ hC5 hmeet
    exact card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_five_le_twentyfour
      N z Q G hN24 hG hz hQ hzQ hC5 hmeet
  · obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
      exists_five_avoider_family_card_choose_two_sub_three_all_ge_13 N (by omega)
    exact ⟨7, Q, G, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩

/-- **Teorem L10.5 (`13 <= N <= 24` Tam Platosu — Kesin `M_5(N) = C(N, 2) - 3`)**:
Katman L8 (`13 <= N <= 16`) ve Katman L10 (`17 <= N <= 24`) birleserek tum `13 <= N <= 24`
icin kesin `M_5(N) = N.choose 2 - 3` esitligini verir. -/
theorem five_avoider_sharp_extremal_all_13_to_24 (N : ℕ) (hN13 : 13 ≤ N) (hN24 : N ≤ 24) :
    (∀ z Q G,
      IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
      Q ⊆ Finset.Icc 1 N → z ∉ Q →
      5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
      G.card ≤ N.choose 2 - 3) ∧
    (∃ z Q G,
      z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
      ((Finset.Icc 1 N \ {z}) \ Q).card = 5 ∧
      IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
      (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
      G.card = N.choose 2 - 3) := by
  refine ⟨?_, ?_⟩
  · intro z Q G hG hz hQ hzQ hC5 hmeet
    exact card_le_choose_two_sub_three_of_sdiff_avoider_card_ge_five_le_twentyfour
      N z Q G hN24 hG hz hQ hzQ hC5 hmeet
  · obtain ⟨Q, G, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩ :=
      exists_five_avoider_family_card_choose_two_sub_three_all_ge_13 N hN13
    exact ⟨7, Q, G, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hQ, hzQ, hcomp, hG, hz, hmeet, hcard⟩

/-- **Teorem L10.6 (Tum `N >= 13` Icin Eksiksiz `c = 5` Faz Gecisi — `N <= 24` vs `N >= 25`)**:
Katman L7 + L8 + L9 + L10 zincirini hicbir bosluk kalmadan kapatan tam faz diyagrami:
`13 <= N <= 24` uzerinde `M_5(N) = N.choose 2 - 3` ve `N >= 25` uzerinde `M_5(N) = N.choose 2 - 2`. -/
theorem five_avoider_complete_phase_transition_all_ge_13 (N : ℕ) (hN13 : 13 ≤ N) :
    (N ≤ 24 →
      (∀ z Q G,
        IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
        Q ⊆ Finset.Icc 1 N → z ∉ Q →
        5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
        G.card ≤ N.choose 2 - 3) ∧
      (∃ z Q G,
        z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
        ((Finset.Icc 1 N \ {z}) \ Q).card = 5 ∧
        IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
        G.card = N.choose 2 - 3)) ∧
    (25 ≤ N →
      (∀ z Q G,
        IsArithInterSet N G → (∀ S ∈ G, z ∈ S) →
        Q ⊆ Finset.Icc 1 N → z ∉ Q →
        5 ≤ ((Finset.Icc 1 N \ {z}) \ Q).card →
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) →
        G.card ≤ N.choose 2 - 2) ∧
      (∃ z Q G,
        z ∈ Finset.Icc 1 N ∧ Q ⊆ Finset.Icc 1 N ∧ z ∉ Q ∧
        ((Finset.Icc 1 N \ {z}) \ Q).card = 5 ∧
        IsArithInterSet N G ∧ (∀ S ∈ G, z ∈ S) ∧
        (∀ S ∈ G, ∃ l > 0, (SetLike.coe (S ∩ Q)).IsAPOfLength l) ∧
        G.card = N.choose 2 - 2)) :=
  ⟨fun hN24 ↦ five_avoider_sharp_extremal_all_13_to_24 N hN13 hN24,
   fun hN25 ↦ five_avoider_sharp_extremal_all_ge_25 N hN25⟩


end Erdos272
