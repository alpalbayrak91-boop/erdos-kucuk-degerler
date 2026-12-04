import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.IsPrimePow

namespace Erdos707

open Function Set

/-- Verbatim from `FormalConjecturesForMathlib/Data/ZMod/PerfectDifferenceSet.lean`. -/
def IsPerfectDifferenceSet (D : Set ℕ) (n : ℕ) : Prop :=
  D.offDiag.BijOn (fun (a, b) => (a - b : ZMod n)) {x : ZMod n | x ≠ 0}

/-- General ZMod-shift invariance: any function `f : ℕ → ℕ` that is injective on `D` and
    acts as a constant shift `+ s` modulo `n` preserves `IsPerfectDifferenceSet`. -/
theorem isPerfectDifferenceSet_image_of_injOn_zmod_shift {D : Set ℕ} {n : ℕ} {f : ℕ → ℕ} {s : ZMod n}
    (hD : IsPerfectDifferenceSet D n)
    (hf_inj : Set.InjOn f D)
    (hf_mod : ∀ x ∈ D, (f x : ZMod n) = (x : ZMod n) + s) :
    IsPerfectDifferenceSet (f '' D) n := by
  have hdiff : ∀ {x y : ℕ}, x ∈ D → y ∈ D →
      ((f x : ZMod n) - (f y : ZMod n)) = ((x : ZMod n) - (y : ZMod n)) := by
    intro x y hx hy
    rw [hf_mod x hx, hf_mod y hy, add_sub_add_right_eq_sub]
  refine ⟨?mapsTo, ?injOn, ?surjOn⟩
  · rintro ⟨a, b⟩ ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩
    have hxy : x ≠ y := fun h => hne (congrArg f h)
    have hmem : (x, y) ∈ D.offDiag := ⟨hx, hy, hxy⟩
    have hres := hD.mapsTo hmem
    simpa [hdiff hx hy] using hres
  · rintro ⟨a₁, b₁⟩ ⟨⟨x₁, hx₁, rfl⟩, ⟨y₁, hy₁, rfl⟩, hne₁⟩
      ⟨a₂, b₂⟩ ⟨⟨x₂, hx₂, rfl⟩, ⟨y₂, hy₂, rfl⟩, hne₂⟩ heq
    have h1 : (x₁, y₁) ∈ D.offDiag := ⟨hx₁, hy₁, fun h => hne₁ (congrArg f h)⟩
    have h2 : (x₂, y₂) ∈ D.offDiag := ⟨hx₂, hy₂, fun h => hne₂ (congrArg f h)⟩
    have heq' : ((x₁ : ZMod n) - (y₁ : ZMod n)) = ((x₂ : ZMod n) - (y₂ : ZMod n)) := by
      simpa [hdiff hx₁ hy₁, hdiff hx₂ hy₂] using heq
    have hpair := hD.injOn h1 h2 heq'
    have hx : x₁ = x₂ := congrArg Prod.fst hpair
    have hy : y₁ = y₂ := congrArg Prod.snd hpair
    exact Prod.ext (congrArg f hx) (congrArg f hy)
  · intro z hz
    obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, hval⟩ := hD.surjOn hz
    refine ⟨(f x, f y), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h => hxy (hf_inj hx hy h)⟩, ?_⟩
    simpa [hdiff hx hy] using hval

/-- Pure additive translation preserves `IsPerfectDifferenceSet`. -/
theorem isPerfectDifferenceSet_image_add {D : Set ℕ} {n : ℕ} (c : ℕ)
    (hD : IsPerfectDifferenceSet D n) : IsPerfectDifferenceSet ((· + c) '' D) n :=
  isPerfectDifferenceSet_image_of_injOn_zmod_shift hD
    (fun _ _ _ _ h => Nat.add_right_cancel h)
    (fun x _ => by push_cast; rfl)

/-- Base witness `{0, 1, 3}` is a perfect difference set modulo `7 = 2^2 + 2 + 1`. -/
theorem isPerfectDifferenceSet_013_mod7 : IsPerfectDifferenceSet ({0, 1, 3} : Set ℕ) 7 := by
  refine ⟨?mapsTo, ?injOn, ?surjOn⟩
  · rintro ⟨a, b⟩ ⟨ha, hb, hne⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    simp only [Set.mem_ofPred_eq]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all <;> decide
  · rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁, hne₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂, hne₂⟩ heq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ hb₁ ha₂ hb₂
    rcases ha₁ with rfl | rfl | rfl <;> rcases hb₁ with rfl | rfl | rfl <;>
    rcases ha₂ with rfl | rfl | rfl <;> rcases hb₂ with rfl | rfl | rfl <;>
    simp_all (config := { decide := true })
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    fin_cases x
    · exact absurd rfl hx
    · exact ⟨(1, 0), by simp [Set.mem_offDiag], rfl⟩
    · exact ⟨(3, 1), by simp [Set.mem_offDiag], rfl⟩
    · exact ⟨(3, 0), by simp [Set.mem_offDiag], rfl⟩
    · exact ⟨(0, 3), by simp [Set.mem_offDiag], rfl⟩
    · exact ⟨(1, 3), by simp [Set.mem_offDiag], rfl⟩
    · exact ⟨(0, 1), by simp [Set.mem_offDiag], rfl⟩

/-- Unconditional embedding for every set `A ⊆ ℕ` with `A.ncard ≤ 1` into a perfect
    difference set modulo `2^2 + 2 + 1 = 7` (with `IsPrimePow 2`). -/
theorem erdos_707_small_sidon_sets_le_one (A : Set ℕ) (hA : A.Finite) (h : A.ncard ≤ 1) :
    ∃ (B : Set ℕ) (p : ℕ), IsPrimePow p ∧ A ⊆ B ∧
      IsPerfectDifferenceSet B (p ^ 2 + p + 1) := by
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨a, ha⟩
  · exact ⟨{0, 1, 3}, 2, Nat.prime_two.isPrimePow, Set.empty_subset _, isPerfectDifferenceSet_013_mod7⟩
  · have hAeq : A = {a} := by
      have hpos : 1 ≤ A.ncard := Set.ncard_pos hA |>.mpr ⟨a, ha⟩
      have h1 : A.ncard = 1 := le_antisymm h hpos
      obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
      have hxa : a = x := ha
      subst hxa; rfl
    refine ⟨(· + a) '' ({0, 1, 3} : Set ℕ), 2, Nat.prime_two.isPrimePow, ?_,
      isPerfectDifferenceSet_image_add a isPerfectDifferenceSet_013_mod7⟩
    rw [hAeq, Set.singleton_subset_iff]
    exact ⟨0, by simp, Nat.zero_add a⟩

/-- Exact embedding of any pair `{a, b}` (`a < b`) into a perfect difference set modulo `m`,
    given any perfect difference set `D` modulo `m` with `b - a < m`. -/
theorem embed_pair_of_perfectDifferenceSet {D : Set ℕ} {m a b : ℕ}
    (hD : IsPerfectDifferenceSet D m) (hab : a < b) (hbm : b - a < m) :
    ∃ B : Set ℕ, ({a, b} : Set ℕ) ⊆ B ∧ IsPerfectDifferenceSet B m := by
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  have hd_ne : ((b - a : ℕ) : ZMod m) ≠ 0 := by
    intro h0
    have hdvd : m ∣ (b - a) := (ZMod.natCast_eq_zero_iff (b - a) m).mp h0
    have hpos : 0 < b - a := by omega
    have hle : m ≤ b - a := Nat.le_of_dvd hpos hdvd
    omega
  obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, hdiff_uv⟩ := hD.surjOn hd_ne
  classical
  let f : ℕ → ℕ := fun x =>
    if x = v then a
    else if x = u then b
    else (x + a + (m - v % m)) % m + m * (b + 1)
  have hf_mod : ∀ x ∈ D, (f x : ZMod m) = (x : ZMod m) + ((a : ZMod m) - (v : ZMod m)) := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv; simp [f]
    · by_cases hxu : x = u
      · subst hxu
        simp only [f, hxv, ↓reduceIte]
        have hba : ((b - a : ℕ) : ZMod m) = (b : ZMod m) - (a : ZMod m) := Nat.cast_sub (le_of_lt hab)
        have hdiff' : (x : ZMod m) - (v : ZMod m) = (b : ZMod m) - (a : ZMod m) := by
          simpa [hba] using hdiff_uv
        have hsum : (b : ZMod m) = (x : ZMod m) - (v : ZMod m) + (a : ZMod m) :=
          eq_add_of_sub_eq hdiff'.symm
        rw [hsum, sub_eq_add_neg, add_assoc, add_comm (-(v : ZMod m)) (a : ZMod m), ← sub_eq_add_neg]
      · simp only [f, hxv, hxu, ↓reduceIte]
        have hvlt : v % m < m := Nat.mod_lt v hm_pos
        have hvmod : ((v % m : ℕ) : ZMod m) = (v : ZMod m) := ZMod.natCast_mod v m
        have hm0 : (m : ZMod m) = 0 := ZMod.natCast_self m
        calc (((x + a + (m - v % m)) % m + m * (b + 1) : ℕ) : ZMod m)
            = (((x + a + (m - v % m)) % m : ℕ) : ZMod m) + (m : ZMod m) * ((b + 1 : ℕ) : ZMod m) := by
                rw [Nat.cast_add, Nat.cast_mul]
          _ = ((x + a + (m - v % m) : ℕ) : ZMod m) := by rw [hm0, zero_mul, add_zero, ZMod.natCast_mod]
          _ = (x : ZMod m) + (a : ZMod m) + ((m : ZMod m) - ((v % m : ℕ) : ZMod m)) := by
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (le_of_lt hvlt)]
          _ = (x : ZMod m) + ((a : ZMod m) - (v : ZMod m)) := by
              rw [hm0, hvmod, zero_sub, add_assoc, ← sub_eq_add_neg]
  have hf_inj : Set.InjOn f D := by
    intro x hx y hy hxy
    by_contra hne
    have hmod : (f x : ZMod m) = (f y : ZMod m) := congrArg Nat.cast hxy
    rw [hf_mod x hx, hf_mod y hy] at hmod
    have hxy' : (x : ZMod m) = (y : ZMod m) := add_right_cancel hmod
    exact hD.mapsTo (x := (x, y)) ⟨hx, hy, hne⟩ (sub_eq_zero.mpr hxy')
  refine ⟨f '' D, ?_, isPerfectDifferenceSet_image_of_injOn_zmod_shift hD hf_inj hf_mod⟩
  rintro t (rfl | rfl)
  · exact ⟨v, hv, by simp [f]⟩
  · exact ⟨u, hu, by simp [f, huv]⟩

/-- Correction to `FormalConjectures/ErdosProblems/707.lean` (`G49-FC707-MISFORM-02`):
    Assuming `singer_construction`, EVERY finite set `A ⊆ ℕ` with `A.ncard ≤ 2` embeds in
    a perfect difference set modulo `p^2 + p + 1` for some prime power `p` (indeed, a prime `p`).
    (By contrast, `A.ncard = 3` is an open problem per Alexeev-Mixon arXiv:2510.19804 Section 8.) -/
theorem erdos_707_small_sidon_sets_le_two_of_singer
    (hSinger : ∀ p : ℕ, IsPrimePow p → ∃ D : Set ℕ, IsPerfectDifferenceSet D (p ^ 2 + p + 1))
    (A : Set ℕ) (hA : A.Finite) (h : A.ncard ≤ 2) :
    ∃ (B : Set ℕ) (p : ℕ), IsPrimePow p ∧ A ⊆ B ∧
      IsPerfectDifferenceSet B (p ^ 2 + p + 1) := by
  by_cases hle1 : A.ncard ≤ 1
  · exact erdos_707_small_sidon_sets_le_one A hA hle1
  · have h2 : A.ncard = 2 := by omega
    obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp h2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (y - x + 1)
      obtain ⟨D, hD⟩ := hSinger p hpprime.isPrimePow
      have hbm : y - x < p ^ 2 + p + 1 := by omega
      obtain ⟨B, hsub, hB⟩ := embed_pair_of_perfectDifferenceSet hD hlt hbm
      exact ⟨B, p, hpprime.isPrimePow, hsub, hB⟩
    · obtain ⟨p, hpge, hpprime⟩ := Nat.exists_infinite_primes (x - y + 1)
      obtain ⟨D, hD⟩ := hSinger p hpprime.isPrimePow
      have hbm : x - y < p ^ 2 + p + 1 := by omega
      obtain ⟨B, hsub, hB⟩ := embed_pair_of_perfectDifferenceSet hD hgt hbm
      refine ⟨B, p, hpprime.isPrimePow, ?_, hB⟩
      rw [Set.pair_comm]; exact hsub

#print axioms isPerfectDifferenceSet_image_of_injOn_zmod_shift
#print axioms isPerfectDifferenceSet_image_add
#print axioms erdos_707_small_sidon_sets_le_one
#print axioms embed_pair_of_perfectDifferenceSet
#print axioms erdos_707_small_sidon_sets_le_two_of_singer

end Erdos707
