/-!
Copyright (c) 2026 AlpLab (DunyaLab). All rights reserved.
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Topic: KONU-3-LEAN4-META-DENETIM (Zarankiewicz z(14,20;3,3) w=134 c_max=7 Remaining 3 Profiles)
Package: ZAR14X20-W134-CMAX7-REM3-FINAL-20261223

Formal soundness kernel for Subset-Pair-MIR (S-Restricted Pair-Degree Mixed-Integer Rounding)
and Canonical-Cached Lazy k=3 -> k=4 Support Sieving on the 3 remaining c_max = 7 profiles
(7:16,6:2,5:2; 7:15,6:4,5:1; 7:14,6:6) of z(14, 20; 3, 3) at w = 134.

Pure-Init Lean 4, zero custom axioms, complete proofs, zero untrusted kernel extensions.
-/

namespace Zar14x20W134Cmax7Rem3SubsetMir20261223

/-! ## 1. Exact Integer Farkas Refutation Soundness -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def allNonnegInt : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ allNonnegInt xs

theorem dotInt_nonneg_of_allNonneg :
    ∀ (a x : List Int), allNonnegInt a → allNonnegInt x → 0 ≤ dotInt a x
  | [], _, _, _ => by simp [dotInt]
  | _ :: _, [], _, _ => by simp [dotInt]
  | a :: as, x :: xs, ⟨ha, has⟩, ⟨hx, hxs⟩ => by
      simp only [dotInt]
      have hmul : 0 ≤ a * x := Int.mul_nonneg ha hx
      have hrest : 0 ≤ dotInt as xs := dotInt_nonneg_of_allNonneg as xs has hxs
      omega

theorem integer_farkas_nonneg_soundness
    (lhs x : List Int) (rhs : Int)
    (hlhs : allNonnegInt lhs)
    (hx : allNonnegInt x)
    (hcombined : dotInt lhs x ≤ rhs)
    (hrhs_neg : rhs < 0) :
    False := by
  have hge : 0 ≤ dotInt lhs x := dotInt_nonneg_of_allNonneg lhs x hlhs hx
  omega

/-! ## 2. Lazy Support-Driven Variable-Elimination Lifting Soundness -/

theorem lazy_support_sieve_soundness
    {Realization Var : Type}
    (Valid : Realization → Prop)
    (count : Realization → Var → Nat)
    (Forb : Var → Prop)
    (hforb_refute : ∀ (M : Realization) (v : Var), Valid M → Forb v → 1 ≤ count M v → False)
    (hactive_refute : ∀ (M : Realization), Valid M → (∀ v : Var, Forb v → count M v = 0) → False) :
    ¬ ∃ M : Realization, Valid M := by
  rintro ⟨M, hM⟩
  apply hactive_refute M hM
  intro v hv
  cases hcv : count M v with
  | zero => rfl
  | succ k =>
      have hge : 1 ≤ count M v := by omega
      exact False.elim (hforb_refute M v hM hv hge)

/-! ## 3. Canonical k-Column Permutation Equivariance Soundness -/

theorem canonical_kcol_permutation_soundness
    {Config : Type}
    (Extensible : Config → Prop)
    (permMap : Config → Config)
    (hpres : ∀ c : Config, Extensible c → Extensible (permMap c))
    (c canon : Config)
    (heq : permMap c = canon)
    (hrefute : ¬ Extensible canon) :
    ¬ Extensible c := by
  intro hc
  have hcanon : Extensible canon := by
    rw [← heq]
    exact hpres c hc
  exact hrefute hcanon

/-! ## 4. Pair-Overlap k=3 Elimination Soundness -/

theorem pair_overlap_k3_elimination_soundness
    {Mat Orb3 : Type}
    (HasPairOv : Mat → Prop)
    (orb3Of : Mat → Orb3)
    (Orbs : List Orb3)
    (hcover : ∀ M : Mat, HasPairOv M → orb3Of M ∈ Orbs)
    (hrefute : ∀ o : Orb3, o ∈ Orbs → ∀ M : Mat, HasPairOv M → orb3Of M = o → False) :
    ¬ ∃ M : Mat, HasPairOv M := by
  rintro ⟨M, hM⟩
  have hmem : orb3Of M ∈ Orbs := hcover M hM
  exact hrefute (orb3Of M) hmem M hM rfl

/-! ## 5. Subset-Pair Double-Counting Soundness (Generalizing Pair-Degree-24) -/

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_le_sumNat_of_pointwise :
    ∀ (xs caps : List Nat),
      xs.length = caps.length →
      (∀ i (hx : i < xs.length) (hc : i < caps.length), xs[i] ≤ caps[i]) →
      sumNat xs ≤ sumNat caps
  | [], [], _hlen, _h => by simp [sumNat]
  | x :: xs, c :: cs, hlen, h => by
      simp only [sumNat]
      have h0 : x ≤ c := h 0 (by simp) (by simp)
      have hlen' : xs.length = cs.length := by
        simp only [List.length_cons] at hlen
        omega
      have hrest : sumNat xs ≤ sumNat cs :=
        sumNat_le_sumNat_of_pointwise xs cs hlen' (fun i hx hc => by
          have hi := h (i + 1) (by simp [hx]) (by simp [hc])
          simpa using hi)
      omega

theorem subset_pair_double_counting_soundness
    (subsetRowCounts subsetRowCaps colSubsetHits : List Nat)
    (hlen : subsetRowCounts.length = subsetRowCaps.length)
    (hk33_caps : ∀ i (hx : i < subsetRowCounts.length) (hc : i < subsetRowCaps.length),
      subsetRowCounts[i] ≤ subsetRowCaps[i])
    (hdouble_count : sumNat colSubsetHits = sumNat subsetRowCounts) :
    sumNat colSubsetHits ≤ sumNat subsetRowCaps := by
  have hbound : sumNat subsetRowCounts ≤ sumNat subsetRowCaps :=
    sumNat_le_sumNat_of_pointwise subsetRowCounts subsetRowCaps hlen hk33_caps
  omega

theorem sumNat_le_length_mul_cap :
    ∀ (xs : List Nat) (cap : Nat),
      (∀ x ∈ xs, x ≤ cap) → sumNat xs ≤ xs.length * cap
  | [], _cap, _h => by simp [sumNat]
  | x :: xs, cap, h => by
      simp only [sumNat, List.length_cons]
      have hx : x ≤ cap := h x (by simp)
      have hxs : sumNat xs ≤ xs.length * cap :=
        sumNat_le_length_mul_cap xs cap (fun y hy => h y (by simp [hy]))
      have hdist : (xs.length + 1) * cap = cap + xs.length * cap := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      omega

/-! ## 6. General Integer MIR & Per-Pair Venn Aggregation Soundness -/

def mirNat (u a v : Nat) : Nat :=
  (v / u) * (u - a) + if v % u > a then (v % u - a) else 0

def weightedSum : List (Nat × Nat) → Nat
  | [] => 0
  | (z, d) :: rest => z * d + weightedSum rest

def weightedMirSum (u a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (z, d) :: rest => z * mirNat u a d + weightedMirSum u a rest

def sumQ (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (z, d) :: rest => z * (d / u) + sumQ u rest

def sumZgt (u a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (z, d) :: rest => (if d % u > a then z else 0) + sumZgt u a rest

def sumRplus (u a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (z, d) :: rest => (if d % u > a then z * (d % u - a) else 0) + sumRplus u a rest

theorem weightedMirSum_decomp :
    ∀ (u a : Nat) (terms : List (Nat × Nat)),
      weightedMirSum u a terms = sumQ u terms * (u - a) + sumRplus u a terms
  | _u, _a, [] => by simp [weightedMirSum, sumQ, sumRplus]
  | u, a, (z, d) :: rest => by
      simp only [weightedMirSum, sumQ, sumRplus, mirNat]
      have hih : weightedMirSum u a rest = sumQ u rest * (u - a) + sumRplus u a rest :=
        weightedMirSum_decomp u a rest
      rw [hih]
      have hq : (z * (d / u) + sumQ u rest) * (u - a) =
          z * ((d / u) * (u - a)) + sumQ u rest * (u - a) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      rw [hq]
      split
      · rw [Nat.mul_add]
        omega
      · simp only [Nat.add_zero]
        omega

theorem sumRplus_le_sumZgt :
    ∀ (u a : Nat), 0 < u →
      ∀ (terms : List (Nat × Nat)),
        sumRplus u a terms ≤ sumZgt u a terms * (u - a)
  | _u, _a, _hu, [] => by simp [sumRplus, sumZgt]
  | u, a, hu, (z, d) :: rest => by
      simp only [sumRplus, sumZgt]
      have hih : sumRplus u a rest ≤ sumZgt u a rest * (u - a) :=
        sumRplus_le_sumZgt u a hu rest
      have hmod : d % u < u := Nat.mod_lt d hu
      split
      · have hsub : d % u - a ≤ u - a := Nat.sub_le_sub_right (Nat.le_of_lt hmod) a
        have hz : z * (d % u - a) ≤ z * (u - a) := Nat.mul_le_mul_left z hsub
        rw [Nat.add_mul]
        omega
      · simp only [Nat.zero_add]
        exact hih

theorem weightedSum_ge_decomp :
    ∀ (u a : Nat) (terms : List (Nat × Nat)),
      u * sumQ u terms + a * sumZgt u a terms + sumRplus u a terms ≤ weightedSum terms
  | _u, _a, [] => by simp [sumQ, sumZgt, sumRplus, weightedSum]
  | u, a, (z, d) :: rest => by
      simp only [sumQ, sumZgt, sumRplus, weightedSum]
      have hih :
          u * sumQ u rest + a * sumZgt u a rest + sumRplus u a rest ≤ weightedSum rest :=
        weightedSum_ge_decomp u a rest
      let qd := d / u
      let rd := d % u
      have hdiv : u * qd + rd = d := Nat.div_add_mod d u
      have hzd : z * d = u * (z * qd) + z * rd := by
        have h1 : z * (u * qd + rd) = u * (z * qd) + z * rd := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm z u, Nat.mul_assoc]
        rw [hdiv] at h1
        exact h1
      have huq : u * (z * qd + sumQ u rest) = u * (z * qd) + u * sumQ u rest :=
        Nat.mul_add u (z * qd) (sumQ u rest)
      change u * (z * qd + sumQ u rest) + a * ((if rd > a then z else 0) + sumZgt u a rest) +
        ((if rd > a then z * (rd - a) else 0) + sumRplus u a rest) ≤ z * d + weightedSum rest
      rw [hzd, huq]
      split
      · next hgt =>
          let ex := rd - a
          have hra : a + ex = rd := Nat.add_sub_of_le (Nat.le_of_lt hgt)
          have hzr : z * rd = a * z + z * ex := by
            have h2 : z * (a + ex) = a * z + z * ex := by
              rw [Nat.mul_add, Nat.mul_comm z a]
            rw [hra] at h2
            exact h2
          have haz : a * (z + sumZgt u a rest) = a * z + a * sumZgt u a rest :=
            Nat.mul_add a z (sumZgt u a rest)
          change u * (z * qd) + u * sumQ u rest + a * (z + sumZgt u a rest) +
            (z * ex + sumRplus u a rest) ≤ u * (z * qd) + z * rd + weightedSum rest
          rw [hzr, haz]
          omega
      · simp only [Nat.zero_add]
        omega

theorem mir_weighted_sum_soundness
    (u B : Nat)
    (terms : List (Nat × Nat))
    (hu : 0 < u)
    (hsum : weightedSum terms ≤ B) :
    weightedMirSum u (B % u) terms ≤ (B / u) * (u - B % u) := by
  let a := B % u
  let q := B / u
  let Q := sumQ u terms
  let Z := sumZgt u a terms
  let R := sumRplus u a terms
  change weightedMirSum u a terms ≤ q * (u - a)
  have ha_lt : a < u := Nat.mod_lt B hu
  have ha_le : a ≤ u := Nat.le_of_lt ha_lt
  have hB : u * q + a = B := Nat.div_add_mod B u
  have hM : weightedMirSum u a terms = Q * (u - a) + R := weightedMirSum_decomp u a terms
  have hR_le : R ≤ Z * (u - a) := sumRplus_le_sumZgt u a hu terms
  have hW_ge : u * Q + a * Z + R ≤ weightedSum terms := weightedSum_ge_decomp u a terms
  have hW_le : u * Q + a * Z + R ≤ u * q + a := by omega
  rw [hM]
  by_cases hQz : Q + Z ≤ q
  · have hmul : (Q + Z) * (u - a) ≤ q * (u - a) := Nat.mul_le_mul_right (u - a) hQz
    have hadd : Q * (u - a) + Z * (u - a) = (Q + Z) * (u - a) := (Nat.add_mul Q Z (u - a)).symm
    omega
  · have hge : q + 1 ≤ Q + Z := by omega
    by_cases hQ_gt : Q ≥ q + 1
    · have h1 : u * (q + 1) ≤ u * Q := Nat.mul_le_mul_left u hQ_gt
      have h2 : u * (q + 1) = u * q + u := Nat.mul_succ u q
      omega
    · have hQ_le : Q ≤ q := by omega
      have hZ_ge : q + 1 - Q ≤ Z := by omega
      have hZ_mul : a * (q + 1 - Q) ≤ a * Z := Nat.mul_le_mul_left a hZ_ge
      have hqQ : u * (q - Q) = u * q - u * Q := Nat.mul_sub_left_distrib u q Q
      have hqQ_add : u * Q + u * (q - Q) = u * q := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hQ_le]
      have h1_add : (q - Q) + 1 = q + 1 - Q := by omega
      have ha_expand : a * (q + 1 - Q) = a * (q - Q) + a := by
        rw [← h1_add, Nat.mul_add, Nat.mul_one]
      have hR_ub : R ≤ (q - Q) * (u - a) := by
        have hdiff : (q - Q) * u = (q - Q) * a + (q - Q) * (u - a) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le ha_le]
        have hcu : u * (q - Q) = (q - Q) * u := Nat.mul_comm u (q - Q)
        have hca : a * (q - Q) = (q - Q) * a := Nat.mul_comm a (q - Q)
        omega
      have htot : Q * (u - a) + (q - Q) * (u - a) = q * (u - a) := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hQ_le]
      omega

theorem aggregated_subset_pair_mir_soundness
    (u B : Nat) (hu : 0 < u)
    (pairLists : List (List (Nat × Nat)))
    (hvalid : ∀ terms ∈ pairLists, weightedSum terms ≤ B) :
    sumNat (pairLists.map (weightedMirSum u (B % u))) ≤
      pairLists.length * ((B / u) * (u - B % u)) := by
  have hmap_len : (pairLists.map (weightedMirSum u (B % u))).length = pairLists.length :=
    List.length_map ..
  rw [← hmap_len]
  apply sumNat_le_length_mul_cap
  intro y hy
  rcases List.mem_map.mp hy with ⟨terms, hmem, rfl⟩
  exact mir_weighted_sum_soundness u B terms hu (hvalid terms hmem)

/-! ## 7. Finite KST Partition Accounting for Remaining 3 c_max = 7 Profiles (Explicit `decide`) -/

def binom3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

def profCols (p : List (Nat × Nat)) : Nat :=
  p.foldl (fun acc (wc : Nat × Nat) => acc + wc.2) 0

def profWeight (p : List (Nat × Nat)) : Nat :=
  p.foldl (fun acc (wc : Nat × Nat) => acc + wc.1 * wc.2) 0

def profTriples (p : List (Nat × Nat)) : Nat :=
  p.foldl (fun acc (wc : Nat × Nat) => acc + wc.2 * binom3 wc.1) 0

def cmax7Rem3Open : List (List (Nat × Nat)) := [
  [(7, 16), (6, 2), (5, 2)],
  [(7, 15), (6, 4), (5, 1)],
  [(7, 14), (6, 6)]
]

theorem cmax7_rem3_kst_accounting :
    cmax7Rem3Open.length = 3 ∧
    (cmax7Rem3Open.all (fun p =>
      profCols p == 20 && profWeight p == 134 && profTriples p <= 728)) = true ∧
    1857 - 1828 = 29 := by
  decide

#print axioms integer_farkas_nonneg_soundness
#print axioms lazy_support_sieve_soundness
#print axioms canonical_kcol_permutation_soundness
#print axioms pair_overlap_k3_elimination_soundness
#print axioms subset_pair_double_counting_soundness
#print axioms mir_weighted_sum_soundness
#print axioms aggregated_subset_pair_mir_soundness
#print axioms cmax7_rem3_kst_accounting

end Zar14x20W134Cmax7Rem3SubsetMir20261223
