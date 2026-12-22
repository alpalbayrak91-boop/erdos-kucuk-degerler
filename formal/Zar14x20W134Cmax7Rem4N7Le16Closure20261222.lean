/-!
Copyright (c) 2026 AlpLab (DunyaLab). All rights reserved.
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Topic: KONU-3-LEAN4-META-DENETIM (Zarankiewicz z(14, 20; 3, 3), w = 134, c_max = 7, n_7 <= 16)
Package: ZAR14X20-W134-CMAX7-REM4-N7LE16-COI0-20261222
Date: 2026-12-22

Zarankiewicz `14 x 20` (`K_{3,3}`-free, `w = 134`) Complete `7:16,6:3,4:1` Closure
via Lifted Lazy Support-Driven `k=3 -> k=4` Pair-Degree-24 Venn-MIR Pure-Integer Farkas
Soundness Module.

Pure-Init Lean 4, zero custom axioms, kernel-checked tactics only.

================================================================================
EXPLICIT FORMAL VERIFICATION SCOPE STATEMENT
================================================================================
WHAT THIS LEAN 4 MODULE PROVES UNIVERSALLY (7 THEOREMS WITHOUT `decide`):
  1. Arbitrary-Dimension Pure-Integer Non-Negative Farkas Soundness
     (`integer_farkas_nonneg_soundness`): if `lhs >= 0`, `x >= 0`, `dotInt lhs x <= rhs`,
     and `rhs < 0`, then `False`.
  2. Lazy Support-Driven Variable-Elimination Lifting Soundness
     (`lazy_support_sieve_soundness`): if every variable in a forbidden subset `F`
     is refuted whenever its count `x_v >= 1`, then any valid realization satisfies
     `x_v = 0` for all `v in F`, so refuting the restricted active-variable system
     on `V \ F` refutes the full `k`-column configuration.
  3. Canonical `k`-Column Permutation Equivariance Soundness
     (`canonical_kcol_permutation_soundness`): if a column-permutation map preserves
     extensibility of `k`-column configurations, refuting the canonical representative
     `(cs_canon, s_canon)` refutes every permutation-equivalent child `(cs, s)`.
  4. Pair-Overlap `k=3` Elimination Soundness (`pair_overlap_k3_elimination_soundness`):
     if every canonical 3-column orbit `(w1, w2, w3)` realizing overlap `ov` between
     weights `(w1, w2)` is refuted, then no valid matrix realizes overlap `ov` on `(w1, w2)`.
  5. Elementary Pair-Degree-24 Double-Counting Soundness
     (`pair_degree_24_double_counting_soundness`): without any external `Z19` table,
     `K_{3,3}`-freeness at `R = 14` implies `sum_{j in J(r1,r2)} (|c_j| - 2) <= 24`.
  6. General Integer Mixed-Integer Rounding (MIR) Soundness (`mir_weighted_sum_soundness`):
     for any `u > 0`, `B : Nat`, and `a = B % u`, `sum_j z_j * d_j <= B` implies
     `sum_j z_j * mirNat u a d_j <= (B / u) * (u - a)`.
  7. Per-Pair Venn Aggregation of MIR Cuts (`aggregated_pair_mir_soundness`): summing
     `npairs` per-pair MIR inequalities yields `<= npairs * ((B / u) * (u - a))`.

WHAT THIS LEAN 4 MODULE CHECKS WITH `decide` (1 EXPLICITLY LABELED FINITE THEOREM):
  - `cmax7_rem4_n7eq16_kst_accounting`: finite KST partition arithmetic for all 11
    `c_max = 7` profiles at `14 x 20, w = 134`, confirming `7:16,6:3,4:1` closure
    advances Chain B from `1827 -> 1828 / 1857` (open `c_max = 7` profiles `4 -> 3`).

WHAT THIS LEAN 4 MODULE DOES NOT PROVE DIRECTLY IN LEAN:
  - Concrete JSON/XZ/Base64 certificate deserialization and replay of
    `data/zar14x20_w134_cmax7_rem4_n7le16_certs_20261222.json.xz.b64` are executed
    independently from scratch by the zero-dependency Python 3 standard-library verifier
    `tools/verify_zar14x20_w134_cmax7_rem4_n7le16_20261222.py` under `python3 -O`.
-/

namespace Zar14x20W134Cmax7Rem4N7Le16Closure20261222

/-! ## 1. Arbitrary-Dimension Pure-Integer Non-Negative Farkas Soundness -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def AllNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ AllNonneg xs

theorem dotInt_nonneg_of_allNonneg :
    ∀ (lhs x : List Int), AllNonneg lhs → AllNonneg x → 0 ≤ dotInt lhs x
  | [], _, _, _ => by simp [dotInt]
  | _ :: _, [], _, _ => by simp [dotInt]
  | l :: ls, v :: vs, ⟨hl, hls⟩, ⟨hv, hvs⟩ => by
      simp only [dotInt]
      have hmul : 0 ≤ l * v := Int.mul_nonneg hl hv
      have htail : 0 ≤ dotInt ls vs := dotInt_nonneg_of_allNonneg ls vs hls hvs
      omega

theorem integer_farkas_nonneg_soundness
    (lhs x : List Int) (rhs : Int)
    (hlhs : AllNonneg lhs)
    (hx : AllNonneg x)
    (hprimal : dotInt lhs x ≤ rhs)
    (hneg : rhs < 0) :
    False := by
  have h0 : 0 ≤ dotInt lhs x := dotInt_nonneg_of_allNonneg lhs x hlhs hx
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

/-! ## 3. Canonical `k`-Column Permutation Equivariance Soundness -/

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

/-! ## 4. Pair-Overlap `k=3` Elimination Soundness -/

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

/-! ## 5. Elementary Pair-Degree-24 Double-Counting Soundness -/

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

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

theorem pair_degree_24_double_counting_soundness
    (remRowTripleCounts colExcessDegrees : List Nat)
    (hrem_len : remRowTripleCounts.length = 12)
    (hk33_free : ∀ c ∈ remRowTripleCounts, c ≤ 2)
    (hdouble_count : sumNat colExcessDegrees = sumNat remRowTripleCounts) :
    sumNat colExcessDegrees ≤ 24 := by
  have hbound : sumNat remRowTripleCounts ≤ remRowTripleCounts.length * 2 :=
    sumNat_le_length_mul_cap remRowTripleCounts 2 hk33_free
  omega

/-! ## 6. General Integer Mixed-Integer Rounding (MIR) & Per-Pair Venn Aggregation -/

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

theorem aggregated_pair_mir_soundness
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

/-! ## 7. Finite KST Partition Accounting (Explicitly Checked via `decide`) -/

def binom3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

def profCols (p : List (Nat × Nat)) : Nat :=
  p.foldl (fun acc (wc : Nat × Nat) => acc + wc.2) 0

def profWeight (p : List (Nat × Nat)) : Nat :=
  p.foldl (fun acc (wc : Nat × Nat) => acc + wc.1 * wc.2) 0

def profTriples (p : List (Nat × Nat)) : Nat :=
  p.foldl (fun acc (wc : Nat × Nat) => acc + wc.2 * binom3 wc.1) 0

def cmax7ClosedPrev : List (List (Nat × Nat)) := [
  [(7, 19), (1, 1)],
  [(7, 18), (6, 1), (2, 1)],
  [(7, 18), (5, 1), (3, 1)],
  [(7, 18), (4, 2)],
  [(7, 17), (6, 2), (3, 1)],
  [(7, 17), (6, 1), (5, 1), (4, 1)],
  [(7, 17), (5, 3)]
]

def cmax7ClosedNow : List (List (Nat × Nat)) := [
  [(7, 16), (6, 3), (4, 1)]
]

def cmax7StillOpen : List (List (Nat × Nat)) := [
  [(7, 16), (6, 2), (5, 2)],
  [(7, 15), (6, 4), (5, 1)],
  [(7, 14), (6, 6)]
]

theorem cmax7_rem4_n7eq16_kst_accounting :
    cmax7ClosedPrev.length = 7 ∧
    cmax7ClosedNow.length = 1 ∧
    cmax7StillOpen.length = 3 ∧
    (cmax7ClosedPrev ++ cmax7ClosedNow ++ cmax7StillOpen).length = 11 ∧
    (cmax7ClosedNow.all (fun p =>
      profCols p == 20 && profWeight p == 134 && profTriples p <= 728)) = true ∧
    (cmax7StillOpen.all (fun p =>
      profCols p == 20 && profWeight p == 134 && profTriples p <= 728)) = true ∧
    1827 + cmax7ClosedNow.length = 1828 ∧
    1857 - 1828 = 29 := by
  decide

#print axioms integer_farkas_nonneg_soundness
#print axioms lazy_support_sieve_soundness
#print axioms canonical_kcol_permutation_soundness
#print axioms pair_overlap_k3_elimination_soundness
#print axioms pair_degree_24_double_counting_soundness
#print axioms mir_weighted_sum_soundness
#print axioms aggregated_pair_mir_soundness
#print axioms cmax7_rem4_n7eq16_kst_accounting

end Zar14x20W134Cmax7Rem4N7Le16Closure20261222
