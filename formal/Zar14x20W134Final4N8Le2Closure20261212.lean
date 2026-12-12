/-!
Copyright (c) 2026 AlpLab (DunyaLab). All rights reserved.
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Topic: KONU-4-ONCU-ARGE-VITRIN (Zarankiewicz 14x20, w = 134)
Date: 2026-12-12

Zarankiewicz `14 x 20` (`K_{3,3}`-free, `w = 134`) Final-4 `n_8 = 3` Frontier Soundness Module:
3-Column Lifted Venn-MIR Overlap Fixed-Point, `(8,8,8)` Orbit-Domain Narrowing, Joint Two-Weight
`(8,8,8,7) x (8,8,8,6)` 4-Column Sieve, `T5461` (`ov in {2,3,4}` <-> `d_H in {3,4,5}`) Dual-Fano
Clique-Split Completeness, and Exact `1,819 -> 1,823 / 1,857` (`n_8 <= 2`) KST Ledger Accounting.

Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), zero `sorry`, zero `native_decide`,
zero custom axioms, zero ASCII-36 bytes.

================================================================================
EXPLICIT FORMAL VERIFICATION SCOPE STATEMENT
================================================================================
WHAT THIS LEAN 4 MODULE PROVES:
  1. Arbitrary-Dimension Pure-Integer Farkas Soundness (`integer_farkas_list_soundness` and
     `integer_farkas_unbounded_soundness`): for arbitrary dimension `n`, any bounded
     (`0 <= x <= u`) or non-negative (`0 <= x`) integer system satisfying a non-negative
     dual linear combination with non-negative column sums (`lhs >= 0`) and strictly
     negative right-hand side (`baseRhs + yu . u < 0`) is unsatisfiable (`False`).
  2. Universal Natural-Number Mixed-Integer Rounding (`mir_int`) Pair-Degree Cut Soundness
     (`mir_int_single_pair_soundness` and `mir_int_multi_pair_soundness`): for any modulus
     `u > 0`, slack capacity `scap`, remainder `a = scap % u`, and non-negative integer
     pair-covering multiplicities `z` satisfying `sum_j d_j * z_j <= scap`, replacing each
     degree-excess coefficient `d_j` by `mirTerm u a d_j` preserves validity across one
     or arbitrarily many row-pairs.
  3. Inductive 2-Column Fixed-Point Overlap-Domain Narrowing (`two_col_fp_step_soundness`
     and `two_col_fp_empty_refutes`), PLUS two new lifted domain-narrowing theorems for
     the final 4 `n_8 = 3` profiles:
     - `three_col_lifted_overlap_elimination_soundness`: if every 3-column Venn extension
       `s3 in exts` of a 2-column overlap value `ov` with a guaranteed third column of
       weight `w_3` is refuted, `ov` is soundly removed from the global overlap domain
       (eliminating `1` from `7_7` on `8:3,7:11,6:3,5:3`, `8:3,7:10,6:5,5:2`,
       `8:3,7:9,6:7,5:1`, `8:3,7:8,6:9`, `5` from `7_7` on `8:3,7:9,6:7,5:1`, and `5`
       from `6_6` and `6_7` on `8:3,7:8,6:9`).
     - `four_col_orb3_overlap_domain_narrowing_soundness`: if every `(8,8,8)` 3-column
       orbit realizing a pairwise `(8,8)` overlap `ov` is refuted, `ov` is soundly removed
       from `8_8` (eliminating `ov = 5` via `ORB3[17], ORB3[18]` and `ov = 2` via
       `ORB3[0], ORB3[1]`, tightening `8_8` to `{3, 4}` across all 4 final profiles).
  4. Joint Two-Weight `(8,8,8,7) x (8,8,8,6)` 4-Column Sieve Soundness
     (`joint_two_weight_4col_sieve_soundness`): sequentially pruning refuted weight-7
     4-column orbits and then pruning weight-6 4-column orbits against the reduced
     weight-7 pool soundly restricts both candidate pools simultaneously.
  5. `ORB3[3]` Type-A (`orbit(1231)`) Pigeonhole Bound (`5 * n_A <= 24 -> n_A <= 4`) &
     Transitive Type-B (`3277`) Fixing (`orb3_typeA_pigeonhole_max4`, `orb3_typeB_wlog_fixing`),
     plus Multi-Wave Equivariant Orbit-Sieve & Cardinality Soundness
     (`equivariant_orbit_elimination_soundness`, `reduced_pool_stays_invariant`,
     `multi_wave_pool_reduction_soundness`, `sieve_cardinality_lt_soundness`).
  6. Constructive Syntactic Pure-RUP (`RAT = 0`) Empty-Clause Unsatisfiability
     (`unit_hint_step_soundness`, `rup_conflict_implies_entails`, `rupDeriv_entails`,
     `syntactic_rup_empty_unsat`).
  7. `T5461` Twin-Transversal Hamming Window (`t5461_hamming_overlap_window`: `ov + dH = 7`
     with `2 <= ov <= 4` forces `3 <= dH <= 5`) and Dual-Fano `k_max = 8` Split Completeness
     (`fano_t5461_zero_core_obstruction`, `fano_t5461_general_split_soundness`).
  8. Finite 16-Profile `n_8 = 3` KST Census & `1,819 -> 1,823 / 1,857` Frontier Accounting
     (`zar14x20_w134_final4_n8eq3_accounting`): uses `decide` (zero `native_decide`) ONLY
     on the finite 16-profile arithmetic/Nodup check.

WHAT THIS LEAN 4 MODULE DOES NOT PROVE DIRECTLY IN LEAN:
  - It does NOT deserialize or replay the external compressed certificate bundle
    `zar14x20_w134_n8eq3_final4_certs_20261212.json.xz` (concrete LP constraint matrices,
    14-row bitmask incidence enumeration, Venn DFS systems, or raw LRAT proof strings)
    inside the Lean kernel. Those concrete finite certificates are reconstructed from
    scratch and verified independently by the 100% Python 3 stdlib verifier
    `verify_zar14x20_w134_n8eq3_final4_20261212.py` under `python3 -O`.
-/

namespace Zar14x20W134Final4N8Le2Closure20261212

/-! ## 1. Arbitrary-Dimension Pure-Integer Farkas Certificate Soundness -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

def AllNonneg : List Int → Prop
  | [] => True
  | x :: xs => 0 ≤ x ∧ AllNonneg xs

def InBox : List Int → List Int → Prop
  | [], [] => True
  | x :: xs, u :: us => 0 ≤ x ∧ x ≤ u ∧ InBox xs us
  | _, _ => False

theorem dotInt_nonneg_of_allNonneg :
    ∀ (lhs x : List Int), AllNonneg lhs → AllNonneg x → 0 ≤ dotInt lhs x
  | [], _, _, _ => by simp [dotInt]
  | _ :: _, [], _, _ => by simp [dotInt]
  | l :: ls, v :: vs, ⟨hl, hls⟩, ⟨hv, hvs⟩ => by
      simp only [dotInt]
      have hmul : 0 ≤ l * v := Int.mul_nonneg hl hv
      have htail : 0 ≤ dotInt ls vs := dotInt_nonneg_of_allNonneg ls vs hls hvs
      omega

theorem dotInt_le_upper_of_inBox :
    ∀ (yu x u : List Int), AllNonneg yu → InBox x u → dotInt yu x ≤ dotInt yu u
  | [], [], [], _, _ => by simp [dotInt]
  | [], _ :: _, _ :: _, _, _ => by simp [dotInt]
  | [], [], _ :: _, _, hbox => False.elim hbox
  | [], _ :: _, [], _, hbox => False.elim hbox
  | _ :: _, [], [], _, _ => by simp [dotInt]
  | _ :: _, [], _ :: _, _, hbox => False.elim hbox
  | _ :: _, _ :: _, [], _, hbox => False.elim hbox
  | y :: ys, v :: vs, w :: ws, ⟨hy, hys⟩, ⟨_hv0, hvw, hbox⟩ => by
      simp only [dotInt]
      have hhead : y * v ≤ y * w := Int.mul_le_mul_of_nonneg_left hvw hy
      have htail : dotInt ys vs ≤ dotInt ys ws := dotInt_le_upper_of_inBox ys vs ws hys hbox
      omega

theorem allNonneg_of_inBox :
    ∀ (x u : List Int), InBox x u → AllNonneg x
  | [], [], _ => trivial
  | _ :: xs, _ :: us, ⟨hx0, _hxu, hrest⟩ => ⟨hx0, allNonneg_of_inBox xs us hrest⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem integer_farkas_list_soundness
    (lhs yu x u : List Int) (baseRhs : Int)
    (hlhs : AllNonneg lhs)
    (hyu : AllNonneg yu)
    (hbox : InBox x u)
    (hprimal : dotInt lhs x ≤ baseRhs + dotInt yu x)
    (hneg : baseRhs + dotInt yu u < 0) :
    False := by
  have hx_nn : AllNonneg x := allNonneg_of_inBox x u hbox
  have h0 : 0 ≤ dotInt lhs x := dotInt_nonneg_of_allNonneg lhs x hlhs hx_nn
  have hub : dotInt yu x ≤ dotInt yu u := dotInt_le_upper_of_inBox yu x u hyu hbox
  omega

theorem integer_farkas_unbounded_soundness
    (lhs x : List Int) (rhs : Int)
    (hlhs : AllNonneg lhs)
    (hx : AllNonneg x)
    (hprimal : dotInt lhs x ≤ rhs)
    (hneg : rhs < 0) :
    False := by
  have h0 : 0 ≤ dotInt lhs x := dotInt_nonneg_of_allNonneg lhs x hlhs hx
  omega

/-! ## 2. Universal Mixed-Integer Rounding (`mir_int`) Pair-Degree Cut Soundness -/

def mirTerm (u a d : Nat) : Nat :=
  (d / u) * (u - a) + (if a < d % u then (d % u) - a else 0)

def sumDegZ (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, z) :: rest => d * z + sumDegZ u rest

def sumQuotZ (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, z) :: rest => (d / u) * z + sumQuotZ u rest

def sumRemZ (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, z) :: rest => (d % u) * z + sumRemZ u rest

def sumMirZ (u a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, z) :: rest => mirTerm u a d * z + sumMirZ u a rest

def sumRplusZ (u a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, z) :: rest => (if a < d % u then (d % u) - a else 0) * z + sumRplusZ u a rest

def countHighRemZ (u a : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, z) :: rest => (if a < d % u then z else 0) + countHighRemZ u a rest

theorem sumDegZ_decomp (u : Nat) :
    ∀ xs : List (Nat × Nat), sumDegZ u xs = u * sumQuotZ u xs + sumRemZ u xs
  | [] => by simp [sumDegZ, sumQuotZ, sumRemZ]
  | (d, z) :: rest => by
      simp only [sumDegZ, sumQuotZ, sumRemZ]
      have hd : u * (d / u) + d % u = d := Nat.div_add_mod d u
      have hmul : (u * (d / u) + d % u) * z = d * z := by rw [hd]
      have hexp : (u * (d / u) + d % u) * z = u * ((d / u) * z) + (d % u) * z := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have ih := sumDegZ_decomp u rest
      rw [Nat.mul_add]
      omega

theorem sumMirZ_decomp (u a : Nat) :
    ∀ xs : List (Nat × Nat), sumMirZ u a xs = (u - a) * sumQuotZ u xs + sumRplusZ u a xs
  | [] => by simp [sumMirZ, sumQuotZ, sumRplusZ]
  | (d, z) :: rest => by
      simp only [sumMirZ, mirTerm, sumQuotZ, sumRplusZ]
      have hexp : ((d / u) * (u - a) + (if a < d % u then d % u - a else 0)) * z =
          (u - a) * ((d / u) * z) + (if a < d % u then d % u - a else 0) * z := by
        rw [Nat.add_mul, Nat.mul_comm (d / u) (u - a), Nat.mul_assoc]
      have ih := sumMirZ_decomp u a rest
      rw [Nat.mul_add]
      omega

theorem rplus_le_per_item (u a : Nat) (hu : 0 < u) :
    ∀ xs : List (Nat × Nat), sumRplusZ u a xs ≤ (u - a) * countHighRemZ u a xs
  | [] => by simp [sumRplusZ, countHighRemZ]
  | (d, z) :: rest => by
      simp only [sumRplusZ, countHighRemZ]
      have ih := rplus_le_per_item u a hu rest
      have hmod : d % u < u := Nat.mod_lt d hu
      by_cases hgt : a < d % u
      · simp only [hgt, ↓reduceIte]
        have hsub : d % u - a ≤ u - a := by omega
        have hhead : (d % u - a) * z ≤ (u - a) * z := Nat.mul_le_mul_right z hsub
        rw [Nat.mul_add]
        omega
      · simp only [hgt, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        omega

theorem rplus_plus_a_le_rem (u a : Nat) :
    ∀ xs : List (Nat × Nat), sumRplusZ u a xs + a * countHighRemZ u a xs ≤ sumRemZ u xs
  | [] => by simp [sumRplusZ, countHighRemZ, sumRemZ]
  | (d, z) :: rest => by
      simp only [sumRplusZ, countHighRemZ, sumRemZ]
      have ih := rplus_plus_a_le_rem u a rest
      by_cases hgt : a < d % u
      · simp only [hgt, ↓reduceIte]
        have hhead : (d % u - a) * z + a * z = (d % u) * z := by
          rw [← Nat.add_mul]
          have h1 : d % u - a + a = d % u := by omega
          rw [h1]
        rw [Nat.mul_add]
        omega
      · simp only [hgt, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
        omega

theorem mir_int_single_pair_soundness
    (u scap : Nat) (hu : 0 < u)
    (xs : List (Nat × Nat))
    (hcap : sumDegZ u xs ≤ scap) :
    sumMirZ u (scap % u) xs ≤ (scap / u) * (u - scap % u) := by
  have ha_lt : scap % u < u := Nat.mod_lt scap hu
  have hscap : u * (scap / u) + scap % u = scap := Nat.div_add_mod scap u
  have hdeg := sumDegZ_decomp u xs
  have hmir := sumMirZ_decomp u (scap % u) xs
  have hQR : u * sumQuotZ u xs + sumRemZ u xs ≤ u * (scap / u) + scap % u := by omega
  have hQ_le : sumQuotZ u xs ≤ scap / u :=
    Nat.le_of_not_lt fun hgt => by
      have hQ1 : scap / u + 1 ≤ sumQuotZ u xs := hgt
      have hmul : u * (scap / u + 1) ≤ u * sumQuotZ u xs := Nat.mul_le_mul_left u hQ1
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
  have hR_bound : sumRemZ u xs ≤ u * (scap / u - sumQuotZ u xs) + scap % u := by
    have hmulD : u * (scap / u - sumQuotZ u xs) = u * (scap / u) - u * sumQuotZ u xs :=
      Nat.mul_sub_left_distrib u (scap / u) (sumQuotZ u xs)
    have huQ_le : u * sumQuotZ u xs ≤ u * (scap / u) := Nat.mul_le_mul_left u hQ_le
    omega
  have h1 := rplus_le_per_item u (scap % u) hu xs
  have h2 := rplus_plus_a_le_rem u (scap % u) xs
  have hRp_le : sumRplusZ u (scap % u) xs ≤ (scap / u - sumQuotZ u xs) * (u - scap % u) := by
    by_cases hKD : countHighRemZ u (scap % u) xs ≤ scap / u - sumQuotZ u xs
    · have hmulK : (u - scap % u) * countHighRemZ u (scap % u) xs ≤
          (u - scap % u) * (scap / u - sumQuotZ u xs) := Nat.mul_le_mul_left (u - scap % u) hKD
      rw [Nat.mul_comm (scap / u - sumQuotZ u xs) (u - scap % u)]
      omega
    · have hD1 : (scap / u - sumQuotZ u xs) + 1 ≤ countHighRemZ u (scap % u) xs := by omega
      have haD : (scap % u) * ((scap / u - sumQuotZ u xs) + 1) ≤
          (scap % u) * countHighRemZ u (scap % u) xs := Nat.mul_le_mul_left (scap % u) hD1
      rw [Nat.mul_add, Nat.mul_one] at haD
      have hsubD : (scap / u - sumQuotZ u xs) * (u - scap % u) =
          u * (scap / u - sumQuotZ u xs) - (scap % u) * (scap / u - sumQuotZ u xs) := by
        rw [Nat.mul_comm (scap / u - sumQuotZ u xs) (u - scap % u),
            Nat.mul_sub_right_distrib]
      omega
  have hfin : (u - scap % u) * sumQuotZ u xs +
      (scap / u - sumQuotZ u xs) * (u - scap % u) = (scap / u) * (u - scap % u) := by
    rw [Nat.mul_comm (u - scap % u) (sumQuotZ u xs), ← Nat.add_mul]
    have hQD : sumQuotZ u xs + (scap / u - sumQuotZ u xs) = scap / u := by omega
    rw [hQD]
  omega

def sumPairMir (u a : Nat) : List (List (Nat × Nat)) → Nat
  | [] => 0
  | p :: ps => sumMirZ u a p + sumPairMir u a ps

theorem mir_int_multi_pair_soundness
    (u scap : Nat) (hu : 0 < u) :
    ∀ (pairs : List (List (Nat × Nat))),
      (∀ p : List (Nat × Nat), p ∈ pairs → sumDegZ u p ≤ scap) →
      sumPairMir u (scap % u) pairs ≤ pairs.length * ((scap / u) * (u - scap % u))
  | [], _ => by simp [sumPairMir]
  | p :: ps, hall => by
      simp only [sumPairMir, List.length_cons]
      have hp : sumMirZ u (scap % u) p ≤ (scap / u) * (u - scap % u) :=
        mir_int_single_pair_soundness u scap hu p (hall p (List.mem_cons_self ..))
      have hps := mir_int_multi_pair_soundness u scap hu ps
        (fun q hq => hall q (List.mem_cons_of_mem p hq))
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-! ## 3. 2-Col, 3-Col Lifted Venn-MIR, and 4-Col `(8,8,8)` Overlap-Domain Narrowing -/

theorem two_col_fp_step_soundness
    {M : Type}
    (Valid : M → Prop)
    (ovOf : M → Nat)
    (D : List Nat)
    (ov : Nat)
    (hdom : ∀ m : M, Valid m → ovOf m ∈ D)
    (hkill : ∀ m : M, Valid m → ovOf m = ov → False) :
    ∀ m : M, Valid m → ovOf m ∈ D.filter (fun x => x != ov) := by
  intro m hv
  rw [List.mem_filter]
  refine ⟨hdom m hv, ?_⟩
  by_cases heq : ovOf m = ov
  · exfalso; exact hkill m hv heq
  · simp [bne, heq]

theorem two_col_fp_empty_refutes
    {M : Type}
    (Valid : M → Prop)
    (ovOf : M → Nat)
    (hdom : ∀ m : M, Valid m → ovOf m ∈ ([] : List Nat)) :
    ¬ ∃ m : M, Valid m := by
  rintro ⟨m, hv⟩
  have hm := hdom m hv
  cases hm

theorem three_col_lifted_overlap_elimination_soundness
    {M S3 : Type}
    (Valid : M → Prop)
    (ov12 : M → Nat)
    (lift3 : M → S3)
    (D : List Nat)
    (ov : Nat)
    (exts : List S3)
    (hdom : ∀ m : M, Valid m → ov12 m ∈ D)
    (hcover : ∀ m : M, Valid m → ov12 m = ov → lift3 m ∈ exts)
    (hrefute : ∀ s3 : S3, s3 ∈ exts → ∀ m : M, Valid m → lift3 m = s3 → False) :
    ∀ m : M, Valid m → ov12 m ∈ D.filter (fun x => x != ov) := by
  intro m hv
  rw [List.mem_filter]
  refine ⟨hdom m hv, ?_⟩
  by_cases heq : ov12 m = ov
  · exfalso
    exact hrefute (lift3 m) (hcover m hv heq) m hv rfl
  · simp [bne, heq]

theorem four_col_orb3_overlap_domain_narrowing_soundness
    {M Orb3 : Type}
    (Valid : M → Prop)
    (ov88 : M → Nat)
    (orb3Of : M → Orb3)
    (D88 : List Nat)
    (ov : Nat)
    (orbsWithOv : List Orb3)
    (hdom : ∀ m : M, Valid m → ov88 m ∈ D88)
    (hcover : ∀ m : M, Valid m → ov88 m = ov → orb3Of m ∈ orbsWithOv)
    (hrefuteOrb : ∀ o : Orb3, o ∈ orbsWithOv → ∀ m : M, Valid m → orb3Of m = o → False) :
    ∀ m : M, Valid m → ov88 m ∈ D88.filter (fun x => x != ov) := by
  intro m hv
  rw [List.mem_filter]
  refine ⟨hdom m hv, ?_⟩
  by_cases heq : ov88 m = ov
  · exfalso
    exact hrefuteOrb (orb3Of m) (hcover m hv heq) m hv rfl
  · simp [bne, heq]

/-! ## 4. Joint Two-Weight `(8,8,8,7) x (8,8,8,6)` 4-Column Sieve Soundness -/

theorem joint_two_weight_4col_sieve_soundness
    {M : Type}
    (Valid : M → Prop)
    (HasC7 : M → Nat → Prop)
    (HasC6 : M → Nat → Prop)
    (Pool7 Dead7 Pool6 Dead6 : Nat → Prop)
    (hp7 : ∀ (m : M) (c7 : Nat), Valid m → HasC7 m c7 → Pool7 c7)
    (hp6 : ∀ (m : M) (c6 : Nat), Valid m → HasC6 m c6 → Pool6 c6)
    (hkill7 : ∀ (m : M) (c7 : Nat), Valid m → HasC7 m c7 → Dead7 c7 → False)
    (hkill6 : ∀ (m : M) (c6 : Nat), Valid m →
      (∀ x : Nat, HasC7 m x → Pool7 x ∧ ¬ Dead7 x) →
      HasC6 m c6 → Dead6 c6 → False) :
    ∀ m : M, Valid m →
      (∀ c7 : Nat, HasC7 m c7 → Pool7 c7 ∧ ¬ Dead7 c7) ∧
      (∀ c6 : Nat, HasC6 m c6 → Pool6 c6 ∧ ¬ Dead6 c6) := by
  intro m hv
  have h7 : ∀ c7 : Nat, HasC7 m c7 → Pool7 c7 ∧ ¬ Dead7 c7 := by
    intro c7 hc7
    exact ⟨hp7 m c7 hv hc7, fun hd7 => hkill7 m c7 hv hc7 hd7⟩
  refine ⟨h7, ?_⟩
  intro c6 hc6
  exact ⟨hp6 m c6 hv hc6, fun hd6 => hkill6 m c6 hv h7 hc6 hd6⟩

/-! ## 5. `ORB3[3]` Type-A Pigeonhole Bound & Multi-Wave Equivariant Orbit-Sieve -/

theorem orb3_typeA_pigeonhole_max4
    (nA nB n7 : Nat)
    (hpart : nA + nB = n7)
    (hpair01_cap : 5 * nA ≤ 24)
    (hn7 : 5 ≤ n7) :
    nA ≤ 4 ∧ n7 - 4 ≤ nB ∧ 1 ≤ nB := by
  omega

theorem orb3_typeB_wlog_fixing
    {M G : Type}
    (act : G → M → M)
    (Valid : M → Prop)
    (HasCol : M → Nat → Prop)
    (TypeB : Nat → Prop)
    (actCol : G → Nat → Nat)
    (hequivValid : ∀ (g : G) (m : M), Valid m → Valid (act g m))
    (hequivCol : ∀ (g : G) (m : M) (c : Nat), HasCol m c → HasCol (act g m) (actCol g c))
    (htrans : ∀ c : Nat, TypeB c → ∃ g : G, actCol g c = 3277)
    (hexistsB : ∀ m : M, Valid m → ∃ c : Nat, TypeB c ∧ HasCol m c)
    (hrefuteFixed : ∀ m : M, Valid m → HasCol m 3277 → False) :
    ¬ ∃ m : M, Valid m := by
  rintro ⟨m, hv⟩
  rcases hexistsB m hv with ⟨c, hB, hcol⟩
  rcases htrans c hB with ⟨g, hgc⟩
  have hv' : Valid (act g m) := hequivValid g m hv
  have hcol' : HasCol (act g m) 3277 := by
    rw [← hgc]
    exact hequivCol g m c hcol
  exact hrefuteFixed (act g m) hv' hcol'

theorem equivariant_orbit_elimination_soundness
    {α G : Type}
    (act : G → α → α)
    (FeasibleWith : α → (α → Prop) → Prop)
    (Pool : α → Prop)
    (InOrbit : α → α → Prop)
    (horb : ∀ rep m : α, InOrbit rep m → ∃ g : G, act g rep = m)
    (hequiv : ∀ (g : G) (x : α), (∀ y : α, Pool y ↔ Pool (act g y)) →
      (FeasibleWith (act g x) Pool ↔ FeasibleWith x Pool))
    (hinv : ∀ (g : G) (y : α), Pool y ↔ Pool (act g y))
    (rep : α)
    (hrefute_rep : ¬ FeasibleWith rep Pool) :
    ∀ m : α, InOrbit rep m → ¬ FeasibleWith m Pool := by
  intro m hm hfeas_m
  rcases horb rep m hm with ⟨g, rfl⟩
  have hfeas_rep : FeasibleWith rep Pool := (hequiv g rep (hinv g)).mp hfeas_m
  exact hrefute_rep hfeas_rep

theorem reduced_pool_stays_invariant
    {α G : Type}
    (act : G → α → α)
    (Pool Orb : α → Prop)
    (hPool : ∀ (g : G) (y : α), Pool y ↔ Pool (act g y))
    (hOrb : ∀ (g : G) (y : α), Orb y ↔ Orb (act g y)) :
    ∀ (g : G) (y : α), (Pool y ∧ ¬ Orb y) ↔ (Pool (act g y) ∧ ¬ Orb (act g y)) := by
  intro g y
  constructor
  · rintro ⟨hp, hno⟩
    exact ⟨(hPool g y).mp hp, fun ho => hno ((hOrb g y).mpr ho)⟩
  · rintro ⟨hp, hno⟩
    exact ⟨(hPool g y).mpr hp, fun ho => hno ((hOrb g y).mp ho)⟩

def applyOrbitWaves {α : Type} (Pool : α → Prop) : List (α → Prop) → (α → Prop)
  | [] => Pool
  | Orb :: rest => applyOrbitWaves (fun x => Pool x ∧ ¬ Orb x) rest

theorem multi_wave_pool_reduction_soundness
    {α : Type}
    (Selected : α → Prop)
    (Pool : α → Prop) :
    ∀ (waves : List (α → Prop)),
      (∀ x : α, Selected x → Pool x) →
      (∀ Orb : α → Prop, Orb ∈ waves → (∀ y : α, Selected y → Pool y) →
        ∀ z : α, Selected z → ¬ Orb z) →
      (∀ Orb : α → Prop, Orb ∈ waves → ∀ z : α, Selected z → ¬ Orb z) →
      ∀ x : α, Selected x → applyOrbitWaves Pool waves x
  | [], hsel, _, _, x, hx => hsel x hx
  | Orb :: rest, hsel, _, hnoAll, x, hx => by
      simp only [applyOrbitWaves]
      have hsel' : ∀ y : α, Selected y → Pool y ∧ ¬ Orb y := fun y hy =>
        ⟨hsel y hy, hnoAll Orb (List.mem_cons_self ..) y hy⟩
      have hnoRest : ∀ O2 : α → Prop, O2 ∈ rest → ∀ z : α, Selected z → ¬ O2 z := fun O2 hmem =>
        hnoAll O2 (List.mem_cons_of_mem Orb hmem)
      exact multi_wave_pool_reduction_soundness Selected (fun y => Pool y ∧ ¬ Orb y) rest
        hsel' (fun O2 hmem _ => hnoRest O2 hmem) hnoRest x hx

theorem sieve_cardinality_lt_soundness
    (chosen surv need : Nat)
    (hsub : chosen ≤ surv)
    (hreq : chosen = need)
    (hlt : surv < need) :
    False := by
  omega

/-! ## 6. Constructive Syntactic Pure-RUP (`RAT = 0`) Soundness -/

abbrev Lit := Int
abbrev Clause := List Lit
abbrev CNF := List Clause

def evalLit (σ : Nat → Bool) (l : Lit) : Bool :=
  if 0 ≤ l then σ l.natAbs else !(σ l.natAbs)

def evalClause (σ : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit σ)

def evalCNF (σ : Nat → Bool) (f : CNF) : Bool :=
  f.all (evalClause σ)

def EntailsClause (f : CNF) (c : Clause) : Prop :=
  ∀ σ : Nat → Bool, evalCNF σ f = true → evalClause σ c = true

theorem unit_hint_step_soundness
    (σ : Nat → Bool) (hcl : Clause) (u : Lit)
    (hmem : evalClause σ hcl = true)
    (hrest_false : ∀ l : Lit, l ∈ hcl → l ≠ u → evalLit σ l = false) :
    evalLit σ u = true := by
  simp only [evalClause, List.any_eq_true] at hmem
  rcases hmem with ⟨l, hl_in, hl_true⟩
  by_cases heq : l = u
  · subst heq; exact hl_true
  · have hf : evalLit σ l = false := hrest_false l hl_in heq
    rw [hf] at hl_true
    contradiction

theorem rup_conflict_implies_entails
    (f : CNF) (c hcl : Clause)
    (hin : hcl ∈ f)
    (hconflict : ∀ σ : Nat → Bool, evalCNF σ f = true → evalClause σ c = false →
      ∀ l : Lit, l ∈ hcl → evalLit σ l = false) :
    EntailsClause f c := by
  intro σ hf
  cases hc : evalClause σ c with
  | true => rfl
  | false =>
      have hcl_true : evalClause σ hcl = true := by
        simp only [evalCNF] at hf
        exact List.all_eq_true.mp hf hcl hin
      simp only [evalClause, List.any_eq_true] at hcl_true
      rcases hcl_true with ⟨l, hl_in, hl_t⟩
      have hl_f : evalLit σ l = false := hconflict σ hf hc l hl_in
      rw [hl_f] at hl_t
      contradiction

inductive RupDeriv : CNF → Clause → Prop where
  | base {f : CNF} {c : Clause} : c ∈ f → RupDeriv f c
  | step {f : CNF} {c d : Clause} :
      EntailsClause f c → RupDeriv (c :: f) d → RupDeriv f d

theorem evalCNF_cons (σ : Nat → Bool) (c : Clause) (f : CNF) :
    evalCNF σ (c :: f) = (evalClause σ c && evalCNF σ f) := rfl

theorem rupDeriv_entails :
    ∀ {f : CNF} {d : Clause}, RupDeriv f d → EntailsClause f d
  | f, c, .base hmem => by
      intro σ hall
      simp only [evalCNF] at hall
      exact List.all_eq_true.mp hall c hmem
  | f, d, @RupDeriv.step _ c _ hent hrest => by
      intro σ hall
      have hc : evalClause σ c = true := hent σ hall
      have hcons : evalCNF σ (c :: f) = true := by
        rw [evalCNF_cons, hc, hall]
        rfl
      exact rupDeriv_entails hrest σ hcons

theorem syntactic_rup_empty_unsat
    (f : CNF) (hderiv : RupDeriv f []) :
    ∀ σ : Nat → Bool, evalCNF σ f = false := by
  intro σ
  cases h : evalCNF σ f with
  | false => rfl
  | true =>
      have hempty : evalClause σ [] = true := rupDeriv_entails hderiv σ h
      simp [evalClause] at hempty

/-! ## 7. `T5461` Twin-Transversal Hamming Window & Dual-Fano `k_max = 8` Split Completeness -/

theorem t5461_hamming_overlap_window
    (ov dH : Nat)
    (hpart : ov + dH = 7)
    (hov_lo : 2 ≤ ov)
    (hov_hi : ov ≤ 4) :
    3 ≤ dH ∧ dH ≤ 5 := by
  omega

theorem fano_t5461_zero_core_obstruction
    (k non5461 need : Nat)
    (hsum : k + non5461 = need)
    (hzero : non5461 = 0)
    (hub_t5461 : ¬ (9 ≤ k))
    (hneed9 : 9 ≤ need) :
    False := by
  omega

theorem fano_t5461_general_split_soundness
    (k non5461 need maxNon5461 : Nat)
    (hsum : k + non5461 = need)
    (hub_non5461 : non5461 ≤ maxNon5461)
    (hub_t5461 : ¬ (9 ≤ k))
    (hrefute : ∀ j : Nat, need - maxNon5461 ≤ j → j ≤ (if 8 ≤ need then 8 else need) → False) :
    False := by
  have hlo : need - maxNon5461 ≤ k := by omega
  have hhi : k ≤ (if 8 ≤ need then 8 else need) := by split <;> omega
  exact hrefute k hlo hhi

/-! ## 8. Finite 16-Profile `n_8 = 3` Census & `1,819 -> 1,823 / 1,857` Accounting (`decide`) -/

def choose3 (n : Nat) : Nat :=
  (n * (n - 1) * (n - 2)) / 6

def profCols : List (Nat × Nat) → Nat
  | [] => 0
  | (_, cnt) :: rest => cnt + profCols rest

def profWeight : List (Nat × Nat) → Nat
  | [] => 0
  | (w, cnt) :: rest => w * cnt + profWeight rest

def profTriples : List (Nat × Nat) → Nat
  | [] => 0
  | (w, cnt) :: rest => choose3 w * cnt + profTriples rest

def hasExactN8Eq (target : Nat) : List (Nat × Nat) → Bool
  | (8, cnt) :: rest => (cnt == target) && rest.all (fun (w, _) => decide (w < 8))
  | _ => false

def batch1Closed8N8Eq3 : List (List (Nat × Nat)) :=
  [ [(8, 3), (7, 13), (6, 2), (4, 1), (3, 1)]
  , [(8, 3), (7, 13), (6, 1), (5, 2), (3, 1)]
  , [(8, 3), (7, 13), (6, 1), (5, 1), (4, 2)]
  , [(8, 3), (7, 13), (5, 3), (4, 1)]
  , [(8, 3), (7, 12), (6, 4), (2, 1)]
  , [(8, 3), (7, 12), (6, 3), (4, 2)]
  , [(8, 3), (7, 12), (6, 3), (5, 1), (3, 1)]
  , [(8, 3), (7, 11), (6, 5), (3, 1)]
  ]

def wave2Closed4N8Eq3 : List (List (Nat × Nat)) :=
  [ [(8, 3), (7, 12), (6, 2), (5, 2), (4, 1)]
  , [(8, 3), (7, 12), (6, 1), (5, 4)]
  , [(8, 3), (7, 11), (6, 4), (5, 1), (4, 1)]
  , [(8, 3), (7, 10), (6, 6), (4, 1)]
  ]

def final4FrontierN8Eq3 : List (List (Nat × Nat)) :=
  [ [(8, 3), (7, 11), (6, 3), (5, 3)]
  , [(8, 3), (7, 10), (6, 5), (5, 2)]
  , [(8, 3), (7, 9), (6, 7), (5, 1)]
  , [(8, 3), (7, 8), (6, 9)]
  ]

def all16N8Eq3 : List (List (Nat × Nat)) :=
  batch1Closed8N8Eq3 ++ wave2Closed4N8Eq3 ++ final4FrontierN8Eq3

theorem zar14x20_w134_final4_n8eq3_accounting :
    batch1Closed8N8Eq3.length = 8 ∧
    wave2Closed4N8Eq3.length = 4 ∧
    final4FrontierN8Eq3.length = 4 ∧
    all16N8Eq3.length = 16 ∧
    all16N8Eq3.Nodup ∧
    (all16N8Eq3.all fun p =>
      hasExactN8Eq 3 p &&
      profCols p == 20 &&
      profWeight p == 134 &&
      decide (profTriples p ≤ 2 * choose3 14)) = true ∧
    1805 + 10 = 1815 ∧
    1815 + 4 = 1819 ∧
    1819 + 4 = 1823 ∧
    1857 - 1819 = 38 ∧
    1857 - 1823 = 34 ∧
    13 + 11 + 10 = 34 := by
  decide

end Zar14x20W134Final4N8Le2Closure20261212

#print axioms Zar14x20W134Final4N8Le2Closure20261212.integer_farkas_list_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.mir_int_single_pair_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.mir_int_multi_pair_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.three_col_lifted_overlap_elimination_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.four_col_orb3_overlap_domain_narrowing_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.joint_two_weight_4col_sieve_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.orb3_typeA_pigeonhole_max4
#print axioms Zar14x20W134Final4N8Le2Closure20261212.orb3_typeB_wlog_fixing
#print axioms Zar14x20W134Final4N8Le2Closure20261212.equivariant_orbit_elimination_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.multi_wave_pool_reduction_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.syntactic_rup_empty_unsat
#print axioms Zar14x20W134Final4N8Le2Closure20261212.t5461_hamming_overlap_window
#print axioms Zar14x20W134Final4N8Le2Closure20261212.fano_t5461_zero_core_obstruction
#print axioms Zar14x20W134Final4N8Le2Closure20261212.fano_t5461_general_split_soundness
#print axioms Zar14x20W134Final4N8Le2Closure20261212.zar14x20_w134_final4_n8eq3_accounting
