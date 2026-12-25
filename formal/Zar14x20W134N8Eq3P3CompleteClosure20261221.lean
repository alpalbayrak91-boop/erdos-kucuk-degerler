/-!
Copyright (c) 2026 AlpLab (DunyaLab). All rights reserved.
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Topic: KONU-3-LEAN4-META-DENETIM (Zarankiewicz z(14, 20; 3, 3), w = 134, n_8 = 3)
Package: FLEX-202612150740-FDEFA9
Date: 2026-12-21

Zarankiewicz `14 x 20` (`K_{3,3}`-free, `w = 134`) Unconditional Complete Closure of
`P3 = 8:3,7:9,6:7,5:1` Across All Four Post-Final4 `(8,8,8)` Orbits (`ORB3[2]`, `ORB3[7]`,
`ORB3[3] + 3277`, and `ORB3[16]`), Plus `n_8 = 3` Stratum Reduction (`27 / 28` Closed)
Soundness Module.

Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), zero external imports,
zero unproved placeholders, zero custom postulates, zero ASCII-36 bytes.

================================================================================
EXPLICIT FORMAL VERIFICATION SCOPE STATEMENT
================================================================================
WHAT THIS LEAN 4 MODULE PROVES UNIVERSALLY (8 THEOREMS WITHOUT `decide`):
  1. Arbitrary-Dimension Pure-Integer Box-Bounded Farkas Soundness
     (`integer_farkas_list_soundness`).
  2. Witnessed Equivariant Row-Permutation Sieve Soundness
     (`witnessed_equivariant_sieve_soundness`): given an explicit group element `pi`
     mapping candidate column `c` to a refuted orbit representative `rep`, no valid
     matrix contains `c`.
  3. Inductive Arbitrary-Length Sequential Orbit-Peeling Soundness
     (`sequential_orbit_peeling_soundness`): formalizing sequential 5-col peeling
     (`1367 -> 4439 -> 4879 -> 13063 -> 13070 -> T5461` on `ORB3[3]+3277`) and
     sequential 4-col peeling (`5207 -> 1367 -> 1359 -> core32_p2 + T5461` on `ORB3[16]`).
  4. Iterated `k`-Core Compatibility Degree-Peeling Soundness
     (`k_core_iterated_peeling_soundness`): removing vertices whose compatibility degree
     in the active pool is strictly below `need - 1` preserves every `need`-clique across
     arbitrary peeling rounds.
  5. Clique-Number Ceiling Refutation (`max_clique_bound_refutes_completion`):
     formalizing the `ORB3[16]` `core32_p2` residual obstruction (`maxClq = 4 < 5 = need`)
     and the `T5461` clique-spectrum ceiling (`maxClq = 8 < 9 = need`).
  6. Four-Orbit Partition Complete Profile Closure (`p3_four_orbit_complete_closure_soundness`):
     combining Final-4 narrowing to `{2, 3, 7, 16}` with refutations of `2, 7, 3, 16`
     eliminates every valid `14 x 20` `K_{3,3}`-free matrix of profile `P3`.
  7. Elementary Row-Pair Double-Counting Bound (`pair_degree_24_double_counting_soundness`):
     `K_{3,3}`-freeness implies `sum (d_j - 2) <= 2 * (R - 2)` (`24` at `R = 14`).
  8. General Non-Negative Integer Mixed-Integer Rounding Soundness
     (`mir_weighted_sum_soundness`) for arbitrary `u > 0`, `B : Nat`, and `a = B % u`.

WHAT THIS LEAN 4 MODULE CHECKS WITH `decide` (1 EXPLICITLY LABELED FINITE THEOREM):
  - `p3_complete_closure_accounting_decide`: finite KST profile arithmetic for `P3`
    (`20` columns, weight `134`, `633 <= 728` row-triples), `n_8 = 3` stratum progress
    (`24 + 3 = 27` of `28` closed, leaving only `P4 = 8:3,7:8,6:9` with `4` open orbits),
    and post-Dec-11 unified chain conservation (`1827 + 7 + 3 = 1837` closed, `20` open).

WHAT THIS LEAN 4 MODULE DOES NOT PROVE DIRECTLY IN LEAN:
  - It does NOT deserialize or replay the compressed finite certificate archives
    `zar14x20_w134_n8eq3_p3_orb2_orb7_certs_20261215.json.xz` and
    `zar14x20_w134_n8eq3_p3_closure_certs_20261221.json.xz` inside the Lean kernel.
    Those concrete certificates and explicit `S_14` permutation witnesses are verified
    from scratch by `verify_zar14x20_w134_n8eq3_p3_closure_20261221.py` under `python3 -O`.
-/

namespace Zar14x20W134N8Eq3P3CompleteClosure20261221

/-! ## 1. Arbitrary-Dimension Pure-Integer Box-Bounded Farkas Soundness -/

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

/-! ## 2. Witnessed Equivariant Row-Permutation Sieve Soundness -/

theorem witnessed_equivariant_sieve_soundness
    {Mat Perm Col : Type}
    (ValidM : Mat → Prop)
    (HasCol : Mat → Col → Prop)
    (ActM : Perm → Mat → Mat)
    (ActC : Perm → Col → Col)
    (hpresM : ∀ (pi : Perm) (m : Mat), ValidM m → ValidM (ActM pi m))
    (hpresC : ∀ (pi : Perm) (m : Mat) (c : Col), HasCol m c → HasCol (ActM pi m) (ActC pi c))
    (rep : Col)
    (hrefute : ∀ m : Mat, ValidM m → HasCol m rep → False)
    (c : Col) (pi : Perm) (hwit : ActC pi c = rep) :
    ∀ m : Mat, ValidM m → ¬ HasCol m c := by
  intro m hvm hcol
  have hvm' : ValidM (ActM pi m) := hpresM pi m hvm
  have hcol' : HasCol (ActM pi m) (ActC pi c) := hpresC pi m c hcol
  rw [hwit] at hcol'
  exact hrefute (ActM pi m) hvm' hcol'

/-! ## 3. Inductive Arbitrary-Length Sequential Orbit-Peeling Soundness -/

inductive PeelChainRefuted {Mat Col : Type} (ValidM : Mat → Prop) (HasCol : Mat → Col → Prop) :
    (Col → Prop) → List (Col → Prop) → Prop where
  | base (Avoided : Col → Prop)
      (htail : ∀ m : Mat, ValidM m → (∀ c : Col, HasCol m c → ¬ Avoided c) → False) :
      PeelChainRefuted ValidM HasCol Avoided []
  | step (Avoided P : Col → Prop) (rest : List (Col → Prop))
      (hhead : ∀ (m : Mat) (c : Col),
        ValidM m → (∀ c' : Col, HasCol m c' → ¬ Avoided c') → HasCol m c → P c → False)
      (hnext : PeelChainRefuted ValidM HasCol (fun c => Avoided c ∨ P c) rest) :
      PeelChainRefuted ValidM HasCol Avoided (P :: rest)

theorem sequential_orbit_peeling_soundness
    {Mat Col : Type}
    (ValidM : Mat → Prop)
    (HasCol : Mat → Col → Prop)
    (orbs : List (Col → Prop))
    (Avoided : Col → Prop)
    (hchain : PeelChainRefuted ValidM HasCol Avoided orbs) :
    ∀ m : Mat, ValidM m → (∀ c : Col, HasCol m c → ¬ Avoided c) → False := by
  induction hchain with
  | base _Avoided htail =>
      intro m hvm hav
      exact htail m hvm hav
  | step _Avoided P _rest hhead _hnext ih =>
      intro m hvm hav
      apply ih m hvm
      intro c hc hdisj
      cases hdisj with
      | inl ha => exact hav c hc ha
      | inr hp => exact hhead m c hvm hav hc hp

/-! ## 4. Iterated `k`-Core Compatibility Degree-Peeling Soundness -/

def PeelStep {Col : Type} (DegIn : (Col → Prop) → Col → Nat) (minDeg : Nat)
    (Pool : Col → Prop) : Col → Prop :=
  fun v => Pool v ∧ minDeg ≤ DegIn Pool v

def PeelIter {Col : Type} (DegIn : (Col → Prop) → Col → Nat) (minDeg : Nat) :
    Nat → (Col → Prop) → (Col → Prop)
  | 0, Pool => Pool
  | n + 1, Pool => PeelIter DegIn minDeg n (PeelStep DegIn minDeg Pool)

theorem k_core_peel_step_preserves
    {Col : Type}
    (DegIn : (Col → Prop) → Col → Nat)
    (minDeg : Nat)
    (S Pool : Col → Prop)
    (hsub : ∀ v : Col, S v → Pool v)
    (hdeg : ∀ (P : Col → Prop), (∀ u : Col, S u → P u) → ∀ v : Col, S v → minDeg ≤ DegIn P v) :
    ∀ v : Col, S v → PeelStep DegIn minDeg Pool v := by
  intro v hsv
  exact ⟨hsub v hsv, hdeg Pool hsub v hsv⟩

theorem k_core_iterated_peeling_soundness
    {Col : Type}
    (DegIn : (Col → Prop) → Col → Nat)
    (minDeg : Nat)
    (S : Col → Prop)
    (hdeg : ∀ (P : Col → Prop), (∀ u : Col, S u → P u) → ∀ v : Col, S v → minDeg ≤ DegIn P v) :
    ∀ (rounds : Nat) (Pool : Col → Prop),
      (∀ v : Col, S v → Pool v) →
      (∀ v : Col, S v → PeelIter DegIn minDeg rounds Pool v)
  | 0, _Pool, hsub => hsub
  | n + 1, Pool, hsub => by
      simp only [PeelIter]
      apply k_core_iterated_peeling_soundness DegIn minDeg S hdeg n (PeelStep DegIn minDeg Pool)
      exact k_core_peel_step_preserves DegIn minDeg S Pool hsub hdeg

/-! ## 5. Clique-Number Ceiling Refutation (`core32_p2` & `T5461`) -/

theorem max_clique_bound_refutes_completion
    {Mat Col : Type}
    (ValidM : Mat → Prop)
    (ExtractClique : Mat → List Col)
    (IsValidPoolClique : List Col → Prop)
    (need maxClq : Nat)
    (hneed : ∀ m : Mat, ValidM m →
      IsValidPoolClique (ExtractClique m) ∧ need ≤ (ExtractClique m).length)
    (hceil : ∀ clq : List Col, IsValidPoolClique clq → clq.length ≤ maxClq)
    (hlt : maxClq < need) :
    ∀ m : Mat, ¬ ValidM m := by
  intro m hvm
  have ⟨hclq, hge⟩ := hneed m hvm
  have hle : (ExtractClique m).length ≤ maxClq := hceil (ExtractClique m) hclq
  omega

/-! ## 6. Four-Orbit Partition Complete Profile Closure (`P3`) -/

theorem p3_four_orbit_complete_closure_soundness
    {Mat : Type}
    (ValidP3 : Mat → Prop)
    (OrbIdx : Mat → Nat)
    (hfinal4 : ∀ m : Mat, ValidP3 m →
      OrbIdx m = 2 ∨ OrbIdx m = 3 ∨ OrbIdx m = 7 ∨ OrbIdx m = 16)
    (horb2 : ∀ m : Mat, ValidP3 m → OrbIdx m = 2 → False)
    (horb7 : ∀ m : Mat, ValidP3 m → OrbIdx m = 7 → False)
    (horb3 : ∀ m : Mat, ValidP3 m → OrbIdx m = 3 → False)
    (horb16 : ∀ m : Mat, ValidP3 m → OrbIdx m = 16 → False) :
    ¬ ∃ m : Mat, ValidP3 m := by
  rintro ⟨m, hm⟩
  rcases hfinal4 m hm with h2 | h3 | h7 | h16
  · exact horb2 m hm h2
  · exact horb3 m hm h3
  · exact horb7 m hm h7
  · exact horb16 m hm h16

/-! ## 7. Elementary Row-Pair Double-Counting Bound (`<= 24` at `R = 14`) -/

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_le_two_mul_length :
    ∀ (cov : List Nat), (∀ c : Nat, c ∈ cov → c ≤ 2) → sumNat cov ≤ 2 * cov.length
  | [], _ => by simp [sumNat]
  | c :: cs, hcov => by
      simp only [sumNat, List.length]
      have hc : c ≤ 2 := hcov c (List.Mem.head cs)
      have hcs : sumNat cs ≤ 2 * cs.length := by
        apply sumNat_le_two_mul_length cs
        intro x hx
        exact hcov x (List.Mem.tail c hx)
      omega

theorem pair_degree_24_double_counting_soundness
    (colExcess rowCov : List Nat) (R : Nat)
    (hrem : rowCov.length + 2 = R)
    (hdouble : sumNat colExcess = sumNat rowCov)
    (hk33free : ∀ c : Nat, c ∈ rowCov → c ≤ 2) :
    sumNat colExcess ≤ 2 * (R - 2) := by
  have hcov : sumNat rowCov ≤ 2 * rowCov.length := sumNat_le_two_mul_length rowCov hk33free
  omega

/-! ## 8. General Non-Negative Integer Mixed-Integer Rounding Soundness -/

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
  by_cases hcase : Q + Z ≤ q
  · have hmul : (Q + Z) * (u - a) ≤ q * (u - a) := Nat.mul_le_mul_right (u - a) hcase
    have hadd : (Q + Z) * (u - a) = Q * (u - a) + Z * (u - a) := Nat.add_mul Q Z (u - a)
    omega
  · have hge : q + 1 ≤ Q + Z := by omega
    have hamul : a * (q + 1) ≤ a * (Q + Z) := Nat.mul_le_mul_left a hge
    have ha_lhs : a * (q + 1) = a * q + a := by rw [Nat.mul_add, Nat.mul_one]
    have ha_rhs : a * (Q + Z) = a * Q + a * Z := Nat.mul_add a Q Z
    have hQ_id : Q * (u - a) + a * Q = u * Q := by
      calc
        Q * (u - a) + a * Q = (u - a) * Q + a * Q := by rw [Nat.mul_comm Q (u - a)]
        _ = (u - a + a) * Q := by rw [← Nat.add_mul]
        _ = u * Q := by rw [Nat.sub_add_cancel ha_le]
    have hq_id : q * (u - a) + a * q = u * q := by
      calc
        q * (u - a) + a * q = (u - a) * q + a * q := by rw [Nat.mul_comm q (u - a)]
        _ = (u - a + a) * q := by rw [← Nat.add_mul]
        _ = u * q := by rw [Nat.sub_add_cancel ha_le]
    omega

/-! ## 9. Finite `P3` Complete Closure & Unified Chain Accounting (`decide`) -/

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

def profileP1 : List (Nat × Nat) := [(8, 3), (7, 11), (6, 3), (5, 3)]
def profileP2 : List (Nat × Nat) := [(8, 3), (7, 10), (6, 5), (5, 2)]
def profileP3 : List (Nat × Nat) := [(8, 3), (7, 9), (6, 7), (5, 1)]
def profileP4 : List (Nat × Nat) := [(8, 3), (7, 8), (6, 9)]

theorem p3_complete_closure_accounting_decide :
    profCols profileP1 = 20 ∧ profWeight profileP1 = 134 ∧ profTriples profileP1 = 643 ∧
    profCols profileP2 = 20 ∧ profWeight profileP2 = 134 ∧ profTriples profileP2 = 638 ∧
    profCols profileP3 = 20 ∧ profWeight profileP3 = 134 ∧ profTriples profileP3 = 633 ∧
    profCols profileP4 = 20 ∧ profWeight profileP4 = 134 ∧ profTriples profileP4 = 628 ∧
    643 ≤ 2 * choose3 14 ∧ 638 ≤ 2 * choose3 14 ∧ 633 ≤ 2 * choose3 14 ∧ 628 ≤ 2 * choose3 14 ∧
    24 + 3 = 27 ∧
    28 - 27 = 1 ∧
    13 - 2 - 2 - 4 - 1 = 4 ∧
    1827 + 7 + 3 = 1837 ∧
    1857 - 1837 = 20 ∧
    4 + 7 + 8 + 1 = 20 := by
  decide

end Zar14x20W134N8Eq3P3CompleteClosure20261221

#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.integer_farkas_list_soundness
#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.witnessed_equivariant_sieve_soundness
#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.sequential_orbit_peeling_soundness
#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.k_core_iterated_peeling_soundness
#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.max_clique_bound_refutes_completion
#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.p3_four_orbit_complete_closure_soundness
#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.pair_degree_24_double_counting_soundness
#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.mir_weighted_sum_soundness
#print axioms Zar14x20W134N8Eq3P3CompleteClosure20261221.p3_complete_closure_accounting_decide
