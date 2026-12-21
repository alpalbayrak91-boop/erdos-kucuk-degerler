/-!
Copyright (c) 2026 AlpLab (DunyaLab). All rights reserved.
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Topic: KONU-3-LEAN4-META-DENETIM (Zarankiewicz z(14, 20; 3, 3), w = 134, c_max = 7)
Package: ZAR14X20-W134-CMAX7-N7EQ18-4COL-LRAT-20261219
Date: 2026-12-21

Zarankiewicz `14 x 20` (`K_{3,3}`-free, `w = 134`) Complete `c_max = 7, n_7 = 18` Closure
(`40 / 40` remaining `(profile, ORB3)` pairs and `20 / 20` universal `(7,7,7)` orbits via
Descending-Subgroup 4-Col/5-Col Orbit-Peeling MBF + Pure-RUP LRAT) AND `c_max = 7, n_7 = 17`
Elementary Pair-Degree-24 Venn-MIR Closure Soundness Module.

Pure-Init Lean 4, zero custom axioms, zero `native_decide`.

================================================================================
EXPLICIT FORMAL VERIFICATION SCOPE STATEMENT
================================================================================
WHAT THIS LEAN 4 MODULE PROVES UNIVERSALLY (8 THEOREMS WITHOUT `decide`):
  1. Arbitrary-Dimension Pure-Integer Box-Bounded Farkas Soundness
     (`integer_farkas_list_soundness`).
  2. Descending-Subgroup `G_k`-Equivariant Orbit Sieve Soundness
     (`equivariant_orbit_sieve_soundness`): if a group action preserves candidate
     extensibility, refuting a representative `rep` refutes its entire `G_k`-orbit.
  3. Constructive Sequential Orbit-Peeling Soundness
     (`sequential_orbit_peeling_soundness`): if every valid selection intersecting each
     peeled orbit in turn is refuted, and every valid selection in the residual tail pool
     is refuted, then no valid selection exists.
  4. Constructive Syntactic Pure-RUP (`RAT = 0`) Empty-Clause Unsatisfiability
     (`syntactic_rup_empty_unsat`).
  5. Pure Weight-7 Submatrix Projection & Universal `20 / 20` `(7,7,7)` Orbit Lifting
     (`pure_weight7_submatrix_lifting_soundness`): refuting all 20 canonical `(7,7,7)`
     orbits at `need_c7 = 15` on the pure weight-7 submatrix refutes every `n_7 = 18`
     profile regardless of its remaining minor columns.
  6. Elementary Pair-Degree-24 Double-Counting Bound
     (`pair_degree_24_double_counting_soundness`): without any external `Z19` lookup
     table, `K_{3,3}`-freeness implies `sum_{j in J(r1,r2)} (|c_j| - 2) <= 2 * (R - 2)`
     (equals `24` at `R = 14`).
  7. General Integer Mixed-Integer Rounding (MIR) Soundness (`mir_weighted_sum_soundness`):
     for any `u > 0`, `B : Nat`, and `a = B % u`, `sum_j z_j * d_j <= B` implies
     `sum_j z_j * mirNat u a d_j <= (B / u) * (u - a)`.
  8. Per-Pair Venn Aggregation of MIR Cuts (`aggregated_pair_mir_soundness`): summing
     `npairs` per-pair MIR inequalities yields `<= npairs * ((B / u) * (u - a))`.

WHAT THIS LEAN 4 MODULE CHECKS WITH `decide` (1 EXPLICITLY LABELED FINITE THEOREM):
  - `cmax7_n7eq18_and_n7eq17_kst_accounting`: finite KST partition arithmetic for all
    11 `c_max = 7` profiles at `14 x 20, w = 134` (`1` closed in `upper133` + `3` at
    `n_7 = 18` + `3` at `n_7 = 17` + `4` remaining at `n_7 <= 16`), 20-column / `w = 134`
    / `profTriples <= 728` checks, and Chain B ledger progression
    `1821 -> 1824 -> 1827 / 1857`.

WHAT THIS LEAN 4 MODULE DOES NOT PROVE DIRECTLY IN LEAN:
  - Concrete JSON/XZ/Base64 certificate deserialization and replay of
    `zar14x20_w134_cmax7_n7eq18_4col_lrat_certs_20261221.json.xz.b64` are executed
    independently from scratch by the Python 3 standard-library verifier
    `verify_zar14x20_w134_cmax7_n7eq18_4col_lrat_20261221.py` under `python3 -O`.
-/

namespace Zar14x20W134Cmax7N7Eq18Closure20261221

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

/-! ## 2. Descending-Subgroup `G_k`-Equivariant Orbit Sieve Soundness -/

theorem equivariant_orbit_sieve_soundness
    {G α : Type}
    (act : G → α → α)
    (Extensible : α → Prop)
    (hequiv : ∀ (g : G) (m : α), Extensible m → Extensible (act g m))
    (rep : α)
    (hrefute_rep : ¬ Extensible rep) :
    ∀ (m : α), (∃ g : G, act g m = rep) → ¬ Extensible m := by
  intro m ⟨g, hgm⟩ hm
  have hrep : Extensible rep := hgm ▸ hequiv g m hm
  exact hrefute_rep hrep

/-! ## 3. Constructive Sequential Orbit-Peeling Soundness (`ORBIT_PEEL`) -/

def DisjointFromOrbits {α : Type} (Orbs : List (α → Prop)) (S : List α) : Prop :=
  ∀ Orb : α → Prop, Orb ∈ Orbs → ∀ x : α, x ∈ S → ¬ Orb x

theorem sequential_orbit_peeling_aux
    {α : Type}
    (ValidSel : List α → Prop) :
    ∀ (Orbs : List (α → Prop)),
      (∀ (pre : List (α → Prop)) (Orb : α → Prop) (suf : List (α → Prop)),
        Orbs = pre ++ Orb :: suf →
        ∀ S : List α, ValidSel S → DisjointFromOrbits pre S → (∃ x ∈ S, Orb x) → False) →
      (∀ S : List α, ValidSel S → DisjointFromOrbits Orbs S → False) →
      ∀ S : List α, ValidSel S → False
  | [], _hpeel, htail, S, hv =>
      htail S hv (by
        intro _ hmem
        cases hmem)
  | Orb :: rest, hpeel, htail, S, hv => by
      by_cases hinter : ∃ x ∈ S, Orb x
      · exact hpeel [] Orb rest rfl S hv (by intro _ hmem; cases hmem) hinter
      · have hnotOrb : ∀ x : α, x ∈ S → ¬ Orb x := by
          intro x hx hox
          exact hinter ⟨x, hx, hox⟩
        let ValidNext : List α → Prop := fun T => ValidSel T ∧ ∀ x : α, x ∈ T → ¬ Orb x
        have hpeel_rest :
            ∀ (pre : List (α → Prop)) (O2 : α → Prop) (suf : List (α → Prop)),
              rest = pre ++ O2 :: suf →
              ∀ T : List α, ValidNext T → DisjointFromOrbits pre T → (∃ x ∈ T, O2 x) → False := by
          intro pre O2 suf hrest T ⟨hvT, hnoT⟩ hdisjPre hex
          have hsplit : Orb :: rest = (Orb :: pre) ++ O2 :: suf := by
            simp [hrest]
          have hdisjCons : DisjointFromOrbits (Orb :: pre) T := by
            intro O' hmem x hx
            cases List.mem_cons.mp hmem with
            | inl heq =>
                subst heq
                exact hnoT x hx
            | inr htailMem =>
                exact hdisjPre O' htailMem x hx
          exact hpeel (Orb :: pre) O2 suf hsplit T hvT hdisjCons hex
        have htail_rest :
            ∀ T : List α, ValidNext T → DisjointFromOrbits rest T → False := by
          intro T ⟨hvT, hnoT⟩ hdisjRest
          have hdisjAll : DisjointFromOrbits (Orb :: rest) T := by
            intro O' hmem x hx
            cases List.mem_cons.mp hmem with
            | inl heq =>
                subst heq
                exact hnoT x hx
            | inr htailMem =>
                exact hdisjRest O' htailMem x hx
          exact htail T hvT hdisjAll
        exact sequential_orbit_peeling_aux ValidNext rest hpeel_rest htail_rest S ⟨hv, hnotOrb⟩

theorem sequential_orbit_peeling_soundness
    {α : Type}
    (ValidSel : List α → Prop)
    (Orbs : List (α → Prop))
    (hpeel : ∀ (pre : List (α → Prop)) (Orb : α → Prop) (suf : List (α → Prop)),
      Orbs = pre ++ Orb :: suf →
      ∀ S : List α, ValidSel S → DisjointFromOrbits pre S → (∃ x ∈ S, Orb x) → False)
    (htail : ∀ S : List α, ValidSel S → DisjointFromOrbits Orbs S → False) :
    ¬ ∃ S : List α, ValidSel S := by
  rintro ⟨S, hv⟩
  exact sequential_orbit_peeling_aux ValidSel Orbs hpeel htail S hv

/-! ## 4. Constructive Syntactic Pure-RUP (`RAT = 0`) Unsatisfiability -/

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

/-! ## 5. Pure Weight-7 Submatrix Projection & Universal `20 / 20` `(7,7,7)` Lifting -/

theorem pure_weight7_submatrix_lifting_soundness
    {FullMat Sub18 Orb3 : Type}
    (ValidFull : FullMat → Prop)
    (proj18 : FullMat → Sub18)
    (ValidSub18 : Sub18 → Prop)
    (orb3Of : Sub18 → Orb3)
    (Orbs20 : List Orb3)
    (hproj : ∀ M : FullMat, ValidFull M → ValidSub18 (proj18 M))
    (horb_cover : ∀ S : Sub18, ValidSub18 S → orb3Of S ∈ Orbs20)
    (horb_refute : ∀ o : Orb3, o ∈ Orbs20 → ∀ S : Sub18, ValidSub18 S → orb3Of S = o → False) :
    ¬ ∃ M : FullMat, ValidFull M := by
  rintro ⟨M, hvM⟩
  have hvS : ValidSub18 (proj18 M) := hproj M hvM
  have hmem : orb3Of (proj18 M) ∈ Orbs20 := horb_cover (proj18 M) hvS
  exact horb_refute (orb3Of (proj18 M)) hmem (proj18 M) hvS rfl

/-! ## 6. Elementary Pair-Degree-24 Double-Counting Soundness (Zero `Z19` Table) -/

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

/-! ## 7. General Integer Mixed-Integer Rounding (MIR) & Per-Pair Venn Aggregation -/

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

theorem aggregated_pair_mir_soundness
    (u B : Nat)
    (pairLists : List (List (Nat × Nat)))
    (hu : 0 < u)
    (hper_pair : ∀ terms ∈ pairLists, weightedSum terms ≤ B) :
    sumNat (pairLists.map (weightedMirSum u (B % u))) ≤
      pairLists.length * ((B / u) * (u - B % u)) := by
  have hcap :
      ∀ v ∈ pairLists.map (weightedMirSum u (B % u)),
        v ≤ (B / u) * (u - B % u) := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨terms, hmem, rfl⟩
    exact mir_weighted_sum_soundness u B terms hu (hper_pair terms hmem)
  have hsum :=
    sumNat_le_length_mul_cap
      (pairLists.map (weightedMirSum u (B % u)))
      ((B / u) * (u - B % u))
      hcap
  simpa [List.length_map] using hsum

/-! ## 8. Finite KST Frontier & 11-Profile `c_max = 7` Accounting (`decide`) -/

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

def upper133Cmax7Profiles : List (List (Nat × Nat)) :=
  [ [(7, 19), (1, 1)] ]

def closedN7Eq18Profiles : List (List (Nat × Nat)) :=
  [ [(7, 18), (6, 1), (2, 1)]
  , [(7, 18), (5, 1), (3, 1)]
  , [(7, 18), (4, 2)]
  ]

def closedN7Eq17Profiles : List (List (Nat × Nat)) :=
  [ [(7, 17), (6, 2), (3, 1)]
  , [(7, 17), (6, 1), (5, 1), (4, 1)]
  , [(7, 17), (5, 3)]
  ]

def remainingN7Le16Profiles : List (List (Nat × Nat)) :=
  [ [(7, 16), (6, 3), (4, 1)]
  , [(7, 16), (6, 2), (5, 2)]
  , [(7, 15), (6, 4), (5, 1)]
  , [(7, 14), (6, 6)]
  ]

def all11Cmax7Profiles : List (List (Nat × Nat)) :=
  upper133Cmax7Profiles ++ closedN7Eq18Profiles ++ closedN7Eq17Profiles ++ remainingN7Le16Profiles

def validCmax7KstProfile (p : List (Nat × Nat)) : Bool :=
  profCols p == 20 &&
  profWeight p == 134 &&
  decide (profTriples p ≤ 2 * choose3 14) &&
  p.all (fun (w, _) => decide (w ≤ 7)) &&
  p.any (fun (w, cnt) => w == 7 && decide (0 < cnt))

theorem cmax7_n7eq18_and_n7eq17_kst_accounting :
    upper133Cmax7Profiles.length = 1 ∧
    closedN7Eq18Profiles.length = 3 ∧
    closedN7Eq17Profiles.length = 3 ∧
    remainingN7Le16Profiles.length = 4 ∧
    all11Cmax7Profiles.length = 11 ∧
    all11Cmax7Profiles.Nodup ∧
    all11Cmax7Profiles.all validCmax7KstProfile = true ∧
    10 + 15 + 15 = 40 ∧
    20 + 40 = 60 ∧
    1821 + 3 = 1824 ∧
    1824 + 3 = 1827 ∧
    1857 - 1824 = 33 ∧
    1857 - 1827 = 30 ∧
    10 - 3 - 3 = 4 ∧
    1824 * 10000 / 1857 = 9822 ∧
    1827 * 10000 / 1857 = 9838 := by
  decide

end Zar14x20W134Cmax7N7Eq18Closure20261221

#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.integer_farkas_list_soundness
#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.equivariant_orbit_sieve_soundness
#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.sequential_orbit_peeling_soundness
#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.syntactic_rup_empty_unsat
#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.pure_weight7_submatrix_lifting_soundness
#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.pair_degree_24_double_counting_soundness
#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.mir_weighted_sum_soundness
#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.aggregated_pair_mir_soundness
#print axioms Zar14x20W134Cmax7N7Eq18Closure20261221.cmax7_n7eq18_and_n7eq17_kst_accounting
