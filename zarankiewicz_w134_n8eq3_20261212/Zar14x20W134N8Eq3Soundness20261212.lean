/-!
Copyright (c) 2026 AlpLab (DunyaLab). All rights reserved.
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Topic: KONU-4-ONCU-ARGE-VITRIN (Zarankiewicz 14x20, w = 134, parent BLG-OM-9EB3A866)
Date: 2026-12-12

Zarankiewicz `14 x 20` (`K_{3,3}`-free, `w = 134`) `n_8 = 3` Frontier Closure Soundness Module
(Closing 8/16 Open `n_8 = 3` Profiles: 1,805 / 1,857 -> 1,813 / 1,857 Strict, 1,815 / 1,857 Reconciled).

Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), zero `sorry`, zero `native_decide`,
zero custom axioms, zero ASCII-36 bytes.

================================================================================
EXPLICIT FORMAL VERIFICATION SCOPE STATEMENT
================================================================================
WHAT THIS LEAN 4 MODULE PROVES:
  1. Universal Pure-Integer Farkas Soundness (`integer_farkas_list_soundness` and
     `integer_farkas_unbounded_soundness`): for arbitrary dimension `n`, any bounded
     (`0 <= x <= u`) or non-negative (`0 <= x`) integer system satisfying a non-negative
     dual linear inequality combination with non-negative column sums (`lhs >= 0`) and
     strictly negative right-hand side (`baseRhs + yu . u < 0`) is unsatisfiable (`False`).
  2. Universal Mixed-Integer Rounding (`mir_int`) Pair-Degree Cut Soundness
     (`mir_int_single_pair_soundness` and `mir_int_multi_pair_soundness`): for any modulus
     `u > 0`, slack capacity `scap`, remainder `a = scap % u`, and non-negative integer
     pair-covering multiplicities `z` satisfying `sum_j d_j * z_j <= scap`, replacing each
     degree-excess coefficient `d_j` by `mirTerm u a d_j = (d_j / u) * (u - a) + max(0, d_j % u - a)`
     rigorously satisfies `sum_j mirTerm u a d_j * z_j <= (scap / u) * (u - a)` on one row-pair
     and `<= npairs * (scap / u) * (u - a)` summed across `npairs` row-pairs.
  3. Inductive 2-Column Fixed-Point Overlap-Domain Narrowing (`two_col_fp_step_soundness`
     and `two_col_fp_empty_refutes`): eliminating refuted overlaps one step at a time
     soundly narrows admissible pairwise overlap sets; reaching `[]` refutes the profile.
  4. `ORB3[3]` Type-A (`orbit(1231)`) Pigeonhole Bound & Transitive Type-B (`3277`) Fixing
     (`orb3_typeA_pigeonhole_max4` and `orb3_typeB_wlog_fixing`): `5 * nA <= 24` forces
     `nA <= 4`, so `n7 >= 5` forces `nB >= 1`, justifying equivariant WLOG fixing of `3277`.
  5. Equivariant Orbit-Sieve Soundness (`equivariant_orbit_elimination_soundness` and
     `reduced_pool_stays_invariant`), Constructive Syntactic Pure-RUP (`RAT = 0`)
     Empty-Clause Unsatisfiability (`unit_hint_step_soundness`, `rupDeriv_entails`,
     `syntactic_rup_empty_unsat`), and Fano `T5461` (`k_max = 8`) Split Completeness
     (`fano_t5461_general_split_soundness`).
  6. Exact KST Profile Arithmetic & Closure Accounting (`zar14x20_w134_n8eq3_batch8_accounting`):
     kernel-checked (`decide`, zero `native_decide`) degree-sum (`20` cols, `w = 134`),
     KST triple budget (`sum C(c_j, 3) <= 728`), `Nodup` disjointness across all 16 `n_8 = 3`
     profiles (`8` closed + `8` remaining) and 2 reconciled `d79` `n_8 = 4` profiles, and
     frontier arithmetic (`1805 + 8 = 1813`, `1857 - 1813 = 44`; reconciled `1815 / 1857`,
     `42 = 8 + 13 + 11 + 10` remaining).

WHAT THIS LEAN 4 MODULE DOES NOT PROVE DIRECTLY IN LEAN:
  - It does NOT deserialize or replay the external compressed certificate bundle
    `zar14x20_w134_n8eq3_certs_20261212.json.xz` (concrete LP constraint matrices,
    14-row bitmask incidence enumeration, 30-orbit `(8,8,8)` Venn generation, or raw
    LRAT text strings) inside the Lean kernel. Those finite certificate instances are
    rebuilt from scratch and checked independently by the zero-dependency Python 3
    stdlib verifier `verify_zar14x20_w134_n8eq3_20261212.py` under `python3 -O`.
-/

namespace Zar14x20W134N8Eq3Soundness20261212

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

/-! ## 3. Inductive 2-Column Fixed-Point Overlap-Domain Narrowing -/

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

/-! ## 4. `ORB3[3]` Type-A (`orbit(1231)`) Pigeonhole Bound (`n_A <= 4`) & Transitive Type-B Fixing -/

theorem orb3_typeA_pigeonhole_max4
    (nA nB n7 : Nat)
    (hpart : nA + nB = n7)
    (hpair01_cap : 5 * nA ≤ 24)
    (hn7 : 5 ≤ n7) :
    nA ≤ 4 ∧ 1 ≤ nB := by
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

/-! ## 5. Equivariant Orbit-Sieve & Constructive Pure-RUP (`RAT = 0`) Soundness -/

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

/-! ## 6. General Fano `T5461` (`k_max = 8`) + `max_non5461` Split Completeness -/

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

/-! ## 7. Exact 16-Profile `n_8 = 3` Census & 1,813 / 1,857 (1,815 Reconciled) Accounting -/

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

def closed8N8Eq3 : List (List (Nat × Nat)) :=
  [ [(8, 3), (7, 13), (6, 2), (4, 1), (3, 1)]
  , [(8, 3), (7, 13), (6, 1), (5, 2), (3, 1)]
  , [(8, 3), (7, 13), (6, 1), (5, 1), (4, 2)]
  , [(8, 3), (7, 13), (5, 3), (4, 1)]
  , [(8, 3), (7, 12), (6, 4), (2, 1)]
  , [(8, 3), (7, 12), (6, 3), (4, 2)]
  , [(8, 3), (7, 12), (6, 3), (5, 1), (3, 1)]
  , [(8, 3), (7, 11), (6, 5), (3, 1)]
  ]

def remaining8OpenN8Eq3 : List (List (Nat × Nat)) :=
  [ [(8, 3), (7, 12), (6, 2), (5, 2), (4, 1)]
  , [(8, 3), (7, 12), (6, 1), (5, 4)]
  , [(8, 3), (7, 11), (6, 4), (5, 1), (4, 1)]
  , [(8, 3), (7, 11), (6, 3), (5, 3)]
  , [(8, 3), (7, 10), (6, 6), (4, 1)]
  , [(8, 3), (7, 10), (6, 5), (5, 2)]
  , [(8, 3), (7, 9), (6, 7), (5, 1)]
  , [(8, 3), (7, 8), (6, 9)]
  ]

def all16OpenN8Eq3 : List (List (Nat × Nat)) :=
  closed8N8Eq3 ++ remaining8OpenN8Eq3

def reconciled2D79N8Eq4 : List (List (Nat × Nat)) :=
  [ [(8, 4), (7, 11), (6, 2), (5, 1), (4, 2)]
  , [(8, 4), (7, 11), (6, 2), (5, 2), (3, 1)]
  ]

theorem zar14x20_w134_n8eq3_batch8_accounting :
    closed8N8Eq3.length = 8 ∧
    remaining8OpenN8Eq3.length = 8 ∧
    all16OpenN8Eq3.length = 16 ∧
    all16OpenN8Eq3.Nodup ∧
    reconciled2D79N8Eq4.length = 2 ∧
    reconciled2D79N8Eq4.Nodup ∧
    (all16OpenN8Eq3.all fun p =>
      hasExactN8Eq 3 p &&
      profCols p == 20 &&
      profWeight p == 134 &&
      decide (profTriples p ≤ 2 * choose3 14)) = true ∧
    (reconciled2D79N8Eq4.all fun p =>
      hasExactN8Eq 4 p &&
      profCols p == 20 &&
      profWeight p == 134 &&
      decide (profTriples p ≤ 2 * choose3 14)) = true ∧
    1805 + 8 = 1813 ∧
    1857 - 1813 = 44 ∧
    1805 + 2 + 8 = 1815 ∧
    1857 - 1815 = 42 ∧
    8 + 13 + 11 + 10 = 42 := by
  decide

end Zar14x20W134N8Eq3Soundness20261212

#print axioms Zar14x20W134N8Eq3Soundness20261212.integer_farkas_list_soundness
#print axioms Zar14x20W134N8Eq3Soundness20261212.mir_int_single_pair_soundness
#print axioms Zar14x20W134N8Eq3Soundness20261212.mir_int_multi_pair_soundness
#print axioms Zar14x20W134N8Eq3Soundness20261212.two_col_fp_empty_refutes
#print axioms Zar14x20W134N8Eq3Soundness20261212.orb3_typeB_wlog_fixing
#print axioms Zar14x20W134N8Eq3Soundness20261212.equivariant_orbit_elimination_soundness
#print axioms Zar14x20W134N8Eq3Soundness20261212.syntactic_rup_empty_unsat
#print axioms Zar14x20W134N8Eq3Soundness20261212.zar14x20_w134_n8eq3_batch8_accounting
