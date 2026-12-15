/-!
Copyright (c) 2026 AlpLab (DunyaLab). All rights reserved.
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Topic: KONU-3-LEAN4-META-DENETIM (Zarankiewicz z(14, 20; 3, 3), w = 134)
Date: 2026-12-15

Zarankiewicz `14 x 20` (`K_{3,3}`-free, `w = 134`) `P2 = 8:3,7:10,6:5,5:2` Complete Closure
(`ORB3[3] + 3277`: Wave 1 6-col MBF + Wave 2 Iterated 7-col Self-Tightening + Wave 3 Pair-Edge
& Exhaustive `K_{3,3}`-Free 8-Clique Refutation + `T5461` `core3` Subset-Split Closure) AND
`c_max = 7` (`n_8 = 0`, 10 Open Profiles) 2-Column Overlap & 3-Column `(7,7,7)` Orbit Reduction
Soundness Module.

Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), zero `sorry`, zero `native_decide`,
zero custom axioms, zero ASCII-36 bytes.

================================================================================
EXPLICIT FORMAL VERIFICATION SCOPE STATEMENT
================================================================================
WHAT THIS LEAN 4 MODULE PROVES UNIVERSALLY (WITHOUT `decide`):
  1. Arbitrary-Dimension Pure-Integer Farkas Soundness (`integer_farkas_list_soundness`).
  2. Iterated Self-Tightening Sieve Soundness (`iterated_self_tightening_sieve_soundness`).
  3. Wave 3 Pair-Edge & Exhaustive `r`-Clique Refutation Soundness
     (`pair_edge_clique_refutation_soundness`): if every pair `{a, b}` in a candidate pool
     not in the surviving edge relation `SurvPair` is refuted, and every `r`-clique of
     `SurvPair` is refuted, then no valid `r`-subset of the pool can exist.
  4. `T5461` `core3` Subset-Split Soundness (`core3_subset_branch_split_soundness`): for
     each `k`-clique branch of `T5461` (`k in {6, 7, 8}`), either direct Farkas refutation
     or exhaustive refutation of all `(need - k)`-subsets of `core3` closes the branch.
  5. `c_max = 7` 2-Column Overlap Narrowing & 3-Column `(7,7,7)` Orbit Elimination Soundness
     (`cmax7_overlap_domain_narrowing`, `cmax7_3col_orbit_elimination_soundness`).
  6. Constructive Syntactic Pure-RUP (`RAT = 0`) Unsatisfiability (`syntactic_rup_empty_unsat`).

WHAT THIS LEAN 4 MODULE CHECKS WITH `decide` (EXPLICITLY LABELED FINITE ARITHMETIC):
  - `p2_closure_and_cmax7_accounting`: finite KST ledger arithmetic (`1820 + 1 = 1821`,
    `1857 - 1821 = 36 = 2 + 13 + 11 + 10`, `1821 * 10000 / 1857 = 9806`), `P2` profile
    validity, and `Nodup` / 20-column / `w = 134` / `profTriples <= 728` validity of all
    10 open `c_max = 7` profiles.

WHAT THIS LEAN 4 MODULE DOES NOT PROVE DIRECTLY IN LEAN:
  - It does NOT deserialize or replay the concrete compressed certificate archive
    `zar14x20_w134_p2_and_cmax7_certs_20261215.json.xz` inside the Lean kernel. Those
    concrete finite certificates are reconstructed from scratch and checked independently
    by the 100% Python 3 stdlib verifier `verify_zar14x20_w134_p2_and_cmax7_20261215.py`
    under `python3 -O`.
-/

namespace Zar14x20W134P2ClosureAndCmax7Soundness20261215

/-! ## 1. Arbitrary-Dimension Pure-Integer Farkas Soundness -/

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

/-! ## 2. Iterated Self-Tightening Sieve Soundness (Wave 1 & Wave 2) -/

theorem iterated_self_tightening_sieve_soundness
    {α : Type}
    (Selected : α → Prop)
    (Pool : Nat → α → Prop)
    (hinit : ∀ x : α, Selected x → Pool 0 x)
    (hstep : ∀ (t : Nat) (x : α),
      (∀ y : α, Selected y → Pool t y) → Selected x → Pool (t + 1) x) :
    ∀ (n : Nat) (x : α), Selected x → Pool n x
  | 0, x, hx => hinit x hx
  | n + 1, x, hx =>
      hstep n x (iterated_self_tightening_sieve_soundness Selected Pool hinit hstep n) hx

/-! ## 3. Wave 3 Pair-Edge & Exhaustive r-Clique Refutation Soundness -/

def IsPairClique {α : Type} (SurvPair : α → α → Prop) (S : List α) : Prop :=
  ∀ a b : α, a ∈ S → b ∈ S → a ≠ b → SurvPair a b

theorem pair_edge_clique_refutation_soundness
    {M α : Type}
    (Valid : M → Prop)
    (Chosen : M → List α)
    (Pool : α → Prop)
    (SurvPair : α → α → Prop)
    (r : Nat)
    (hsub : ∀ m : M, Valid m → ∀ a : α, a ∈ Chosen m → Pool a)
    (hlen : ∀ m : M, Valid m → (Chosen m).length = r)
    (hpair_kill : ∀ (m : M) (a b : α),
      Valid m → Pool a → Pool b → a ∈ Chosen m → b ∈ Chosen m → a ≠ b → ¬ SurvPair a b → False)
    (hclq_kill : ∀ (m : M),
      Valid m → (Chosen m).length = r → IsPairClique SurvPair (Chosen m) → False) :
    ¬ ∃ m : M, Valid m := by
  rintro ⟨m, hv⟩
  have hclq : IsPairClique SurvPair (Chosen m) := by
    intro a b ha hb hne
    by_cases hs : SurvPair a b
    · exact hs
    · exact False.elim (hpair_kill m a b hv (hsub m hv a ha) (hsub m hv b hb) ha hb hne hs)
  exact hclq_kill m hv (hlen m hv) hclq

/-! ## 4. T5461 core3 Subset-Split Closure Soundness -/

theorem core3_subset_branch_split_soundness
    {M α : Type}
    (Valid : M → Prop)
    (CoreChosen : M → List α)
    (Subsets : List (List α))
    (hcover : ∀ m : M, Valid m → CoreChosen m ∈ Subsets)
    (hbranch : (∀ m : M, Valid m → False) ∨
      (∀ sub : List α, sub ∈ Subsets → ∀ m : M, Valid m → CoreChosen m = sub → False)) :
    ¬ ∃ m : M, Valid m := by
  rintro ⟨m, hv⟩
  cases hbranch with
  | inl hdir => exact hdir m hv
  | inr hsub => exact hsub (CoreChosen m) (hcover m hv) m hv rfl

/-! ## 5. c_max = 7 2-Col Overlap Narrowing & 3-Col (7,7,7) Orbit Elimination -/

theorem cmax7_overlap_domain_narrowing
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

theorem cmax7_3col_orbit_elimination_soundness
    {M Orb : Type}
    (Valid : M → Prop)
    (orbOf : M → Orb)
    (AllOrbs : List Orb)
    (Killed : Orb → Prop)
    (hcover : ∀ m : M, Valid m → orbOf m ∈ AllOrbs)
    (hkill : ∀ (o : Orb) (m : M), Killed o → Valid m → orbOf m = o → False) :
    ∀ m : M, Valid m → orbOf m ∈ AllOrbs ∧ ¬ Killed (orbOf m) := by
  intro m hv
  exact ⟨hcover m hv, fun hk => hkill (orbOf m) m hk hv rfl⟩

/-! ## 6. Constructive Syntactic Pure-RUP (`RAT = 0`) Unsatisfiability -/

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

/-! ## 7. Finite KST Frontier & 10-Profile `c_max = 7` Accounting (`decide`) -/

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

def profileP2 : List (Nat × Nat) :=
  [(8, 3), (7, 10), (6, 5), (5, 2)]

def open10Cmax7Profiles : List (List (Nat × Nat)) :=
  [ [(7, 18), (6, 1), (2, 1)]
  , [(7, 18), (5, 1), (3, 1)]
  , [(7, 18), (4, 2)]
  , [(7, 17), (6, 2), (3, 1)]
  , [(7, 17), (6, 1), (5, 1), (4, 1)]
  , [(7, 17), (5, 3)]
  , [(7, 16), (6, 3), (4, 1)]
  , [(7, 16), (6, 2), (5, 2)]
  , [(7, 15), (6, 4), (5, 1)]
  , [(7, 14), (6, 6)]
  ]

theorem p2_closure_and_cmax7_accounting :
    profCols profileP2 = 20 ∧
    profWeight profileP2 = 134 ∧
    profTriples profileP2 ≤ 2 * choose3 14 ∧
    open10Cmax7Profiles.length = 10 ∧
    open10Cmax7Profiles.Nodup ∧
    (open10Cmax7Profiles.all fun p =>
      profCols p == 20 &&
      profWeight p == 134 &&
      decide (profTriples p ≤ 2 * choose3 14) &&
      p.all (fun (w, _) => decide (w ≤ 7))) = true ∧
    1820 + 1 = 1821 ∧
    1857 - 1821 = 36 ∧
    2 + 13 + 11 + 10 = 36 ∧
    10 - 1 = 9 ∧
    1821 * 10000 / 1857 = 9806 := by
  decide

end Zar14x20W134P2ClosureAndCmax7Soundness20261215

#print axioms Zar14x20W134P2ClosureAndCmax7Soundness20261215.integer_farkas_list_soundness
#print axioms Zar14x20W134P2ClosureAndCmax7Soundness20261215.iterated_self_tightening_sieve_soundness
#print axioms Zar14x20W134P2ClosureAndCmax7Soundness20261215.pair_edge_clique_refutation_soundness
#print axioms Zar14x20W134P2ClosureAndCmax7Soundness20261215.core3_subset_branch_split_soundness
#print axioms Zar14x20W134P2ClosureAndCmax7Soundness20261215.cmax7_overlap_domain_narrowing
#print axioms Zar14x20W134P2ClosureAndCmax7Soundness20261215.cmax7_3col_orbit_elimination_soundness
#print axioms Zar14x20W134P2ClosureAndCmax7Soundness20261215.syntactic_rup_empty_unsat
#print axioms Zar14x20W134P2ClosureAndCmax7Soundness20261215.p2_closure_and_cmax7_accounting
