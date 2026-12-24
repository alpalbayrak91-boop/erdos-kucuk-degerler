import Init

/-!
# Erdos Problem 272 — Target L6 Universal All-`N >= 17` Step-Extension & Unstarred Family Proof

**Task:** `K4-E272-L6-GEN-CROOKED-N17-25-20261222` (`DVR-C61540E155F3` & `DVR-358F8C1C776F`)
**Parameters:** Fixed center `z = 9`, forbidden relative shifts `C = {1, -2, 4, -8}`
(`C_abs = [1, 7, 10, 13]`, `Q_N = [1..N] \\ {1, 7, 9, 10, 13}`, `|Q_N| = N - 5`) for ALL `N >= 17`.
**Author:** Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

## Transparency Notice: What is proved by Universal Induction vs. Finite Base Check

1. **Universal Propositional Definitions & Two-Way AP Equivalence (ZERO `decide`)**:
   - `IsNonemptyAP L` is defined propositionally (`exists k >= 1, a, d >= 1, L = apSeq a d k`),
     matching the exact mathematical definition `[a, a + d, ..., a + (k - 1) * d]` (`k >= 1, d >= 1`).
   - `isAPList_iff_isNonemptyAP` proves the two-way logical equivalence `isAPList L = true <-> IsNonemptyAP L`
     for all `L : List Nat` by pure structural induction (zero `decide`).

2. **Universal `stepExtend` Induction for ALL `N >= 17` (ZERO `decide` in all universal theorems)**:
   - Defines the general step-extension operator `stepExtend (u : Nat) (F : List (List Nat))` adding
     `[9, u]` and all `u - 2` sorted triples `{9, v, u}` (`v in [1..u-1] \\ {9}`), together with
     parametric families `l6Q N`, `l6StarFamily N`, and `l6FullFamily N = l6Q N :: l6StarFamily N`.
   - Proves `stepExtend_preserves_starInv` and `l6_starInv_all_ge_17` by structural `Nat` induction
     (with **ZERO `decide`**) for **every `N >= 17`**:
     (a) `(l6StarFamily N).Nodup` and `(l6FullFamily N).Nodup`,
     (b) `(l6StarFamily N).length + 2 = N * (N - 1) / 2` (`|F_star(N)| = C(N, 2) - 2`) and
         `(l6FullFamily N).length + 1 = N * (N - 1) / 2` (`|F_full(N)| = C(N, 2) - 1`),
         plus `(l6Q N).length + 5 = N` (`|Q_N| = N - 5`),
     (c) Every `A in l6FullFamily N` is non-empty (`A != []`), strictly increasing (`List.Pairwise (. < .) A`),
         and bounded inside `[1..N]` (`forall x in A, 1 <= x /\\ x <= N`),
     (d) `l6FullFamily N` is **genuinely unstarred** (`forall x : Nat, exists A in l6FullFamily N, x notin A`),
     (e) **Pairwise Non-Empty AP-Intersection**: for all `A in l6FullFamily N`, `B in l6FullFamily N`
         with `A != B`, `IsNonemptyAP (interList A B)` (and `List.Pairwise` form).

3. **Finite `N = 17` Base Kernel (`l6_base17_starInv`)**:
   - `decide` is used **exclusively** on small bounded `N = 17` base chunks of length at most `37`
     (`l6Q17` len `12`, `l6X17` len `12`, `l6Y17P1/P2/P3` len `37` each, `l6Z11` len `11`) so the file
     compiles under default Lean 4 limits with **zero `set_option`**, **zero `sorry`**, **zero `native_decide`**,
     and **zero custom axioms** (`--trust=0`).
   - Also proves `l6_crooked_4sets_not_ap`: `not IsNonemptyAP [1, 5, 7, 9]` and `not IsNonemptyAP [9, 10, 11, 13]`.

4. **What this file does NOT prove**:
   - Does not formalize the global upper bound `t(N) = B(N)` or Neon T3 Theorem 1 (`c >= 4 => |G| <= C(N, 2) - 2`);
     those upper-bound and `N = 17..25` exact tightness results (`M_4(N) = C(N, 2) - 2`) are verified in the
     companion dual-engine scripts and referenced analytically in the delivery report.
-/

namespace Erdos272L6Universal

-- ============================================================================
-- SECTION 1: Core Definitions (`choose2`, `apSeq`, `IsNonemptyAP`, `interList`)
-- ============================================================================

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

/-- Generates the `k`-term arithmetic progression `[a, a + d, ..., a + (k - 1) * d]`. -/
def apSeq (a d : Nat) : Nat -> List Nat
  | 0 => []
  | k + 1 => a :: apSeq (a + d) d k

/-- Propositional non-empty finite arithmetic progression predicate (`k >= 1, d >= 1`). -/
def IsNonemptyAP (L : List Nat) : Prop :=
  ∃ k a d : Nat, 1 ≤ k ∧ 1 ≤ d ∧ L = apSeq a d k

def isAPGo (d prev : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => (x == prev + d) && isAPGo d x xs

def isAPList : List Nat -> Bool
  | [] => false
  | [_] => true
  | [a, b] => decide (a < b)
  | a :: b :: c :: rest => decide (a < b) && isAPGo (b - a) b (c :: rest)

def memNat (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

/-- Set intersection on sorted lists preserving the order of `A`. -/
def interList (A B : List Nat) : List Nat :=
  A.filter (fun x => memNat x B)

-- ============================================================================
-- SECTION 2: Universal Lemmas for `IsNonemptyAP`, `isAPList`, and `interList`
--            (100% structural, ZERO `decide`)
-- ============================================================================

theorem isNonemptyAP_singleton (a : Nat) : IsNonemptyAP [a] :=
  ⟨1, a, 1, Nat.le_refl 1, Nat.le_refl 1, rfl⟩

theorem isNonemptyAP_pair (a b : Nat) (hab : a < b) : IsNonemptyAP [a, b] := by
  refine ⟨2, a, b - a, by omega, by omega, ?_⟩
  simp only [apSeq]
  have hsum : a + (b - a) = b := by omega
  rw [hsum]

theorem isNonemptyAP_of_pairwise_lt_len_one_or_two {L : List Nat}
    (hsort : L.Pairwise (· < ·)) (h1 : 1 ≤ L.length) (h2 : L.length ≤ 2) :
    IsNonemptyAP L := by
  cases L with
  | nil => simp at h1
  | cons a rest =>
    cases rest with
    | nil => exact isNonemptyAP_singleton a
    | cons b tail =>
      cases tail with
      | nil =>
        cases hsort with
        | cons ha _ =>
          exact isNonemptyAP_pair a b (ha b (List.mem_cons_self ..))
      | cons c cs =>
        simp at h2

private theorem isAPGo_eq_apSeq (d prev : Nat) (xs : List Nat)
    (h : isAPGo d prev xs = true) :
    prev :: xs = apSeq prev d (xs.length + 1) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [isAPGo, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hrest⟩
    simp only [List.length_cons, apSeq]
    exact congrArg (List.cons prev) (ih (prev + d) hrest)

private theorem isAPGo_apSeq (d prev : Nat) (n : Nat) :
    isAPGo d prev (apSeq (prev + d) d n) = true := by
  induction n generalizing prev with
  | zero => rfl
  | succ m ih =>
    simp only [apSeq, isAPGo, beq_self_eq_true, Bool.true_and]
    exact ih (prev + d)

theorem isNonemptyAP_of_isAPList {L : List Nat} (h : isAPList L = true) :
    IsNonemptyAP L := by
  match L with
  | [] => simp [isAPList] at h
  | [a] => exact isNonemptyAP_singleton a
  | [a, b] =>
    simp only [isAPList, decide_eq_true_eq] at h
    exact isNonemptyAP_pair a b h
  | a :: b :: c :: rest =>
    simp only [isAPList, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hab, hgo⟩
    have hd : 1 ≤ b - a := by omega
    have had : a + (b - a) = b := by omega
    have htail := isAPGo_eq_apSeq (b - a) b (c :: rest) hgo
    refine ⟨rest.length + 3, a, b - a, by omega, hd, ?_⟩
    simp only [apSeq, had]
    exact congrArg (List.cons a) htail

theorem isAPList_of_isNonemptyAP {L : List Nat} (h : IsNonemptyAP L) :
    isAPList L = true := by
  rcases h with ⟨k, a, d, hk, hd, rfl⟩
  match k with
  | 0 => omega
  | 1 => rfl
  | 2 =>
    simp only [apSeq, isAPList, decide_eq_true_eq]
    omega
  | m + 3 =>
    simp only [apSeq, isAPList, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hsub : (a + d) - a = d := by omega
    rw [hsub]
    exact isAPGo_apSeq d (a + d) (m + 1)

/-- Exact logical equivalence between the computational checker `isAPList` and `IsNonemptyAP`. -/
theorem isAPList_iff_isNonemptyAP (L : List Nat) :
    isAPList L = true ↔ IsNonemptyAP L :=
  ⟨isNonemptyAP_of_isAPList, isAPList_of_isNonemptyAP⟩

theorem memNat_eq_true_iff {x : Nat} {L : List Nat} :
    memNat x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

theorem memNat_eq_false_iff {x : Nat} {L : List Nat} :
    memNat x L = false ↔ x ∉ L := by
  cases h : memNat x L with
  | false =>
    simp only [true_iff]
    intro hx
    have ht := memNat_eq_true_iff.mpr hx
    rw [h] at ht
    cases ht
  | true =>
    simp only [Bool.true_eq_false, false_iff]
    intro hnot
    exact hnot (memNat_eq_true_iff.mp h)

theorem mem_interList_iff {x : Nat} {A B : List Nat} :
    x ∈ interList A B ↔ x ∈ A ∧ x ∈ B := by
  simp only [interList, List.mem_filter, memNat_eq_true_iff]

theorem pairwise_lt_filter (p : Nat -> Bool) {L : List Nat}
    (h : L.Pairwise (· < ·)) : (L.filter p).Pairwise (· < ·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a xs ha _ ih =>
    simp only [List.filter]
    cases hp : p a with
    | false => exact ih
    | true =>
      refine List.Pairwise.cons ?_ ih
      intro y hy
      rw [List.mem_filter] at hy
      exact ha y hy.1

theorem eq_of_pairwise_lt_iff {L1 L2 : List Nat}
    (h1 : L1.Pairwise (· < ·)) (h2 : L2.Pairwise (· < ·))
    (hiff : ∀ x, x ∈ L1 ↔ x ∈ L2) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons b bs =>
      have hb := (hiff b).mpr (List.mem_cons_self ..)
      cases hb
  | cons a as ih =>
    cases L2 with
    | nil =>
      have ha := (hiff a).mp (List.mem_cons_self ..)
      cases ha
    | cons b bs =>
      cases h1 with
      | cons ha_lt has_pw =>
        cases h2 with
        | cons hb_lt hbs_pw =>
          have ha_in := (hiff a).mp (List.mem_cons_self ..)
          have hb_in := (hiff b).mpr (List.mem_cons_self ..)
          have hab : a = b := by
            rcases List.mem_cons.mp ha_in with rfl | ha_bs
            · rfl
            · rcases List.mem_cons.mp hb_in with hba | hb_as
              · exact hba.symm
              · have hlt1 := hb_lt a ha_bs
                have hlt2 := ha_lt b hb_as
                omega
          subst hab
          refine congrArg (List.cons a) (ih has_pw hbs_pw fun w => ⟨fun hw => ?_, fun hw => ?_⟩)
          · have hne : w ≠ a := by have := ha_lt w hw; omega
            rcases List.mem_cons.mp ((hiff w).mp (List.mem_cons_of_mem a hw)) with rfl | hw_bs
            · exact (hne rfl).elim
            · exact hw_bs
          · have hne : w ≠ a := by have := hb_lt w hw; omega
            rcases List.mem_cons.mp ((hiff w).mpr (List.mem_cons_of_mem a hw)) with rfl | hw_as
            · exact (hne rfl).elim
            · exact hw_as

theorem filter_congr_local {p q : Nat -> Bool} {L : List Nat}
    (h : ∀ x ∈ L, p x = q x) : L.filter p = L.filter q := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- Intersection of strictly increasing lists is commutative as an exact `List Nat` equality! -/
theorem interList_comm {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    interList A B = interList B A := by
  refine eq_of_pairwise_lt_iff (pairwise_lt_filter _ hA) (pairwise_lt_filter _ hB) ?_
  intro x
  simp only [mem_interList_iff, and_comm]

theorem choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m := by
  cases m with
  | zero => rfl
  | succ k =>
    simp only [choose2, Nat.add_sub_cancel]
    have h1 : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

-- ============================================================================
-- SECTION 3: Concrete `N = 17, z = 9, C = {1, -2, 4, -8}` Base Family
--            (Split into <= 37-item chunks so default `maxRecDepth` suffices)
-- ============================================================================

def l6Z : Nat := 9
def l6CAbs : List Nat := [1, 7, 10, 13]
def l6Q17 : List Nat := [2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17]

def l6Z2Crooked : List (List Nat) :=
  [ [1, 5, 7, 9],
    [9, 10, 11, 13] ]

def l6Z9AP : List (List Nat) :=
  [ [1, 5, 9, 13],
    [1, 5, 9, 13, 17],
    [5, 7, 9, 11],
    [5, 7, 9, 11, 13],
    [5, 9, 13, 17],
    [7, 8, 9, 10],
    [7, 8, 9, 10, 11],
    [7, 9, 11, 13],
    [8, 9, 10, 11] ]

def l6Z11 : List (List Nat) :=
  [
    [1, 5, 7, 9], [1, 5, 9, 13], [1, 5, 9, 13, 17], [5, 7, 9, 11],
    [5, 7, 9, 11, 13], [5, 9, 13, 17], [7, 8, 9, 10], [7, 8, 9, 10, 11],
    [7, 9, 11, 13], [8, 9, 10, 11], [9, 10, 11, 13] ]

def l6X17 : List (List Nat) :=
  [
    [2, 9], [3, 9], [4, 9], [5, 9], [6, 9], [8, 9],
    [9, 11], [9, 12], [9, 14], [9, 15], [9, 16], [9, 17] ]

def l6Y17P1 : List (List Nat) :=
  [
    [1, 2, 9], [1, 3, 9], [1, 4, 9], [1, 5, 9], [1, 6, 9], [1, 8, 9],
    [1, 9, 11], [1, 9, 12], [1, 9, 14], [1, 9, 15], [1, 9, 16], [1, 9, 17],
    [2, 3, 9], [2, 4, 9], [2, 5, 9], [2, 6, 9], [2, 7, 9], [2, 8, 9],
    [2, 9, 10], [2, 9, 11], [2, 9, 12], [2, 9, 13], [2, 9, 14], [2, 9, 15],
    [2, 9, 16], [2, 9, 17], [3, 4, 9], [3, 5, 9], [3, 6, 9], [3, 7, 9],
    [3, 8, 9], [3, 9, 10], [3, 9, 11], [3, 9, 12], [3, 9, 13], [3, 9, 14],
    [3, 9, 15] ]

def l6Y17P2 : List (List Nat) :=
  [
    [3, 9, 16], [3, 9, 17], [4, 5, 9], [4, 6, 9], [4, 7, 9], [4, 8, 9],
    [4, 9, 10], [4, 9, 11], [4, 9, 12], [4, 9, 13], [4, 9, 14], [4, 9, 15],
    [4, 9, 16], [4, 9, 17], [5, 6, 9], [5, 7, 9], [5, 8, 9], [5, 9, 10],
    [5, 9, 12], [5, 9, 13], [5, 9, 14], [5, 9, 15], [5, 9, 16], [6, 7, 9],
    [6, 8, 9], [6, 9, 10], [6, 9, 11], [6, 9, 12], [6, 9, 13], [6, 9, 14],
    [6, 9, 15], [6, 9, 16], [6, 9, 17], [7, 8, 9], [7, 9, 11], [7, 9, 12],
    [7, 9, 14] ]

def l6Y17P3 : List (List Nat) :=
  [
    [7, 9, 15], [7, 9, 16], [7, 9, 17], [8, 9, 10], [8, 9, 12], [8, 9, 13],
    [8, 9, 14], [8, 9, 15], [8, 9, 16], [8, 9, 17], [9, 10, 11], [9, 10, 12],
    [9, 10, 14], [9, 10, 15], [9, 10, 16], [9, 10, 17], [9, 11, 12], [9, 11, 13],
    [9, 11, 14], [9, 11, 15], [9, 11, 16], [9, 11, 17], [9, 12, 13], [9, 12, 14],
    [9, 12, 15], [9, 12, 16], [9, 12, 17], [9, 13, 14], [9, 13, 15], [9, 13, 16],
    [9, 13, 17], [9, 14, 15], [9, 14, 16], [9, 14, 17], [9, 15, 16], [9, 15, 17],
    [9, 16, 17] ]

def l6Y17 : List (List Nat) := l6Y17P1 ++ l6Y17P2 ++ l6Y17P3

def l6Star17 : List (List Nat) := l6X17 ++ l6Y17 ++ l6Z11

theorem l6_crooked_4sets_not_ap :
    ¬ IsNonemptyAP [1, 5, 7, 9] ∧ ¬ IsNonemptyAP [9, 10, 11, 13] := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · have hb := isAPList_of_isNonemptyAP h1
    have hf : isAPList [1, 5, 7, 9] = false := rfl
    rw [hf] at hb; cases hb
  · have hb := isAPList_of_isNonemptyAP h2
    have hf : isAPList [9, 10, 11, 13] = false := rfl
    rw [hf] at hb; cases hb

-- ============================================================================
-- SECTION 4: Universal `stepExtend` Operator and Parametric All-`N >= 17` Families
-- ============================================================================

/-- `[1, 2, ..., m]` constructed structurally by snoc-recursion. -/
def range1To : Nat -> List Nat
  | 0 => []
  | m + 1 => range1To m ++ [m + 1]

/-- `[1..m] \\ {9}` in strictly increasing order. -/
def ptsNo9 (m : Nat) : List Nat :=
  (range1To m).filter (fun v => v != 9)

/-- Strictly sorted 3-element set `{9, v, u}` for `v != 9` and `9 < u, v < u`. -/
def mkTriple9 (v u : Nat) : List Nat :=
  if v < 9 then [v, 9, u] else [9, v, u]

/-- The `1 + (u - 2) = u - 1` new `9`-starred sets introduced when adding element `u >= 18`:
    the pair `[9, u]` and all triples `mkTriple9 v u` for `v in [1..u-1] \\ {9}`. -/
def stepNewSets (u : Nat) : List (List Nat) :=
  [9, u] :: (ptsNo9 (u - 1)).map (fun v => mkTriple9 v u)

/-- General step-extension operator extending a `9`-starred family `F` on `[1..u-1]` to `[1..u]`. -/
def stepExtend (u : Nat) (F : List (List Nat)) : List (List Nat) :=
  F ++ stepNewSets u

def l6QAux : Nat -> List Nat
  | 0 => l6Q17
  | k + 1 => l6QAux k ++ [17 + k + 1]

/-- Avoided set `Q_N = [1..N] \\ {1, 7, 9, 10, 13}` (`|Q_N| = N - 5`) for `N >= 17`. -/
def l6Q (N : Nat) : List Nat :=
  l6QAux (N - 17)

def l6StarAux : Nat -> List (List Nat)
  | 0 => l6Star17
  | k + 1 => stepExtend (17 + k + 1) (l6StarAux k)

/-- `9`-starred AP-intersecting family `F_star(N)` of size `C(N, 2) - 2` for `N >= 17`. -/
def l6StarFamily (N : Nat) : List (List Nat) :=
  l6StarAux (N - 17)

/-- Unstarred AP-intersecting family `F_full(N) = {Q_N} U F_star(N)` of size `C(N, 2) - 1`. -/
def l6FullFamily (N : Nat) : List (List Nat) :=
  l6Q N :: l6StarFamily N

-- ============================================================================
-- SECTION 5: Structural Properties of `range1To`, `ptsNo9`, and `stepNewSets`
--            (ZERO `decide`)
-- ============================================================================

private theorem mem_range1To_iff {x m : Nat} :
    x ∈ range1To m ↔ 1 ≤ x ∧ x ≤ m := by
  induction m with
  | zero =>
    simp only [range1To, List.not_mem_nil, false_iff]
    omega
  | succ k ih =>
    simp only [range1To, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false]
    omega

private theorem nodup_snoc {α : Type} {L : List α} {a : α}
    (hL : L.Nodup) (ha : a ∉ L) : (L ++ [a]).Nodup := by
  induction hL with
  | nil => exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | @cons x xs hx _ ih =>
    simp only [List.cons_append]
    refine List.Pairwise.cons ?_ (ih fun h => ha (List.mem_cons_of_mem x h))
    intro y hy
    rcases List.mem_append.mp hy with hy_xs | hy_a
    · exact hx y hy_xs
    · rcases List.mem_cons.mp hy_a with rfl | hnil
      · intro hxa; subst hxa; exact ha (List.mem_cons_self ..)
      · nomatch hnil

private theorem pairwise_lt_snoc {L : List Nat} {a : Nat}
    (hL : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < a) :
    (L ++ [a]).Pairwise (· < ·) := by
  induction hL with
  | nil => exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | @cons x xs hx _ ih =>
    simp only [List.cons_append]
    refine List.Pairwise.cons ?_ (ih fun y hy => hlt y (List.mem_cons_of_mem x hy))
    intro y hy
    rcases List.mem_append.mp hy with hy_xs | hy_a
    · exact hx y hy_xs
    · rcases List.mem_cons.mp hy_a with rfl | hnil
      · exact hlt x (List.mem_cons_self ..)
      · nomatch hnil

private theorem nodup_filter (p : Nat -> Bool) {L : List Nat} (hL : L.Nodup) :
    (L.filter p).Nodup := by
  induction hL with
  | nil => exact List.Pairwise.nil
  | @cons x xs hx _ ih =>
    simp only [List.filter]
    cases hp : p x with
    | false => exact ih
    | true =>
      refine List.Pairwise.cons ?_ ih
      intro y hy
      rw [List.mem_filter] at hy
      exact hx y hy.1

private theorem range1To_nodup (m : Nat) : (range1To m).Nodup := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    refine nodup_snoc ih ?_
    intro hmem
    have := mem_range1To_iff.mp hmem
    omega

private theorem ptsNo9_nodup (m : Nat) : (ptsNo9 m).Nodup :=
  nodup_filter _ (range1To_nodup m)

private theorem mem_ptsNo9_iff {v m : Nat} :
    v ∈ ptsNo9 m ↔ 1 ≤ v ∧ v ≤ m ∧ v ≠ 9 := by
  simp only [ptsNo9, List.mem_filter, mem_range1To_iff, bne_iff_ne]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

private theorem ptsNo9_succ_of_ge9 {m : Nat} (hm : 9 ≤ m) :
    ptsNo9 (m + 1) = ptsNo9 m ++ [m + 1] := by
  have hr : range1To (m + 1) = range1To m ++ [m + 1] := rfl
  unfold ptsNo9
  rw [hr, List.filter_append]
  have hne : (m + 1 != 9) = true := bne_iff_ne.mpr (by omega)
  simp [List.filter, hne]

private theorem ptsNo9_length_of_ge9 : ∀ m : Nat, 9 ≤ m -> (ptsNo9 m).length = m - 1 := by
  intro m hm
  have hsplit : ∃ d, m = 9 + d := ⟨m - 9, by omega⟩
  rcases hsplit with ⟨d, rfl⟩
  induction d with
  | zero => rfl
  | succ k ih =>
    have hge : 9 ≤ 9 + k := by omega
    have hstep : 9 + (k + 1) = (9 + k) + 1 := by omega
    rw [hstep, ptsNo9_succ_of_ge9 hge, List.length_append, ih hge]
    simp
    omega

private theorem stepNewSets_length {M : Nat} (hM : 9 ≤ M) :
    (stepNewSets (M + 1)).length = M := by
  simp only [stepNewSets, Nat.add_sub_cancel, List.length_cons, List.length_map,
    ptsNo9_length_of_ge9 M hM]
  omega

-- ============================================================================
-- SECTION 6: Star-Family Inductive Invariant and Zero-`decide` Step Theorem
-- ============================================================================

structure StarFamilyInv (M : Nat) (Q : List Nat) (F : List (List Nat)) : Prop where
  q_sorted   : Q.Pairwise (· < ·)
  q_nonempty : Q ≠ []
  q_bounds   : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ M
  q_no9      : 9 ∉ Q
  q_len      : Q.length + 5 = M
  f_nodup    : F.Nodup
  f_sorted   : ∀ A ∈ F, A.Pairwise (· < ·)
  f_nonempty : ∀ A ∈ F, A ≠ []
  f_bounds   : ∀ A ∈ F, ∀ x ∈ A, 1 ≤ x ∧ x ≤ M
  f_has9     : ∀ A ∈ F, 9 ∈ A
  f_has29    : [2, 9] ∈ F
  f_has39    : [3, 9] ∈ F
  f_meetQ    : ∀ A ∈ F, IsNonemptyAP (interList A Q)
  f_pairs    : ∀ A ∈ F, ∀ B ∈ F, A ≠ B -> IsNonemptyAP (interList A B)
  f_len      : F.length + 2 = choose2 M

private theorem pairwise_lt_two {a b : Nat} (h : a < b) :
    ([a, b] : List Nat).Pairwise (· < ·) := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ hx => nomatch hx) List.Pairwise.nil)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hnil
  · exact h
  · nomatch hnil

private theorem pairwise_lt_three {a b c : Nat} (hab : a < b) (hbc : b < c) :
    ([a, b, c] : List Nat).Pairwise (· < ·) := by
  refine List.Pairwise.cons ?_ (pairwise_lt_two hbc)
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx2
  · exact hab
  · rcases List.mem_cons.mp hx2 with rfl | hnil
    · exact Nat.lt_trans hab hbc
    · nomatch hnil

private theorem mkTriple9_props {v M : Nat} (hM : 17 ≤ M) (hv : v ∈ ptsNo9 M) :
    let u := M + 1
    let S := mkTriple9 v u
    S.Pairwise (· < ·) ∧
    S ≠ [] ∧
    S.length = 3 ∧
    9 ∈ S ∧ v ∈ S ∧ u ∈ S ∧
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ u) ∧
    (∀ x ∈ S, x = 9 ∨ x = v ∨ x = u) := by
  have ⟨hv1, hvM, hv9⟩ := mem_ptsNo9_iff.mp hv
  dsimp only [mkTriple9]
  by_cases hlt : v < 9
  · simp only [hlt, ↓reduceIte]
    refine ⟨pairwise_lt_three hlt (by omega), by simp, rfl, by simp, by simp, by simp, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
  · simp only [hlt, ↓reduceIte]
    refine ⟨pairwise_lt_three (by omega) (by omega), by simp, rfl, by simp, by simp, by simp, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hx

private theorem nodup_map_injOn {α β : Type} {f : α -> β} {L : List α}
    (hL : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y -> x = y) :
    (L.map f).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    cases hL with
    | cons ha_not has_nd =>
      simp only [List.map]
      refine List.Pairwise.cons ?_ (ih has_nd fun x hx y hy h =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)
      intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨x, hx, rfl⟩
      intro hfx
      have hxa := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx.symm
      subst hxa
      exact ha_not x hx rfl

private theorem nodup_append_of_disjoint {α : Type} {L1 L2 : List α}
    (h1 : L1.Nodup) (h2 : L2.Nodup) (hdisj : ∀ x ∈ L1, x ∉ L2) :
    (L1 ++ L2).Nodup := by
  induction L1 with
  | nil => simpa using h2
  | cons a as ih =>
    cases h1 with
    | cons ha_not has_nd =>
      simp only [List.cons_append]
      refine List.Pairwise.cons ?_ (ih has_nd fun x hx => hdisj x (List.mem_cons_of_mem a hx))
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · exact ha_not y hy1
      · intro hay; subst hay; exact hdisj a (List.mem_cons_self ..) hy2

private theorem interList_new_vs_Q {v M : Nat} {Q' : List Nat}
    (hv : v ∈ ptsNo9 M)
    (h9not : 9 ∉ Q') (hu_in : M + 1 ∈ Q') :
    IsNonemptyAP (interList (mkTriple9 v (M + 1)) Q') := by
  have ⟨_, hvM, _⟩ := mem_ptsNo9_iff.mp hv
  have hm9 : memNat 9 Q' = false := memNat_eq_false_iff.mpr h9not
  have hmu : memNat (M + 1) Q' = true := memNat_eq_true_iff.mpr hu_in
  unfold mkTriple9 interList
  by_cases hlt : v < 9
  · simp only [hlt, ↓reduceIte]
    cases hmv : memNat v Q' with
    | false =>
      simp only [List.filter, hmv, hm9, hmu]
      exact isNonemptyAP_singleton (M + 1)
    | true =>
      simp only [List.filter, hmv, hm9, hmu]
      exact isNonemptyAP_pair v (M + 1) (by omega)
  · simp only [hlt, ↓reduceIte]
    cases hmv : memNat v Q' with
    | false =>
      simp only [List.filter, hm9, hmv, hmu]
      exact isNonemptyAP_singleton (M + 1)
    | true =>
      simp only [List.filter, hm9, hmv, hmu]
      exact isNonemptyAP_pair v (M + 1) (by omega)

private theorem interList_new_vs_old {v M : Nat} {B : List Nat}
    (hv : v ∈ ptsNo9 M)
    (h9in : 9 ∈ B) (hunot : M + 1 ∉ B) :
    IsNonemptyAP (interList (mkTriple9 v (M + 1)) B) := by
  have ⟨_, _, hv9⟩ := mem_ptsNo9_iff.mp hv
  have hm9 : memNat 9 B = true := memNat_eq_true_iff.mpr h9in
  have hmu : memNat (M + 1) B = false := memNat_eq_false_iff.mpr hunot
  unfold mkTriple9 interList
  by_cases hlt : v < 9
  · simp only [hlt, ↓reduceIte]
    cases hmv : memNat v B with
    | false =>
      simp only [List.filter, hmv, hm9, hmu]
      exact isNonemptyAP_singleton 9
    | true =>
      simp only [List.filter, hmv, hm9, hmu]
      exact isNonemptyAP_pair v 9 hlt
  · simp only [hlt, ↓reduceIte]
    cases hmv : memNat v B with
    | false =>
      simp only [List.filter, hm9, hmv, hmu]
      exact isNonemptyAP_singleton 9
    | true =>
      simp only [List.filter, hm9, hmv, hmu]
      exact isNonemptyAP_pair 9 v (by omega)

/-- **Universal Step-Extension Theorem (ZERO `decide`)**:
    For every `M >= 17`, `stepExtend (M + 1)` preserves the complete `StarFamilyInv` invariant! -/
theorem stepExtend_preserves_starInv {M : Nat} {Q : List Nat} {F : List (List Nat)}
    (hM : 17 ≤ M) (hInv : StarFamilyInv M Q F) :
    StarFamilyInv (M + 1) (Q ++ [M + 1]) (stepExtend (M + 1) F) := by
  let u := M + 1
  let Q' := Q ++ [u]
  have h9lt_u : 9 < u := by omega
  have hQ'_sorted : Q'.Pairwise (· < ·) :=
    pairwise_lt_snoc hInv.q_sorted (fun x hx => by have := (hInv.q_bounds x hx).2; omega)
  have hQ'_ne : Q' ≠ [] := by
    cases Q <;> simp [Q']
  have hQ'_bounds : ∀ x ∈ Q', 1 ≤ x ∧ x ≤ u := by
    intro x hx
    rcases List.mem_append.mp hx with hxQ | hxu
    · have hb := hInv.q_bounds x hxQ; exact ⟨hb.1, by omega⟩
    · rcases List.mem_cons.mp hxu with rfl | hnil
      · omega
      · nomatch hnil
  have hQ'_no9 : 9 ∉ Q' := by
    intro h9
    rcases List.mem_append.mp h9 with h9Q | h9u
    · exact hInv.q_no9 h9Q
    · rcases List.mem_cons.mp h9u with heq | hnil
      · omega
      · nomatch hnil
  have hQ'_len : Q'.length + 5 = u := by
    have hq := hInv.q_len
    simp only [Q', List.length_append, List.length_cons, List.length_nil]
    omega
  have hu_not_old : ∀ A ∈ F, u ∉ A := by
    intro A hA huA
    have := (hInv.f_bounds A hA u huA).2
    omega
  have hnew_mem : ∀ S ∈ stepNewSets u,
      S = [9, u] ∨ ∃ v ∈ ptsNo9 M, S = mkTriple9 v u := by
    intro S hS
    simp only [stepNewSets, show u - 1 = M by omega, List.mem_cons, List.mem_map] at hS
    rcases hS with rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v, hv, rfl⟩
  have hnew_props : ∀ S ∈ stepNewSets u,
      S.Pairwise (· < ·) ∧ S ≠ [] ∧ 9 ∈ S ∧ u ∈ S ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ u) := by
    intro S hS
    rcases hnew_mem S hS with rfl | ⟨v, hv, rfl⟩
    · refine ⟨pairwise_lt_two h9lt_u, by simp, by simp, by simp, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · obtain ⟨hpw, hne, _, h9, _, hu_s, hbnd, _⟩ := mkTriple9_props hM hv
      exact ⟨hpw, hne, h9, hu_s, hbnd⟩
  have hnew_nodup : (stepNewSets u).Nodup := by
    simp only [stepNewSets, show u - 1 = M by omega]
    refine List.Pairwise.cons ?_ ?_
    · intro S hS heq
      rw [List.mem_map] at hS
      rcases hS with ⟨v, hv, rfl⟩
      have hlen3 := (mkTriple9_props hM hv).2.2.1
      have hlen2 : ([9, u] : List Nat).length = 2 := rfl
      rw [← heq] at hlen3
      omega
    · refine nodup_map_injOn (ptsNo9_nodup M) ?_
      intro v1 hv1 v2 hv2 heq
      have ⟨_, hv1M, hv19⟩ := mem_ptsNo9_iff.mp hv1
      have hp1 := mkTriple9_props hM hv1
      have hp2 := mkTriple9_props hM hv2
      have hv1_in2 : v1 ∈ mkTriple9 v2 u := heq ▸ hp1.2.2.2.2.1
      rcases hp2.2.2.2.2.2.2.2 v1 hv1_in2 with rfl | rfl | rfl
      · exact (hv19 rfl).elim
      · rfl
      · omega
  have hF'_nodup : (stepExtend u F).Nodup := by
    refine nodup_append_of_disjoint hInv.f_nodup hnew_nodup ?_
    intro A hA hAnew
    exact hu_not_old A hA (hnew_props A hAnew).2.2.2.1
  have hF'_sorted : ∀ A ∈ stepExtend u F, A.Pairwise (· < ·) := by
    intro A hA
    rcases List.mem_append.mp hA with hAF | hAnew
    · exact hInv.f_sorted A hAF
    · exact (hnew_props A hAnew).1
  have hF'_ne : ∀ A ∈ stepExtend u F, A ≠ [] := by
    intro A hA
    rcases List.mem_append.mp hA with hAF | hAnew
    · exact hInv.f_nonempty A hAF
    · exact (hnew_props A hAnew).2.1
  have hF'_bounds : ∀ A ∈ stepExtend u F, ∀ x ∈ A, 1 ≤ x ∧ x ≤ u := by
    intro A hA x hx
    rcases List.mem_append.mp hA with hAF | hAnew
    · have hb := hInv.f_bounds A hAF x hx; exact ⟨hb.1, by omega⟩
    · exact (hnew_props A hAnew).2.2.2.2 x hx
  have hF'_has9 : ∀ A ∈ stepExtend u F, 9 ∈ A := by
    intro A hA
    rcases List.mem_append.mp hA with hAF | hAnew
    · exact hInv.f_has9 A hAF
    · exact (hnew_props A hAnew).2.2.1
  have hu_in_Q' : u ∈ Q' := List.mem_append_right Q (List.mem_cons_self ..)
  have hF'_meetQ : ∀ A ∈ stepExtend u F, IsNonemptyAP (interList A Q') := by
    intro A hA
    rcases List.mem_append.mp hA with hAF | hAnew
    · have hcongr : interList A Q' = interList A Q := by
        unfold interList
        refine filter_congr_local fun x hxA => ?_
        have hxu : x ≠ u := fun h => hu_not_old A hAF (h ▸ hxA)
        cases hq : memNat x Q with
        | true =>
          have hxQ : x ∈ Q := memNat_eq_true_iff.mp hq
          exact memNat_eq_true_iff.mpr (List.mem_append_left [u] hxQ)
        | false =>
          have hxnotQ : x ∉ Q := memNat_eq_false_iff.mp hq
          refine memNat_eq_false_iff.mpr fun hxQ' => ?_
          rcases List.mem_append.mp hxQ' with h1 | h2
          · exact hxnotQ h1
          · rcases List.mem_cons.mp h2 with rfl | hnil
            · exact hxu rfl
            · nomatch hnil
      rw [hcongr]
      exact hInv.f_meetQ A hAF
    · rcases hnew_mem A hAnew with rfl | ⟨v, hv, rfl⟩
      · have hm9 : memNat 9 Q' = false := memNat_eq_false_iff.mpr hQ'_no9
        have hmu : memNat u Q' = true := memNat_eq_true_iff.mpr hu_in_Q'
        have heval : interList [9, u] Q' = [u] := by
          simp [interList, List.filter, hm9, hmu]
        rw [heval]
        exact isNonemptyAP_singleton u
      · exact interList_new_vs_Q hv hQ'_no9 hu_in_Q'
  have hnew_vs_old_AP : ∀ S ∈ stepNewSets u, ∀ B ∈ F, IsNonemptyAP (interList S B) := by
    intro S hS B hBF
    have h9B : 9 ∈ B := hInv.f_has9 B hBF
    have huB : u ∉ B := hu_not_old B hBF
    rcases hnew_mem S hS with rfl | ⟨v, hv, rfl⟩
    · have hm9 : memNat 9 B = true := memNat_eq_true_iff.mpr h9B
      have hmu : memNat u B = false := memNat_eq_false_iff.mpr huB
      have heval : interList [9, u] B = [9] := by
        simp [interList, List.filter, hm9, hmu]
      rw [heval]
      exact isNonemptyAP_singleton 9
    · exact interList_new_vs_old hv h9B huB
  have hnew_vs_new_AP : ∀ S1 ∈ stepNewSets u, ∀ S2 ∈ stepNewSets u,
      S1 ≠ S2 -> IsNonemptyAP (interList S1 S2) := by
    intro S1 hS1 S2 hS2 hne
    have hp1 := hnew_props S1 hS1
    have hp2 := hnew_props S2 hS2
    rcases hnew_mem S1 hS1 with rfl | ⟨v1, hv1, rfl⟩
    · have hm9 : memNat 9 S2 = true := memNat_eq_true_iff.mpr hp2.2.2.1
      have hmu : memNat u S2 = true := memNat_eq_true_iff.mpr hp2.2.2.2.1
      have heval : interList [9, u] S2 = [9, u] := by
        simp [interList, List.filter, hm9, hmu]
      rw [heval]
      exact isNonemptyAP_pair 9 u h9lt_u
    · rcases hnew_mem S2 hS2 with rfl | ⟨v2, hv2, rfl⟩
      · rw [interList_comm hp1.1 hp2.1]
        have hm9 : memNat 9 (mkTriple9 v1 u) = true := memNat_eq_true_iff.mpr hp1.2.2.1
        have hmu : memNat u (mkTriple9 v1 u) = true := memNat_eq_true_iff.mpr hp1.2.2.2.1
        have heval : interList [9, u] (mkTriple9 v1 u) = [9, u] := by
          simp [interList, List.filter, hm9, hmu]
        rw [heval]
        exact isNonemptyAP_pair 9 u h9lt_u
      · have hv_ne : v1 ≠ v2 := fun h => hne (h ▸ rfl)
        have ⟨_, hv1M, hv19⟩ := mem_ptsNo9_iff.mp hv1
        have htr2 := mkTriple9_props hM hv2
        have hv1_not_S2 : v1 ∉ mkTriple9 v2 u := by
          intro hmem
          rcases htr2.2.2.2.2.2.2.2 v1 hmem with rfl | rfl | heq
          · exact hv19 rfl
          · exact hv_ne rfl
          · omega
        have hmv1 : memNat v1 (mkTriple9 v2 u) = false := memNat_eq_false_iff.mpr hv1_not_S2
        have hm9 : memNat 9 (mkTriple9 v2 u) = true := memNat_eq_true_iff.mpr hp2.2.2.1
        have hmu : memNat u (mkTriple9 v2 u) = true := memNat_eq_true_iff.mpr hp2.2.2.2.1
        have heval : interList (mkTriple9 v1 u) (mkTriple9 v2 u) = [9, u] := by
          have hmk1 : mkTriple9 v1 u = if v1 < 9 then [v1, 9, u] else [9, v1, u] := rfl
          unfold interList
          rw [hmk1]
          by_cases hlt : v1 < 9
          · simp only [hlt, ↓reduceIte, List.filter, hmv1, hm9, hmu]
          · simp only [hlt, ↓reduceIte, List.filter, hm9, hmv1, hmu]
        rw [heval]
        exact isNonemptyAP_pair 9 u h9lt_u
  have hF'_pairs : ∀ A ∈ stepExtend u F, ∀ B ∈ stepExtend u F,
      A ≠ B -> IsNonemptyAP (interList A B) := by
    intro A hA B hB hne
    rcases List.mem_append.mp hA with hAF | hAnew
    · rcases List.mem_append.mp hB with hBF | hBnew
      · exact hInv.f_pairs A hAF B hBF hne
      · rw [interList_comm (hInv.f_sorted A hAF) (hnew_props B hBnew).1]
        exact hnew_vs_old_AP B hBnew A hAF
    · rcases List.mem_append.mp hB with hBF | hBnew
      · exact hnew_vs_old_AP A hAnew B hBF
      · exact hnew_vs_new_AP A hAnew B hBnew hne
  have hF'_len : (stepExtend u F).length + 2 = choose2 u := by
    change (F ++ stepNewSets (M + 1)).length + 2 = choose2 (M + 1)
    rw [List.length_append, stepNewSets_length (show 9 ≤ M by omega), choose2_succ M]
    have hfl := hInv.f_len
    omega
  exact {
    q_sorted   := hQ'_sorted
    q_nonempty := hQ'_ne
    q_bounds   := hQ'_bounds
    q_no9      := hQ'_no9
    q_len      := hQ'_len
    f_nodup    := hF'_nodup
    f_sorted   := hF'_sorted
    f_nonempty := hF'_ne
    f_bounds   := hF'_bounds
    f_has9     := hF'_has9
    f_has29    := List.mem_append_left _ hInv.f_has29
    f_has39    := List.mem_append_left _ hInv.f_has39
    f_meetQ    := hF'_meetQ
    f_pairs    := hF'_pairs
    f_len      := hF'_len
  }

-- ============================================================================
-- SECTION 7: Finite `N = 17` Base Kernel Verification (Depth <= 37, Zero `set_option`)
-- ============================================================================

private def isStrictSortedB : List Nat -> Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSortedB (b :: rest)

private theorem pairwise_lt_of_isStrictSortedB : ∀ {L : List Nat},
    isStrictSortedB L = true -> L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | a :: b :: rest, h => by
    simp only [isStrictSortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := pairwise_lt_of_isStrictSortedB h.2
    cases htail with
    | cons hb _ =>
      refine List.Pairwise.cons ?_ (pairwise_lt_of_isStrictSortedB h.2)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy_rest
      · exact h.1
      · exact Nat.lt_trans h.1 (hb y hy_rest)

private def lexLt : List Nat -> List Nat -> Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true else if b < a then false else lexLt as bs

private theorem lexLt_irrefl (L : List Nat) : lexLt L L = false := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [lexLt, ih]

private theorem lexLt_trans {L1 L2 L3 : List Nat}
    (h12 : lexLt L1 L2 = true) (h23 : lexLt L2 L3 = true) :
    lexLt L1 L3 = true := by
  induction L1 generalizing L2 L3 with
  | nil =>
    cases L2 with
    | nil => simp [lexLt] at h12
    | cons _ _ =>
      cases L3 with
      | nil => simp [lexLt] at h23
      | cons _ _ => rfl
  | cons a as ih =>
    cases L2 with
    | nil => simp [lexLt] at h12
    | cons b bs =>
      cases L3 with
      | nil => simp [lexLt] at h23
      | cons c cs =>
        simp only [lexLt] at h12 h23 ⊢
        by_cases hab : a < b
        · by_cases hbc : b < c
          · have hac : a < c := Nat.lt_trans hab hbc
            simp only [ hac, ↓reduceIte ]
          · by_cases hcb : c < b
            · simp only [hbc, hcb, ↓reduceIte] at h23; cases h23
            · have heq : b = c := by omega
              subst heq
              simp only [hab, ↓reduceIte]
        · by_cases hba : b < a
          · simp only [hab, hba, ↓reduceIte] at h12; cases h12
          · simp only [hab, hba, ↓reduceIte] at h12
            have heq : a = b := by omega
            subst heq
            by_cases hac : a < c
            · simp only [hac, ↓reduceIte]
            · by_cases hca : c < a
              · simp only [hac, hca, ↓reduceIte] at h23; cases h23
              · simp only [hac, hca, ↓reduceIte] at h23 ⊢
                exact ih h12 h23

private def isLexSorted : List (List Nat) -> Bool
  | [] => true
  | [_] => true
  | L1 :: L2 :: rest => lexLt L1 L2 && isLexSorted (L2 :: rest)

private theorem lexSorted_lt_mem : ∀ {L : List Nat} {LL : List (List Nat)},
    isLexSorted (L :: LL) = true -> ∀ M ∈ LL, lexLt L M = true
  | _, [], _, M, hM => nomatch hM
  | L, L2 :: rest, h, M, hM => by
    simp only [isLexSorted, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hM with rfl | hrest
    · exact h.1
    · exact lexLt_trans h.1 (lexSorted_lt_mem h.2 M hrest)

private theorem nodup_of_isLexSorted : ∀ {LL : List (List Nat)},
    isLexSorted LL = true -> LL.Nodup
  | [], _ => List.Pairwise.nil
  | [L], _ => List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  | L1 :: L2 :: rest, h => by
    have hlt_all := lexSorted_lt_mem h
    simp only [isLexSorted, Bool.and_eq_true] at h
    refine List.Pairwise.cons ?_ (nodup_of_isLexSorted h.2)
    intro M hM heq
    subst heq
    have hlt := hlt_all L1 hM
    rw [lexLt_irrefl] at hlt
    cases hlt

private def inIcc17 (x : Nat) : Bool := decide (1 ≤ x ∧ x ≤ 17)

private def allPairsAPBool : List (List Nat) -> Bool
  | [] => true
  | x :: xs => xs.all (fun y => isAPList (interList x y)) && allPairsAPBool xs

private theorem pairwise_ap_of_allPairsAPBool : ∀ {LL : List (List Nat)},
    allPairsAPBool LL = true ->
    LL.Pairwise (fun A B => IsNonemptyAP (interList A B))
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [allPairsAPBool, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons ?_ (pairwise_ap_of_allPairsAPBool h.2)
    intro y hy
    exact isNonemptyAP_of_isAPList (h.1 y hy)

private theorem symm_of_pairwise_ap {LL : List (List Nat)}
    (hsort : ∀ A ∈ LL, A.Pairwise (· < ·))
    (hpw : LL.Pairwise (fun A B => IsNonemptyAP (interList A B))) :
    ∀ A ∈ LL, ∀ B ∈ LL, A ≠ B -> IsNonemptyAP (interList A B) := by
  induction LL with
  | nil => intro A hA; nomatch hA
  | cons x xs ih =>
    cases hpw with
    | cons hx hxs_pw =>
      intro A hA B hB hne
      rcases List.mem_cons.mp hA with rfl | hA_xs
      · rcases List.mem_cons.mp hB with rfl | hB_xs
        · exact (hne rfl).elim
        · exact hx B hB_xs
      · rcases List.mem_cons.mp hB with rfl | hB_xs
        · rw [interList_comm (hsort A hA) (hsort B hB)]
          exact hx A hA_xs
        · exact ih (fun C hC => hsort C (List.mem_cons_of_mem x hC)) hxs_pw A hA_xs B hB_xs hne

private def checkYChunk17 (P : List (List Nat)) : Bool :=
  (P.length == 37) &&
  isLexSorted P &&
  P.all (fun y =>
    (y.length == 3) &&
    isStrictSortedB y &&
    y.all inIcc17 &&
    memNat 9 y &&
    isAPList (interList y l6Q17) &&
    l6Z11.all (fun zc => isAPList (interList y zc)))

private theorem b17_q_ok :
    isStrictSortedB l6Q17 = true ∧
    l6Q17.all inIcc17 = true ∧
    memNat 9 l6Q17 = false ∧
    l6Q17.length = 12 := by decide

private theorem b17_q_exact_range :
    (List.range 18).all (fun x =>
      memNat x l6Q17 == (inIcc17 x && (x != 9) && !memNat x l6CAbs)) = true := by decide

private theorem b17_x_ok :
    l6X17.length = 12 ∧
    isLexSorted l6X17 = true ∧
    memNat 2 [2, 9] = true ∧
    ([2, 9] ∈ l6X17) ∧
    ([3, 9] ∈ l6X17) ∧
    l6X17.all (fun x =>
      (x.length == 2) &&
      isStrictSortedB x &&
      x.all inIcc17 &&
      memNat 9 x &&
      isAPList (interList x l6Q17)) = true := by decide

private theorem b17_yp1_ok : checkYChunk17 l6Y17P1 = true := by decide
private theorem b17_yp2_ok : checkYChunk17 l6Y17P2 = true := by decide
private theorem b17_yp3_ok : checkYChunk17 l6Y17P3 = true := by decide

private theorem b17_yp_order :
    (∀ A ∈ l6Y17P1, ∀ B ∈ l6Y17P2, lexLt A B = true) ∧
    (∀ A ∈ l6Y17P1, ∀ B ∈ l6Y17P3, lexLt A B = true) ∧
    (∀ A ∈ l6Y17P2, ∀ B ∈ l6Y17P3, lexLt A B = true) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : l6Y17P1.all (fun A => l6Y17P2.all (fun B => lexLt A B)) = true := by decide
    intro A hA B hB
    exact List.all_eq_true.mp (List.all_eq_true.mp h A hA) B hB
  · have h : l6Y17P1.all (fun A => l6Y17P3.all (fun B => lexLt A B)) = true := by decide
    intro A hA B hB
    exact List.all_eq_true.mp (List.all_eq_true.mp h A hA) B hB
  · have h : l6Y17P2.all (fun A => l6Y17P3.all (fun B => lexLt A B)) = true := by decide
    intro A hA B hB
    exact List.all_eq_true.mp (List.all_eq_true.mp h A hA) B hB

private theorem b17_z11_ok :
    l6Z11.length = 11 ∧
    isLexSorted l6Z11 = true ∧
    allPairsAPBool l6Z11 = true ∧
    l6Z11.all (fun zc =>
      decide (4 ≤ zc.length) &&
      isStrictSortedB zc &&
      zc.all inIcc17 &&
      memNat 9 zc &&
      isAPList (interList zc l6Q17)) = true := by decide

private theorem filter_length_le (p : Nat -> Bool) (L : List Nat) :
    (L.filter p).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter]
    cases p x <;> simp <;> omega

private theorem filter_length_lt_of_exists_false {p : Nat -> Bool} {L : List Nat}
    {v : Nat} (hv : v ∈ L) (hp : p v = false) :
    (L.filter p).length < L.length := by
  induction L with
  | nil => nomatch hv
  | cons x xs ih =>
    simp only [List.filter]
    rcases List.mem_cons.mp hv with rfl | hv_xs
    · rw [hp]
      have hle := filter_length_le p xs
      simp only [List.length_cons]
      omega
    · have hlt := ih hv_xs
      cases p x <;> simp only [List.length_cons] <;> omega

private theorem distinct_sorted_triples_miss {A B : List Nat}
    (hAs : A.Pairwise (· < ·)) (hBs : B.Pairwise (· < ·))
    (hAl : A.length = 3) (hBl : B.length = 3) (hne : A ≠ B) :
    ∃ v ∈ A, memNat v B = false := by
  match A, B with
  | [a1, a2, a3], [b1, b2, b3] =>
    cases hAs with
    | cons ha1 ha23 =>
      cases ha23 with
      | cons ha2 _ =>
        cases hBs with
        | cons hb1 hb23 =>
          cases hb23 with
          | cons hb2 _ =>
            have ha12 : a1 < a2 := ha1 a2 (List.mem_cons_self ..)
            have ha23' : a2 < a3 := ha2 a3 (List.mem_cons_self ..)
            have hb12 : b1 < b2 := hb1 b2 (List.mem_cons_self ..)
            have hb23' : b2 < b3 := hb2 b3 (List.mem_cons_self ..)
            cases hm1 : memNat a1 [b1, b2, b3] with
            | false => exact ⟨a1, by simp, hm1⟩
            | true =>
              cases hm2 : memNat a2 [b1, b2, b3] with
              | false => exact ⟨a2, by simp, hm2⟩
              | true =>
                cases hm3 : memNat a3 [b1, b2, b3] with
                | false => exact ⟨a3, by simp, hm3⟩
                | true =>
                  exfalso
                  have h1 := memNat_eq_true_iff.mp hm1
                  have h2 := memNat_eq_true_iff.mp hm2
                  have h3 := memNat_eq_true_iff.mp hm3
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
                  have heq1 : a1 = b1 := by omega
                  have heq2 : a2 = b2 := by omega
                  have heq3 : a3 = b3 := by omega
                  subst heq1; subst heq2; subst heq3
                  exact hne rfl
  | [], _ => simp at hAl
  | [_], _ => simp at hAl
  | [_, _], _ => simp at hAl
  | _ :: _ :: _ :: _ :: _, _ => simp at hAl
  | _, [] => simp at hBl
  | _, [_] => simp at hBl
  | _, [_, _] => simp at hBl
  | _, _ :: _ :: _ :: _ :: _ => simp at hBl

private theorem y17_mem_props {y : List Nat} (hy : y ∈ l6Y17) :
    y.length = 3 ∧
    y.Pairwise (· < ·) ∧
    (∀ x ∈ y, 1 ≤ x ∧ x ≤ 17) ∧
    9 ∈ y ∧
    IsNonemptyAP (interList y l6Q17) ∧
    (∀ zc ∈ l6Z11, IsNonemptyAP (interList y zc)) := by
  have hchunk : ∀ {P : List (List Nat)}, checkYChunk17 P = true -> y ∈ P ->
      y.length = 3 ∧ y.Pairwise (· < ·) ∧ (∀ x ∈ y, 1 ≤ x ∧ x ≤ 17) ∧
      9 ∈ y ∧ IsNonemptyAP (interList y l6Q17) ∧
      (∀ zc ∈ l6Z11, IsNonemptyAP (interList y zc)) := by
    intro P hP hyP
    simp only [checkYChunk17, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hP
    have row := hP.2 y hyP
    refine ⟨row.1.1.1.1.1, pairwise_lt_of_isStrictSortedB row.1.1.1.1.2, ?_,
      memNat_eq_true_iff.mp row.1.1.2, isNonemptyAP_of_isAPList row.1.2, ?_⟩
    · intro x hx
      have hb := row.1.1.1.2 x hx
      simp only [inIcc17, decide_eq_true_eq] at hb
      exact hb
    · intro zc hzc
      exact isNonemptyAP_of_isAPList (row.2 zc hzc)
  unfold l6Y17 at hy
  rcases List.mem_append.mp hy with hy12 | hy3
  · rcases List.mem_append.mp hy12 with hy1 | hy2
    · exact hchunk b17_yp1_ok hy1
    · exact hchunk b17_yp2_ok hy2
  · exact hchunk b17_yp3_ok hy3

theorem l6_base17_starInv : StarFamilyInv 17 l6Q17 l6Star17 := by
  have hq := b17_q_ok
  have hx := b17_x_ok
  have hz := b17_z11_ok
  have hQ_sorted : l6Q17.Pairwise (· < ·) := pairwise_lt_of_isStrictSortedB hq.1
  have hQ_bounds : ∀ x ∈ l6Q17, 1 ≤ x ∧ x ≤ 17 := by
    intro x hxm
    have hb := List.all_eq_true.mp hq.2.1 x hxm
    simp only [inIcc17, decide_eq_true_eq] at hb
    exact hb
  have hX_props : ∀ A ∈ l6X17,
      A.length = 2 ∧ A.Pairwise (· < ·) ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ 17) ∧
      9 ∈ A ∧ IsNonemptyAP (interList A l6Q17) := by
    intro A hA
    have row := List.all_eq_true.mp hx.2.2.2.2.2 A hA
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at row
    refine ⟨row.1.1.1.1, pairwise_lt_of_isStrictSortedB row.1.1.1.2, ?_,
      memNat_eq_true_iff.mp row.1.2, isNonemptyAP_of_isAPList row.2⟩
    intro x hxm
    have hb := row.1.1.2 x hxm
    simp only [inIcc17, decide_eq_true_eq] at hb
    exact hb
  have hZ_props : ∀ A ∈ l6Z11,
      4 ≤ A.length ∧ A.Pairwise (· < ·) ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ 17) ∧
      9 ∈ A ∧ IsNonemptyAP (interList A l6Q17) := by
    intro A hA
    have row := List.all_eq_true.mp hz.2.2.2 A hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at row
    refine ⟨row.1.1.1.1, pairwise_lt_of_isStrictSortedB row.1.1.1.2, ?_,
      memNat_eq_true_iff.mp row.1.2, isNonemptyAP_of_isAPList row.2⟩
    intro x hxm
    have hb := row.1.1.2 x hxm
    simp only [inIcc17, decide_eq_true_eq] at hb
    exact hb
  have hX_nd : l6X17.Nodup := nodup_of_isLexSorted hx.2.1
  have hZ_nd : l6Z11.Nodup := nodup_of_isLexSorted hz.2.1
  have hP1_nd : l6Y17P1.Nodup := by
    have h := b17_yp1_ok; simp only [checkYChunk17, Bool.and_eq_true] at h
    exact nodup_of_isLexSorted h.1.2
  have hP2_nd : l6Y17P2.Nodup := by
    have h := b17_yp2_ok; simp only [checkYChunk17, Bool.and_eq_true] at h
    exact nodup_of_isLexSorted h.1.2
  have hP3_nd : l6Y17P3.Nodup := by
    have h := b17_yp3_ok; simp only [checkYChunk17, Bool.and_eq_true] at h
    exact nodup_of_isLexSorted h.1.2
  have hY_nd : l6Y17.Nodup := by
    unfold l6Y17
    have hord := b17_yp_order
    have h12 : (l6Y17P1 ++ l6Y17P2).Nodup := by
      refine nodup_append_of_disjoint hP1_nd hP2_nd fun A hA1 hA2 => ?_
      have hlt := hord.1 A hA1 A hA2
      rw [lexLt_irrefl] at hlt; cases hlt
    refine nodup_append_of_disjoint h12 hP3_nd fun A hA12 hA3 => ?_
    rcases List.mem_append.mp hA12 with hA1 | hA2
    · have hlt := hord.2.1 A hA1 A hA3
      rw [lexLt_irrefl] at hlt; cases hlt
    · have hlt := hord.2.2 A hA2 A hA3
      rw [lexLt_irrefl] at hlt; cases hlt
  have hStar_nd : l6Star17.Nodup := by
    unfold l6Star17
    have hXY : (l6X17 ++ l6Y17).Nodup := by
      refine nodup_append_of_disjoint hX_nd hY_nd fun A hAX hAY => ?_
      have h2 := (hX_props A hAX).1
      have h3 := (y17_mem_props hAY).1
      omega
    refine nodup_append_of_disjoint hXY hZ_nd fun A hAXY hAZ => ?_
    have h4 := (hZ_props A hAZ).1
    rcases List.mem_append.mp hAXY with hAX | hAY
    · have h2 := (hX_props A hAX).1; omega
    · have h3 := (y17_mem_props hAY).1; omega
  have hStar_sorted : ∀ A ∈ l6Star17, A.Pairwise (· < ·) := by
    intro A hA
    unfold l6Star17 at hA
    rcases List.mem_append.mp hA with hXY | hAZ
    · rcases List.mem_append.mp hXY with hAX | hAY
      · exact (hX_props A hAX).2.1
      · exact (y17_mem_props hAY).2.1
    · exact (hZ_props A hAZ).2.1
  have hStar_ne : ∀ A ∈ l6Star17, A ≠ [] := by
    intro A hA heq
    unfold l6Star17 at hA
    rcases List.mem_append.mp hA with hXY | hAZ
    · rcases List.mem_append.mp hXY with hAX | hAY
      · have h2 := (hX_props A hAX).1; rw [heq] at h2; simp at h2
      · have h3 := (y17_mem_props hAY).1; rw [heq] at h3; simp at h3
    · have h4 := (hZ_props A hAZ).1; rw [heq] at h4; simp at h4
  have hStar_bounds : ∀ A ∈ l6Star17, ∀ x ∈ A, 1 ≤ x ∧ x ≤ 17 := by
    intro A hA
    unfold l6Star17 at hA
    rcases List.mem_append.mp hA with hXY | hAZ
    · rcases List.mem_append.mp hXY with hAX | hAY
      · exact (hX_props A hAX).2.2.1
      · exact (y17_mem_props hAY).2.2.1
    · exact (hZ_props A hAZ).2.2.1
  have hStar_has9 : ∀ A ∈ l6Star17, 9 ∈ A := by
    intro A hA
    unfold l6Star17 at hA
    rcases List.mem_append.mp hA with hXY | hAZ
    · rcases List.mem_append.mp hXY with hAX | hAY
      · exact (hX_props A hAX).2.2.2.1
      · exact (y17_mem_props hAY).2.2.2.1
    · exact (hZ_props A hAZ).2.2.2.1
  have hStar_meetQ : ∀ A ∈ l6Star17, IsNonemptyAP (interList A l6Q17) := by
    intro A hA
    unfold l6Star17 at hA
    rcases List.mem_append.mp hA with hXY | hAZ
    · rcases List.mem_append.mp hXY with hAX | hAY
      · exact (hX_props A hAX).2.2.2.2
      · exact (y17_mem_props hAY).2.2.2.2.1
    · exact (hZ_props A hAZ).2.2.2.2
  have hZZ_pairs : ∀ A ∈ l6Z11, ∀ B ∈ l6Z11, A ≠ B -> IsNonemptyAP (interList A B) :=
    symm_of_pairwise_ap (fun A hA => (hZ_props A hA).2.1) (pairwise_ap_of_allPairsAPBool hz.2.2.1)
  have hStar_pairs : ∀ A ∈ l6Star17, ∀ B ∈ l6Star17, A ≠ B -> IsNonemptyAP (interList A B) := by
    intro A hA B hB hne
    have hAs : A.Pairwise (· < ·) := hStar_sorted A hA
    have hBs : B.Pairwise (· < ·) := hStar_sorted B hB
    have h9AB : 9 ∈ interList A B :=
      mem_interList_iff.mpr ⟨hStar_has9 A hA, hStar_has9 B hB⟩
    have hlen1 : 1 ≤ (interList A B).length := by
      cases hh : interList A B with
      | nil => rw [hh] at h9AB; nomatch h9AB
      | cons _ _ => simp
    have hAB_sort : (interList A B).Pairwise (· < ·) := pairwise_lt_filter _ hAs
    have hmem3 : ∀ {S : List Nat}, S ∈ l6Star17 -> S ∈ l6X17 ∨ S ∈ l6Y17 ∨ S ∈ l6Z11 := by
      intro S hS
      unfold l6Star17 at hS
      rcases List.mem_append.mp hS with hXY | hZ
      · rcases List.mem_append.mp hXY with hX | hY
        · exact Or.inl hX
        · exact Or.inr (Or.inl hY)
      · exact Or.inr (Or.inr hZ)
    rcases hmem3 hA with hAX | hAY | hAZ
    · have hle2 : (interList A B).length ≤ 2 := by
        have := filter_length_le (fun x => memNat x B) A
        rw [(hX_props A hAX).1] at this; exact this
      exact isNonemptyAP_of_pairwise_lt_len_one_or_two hAB_sort hlen1 hle2
    · rcases hmem3 hB with hBX | hBY | hBZ
      · rw [interList_comm hAs hBs]
        have hBA_sort : (interList B A).Pairwise (· < ·) := pairwise_lt_filter _ hBs
        have h9BA : 9 ∈ interList B A := by rw [← interList_comm hAs hBs]; exact h9AB
        have h1' : 1 ≤ (interList B A).length := by
          cases hh : interList B A with
          | nil => rw [hh] at h9BA; nomatch h9BA
          | cons _ _ => simp
        have hle2 : (interList B A).length ≤ 2 := by
          have := filter_length_le (fun x => memNat x A) B
          rw [(hX_props B hBX).1] at this; exact this
        exact isNonemptyAP_of_pairwise_lt_len_one_or_two hBA_sort h1' hle2
      · obtain ⟨v, hvA, hvnotB⟩ :=
          distinct_sorted_triples_miss hAs hBs (y17_mem_props hAY).1 (y17_mem_props hBY).1 hne
        have hlt3 : (interList A B).length < 3 := by
          have := filter_length_lt_of_exists_false (p := fun x => memNat x B) hvA hvnotB
          rw [(y17_mem_props hAY).1] at this; exact this
        exact isNonemptyAP_of_pairwise_lt_len_one_or_two hAB_sort hlen1 (by omega)
      · exact (y17_mem_props hAY).2.2.2.2.2 B hBZ
    · rcases hmem3 hB with hBX | hBY | hBZ
      · rw [interList_comm hAs hBs]
        have hBA_sort : (interList B A).Pairwise (· < ·) := pairwise_lt_filter _ hBs
        have h9BA : 9 ∈ interList B A := by rw [← interList_comm hAs hBs]; exact h9AB
        have h1' : 1 ≤ (interList B A).length := by
          cases hh : interList B A with
          | nil => rw [hh] at h9BA; nomatch h9BA
          | cons _ _ => simp
        have hle2 : (interList B A).length ≤ 2 := by
          have := filter_length_le (fun x => memNat x A) B
          rw [(hX_props B hBX).1] at this; exact this
        exact isNonemptyAP_of_pairwise_lt_len_one_or_two hBA_sort h1' hle2
      · rw [interList_comm hAs hBs]
        exact (y17_mem_props hBY).2.2.2.2.2 A hAZ
      · exact hZZ_pairs A hAZ B hBZ hne
  have hY_len : l6Y17.length = 111 := by
    have h1 : l6Y17P1.length = 37 := by
      have h := b17_yp1_ok; simp only [checkYChunk17, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    have h2 : l6Y17P2.length = 37 := by
      have h := b17_yp2_ok; simp only [checkYChunk17, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    have h3 : l6Y17P3.length = 37 := by
      have h := b17_yp3_ok; simp only [checkYChunk17, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1
    simp only [l6Y17, List.length_append, h1, h2, h3]
  have hStar_len : l6Star17.length + 2 = choose2 17 := by
    simp only [l6Star17, List.length_append, hx.1, hY_len, hz.1]
    rfl
  exact {
    q_sorted   := hQ_sorted
    q_nonempty := by simp [l6Q17]
    q_bounds   := hQ_bounds
    q_no9      := memNat_eq_false_iff.mp hq.2.2.1
    q_len      := by rw [hq.2.2.2]
    f_nodup    := hStar_nd
    f_sorted   := hStar_sorted
    f_nonempty := hStar_ne
    f_bounds   := hStar_bounds
    f_has9     := hStar_has9
    f_has29    := List.mem_append_left _ (List.mem_append_left _ hx.2.2.2.1)
    f_has39    := List.mem_append_left _ (List.mem_append_left _ hx.2.2.2.2.1)
    f_meetQ    := hStar_meetQ
    f_pairs    := hStar_pairs
    f_len      := hStar_len
  }

-- ============================================================================
-- SECTION 8: Universal All-`N >= 17` Theorems (ZERO `decide`)
-- ============================================================================

private theorem starInv_aux_all (k : Nat) :
    StarFamilyInv (17 + k) (l6QAux k) (l6StarAux k) := by
  induction k with
  | zero => exact l6_base17_starInv
  | succ m ih =>
    simpa [l6QAux, l6StarAux, Nat.add_assoc] using
      stepExtend_preserves_starInv (M := 17 + m) (by omega) ih

/-- Master invariant theorem for ALL `N >= 17` (ZERO `decide`). -/
theorem l6_starInv_all_ge_17 (N : Nat) (hN : 17 ≤ N) :
    StarFamilyInv N (l6Q N) (l6StarFamily N) := by
  have hk : 17 + (N - 17) = N := by omega
  have haux := starInv_aux_all (N - 17)
  rw [hk] at haux
  exact haux

/-- **(1) Nodup**: For all `N >= 17`, both `l6StarFamily N` and `l6FullFamily N` have no duplicate sets. -/
theorem l6_nodup_all_ge_17 (N : Nat) (hN : 17 ≤ N) :
    (l6StarFamily N).Nodup ∧ (l6FullFamily N).Nodup := by
  have hInv := l6_starInv_all_ge_17 N hN
  refine ⟨hInv.f_nodup, List.Pairwise.cons ?_ hInv.f_nodup⟩
  intro A hA heq
  subst heq
  exact hInv.q_no9 (hInv.f_has9 (l6Q N) hA)

/-- **(2) Exact Cardinality**: For all `N >= 17`, `|l6StarFamily N| = C(N, 2) - 2`
    (`length + 2 = N * (N - 1) / 2`) and `|l6FullFamily N| = C(N, 2) - 1`. -/
theorem l6_length_all_ge_17 (N : Nat) (hN : 17 ≤ N) :
    (l6StarFamily N).length + 2 = N * (N - 1) / 2 ∧
    (l6StarFamily N).length = N * (N - 1) / 2 - 2 ∧
    (l6FullFamily N).length + 1 = N * (N - 1) / 2 ∧
    (l6FullFamily N).length = N * (N - 1) / 2 - 1 ∧
    (l6Q N).length + 5 = N := by
  have hInv := l6_starInv_all_ge_17 N hN
  have hfl : (l6StarFamily N).length + 2 = N * (N - 1) / 2 := hInv.f_len
  have hfull : (l6FullFamily N).length = (l6StarFamily N).length + 1 := rfl
  exact ⟨hfl, by omega, by omega, by omega, hInv.q_len⟩

/-- **(3) Strict Increasingness, Non-Emptiness, and `[1..N]` Bounds**:
    For all `N >= 17`, every `A in l6FullFamily N` is non-empty, strictly increasing,
    and contained in `[1..N]`. -/
theorem l6_wellFormed_all_ge_17 (N : Nat) (hN : 17 ≤ N) :
    ∀ A ∈ l6FullFamily N,
      A ≠ [] ∧ A.Pairwise (· < ·) ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ N) := by
  have hInv := l6_starInv_all_ge_17 N hN
  intro A hA
  rcases List.mem_cons.mp hA with rfl | hAF
  · exact ⟨hInv.q_nonempty, hInv.q_sorted, hInv.q_bounds⟩
  · exact ⟨hInv.f_nonempty A hAF, hInv.f_sorted A hAF, hInv.f_bounds A hAF⟩

/-- **(4) Unstarredness (`yildizsiz`)**:
    For all `N >= 17` and every `x : Nat`, there exists `A in l6FullFamily N` with `x notin A`. -/
theorem l6_unstarred_all_ge_17 (N : Nat) (hN : 17 ≤ N) :
    ∀ x : Nat, ∃ A ∈ l6FullFamily N, x ∉ A := by
  have hInv := l6_starInv_all_ge_17 N hN
  intro x
  by_cases hx9 : x = 9
  · subst hx9
    exact ⟨l6Q N, List.mem_cons_self .., hInv.q_no9⟩
  · by_cases hx2 : x = 2
    · subst hx2
      refine ⟨[3, 9], List.mem_cons_of_mem _ hInv.f_has39, ?_⟩
      simp
    · refine ⟨[2, 9], List.mem_cons_of_mem _ hInv.f_has29, ?_⟩
      simp [hx2, hx9]

private theorem pairwise_from_nodup_symm {LL : List (List Nat)}
    (hnd : LL.Nodup)
    (hsym : ∀ A ∈ LL, ∀ B ∈ LL, A ≠ B -> IsNonemptyAP (interList A B)) :
    LL.Pairwise (fun A B => IsNonemptyAP (interList A B)) := by
  induction LL with
  | nil => exact List.Pairwise.nil
  | cons A rest ih =>
    cases hnd with
    | cons hAnot hrest_nd =>
      refine List.Pairwise.cons ?_ (ih hrest_nd fun X hX Y hY hne =>
        hsym X (List.mem_cons_of_mem A hX) Y (List.mem_cons_of_mem A hY) hne)
      intro B hB
      have hne : A ≠ B := fun heq => hAnot B hB heq
      exact hsym A (List.mem_cons_self ..) B (List.mem_cons_of_mem A hB) hne

/-- **(5) Pairwise Non-Empty AP-Intersection Property**:
    For all `N >= 17`, every distinct pair `A, B in l6FullFamily N` intersects in a non-empty AP
    (both in `forall A != B` form and `List.Pairwise` form). -/
theorem l6_pairwise_ap_all_ge_17 (N : Nat) (hN : 17 ≤ N) :
    (∀ A ∈ l6FullFamily N, ∀ B ∈ l6FullFamily N, A ≠ B -> IsNonemptyAP (interList A B)) ∧
    (l6FullFamily N).Pairwise (fun A B => IsNonemptyAP (interList A B)) := by
  have hInv := l6_starInv_all_ge_17 N hN
  have hsym : ∀ A ∈ l6FullFamily N, ∀ B ∈ l6FullFamily N,
      A ≠ B -> IsNonemptyAP (interList A B) := by
    intro A hA B hB hne
    rcases List.mem_cons.mp hA with rfl | hAF
    · rcases List.mem_cons.mp hB with rfl | hBF
      · exact (hne rfl).elim
      · rw [interList_comm hInv.q_sorted (hInv.f_sorted B hBF)]
        exact hInv.f_meetQ B hBF
    · rcases List.mem_cons.mp hB with rfl | hBF
      · exact hInv.f_meetQ A hAF
      · exact hInv.f_pairs A hAF B hBF hne
  exact ⟨hsym, pairwise_from_nodup_symm (l6_nodup_all_ge_17 N hN).2 hsym⟩

private theorem l6QAux_mem_iff (k : Nat) (x : Nat) :
    x ∈ l6QAux k ↔ 1 ≤ x ∧ x ≤ 17 + k ∧ x ≠ 9 ∧ x ∉ l6CAbs := by
  induction k with
  | zero =>
    simp only [l6QAux, Nat.add_zero]
    by_cases hx17 : x < 18
    · have hmem : x ∈ List.range 18 := List.mem_range.mpr hx17
      have hbeq := beq_iff_eq.mp (List.all_eq_true.mp b17_q_exact_range x hmem)
      constructor
      · intro hxQ
        have ht : memNat x l6Q17 = true := memNat_eq_true_iff.mpr hxQ
        rw [ht] at hbeq
        have hrhs : (inIcc17 x && (x != 9) && !memNat x l6CAbs) = true := hbeq.symm
        simp only [inIcc17, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hrhs
        have hnotC : memNat x l6CAbs = false := by
          cases hm : memNat x l6CAbs with
          | false => rfl
          | true => rw [hm] at hrhs; simp at hrhs
        exact ⟨hrhs.1.1.1, hrhs.1.1.2, hrhs.1.2, memNat_eq_false_iff.mp hnotC⟩
      · rintro ⟨h1, h17, hne9, hnotC⟩
        have h17b : inIcc17 x = true := by simp [inIcc17, h1, h17]
        have h9b : (x != 9) = true := bne_iff_ne.mpr hne9
        have hcb : (!memNat x l6CAbs) = true := by
          rw [memNat_eq_false_iff.mpr hnotC]; rfl
        rw [h17b, h9b, hcb] at hbeq
        exact memNat_eq_true_iff.mp (by simpa using hbeq)
    · constructor
      · intro hxQ
        have hb := (l6_base17_starInv.q_bounds x hxQ).2
        omega
      · rintro ⟨_, h17, _, _⟩
        omega
  | succ m ih =>
    simp only [l6QAux, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨h1, hle, h9, hnotC⟩ | rfl)
      · exact ⟨h1, by omega, h9, hnotC⟩
      · refine ⟨by omega, by omega, by omega, ?_⟩
        simp only [l6CAbs, List.mem_cons, List.not_mem_nil, or_false]
        omega
    · rintro ⟨h1, hle, h9, hnotC⟩
      by_cases heq : x = 17 + m + 1
      · exact Or.inr heq
      · exact Or.inl ⟨h1, by omega, h9, hnotC⟩

/-- **Exact Characterization of `l6Q N`**:
    For all `N >= 17`, `x in l6Q N <-> x in [1..N] \ {1, 7, 9, 10, 13}`. -/
theorem l6Q_mem_iff (N : Nat) (hN : 17 ≤ N) (x : Nat) :
    x ∈ l6Q N ↔ 1 ≤ x ∧ x ≤ N ∧ x ≠ 9 ∧ x ∉ l6CAbs := by
  unfold l6Q
  rw [l6QAux_mem_iff (N - 17) x]
  have hk : 17 + (N - 17) = N := by omega
  rw [hk]

/-- **Combined Master Theorem (`K4-E272-L6-GEN-CROOKED-N17-25-20261222`)**:
    Unifies all 5 universal properties for EVERY `N >= 17` with ZERO `decide`. -/
theorem l6_universal_crooked_family_all_ge_17 :
    ∀ N : Nat, 17 ≤ N ->
      (l6StarFamily N).Nodup ∧
      (l6FullFamily N).Nodup ∧
      (l6StarFamily N).length + 2 = N * (N - 1) / 2 ∧
      (l6FullFamily N).length = N * (N - 1) / 2 - 1 ∧
      (∀ A ∈ l6FullFamily N, A ≠ [] ∧ A.Pairwise (· < ·) ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ N)) ∧
      (∀ x : Nat, ∃ A ∈ l6FullFamily N, x ∉ A) ∧
      (∀ A ∈ l6FullFamily N, ∀ B ∈ l6FullFamily N, A ≠ B -> IsNonemptyAP (interList A B)) := by
  intro N hN
  have hnd := l6_nodup_all_ge_17 N hN
  have hlen := l6_length_all_ge_17 N hN
  exact ⟨hnd.1, hnd.2, hlen.1, hlen.2.2.2.1,
    l6_wellFormed_all_ge_17 N hN,
    l6_unstarred_all_ge_17 N hN,
    (l6_pairwise_ap_all_ge_17 N hN).1⟩

#print axioms isAPList_iff_isNonemptyAP
#print axioms l6_crooked_4sets_not_ap
#print axioms stepExtend_preserves_starInv
#print axioms l6_universal_crooked_family_all_ge_17

end Erdos272L6Universal
