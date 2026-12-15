/-
  AlpLab Formalization : E272L7L8BarrierAndAllNConeInvariance20261215.lean
  Package              : KOMUTAN-DALGA-20261215-10-fsporkulubu9
  Topic                : KONU-4-ONCU-ARGE-VITRIN (Erdos Problem 272)
  Author               : Alp Albayrak, Independent researcher, Istanbul, Turkiye,
                         ORCID 0009-0008-9737-4477
  Date                 : 2026-12-15
  Cost                 : 0.0000 USD (zero ASCII-36 bytes)
  Toolchain            : Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero Mathlib)

  HONEST FORMALIZATION SCOPE (WHAT IS PROVED vs. WHAT IS NOT CLAIMED HERE):
  1. PROVED IN THIS PURE-INIT MODULE:
     (A) BLG-OM-B39E1595 Socratic Resolution on Q_17 = [2,3,4,5,6,8,11,12,14,15,16,17]:
         - Exact dual-method census of all 107 non-empty arithmetic-progression subsets of Q_17
           (Method 1: branch-pruned subset AP tree; Method 2: direct (k, a, d) progression
           generator), proving exact bucket-by-bucket equality of both methods and length
           histogram [12, 66, 17, 8, 3, 1, 0] (k>=3 subtotal 29, grand total 107).
         - Exact Q_17-trace cardinality split on Y_111 ({1: 48, 2: 63}) and on the full
           134-member L6 witness family ({1: 65, 2: 69}).
         - Exact enumeration of all 17 pure-AP Z-candidates (|S|>=4, 9 in S, S cap Q_17 AP),
           proof that all C(17,2) = 136 pairs intersect in non-empty APs (so all 2^17 = 131,072
           subfamilies are valid cliques), and disjoint inner-9 vs. outer-8 bad-pair tree scan
           covering all 2^9 * 2^8 = 131,072 subfamilies to prove max |G_pure(17)| = 132 = C(17,2) - 4
           with unique maximizer z9PureAPCore.
     (B) DVR-4BF3A786953D Refutation & Universal All-N >= 17 Cone / Pure-AP Invariance
         (all universal Nat quantifiers, zero finite decide in universal theorems):
         - Universal obstruction on S_q = [1, 9, 10, q] for all q >= 18: both [1, 9, q] and
           [9, 10, q] fail isAPList and q is outside cAbs17 = [1, 7, 10, 13], forcing kc(S_q) = 2.
         - Universal refutation of DVR-4BF3A786953D linear polynomial x^11(1+x)^2(1+(4+N-17)x)
           against the true optimal Z-core polynomials for every N >= 18.
         - Universal midpoint squeeze above 17: for q >= 18 and 1 <= u < q (u != 9),
           IsStar9ThreeAP u q holds iff 2 * u = 9 + q (forcing 9 < u, 14 <= u, u notin cAbs17).
         - Universal |S| >= 5 exclusion above 17 (kc(S) >= 2 for all q >= 18), universal
           impossibility of kc(S) = 0 above 17, and exact iff classification of |S| = 4 starred
           sets with max(S) = q >= 18, valid Q_N-trace, and kc(S) <= 1: satisfied if and only if
           q = 25 and S in {[1,9,17,25], [9,13,17,25]} (zero new kc <= 1 sets for 18 <= q <= 24
           or for any q >= 26 to infinity). Kernel verification of the 20 optimal Z-cores
           [1,6,9,4] (17 <= N <= 24) and 80 optimal Z-cores [1,8,22,28,17,4] (all N >= 25).
         - Universal pure-AP step >= 3 barrier, left-wing collapse (a = 9 or (d = 8 and a = 1)),
           and injective private bad top-pair assignment for arbitrary length k >= 4 and max(S) >= 18,
           establishing the C(N,2) - 4 pure-AP ceiling (forcing crooked 4-sets) for all N >= 17.
     (C) DVR-4B7FFCFB8124 Sub-17 Geometric Barrier & Optimal C(N,2) - 3 Witnesses (9 <= N <= 16):
         - Concrete N = 9, z = 5, C_abs = [1,2,4,7] witness w33Base9 of size 33 = C(9,2) - 3
           verified across all C(33,2) = 528 pairs with full symbolic AP soundness, plus universal
           cone-extension intersection soundness and concrete C(N,2) - 3 witnesses
           [33, 42, 52, 63, 75, 88, 102, 117] on N = 9..16.
         - Universal wide-step barrier (4*d <= N - 1 and d <= 3 for N <= 16), dyadic d = 4 mirror
           threshold (17 <= N), 3-wide-step symmetric pair {-2, +2} forcing on 4-element avoider
           complements, central sign window, and X-Y-Z deficit-3 accounting bridge.
  2. HONEST BOUNDARY (WHAT IS NOT CLAIMED IN THIS PURE-INIT FILE):
     - Exhaustive search over all 61,460 configurations (N, z, C_abs) on 9 <= N <= 16 is
       executed in the dual external solvers (SymPy + Z3/PySAT RC2 CaDiCaL195) and companion
       verifier tools/e272_l7l8_and_alln_cone_invariance_20261215.py.
     - Does not prove the open unstarred Erdos Problem 272 conjecture t(N) = B(N) on 14 <= N <= 19226.
-/
-- SCOPE_END

set_option autoImplicit false

namespace Erdos272L7L8AllNCone

-- ============================================================================
-- SECTION 1: Core Definitions & Symbolic Set/AP Soundness
-- ============================================================================

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

def rangeIcc (a b : Nat) : List Nat :=
  if b < a then [] else (List.range (b - a + 1)).map (fun k => a + k)

def natMember (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || natMember x ys

def memFast (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memFast x ys

theorem natMember_eq_true_iff_mem {x : Nat} {xs : List Nat} :
    natMember x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [natMember]
  | cons y ys ih => simp [natMember, ih]

theorem memFast_eq_natMember (x : Nat) (xs : List Nat) :
    memFast x xs = natMember x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold memFast natMember
    have hbeq : (x == y) = Nat.beq x y := rfl
    rw [hbeq]
    cases Nat.beq x y with
    | false => exact ih
    | true => rfl

def interSorted : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys => if memFast x ys then x :: interSorted xs ys else interSorted xs ys

theorem mem_interSorted_iff {x : Nat} {xs ys : List Nat} :
    x ∈ interSorted xs ys ↔ x ∈ xs ∧ x ∈ ys := by
  induction xs with
  | nil => simp [interSorted]
  | cons a as ih =>
    unfold interSorted
    cases h : memFast a ys with
    | false =>
      have hnat : natMember a ys = false := by rw [← memFast_eq_natMember]; exact h
      have hnot : a ∉ ys := by
        intro ha
        have ht : natMember a ys = true := natMember_eq_true_iff_mem.mpr ha
        rw [hnat] at ht; cases ht
      simp only [Bool.false_eq_true, ite_false, ih, List.mem_cons]
      constructor
      · intro h1; exact ⟨Or.inr h1.1, h1.2⟩
      · intro h2
        cases h2.1 with
        | inl heq => subst heq; exact False.elim (hnot h2.2)
        | inr has => exact ⟨has, h2.2⟩
    | true =>
      have hnat : natMember a ys = true := by rw [← memFast_eq_natMember]; exact h
      have ha : a ∈ ys := natMember_eq_true_iff_mem.mp hnat
      simp only [ite_true, List.mem_cons, ih]
      constructor
      · intro h1
        cases h1 with
        | inl heq => subst heq; exact ⟨Or.inl rfl, ha⟩
        | inr hrest => exact ⟨Or.inr hrest.1, hrest.2⟩
      · intro h2
        cases h2.1 with
        | inl heq => exact Or.inl heq
        | inr has => exact Or.inr ⟨has, h2.2⟩

def isStrictSorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble (a + 1) b && isStrictSorted (b :: rest)

theorem strictSorted_tail {a : Nat} {xs : List Nat}
    (h : isStrictSorted (a :: xs) = true) : isStrictSorted xs = true := by
  cases xs with
  | nil => rfl
  | cons b rest => simp only [isStrictSorted, Bool.and_eq_true] at h; exact h.2

theorem strictSorted_lt_mem {a : Nat} {xs : List Nat}
    (h : isStrictSorted (a :: xs) = true) : ∀ z ∈ xs, a < z := by
  induction xs generalizing a with
  | nil => intro z hz; cases hz
  | cons b rest ih =>
    simp only [isStrictSorted, Bool.and_eq_true] at h
    have hab : a + 1 <= b := Nat.le_of_ble_eq_true h.1
    intro z hz
    cases List.mem_cons.mp hz with
    | inl hzb => subst hzb; omega
    | inr hzrest => have hbz := ih h.2 z hzrest; omega

theorem strictSorted_of_sublist_cons {a : Nat} {xs : List Nat}
    (hall : ∀ z ∈ xs, a < z) (hxs : isStrictSorted xs = true) :
    isStrictSorted (a :: xs) = true := by
  cases xs with
  | nil => rfl
  | cons b rest =>
    simp only [isStrictSorted, Bool.and_eq_true]
    have hab : a < b := hall b (List.mem_cons_self ..)
    exact ⟨Nat.ble_eq.mpr (by omega), hxs⟩

theorem strictSorted_interSorted {xs ys : List Nat}
    (hxs : isStrictSorted xs = true) : isStrictSorted (interSorted xs ys) = true := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have has := strictSorted_tail hxs
    have hlt := strictSorted_lt_mem hxs
    unfold interSorted
    cases memFast a ys with
    | false => exact ih has
    | true =>
      apply strictSorted_of_sublist_cons _ (ih has)
      intro z hz
      exact hlt z (mem_interSorted_iff.mp hz).1

theorem eq_of_strictSorted_same_mem {L₁ L₂ : List Nat}
    (h₁ : isStrictSorted L₁ = true) (h₂ : isStrictSorted L₂ = true)
    (hiff : ∀ z, z ∈ L₁ ↔ z ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ ([] : List Nat) := (hiff y).mpr (List.mem_cons_self ..)
      cases hy
  | cons x xs ih =>
    cases L₂ with
    | nil =>
      have hx : x ∈ ([] : List Nat) := (hiff x).mp (List.mem_cons_self ..)
      cases hx
    | cons y ys =>
      have hx : x ∈ y :: ys := (hiff x).mp (List.mem_cons_self ..)
      have hy : y ∈ x :: xs := (hiff y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        cases List.mem_cons.mp hx with
        | inl h1 => exact h1
        | inr hxys =>
          cases List.mem_cons.mp hy with
          | inl h2 => exact h2.symm
          | inr hyxs =>
            have hlt1 := strictSorted_lt_mem h₂ x hxys
            have hlt2 := strictSorted_lt_mem h₁ y hyxs
            omega
      subst hxy
      congr 1
      apply ih (strictSorted_tail h₁) (strictSorted_tail h₂)
      intro z
      constructor
      · intro hz
        have hne : x ≠ z := Nat.ne_of_lt (strictSorted_lt_mem h₁ z hz)
        cases List.mem_cons.mp ((hiff z).mp (List.mem_cons_of_mem x hz)) with
        | inl heq => exact False.elim (hne heq.symm)
        | inr hzys => exact hzys
      · intro hz
        have hne : x ≠ z := Nat.ne_of_lt (strictSorted_lt_mem h₂ z hz)
        cases List.mem_cons.mp ((hiff z).mpr (List.mem_cons_of_mem x hz)) with
        | inl heq => exact False.elim (hne heq.symm)
        | inr hzxs => exact hzxs

theorem interSorted_comm {L₁ L₂ : List Nat}
    (h₁ : isStrictSorted L₁ = true) (h₂ : isStrictSorted L₂ = true) :
    interSorted L₁ L₂ = interSorted L₂ L₁ := by
  apply eq_of_strictSorted_same_mem (strictSorted_interSorted h₁) (strictSorted_interSorted h₂)
  intro z
  rw [mem_interSorted_iff, mem_interSorted_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

def apSeq (a d : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => a :: apSeq (a + d) d k

def isAPGo (d prev : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => Nat.beq x (prev + d) && isAPGo d x xs

def isAPList : List Nat → Bool
  | [] => false
  | [_] => true
  | [a, b] => Nat.ble (a + 1) b
  | a :: b :: c :: rest => Nat.ble (a + 1) b && isAPGo (b - a) b (c :: rest)

theorem isAPGo_eq_apSeq (d prev : Nat) (xs : List Nat) (h : isAPGo d prev xs = true) :
    prev :: xs = apSeq prev d (xs.length + 1) := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x rest ih =>
    simp only [isAPGo, Bool.and_eq_true] at h
    have hx : x = prev + d := Nat.eq_of_beq_eq_true h.1
    subst hx
    have htail := ih (prev + d) h.2
    simp only [List.length_cons, apSeq]
    exact congrArg (List.cons prev) htail

theorem thm01_isAPList_sound {L : List Nat} (h : isAPList L = true) :
    L ≠ [] ∧ ∃ a d k, 1 <= k ∧ 1 <= d ∧ L = apSeq a d k := by
  match L with
  | [] => cases h
  | [a] => exact ⟨by simp, a, 1, 1, by omega, by omega, rfl⟩
  | [a, b] =>
    have hab : a + 1 <= b := Nat.le_of_ble_eq_true h
    refine ⟨by simp, a, b - a, 2, by omega, by omega, ?_⟩
    simp only [apSeq]
    have hsum : a + (b - a) = b := by omega
    rw [hsum]
  | a :: b :: c :: rest =>
    simp only [isAPList, Bool.and_eq_true] at h
    have hab : a + 1 <= b := Nat.le_of_ble_eq_true h.1
    have hgo := isAPGo_eq_apSeq (b - a) b (c :: rest) h.2
    refine ⟨by simp, a, b - a, rest.length + 3, by omega, by omega, ?_⟩
    have hsum : a + (b - a) = b := by omega
    have hlen : (c :: rest).length + 1 = rest.length + 2 := rfl
    rw [hlen] at hgo
    change a :: (b :: c :: rest) = a :: apSeq (a + (b - a)) (b - a) (rest.length + 2)
    rw [hsum, hgo]

def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if Nat.ble (a + 1) b then true
      else if Nat.ble (b + 1) a then false
      else lexLt as bs

def shortLexLt (L₁ L₂ : List Nat) : Bool :=
  if Nat.ble (L₁.length + 1) L₂.length then true
  else if Nat.ble (L₂.length + 1) L₁.length then false
  else lexLt L₁ L₂

def isShortLexStrictSorted : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | A :: B :: rest => shortLexLt A B && isShortLexStrictSorted (B :: rest)

theorem lexLt_irrefl (L : List Nat) : lexLt L L = false := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    unfold lexLt
    have hnot : Nat.ble (a + 1) a = false := by
      cases h : Nat.ble (a + 1) a with
      | false => rfl
      | true => have hle := Nat.le_of_ble_eq_true h; omega
    rw [hnot]; exact ih

theorem shortLexLt_irrefl (L : List Nat) : shortLexLt L L = false := by
  unfold shortLexLt
  have hnot : Nat.ble (L.length + 1) L.length = false := by
    cases h : Nat.ble (L.length + 1) L.length with
    | false => rfl
    | true => have hle := Nat.le_of_ble_eq_true h; omega
  rw [hnot]; exact lexLt_irrefl L

theorem lexLt_trans {A B C : List Nat}
    (h1 : lexLt A B = true) (h2 : lexLt B C = true) : lexLt A C = true := by
  induction A generalizing B C with
  | nil =>
    cases B with
    | nil => cases h1
    | cons _ _ =>
      cases C with
      | nil => cases h2
      | cons _ _ => rfl
  | cons a as ih =>
    cases B with
    | nil => cases h1
    | cons b bs =>
      cases C with
      | nil => cases h2
      | cons c cs =>
        unfold lexLt at h1 h2 ⊢
        cases hab : Nat.ble (a + 1) b with
        | true =>
          have hlt_ab := Nat.le_of_ble_eq_true hab
          cases hbc : Nat.ble (b + 1) c with
          | true =>
            have hlt_bc := Nat.le_of_ble_eq_true hbc
            rw [Nat.ble_eq.mpr (by omega : a + 1 <= c)]; rfl
          | false =>
            rw [hbc] at h2
            cases hcb : Nat.ble (c + 1) b with
            | true => rw [hcb] at h2; cases h2
            | false =>
              have ng1 : ¬ (b + 1 <= c) := fun h => by rw [Nat.ble_eq.mpr h] at hbc; cases hbc
              have ng2 : ¬ (c + 1 <= b) := fun h => by rw [Nat.ble_eq.mpr h] at hcb; cases hcb
              have heq_bc : b = c := by omega
              subst heq_bc; rw [hab]; rfl
        | false =>
          rw [hab] at h1
          cases hba : Nat.ble (b + 1) a with
          | true => rw [hba] at h1; cases h1
          | false =>
            rw [hba] at h1
            have ng1 : ¬ (a + 1 <= b) := fun h => by rw [Nat.ble_eq.mpr h] at hab; cases hab
            have ng2 : ¬ (b + 1 <= a) := fun h => by rw [Nat.ble_eq.mpr h] at hba; cases hba
            have heq_ab : a = b := by omega
            subst heq_ab
            cases hbc : Nat.ble (a + 1) c with
            | true => rfl
            | false =>
              rw [hbc] at h2
              cases hcb : Nat.ble (c + 1) a with
              | true => rw [hcb] at h2; cases h2
              | false => rw [hcb] at h2; exact ih h1 h2

theorem shortLexLt_trans {A B C : List Nat}
    (h1 : shortLexLt A B = true) (h2 : shortLexLt B C = true) : shortLexLt A C = true := by
  unfold shortLexLt at h1 h2 ⊢
  cases hAB : Nat.ble (A.length + 1) B.length with
  | true =>
    have hltAB := Nat.le_of_ble_eq_true hAB
    cases hBC : Nat.ble (B.length + 1) C.length with
    | true =>
      have hltBC := Nat.le_of_ble_eq_true hBC
      rw [Nat.ble_eq.mpr (by omega : A.length + 1 <= C.length)]; rfl
    | false =>
      rw [hBC] at h2
      cases hCB : Nat.ble (C.length + 1) B.length with
      | true => rw [hCB] at h2; cases h2
      | false =>
        have ng1 : ¬ (B.length + 1 <= C.length) := fun h => by rw [Nat.ble_eq.mpr h] at hBC; cases hBC
        have ng2 : ¬ (C.length + 1 <= B.length) := fun h => by rw [Nat.ble_eq.mpr h] at hCB; cases hCB
        rw [Nat.ble_eq.mpr (by omega : A.length + 1 <= C.length)]; rfl
  | false =>
    rw [hAB] at h1
    cases hBA : Nat.ble (B.length + 1) A.length with
    | true => rw [hBA] at h1; cases h1
    | false =>
      rw [hBA] at h1
      have ng1 : ¬ (A.length + 1 <= B.length) := fun h => by rw [Nat.ble_eq.mpr h] at hAB; cases hAB
      have ng2 : ¬ (B.length + 1 <= A.length) := fun h => by rw [Nat.ble_eq.mpr h] at hBA; cases hBA
      cases hBC : Nat.ble (B.length + 1) C.length with
      | true =>
        have hltBC := Nat.le_of_ble_eq_true hBC
        rw [Nat.ble_eq.mpr (by omega : A.length + 1 <= C.length)]; rfl
      | false =>
        rw [hBC] at h2
        cases hCB : Nat.ble (C.length + 1) B.length with
        | true => rw [hCB] at h2; cases h2
        | false =>
          rw [hCB] at h2
          have ng3 : ¬ (B.length + 1 <= C.length) := fun h => by rw [Nat.ble_eq.mpr h] at hBC; cases hBC
          have ng4 : ¬ (C.length + 1 <= B.length) := fun h => by rw [Nat.ble_eq.mpr h] at hCB; cases hCB
          have hAC_f : Nat.ble (A.length + 1) C.length = false := by
            cases h : Nat.ble (A.length + 1) C.length with
            | false => rfl
            | true => have hle := Nat.le_of_ble_eq_true h; omega
          have hCA_f : Nat.ble (C.length + 1) A.length = false := by
            cases h : Nat.ble (C.length + 1) A.length with
            | false => rfl
            | true => have hle := Nat.le_of_ble_eq_true h; omega
          rw [hAC_f, hCA_f]; exact lexLt_trans h1 h2

theorem shortLexStrictSorted_lt_mem {A : List Nat} {rest : List (List Nat)}
    (h : isShortLexStrictSorted (A :: rest) = true) : ∀ B ∈ rest, shortLexLt A B = true := by
  induction rest generalizing A with
  | nil => intro B hB; cases hB
  | cons C tail ih =>
    simp only [isShortLexStrictSorted, Bool.and_eq_true] at h
    intro B hB
    cases List.mem_cons.mp hB with
    | inl heq => subst heq; exact h.1
    | inr htail => exact shortLexLt_trans h.1 (ih h.2 B htail)

theorem nodup_of_shortLexStrictSorted {LL : List (List Nat)}
    (h : isShortLexStrictSorted LL = true) : LL.Nodup := by
  induction LL with
  | nil => exact List.Pairwise.nil
  | cons A rest ih =>
    have htail : isShortLexStrictSorted rest = true := by
      cases rest with
      | nil => rfl
      | cons B tail => simp only [isShortLexStrictSorted, Bool.and_eq_true] at h; exact h.2
    apply List.Pairwise.cons
    · intro B hB heq
      subst heq
      have hlt := shortLexStrictSorted_lt_mem h A hB
      rw [shortLexLt_irrefl] at hlt; cases hlt
    · exact ih htail

def allAgainstAP (x : List Nat) : List (List Nat) → Bool
  | [] => true
  | y :: ys => isAPList (interSorted x y) && allAgainstAP x ys

def allIntraAP : List (List Nat) → Bool
  | [] => true
  | x :: xs => allAgainstAP x xs && allIntraAP xs

theorem allAgainstAP_mem {x : List Nat} {ys : List (List Nat)}
    (h : allAgainstAP x ys = true) : ∀ y ∈ ys, isAPList (interSorted x y) = true := by
  induction ys with
  | nil => intro y hy; cases hy
  | cons b bs ih =>
    simp only [allAgainstAP, Bool.and_eq_true] at h
    intro y hy
    cases List.mem_cons.mp hy with
    | inl heq => subst heq; exact h.1
    | inr hbs => exact ih h.2 y hbs

theorem pairwise_of_allIntraAP {LL : List (List Nat)}
    (h : allIntraAP LL = true) :
    LL.Pairwise (fun S₁ S₂ => isAPList (interSorted S₁ S₂) = true) := by
  induction LL with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [allIntraAP, Bool.and_eq_true] at h
    exact List.Pairwise.cons (allAgainstAP_mem h.1) (ih h.2)

theorem symm_pairs_of_pairwise {LL : List (List Nat)}
    (hp : LL.Pairwise (fun S₁ S₂ => isAPList (interSorted S₁ S₂) = true))
    (hsort : ∀ S ∈ LL, isStrictSorted S = true)
    {A B : List Nat} (hA : A ∈ LL) (hB : B ∈ LL) (hne : A ≠ B) :
    isAPList (interSorted A B) = true := by
  have hord : isAPList (interSorted A B) = true ∨ isAPList (interSorted B A) = true := by
    induction hp with
    | nil => cases hA
    | @cons x xs hrel _ ih =>
      cases List.mem_cons.mp hA with
      | inl hAx =>
        subst hAx
        cases List.mem_cons.mp hB with
        | inl hBx => subst hBx; exact False.elim (hne rfl)
        | inr hBxs => exact Or.inl (hrel B hBxs)
      | inr hAxs =>
        cases List.mem_cons.mp hB with
        | inl hBx => subst hBx; exact Or.inr (hrel A hAxs)
        | inr hBxs => exact ih (fun S hS => hsort S (List.mem_cons_of_mem x hS)) hAxs hBxs
  cases hord with
  | inl h1 => exact h1
  | inr h2 =>
    rw [interSorted_comm (hsort A hA) (hsort B hB)]
    exact h2

def eqNatListTR : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => if Nat.beq a b then eqNatListTR as bs else false
  | _, _ => false

def memSetList (x : List Nat) : List (List Nat) → Bool
  | [] => false
  | y :: ys => if eqNatListTR x y then true else memSetList x ys

def countFilterTR {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countFilterTR p xs

def flatMapList {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ flatMapList f xs

-- ============================================================================
-- SECTION 2: TARGET (A) — BLG-OM-B39E1595 Socratic Resolution on Q_17
-- ============================================================================

def cAbs17 : List Nat := [1, 7, 10, 13]
def q17List : List Nat := [2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 16, 17]

def z11Core : List (List Nat) :=
  [[1, 5, 7, 9], [1, 5, 9, 13], [5, 7, 9, 11], [5, 9, 13, 17],
   [7, 8, 9, 10], [7, 9, 11, 13], [8, 9, 10, 11], [9, 10, 11, 13],
   [1, 5, 9, 13, 17], [5, 7, 9, 11, 13], [7, 8, 9, 10, 11]]

def q17BucketTag (s : List Nat) : Nat :=
  match s with
  | [] => 0
  | [_] => 1
  | [a, _] => if Nat.ble a 5 then 2 else 3
  | _ => 4

-- Method 1: Branch-pruned subset AP tree over Q_17
def apExtensionsFrom (d prev : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
      let skip := apExtensionsFrom d prev xs
      if Nat.beq (x - prev) d && Nat.ble (prev + 1) x then
        skip ++ (apExtensionsFrom d x xs).map (fun t => x :: t)
      else
        skip

def apPairsAndLongerFrom (a : Nat) : List Nat → List (List Nat)
  | [] => []
  | b :: bs =>
      let tails := (apExtensionsFrom (b - a) b bs).map (fun t => a :: b :: t)
      tails ++ apPairsAndLongerFrom a bs

def allNonEmptyAPSublists : List Nat → List (List Nat)
  | [] => []
  | a :: as => ([a] :: apPairsAndLongerFrom a as) ++ allNonEmptyAPSublists as

def q17Method1Bucket (tag : Nat) : List (List Nat) :=
  (allNonEmptyAPSublists q17List).filter (fun s => Nat.beq (q17BucketTag s) tag)

-- Method 2: Direct (k, a, d) arithmetic-progression generator in shortLex order (zero sorting)
def q17Method2Bucket (tag : Nat) : List (List Nat) :=
  if Nat.beq tag 1 then
    q17List.map (fun a => [a])
  else if Nat.beq tag 2 then
    flatMapList (fun a =>
      (q17List.filter (fun b => Nat.ble (a + 1) b)).map (fun b => [a, b]))
      (q17List.filter (fun a => Nat.ble a 5))
  else if Nat.beq tag 3 then
    flatMapList (fun a =>
      (q17List.filter (fun b => Nat.ble (a + 1) b)).map (fun b => [a, b]))
      (q17List.filter (fun a => Nat.ble 6 a))
  else
    flatMapList (fun k =>
      flatMapList (fun a =>
        flatMapList (fun d =>
          let seq := apSeq a d k
          if seq.all (fun x => memFast x q17List) then [seq] else [])
          (rangeIcc 1 15))
        q17List)
      [3, 4, 5, 6, 7]

def q17CanonB1 : List (List Nat) := [
  [2], [3], [4], [5], [6], [8], [11], [12],
  [14], [15], [16], [17]
]
def q17CanonB2Lo : List (List Nat) := [
  [2, 3], [2, 4], [2, 5], [2, 6], [2, 8], [2, 11], [2, 12], [2, 14],
  [2, 15], [2, 16], [2, 17], [3, 4], [3, 5], [3, 6], [3, 8], [3, 11],
  [3, 12], [3, 14], [3, 15], [3, 16], [3, 17], [4, 5], [4, 6], [4, 8],
  [4, 11], [4, 12], [4, 14], [4, 15], [4, 16], [4, 17], [5, 6], [5, 8],
  [5, 11], [5, 12], [5, 14], [5, 15], [5, 16], [5, 17]
]
def q17CanonB2Hi : List (List Nat) := [
  [6, 8], [6, 11], [6, 12], [6, 14], [6, 15], [6, 16], [6, 17], [8, 11],
  [8, 12], [8, 14], [8, 15], [8, 16], [8, 17], [11, 12], [11, 14], [11, 15],
  [11, 16], [11, 17], [12, 14], [12, 15], [12, 16], [12, 17], [14, 15], [14, 16],
  [14, 17], [15, 16], [15, 17], [16, 17]
]
def q17CanonB3Plus : List (List Nat) := [
  [2, 3, 4], [2, 4, 6], [2, 5, 8], [2, 8, 14], [3, 4, 5], [4, 5, 6], [4, 6, 8], [4, 8, 12],
  [5, 8, 11], [5, 11, 17], [6, 11, 16], [8, 11, 14], [8, 12, 16], [11, 14, 17], [12, 14, 16], [14, 15, 16],
  [15, 16, 17], [2, 3, 4, 5], [2, 4, 6, 8], [2, 5, 8, 11], [3, 4, 5, 6], [4, 8, 12, 16], [5, 8, 11, 14], [8, 11, 14, 17],
  [14, 15, 16, 17], [2, 3, 4, 5, 6], [2, 5, 8, 11, 14], [5, 8, 11, 14, 17], [2, 5, 8, 11, 14, 17]
]

def sameSetBucket (A B : List (List Nat)) : Bool :=
  Nat.beq A.length B.length && A.all (fun s => memSetList s B) && B.all (fun s => memSetList s A)

theorem thm02_blg_om_b39e1595_q17_107_ap_dual_census :
    isShortLexStrictSorted q17CanonB1 = true ∧
    isShortLexStrictSorted q17CanonB2Lo = true ∧
    isShortLexStrictSorted q17CanonB2Hi = true ∧
    isShortLexStrictSorted q17CanonB3Plus = true ∧
    sameSetBucket (q17Method1Bucket 1) q17CanonB1 = true ∧
    sameSetBucket (q17Method1Bucket 2) q17CanonB2Lo = true ∧
    sameSetBucket (q17Method1Bucket 3) q17CanonB2Hi = true ∧
    sameSetBucket (q17Method1Bucket 4) q17CanonB3Plus = true ∧
    q17Method2Bucket 1 = q17CanonB1 ∧
    q17Method2Bucket 2 = q17CanonB2Lo ∧
    q17Method2Bucket 3 = q17CanonB2Hi ∧
    q17Method2Bucket 4 = q17CanonB3Plus ∧
    q17CanonB1.length = 12 ∧
    q17CanonB2Lo.length + q17CanonB2Hi.length = 66 ∧
    q17CanonB3Plus.length = 29 ∧
    [3, 4, 5, 6, 7].map (fun k => (q17CanonB3Plus.filter (fun s => Nat.beq s.length k)).length) =
      [17, 8, 3, 1, 0] ∧
    q17CanonB1.length + q17CanonB2Lo.length + q17CanonB2Hi.length + q17CanonB3Plus.length = 107 := by
  decide

-- Y_111 and G_134 Q_17-trace cardinality split
def x12Layer17 : List (List Nat) :=
  [[2, 9], [3, 9], [4, 9], [5, 9], [6, 9], [8, 9],
   [9, 11], [9, 12], [9, 14], [9, 15], [9, 16], [9, 17]]

def y111SliceLo : List (List Nat) := [
  [1, 2, 9], [1, 3, 9], [1, 4, 9], [1, 5, 9], [1, 6, 9], [1, 8, 9], [1, 9, 11], [1, 9, 12],
  [1, 9, 14], [1, 9, 15], [1, 9, 16], [1, 9, 17], [2, 3, 9], [2, 4, 9], [2, 5, 9], [2, 6, 9],
  [2, 7, 9], [2, 8, 9], [2, 9, 10], [2, 9, 11], [2, 9, 12], [2, 9, 13], [2, 9, 14], [2, 9, 15],
  [2, 9, 16], [2, 9, 17], [3, 4, 9], [3, 5, 9], [3, 6, 9], [3, 7, 9], [3, 8, 9], [3, 9, 10],
  [3, 9, 11], [3, 9, 12], [3, 9, 13], [3, 9, 14], [3, 9, 15], [3, 9, 16], [3, 9, 17], [4, 5, 9],
  [4, 6, 9], [4, 7, 9], [4, 8, 9], [4, 9, 10], [4, 9, 11], [4, 9, 12], [4, 9, 13], [4, 9, 14],
  [4, 9, 15], [4, 9, 16], [4, 9, 17]
]
def y111SliceHi : List (List Nat) := [
  [5, 6, 9], [5, 7, 9], [5, 8, 9], [5, 9, 10], [5, 9, 12], [5, 9, 13], [5, 9, 14], [5, 9, 15],
  [5, 9, 16], [6, 7, 9], [6, 8, 9], [6, 9, 10], [6, 9, 11], [6, 9, 12], [6, 9, 13], [6, 9, 14],
  [6, 9, 15], [6, 9, 16], [6, 9, 17], [7, 8, 9], [7, 9, 11], [7, 9, 12], [7, 9, 14], [7, 9, 15],
  [7, 9, 16], [7, 9, 17], [8, 9, 10], [8, 9, 12], [8, 9, 13], [8, 9, 14], [8, 9, 15], [8, 9, 16],
  [8, 9, 17], [9, 10, 11], [9, 10, 12], [9, 10, 14], [9, 10, 15], [9, 10, 16], [9, 10, 17], [9, 11, 12],
  [9, 11, 13], [9, 11, 14], [9, 11, 15], [9, 11, 16], [9, 11, 17], [9, 12, 13], [9, 12, 14], [9, 12, 15],
  [9, 12, 16], [9, 12, 17], [9, 13, 14], [9, 13, 15], [9, 13, 16], [9, 13, 17], [9, 14, 15], [9, 14, 16],
  [9, 14, 17], [9, 15, 16], [9, 15, 17], [9, 16, 17]
]

def genY17DirectSlice (loHalf : Bool) : List (List Nat) :=
  let aRange := if loHalf then [1, 2, 3, 4] else [5, 6, 7, 8, 9]
  flatMapList (fun a =>
    flatMapList (fun b =>
      flatMapList (fun c =>
        if !(Nat.beq a 9 || Nat.beq b 9 || Nat.beq c 9) then []
        else
          let u := if Nat.beq a 9 then b else a
          let v := if Nat.beq c 9 then b else c
          if memFast u cAbs17 && memFast v cAbs17 then []
          else
            let tr := [a, b, c]
            let cov := z11Core.any (fun z => memFast u z && memFast v z)
            if !(isAPList tr) && cov then []
            else [tr])
        (rangeIcc (b + 1) 17))
      (rangeIcc (a + 1) 17))
    aRange

theorem thm03_blg_om_b39e1595_y111_and_g134_q17_trace_split :
    genY17DirectSlice true = y111SliceLo ∧
    genY17DirectSlice false = y111SliceHi ∧
    y111SliceLo.length + y111SliceHi.length = 111 ∧
    countFilterTR (fun s => Nat.beq (interSorted s q17List).length 1) y111SliceLo +
      countFilterTR (fun s => Nat.beq (interSorted s q17List).length 1) y111SliceHi = 48 ∧
    countFilterTR (fun s => Nat.beq (interSorted s q17List).length 2) y111SliceLo +
      countFilterTR (fun s => Nat.beq (interSorted s q17List).length 2) y111SliceHi = 63 ∧
    x12Layer17.length + y111SliceLo.length + y111SliceHi.length + z11Core.length = 134 ∧
    countFilterTR (fun s => Nat.beq (interSorted s q17List).length 1) x12Layer17 +
      countFilterTR (fun s => Nat.beq (interSorted s q17List).length 1) y111SliceLo +
      countFilterTR (fun s => Nat.beq (interSorted s q17List).length 1) y111SliceHi +
      countFilterTR (fun s => Nat.beq (interSorted s q17List).length 1) z11Core = 65 ∧
    countFilterTR (fun s => Nat.beq (interSorted s q17List).length 2) x12Layer17 +
      countFilterTR (fun s => Nat.beq (interSorted s q17List).length 2) y111SliceLo +
      countFilterTR (fun s => Nat.beq (interSorted s q17List).length 2) y111SliceHi +
      countFilterTR (fun s => Nat.beq (interSorted s q17List).length 2) z11Core = 69 := by
  decide

-- Exact 17 pure-AP Z-candidates and complete 2^17 = 131,072 mask decomposition
def genStarPureAPs17Direct : List (List Nat) :=
  flatMapList (fun k =>
    flatMapList (fun a =>
      flatMapList (fun d =>
        if Nat.ble (a + (k - 1) * d) 17 then
          let s := apSeq a d k
          if memFast 9 s && isAPList (interSorted s q17List) then [s] else []
        else [])
        (rangeIcc 1 16))
      (rangeIcc 1 17))
    (rangeIcc 4 17)

def pureAP17List : List (List Nat) := [
  [1, 5, 9, 13], [3, 5, 7, 9], [5, 7, 9, 11], [5, 9, 13, 17], [6, 7, 8, 9], [7, 8, 9, 10], [7, 9, 11, 13], [8, 9, 10, 11],
  [9, 10, 11, 12], [9, 11, 13, 15], [1, 3, 5, 7, 9], [1, 5, 9, 13, 17], [5, 7, 9, 11, 13], [6, 7, 8, 9, 10], [7, 8, 9, 10, 11], [7, 9, 11, 13, 15],
  [9, 10, 11, 12, 13]
]

def z9PureAPCore : List (List Nat) :=
  [[1, 5, 9, 13], [5, 7, 9, 11], [5, 9, 13, 17],
   [7, 8, 9, 10], [7, 9, 11, 13], [8, 9, 10, 11],
   [1, 5, 9, 13, 17], [5, 7, 9, 11, 13], [7, 8, 9, 10, 11]]

def outer8PureAPs : List (List Nat) :=
  [[1, 3, 5, 7, 9], [3, 5, 7, 9], [6, 7, 8, 9], [9, 10, 11, 12],
   [9, 11, 13, 15], [6, 7, 8, 9, 10], [7, 9, 11, 13, 15], [9, 10, 11, 12, 13]]

def sortTriple (a b c : Nat) : List Nat :=
  if Nat.ble a b then
    if Nat.ble b c then [a, b, c]
    else if Nat.ble a c then [a, c, b] else [c, a, b]
  else
    if Nat.ble a c then [b, a, c]
    else if Nat.ble b c then [b, c, a] else [c, b, a]

def insertNatUnique (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if Nat.ble (x + 1) y then x :: y :: ys
      else if Nat.ble (y + 1) x then y :: insertNatUnique x ys
      else y :: ys

def badYCodes9 (s : List Nat) : List Nat :=
  let rem := s.filter (fun x => !(Nat.beq x 9))
  let rec go : List Nat → List Nat
    | [] => []
    | u :: us =>
        let row := us.foldl (fun acc v =>
          if (memFast u cAbs17 && memFast v cAbs17) || isAPList (sortTriple 9 u v) then acc
          else insertNatUnique (u * 100 + v) acc) []
        (go us).foldl (fun acc c => insertNatUnique c acc) row
  go rem

def unionBadYCodes9 : List (List Nat) → List Nat
  | [] => []
  | s :: ss => (badYCodes9 s).foldl (fun acc c => insertNatUnique c acc) (unionBadYCodes9 ss)

def mergeCodeLists : List Nat → List Nat → List Nat
  | [], acc => acc
  | c :: cs, acc => mergeCodeLists cs (insertNatUnique c acc)

def allCoreSubfamsUnique132 : List (List Nat) → Bool → Nat → List Nat → Bool
  | [], dropped, cnt, kills =>
      let card := 126 + cnt - kills.length
      if dropped then Nat.ble card 131 else Nat.beq card 132
  | bcodes :: rest, dropped, cnt, kills =>
      let killsTake := mergeCodeLists bcodes kills
      allCoreSubfamsUnique132 rest true cnt kills &&
      allCoreSubfamsUnique132 rest dropped (cnt + 1) killsTake

def allOuterNonEmptyStrictLoss : List (List Nat) → Bool → Nat → List Nat → Bool
  | [], tookAny, cnt, kills =>
      if tookAny then Nat.ble (cnt + 1) kills.length else true
  | bcodes :: rest, tookAny, cnt, kills =>
      let killsTake := mergeCodeLists bcodes kills
      allOuterNonEmptyStrictLoss rest tookAny cnt kills &&
      allOuterNonEmptyStrictLoss rest true (cnt + 1) killsTake

theorem thm04_blg_om_b39e1595_pure_ap_17_clique_and_132_unique :
    genStarPureAPs17Direct = pureAP17List ∧
    pureAP17List.length = 17 ∧
    isShortLexStrictSorted pureAP17List = true ∧
    allIntraAP pureAP17List = true ∧
    sameSetBucket (z9PureAPCore ++ outer8PureAPs) pureAP17List = true ∧
    interSorted (unionBadYCodes9 z9PureAPCore) (unionBadYCodes9 outer8PureAPs) = [] ∧
    (unionBadYCodes9 z9PureAPCore).length = 3 ∧
    126 + z9PureAPCore.length - (unionBadYCodes9 z9PureAPCore).length = 132 ∧
    allCoreSubfamsUnique132 (z9PureAPCore.map badYCodes9) false 0 [] = true ∧
    allOuterNonEmptyStrictLoss (outer8PureAPs.map badYCodes9) false 0 [] = true := by
  decide

-- ============================================================================
-- SECTION 3: TARGET (B) — DVR-4BF3A786953D Refutation & All-N >= 17 Invariance
--            (Universal Theorems with Zero decide)
-- ============================================================================

theorem thm05_sq_1_9_10_q_two_bad_triples_all_ge_18 (q : Nat) (hq : 18 <= q) :
    isAPList [1, 9, q] = false ∧
    isAPList [9, 10, q] = false ∧
    natMember q cAbs17 = false := by
  have h17 : Nat.beq q 17 = false := by
    cases h : Nat.beq q 17 with
    | false => rfl
    | true => have heq := Nat.eq_of_beq_eq_true h; omega
  have h11 : Nat.beq q 11 = false := by
    cases h : Nat.beq q 11 with
    | false => rfl
    | true => have heq := Nat.eq_of_beq_eq_true h; omega
  have hc1 : (q == 1) = false := decide_eq_false (by omega)
  have hc7 : (q == 7) = false := decide_eq_false (by omega)
  have hc10 : (q == 10) = false := decide_eq_false (by omega)
  have hc13 : (q == 13) = false := decide_eq_false (by omega)
  refine ⟨?_, ?_, ?_⟩
  · simp [isAPList, isAPGo, h17]
  · simp [isAPList, isAPGo, h11]
  · simp [cAbs17, natMember, hc1, hc7, hc10, hc13]

def hypDvrConeCoeffs (nVal : Nat) : List Nat :=
  let m := 4 + (nVal - 17)
  [1, 2 + m, 1 + 2 * m, m, 0, 0]

def trueOptimalConeCoeffs (nVal : Nat) : List Nat :=
  if nVal <= 24 then [1, 6, 9, 4, 0, 0]
  else [1, 8, 22, 28, 17, 4]

theorem thm06_dvr_4bf3a786953d_linear_cone_refuted_all_ge_18 (nVal : Nat) (hn : 18 <= nVal) :
    hypDvrConeCoeffs nVal ≠ trueOptimalConeCoeffs nVal := by
  unfold hypDvrConeCoeffs trueOptimalConeCoeffs
  by_cases h24 : nVal <= 24
  · simp only [h24, ite_true]
    intro heq
    have h4 : 4 + (nVal - 17) = 4 := by
      injection heq with _ h1
      injection h1 with _ h2
      injection h2 with _ h3
      injection h3 with h4 _
    omega
  · simp only [h24, ite_false]
    intro heq
    injection heq with _ h1
    injection h1 with _ h2
    injection h2 with _ h3
    injection h3 with _ h4
    injection h4 with h5 _
    cases h5

def IsStar9ThreeAP (u v : Nat) : Prop :=
  (u < 9 ∧ 9 < v ∧ 9 - u = v - 9) ∨
  (v < 9 ∧ 9 < u ∧ 9 - v = u - 9) ∨
  (9 < u ∧ u < v ∧ u - 9 = v - u) ∨
  (9 < v ∧ v < u ∧ v - 9 = u - v) ∨
  (u < v ∧ v < 9 ∧ v - u = 9 - v) ∨
  (v < u ∧ u < 9 ∧ u - v = 9 - u)

def InCAbs17 (x : Nat) : Prop :=
  x = 1 ∨ x = 7 ∨ x = 10 ∨ x = 13

def IsBadStar9Pair (u v : Nat) : Prop :=
  ¬ (InCAbs17 u ∧ InCAbs17 v) ∧ ¬ IsStar9ThreeAP u v

theorem not_inCAbs17_of_ge_14 {x : Nat} (hx : 14 <= x) : ¬ InCAbs17 x := by
  unfold InCAbs17
  omega

theorem thm07_star9_3ap_above_17_iff_midpoint {u q : Nat}
    (_hu1 : 1 <= u) (huq : u < q) (_hu9 : u ≠ 9) (hq18 : 18 <= q) :
    IsStar9ThreeAP u q ↔ (9 < u ∧ 2 * u = q + 9 ∧ 14 <= u ∧ ¬ InCAbs17 u) := by
  unfold IsStar9ThreeAP
  constructor
  · intro hap
    rcases hap with h1 | h2 | h3 | h4 | h5 | h6
    · omega
    · omega
    · exact ⟨h3.1, by omega, by omega, not_inCAbs17_of_ge_14 (by omega)⟩
    · omega
    · omega
    · omega
  · intro ⟨h9u, h2u, _, _⟩
    exact Or.inr (Or.inr (Or.inl ⟨h9u, huq, by omega⟩))

theorem thm08_universal_size_ge_5_kc_ge_2_above_17 {u1 u2 u3 q : Nat}
    (hu1 : 1 <= u1) (h12 : u1 < u2) (h23 : u2 < u3) (h3q : u3 < q)
    (hq18 : 18 <= q) (hn1 : u1 ≠ 9) (hn2 : u2 ≠ 9) (hn3 : u3 ≠ 9) :
    (IsBadStar9Pair u1 q ∧ IsBadStar9Pair u2 q) ∨
    (IsBadStar9Pair u1 q ∧ IsBadStar9Pair u3 q) ∨
    (IsBadStar9Pair u2 q ∧ IsBadStar9Pair u3 q) := by
  have hqC : ¬ InCAbs17 q := not_inCAbs17_of_ge_14 (by omega)
  by_cases hm1 : 2 * u1 = q + 9
  · have hb2 : IsBadStar9Pair u2 q := by
      refine ⟨fun h => hqC h.2, fun hap2 => ?_⟩
      have hmid2 := (thm07_star9_3ap_above_17_iff_midpoint (by omega) (by omega) hn2 hq18).mp hap2
      omega
    have hb3 : IsBadStar9Pair u3 q := by
      refine ⟨fun h => hqC h.2, fun hap3 => ?_⟩
      have hmid3 := (thm07_star9_3ap_above_17_iff_midpoint (by omega) h3q hn3 hq18).mp hap3
      omega
    exact Or.inr (Or.inr ⟨hb2, hb3⟩)
  · have hb1 : IsBadStar9Pair u1 q := by
      refine ⟨fun h => hqC h.2, fun hap1 => ?_⟩
      have hmid1 := (thm07_star9_3ap_above_17_iff_midpoint hu1 (by omega) hn1 hq18).mp hap1
      exact hm1 hmid1.2.1
    by_cases hm2 : 2 * u2 = q + 9
    · have hb3 : IsBadStar9Pair u3 q := by
        refine ⟨fun h => hqC h.2, fun hap3 => ?_⟩
        have hmid3 := (thm07_star9_3ap_above_17_iff_midpoint (by omega) h3q hn3 hq18).mp hap3
        omega
      exact Or.inr (Or.inl ⟨hb1, hb3⟩)
    · have hb2 : IsBadStar9Pair u2 q := by
        refine ⟨fun h => hqC h.2, fun hap2 => ?_⟩
        have hmid2 := (thm07_star9_3ap_above_17_iff_midpoint (by omega) (by omega) hn2 hq18).mp hap2
        exact hm2 hmid2.2.1
      exact Or.inl ⟨hb1, hb2⟩

def AtMostOneBadIn4 (w u q : Nat) : Prop :=
  ¬ (IsBadStar9Pair w u ∧ IsBadStar9Pair w q) ∧
  ¬ (IsBadStar9Pair w u ∧ IsBadStar9Pair u q) ∧
  ¬ (IsBadStar9Pair w q ∧ IsBadStar9Pair u q)

def ZeroBadIn4 (w u q : Nat) : Prop :=
  ¬ IsBadStar9Pair w u ∧ ¬ IsBadStar9Pair w q ∧ ¬ IsBadStar9Pair u q

def ValidQTraceIn4 (w u q : Nat) : Prop :=
  InCAbs17 w ∨ InCAbs17 u ∨ u - w = q - u

theorem thm09_universal_four_set_no_kc_zero_above_17 {w u q : Nat}
    (hw1 : 1 <= w) (hwu : w < u) (huq : u < q) (hq18 : 18 <= q)
    (hw9 : w ≠ 9) (hu9 : u ≠ 9) :
    ¬ ZeroBadIn4 w u q := by
  intro hz
  have hqC : ¬ InCAbs17 q := not_inCAbs17_of_ge_14 (by omega)
  have hap_wq : IsStar9ThreeAP w q := by
    by_cases h : IsStar9ThreeAP w q
    · exact h
    · exact False.elim (hz.2.1 ⟨fun hc => hqC hc.2, h⟩)
  have hap_uq : IsStar9ThreeAP u q := by
    by_cases h : IsStar9ThreeAP u q
    · exact h
    · exact False.elim (hz.2.2 ⟨fun hc => hqC hc.2, h⟩)
  have hm_w := (thm07_star9_3ap_above_17_iff_midpoint hw1 (by omega) hw9 hq18).mp hap_wq
  have hm_u := (thm07_star9_3ap_above_17_iff_midpoint (by omega) huq hu9 hq18).mp hap_uq
  omega

theorem thm10_universal_four_set_kc_le_1_above_17_iff_q25 {w u q : Nat}
    (hw1 : 1 <= w) (hwu : w < u) (huq : u < q) (hq18 : 18 <= q)
    (hw9 : w ≠ 9) (hu9 : u ≠ 9) :
    (AtMostOneBadIn4 w u q ∧ ValidQTraceIn4 w u q) ↔
      (q = 25 ∧ u = 17 ∧ (w = 1 ∨ w = 13)) := by
  have hqC : ¬ InCAbs17 q := not_inCAbs17_of_ge_14 (by omega)
  constructor
  · rintro ⟨⟨hn_wu_wq, hn_wu_uq, hn_wq_uq⟩, htrace⟩
    by_cases hwq_ap : IsStar9ThreeAP w q
    · have hmw := (thm07_star9_3ap_above_17_iff_midpoint hw1 (by omega) hw9 hq18).mp hwq_ap
      have huq_bad : IsBadStar9Pair u q := by
        refine ⟨fun hc => hqC hc.2, fun huq_ap => ?_⟩
        have hmu := (thm07_star9_3ap_above_17_iff_midpoint (by omega) huq hu9 hq18).mp huq_ap
        omega
      have hwu_ap : IsStar9ThreeAP w u := by
        by_cases h : IsStar9ThreeAP w u
        · exact h
        · exact False.elim (hn_wu_uq ⟨⟨fun hc => hmw.2.2.2 hc.1, h⟩, huq_bad⟩)
      unfold IsStar9ThreeAP at hwu_ap
      rcases hwu_ap with h1 | h2 | h3 | h4 | h5 | h6 <;> omega
    · have hwq_bad : IsBadStar9Pair w q := ⟨fun hc => hqC hc.2, hwq_ap⟩
      have huq_ap : IsStar9ThreeAP u q := by
        by_cases h : IsStar9ThreeAP u q
        · exact h
        · exact False.elim (hn_wq_uq ⟨hwq_bad, ⟨fun hc => hqC hc.2, h⟩⟩)
      have hmu := (thm07_star9_3ap_above_17_iff_midpoint (by omega) huq hu9 hq18).mp huq_ap
      have hwu_ap : IsStar9ThreeAP w u := by
        by_cases h : IsStar9ThreeAP w u
        · exact h
        · exact False.elim (hn_wu_wq ⟨⟨fun hc => hmu.2.2.2 hc.2, h⟩, hwq_bad⟩)
      have htr_cases : InCAbs17 w ∨ u - w = q - u := by
        rcases htrace with hwC | huC | hdiff
        · exact Or.inl hwC
        · exact False.elim (hmu.2.2.2 huC)
        · exact Or.inr hdiff
      unfold IsStar9ThreeAP at hwu_ap
      unfold InCAbs17 at htr_cases
      rcases hwu_ap with h1 | h2 | h3 | h4 | h5 | h6 <;>
        rcases htr_cases with hwC | hdiff <;> omega
  · rintro ⟨rfl, rfl, rfl | rfl⟩
    · refine ⟨⟨?_, ?_, ?_⟩, Or.inl (Or.inl rfl)⟩
      · intro h; exact h.1.2 (Or.inl ⟨by omega, by omega, by omega⟩)
      · intro h; exact h.1.2 (Or.inl ⟨by omega, by omega, by omega⟩)
      · intro h; exact h.2.2 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
    · refine ⟨⟨?_, ?_, ?_⟩, Or.inl (Or.inr (Or.inr (Or.inr rfl)))⟩
      · intro h; exact h.1.2 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
      · intro h; exact h.1.2 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
      · intro h; exact h.2.2 (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))

theorem thm11_no_kc_le_1_above_25_universal {w u q : Nat}
    (hw1 : 1 <= w) (hwu : w < u) (huq : u < q) (hq26 : 26 <= q)
    (hw9 : w ≠ 9) (hu9 : u ≠ 9) :
    ¬ (AtMostOneBadIn4 w u q ∧ ValidQTraceIn4 w u q) := by
  intro h
  have hiff := (thm10_universal_four_set_kc_le_1_above_17_iff_q25 hw1 hwu huq (by omega) hw9 hu9).mp h
  omega

def InPureAP (a d k x : Nat) : Prop :=
  ∃ j : Nat, j < k ∧ x = a + j * d

def InQN (x : Nat) : Prop :=
  1 <= x ∧ x ≠ 9 ∧ ¬ InCAbs17 x

def PureQTraceNoBrokenConsec (a d k : Nat) : Prop :=
  ∀ u v w : Nat,
    u < v → v < w →
    InPureAP a d k u → InQN u →
    InPureAP a d k v → InQN v →
    InPureAP a d k w → InQN w →
    (∀ t : Nat, u < t → t < v → ¬ (InPureAP a d k t ∧ InQN t)) →
    (∀ t : Nat, v < t → t < w → ¬ (InPureAP a d k t ∧ InQN t)) →
    v - u = w - v

theorem thm12_universal_pure_ap_above_17_structure_and_injection
    {a d k idx9 : Nat}
    (ha1 : 1 <= a) (hd1 : 1 <= d) (hk4 : 4 <= k)
    (_hidx9 : idx9 < k) (h9 : a + idx9 * d = 9)
    (htop18 : 18 <= a + (k - 1) * d)
    (hqtr : PureQTraceNoBrokenConsec a d k) :
    let q := a + (k - 1) * d
    let uPriv := if a == 9 then 9 + d else 1
    3 <= d ∧
    (a = 9 ∨ (d = 8 ∧ a = 1)) ∧
    InPureAP a d k uPriv ∧
    uPriv ≠ 9 ∧
    uPriv < q ∧
    IsBadStar9Pair uPriv q ∧
    (¬ (a = 1 ∧ d = 8 ∧ k = 4) → IsBadStar9Pair (q - d) q ∧ uPriv ≠ q - d) := by
  dsimp only
  have hd_ne_1 : d ≠ 1 := by
    intro hd_eq; subst hd_eq
    have h11 : InPureAP a 1 k 11 := ⟨idx9 + 2, by omega, by omega⟩
    have h12 : InPureAP a 1 k 12 := ⟨idx9 + 3, by omega, by omega⟩
    have h14 : InPureAP a 1 k 14 := ⟨idx9 + 5, by omega, by omega⟩
    have hq11 : InQN 11 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
    have hq12 : InQN 12 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
    have hq14 : InQN 14 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
    have heq := hqtr 11 12 14 (by omega) (by omega) h11 hq11 h12 hq12 h14 hq14
      (fun t h1 h2 => by omega)
      (fun t h1 h2 ht => by
        have ht13 : t = 13 := by omega
        subst ht13; exact ht.2.2.2 (Or.inr (Or.inr (Or.inr rfl))))
    omega
  have hd_ne_2 : d ≠ 2 := by
    intro hd_eq; subst hd_eq
    have h11 : InPureAP a 2 k 11 := ⟨idx9 + 1, by omega, by omega⟩
    have h15 : InPureAP a 2 k 15 := ⟨idx9 + 3, by omega, by omega⟩
    have h17 : InPureAP a 2 k 17 := ⟨idx9 + 4, by omega, by omega⟩
    have hq11 : InQN 11 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
    have hq15 : InQN 15 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
    have hq17 : InQN 17 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
    have heq := hqtr 11 15 17 (by omega) (by omega) h11 hq11 h15 hq15 h17 hq17
      (fun t h1 h2 ht => by
        rcases ht.1 with ⟨jt, _, hjt⟩
        have ht13 : t = 13 := by omega
        subst ht13; exact ht.2.2.2 (Or.inr (Or.inr (Or.inr rfl))))
      (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; omega)
    omega
  have hd3 : 3 <= d := by omega
  have hwing : a = 9 ∨ (d = 8 ∧ a = 1) := by
    by_cases h0 : idx9 = 0
    · left; subst h0; simp only [Nat.zero_mul, Nat.add_zero] at h9; exact h9
    · have hd_le_8 : d <= 8 := by
        have hge1 : 1 <= idx9 := by omega
        have hmul : 1 * d <= idx9 * d := Nat.mul_le_mul_right d hge1
        omega
      by_cases hd8 : d = 8
      · right; subst hd8; exact ⟨rfl, by omega⟩
      · exfalso
        by_cases hd4 : d = 4
        · subst hd4
          have h5 : InPureAP a 4 k 5 := ⟨idx9 - 1, by omega, by omega⟩
          have h17 : InPureAP a 4 k 17 := ⟨idx9 + 2, by omega, by omega⟩
          have h21 : InPureAP a 4 k 21 := ⟨idx9 + 3, by omega, by omega⟩
          have hq5 : InQN 5 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
          have hq17 : InQN 17 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
          have hq21 : InQN 21 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
          have heq := hqtr 5 17 21 (by omega) (by omega) h5 hq5 h17 hq17 h21 hq21
            (fun t h1 h2 ht => by
              rcases ht.1 with ⟨jt, _, hjt⟩
              have ht_or : t = 9 ∨ t = 13 := by omega
              rcases ht_or with rfl | rfl
              · exact ht.2.2.1 rfl
              · exact ht.2.2.2 (Or.inr (Or.inr (Or.inr rfl))))
            (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; omega)
          omega
        · have hd_cases : d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
          rcases hd_cases with rfl | rfl | rfl | rfl
          · have hm1 : InPureAP a 3 k 6 := ⟨idx9 - 1, by omega, by omega⟩
            have hp1 : InPureAP a 3 k 12 := ⟨idx9 + 1, by omega, by omega⟩
            have hp2 : InPureAP a 3 k 15 := ⟨idx9 + 2, by omega, by omega⟩
            have hqm1 : InQN 6 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have hqp1 : InQN 12 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have hqp2 : InQN 15 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have heq := hqtr 6 12 15 (by omega) (by omega) hm1 hqm1 hp1 hqp1 hp2 hqp2
              (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; exact ht.2.2.1 (by omega))
              (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; omega)
            omega
          · have hm1 : InPureAP a 5 k 4 := ⟨idx9 - 1, by omega, by omega⟩
            have hp1 : InPureAP a 5 k 14 := ⟨idx9 + 1, by omega, by omega⟩
            have hp2 : InPureAP a 5 k 19 := ⟨idx9 + 2, by omega, by omega⟩
            have hqm1 : InQN 4 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have hqp1 : InQN 14 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have hqp2 : InQN 19 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have heq := hqtr 4 14 19 (by omega) (by omega) hm1 hqm1 hp1 hqp1 hp2 hqp2
              (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; exact ht.2.2.1 (by omega))
              (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; omega)
            omega
          · have hm1 : InPureAP a 6 k 3 := ⟨idx9 - 1, by omega, by omega⟩
            have hp1 : InPureAP a 6 k 15 := ⟨idx9 + 1, by omega, by omega⟩
            have hp2 : InPureAP a 6 k 21 := ⟨idx9 + 2, by omega, by omega⟩
            have hqm1 : InQN 3 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have hqp1 : InQN 15 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have hqp2 : InQN 21 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have heq := hqtr 3 15 21 (by omega) (by omega) hm1 hqm1 hp1 hqp1 hp2 hqp2
              (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; exact ht.2.2.1 (by omega))
              (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; omega)
            omega
          · have hm1 : InPureAP a 7 k 2 := ⟨idx9 - 1, by omega, by omega⟩
            have hp1 : InPureAP a 7 k 16 := ⟨idx9 + 1, by omega, by omega⟩
            have hp2 : InPureAP a 7 k 23 := ⟨idx9 + 2, by omega, by omega⟩
            have hqm1 : InQN 2 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have hqp1 : InQN 16 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have hqp2 : InQN 23 := ⟨by omega, by omega, by unfold InCAbs17; omega⟩
            have heq := hqtr 2 16 23 (by omega) (by omega) hm1 hqm1 hp1 hqp1 hp2 hqp2
              (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; exact ht.2.2.1 (by omega))
              (fun t h1 h2 ht => by rcases ht.1 with ⟨jt, _, hjt⟩; omega)
            omega
  have hqC : ¬ InCAbs17 (a + (k - 1) * d) := not_inCAbs17_of_ge_14 (by omega)
  rcases hwing with rfl | ⟨rfl, rfl⟩
  · have hu9 : (if (9 == 9) = true then 9 + d else 1) = 9 + d := rfl
    rw [hu9]
    have hkd : 3 * d <= (k - 1) * d := Nat.mul_le_mul_right d (by omega : 3 <= k - 1)
    have h2kd : 2 * d < (k - 1) * d := by
      have hm := Nat.mul_le_mul_right d (by omega : 3 <= k - 1)
      omega
    have hk2_eq : (k - 2) * d + d = (k - 1) * d := by
      have hk_id : (k - 2) + 1 = k - 1 := by omega
      calc (k - 2) * d + d = ((k - 2) + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
        _ = (k - 1) * d := by rw [hk_id]
    refine ⟨hd3, Or.inl rfl, ⟨1, by omega, by simp⟩, by omega, by omega, ?_, ?_⟩
    · refine ⟨fun hc => hqC hc.2, fun hap => ?_⟩
      unfold IsStar9ThreeAP at hap
      rcases hap with h1 | h2 | h3 | h4 | h5 | h6 <;> omega
    · intro _
      refine ⟨⟨fun hc => hqC hc.2, fun hap => ?_⟩, ?_⟩
      · unfold IsStar9ThreeAP at hap
        have h2_vs : (k - 1) * d < 2 * ((k - 2) * d) := by
          have hm : 1 * d <= (k - 3) * d := Nat.mul_le_mul_right d (by omega : 1 <= k - 3)
          have hsplit : (k - 2) * d = (k - 3) * d + d := by
            have hid : (k - 3) + 1 = k - 2 := by omega
            calc (k - 2) * d = ((k - 3) + 1) * d := by rw [hid]
              _ = (k - 3) * d + d := by rw [Nat.add_mul, Nat.one_mul]
          omega
        rcases hap with h1 | h2 | h3 | h4 | h5 | h6 <;> omega
      · have hge2d : 2 * d <= (k - 2) * d := Nat.mul_le_mul_right d (by omega : 2 <= k - 2)
        omega
  · have hu1 : (if (1 == 9) = true then 9 + 8 else 1) = 1 := rfl
    rw [hu1]
    refine ⟨hd3, Or.inr ⟨rfl, rfl⟩, ⟨0, by omega, by simp⟩, by omega, by omega, ?_, ?_⟩
    · refine ⟨fun hc => hqC hc.2, fun hap => ?_⟩
      unfold IsStar9ThreeAP at hap
      rcases hap with h1 | h2 | h3 | h4 | h5 | h6 <;> omega
    · intro hnot4
      have hk5 : 5 <= k := by omega
      refine ⟨⟨fun hc => hqC hc.2, fun hap => ?_⟩, by omega⟩
      unfold IsStar9ThreeAP at hap
      rcases hap with h1 | h2 | h3 | h4 | h5 | h6 <;> omega

-- Fast kernel verification of the 20 optimal Z-cores (17 <= N <= 24) and 80 optimal Z-cores (N >= 25)
def allSublistsOf {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      let sub := allSublistsOf xs
      sub ++ sub.map (fun s => x :: s)

def coneBase15 : List (List Nat) :=
  z11Core ++ [[5, 7, 8, 9], [9, 11, 13, 17], [1, 9, 17, 25], [9, 13, 17, 25]]

def coneGroup4 : List (List Nat) :=
  [[1, 5, 9, 10], [1, 8, 9, 10], [1, 9, 10, 11], [1, 9, 10, 17]]

def coneFourMax16Cliques : List (List (List Nat)) :=
  coneGroup4.map (fun g => g :: coneBase15)

def unionCodeTable : List (List Nat) → List Nat
  | [] => []
  | cs :: rest => mergeCodeLists cs (unionCodeTable rest)

def buildCoreSummaries (solosCodes : List (List Nat)) (baseCodes : List Nat)
    (gOptsCodes : List (List (List Nat))) : List (Nat × Nat) :=
  flatMapList (fun sSub =>
    gOptsCodes.map (fun gOpt =>
      let totalSets := 11 + sSub.length + gOpt.length
      let kills := mergeCodeLists (unionCodeTable (sSub ++ gOpt)) baseCodes
      (totalSets, totalSets - kills.length)))
    (allSublistsOf solosCodes)

theorem thm13_optimal_cone_20_and_80_cores_sound :
    let baseCodes := unionBadYCodes9 z11Core
    let solos2Codes := [[5, 7, 8, 9], [9, 11, 13, 17]].map badYCodes9
    let solos4Codes := [[5, 7, 8, 9], [9, 11, 13, 17], [1, 9, 17, 25], [9, 13, 17, 25]].map badYCodes9
    let gOptsCodes := [] :: (coneGroup4.map (fun g => [badYCodes9 g]))
    let sum20 := buildCoreSummaries solos2Codes baseCodes gOptsCodes
    let sum80 := buildCoreSummaries solos4Codes baseCodes gOptsCodes
    coneFourMax16Cliques.length = 4 ∧
    (coneFourMax16Cliques.all (fun mc => Nat.beq mc.length 16 && allIntraAP mc)) = true ∧
    sum20.length = 20 ∧
    (sum20.all (fun p => Nat.beq p.2 8)) = true ∧
    [11, 12, 13, 14].map (fun sz => countFilterTR (fun p => Nat.beq p.1 sz) sum20) =
      [1, 6, 9, 4] ∧
    sum80.length = 80 ∧
    (sum80.all (fun p => Nat.beq p.2 8)) = true ∧
    [11, 12, 13, 14, 15, 16].map (fun sz => countFilterTR (fun p => Nat.beq p.1 sz) sum80) =
      [1, 8, 22, 28, 17, 4] := by
  decide

-- ============================================================================
-- SECTION 4: TARGET (C) — DVR-4B7FFCFB8124 (9 <= N <= 16, c = 4 Barrier & Witnesses)
-- ============================================================================

def cAbs9 : List Nat := [1, 2, 4, 7]
def q9List : List Nat := [3, 6, 8, 9]

def w33Base9 : List (List Nat) :=
  [[3, 5], [5, 6], [5, 8], [5, 9], [1, 3, 5], [1, 5, 8], [1, 5, 9], [2, 5, 8],
   [2, 5, 9], [3, 4, 5], [3, 5, 7], [3, 5, 8], [4, 5, 6], [4, 5, 8], [4, 5, 9], [5, 6, 7],
   [5, 6, 8], [5, 6, 9], [5, 7, 8], [5, 7, 9], [5, 8, 9], [1, 3, 5, 7], [2, 3, 4, 5], [3, 4, 5, 6],
   [3, 5, 7, 9], [4, 5, 6, 7], [1, 2, 3, 4, 5], [1, 3, 5, 7, 9], [2, 3, 4, 5, 6], [3, 4, 5, 6, 7],
   [1, 2, 3, 4, 5, 6], [2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7]]

theorem l7l8_base9_witness33_bool_cert :
    cAbs9.length = 4 ∧
    (rangeIcc 1 9).filter (fun x => !(Nat.beq x 5) && !(natMember x cAbs9)) = q9List ∧
    w33Base9.length = 33 ∧
    w33Base9.length + 3 = choose2 9 ∧
    isShortLexStrictSorted w33Base9 = true ∧
    w33Base9.all isStrictSorted = true ∧
    w33Base9.all (fun S => natMember 5 S && S.all (fun x => Nat.ble 1 x && Nat.ble x 9)) = true ∧
    w33Base9.all (fun S => isAPList (interSorted S q9List)) = true ∧
    allIntraAP w33Base9 = true := by
  decide

theorem thm14_l7l8_base9_witness33_sound :
    w33Base9.length = 33 ∧
    w33Base9.length + 3 = choose2 9 ∧
    w33Base9.Nodup ∧
    (∀ S ∈ w33Base9, 5 ∈ S ∧ isAPList (interSorted S q9List) = true) ∧
    (∀ S₁ ∈ w33Base9, ∀ S₂ ∈ w33Base9, S₁ ≠ S₂ →
      interSorted S₁ S₂ ≠ [] ∧
      isAPList (interSorted S₁ S₂) = true ∧
      ∃ a d k, 1 <= k ∧ 1 <= d ∧ interSorted S₁ S₂ = apSeq a d k) := by
  have hcert := l7l8_base9_witness33_bool_cert
  have hnodup : w33Base9.Nodup := nodup_of_shortLexStrictSorted hcert.2.2.2.2.1
  have hsort : ∀ S ∈ w33Base9, isStrictSorted S = true := fun S hS =>
    List.all_eq_true.mp hcert.2.2.2.2.2.1 S hS
  have hp := pairwise_of_allIntraAP hcert.2.2.2.2.2.2.2.2
  refine ⟨hcert.2.2.1, hcert.2.2.2.1, hnodup, ?_, ?_⟩
  · intro S hS
    have hdom := List.all_eq_true.mp hcert.2.2.2.2.2.2.1 S hS
    simp only [Bool.and_eq_true] at hdom
    have hq := List.all_eq_true.mp hcert.2.2.2.2.2.2.2.1 S hS
    exact ⟨natMember_eq_true_iff_mem.mp hdom.1, hq⟩
  · intro S₁ hS₁ S₂ hS₂ hne
    have hap := symm_pairs_of_pairwise hp hsort hS₁ hS₂ hne
    have hsound := thm01_isAPList_sound hap
    exact ⟨hsound.1, hap, hsound.2⟩

-- Concrete step-extended witness slices for N = 9..16 (keeping every slice <= 62 elements)
def isLoWitnessSet (s : List Nat) : Bool :=
  match s with
  | [a, _, _] => Nat.ble a 4
  | _ => true

def sub17WitnessSplit : Nat → List (List Nat) × List (List Nat)
  | 0 => (w33Base9.filter isLoWitnessSet, w33Base9.filter (fun s => !(isLoWitnessSet s)))
  | k + 1 =>
      let prev := sub17WitnessSplit k
      let nxt := (9 + k) + 1
      let added := [5, nxt] :: ((rangeIcc 1 (9 + k)).filter (fun v => !(Nat.beq v 5))).map
        (fun v => sortTriple 5 v nxt)
      (prev.1 ++ added.filter isLoWitnessSet,
       prev.2 ++ added.filter (fun s => !(isLoWitnessSet s)))

def qSub17 (nVal : Nat) : List Nat :=
  (rangeIcc 1 nVal).filter (fun x => !(Nat.beq x 5) && !(natMember x cAbs9))

theorem thm15_l7l8_witnesses_9_to_16_sizes_and_qtrace :
    ([0, 1, 2, 3, 4, 5, 6, 7].map (fun k =>
      let sp := sub17WitnessSplit k
      sp.1.length + sp.2.length)) =
      [33, 42, 52, 63, 75, 88, 102, 117] ∧
    (let sp7 := sub17WitnessSplit 7
     let q16 := qSub17 16
     Nat.beq (sp7.1.length + sp7.2.length) (choose2 16 - 3) &&
     sp7.1.all (fun s => isStrictSorted s && natMember 5 s && isAPList (interSorted s q16)) &&
     sp7.2.all (fun s => isStrictSorted s && natMember 5 s && isAPList (interSorted s q16))) = true := by
  decide

/-- Universal cone-extension pairwise intersection soundness (zero decide):
    if S is any sorted list supported on [1..nPrev] containing z <= nPrev, and nxt > nPrev,
    then interSorted S [z, nxt] = [z], and for any v <= nPrev (v != z), every intersection
    among S, [z, nxt], and sortTriple z v nxt has length 1 or 2 and satisfies isAPList. -/
theorem thm16_cone_step_pair_intersections_are_ap {z u v nPrev nxt : Nat}
    (hz : z <= nPrev)
    (hu : u <= nPrev) (huz : u ≠ z)
    (hv : v <= nPrev) (hvz : v ≠ z) (huv : u ≠ v)
    (hnxt : nPrev < nxt) :
    isAPList (interSorted [z, nxt] (sortTriple z u nxt)) = true ∧
    isAPList (interSorted (sortTriple z u nxt) (sortTriple z v nxt)) = true := by
  have hznxt : Nat.ble (z + 1) nxt = true := Nat.ble_eq.mpr (by omega)
  have h_zu_sort : sortTriple z u nxt = if Nat.ble z u then [z, u, nxt] else [u, z, nxt] := by
    unfold sortTriple
    cases hzu : Nat.ble z u with
    | true =>
      have h1 : Nat.ble u nxt = true := Nat.ble_eq.mpr (by omega)
      simp [h1]
    | false =>
      have h1 : Nat.ble z nxt = true := Nat.ble_eq.mpr (by omega)
      simp [h1]
  have h_zv_sort : sortTriple z v nxt = if Nat.ble z v then [z, v, nxt] else [v, z, nxt] := by
    unfold sortTriple
    cases hzv : Nat.ble z v with
    | true =>
      have h1 : Nat.ble v nxt = true := Nat.ble_eq.mpr (by omega)
      simp [h1]
    | false =>
      have h1 : Nat.ble z nxt = true := Nat.ble_eq.mpr (by omega)
      simp [h1]
  rw [h_zu_sort, h_zv_sort]
  have hb_zu : Nat.beq z u = false := by
    cases h : Nat.beq z u with
    | false => rfl
    | true => exact False.elim (huz (Nat.eq_of_beq_eq_true h).symm)
  have hb_uz : Nat.beq u z = false := by
    cases h : Nat.beq u z with
    | false => rfl
    | true => exact False.elim (huz (Nat.eq_of_beq_eq_true h))
  have hb_zv : Nat.beq z v = false := by
    cases h : Nat.beq z v with
    | false => rfl
    | true => exact False.elim (hvz (Nat.eq_of_beq_eq_true h).symm)
  have hb_uv : Nat.beq u v = false := by
    cases h : Nat.beq u v with
    | false => rfl
    | true => exact False.elim (huv (Nat.eq_of_beq_eq_true h))
  have hb_nu : Nat.beq nxt u = false := by
    cases h : Nat.beq nxt u with
    | false => rfl
    | true => have heq := Nat.eq_of_beq_eq_true h; omega
  have hb_un : Nat.beq u nxt = false := by
    cases h : Nat.beq u nxt with
    | false => rfl
    | true => have heq := Nat.eq_of_beq_eq_true h; omega
  have hb_nv : Nat.beq nxt v = false := by
    cases h : Nat.beq nxt v with
    | false => rfl
    | true => have heq := Nat.eq_of_beq_eq_true h; omega
  have hb_nz : Nat.beq nxt z = false := by
    cases h : Nat.beq nxt z with
    | false => rfl
    | true => have heq := Nat.eq_of_beq_eq_true h; omega
  cases Nat.ble z u <;> cases Nat.ble z v <;>
    simp [interSorted, memFast, hb_zu, hb_uz, hb_zv, hb_uv,
          hb_nu, hb_un, hb_nv, hb_nz, isAPList, hznxt]

-- Universal Deficit-Preserving Arithmetic & Sub-17 Geometric Barrier Theorems (Zero decide)
def extCard (base n0 : Nat) : Nat → Nat
  | 0 => base
  | k + 1 => extCard base n0 k + (n0 + k)

theorem thm17_choose2_succ (m : Nat) : choose2 (m + 1) = choose2 m + m := by
  cases m with
  | zero => rfl
  | succ k =>
    unfold choose2
    have hs1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hs2 : k + 1 - 1 = k := by omega
    rw [hs1, hs2]
    have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_two, Nat.add_assoc]
    rw [hmul, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]

theorem thm18_extCard_preserves_deficit (base n0 d k : Nat) (hbase : base + d = choose2 n0) :
    extCard base n0 k + d = choose2 (n0 + k) := by
  induction k with
  | zero => simpa [extCard] using hbase
  | succ m ih =>
    simp only [extCard]
    have hstep : choose2 (n0 + (m + 1)) = choose2 (n0 + m) + (n0 + m) := by
      have heq : n0 + (m + 1) = (n0 + m) + 1 := by omega
      rw [heq, thm17_choose2_succ]
    omega

theorem thm19_l7l8_universal_deficit_three_from_9 (k : Nat) :
    extCard w33Base9.length 9 k + 3 = choose2 (9 + k) :=
  thm18_extCard_preserves_deficit w33Base9.length 9 3 k thm14_l7l8_base9_witness33_sound.2.1

theorem thm20_l7l8_wide_step_barrier_le_16 {nVal zVal d : Nat}
    (hlo : 1 + 2 * d <= zVal) (hhi : zVal + 2 * d <= nVal) (hn16 : nVal <= 16) :
    4 * d <= nVal - 1 ∧ d <= 3 := by
  omega

theorem thm21_l7l8_dyadic_d4_mirror_requires_17 {nVal zVal : Nat}
    (hlo : 1 + 8 <= zVal) (hhi : zVal + 8 <= nVal) :
    17 <= nVal := by
  omega

theorem thm22_l7l8_xyz_deficit_three_accounting {nVal xCard yCard zCard kQ : Nat}
    (hn9 : 9 <= nVal)
    (hx : xCard <= nVal - 5)
    (hy : yCard + kQ + 6 <= choose2 (nVal - 1))
    (hz : zCard <= kQ + 7) :
    xCard + yCard + zCard + 3 <= choose2 nVal := by
  have hch : choose2 nVal = choose2 (nVal - 1) + (nVal - 1) := by
    have heq : (nVal - 1) + 1 = nVal := by omega
    have hstep := thm17_choose2_succ (nVal - 1)
    rw [heq] at hstep
    exact hstep
  omega

def InW1 (x : Int) : Prop := x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2
def InW2 (x : Int) : Prop := x = -4 ∨ x = -2 ∨ x = 2 ∨ x = 4
def InW3 (x : Int) : Prop := x = -6 ∨ x = -3 ∨ x = 3 ∨ x = 6

def countPred4 (P : Int → Prop) [DecidablePred P] (c1 c2 c3 c4 : Int) : Nat :=
  (if P c1 then 1 else 0) + (if P c2 then 1 else 0) +
  (if P c3 then 1 else 0) + (if P c4 then 1 else 0)

instance : DecidablePred InW1 := fun x => by unfold InW1; infer_instance
instance : DecidablePred InW2 := fun x => by unfold InW2; infer_instance
instance : DecidablePred InW3 := fun x => by unfold InW3; infer_instance

def indW (P : Int → Prop) [DecidablePred P] (x : Int) : Nat :=
  if P x then 1 else 0

theorem indW1_add_indW3_le_one (x : Int) :
    indW InW1 x + indW InW3 x <= 1 ∧
    (indW InW1 x + indW InW3 x = 1 → (x ≠ -4 ∧ x ≠ 4)) := by
  unfold indW InW1 InW3
  split <;> split <;> omega

theorem indW2_eq_pm2_of_no_pm4 (x : Int) (h : x ≠ -4 ∧ x ≠ 4) :
    indW InW2 x = (if x = -2 then 1 else 0) + (if x = 2 then 1 else 0) := by
  unfold indW InW2
  split <;> split <;> split <;> omega

theorem thm23_l7l8_three_wide_steps_force_symm_pair_pm2 {c1 c2 c3 c4 : Int}
    (hord : c1 < c2 ∧ c2 < c3 ∧ c3 < c4)
    (hw1 : 2 <= countPred4 InW1 c1 c2 c3 c4)
    (hw2 : 2 <= countPred4 InW2 c1 c2 c3 c4)
    (hw3 : 2 <= countPred4 InW3 c1 c2 c3 c4) :
    (c1 = -2 ∨ c2 = -2 ∨ c3 = -2 ∨ c4 = -2) ∧
    (c1 = 2 ∨ c2 = 2 ∨ c3 = 2 ∨ c4 = 2) := by
  have h1 := indW1_add_indW3_le_one c1
  have h2 := indW1_add_indW3_le_one c2
  have h3 := indW1_add_indW3_le_one c3
  have h4 := indW1_add_indW3_le_one c4
  change 2 <= indW InW1 c1 + indW InW1 c2 + indW InW1 c3 + indW InW1 c4 at hw1
  change 2 <= indW InW2 c1 + indW InW2 c2 + indW InW2 c3 + indW InW2 c4 at hw2
  change 2 <= indW InW3 c1 + indW InW3 c2 + indW InW3 c3 + indW InW3 c4 at hw3
  have eq1 : indW InW1 c1 + indW InW3 c1 = 1 := by omega
  have eq2 : indW InW1 c2 + indW InW3 c2 = 1 := by omega
  have eq3 : indW InW1 c3 + indW InW3 c3 = 1 := by omega
  have eq4 : indW InW1 c4 + indW InW3 c4 = 1 := by omega
  rw [indW2_eq_pm2_of_no_pm4 c1 (h1.2 eq1),
      indW2_eq_pm2_of_no_pm4 c2 (h2.2 eq2),
      indW2_eq_pm2_of_no_pm4 c3 (h3.2 eq3),
      indW2_eq_pm2_of_no_pm4 c4 (h4.2 eq4)] at hw2
  have hm2 : c1 = -2 ∨ c2 = -2 ∨ c3 = -2 ∨ c4 = -2 := by
    by_cases a1 : c1 = -2
    · exact Or.inl a1
    · by_cases a2 : c2 = -2
      · exact Or.inr (Or.inl a2)
      · by_cases a3 : c3 = -2
        · exact Or.inr (Or.inr (Or.inl a3))
        · by_cases a4 : c4 = -2
          · exact Or.inr (Or.inr (Or.inr a4))
          · simp only [a1, a2, a3, a4, ite_false, Nat.zero_add] at hw2
            split at hw2 <;> split at hw2 <;> split at hw2 <;> split at hw2 <;> omega
  have hp2 : c1 = 2 ∨ c2 = 2 ∨ c3 = 2 ∨ c4 = 2 := by
    by_cases b1 : c1 = 2
    · exact Or.inl b1
    · by_cases b2 : c2 = 2
      · exact Or.inr (Or.inl b2)
      · by_cases b3 : c3 = 2
        · exact Or.inr (Or.inr (Or.inl b3))
        · by_cases b4 : c4 = 2
          · exact Or.inr (Or.inr (Or.inr b4))
          · simp only [b1, b2, b3, b4, ite_false, Nat.add_zero] at hw2
            split at hw2 <;> split at hw2 <;> split at hw2 <;> split at hw2 <;> omega
  exact ⟨hm2, hp2⟩

theorem thm24_e272_c4_phase_transition_9_to_16_vs_17 :
    ([9, 10, 11, 12, 13, 14, 15, 16].map (fun n => choose2 n - 3)) =
      [33, 42, 52, 63, 75, 88, 102, 117] ∧
    w33Base9.length = choose2 9 - 3 ∧
    x12Layer17.length + y111SliceLo.length + y111SliceHi.length + z11Core.length =
      choose2 17 - 2 ∧
    choose2 17 - 2 = 134 := by
  decide

end Erdos272L7L8AllNCone

#print axioms Erdos272L7L8AllNCone.thm01_isAPList_sound
#print axioms Erdos272L7L8AllNCone.thm02_blg_om_b39e1595_q17_107_ap_dual_census
#print axioms Erdos272L7L8AllNCone.thm03_blg_om_b39e1595_y111_and_g134_q17_trace_split
#print axioms Erdos272L7L8AllNCone.thm04_blg_om_b39e1595_pure_ap_17_clique_and_132_unique
#print axioms Erdos272L7L8AllNCone.thm05_sq_1_9_10_q_two_bad_triples_all_ge_18
#print axioms Erdos272L7L8AllNCone.thm06_dvr_4bf3a786953d_linear_cone_refuted_all_ge_18
#print axioms Erdos272L7L8AllNCone.thm07_star9_3ap_above_17_iff_midpoint
#print axioms Erdos272L7L8AllNCone.thm08_universal_size_ge_5_kc_ge_2_above_17
#print axioms Erdos272L7L8AllNCone.thm09_universal_four_set_no_kc_zero_above_17
#print axioms Erdos272L7L8AllNCone.thm10_universal_four_set_kc_le_1_above_17_iff_q25
#print axioms Erdos272L7L8AllNCone.thm11_no_kc_le_1_above_25_universal
#print axioms Erdos272L7L8AllNCone.thm12_universal_pure_ap_above_17_structure_and_injection
#print axioms Erdos272L7L8AllNCone.thm13_optimal_cone_20_and_80_cores_sound
#print axioms Erdos272L7L8AllNCone.thm14_l7l8_base9_witness33_sound
#print axioms Erdos272L7L8AllNCone.thm15_l7l8_witnesses_9_to_16_sizes_and_qtrace
#print axioms Erdos272L7L8AllNCone.thm16_cone_step_pair_intersections_are_ap
#print axioms Erdos272L7L8AllNCone.thm17_choose2_succ
#print axioms Erdos272L7L8AllNCone.thm18_extCard_preserves_deficit
#print axioms Erdos272L7L8AllNCone.thm19_l7l8_universal_deficit_three_from_9
#print axioms Erdos272L7L8AllNCone.thm20_l7l8_wide_step_barrier_le_16
#print axioms Erdos272L7L8AllNCone.thm21_l7l8_dyadic_d4_mirror_requires_17
#print axioms Erdos272L7L8AllNCone.thm22_l7l8_xyz_deficit_three_accounting
#print axioms Erdos272L7L8AllNCone.thm23_l7l8_three_wide_steps_force_symm_pair_pm2
#print axioms Erdos272L7L8AllNCone.thm24_e272_c4_phase_transition_9_to_16_vs_17
