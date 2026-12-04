/-
Erdos Problem #895 (Erdos & Hajnal, 1995):
Bipartite Cutoff (WS(2) = 8), Heredity Monotonicity, and Extremal n = 17 Witness Certification.

WHAT THIS FILE PROVES UNIVERSALLY (SYMBOLIC, NO `decide`):
1. `valid895_hereditary`: For all `m <= n` and all graphs `adj`, `IsValid895 n adj -> IsValid895 m adj`.
2. `no_valid895_ge_of_no_valid895`: For all `m <= n`, `(not exists adj, IsValid895 m adj) -> (not exists adj, IsValid895 n adj)`.
   (Links Barber's `n = 18` UNSAT to all `n >= 18`.)
3. `bipartite_valid895_implies_weakSchur2`: For all `n`, `adj`, `col`, any proper 2-coloring of a graph with
   `NoIndepSchurTriple n adj` is a Weak Schur 2-coloring of `{1..n}`.
4. `weakSchur2_nine_impossible`: For all `col : Nat -> Bool`, `not IsWeakSchur2Coloring 9 col` (pure symbolic proof of WS(2) <= 8).
5. `no_bipartite_valid895_ge_nine`: For all `n >= 9` and all `adj`, `IsValid895 n adj -> not IsBipartite n adj`
   (proves `bip_895(n) = 0` for all `n >= 9`).
6. `allRange_sound`, `checkSimpleGraph_sound`, `checkTriangleFree_sound`, `checkNoIndepSchur_sound`,
   and `checkValid895_sound`: Symbolic soundness bridge from computable boolean checkers to `IsValid895 n adj`.

WHAT THIS FILE CERTIFIES ON FINITE WITNESSES (BRIDGED VIA `checkValid895_sound` + `rfl`):
7. `weakSchur2_eight_exists` and `bipartite_valid895_eight_exists`: Exactness of WS(2) = 8 and `E_895(8) >= 16` via K_{4,4}.
8. `witness17Max_valid` & `witness17Max_edges`: Concrete 48-edge valid graph on `{1..17}` (`E_895(17) >= 48`), non-bipartite.
9. `witness17Min_valid` & `witness17Min_edges`: Concrete 40-edge valid graph on `{1..17}` (`e_895(17) <= 40`), non-bipartite.

WHAT THIS FILE DOES NOT PROVE IN LEAN:
- Exhaustive upper/lower bounds `E_895(17) <= 48`, `e_895(17) >= 40`, counts `c_895(1..17)`, and Barber's `n = 18` UNSAT
  (`c_895(18) = 0`) are established by independent exhaustive Python bitmask enumeration, not inside this Lean kernel script.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace Erdos895Soundness

/-- Simple undirected graph on `{1, ..., n}` represented by a boolean adjacency predicate. -/
def IsSimpleGraph (n : Nat) (adj : Nat -> Nat -> Bool) : Prop :=
  (∀ u, 1 ≤ u -> u ≤ n -> adj u u = false) ∧
  (∀ u v, 1 ≤ u -> u ≤ n -> 1 ≤ v -> v ≤ n -> adj u v = adj v u)

/-- Triangle-free condition on `{1, ..., n}`. -/
def IsTriangleFree (n : Nat) (adj : Nat -> Nat -> Bool) : Prop :=
  ∀ u v w, 1 ≤ u -> u ≤ n -> 1 ≤ v -> v ≤ n -> 1 ≤ w -> w ≤ n ->
    ¬ (adj u v = true ∧ adj v w = true ∧ adj u w = true)

/-- No independent distinct Schur triple `{a, b, a+b}` in `{1, ..., n}` (`1 <= a < b`, `a + b <= n`). -/
def NoIndepSchurTriple (n : Nat) (adj : Nat -> Nat -> Bool) : Prop :=
  ∀ a b, 1 ≤ a -> a < b -> a + b ≤ n ->
    adj a b = true ∨ adj a (a + b) = true ∨ adj b (a + b) = true

/-- Combined Erdos #895 validity predicate on `{1, ..., n}`. -/
def IsValid895 (n : Nat) (adj : Nat -> Nat -> Bool) : Prop :=
  IsSimpleGraph n adj ∧ IsTriangleFree n adj ∧ NoIndepSchurTriple n adj

/-- Proper 2-coloring (bipartiteness) on `{1, ..., n}`. -/
def IsProper2Coloring (n : Nat) (adj : Nat -> Nat -> Bool) (col : Nat -> Bool) : Prop :=
  ∀ u v, 1 ≤ u -> u ≤ n -> 1 ≤ v -> v ≤ n -> adj u v = true -> col u ≠ col v

def IsBipartite (n : Nat) (adj : Nat -> Nat -> Bool) : Prop :=
  ∃ col : Nat -> Bool, IsProper2Coloring n adj col

/-- Weak Schur 2-coloring on `{1, ..., n}`: no monochromatic distinct triple `(a, b, a+b)`. -/
def IsWeakSchur2Coloring (n : Nat) (col : Nat -> Bool) : Prop :=
  ∀ a b, 1 ≤ a -> a < b -> a + b ≤ n -> ¬ (col a = col b ∧ col b = col (a + b))

/-! ## Part 1: Universal Symbolic Theorems -/

theorem valid895_hereditary {m n : Nat} {adj : Nat -> Nat -> Bool}
    (hmn : m ≤ n) (hv : IsValid895 n adj) : IsValid895 m adj := by
  rcases hv with ⟨⟨hirr, hsym⟩, htf, hschur⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro u hu1 hum
    exact hirr u hu1 (Nat.le_trans hum hmn)
  · intro u v hu1 hum hv1 hvm
    exact hsym u v hu1 (Nat.le_trans hum hmn) hv1 (Nat.le_trans hvm hmn)
  · intro u v w hu1 hum hv1 hvm hw1 hwm
    exact htf u v w hu1 (Nat.le_trans hum hmn) hv1 (Nat.le_trans hvm hmn) hw1 (Nat.le_trans hwm hmn)
  · intro a b ha hab habm
    exact hschur a b ha hab (Nat.le_trans habm hmn)

theorem no_valid895_ge_of_no_valid895 {m n : Nat} (hmn : m ≤ n)
    (hno : ¬ ∃ adj, IsValid895 m adj) : ¬ ∃ adj, IsValid895 n adj := by
  intro ⟨adj, hv⟩
  exact hno ⟨adj, valid895_hereditary hmn hv⟩

theorem bipartite_valid895_implies_weakSchur2 {n : Nat} {adj : Nat -> Nat -> Bool}
    {col : Nat -> Bool}
    (hschur : NoIndepSchurTriple n adj)
    (hprop : IsProper2Coloring n adj col) :
    IsWeakSchur2Coloring n col := by
  intro a b ha hab habn ⟨h1, h2⟩
  have ha_le : a ≤ n := by omega
  have hb1 : 1 ≤ b := by omega
  have hb_le : b ≤ n := by omega
  have hab1 : 1 ≤ a + b := by omega
  rcases hschur a b ha hab habn with h_ab | h_aab | h_bab
  · exact hprop a b ha ha_le hb1 hb_le h_ab h1
  · exact hprop a (a + b) ha ha_le hab1 habn h_aab (Eq.trans h1 h2)
  · exact hprop b (a + b) hb1 hb_le hab1 habn h_bab h2

private theorem weakSchur2_flip {n : Nat} {col : Nat -> Bool}
    (h : IsWeakSchur2Coloring n col) : IsWeakSchur2Coloring n (fun x => !(col x)) := by
  intro a b ha hab habn ⟨h1, h2⟩
  apply h a b ha hab habn
  cases ca : col a <;> cases cb : col b <;> cases cab : col (a + b) <;>
    simp_all

private theorem weakSchur2_nine_false_case {col : Nat -> Bool}
    (h : IsWeakSchur2Coloring 9 col) (h1 : col 1 = false) : False := by
  have mono : ∀ a b, 1 ≤ a -> a < b -> a + b ≤ 9 -> col a = col b -> col b = col (a + b) -> False := by
    intro a b ha hab hab9 e1 e2
    exact h a b ha hab hab9 ⟨e1, e2⟩
  cases h2 : col 2
  · have h3 : col 3 = true := by
      cases hc : col 3
      · exact False.elim (mono 1 2 (by omega) (by omega) (by omega) (by rw [h1, h2]) (by rw [h2, hc]))
      · rfl
    cases h4 : col 4
    · have h5 : col 5 = true := by
        cases hc : col 5
        · exact False.elim (mono 1 4 (by omega) (by omega) (by omega) (by rw [h1, h4]) (by rw [h4, hc]))
        · rfl
      have h6 : col 6 = true := by
        cases hc : col 6
        · exact False.elim (mono 2 4 (by omega) (by omega) (by omega) (by rw [h2, h4]) (by rw [h4, hc]))
        · rfl
      have h8 : col 8 = false := by
        cases hc : col 8
        · rfl
        · exact False.elim (mono 3 5 (by omega) (by omega) (by omega) (by rw [h3, h5]) (by rw [h5, hc]))
      have h9 : col 9 = false := by
        cases hc : col 9
        · rfl
        · exact False.elim (mono 3 6 (by omega) (by omega) (by omega) (by rw [h3, h6]) (by rw [h6, hc]))
      exact mono 1 8 (by omega) (by omega) (by omega) (by rw [h1, h8]) (by rw [h8, h9])
    · have h7 : col 7 = false := by
        cases hc : col 7
        · rfl
        · exact False.elim (mono 3 4 (by omega) (by omega) (by omega) (by rw [h3, h4]) (by rw [h4, hc]))
      cases h5 : col 5
      · have h6 : col 6 = true := by
          cases hc : col 6
          · exact False.elim (mono 1 5 (by omega) (by omega) (by omega) (by rw [h1, h5]) (by rw [h5, hc]))
          · rfl
        have h9 : col 9 = false := by
          cases hc : col 9
          · rfl
          · exact False.elim (mono 3 6 (by omega) (by omega) (by omega) (by rw [h3, h6]) (by rw [h6, hc]))
        exact mono 2 7 (by omega) (by omega) (by omega) (by rw [h2, h7]) (by rw [h7, h9])
      · have h8 : col 8 = false := by
          cases hc : col 8
          · rfl
          · exact False.elim (mono 3 5 (by omega) (by omega) (by omega) (by rw [h3, h5]) (by rw [h5, hc]))
        have h9 : col 9 = false := by
          cases hc : col 9
          · rfl
          · exact False.elim (mono 4 5 (by omega) (by omega) (by omega) (by rw [h4, h5]) (by rw [h5, hc]))
        exact mono 1 8 (by omega) (by omega) (by omega) (by rw [h1, h8]) (by rw [h8, h9])
  · cases h3 : col 3
    · have h4 : col 4 = true := by
        cases hc : col 4
        · exact False.elim (mono 1 3 (by omega) (by omega) (by omega) (by rw [h1, h3]) (by rw [h3, hc]))
        · rfl
      have h6 : col 6 = false := by
        cases hc : col 6
        · rfl
        · exact False.elim (mono 2 4 (by omega) (by omega) (by omega) (by rw [h2, h4]) (by rw [h4, hc]))
      have h7 : col 7 = true := by
        cases hc : col 7
        · exact False.elim (mono 1 6 (by omega) (by omega) (by omega) (by rw [h1, h6]) (by rw [h6, hc]))
        · rfl
      have h9 : col 9 = true := by
        cases hc : col 9
        · exact False.elim (mono 3 6 (by omega) (by omega) (by omega) (by rw [h3, h6]) (by rw [h6, hc]))
        · rfl
      exact mono 2 7 (by omega) (by omega) (by omega) (by rw [h2, h7]) (by rw [h7, h9])
    · have h5 : col 5 = false := by
        cases hc : col 5
        · rfl
        · exact False.elim (mono 2 3 (by omega) (by omega) (by omega) (by rw [h2, h3]) (by rw [h3, hc]))
      cases h4 : col 4
      · exact mono 1 4 (by omega) (by omega) (by omega) (by rw [h1, h4]) (by rw [h4, h5])
      · have h6 : col 6 = false := by
          cases hc : col 6
          · rfl
          · exact False.elim (mono 2 4 (by omega) (by omega) (by omega) (by rw [h2, h4]) (by rw [h4, hc]))
        have h7 : col 7 = false := by
          cases hc : col 7
          · rfl
          · exact False.elim (mono 3 4 (by omega) (by omega) (by omega) (by rw [h3, h4]) (by rw [h4, hc]))
        exact mono 1 6 (by omega) (by omega) (by omega) (by rw [h1, h6]) (by rw [h6, h7])

/-- Universal symbolic proof of WS(2) <= 8: no 2-coloring of `{1..9}` avoids monochromatic `a + b = c` (`a < b`). -/
theorem weakSchur2_nine_impossible (col : Nat -> Bool) : ¬ IsWeakSchur2Coloring 9 col := by
  intro h
  cases h1 : col 1
  · exact weakSchur2_nine_false_case h h1
  · exact weakSchur2_nine_false_case (weakSchur2_flip h) (by simp [h1])

/-- Universal symbolic theorem: for all `n >= 9`, NO valid Erdos #895 graph on `{1..n}` is bipartite (`bip_895(n) = 0`). -/
theorem no_bipartite_valid895_ge_nine {n : Nat} {adj : Nat -> Nat -> Bool}
    (hn : 9 ≤ n) (hv : IsValid895 n adj) : ¬ IsBipartite n adj := by
  intro ⟨col, hprop⟩
  have hws_n : IsWeakSchur2Coloring n col :=
    bipartite_valid895_implies_weakSchur2 hv.2.2 hprop
  have hws_9 : IsWeakSchur2Coloring 9 col := by
    intro a b ha hab hab9
    exact hws_n a b ha hab (Nat.le_trans hab9 hn)
  exact weakSchur2_nine_impossible col hws_9

/-! ## Part 2: Soundness Bridge for Computable Finite Checkers -/

def allRange (lo : Nat) : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => true
  | len + 1, p => p lo && allRange (lo + 1) len p

theorem allRange_sound (lo len : Nat) (p : Nat -> Bool)
    (h : allRange lo len p = true) :
    ∀ x, lo ≤ x -> x < lo + len -> p x = true := by
  induction len generalizing lo with
  | zero =>
    intro x hlo hhi
    omega
  | succ k ih =>
    simp [allRange] at h
    rcases h with ⟨hp, hrest⟩
    intro x hlo hhi
    by_cases hEq : x = lo
    · rw [hEq]; exact hp
    · exact ih (lo + 1) hrest x (by omega) (by omega)

def checkSimpleGraph (n : Nat) (adj : Nat -> Nat -> Bool) : Bool :=
  allRange 1 n (fun u => !(adj u u)) &&
  allRange 1 n (fun u => allRange 1 n (fun v => adj u v == adj v u))

theorem checkSimpleGraph_sound {n : Nat} {adj : Nat -> Nat -> Bool}
    (h : checkSimpleGraph n adj = true) : IsSimpleGraph n adj := by
  simp [checkSimpleGraph] at h
  rcases h with ⟨h1, h2⟩
  constructor
  · intro u hu1 hun
    have hp := allRange_sound 1 n (fun u => !(adj u u)) h1 u hu1 (by omega)
    cases hEq : adj u u <;> simp_all
  · intro u v hu1 hun hv1 hvn
    have hp1 := allRange_sound 1 n (fun u => allRange 1 n (fun v => adj u v == adj v u)) h2 u hu1 (by omega)
    have hp2 := allRange_sound 1 n (fun v => adj u v == adj v u) hp1 v hv1 (by omega)
    exact beq_iff_eq.mp hp2

def checkTriangleFree (n : Nat) (adj : Nat -> Nat -> Bool) : Bool :=
  allRange 1 n (fun u =>
    allRange 1 n (fun v =>
      allRange 1 n (fun w => !(adj u v && adj v w && adj u w))))

theorem checkTriangleFree_sound {n : Nat} {adj : Nat -> Nat -> Bool}
    (h : checkTriangleFree n adj = true) : IsTriangleFree n adj := by
  intro u v w hu1 hun hv1 hvm hw1 hwm ⟨hab, hbc, hac⟩
  have h1 := allRange_sound 1 n _ h u hu1 (by omega)
  have h2 := allRange_sound 1 n _ h1 v hv1 (by omega)
  have h3 := allRange_sound 1 n _ h2 w hw1 (by omega)
  simp [hab, hbc, hac] at h3

def checkNoIndepSchur (n : Nat) (adj : Nat -> Nat -> Bool) : Bool :=
  allRange 1 n (fun a =>
    allRange 1 n (fun b =>
      !(decide (a < b) && decide (a + b ≤ n)) || (adj a b || adj a (a + b) || adj b (a + b))))

theorem checkNoIndepSchur_sound {n : Nat} {adj : Nat -> Nat -> Bool}
    (h : checkNoIndepSchur n adj = true) : NoIndepSchurTriple n adj := by
  intro a b ha hab habn
  have h1 := allRange_sound 1 n _ h a ha (by omega)
  have h2 := allRange_sound 1 n _ h1 b (by omega) (by omega)
  simp [hab, habn] at h2
  rcases h2 with (h2a | h2b) | h2c
  · exact Or.inl h2a
  · exact Or.inr (Or.inl h2b)
  · exact Or.inr (Or.inr h2c)

def checkValid895 (n : Nat) (adj : Nat -> Nat -> Bool) : Bool :=
  checkSimpleGraph n adj && checkTriangleFree n adj && checkNoIndepSchur n adj

theorem checkValid895_sound {n : Nat} {adj : Nat -> Nat -> Bool}
    (h : checkValid895 n adj = true) : IsValid895 n adj := by
  simp [checkValid895] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  exact ⟨checkSimpleGraph_sound h1, checkTriangleFree_sound h2, checkNoIndepSchur_sound h3⟩

/-- Exact edge count on `{1, ..., n}` (`1 <= u < v <= n`). -/
def countRange (lo : Nat) : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | len + 1, f => f lo + countRange (lo + 1) len f

def edgeCount (n : Nat) (adj : Nat -> Nat -> Bool) : Nat :=
  countRange 1 n (fun u =>
    countRange (u + 1) (n - u) (fun v => if adj u v then 1 else 0))

/-! ## Part 3: Concrete Witness Certifications (`n = 8` Bipartite & `n = 17` Extremal) -/

/-- Exact WS(2) = 8 witness coloring: `{1, 2, 4, 8}` vs `{3, 5, 6, 7}`. -/
def ws8Col (x : Nat) : Bool :=
  x == 1 || x == 2 || x == 4 || x == 8

def k44Adj (u v : Nat) : Bool :=
  ws8Col u != ws8Col v

theorem weakSchur2_eight_exists : ∃ col : Nat -> Bool, IsWeakSchur2Coloring 8 col := by
  refine ⟨ws8Col, ?_⟩
  have hchk : checkNoIndepSchur 8 k44Adj = true := by rfl
  have hns : NoIndepSchurTriple 8 k44Adj := checkNoIndepSchur_sound hchk
  have hprop : IsProper2Coloring 8 k44Adj ws8Col := by
    intro u v _ _ _ _ huv hEq
    simp [k44Adj, hEq] at huv
  exact bipartite_valid895_implies_weakSchur2 hns hprop

theorem bipartite_valid895_eight_exists :
    ∃ adj, IsValid895 8 adj ∧ IsBipartite 8 adj ∧ edgeCount 8 adj = 16 := by
  refine ⟨k44Adj, checkValid895_sound (by rfl), ⟨ws8Col, ?_⟩, rfl⟩
  intro u v _ _ _ _ huv hEq
  simp [k44Adj, hEq] at huv

/-- Unique 48-edge maximal valid Erdos #895 graph on `{1..17}` (0-indexed bitmasks). -/
def mask17Max : Nat -> Nat
  | 1  => 21588
  | 2  => 78384
  | 3  => 68257
  | 4  => 7744
  | 5  => 35075
  | 6  => 50246
  | 7  => 74025
  | 8  => 28932
  | 9  => 1744
  | 10 => 49422
  | 11 => 74025
  | 12 => 24604
  | 13 => 32907
  | 14 => 36034
  | 15 => 68257
  | 16 => 78384
  | 17 => 50246
  | _  => 0

def witness17MaxAdj (u v : Nat) : Bool :=
  if 1 ≤ u && u ≤ 17 && 1 ≤ v && v ≤ 17 then
    Nat.testBit (mask17Max u) (v - 1)
  else
    false

/-- Concrete 40-edge minimal valid Erdos #895 graph on `{1..17}` (0-indexed bitmasks). -/
def mask17Min : Nat -> Nat
  | 1  => 43540
  | 2  => 39216
  | 3  => 21825
  | 4  => 3840
  | 5  => 17539
  | 6  => 25154
  | 7  => 34980
  | 8  => 848
  | 9  => 8334
  | 10 => 65705
  | 11 => 65564
  | 12 => 65611
  | 13 => 65542
  | 14 => 65825
  | 15 => 65588
  | 16 => 67
  | 17 => 32256
  | _  => 0

def witness17MinAdj (u v : Nat) : Bool :=
  if 1 ≤ u && u ≤ 17 && 1 ≤ v && v ≤ 17 then
    Nat.testBit (mask17Min u) (v - 1)
  else
    false

theorem witness17Max_valid : IsValid895 17 witness17MaxAdj :=
  checkValid895_sound (by rfl)

theorem witness17Max_edges : edgeCount 17 witness17MaxAdj = 48 := rfl

theorem witness17Max_not_bipartite : ¬ IsBipartite 17 witness17MaxAdj :=
  no_bipartite_valid895_ge_nine (by omega) witness17Max_valid

theorem witness17Min_valid : IsValid895 17 witness17MinAdj :=
  checkValid895_sound (by rfl)

theorem witness17Min_edges : edgeCount 17 witness17MinAdj = 40 := rfl

theorem witness17Min_not_bipartite : ¬ IsBipartite 17 witness17MinAdj :=
  no_bipartite_valid895_ge_nine (by omega) witness17Min_valid

#print axioms valid895_hereditary
#print axioms no_valid895_ge_of_no_valid895
#print axioms bipartite_valid895_implies_weakSchur2
#print axioms weakSchur2_nine_impossible
#print axioms no_bipartite_valid895_ge_nine
#print axioms checkValid895_sound
#print axioms weakSchur2_eight_exists
#print axioms bipartite_valid895_eight_exists
#print axioms witness17Max_valid
#print axioms witness17Max_edges
#print axioms witness17Max_not_bipartite
#print axioms witness17Min_valid
#print axioms witness17Min_edges
#print axioms witness17Min_not_bipartite

end Erdos895Soundness
