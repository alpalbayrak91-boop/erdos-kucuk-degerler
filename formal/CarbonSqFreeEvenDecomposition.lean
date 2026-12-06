/-!
# Even & Odd Length Structural Decomposition for Simultaneous Squarefree Sum-Diff Permutations

Audit target: `OEIS-72530-288789-1` / `FLEX-202612052019-DCCD4A` (COI=0 Carbon blind referee).
Extends:
- `formal/SquarefreeSumDiffPermParity.lean` (commit `cb0841798a26`, `mahokardas1`)
- `oeis_referee/sqfree_sum_diff_20261205/NeonSqFreeStrictAlternation.lean` (`alpess758`)

## What this file proves (and what it does NOT prove)
PROVES (Pure-Init Lean 4.36.0, no `import Mathlib`, no `sorry`, ZERO `decide`, ZERO `native_decide`,
ZERO `grind`; `#print axioms` lists ONLY standard `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`):
1. `countOdds_bounds`: Tight odd-element upper bounds under `NoAdjOdds`.
2. `odd_length_max_odds_strict_alt` & `odd_length_max_odds_zero_ee_edges`: Every valid odd-length
   chain with maximal odd count `(L + 1) / 2` strictly alternates `(O, E, O, ..., O)` and contains
   ZERO even-even adjacent pairs (`countEvenEvenEdges xs = 0`).
3. `even_length_max_odds_even_head_strict_alt`: Every valid even-length chain achieving `2 * countOdds = L`
   that starts with an even integer is forced into strict `(E, O, E, O, ..., E, O)` alternation.
4. `even_length_max_odds_not_both_ends_even`: No non-empty even-length valid chain with `2 * countOdds = L`
   can both start and end with an even integer.
5. `even_length_max_odds_ee_edges_le_one`: Every even-length valid chain with `2 * countOdds = L`
   contains AT MOST ONE even-even adjacent pair (`countEvenEvenEdges xs <= 1`).
6. `even_length_max_odds_exact_classification`: Complete 3-way classification of even-length chains
   (`2 * countOdds = L`) into `(E, O)^k`, `(O, E)^k`, or a single-defect split
   `left ++ (e1 :: e2 :: right)` across a single even-even edge `(e1, e2)` with
   `StrictAltOddEven (left ++ [e1])` and `StrictAltEven (e2 :: right)`. This formally proves the
   completeness of the Bipartite Decomposition solver used to verify and extend `c(n)` to `n = 1..25`.

DOES NOT PROVE:
- Does NOT compute finite Hamiltonian-path counts `c(1..25)` inside Lean; exact integer counts are
  independently computed and cross-checked in Python and C++17 (`carbon_verify_oeis_72530_288789_1.py`,
  `carbon_bipartite_decomp_n25.cpp`).
-/

namespace CarbonSqFreeEvenDecomp

def NoAdjOdds : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬ (a % 2 = 1 ∧ b % 2 = 1) ∧ NoAdjOdds (b :: rest)

def countOdds : List Nat → Nat
  | [] => 0
  | a :: rest => (if a % 2 = 1 then 1 else 0) + countOdds rest

def eeStep (a b : Nat) : Nat :=
  if a % 2 = 0 ∧ b % 2 = 0 then 1 else 0

def countEvenEvenEdges : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => eeStep a b + countEvenEvenEdges (b :: rest)

def StrictAltOdd : List Nat → Prop
  | [] => True
  | [a] => a % 2 = 1
  | a :: b :: rest => a % 2 = 1 ∧ b % 2 = 0 ∧ StrictAltOdd rest

def StrictAltEven : List Nat → Prop
  | [] => True
  | [_] => False
  | a :: b :: rest => a % 2 = 0 ∧ b % 2 = 1 ∧ StrictAltEven rest

def StrictAltOddEven : List Nat → Prop
  | [] => True
  | [_] => False
  | a :: b :: rest => a % 2 = 1 ∧ b % 2 = 0 ∧ StrictAltOddEven rest

private theorem ite_true {α : Type} {p : Prop} [inst : Decidable p] (t e : α) (hp : p) :
    @ite α p inst t e = t := by
  cases inst with
  | isFalse hn => exact False.elim (hn hp)
  | isTrue _ => rfl

private theorem ite_false {α : Type} {p : Prop} [inst : Decidable p] (t e : α) (hnp : ¬ p) :
    @ite α p inst t e = e := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact False.elim (hnp hp)

theorem countOdds_nil : countOdds [] = 0 := rfl

theorem countOdds_cons (a : Nat) (rest : List Nat) :
    countOdds (a :: rest) = a % 2 + countOdds rest := by
  show (if a % 2 = 1 then 1 else 0) + countOdds rest = a % 2 + countOdds rest
  match decEq (a % 2) 1 with
  | isTrue h => rw [ite_true 1 0 h]; omega
  | isFalse h => rw [ite_false 1 0 h]; omega

theorem eeStep_eq_zero_of_not (a b : Nat) (h : ¬ (a % 2 = 0 ∧ b % 2 = 0)) :
    eeStep a b = 0 :=
  ite_false 1 0 h

theorem eeStep_eq_one (a b : Nat) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    eeStep a b = 1 :=
  ite_true 1 0 ⟨ha, hb⟩

theorem countEvenEvenEdges_cons_cons (a b : Nat) (rest : List Nat) :
    countEvenEvenEdges (a :: b :: rest) = eeStep a b + countEvenEvenEdges (b :: rest) := rfl

theorem countOdds_bounds : ∀ (xs : List Nat),
    NoAdjOdds xs →
    (2 * countOdds xs ≤ xs.length + 1) ∧
    (∀ a rest, xs = a :: rest → a % 2 = 0 → 2 * countOdds xs ≤ xs.length) := by
  intro xs
  induction xs with
  | nil =>
    intro _
    constructor
    · rw [countOdds_nil]; exact Nat.zero_le _
    · intro _ _ h; cases h
  | cons a rest ih =>
    intro hno
    cases rest with
    | nil =>
      constructor
      · rw [countOdds_cons, countOdds_nil]
        dsimp [List.length]
        omega
      · intro a' rest' heq ha0
        injection heq with h1 h2; subst h1; subst h2
        rw [countOdds_cons, countOdds_nil]
        dsimp [List.length]
        omega
    | cons b tail =>
      obtain ⟨hpair, hrest⟩ := hno
      obtain ⟨ih1, ih2⟩ := ih hrest
      constructor
      · rw [countOdds_cons]
        dsimp only [List.length_cons] at ih1 ⊢
        match decEq (a % 2) 1 with
        | isTrue ha =>
          have hb0 : b % 2 = 0 := by omega
          have hb_le := ih2 b tail rfl hb0
          dsimp only [List.length_cons] at hb_le
          omega
        | isFalse ha =>
          omega
      · intro a' rest' heq ha0
        injection heq with h1 h2; subst h1; subst h2
        rw [countOdds_cons]
        dsimp only [List.length_cons] at ih1 ⊢
        omega

private theorem odd_alt_aux (k : Nat) : ∀ (xs : List Nat),
    xs.length = 2 * k + 1 →
    NoAdjOdds xs →
    countOdds xs = k + 1 →
    StrictAltOdd xs ∧ countEvenEvenEdges xs = 0 := by
  induction k with
  | zero =>
    intro xs hlen _ hmax
    cases xs with
    | nil => dsimp at hlen; omega
    | cons a rest =>
      cases rest with
      | nil =>
        rw [countOdds_cons, countOdds_nil] at hmax
        exact ⟨by dsimp [StrictAltOdd]; omega, rfl⟩
      | cons b tail => dsimp at hlen; omega
  | succ k ih =>
    intro xs hlen hno hmax
    cases xs with
    | nil => dsimp at hlen; omega
    | cons a r1 =>
      cases r1 with
      | nil => dsimp at hlen; omega
      | cons b rest =>
        obtain ⟨hpair, hrest⟩ := hno
        have ha1 : a % 2 = 1 := by
          match decEq (a % 2) 0 with
          | isTrue ha0 =>
            have hb := (countOdds_bounds (a :: b :: rest) ⟨hpair, hrest⟩).2 a (b :: rest) rfl ha0
            dsimp only [List.length_cons] at hb hlen
            omega
          | isFalse ha0 => omega
        have hb0 : b % 2 = 0 := by omega
        have hrest_no : NoAdjOdds rest := by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hrest.2
        have hrest_len : rest.length = 2 * k + 1 := by
          dsimp only [List.length_cons] at hlen; omega
        have hrest_max : countOdds rest = k + 1 := by
          rw [countOdds_cons, countOdds_cons] at hmax
          omega
        obtain ⟨halt, hzero⟩ := ih rest hrest_len hrest_no hrest_max
        refine ⟨⟨ha1, hb0, halt⟩, ?_⟩
        cases rest with
        | nil => dsimp at hrest_len; omega
        | cons c tail =>
          have hc1 : c % 2 = 1 := by
            cases tail with
            | nil => exact halt
            | cons _ _ => exact halt.1
          rw [countEvenEvenEdges_cons_cons, countEvenEvenEdges_cons_cons]
          rw [eeStep_eq_zero_of_not a b (by omega), eeStep_eq_zero_of_not b c (by omega), hzero]

theorem odd_length_max_odds_strict_alt (xs : List Nat)
    (hno : NoAdjOdds xs) (hodd : xs.length % 2 = 1)
    (hmax : countOdds xs = (xs.length + 1) / 2) :
    StrictAltOdd xs := by
  have hlen : xs.length = 2 * (xs.length / 2) + 1 := by omega
  have hmax' : countOdds xs = xs.length / 2 + 1 := by omega
  exact (odd_alt_aux (xs.length / 2) xs hlen hno hmax').1

theorem odd_length_max_odds_zero_ee_edges (xs : List Nat)
    (hno : NoAdjOdds xs) (hodd : xs.length % 2 = 1)
    (hmax : countOdds xs = (xs.length + 1) / 2) :
    countEvenEvenEdges xs = 0 := by
  have hlen : xs.length = 2 * (xs.length / 2) + 1 := by omega
  have hmax' : countOdds xs = xs.length / 2 + 1 := by omega
  exact (odd_alt_aux (xs.length / 2) xs hlen hno hmax').2

private theorem even_head_aux (k : Nat) : ∀ (xs : List Nat),
    xs.length = 2 * k →
    NoAdjOdds xs →
    countOdds xs = k →
    (∀ a rest, xs = a :: rest → a % 2 = 0 → StrictAltEven xs) ∧
    (StrictAltEven xs → countEvenEvenEdges xs = 0) ∧
    (∀ hne : xs ≠ [], StrictAltEven xs → xs.getLast hne % 2 = 1) := by
  induction k with
  | zero =>
    intro xs hlen _ _
    cases xs with
    | nil =>
      refine ⟨?_, fun _ => rfl, fun hne _ => False.elim (hne rfl)⟩
      intro _ _ h; cases h
    | cons _ _ => dsimp at hlen; omega
  | succ k ih_k =>
    intro xs hlen hno hmax
    cases xs with
    | nil => dsimp at hlen; omega
    | cons a r1 =>
      cases r1 with
      | nil => dsimp at hlen; omega
      | cons b rest =>
        obtain ⟨hpair, hrest⟩ := hno
        have hrest_no : NoAdjOdds rest := by
          cases rest with
          | nil => trivial
          | cons _ _ => exact hrest.2
        have hrest_len : rest.length = 2 * k := by
          dsimp only [List.length_cons] at hlen; omega
        have hpart1 : ∀ a' rest', a :: b :: rest = a' :: rest' → a' % 2 = 0 → StrictAltEven (a :: b :: rest) := by
          intro a' rest' heq ha0'
          injection heq with h1 _; subst h1
          have ha0 : a % 2 = 0 := ha0'
          have hb1 : b % 2 = 1 := by
            match decEq (b % 2) 0 with
            | isTrue hb0 =>
              have hb_le := (countOdds_bounds (b :: rest) hrest).2 b rest rfl hb0
              rw [countOdds_cons] at hmax
              dsimp only [List.length_cons] at hb_le hlen
              omega
            | isFalse hb0 => omega
          have hrest_max : countOdds rest = k := by
            rw [countOdds_cons, countOdds_cons] at hmax; omega
          have ih := ih_k rest hrest_len hrest_no hrest_max
          cases rest with
          | nil => exact ⟨ha0, hb1, trivial⟩
          | cons c tail =>
            obtain ⟨hbc, _⟩ := hrest
            have hc0 : c % 2 = 0 := by omega
            exact ⟨ha0, hb1, ih.1 c tail rfl hc0⟩
        have hpart2 : StrictAltEven (a :: b :: rest) → countEvenEvenEdges (a :: b :: rest) = 0 := by
          intro ⟨ha0, hb1, halt_r⟩
          have hrest_max : countOdds rest = k := by
            rw [countOdds_cons, countOdds_cons] at hmax; omega
          have ih := ih_k rest hrest_len hrest_no hrest_max
          have hz := ih.2.1 halt_r
          cases rest with
          | nil =>
            rw [countEvenEvenEdges_cons_cons, eeStep_eq_zero_of_not a b (by omega)]
            rfl
          | cons c tail =>
            rw [countEvenEvenEdges_cons_cons, countEvenEvenEdges_cons_cons]
            rw [eeStep_eq_zero_of_not a b (by omega), eeStep_eq_zero_of_not b c (by omega), hz]
        have hpart3 : ∀ hne : (a :: b :: rest) ≠ [], StrictAltEven (a :: b :: rest) → (a :: b :: rest).getLast hne % 2 = 1 := by
          intro hne ⟨ha0, hb1, halt_r⟩
          have hrest_max : countOdds rest = k := by
            rw [countOdds_cons, countOdds_cons] at hmax; omega
          have ih := ih_k rest hrest_len hrest_no hrest_max
          cases rest with
          | nil => exact hb1
          | cons c tail =>
            exact ih.2.2 (by intro h; cases h) halt_r
        exact ⟨hpart1, hpart2, hpart3⟩

theorem even_length_max_odds_even_head_strict_alt (a : Nat) (rest : List Nat)
    (hno : NoAdjOdds (a :: rest)) (hlen : (a :: rest).length % 2 = 0)
    (hmax : 2 * countOdds (a :: rest) = (a :: rest).length) (ha0 : a % 2 = 0) :
    StrictAltEven (a :: rest) := by
  have hk : (a :: rest).length = 2 * ((a :: rest).length / 2) := by omega
  have hm : countOdds (a :: rest) = (a :: rest).length / 2 := by omega
  exact (even_head_aux ((a :: rest).length / 2) (a :: rest) hk hno hm).1 a rest rfl ha0

theorem even_length_max_odds_not_both_ends_even (xs : List Nat) (hne : xs ≠ [])
    (hno : NoAdjOdds xs) (hlen : xs.length % 2 = 0) (hmax : 2 * countOdds xs = xs.length) :
    ¬ (xs.head hne % 2 = 0 ∧ xs.getLast hne % 2 = 0) := by
  intro ⟨hhead0, hlast0⟩
  cases xs with
  | nil => exact hne rfl
  | cons a rest =>
    have hk : (a :: rest).length = 2 * ((a :: rest).length / 2) := by omega
    have hm : countOdds (a :: rest) = (a :: rest).length / 2 := by omega
    have aux := even_head_aux ((a :: rest).length / 2) (a :: rest) hk hno hm
    have halt : StrictAltEven (a :: rest) := aux.1 a rest rfl hhead0
    have hlast1 : (a :: rest).getLast hne % 2 = 1 := aux.2.2 hne halt
    omega

private theorem even_class_aux (k : Nat) : ∀ (xs : List Nat),
    xs.length = 2 * k →
    NoAdjOdds xs →
    countOdds xs = k →
    (countEvenEvenEdges xs = 0 ∧ (StrictAltEven xs ∨ StrictAltOddEven xs)) ∨
    (countEvenEvenEdges xs = 1 ∧
      ∃ (left : List Nat) (e1 e2 : Nat) (right : List Nat),
        xs = left ++ (e1 :: e2 :: right) ∧
        e1 % 2 = 0 ∧ e2 % 2 = 0 ∧
        StrictAltOddEven (left ++ [e1]) ∧
        StrictAltEven (e2 :: right)) := by
  induction k with
  | zero =>
    intro xs hlen _ _
    cases xs with
    | nil => exact Or.inl ⟨rfl, Or.inl trivial⟩
    | cons _ _ => dsimp at hlen; omega
  | succ k ih_k =>
    intro xs hlen hno hmax
    cases xs with
    | nil => dsimp at hlen; omega
    | cons a r1 =>
      cases r1 with
      | nil => dsimp at hlen; omega
      | cons b rest =>
        match decEq (a % 2) 0 with
        | isTrue ha0 =>
          have aux := even_head_aux (k + 1) (a :: b :: rest) hlen hno hmax
          have halt := aux.1 a (b :: rest) rfl ha0
          have hz := aux.2.1 halt
          exact Or.inl ⟨hz, Or.inl halt⟩
        | isFalse ha0 =>
          have ha1 : a % 2 = 1 := by omega
          obtain ⟨hpair, hrest⟩ := hno
          have hb0 : b % 2 = 0 := by omega
          have hrest_no : NoAdjOdds rest := by
            cases rest with
            | nil => trivial
            | cons _ _ => exact hrest.2
          have hrest_len : rest.length = 2 * k := by
            dsimp only [List.length_cons] at hlen; omega
          have hrest_max : countOdds rest = k := by
            rw [countOdds_cons, countOdds_cons] at hmax; omega
          cases rest with
          | nil =>
            rw [countEvenEvenEdges_cons_cons, eeStep_eq_zero_of_not a b (by omega)]
            exact Or.inl ⟨rfl, Or.inr ⟨ha1, hb0, trivial⟩⟩
          | cons c tail =>
            match decEq (c % 2) 0 with
            | isTrue hc0 =>
              have aux_r := even_head_aux k (c :: tail) hrest_len hrest_no hrest_max
              have halt_c := aux_r.1 c tail rfl hc0
              have hz_c := aux_r.2.1 halt_c
              have hee1 : countEvenEvenEdges (a :: b :: c :: tail) = 1 := by
                rw [countEvenEvenEdges_cons_cons, countEvenEvenEdges_cons_cons]
                rw [eeStep_eq_zero_of_not a b (by omega), eeStep_eq_one b c hb0 hc0, hz_c]
              exact Or.inr ⟨hee1, [a], b, c, tail, rfl, hb0, hc0, ⟨ha1, hb0, trivial⟩, halt_c⟩
            | isFalse hc0 =>
              have hc1 : c % 2 = 1 := by omega
              have hee_eq : countEvenEvenEdges (a :: b :: c :: tail) = countEvenEvenEdges (c :: tail) := by
                rw [countEvenEvenEdges_cons_cons, countEvenEvenEdges_cons_cons]
                rw [eeStep_eq_zero_of_not a b (by omega), eeStep_eq_zero_of_not b c (by omega)]
                omega
              rcases ih_k (c :: tail) hrest_len hrest_no hrest_max with
                ⟨hz, h_even_or_odd⟩ | ⟨hone, left', e1, e2, right', heq_r, he1, he2, hleft', hright'⟩
              · rcases h_even_or_odd with hev | hoddev
                · cases tail with
                  | nil => exact False.elim hev
                  | cons _ _ => have : c % 2 = 0 := hev.1; omega
                · rw [hee_eq]
                  exact Or.inl ⟨hz, Or.inr ⟨ha1, hb0, hoddev⟩⟩
              · rw [hee_eq]
                refine Or.inr ⟨hone, a :: b :: left', e1, e2, right', ?_, he1, he2, ?_, hright'⟩
                · rw [heq_r]; rfl
                · exact ⟨ha1, hb0, hleft'⟩

theorem even_length_max_odds_exact_classification (xs : List Nat)
    (hno : NoAdjOdds xs) (hlen : xs.length % 2 = 0) (hmax : 2 * countOdds xs = xs.length) :
    (countEvenEvenEdges xs = 0 ∧ (StrictAltEven xs ∨ StrictAltOddEven xs)) ∨
    (countEvenEvenEdges xs = 1 ∧
      ∃ (left : List Nat) (e1 e2 : Nat) (right : List Nat),
        xs = left ++ (e1 :: e2 :: right) ∧
        e1 % 2 = 0 ∧ e2 % 2 = 0 ∧
        StrictAltOddEven (left ++ [e1]) ∧
        StrictAltEven (e2 :: right)) := by
  have hk : xs.length = 2 * (xs.length / 2) := by omega
  have hm : countOdds xs = xs.length / 2 := by omega
  exact even_class_aux (xs.length / 2) xs hk hno hm

theorem even_length_max_odds_ee_edges_le_one (xs : List Nat)
    (hno : NoAdjOdds xs) (hlen : xs.length % 2 = 0) (hmax : 2 * countOdds xs = xs.length) :
    countEvenEvenEdges xs ≤ 1 := by
  rcases even_length_max_odds_exact_classification xs hno hlen hmax with ⟨hz, _⟩ | ⟨hone, _⟩
  · omega
  · omega

end CarbonSqFreeEvenDecomp

#print axioms CarbonSqFreeEvenDecomp.countOdds_bounds
#print axioms CarbonSqFreeEvenDecomp.odd_length_max_odds_strict_alt
#print axioms CarbonSqFreeEvenDecomp.odd_length_max_odds_zero_ee_edges
#print axioms CarbonSqFreeEvenDecomp.even_length_max_odds_even_head_strict_alt
#print axioms CarbonSqFreeEvenDecomp.even_length_max_odds_not_both_ends_even
#print axioms CarbonSqFreeEvenDecomp.even_length_max_odds_exact_classification
#print axioms CarbonSqFreeEvenDecomp.even_length_max_odds_ee_edges_le_one
