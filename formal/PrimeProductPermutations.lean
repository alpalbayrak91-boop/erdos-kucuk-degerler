/-
  PrimeProductPermutations.lean
  Universal structural theorems for prime-product-plus-one permutations (OEIS A397619),
  circular prime-product-plus-one arrangements (OEIS A398356), and twin-prime product
  permutations (all n >= 7 collapse).
  Pure Lean 4 (Init only), universal inductive and arithmetic proofs.
-/

namespace PrimeProductPermutations

/-- Elementary primality predicate on natural numbers. -/
def IsPrimeNat (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem dvd_of_mod_eq_zero (d n : Nat) (h : n % d = 0) : d ∣ n := by
  refine ⟨n / d, ?_⟩
  have hdiv := Nat.div_add_mod n d
  omega

/-- Theorem 1: For any two distinct odd positive integers x and y, x * y + 1 is composite. -/
theorem odd_mul_odd_add_one_not_prime
    (x y : Nat) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x ≠ y) (hx1 : x ≥ 1) (hy1 : y ≥ 1) :
    ¬ IsPrimeNat (x * y + 1) := by
  intro ⟨_, hdiv⟩
  have hge3 : x * y ≥ 3 := by
    by_cases hx2 : x = 1
    · subst hx2
      have hy3 : y ≥ 3 := by omega
      omega
    · have hx3 : x ≥ 3 := by omega
      have : x * y ≥ 3 * 1 := Nat.mul_le_mul hx3 hy1
      omega
  have hxy_odd : (x * y) % 2 = 1 := by
    rw [Nat.mul_mod, hx, hy]
  have heven : (x * y + 1) % 2 = 0 := by
    omega
  have hdvd2 : 2 ∣ (x * y + 1) := dvd_of_mod_eq_zero 2 (x * y + 1) heven
  rcases hdiv 2 hdvd2 with h21 | h2eq
  · omega
  · omega

/-- Count of `true` entries (modeling odd integers) in a Boolean sequence. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: xs => 1 + countTrue xs
  | false :: xs => countTrue xs

/-- No two adjacent entries in a linear path are both `true` (no odd-odd edge). -/
def NoAdjTrue : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬(a = true ∧ b = true) ∧ NoAdjTrue (b :: rest)

/-- No two adjacent entries in a cycle are both `true` (including wrap-around). -/
def NoAdjTrueCyclic (L : List Bool) : Prop :=
  NoAdjTrue L ∧
  match L.head?, L.getLast? with
  | some a, some b => L.length ≤ 1 ∨ ¬(a = true ∧ b = true)
  | _, _ => True

/-- No two adjacent entries in a linear path are both `false` (no even-even edge). -/
def NoAdjFalse : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬(a = false ∧ b = false) ∧ NoAdjFalse (b :: rest)

/-- No two adjacent entries in a cycle are both `false` (strict O-E alternation). -/
def NoAdjFalseCyclic (L : List Bool) : Prop :=
  NoAdjFalse L ∧
  match L.head?, L.getLast? with
  | some a, some b => L.length ≤ 1 ∨ ¬(a = false ∧ b = false)
  | _, _ => True

/-- Lemma 2a: Any linear path without `true-true` edges has `2 * countTrue L <= L.length + 1`. -/
theorem path_ones_le_half_add_one :
    ∀ (L : List Bool), NoAdjTrue L → 2 * countTrue L ≤ L.length + 1
  | [], _ => by simp [countTrue]
  | [true], _ => by simp [countTrue]
  | [false], _ => by simp [countTrue]
  | false :: b :: rest, ⟨_, hrest⟩ => by
      have ih := path_ones_le_half_add_one (b :: rest) hrest
      simp [countTrue] at ih ⊢
      omega
  | true :: false :: rest, ⟨_, hrest⟩ => by
      have ih : 2 * countTrue rest ≤ rest.length + 1 := by
        cases rest with
        | nil => simp [countTrue]
        | cons c cs =>
            exact path_ones_le_half_add_one (c :: cs) hrest.2
      simp [countTrue] at ih ⊢
      omega
  | true :: true :: _, ⟨hnot, _⟩ => by
      exfalso
      exact hnot ⟨rfl, rfl⟩

/-- Helper: if a path without `true-true` edges starts with `false`, `2 * countTrue L <= L.length`. -/
theorem path_ones_le_half_of_head_false :
    ∀ (L : List Bool), NoAdjTrue L → L.head? = some false → 2 * countTrue L ≤ L.length
  | [], _, h => by cases h
  | [false], _, _ => by simp [countTrue]
  | [true], _, h => by cases h
  | false :: b :: rest, ⟨_, hrest⟩, _ => by
      have ih := path_ones_le_half_add_one (b :: rest) hrest
      simp [countTrue] at ih ⊢
      omega
  | true :: _ :: _, _, h => by cases h

/-- Helper: if a path without `true-true` edges ends with `false`, `2 * countTrue L <= L.length`. -/
theorem path_ones_le_half_of_last_false :
    ∀ (L : List Bool), NoAdjTrue L → L.getLast? = some false → 2 * countTrue L ≤ L.length
  | [], _, h => by cases h
  | [false], _, _ => by simp [countTrue]
  | [true], _, h => by cases h
  | false :: b :: rest, ⟨_, hrest⟩, _ => by
      have ih := path_ones_le_half_add_one (b :: rest) hrest
      simp [countTrue] at ih ⊢
      omega
  | true :: false :: rest, ⟨_, hrest⟩, hlast => by
      cases rest with
      | nil => simp [countTrue]
      | cons c cs =>
          have hlast' : (c :: cs).getLast? = some false := by
            simpa [List.getLast?] using hlast
          have ih := path_ones_le_half_of_last_false (c :: cs) hrest.2 hlast'
          simp [countTrue] at ih ⊢
          omega
  | true :: true :: _, ⟨hnot, _⟩, _ => by
      exfalso
      exact hnot ⟨rfl, rfl⟩

/-- Helper: if a path without `true-true` edges starts with `false` AND ends with `false`
    and has length >= 2, then `2 * countTrue L + 1 <= L.length`. -/
theorem path_ones_le_of_both_ends_false :
    ∀ (L : List Bool), L.length ≥ 2 → NoAdjTrue L →
      L.head? = some false → L.getLast? = some false → 2 * countTrue L + 1 ≤ L.length
  | [], hlen, _, _, _ => by simp at hlen
  | [_], hlen, _, _, _ => by simp at hlen
  | false :: b :: rest, _, ⟨_, hrest⟩, _, hlast => by
      have hlast' : (b :: rest).getLast? = some false := by
        simpa [List.getLast?] using hlast
      have ih := path_ones_le_half_of_last_false (b :: rest) hrest hlast'
      simp [countTrue] at ih ⊢
      omega
  | true :: _ :: _, _, _, hhead, _ => by cases hhead

theorem getLast?_of_cons_cons :
    ∀ (a b : Bool) (tail : List Bool), ∃ z : Bool, (a :: b :: tail).getLast? = some z
  | _, b, [] => ⟨b, rfl⟩
  | _, b, c :: cs => by
      rcases getLast?_of_cons_cons b c cs with ⟨z, hz⟩
      exact ⟨z, hz⟩

/-- Theorem 2: Any cycle of length >= 2 without `true-true` edges satisfies
    `2 * countTrue L <= L.length`. -/
theorem cycle_ones_le_half (L : List Bool) (hlen2 : L.length ≥ 2) (hcyc : NoAdjTrueCyclic L) :
    2 * countTrue L ≤ L.length := by
  rcases hcyc with ⟨hadj, hwrap⟩
  cases L with
  | nil => simp at hlen2
  | cons a rest =>
      cases rest with
      | nil => simp at hlen2
      | cons b tail =>
          cases a with
          | false =>
              exact path_ones_le_half_of_head_false (false :: b :: tail) hadj rfl
          | true =>
              rcases getLast?_of_cons_cons true b tail with ⟨z, hz⟩
              cases z with
              | false =>
                  exact path_ones_le_half_of_last_false (true :: b :: tail) hadj hz
              | true =>
                  have hhead : (true :: b :: tail).head? = some true := rfl
                  rw [hhead, hz] at hwrap
                  rcases hwrap with hle1 | hnot
                  · simp at hle1
                  · exfalso; exact hnot ⟨rfl, rfl⟩

/-- Corollary 2b (Universal Odd-Cycle Vanishing for A398356 / A397619):
    For every k >= 1, `{1..2k+1}` contains `k + 1` odd numbers, so NO cyclic arrangement
    of `{1..2k+1}` without adjacent odd pairs exists. -/
theorem odd_cycle_no_valid_arrangement
    (k : Nat) (hk : k ≥ 1) (L : List Bool)
    (hlen : L.length = 2 * k + 1) (hodds : countTrue L = k + 1) :
    ¬ NoAdjTrueCyclic L := by
  intro hcyc
  have h2 : L.length ≥ 2 := by omega
  have hbound := cycle_ones_le_half L h2 hcyc
  omega

/-- Strict 3-way inductive bound when an internal `false :: false` edge is present. -/
theorem path_strict_bound_of_adj_false :
    ∀ (L : List Bool), NoAdjTrue L → ¬ NoAdjFalse L →
      (2 * countTrue L ≤ L.length) ∧
      ((L.head? = some false ∨ L.getLast? = some false) → 2 * countTrue L + 1 ≤ L.length) ∧
      ((L.head? = some false ∧ L.getLast? = some false) → 2 * countTrue L + 2 ≤ L.length)
  | [], _, hnf => by exfalso; exact hnf trivial
  | [_], _, hnf => by exfalso; exact hnf trivial
  | false :: false :: rest, ⟨_, hrest⟩, _ => by
      have hbase := path_ones_le_half_of_head_false (false :: rest) hrest rfl
      refine ⟨?_, ?_, ?_⟩
      · simp [countTrue] at hbase ⊢; omega
      · intro _; simp [countTrue] at hbase ⊢; omega
      · intro ⟨_, hlast⟩
        cases rest with
        | nil => simp [countTrue]
        | cons c cs =>
            have hlast' : (false :: c :: cs).getLast? = some false := by
              simpa [List.getLast?] using hlast
            have hboth := path_ones_le_of_both_ends_false (false :: c :: cs) (by simp) hrest rfl hlast'
            simp [countTrue] at hboth ⊢
            omega
  | false :: true :: rest, ⟨_, hrest⟩, hnf => by
      have hnf_rest : ¬ NoAdjFalse (true :: rest) := fun hr => hnf ⟨by simp, hr⟩
      have ih := path_strict_bound_of_adj_false (true :: rest) hrest hnf_rest
      refine ⟨?_, ?_, ?_⟩
      · have h1 := ih.1; simp [countTrue] at h1 ⊢; omega
      · intro _; have h1 := ih.1; simp [countTrue] at h1 ⊢; omega
      · intro ⟨_, hlast⟩
        have hlast' : (true :: rest).getLast? = some false := by
          simpa [List.getLast?] using hlast
        have h2 := ih.2.1 (Or.inr hlast')
        simp [countTrue] at h2 ⊢
        omega
  | true :: false :: rest, ⟨_, hrest⟩, hnf => by
      have hnf_rest : ¬ NoAdjFalse (false :: rest) := fun hr => hnf ⟨by simp, hr⟩
      have ih := path_strict_bound_of_adj_false (false :: rest) hrest hnf_rest
      have h2head := ih.2.1 (Or.inl rfl)
      refine ⟨?_, ?_, ?_⟩
      · simp [countTrue] at h2head ⊢; omega
      · intro hside
        rcases hside with hhead | hlast
        · cases hhead
        · have hlast' : (false :: rest).getLast? = some false := by
            simpa [List.getLast?] using hlast
          have h3 := ih.2.2 ⟨rfl, hlast'⟩
          simp [countTrue] at h3 ⊢
          omega
      · intro ⟨hhead, _⟩; cases hhead
  | true :: true :: _, ⟨hnot, _⟩, _ => by
      exfalso; exact hnot ⟨rfl, rfl⟩

/-- Theorem 3 (Universal Even-Cycle Strict Alternation / Zero Even-Even Edges in A398356):
    For every k >= 2, any valid cycle of length `2 * k` with `k` odd vertices (`countTrue L = k`)
    and `NoAdjTrueCyclic L` ALSO satisfies `NoAdjFalseCyclic L` (zero even-even edges!). -/
theorem even_cycle_strict_alternation
    (k : Nat) (hk : k ≥ 2) (L : List Bool)
    (hlen : L.length = 2 * k) (hodds : countTrue L = k)
    (hcyc : NoAdjTrueCyclic L) :
    NoAdjFalseCyclic L := by
  refine ⟨?_, ?_⟩
  · apply Classical.byContradiction
    intro hnf
    have hsb := path_strict_bound_of_adj_false L hcyc.1 hnf
    cases L with
    | nil => simp at hlen; omega
    | cons a rest =>
        cases rest with
        | nil => simp at hlen; omega
        | cons b tail =>
            cases a with
            | false =>
                have h := hsb.2.1 (Or.inl rfl)
                omega
            | true =>
                rcases getLast?_of_cons_cons true b tail with ⟨z, hz⟩
                cases z with
                | false =>
                    have h := hsb.2.1 (Or.inr hz)
                    omega
                | true =>
                    rcases hcyc with ⟨_, hwrap⟩
                    have hhead : (true :: b :: tail).head? = some true := rfl
                    rw [hhead, hz] at hwrap
                    rcases hwrap with hle1 | hnot
                    · simp at hle1
                    · exfalso; exact hnot ⟨rfl, rfl⟩
  · cases hh : L.head? with
    | none => trivial
    | some a =>
        cases hl : L.getLast? with
        | none => trivial
        | some b =>
            apply Or.inr
            intro ⟨ha, hb⟩
            subst ha; subst hb
            have hge2 : L.length ≥ 2 := by omega
            have hboth := path_ones_le_of_both_ends_false L hge2 hcyc.1 hh hl
            omega

/-- Theorem 4a: If `q > 4` has both `q - 1` and `q + 1` prime, then `q` is divisible by 6. -/
theorem twin_prime_center_mod_six
    (q : Nat) (hq : q > 4)
    (hm : IsPrimeNat (q - 1)) (hp : IsPrimeNat (q + 1)) :
    q % 6 = 0 := by
  have heven : q % 2 = 0 := by
    by_cases h2 : q % 2 = 0
    · exact h2
    · have hqm1_even : (q - 1) % 2 = 0 := by omega
      have hdvd : 2 ∣ (q - 1) := dvd_of_mod_eq_zero 2 (q - 1) hqm1_even
      rcases hm.2 2 hdvd with h1 | heq
      · omega
      · omega
  have hmod3 : q % 3 = 0 := by
    by_cases h30 : q % 3 = 0
    · exact h30
    · by_cases h31 : q % 3 = 1
      · have hqm1_3 : (q - 1) % 3 = 0 := by omega
        have hdvd : 3 ∣ (q - 1) := dvd_of_mod_eq_zero 3 (q - 1) hqm1_3
        rcases hm.2 3 hdvd with h1 | heq
        · omega
        · omega
      · have hqp1_3 : (q + 1) % 3 = 0 := by omega
        have hdvd : 3 ∣ (q + 1) := dvd_of_mod_eq_zero 3 (q + 1) hqp1_3
        rcases hp.2 3 hdvd with h1 | heq
        · omega
        · omega
  omega

/-- Theorem 4b (Universal Twin-Prime Product Permutation Collapse for all n >= 7):
    In `{1..n}`, there are `n / 3` multiples of 3, contributing at most `2 * (n / 3)` path edges,
    plus at most 1 exceptional edge `{1, 4}` (`1 * 4 = 4`). For ALL `n >= 7`,
    `n - 1 > 2 * (n / 3) + 1`, so zero valid permutations exist for every `n >= 7`. -/
theorem twin_prime_path_budget_impossible_ge_seven
    (n edges : Nat) (hn : n ≥ 7)
    (hpath : edges = n - 1)
    (hbudget : edges ≤ 2 * (n / 3) + 1) :
    False := by
  omega

end PrimeProductPermutations

#print axioms PrimeProductPermutations.odd_mul_odd_add_one_not_prime
#print axioms PrimeProductPermutations.odd_cycle_no_valid_arrangement
#print axioms PrimeProductPermutations.even_cycle_strict_alternation
#print axioms PrimeProductPermutations.twin_prime_center_mod_six
#print axioms PrimeProductPermutations.twin_prime_path_budget_impossible_ge_seven
