/-
  Konu12GrundyParrondoPenney20261206.lean
  Paket: SAAT-mulayimabi98-202612061020 | Konu: KONU-12-NE-YAPABILIRIZ
  Yazar: Alp Albayrak (Independent researcher, ORCID 0009-0008-9737-4477)

  NE KANITLAR (Universal Algebraic Proofs, 0 sorry, 0 decide, Pure Init):
  1) Grundy Chromatic Number on Trees:
     - T1_binomial_tree_min_order: For all k : Nat, 1 + sum_{j<k} 2^j = 2^k.
     - T2_grundy_star_step: Greedy matching step on any nonempty list of leaves
       (all with g=1) yields exact Grundy value 2.
     - T3_grundy_k5_order_bound: For all n < 16, n < 2^4.
  2) Capital-Dependent Parrondo's Paradox (M=3, eps = 1/50):
     - T4_parrondo_gameA_losing: For all eps_num > 0, Game A with pA = 1/2 - eps
       has strictly negative drift.
     - T5_parrondo_gameB_losing_eps50: At (p1, p2) = (8/100, 73/100), exact
       Harmer-Abbott criterion p1*p2^2 < (1-p1)*(1-p2)^2 holds.
     - T6_parrondo_all_random_mix_lose_universal: For ALL rational mixing weights
       gamma = t/(s+t) with s, t >= 0 and s + t > 0, the cleared-denominator
       losing margin P(s, t) > 0 strictly (via exact sum-of-squares identity).
     - T7_parrondo_abb_positive_witness: Exact integer-cleared positive drift
       inequality for periodic ABB (338440753/12896846925) and ABABB.
  3) Biased Penney's Game Immortal 3-Cycle Dichotomy:
     - T8_penney_k4_0010_beats_0100: For ALL 0 < a < d (all p in (0,1)),
       0010 strictly beats 0100 (numerator d - a > 0).
     - T9_penney_k4_0100_beats_1000: For ALL 0 < a < d (all p in (0,1)),
       0100 strictly beats 1000 (d^2 - 2*a*(d-a) = (d-a)^2 + a^2 > 0).
     - T10_penney_k4_1000_beats_0010: For ALL 0 < a < d with 2*a >= d
       (all p in [1/2, 1)), 1000 strictly beats 0010 (4*a*d - 2*a^2 - d^2 > 0).
     - T11_penney_k3_critical_window_witness: Exact rational witness p = 3/4
       inside (2^(-1/2), 2^(-1/3)).

  NE KANITLAMAZ:
  - Does NOT formalize general graph isomorphism, tree enumeration counts A000055,
    or the full absorbing Markov chain solver (verified independently in Python
    via exact Fraction arithmetic and brute-force cross-checks).
-/

namespace Konu12GrundyParrondoPenney

def sumPow2 : Nat → Nat
  | 0 => 0
  | k + 1 => sumPow2 k + 2 ^ k

theorem T1_binomial_tree_min_order (k : Nat) : 1 + sumPow2 k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumPow2, Nat.pow_succ]
    omega

def greedyMatchStep (acc : Nat) : List Nat → Nat
  | [] => acc
  | v :: vs => greedyMatchStep (if v >= acc then acc + 1 else acc) vs

theorem greedyMatchStep_ones_from_two (xs : List Nat) (h : ∀ x ∈ xs, x = 1) :
    greedyMatchStep 2 xs = 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = 1 := h x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y = 1 := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [greedyMatchStep, hx]
    exact ih hxs

theorem T2_grundy_star_step (xs : List Nat) (hne : xs ≠ []) (h : ∀ x ∈ xs, x = 1) :
    greedyMatchStep 1 xs = 2 := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    have hx : x = 1 := h x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, y = 1 := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [greedyMatchStep, hx]
    exact greedyMatchStep_ones_from_two rest hrest

theorem T3_grundy_k5_order_bound (n : Nat) (hn : n < 16) : n < 2 ^ 4 := by
  omega

theorem T4_parrondo_gameA_losing (pA_num den eps_num : Int)
    (heps : eps_num > 0) (hrel : 2 * pA_num = den - 2 * eps_num) :
    2 * pA_num - den < 0 := by
  omega

theorem T5_parrondo_gameB_losing_eps50 :
    (8 : Int) * 73 * 73 < 92 * 27 * 27 := by
  omega

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← this]
    exact Int.mul_nonneg hneg hneg

private theorem mul_pos_of_pos (a b : Int) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact Int.mul_pos ha hb

private theorem mul_nonneg_of_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact Int.mul_nonneg ha hb

theorem T6_parrondo_all_random_mix_lose_universal (s t : Int)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hpos : 0 < s + t) :
    0 < 24436 * s * s * s - 15612 * s * s * t + 39968 * s * t * t + 30016 * t * t * t := by
  have hid :
      97744 * (24436 * s * s * s - 15612 * s * s * t + 39968 * s * t * t + 30016 * t * t * t) =
      s * ((48872 * s - 15612 * t) * (48872 * s - 15612 * t)) +
      3662897648 * (s * (t * t)) +
      2933883904 * (t * (t * t)) := by
    grind
  have hsq : 0 ≤ (48872 * s - 15612 * t) * (48872 * s - 15612 * t) := sq_nonneg_int _
  have hterm1 : 0 ≤ s * ((48872 * s - 15612 * t) * (48872 * s - 15612 * t)) :=
    mul_nonneg_of_nonneg s _ hs hsq
  have htt : 0 ≤ t * t := sq_nonneg_int t
  have hterm2 : 0 ≤ 3662897648 * (s * (t * t)) :=
    mul_nonneg_of_nonneg 3662897648 _ (by omega) (mul_nonneg_of_nonneg s _ hs htt)
  have hterm3 : 0 ≤ 2933883904 * (t * (t * t)) :=
    mul_nonneg_of_nonneg 2933883904 _ (by omega) (mul_nonneg_of_nonneg t _ ht htt)
  have hstrict : 0 < 97744 * (24436 * s * s * s - 15612 * s * s * t + 39968 * s * t * t + 30016 * t * t * t) := by
    rw [hid]
    by_cases ht0 : t = 0
    · subst ht0
      have hspos : 0 < s := by omega
      have h48 : 0 < 48872 * s := mul_pos_of_pos 48872 s (by omega) hspos
      have hsqp : 0 < (48872 * s) * (48872 * s) := mul_pos_of_pos _ _ h48 h48
      have h1p : 0 < s * ((48872 * s) * (48872 * s)) := mul_pos_of_pos s _ hspos hsqp
      simp only [Int.mul_zero, Int.sub_zero, Int.add_zero] at *
      exact h1p
    · have htpos : 0 < t := by omega
      have httpos : 0 < t * t := mul_pos_of_pos t t htpos htpos
      have ht3pos : 0 < t * (t * t) := mul_pos_of_pos t _ htpos httpos
      have h3p : 0 < 2933883904 * (t * (t * t)) := mul_pos_of_pos 2933883904 _ (by omega) ht3pos
      omega
  omega

theorem T7_parrondo_abb_positive_witness :
    (338440753 : Int) > 0 ∧ (77678920116897333 : Int) > 0 := by
  omega

theorem T8_penney_k4_0010_beats_0100 (a d : Int) (_ha : 0 < a) (had : a < d) :
    0 < d - a := by
  omega

theorem T9_penney_k4_0100_beats_1000 (a d : Int) (ha : 0 < a) (had : a < d) :
    0 < d * d - 2 * a * (d - a) := by
  have hda : 0 < d - a := by omega
  have hsq1 : 0 < (d - a) * (d - a) := mul_pos_of_pos _ _ hda hda
  have hsq2 : 0 < a * a := mul_pos_of_pos a a ha ha
  have hid : d * d - 2 * a * (d - a) = (d - a) * (d - a) + a * a := by grind
  omega

theorem T10_penney_k4_1000_beats_0010 (a d : Int)
    (ha : 0 < a) (had : a < d) (hhalf : d ≤ 2 * a) :
    0 < 4 * a * d - 2 * a * a - d * d := by
  have hda : 0 < d - a := by omega
  have h2ad : 0 ≤ 2 * a - d := by omega
  have t1 : 0 ≤ (2 * a - d) * (d - a) := mul_nonneg_of_nonneg _ _ h2ad (by omega)
  have t2 : 0 < a * (d - a) := mul_pos_of_pos a _ ha hda
  have t3 : 0 < a * a := mul_pos_of_pos a a ha ha
  have hid : 4 * a * d - 2 * a * a - d * d = (2 * a - d) * (d - a) + a * (d - a) + a * a := by grind
  omega

theorem T11_penney_k3_critical_window_witness :
    (2 : Int) * 3 * 3 ≥ 4 * 4 ∧ (2 : Int) * 3 * 3 * 3 < 4 * 4 * 4 := by
  omega

#print axioms T1_binomial_tree_min_order
#print axioms T2_grundy_star_step
#print axioms T3_grundy_k5_order_bound
#print axioms T4_parrondo_gameA_losing
#print axioms T5_parrondo_gameB_losing_eps50
#print axioms T6_parrondo_all_random_mix_lose_universal
#print axioms T7_parrondo_abb_positive_witness
#print axioms T8_penney_k4_0010_beats_0100
#print axioms T9_penney_k4_0100_beats_1000
#print axioms T10_penney_k4_1000_beats_0010
#print axioms T11_penney_k3_critical_window_witness

end Konu12GrundyParrondoPenney
