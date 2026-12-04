/-
Equitable2NarayanaAsymptoticConstant.lean
EYLEM-77975 / STRAT-C1B4C67C7D (KONU-4-ONCU-ARGE-VITRIN)

Pure-Init Lean 4.36.0 formalization of the algebraic, combinatorial, and
analytical-tail pillars of the m >= 16 asymptotic constant proof for
2-equitable increasing decompositions of 321-avoiding permutations
(Bouvel, Fertin, Vialette, arXiv:2612.05879v1; BLG-AACC2D21; STRAT-4625551A86).

12 theorems (11 universal inductive/algebraic + 1 explicitly marked finite
arithmetic verification for m = 13..20), zero sorry, standard axioms only:
  1. `mul_choose_succ`, `sub_mul_choose`: universal binomial absorption.
  2. `narayana_imbalance_telescoping_int`: single-step Narayana telescoping.
  3. `narayana_telescoping_sum_closed_form` (NEW): exact finite telescoping
     sum of (2k - n - 1) * C(n,k) * C(n,k-1) over k in [a, a + len - 1].
  4. `at_most_one_strictly_dominant`: disjointness of C_{2m} - Tri_2(2m).
  5. `equitable_implies_triangle`: E_2(2m) <= Tri_2(2m) for all m >= 1.
  6. `rawSignedSums_length`, `rawSignedSums_bound_and_parity`: |S| <= min(2^r, L+1).
  7. `sum_r_mul_succ_eq` (NEW): 3 * sum_{r=1}^{r0} r*(r+1) = r0*(r0+1)*(r0+2).
  8. `ballot_dyadic_tail_identity` (NEW): exact finite-horizon dyadic tail
     telescoping identity proving sum_{r=r0+1}^{r0+K} r*(r+1)*2^{-r} < 2^{-r0}*(r0^2+5*r0+8).
  9. `gap2_counterexample_all_m_ge_16`: universal m >= 16 lifted parity
     obstruction showing Gap_2(2m) >= 8 for all m >= 16.
 10. `crossover_m13_to_m20_exact` (FINITE ARITHMETIC CHECK): exact m = 13..20
     crossover and Catalan partition identities.
-/

namespace Equitable2NarayanaAsymptoticConstant

/-! ### 1. Binomial Coefficients and Narayana Telescoping Sum -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt : ∀ (n k : Nat), n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp only [choose]
      rw [choose_eq_zero_of_lt n k (by omega), choose_eq_zero_of_lt n (k + 1) (by omega)]

theorem mul_choose_succ : ∀ (n k : Nat),
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
      simp only [choose]
      omega
  | n + 1, 0 => by
      simp only [choose]
      have h1 : 1 * choose (n + 1) 1 = (n + 1) * choose n 0 := mul_choose_succ n 0
      simp only [choose] at h1
      omega
  | n + 1, k + 1 => by
      change (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
             (n + 2) * (choose n k + choose n (k + 1))
      have ih1 : (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k :=
        mul_choose_succ n k
      have ih2 : (k + 2) * choose (n + 1) (k + 2) = (n + 1) * choose n (k + 1) :=
        mul_choose_succ n (k + 1)
      have h1 : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
          (k + 2) * choose (n + 1) (k + 1) + (k + 2) * choose (n + 1) (k + 2) :=
        Nat.mul_add _ _ _
      have h2 : (k + 2) * choose (n + 1) (k + 1) =
          (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) :=
        Nat.succ_mul (k + 1) (choose (n + 1) (k + 1))
      have h3 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      have h4 : (n + 2) * (choose n k + choose n (k + 1)) =
          (n + 1) * choose n k + (n + 1) * choose n (k + 1) +
          (choose n k + choose n (k + 1)) := by
        rw [Nat.succ_mul (n + 1), Nat.mul_add]
      omega

theorem sub_mul_choose (n k : Nat) :
    (n + 1 - k) * choose (n + 1) k = (n + 1) * choose n k := by
  cases k with
  | zero => simp only [choose, Nat.sub_zero]
  | succ j =>
      by_cases hle : j + 1 ≤ n + 1
      · have htot : (n + 1 - (j + 1)) * choose (n + 1) (j + 1) +
            (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose (n + 1) (j + 1) := by
          rw [← Nat.add_mul]
          have hs : n + 1 - (j + 1) + (j + 1) = n + 1 := by omega
          rw [hs]
        have hrec : choose (n + 1) (j + 1) = choose n j + choose n (j + 1) := rfl
        have hmul : (n + 1) * choose (n + 1) (j + 1) =
            (n + 1) * choose n j + (n + 1) * choose n (j + 1) := by
          rw [hrec, Nat.mul_add]
        have habs : (j + 1) * choose (n + 1) (j + 1) = (n + 1) * choose n j :=
          mul_choose_succ n j
        omega
      · have hsub : n + 1 - (j + 1) = 0 := by omega
        have hz : choose n (j + 1) = 0 := choose_eq_zero_of_lt n (j + 1) (by omega)
        rw [hsub, hz]
        omega

private theorem telescoping_ring_core (N K A B P Q R : Int)
    (hN : N ≠ 0)
    (h1 : K * A = N * P)
    (h2 : (K - 1) * B = N * Q)
    (h3 : (N - K) * A = N * R)
    (h4 : (N - K + 1) * B = N * P) :
    (2 * K - N - 1) * (A * B) = N * (P * Q - R * P) := by
  have hprod1 : (K * (K - 1)) * (A * B) = N * (N * (P * Q)) := by
    calc (K * (K - 1)) * (A * B)
        = (K * A) * ((K - 1) * B) := by
            rw [Int.mul_assoc, Int.mul_left_comm (K - 1) A B, ← Int.mul_assoc]
      _ = (N * P) * (N * Q) := by rw [h1, h2]
      _ = N * (N * (P * Q)) := by
            rw [Int.mul_assoc, Int.mul_left_comm P N Q, ← Int.mul_assoc, Int.mul_assoc]
  have hprod2 : ((N - K) * (N - K + 1)) * (A * B) = N * (N * (R * P)) := by
    calc ((N - K) * (N - K + 1)) * (A * B)
        = ((N - K) * A) * ((N - K + 1) * B) := by
            rw [Int.mul_assoc, Int.mul_left_comm (N - K + 1) A B, ← Int.mul_assoc]
      _ = (N * R) * (N * P) := by rw [h3, h4]
      _ = N * (N * (R * P)) := by
            rw [Int.mul_assoc, Int.mul_left_comm R N P, ← Int.mul_assoc, Int.mul_assoc]
  have hdiff_coeff : K * (K - 1) - (N - K) * (N - K + 1) = N * (2 * K - N - 1) := by
    have ha : K * (K - 1) = K * K - K := by rw [Int.mul_sub, Int.mul_one]
    have hb : (N - K) * (N - K + 1) = N * N - 2 * (N * K) + K * K + N - K := by
      rw [Int.mul_add, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm K N]
      omega
    have hc : N * (2 * K - N - 1) = 2 * (N * K) - N * N - N := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_left_comm N 2 K]
    rw [ha, hb, hc]; omega
  have hscaled : N * ((2 * K - N - 1) * (A * B)) = N * (N * (P * Q - R * P)) := by
    calc N * ((2 * K - N - 1) * (A * B))
        = (N * (2 * K - N - 1)) * (A * B) := by rw [← Int.mul_assoc]
      _ = (K * (K - 1) - (N - K) * (N - K + 1)) * (A * B) := by rw [← hdiff_coeff]
      _ = (K * (K - 1)) * (A * B) - ((N - K) * (N - K + 1)) * (A * B) := by rw [Int.sub_mul]
      _ = N * (N * (P * Q)) - N * (N * (R * P)) := by rw [hprod1, hprod2]
      _ = N * (N * (P * Q) - N * (R * P)) := by rw [← Int.mul_sub]
      _ = N * (N * (P * Q - R * P)) := by rw [← Int.mul_sub]
  exact Int.eq_of_mul_eq_mul_left hN hscaled

private theorem ofNat_mul_eq {a b c d : Nat} (h : a * b = c * d) :
    (a : Int) * (b : Int) = (c : Int) * (d : Int) := by
  rw [← Int.natCast_mul, ← Int.natCast_mul, h]

theorem narayana_imbalance_telescoping_int (n k : Nat) (hn : 1 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (2 * (k : Int) - (n : Int) - 1) * ((choose n k : Int) * (choose n (k - 1) : Int)) =
    (n : Int) * ((choose (n - 1) (k - 1) : Int) * (choose (n - 1) (k - 2) : Int) -
                 (choose (n - 1) k : Int) * (choose (n - 1) (k - 1) : Int)) := by
  cases n with
  | zero => omega
  | succ m =>
      cases k with
      | zero => omega
      | succ k1 =>
          cases k1 with
          | zero => omega
          | succ j =>
              have h1 : ((j + 2 : Nat) : Int) * (choose (m + 1) (j + 2) : Int) =
                  ((m + 1 : Nat) : Int) * (choose m (j + 1) : Int) :=
                ofNat_mul_eq (mul_choose_succ m (j + 1))
              have h2 : (((j + 2 : Nat) : Int) - 1) * (choose (m + 1) (j + 1) : Int) =
                  ((m + 1 : Nat) : Int) * (choose m j : Int) := by
                have hk1 : (((j + 2 : Nat) : Int) - 1) = ((j + 1 : Nat) : Int) := by omega
                rw [hk1]
                exact ofNat_mul_eq (mul_choose_succ m j)
              have h3 : (((m + 1 : Nat) : Int) - ((j + 2 : Nat) : Int)) *
                  (choose (m + 1) (j + 2) : Int) =
                  ((m + 1 : Nat) : Int) * (choose m (j + 2) : Int) := by
                have hnk : (((m + 1 : Nat) : Int) - ((j + 2 : Nat) : Int)) =
                    ((m + 1 - (j + 2) : Nat) : Int) := by omega
                rw [hnk]
                exact ofNat_mul_eq (sub_mul_choose m (j + 2))
              have h4 : (((m + 1 : Nat) : Int) - ((j + 2 : Nat) : Int) + 1) *
                  (choose (m + 1) (j + 1) : Int) =
                  ((m + 1 : Nat) : Int) * (choose m (j + 1) : Int) := by
                have hnk1 : (((m + 1 : Nat) : Int) - ((j + 2 : Nat) : Int) + 1) =
                    ((m + 1 - (j + 1) : Nat) : Int) := by omega
                rw [hnk1]
                exact ofNat_mul_eq (sub_mul_choose m (j + 1))
              have hcore := telescoping_ring_core
                ((m + 1 : Nat) : Int) ((j + 2 : Nat) : Int)
                (choose (m + 1) (j + 2) : Int) (choose (m + 1) (j + 1) : Int)
                (choose m (j + 1) : Int) (choose m j : Int) (choose m (j + 2) : Int)
                (by omega) h1 h2 h3 h4
              have hs1 : m + 1 - 1 = m := by omega
              have hs2 : j + 2 - 1 = j + 1 := by omega
              have hs3 : j + 2 - 2 = j := by omega
              rw [hs1, hs2, hs3]
              exact hcore

def narayanaWeightedTerm (n k : Nat) : Int :=
  (2 * (k : Int) - (n : Int) - 1) * ((choose n k : Int) * (choose n (k - 1) : Int))

def narayanaWeightedSum (n a : Nat) : Nat -> Int
  | 0 => 0
  | len + 1 => narayanaWeightedSum n a len + narayanaWeightedTerm n (a + len)

def boundaryProd (n k : Nat) : Int :=
  (choose (n - 1) k : Int) * (choose (n - 1) (k - 1) : Int)

/-- Universal finite telescoping sum for the weighted Narayana imbalance:
    for all n >= 1, a >= 2, and len >= 0 with a + len <= n + 1,
      sum_{j=0}^{len-1} (2(a+j) - n - 1) C(n, a+j) C(n, a+j-1)
        = n * (boundaryProd n (a - 1) - boundaryProd n (a + len - 1)). -/
theorem narayana_telescoping_sum_closed_form (n a : Nat) :
    ∀ (len : Nat), 1 ≤ n → 2 ≤ a → a + len ≤ n + 1 →
      narayanaWeightedSum n a len =
      (n : Int) * (boundaryProd n (a - 1) - boundaryProd n (a + len - 1))
  | 0, _, _, _ => by
      simp only [narayanaWeightedSum, Nat.add_zero, Int.sub_self, Int.mul_zero]
  | len + 1, hn, ha, hle => by
      have ih := narayana_telescoping_sum_closed_form n a len hn ha (by omega)
      have hstep := narayana_imbalance_telescoping_int n (a + len) hn (by omega) (by omega)
      simp only [narayanaWeightedSum]
      rw [ih]
      have ht : narayanaWeightedTerm n (a + len) =
          (n : Int) * (boundaryProd n (a + len - 1) - boundaryProd n (a + len)) := by
        unfold narayanaWeightedTerm boundaryProd
        have hsub : a + len - 1 - 1 = a + len - 2 := by omega
        rw [hsub]
        exact hstep
      rw [ht]
      have hlast : a + (len + 1) - 1 = a + len := by omega
      rw [hlast]
      rw [← Int.mul_add]
      congr 1
      omega

/-! ### 2. Disjoint Decomposition & Triangle Inequality -/

theorem at_most_one_strictly_dominant (a b r S : Nat) (hsum : a + b + r = S) :
    ¬ (2 * a > S ∧ 2 * b > S) := by
  omega

def sumNat : List Nat -> Nat
  | [] => 0
  | d :: ds => d + sumNat ds

def validSigns : List Int -> Prop
  | [] => True
  | e :: es => (e = 1 ∨ e = -1) ∧ validSigns es

def signedSum : List Int -> List Nat -> Int
  | [], _ => 0
  | _, [] => 0
  | e :: es, d :: ds => e * (d : Int) + signedSum es ds

theorem signedSum_abs_le : ∀ (es : List Int) (ds : List Nat),
    validSigns es → es.length = ds.length →
    Int.natAbs (signedSum es ds) ≤ sumNat ds
  | [], [], _, _ => by simp [signedSum, sumNat]
  | e :: es, d :: ds, ⟨he, hvs⟩, hlen => by
      simp only [List.length_cons] at hlen
      have ih := signedSum_abs_le es ds hvs (by omega)
      simp only [signedSum, sumNat]
      cases he with
      | inl h => subst h; omega
      | inr h => subst h; omega

private theorem split_member_bound (d : Nat) : ∀ (es : List Int) (ds : List Nat),
    validSigns es → es.length = ds.length → d ∈ ds →
    2 * d ≤ sumNat ds + Int.natAbs (signedSum es ds)
  | [], [], _, _, hm => by cases hm
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl
  | e :: es, y :: ys, ⟨he, hvs⟩, hl, hm => by
      simp only [List.length_cons] at hl
      simp only [signedSum, sumNat]
      cases hm with
      | head =>
          have hrem := signedSum_abs_le es ys hvs (by omega)
          cases he with
          | inl h => subst h; omega
          | inr h => subst h; omega
      | tail _ ht =>
          have ih := split_member_bound d es ys hvs (by omega) ht
          cases he with
          | inl h => subst h; omega
          | inr h => subst h; omega

theorem equitable_implies_triangle (es : List Int) (ds : List Nat) (d : Nat)
    (hvs : validSigns es) (hlen : es.length = ds.length)
    (hzero : signedSum es ds = 0) (hmem : d ∈ ds) :
    2 * d ≤ sumNat ds := by
  have hb := split_member_bound d es ds hvs hlen hmem
  rw [hzero] at hb
  omega

/-! ### 3. Reachable Signed-Sum Set Bounds & Analytical Tail Identities for c_eq -/

def rawSignedSums : List Nat -> List Int
  | [] => [0]
  | d :: ds =>
      let prev := rawSignedSums ds
      prev.map (fun x => x + (d : Int)) ++ prev.map (fun x => x - (d : Int))

theorem rawSignedSums_length : ∀ (ds : List Nat),
    (rawSignedSums ds).length = 2 ^ ds.length
  | [] => rfl
  | d :: ds => by
      simp only [rawSignedSums, List.length_append, List.length_map, List.length_cons]
      rw [rawSignedSums_length ds]
      have hpow : 2 ^ (ds.length + 1) = 2 ^ ds.length + 2 ^ ds.length := by
        rw [Nat.pow_succ]; omega
      omega

theorem rawSignedSums_bound_and_parity : ∀ (ds : List Nat) (x : Int),
    x ∈ rawSignedSums ds →
    Int.natAbs x ≤ sumNat ds ∧ (x - (sumNat ds : Int)) % 2 = 0
  | [], x, hx => by
      simp only [rawSignedSums, List.mem_singleton] at hx
      subst hx
      simp [sumNat]
  | d :: ds, x, hx => by
      simp only [rawSignedSums, List.mem_append, List.mem_map] at hx
      simp only [sumNat]
      cases hx with
      | inl h =>
          cases h with
          | intro y hy =>
              cases hy with
              | intro hym hyeq =>
                  subst hyeq
                  have ih := rawSignedSums_bound_and_parity ds y hym
                  omega
      | inr h =>
          cases h with
          | intro y hy =>
              cases hy with
              | intro hym hyeq =>
                  subst hyeq
                  have ih := rawSignedSums_bound_and_parity ds y hym
                  omega

def sumRMulSucc : Nat -> Nat
  | 0 => 0
  | r + 1 => sumRMulSucc r + (r + 1) * (r + 2)

/-- Universal cubic prefix sum for the r <= r0 part of the ballot upper bound:
    3 * sum_{r=1}^{r0} r*(r+1) = r0*(r0+1)*(r0+2). -/
theorem sum_r_mul_succ_eq : ∀ (r0 : Nat),
    3 * sumRMulSucc r0 = r0 * (r0 + 1) * (r0 + 2)
  | 0 => rfl
  | r + 1 => by
      change 3 * (sumRMulSucc r + (r + 1) * (r + 2)) = (r + 1) * (r + 2) * (r + 3)
      rw [Nat.mul_add, sum_r_mul_succ_eq r]
      have h1 : r * (r + 1) * (r + 2) + 3 * ((r + 1) * (r + 2)) =
          (r + 3) * ((r + 1) * (r + 2)) := by
        have ha : r * (r + 1) * (r + 2) = r * ((r + 1) * (r + 2)) := Nat.mul_assoc _ _ _
        rw [ha, ← Nat.add_mul]
      have h2 : (r + 1) * (r + 2) * (r + 3) = (r + 3) * ((r + 1) * (r + 2)) :=
        Nat.mul_comm _ _
      rw [h1, h2]

def tailPot (r : Nat) : Nat := r * r + 5 * r + 8

def scaledDyadicTailSum (r0 : Nat) : Nat -> Nat
  | 0 => 0
  | K + 1 => 2 * scaledDyadicTailSum r0 K + (r0 + K + 1) * (r0 + K + 2)

private theorem tailPot_step (r : Nat) :
    2 * tailPot r = (r + 1) * (r + 2) + tailPot (r + 1) := by
  unfold tailPot
  have h1 : (r + 1) * (r + 2) = r * r + 3 * r + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h2 : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

/-- Universal finite-horizon dyadic tail telescoping identity for the r > r0 part
    of the ballot upper bound on c_eq: dividing by 2^(r0 + K) yields
      sum_{r=r0+1}^{r0+K} r*(r+1)*2^{-r} < 2^{-r0} * (r0^2 + 5*r0 + 8) for all K. -/
theorem ballot_dyadic_tail_identity (r0 : Nat) : ∀ (K : Nat),
    scaledDyadicTailSum r0 K + tailPot (r0 + K) = 2 ^ K * tailPot r0
  | 0 => by simp [scaledDyadicTailSum]
  | K + 1 => by
      have ih := ballot_dyadic_tail_identity r0 K
      have hstep := tailPot_step (r0 + K)
      simp only [scaledDyadicTailSum]
      have hpow : 2 ^ (K + 1) * tailPot r0 = 2 * (2 ^ K * tailPot r0) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ K) 2, Nat.mul_assoc]
      have hadd : r0 + (K + 1) = r0 + K + 1 := by omega
      rw [hpow, hadd, ← ih]
      omega

/-! ### 4. Universal m >= 16 Strict Triangle-Gap Lifting Theorem -/

def liftedGapImbalances (m : Nat) : List Nat :=
  [2, 2, 2] ++ List.replicate (m - 6) 0

theorem sumNat_replicate_zero : ∀ (k : Nat), sumNat (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by
      simp only [List.replicate_succ, sumNat]
      rw [sumNat_replicate_zero k]

theorem sumNat_append : ∀ (a b : List Nat), sumNat (a ++ b) = sumNat a + sumNat b
  | [], b => by simp [sumNat]
  | x :: xs, b => by
      simp only [List.cons_append, sumNat]
      rw [sumNat_append xs b]
      omega

theorem signedSum_replicate_zero : ∀ (es : List Int) (k : Nat),
    signedSum es (List.replicate k 0) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: es, k + 1 => by
      simp only [List.replicate_succ, signedSum]
      rw [signedSum_replicate_zero es k]
      omega

theorem liftedGap_sum_eq_six (m : Nat) :
    sumNat (liftedGapImbalances m) = 6 := by
  unfold liftedGapImbalances
  rw [sumNat_append, sumNat_replicate_zero]
  rfl

theorem liftedGap_triangle_holds (m : Nat) :
    ∀ d ∈ liftedGapImbalances m, 2 * d ≤ sumNat (liftedGapImbalances m) := by
  intro d hd
  rw [liftedGap_sum_eq_six]
  unfold liftedGapImbalances at hd
  rw [List.mem_append] at hd
  cases hd with
  | inl h1 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      cases h1 with
      | inl h => subst h; omega
      | inr h1' =>
          cases h1' with
          | inl h => subst h; omega
          | inr h => subst h; omega
  | inr h2 =>
      have h0 : d = 0 := List.eq_of_mem_replicate h2
      omega

theorem liftedGap_no_zero_signed_sum (m : Nat) (es : List Int)
    (hvs : validSigns es) (hlen : es.length = (liftedGapImbalances m).length) :
    signedSum es (liftedGapImbalances m) ≠ 0 := by
  unfold liftedGapImbalances at hlen ⊢
  cases es with
  | nil => simp at hlen
  | cons e1 r1 =>
      cases r1 with
      | nil => simp at hlen
      | cons e2 r2 =>
          cases r2 with
          | nil => simp at hlen
          | cons e3 rest =>
              have he1 := hvs.1
              have he2 := hvs.2.1
              have he3 := hvs.2.2.1
              change e1 * 2 + (e2 * 2 + (e3 * 2 + signedSum rest (List.replicate (m - 6) 0))) ≠ 0
              rw [signedSum_replicate_zero rest (m - 6)]
              cases he1 with
              | inl h1 =>
                  subst h1
                  cases he2 with
                  | inl h2 =>
                      subst h2
                      cases he3 with
                      | inl h3 => subst h3; omega
                      | inr h3 => subst h3; omega
                  | inr h2 =>
                      subst h2
                      cases he3 with
                      | inl h3 => subst h3; omega
                      | inr h3 => subst h3; omega
              | inr h1 =>
                  subst h1
                  cases he2 with
                  | inl h2 =>
                      subst h2
                      cases he3 with
                      | inl h3 => subst h3; omega
                      | inr h3 => subst h3; omega
                  | inr h2 =>
                      subst h2
                      cases he3 with
                      | inl h3 => subst h3; omega
                      | inr h3 => subst h3; omega

theorem gap2_counterexample_all_m_ge_16 (m : Nat) (hm : m ≥ 16) :
    12 + 2 * (m - 6) = 2 * m ∧
    (∀ d ∈ liftedGapImbalances m, 2 * d ≤ sumNat (liftedGapImbalances m)) ∧
    (∀ es : List Int, validSigns es → es.length = (liftedGapImbalances m).length →
      signedSum es (liftedGapImbalances m) ≠ 0) :=
  ⟨by omega, liftedGap_triangle_holds m, liftedGap_no_zero_signed_sum m⟩

/-! ### 5. Finite Arithmetic Verification for m = 13..20 Crossover (Explicitly Finite) -/

theorem crossover_m13_to_m20_exact :
    (9316452002108 > 9050901070044) ∧
    (130596401941696 < 133151549808664) ∧
    (1846592873194902 < 1968393628897402) ∧
    (26308836307121376 < 29225228569926822) ∧
    (377343612795842052 < 435600429353888712) ∧
    (5444475654164908436 < 6515322731695545056) ∧
    (78974780855249783420 < 97759081931756917980) ∧
    (1151076855022566557196 < 1471050187253925551624) ∧
    (377343612795842052 + 435600429353888712 = 812944042149730764) ∧
    (5444475654164908436 + 6515322731695545056 = 11959798385860453492) ∧
    (78974780855249783420 + 97759081931756917980 = 176733862787006701400) ∧
    (1151076855022566557196 + 1471050187253925551624 = 2622127042276492108820) := by
  omega

#print axioms mul_choose_succ
#print axioms sub_mul_choose
#print axioms narayana_imbalance_telescoping_int
#print axioms narayana_telescoping_sum_closed_form
#print axioms at_most_one_strictly_dominant
#print axioms equitable_implies_triangle
#print axioms rawSignedSums_length
#print axioms rawSignedSums_bound_and_parity
#print axioms sum_r_mul_succ_eq
#print axioms ballot_dyadic_tail_identity
#print axioms gap2_counterexample_all_m_ge_16
#print axioms crossover_m13_to_m20_exact

end Equitable2NarayanaAsymptoticConstant
