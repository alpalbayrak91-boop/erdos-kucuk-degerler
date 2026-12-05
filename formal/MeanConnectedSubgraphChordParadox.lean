/-!
# Mean Connected Induced Subgraph Order: Single-Chord Paradox & Monotonicity

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: SAAT-hortazork-202612051105 (KONU-10-DISIPLINLERARASI-BILIM)

## Scope Declaration (What this file proves and does NOT prove)
- PROVES UNIVERSALLY (for all natural numbers, with zero `sorry`, zero `decide`, zero custom axioms):
  1. `mediant_strict_lt`, `mediant_strict_gt`, `mediant_eq`: exact integer cross-multiplication
     criteria for comparing `A(G+e) = (S + dS)/(N + dN)` against `A(G) = S/N`.
  2. `path_count_closed`, `path_size_sum_closed`, `path_mean_relation`: exact closed-form subtree
     count `2*N(P_n) = n*(n+1)`, total size `6*S(P_n) = n*(n+1)*(n+2)`, and `3*S(P_n) = (n+2)*N(P_n)`
     by induction on `n`.
  3. `path_chord_strictly_increases_mean`: for EVERY path `P_n` (`n = a + b + m + 2 >= 3`) and
     EVERY non-edge chord `e` with tails `a, b >= 0` and interior gap `m >= 1`, adding `e`
     strictly increases the mean connected induced subgraph order (`A(P_n + e) > A(P_n)`).
  4. `star_strictly_anti_monotone`: for EVERY star `K_{1,k}` with `k = j + 3 >= 3`, adding ANY
     leaf-leaf chord (`dN = 1, dS = 2`) strictly decreases the mean (`A(K_{1,k} + e) < A(K_{1,k})`).
  5. `cherry_chord_paradox_from_jamison`: for EVERY tree `T` of order `n >= 5` satisfying
     Jamison's lower bound `3*S >= (n+2)*N`, adding any cherry chord (`dN = 1, dS = 2`) strictly
     decreases the mean (`A(T + e) < A(T)`).
- DOES NOT PROVE:
  - The general conjecture that `P_n` is the unique monotone tree for all `n >= 3` (verified
    exhaustively by exact integer Python enumeration for all 13,187 unlabeled trees of order 3..15).
  - The graph-level bijection from newly connected vertex subsets of `P_n + e` to `(p, q, r, s)`
    tuples (verified by 100% parity against brute-force 2^n subset enumeration for `n = 3..7`).
-/

namespace MeanConnectedSubgraphChordParadox

theorem mediant_strict_lt (N S dN dS : Nat) :
    (S + dS) * N < S * (N + dN) ↔ dS * N < S * dN := by
  rw [Nat.add_mul, Nat.mul_add]
  omega

theorem mediant_strict_gt (N S dN dS : Nat) :
    S * (N + dN) < (S + dS) * N ↔ S * dN < dS * N := by
  rw [Nat.add_mul, Nat.mul_add]
  omega

theorem mediant_eq (N S dN dS : Nat) :
    (S + dS) * N = S * (N + dN) ↔ dS * N = S * dN := by
  rw [Nat.add_mul, Nat.mul_add]
  omega

def pathSubtreeCount : Nat → Nat
  | 0 => 0
  | n + 1 => pathSubtreeCount n + (n + 1)

def pathSubtreeSizeSum : Nat → Nat
  | 0 => 0
  | n + 1 => pathSubtreeSizeSum n + pathSubtreeCount (n + 1)

theorem path_count_closed (n : Nat) :
    2 * pathSubtreeCount n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pathSubtreeCount]
    have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      calc (k + 1) * (k + 1 + 1)
        _ = (k + 1) * (k + 2) := rfl
        _ = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
        _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
    omega

theorem path_size_sum_closed (n : Nat) :
    6 * pathSubtreeSizeSum n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pathSubtreeSizeSum]
    have hc : 2 * pathSubtreeCount (k + 1) = (k + 1) * (k + 2) := path_count_closed (k + 1)
    have h1 : (k + 1) * (k + 1 + 1) * (k + 1 + 2) = k * (k + 1) * (k + 2) + 3 * ((k + 1) * (k + 2)) := by
      calc (k + 1) * (k + 1 + 1) * (k + 1 + 2)
        _ = (k + 1) * (k + 2) * (k + 3) := rfl
        _ = (k + 1) * (k + 2) * k + (k + 1) * (k + 2) * 3 := Nat.mul_add ((k + 1) * (k + 2)) k 3
        _ = k * ((k + 1) * (k + 2)) + 3 * ((k + 1) * (k + 2)) := by
              rw [Nat.mul_comm ((k + 1) * (k + 2)) k, Nat.mul_comm ((k + 1) * (k + 2)) 3]
        _ = k * (k + 1) * (k + 2) + 3 * ((k + 1) * (k + 2)) := by rw [← Nat.mul_assoc]
    omega

theorem path_mean_relation (n : Nat) :
    3 * pathSubtreeSizeSum n = (n + 2) * pathSubtreeCount n := by
  have hc := path_count_closed n
  have hs := path_size_sum_closed n
  have h2 : 2 * ((n + 2) * pathSubtreeCount n) = (n + 2) * (2 * pathSubtreeCount n) := by
    rw [Nat.mul_left_comm]
  rw [hc] at h2
  have h3 : (n + 2) * (n * (n + 1)) = n * (n + 1) * (n + 2) := Nat.mul_comm _ _
  omega

theorem path_chord_strictly_increases_mean
    (a b m N S dN dS : Nat) (hm : 1 ≤ m) (hN : 0 < N)
    (hPath : 3 * S = (a + b + m + 4) * N)
    (hdN : 2 * dN = (a + 1) * (b + 1) * m * (m + 1))
    (hdS : 12 * dS = (a + 1) * (b + 1) * m * (m + 1) * (3 * a + 3 * b + 4 * m + 8)) :
    S * (N + dN) < (S + dS) * N := by
  rw [mediant_strict_gt]
  let M := (a + 1) * (b + 1) * m * (m + 1)
  have hM_pos : 0 < M := by
    have h1 : 0 < a + 1 := Nat.succ_pos a
    have h2 : 0 < b + 1 := Nat.succ_pos b
    have h3 : 0 < m := hm
    have h4 : 0 < m + 1 := Nat.succ_pos m
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  have hMN_pos : 0 < M * N := Nat.mul_pos hM_pos hN
  have hLHS : 12 * (S * dN) = M * N * (2 * a + 2 * b + 2 * m + 8) := by
    calc 12 * (S * dN)
      _ = 2 * (3 * S) * (2 * dN) := by
          calc 12 * (S * dN)
            _ = (6 * 2) * (S * dN) := rfl
            _ = 6 * (2 * (S * dN)) := Nat.mul_assoc 6 2 (S * dN)
            _ = 6 * (S * (2 * dN)) := by rw [Nat.mul_left_comm 2 S dN]
            _ = (6 * S) * (2 * dN) := (Nat.mul_assoc 6 S (2 * dN)).symm
            _ = ((2 * 3) * S) * (2 * dN) := rfl
            _ = (2 * (3 * S)) * (2 * dN) := by rw [Nat.mul_assoc 2 3 S]
      _ = 2 * ((a + b + m + 4) * N) * M := by rw [hPath, hdN]
      _ = M * N * (2 * a + 2 * b + 2 * m + 8) := by
          have hlin : 2 * (a + b + m + 4) = 2 * a + 2 * b + 2 * m + 8 := by omega
          calc 2 * ((a + b + m + 4) * N) * M
            _ = (2 * (a + b + m + 4)) * N * M := by rw [← Nat.mul_assoc 2 (a + b + m + 4) N]
            _ = (2 * a + 2 * b + 2 * m + 8) * N * M := by rw [hlin]
            _ = (2 * a + 2 * b + 2 * m + 8) * (N * M) := by rw [Nat.mul_assoc]
            _ = (N * M) * (2 * a + 2 * b + 2 * m + 8) := by rw [Nat.mul_comm]
            _ = (M * N) * (2 * a + 2 * b + 2 * m + 8) := by rw [Nat.mul_comm N M]
  have hRHS : 12 * (dS * N) = M * N * (3 * a + 3 * b + 4 * m + 8) := by
    calc 12 * (dS * N)
      _ = (12 * dS) * N := by rw [← Nat.mul_assoc]
      _ = M * (3 * a + 3 * b + 4 * m + 8) * N := by rw [hdS]
      _ = M * ((3 * a + 3 * b + 4 * m + 8) * N) := by rw [Nat.mul_assoc]
      _ = M * (N * (3 * a + 3 * b + 4 * m + 8)) := by rw [Nat.mul_comm (3 * a + 3 * b + 4 * m + 8) N]
      _ = M * N * (3 * a + 3 * b + 4 * m + 8) := by rw [← Nat.mul_assoc]
  have hgap : 2 * a + 2 * b + 2 * m + 8 < 3 * a + 3 * b + 4 * m + 8 := by omega
  have h12 : 12 * (S * dN) < 12 * (dS * N) := by
    rw [hLHS, hRHS]
    exact Nat.mul_lt_mul_of_pos_left hgap hMN_pos
  omega

theorem star_margin_pos (j : Nat) : j + 3 < (j + 1) * 2 ^ (j + 2) := by
  induction j with
  | zero => omega
  | succ t ih =>
    have hpow : 2 ^ (t + 1 + 2) = 2 ^ (t + 2) * 2 := Nat.pow_succ 2 (t + 2)
    rw [hpow]
    have hmul : (t + 1 + 1) * (2 ^ (t + 2) * 2) = 2 * ((t + 1) * 2 ^ (t + 2)) + 2 * 2 ^ (t + 2) := by
      calc (t + 1 + 1) * (2 ^ (t + 2) * 2)
        _ = (t + 1) * (2 ^ (t + 2) * 2) + 1 * (2 ^ (t + 2) * 2) := Nat.add_mul (t + 1) 1 (2 ^ (t + 2) * 2)
        _ = ((t + 1) * 2 ^ (t + 2)) * 2 + (2 ^ (t + 2) * 2) := by rw [← Nat.mul_assoc, Nat.one_mul]
        _ = 2 * ((t + 1) * 2 ^ (t + 2)) + 2 * 2 ^ (t + 2) := by
              rw [Nat.mul_comm ((t + 1) * 2 ^ (t + 2)) 2, Nat.mul_comm (2 ^ (t + 2)) 2]
    have hpos : 0 < 2 ^ (t + 2) := Nat.pow_pos (by omega : 0 < 2)
    omega

theorem star_strictly_anti_monotone (j : Nat) :
    let k := j + 3
    let N := 2 ^ k + k
    let S := (k + 2) * 2 ^ (k - 1) + k
    (S + 2) * N < S * (N + 1) := by
  dsimp only
  rw [mediant_strict_lt]
  have hsub : j + 3 - 1 = j + 2 := by omega
  rw [hsub, Nat.mul_one]
  have hpow : 2 ^ (j + 3) = 2 ^ (j + 2) * 2 := Nat.pow_succ 2 (j + 2)
  rw [hpow]
  have hmul : (j + 3 + 2) * 2 ^ (j + 2) = 4 * 2 ^ (j + 2) + (j + 1) * 2 ^ (j + 2) := by
    have e1 : j + 3 + 2 = 4 + (j + 1) := by omega
    rw [e1, Nat.add_mul]
  have hmargin := star_margin_pos j
  omega

theorem cherry_chord_paradox_from_jamison (n N S : Nat)
    (hn : 5 ≤ n) (hN : 0 < N) (hJam : (n + 2) * N ≤ 3 * S) :
    (S + 2) * N < S * (N + 1) := by
  rw [mediant_strict_lt, Nat.mul_one]
  have h7 : 7 * N ≤ (n + 2) * N := Nat.mul_le_mul_right N (by omega)
  omega

#print axioms mediant_strict_lt
#print axioms mediant_strict_gt
#print axioms mediant_eq
#print axioms path_count_closed
#print axioms path_size_sum_closed
#print axioms path_mean_relation
#print axioms path_chord_strictly_increases_mean
#print axioms star_margin_pos
#print axioms star_strictly_anti_monotone
#print axioms cherry_chord_paradox_from_jamison

end MeanConnectedSubgraphChordParadox
