/-!
# Hard-Core Blockade Density Paradox on Trees (KONU-10 / IS-KESIF-01)

## What this file proves
1. `paradox_iff_cond_mean_lt`: Exact integer equivalence between single-chord
   mean independent-set increase `(Z' - Zuv') / (Z - Zuv) > Z' / Z` and
   sub-average conditioned mean `Zuv' * Z < Z' * Zuv` (for `0 < Zuv < Z`).
2. `broom_paradox_all_ge_4`: For every `k >= 4` (order `n = k + 2 >= 6`),
   the subdivided-arm star `B_k` with hub-to-far-leaf blockade chord `{u, v}`
   satisfies `2 * (3 * 2^(k-1) + 2) < (3*k + 1) * 2^(k-2) + 3`, establishing
   infinite existence of the Hard-Core Blockade Density Paradox for all `n >= 6`.
3. `broom_no_paradox_k2` and `broom_no_paradox_k3`: Sharpness at `k = 2, 3` (`n = 4, 5`).
4. `star_no_paradox_all_ge_2`: For every `m = j + 2 >= 2`, adding any leaf-leaf
   chord to the star `K_{1,m}` strictly decreases the mean independent-set size.
5. `onset_n6_witness`: Exact onset witness at `n = 6` (`53 * 26 > 55 * 25`).

## What this file does NOT prove
- Does NOT formalize the graph-isomorphism tree enumerator or the full `n = 3..15`
  unlabeled-tree census (verified independently in Python with 733 brute-force
  cross-checks and OEIS A000055 count verification).
- Does NOT formally link the closed-form `Z(B_k), Z'(B_k)` and `Z(K_{1,m}), Z'(K_{1,m})`
  expressions to an abstract `SimpleGraph` definition in Mathlib.
-/

theorem paradox_iff_cond_mean_lt (Z Zp Zuv Zpuv : Nat)
    (hZ : Zuv < Z) (hZp : Zpuv <= Zp) :
    (Zp - Zpuv) * Z > Zp * (Z - Zuv) <-> Zpuv * Z < Zp * Zuv := by
  have h1 : (Zp - Zpuv) * Z + Zpuv * Z = Zp * Z := by
    rw [<- Nat.add_mul, Nat.sub_add_cancel hZp]
  have h2 : Zp * (Z - Zuv) + Zp * Zuv = Zp * Z := by
    rw [<- Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hZ)]
  omega

theorem broom_paradox_all_ge_4 (j : Nat) :
    let k := j + 4
    2 * (3 * 2 ^ (k - 1) + 2) < (3 * k + 1) * 2 ^ (k - 2) + 3 := by
  intro k
  have hk1 : k - 1 = j + 3 := by omega
  have hk2 : k - 2 = j + 2 := by omega
  rw [hk1, hk2]
  have hpow : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have hpos : 4 <= 2 ^ (j + 2) := by
    have h1 : 2 ^ (j + 2) = 4 * 2 ^ j := by
      rw [Nat.pow_add]
      omega
    have h2 : 1 <= 2 ^ j := Nat.one_le_two_pow
    omega
  have hlhs : 2 * (3 * (2 * 2 ^ (j + 2)) + 2) = 12 * 2 ^ (j + 2) + 4 := by omega
  have hrhs : (3 * (j + 4) + 1) * 2 ^ (j + 2) + 3 = (3 * j + 13) * 2 ^ (j + 2) + 3 := by
    have : 3 * (j + 4) + 1 = 3 * j + 13 := by omega
    rw [this]
  rw [hlhs, hrhs]
  have hstep : 13 * 2 ^ (j + 2) <= (3 * j + 13) * 2 ^ (j + 2) := by
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem broom_no_paradox_k2 :
    2 * (3 * 2 ^ 1 + 2) > (3 * 2 + 1) * 2 ^ 0 + 3 := by
  omega

theorem broom_no_paradox_k3 :
    2 * (3 * 2 ^ 2 + 2) > (3 * 3 + 1) * 2 ^ 1 + 3 := by
  omega

theorem star_no_paradox_all_ge_2 (j : Nat) :
    (j + 4) * 2 ^ j * (4 * 2 ^ j + 1) > 2 * ((j + 2) * 2 * 2 ^ j + 1) * 2 ^ j := by
  have hpos : 1 <= 2 ^ j := Nat.one_le_two_pow
  have h2pos : 1 <= 2 ^ j * 2 ^ j := Nat.mul_le_mul hpos hpos
  have hlhs : (j + 4) * 2 ^ j * (4 * 2 ^ j + 1) =
      (4 * j + 16) * (2 ^ j * 2 ^ j) + (j + 4) * 2 ^ j := by
    rw [Nat.mul_add, Nat.mul_one]
    have hA : (j + 4) * 2 ^ j * (4 * 2 ^ j) = ((j + 4) * 4) * (2 ^ j * 2 ^ j) := by ac_rfl
    have hA2 : (j + 4) * 4 = 4 * j + 16 := by omega
    rw [hA, hA2]
  have hrhs : 2 * ((j + 2) * 2 * 2 ^ j + 1) * 2 ^ j =
      (4 * j + 8) * (2 ^ j * 2 ^ j) + 2 * 2 ^ j := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have hB : 2 * ((j + 2) * 2 * 2 ^ j) * 2 ^ j = (2 * ((j + 2) * 2)) * (2 ^ j * 2 ^ j) := by ac_rfl
    have hB2 : 2 * ((j + 2) * 2) = 4 * j + 8 := by omega
    rw [hB, hB2]
  rw [hlhs, hrhs]
  have hdiff1 : (4 * j + 8) * (2 ^ j * 2 ^ j) + 8 * (2 ^ j * 2 ^ j) =
      (4 * j + 16) * (2 ^ j * 2 ^ j) := by
    rw [<- Nat.add_mul]
  have hdiff2 : 2 * 2 ^ j <= (j + 4) * 2 ^ j := Nat.mul_le_mul_right _ (by omega)
  omega

theorem onset_n6_witness : (55 - 2) * 26 > 55 * (26 - 1) := by
  omega

#print axioms paradox_iff_cond_mean_lt
#print axioms broom_paradox_all_ge_4
#print axioms broom_no_paradox_k2
#print axioms broom_no_paradox_k3
#print axioms star_no_paradox_all_ge_2
#print axioms onset_n6_witness
