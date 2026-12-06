/-!
# Erdos719C3Kn3PlateauIdentity

## What this file proves (universal Lean 4 theorems, zero sorry, zero decide)
1. `partition_pieces_eq`: Any partition of `E` 3-edges into `k` copies of `K_4^3` (4 edges each)
   and `m` copies of `K_3^3` (1 edge each) has total piece count `k + m = E - 3 * k`.
2. `partition_min_iff_packing_max`: Minimizing total pieces `k + m` across valid partitions of
   `E` edges is universally equivalent to maximizing the `K_4^3`-packing size `k`.
3. `pascal_c3_c2_mul6`: Universal Pascal identity `(m-1)*(m-2)*(m-3) + 3*((m-1)*(m-2)) = m*(m-1)*(m-2)`
   for all `m >= 1` (i.e. `C(m-1, 3) + C(m-1, 2) = C(m, 3)` scaled by 6).
4. `hanani_twin_plateau_identity`: Whenever `E_prev + 3 * d = E_m` (Pascal's identity with
   `3 * d = C(m-1, 2)`), `4 * A_m = E_m` (exact SQS(m) covering all 3-edges), and
   `A_prev + d = A_m` (vertex-deleted derived packing on `m - 1` vertices),
   we have `E_prev - 3 * A_prev = E_m - 3 * A_m` and both equal `A_m`.

## What this file does NOT prove
- It does not formalize Hanani's (1960) existence theorem for SQS(m) when m ≡ 2, 4 (mod 6).
- It does not prove the general Erdos Problem #719 conjecture for arbitrary 3-uniform hypergraphs.
-/

namespace Erdos719C3Kn3

theorem partition_pieces_eq (E k m : Nat) (h : 4 * k + m = E) : k + m = E - 3 * k := by
  omega

theorem partition_min_iff_packing_max (E k1 m1 k2 m2 : Nat)
    (h1 : 4 * k1 + m1 = E) (h2 : 4 * k2 + m2 = E) :
    k1 + m1 ≤ k2 + m2 ↔ k2 ≤ k1 := by
  omega

theorem pascal_c3_c2_mul6 (m : Nat) (hm : 1 ≤ m) :
    (m - 1) * (m - 2) * (m - 3) + 3 * ((m - 1) * (m - 2)) = m * (m - 1) * (m - 2) := by
  cases m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp
      | succ r =>
        have h1 : r + 1 + 1 + 1 - 1 = r + 2 := by omega
        have h2 : r + 1 + 1 + 1 - 2 = r + 1 := by omega
        have h3 : r + 1 + 1 + 1 - 3 = r := by omega
        have h4 : r + 1 + 1 + 1 = r + 3 := by omega
        rw [h1, h2, h3, h4]
        calc
          (r + 2) * (r + 1) * r + 3 * ((r + 2) * (r + 1))
              = r * ((r + 2) * (r + 1)) + 3 * ((r + 2) * (r + 1)) := by
                rw [Nat.mul_comm ((r + 2) * (r + 1)) r]
          _ = (r + 3) * ((r + 2) * (r + 1)) := by
                rw [← Nat.add_mul]
          _ = (r + 3) * (r + 2) * (r + 1) := by
                rw [Nat.mul_assoc]

theorem hanani_twin_plateau_identity (E_prev E_m d A_prev A_m : Nat)
    (h_pascal : E_prev + 3 * d = E_m)
    (h_sqs : 4 * A_m = E_m)
    (h_derived : A_prev + d = A_m) :
    E_prev - 3 * A_prev = E_m - 3 * A_m ∧ E_m - 3 * A_m = A_m := by
  constructor <;> omega

#print axioms partition_pieces_eq
#print axioms partition_min_iff_packing_max
#print axioms pascal_c3_c2_mul6
#print axioms hanani_twin_plateau_identity

end Erdos719C3Kn3
