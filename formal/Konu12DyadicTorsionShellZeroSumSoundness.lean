/-
  Module: Formal.Konu12DyadicTorsionShellZeroSumSoundness
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
  Scope Declaration (KANIT KURALI-b):
  1) WHAT THIS FILE PROVES UNIVERSALLY (for arbitrary natural/integer parameters, zero admit):
     - `odd_mul_order2_torsion_mod`: For all d k : Nat,
       ((2 * k + 1) * 2 ^ d) % (2 ^ (d + 1)) = (2 ^ d) % (2 ^ (d + 1)).
       Every odd batch weight acts trivially on the unique order-2 torsion element 2^(r-1) mod 2^r.
     - `even_count_order2_cancels`: For all d m : Nat,
       ((2 * m) * 2 ^ d) % (2 ^ (d + 1)) = 0.
       Any even multiplicity of order-2 torsion offsets cancels identically modulo 2^r.
     - `dyadic_shell_odd_coset_decomp`: For all j q k : Nat,
       (2 ^ j * (2 * q + 1)) * (2 * k + 1) = 2 ^ j + 2 ^ (j + 1) * (q + k + 2 * q * k).
       Every odd weight maps the 2-adic shell of valuation j into the single coset 2^j + 2^(j+1)*N.
     - `two_pow_not_dvd_two_pow_mul_odd` and `odd_min_shell_sum_nonzero_mod`: For all d j w : Nat,
       2 ^ (j + (d + 1)) does NOT divide 2 ^ j * (2 * w + 1), hence
       (2 ^ j * (2 * w + 1)) % (2 ^ (j + (d + 1))) != 0.
       Whenever the minimum 2-adic valuation j < r occurs with odd multiplicity, the torsion sum
       is never congruent to 0 modulo 2^r under any odd weights.
     - `even_min_shell_constructive_witness`: For all d j m h : Nat,
       constructs an explicit odd weight 2*k + 1 such that
       ((2 * m + 1) * 2 ^ j + 2 ^ j * (2 * k + 1) + 2 ^ (j + 1) * h) % (2 ^ (j + (d + 1))) = 0.
       Whenever the minimum 2-adic valuation j < r occurs with even multiplicity >= 2,
       zero sum modulo 2^r is constructively reachable.
     - `rogue_batch_s_cancellation_identity`: For all s0 s1 z0 z1 : Int,
       z0 * (s0 + z1) + z1 * (s1 - z0) = z0 * s0 + z1 * s1.
       Certifies the transcript-unbound rogue-batch forgery identity.
     - `ed25519_weighted_shell_telescope`: For all a b eps : Int,
       4 * (1 + eps) + 2 * (a + eps - 2) + (b + eps - 2 * a) = b + 7 * eps.
       Proves that for a = 3^n, b = 7^n, eps = (-1)^n, the weighted 3-shell collision sum
       cancels all intermediate 3^n and constant shells to leave 7^n + 7*(-1)^n.
  2) WHAT IS FINITE EVALUATION (explicitly separated, not claimed as a universal theorem):
     - `ed25519_a3_closed_first8_eval`: Evaluates the closed-form polynomial
       A_3(n) = (7^n - 3^n - 1 + 3*(-1)^n) / 2 at n = 1..8 via definitional reduction (`rfl`),
       yielding [0, 21, 156, 1161, 8280, 58461, 410676, 2879121].
  3) WHAT THIS FILE DOES NOT PROVE:
     - It does not formalize affine/extended Edwards curve coordinates over GF(2^255 - 19);
       it proves the exact zero-sum laws on the isomorphic cyclic 2-primary torsion group Z / 2^r Z.
-/

set_option autoImplicit false

namespace Konu12DyadicTorsion

theorem two_pow_succ_eq_two_mul (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem odd_mul_order2_torsion_mod (d k : Nat) :
    ((2 * k + 1) * 2 ^ d) % (2 ^ (d + 1)) = (2 ^ d) % (2 ^ (d + 1)) := by
  have hdecomp : (2 * k + 1) * 2 ^ d = 2 ^ d + (2 ^ (d + 1)) * k := by
    calc
      (2 * k + 1) * 2 ^ d = 2 * k * 2 ^ d + 1 * 2 ^ d := Nat.add_mul (2 * k) 1 (2 ^ d)
      _ = 2 * k * 2 ^ d + 2 ^ d := by rw [Nat.one_mul]
      _ = 2 ^ d + 2 * k * 2 ^ d := Nat.add_comm _ _
      _ = 2 ^ d + (2 * 2 ^ d) * k := by
        rw [Nat.mul_assoc 2 k (2 ^ d), Nat.mul_comm k (2 ^ d), Nat.mul_assoc 2 (2 ^ d) k]
      _ = 2 ^ d + (2 ^ (d + 1)) * k := by rw [← two_pow_succ_eq_two_mul d]
  rw [hdecomp, Nat.add_mul_mod_self_left]

theorem even_count_order2_cancels (d m : Nat) :
    ((2 * m) * 2 ^ d) % (2 ^ (d + 1)) = 0 := by
  have h : (2 * m) * 2 ^ d = (2 ^ (d + 1)) * m := by
    calc
      (2 * m) * 2 ^ d = 2 * (m * 2 ^ d) := Nat.mul_assoc 2 m (2 ^ d)
      _ = 2 * (2 ^ d * m) := by rw [Nat.mul_comm m (2 ^ d)]
      _ = (2 * 2 ^ d) * m := (Nat.mul_assoc 2 (2 ^ d) m).symm
      _ = (2 ^ (d + 1)) * m := by rw [← two_pow_succ_eq_two_mul d]
  rw [h, Nat.mul_mod_right]

theorem dyadic_shell_odd_coset_decomp (j q k : Nat) :
    (2 ^ j * (2 * q + 1)) * (2 * k + 1) = 2 ^ j + 2 ^ (j + 1) * (q + k + 2 * q * k) := by
  have hodd : (2 * q + 1) * (2 * k + 1) = 1 + 2 * (q + k + 2 * q * k) := by
    calc
      (2 * q + 1) * (2 * k + 1)
        = (2 * q + 1) * (2 * k) + (2 * q + 1) * 1 := Nat.mul_add (2 * q + 1) (2 * k) 1
      _ = ((2 * q) * (2 * k) + 1 * (2 * k)) + (2 * q + 1) := by
        rw [Nat.add_mul (2 * q) 1 (2 * k), Nat.mul_one]
      _ = (2 * (2 * q * k) + 2 * k) + (2 * q + 1) := by
        have h4 : (2 * q) * (2 * k) = 2 * (2 * q * k) := by
          calc
            (2 * q) * (2 * k) = ((2 * q) * 2) * k := (Nat.mul_assoc (2 * q) 2 k).symm
            _ = (2 * (2 * q)) * k := by rw [Nat.mul_comm (2 * q) 2]
            _ = 2 * (2 * q * k) := Nat.mul_assoc 2 (2 * q) k
        rw [h4, Nat.one_mul]
      _ = 1 + (2 * q + (2 * k + 2 * (2 * q * k))) := by
        rw [Nat.add_comm (2 * (2 * q * k)) (2 * k)]
        rw [Nat.add_comm (2 * k + 2 * (2 * q * k)) (2 * q + 1)]
        rw [Nat.add_comm (2 * q) 1, Nat.add_assoc]
      _ = 1 + 2 * (q + k + 2 * q * k) := by
        rw [← Nat.mul_add 2 k (2 * q * k), ← Nat.mul_add 2 q (k + 2 * q * k), Nat.add_assoc q k (2 * q * k)]
  calc
    (2 ^ j * (2 * q + 1)) * (2 * k + 1)
      = 2 ^ j * ((2 * q + 1) * (2 * k + 1)) := Nat.mul_assoc (2 ^ j) (2 * q + 1) (2 * k + 1)
    _ = 2 ^ j * (1 + 2 * (q + k + 2 * q * k)) := by rw [hodd]
    _ = 2 ^ j * 1 + 2 ^ j * (2 * (q + k + 2 * q * k)) := Nat.mul_add (2 ^ j) 1 _
    _ = 2 ^ j + (2 ^ j * 2) * (q + k + 2 * q * k) := by
      rw [Nat.mul_one, ← Nat.mul_assoc (2 ^ j) 2 _]
    _ = 2 ^ j + 2 ^ (j + 1) * (q + k + 2 * q * k) := by rw [← Nat.pow_succ]

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by decide)

theorem odd_not_even (w q : Nat) : 2 * w + 1 ≠ 2 * q := by
  intro h
  have hmod : (2 * w + 1) % 2 = (2 * q) % 2 := congrArg (fun x => x % 2) h
  rw [Nat.mul_add_mod, Nat.mul_mod_right] at hmod
  contradiction

theorem two_pow_not_dvd_two_pow_mul_odd (d j w : Nat) :
    ¬ (2 ^ (j + (d + 1)) ∣ 2 ^ j * (2 * w + 1)) := by
  intro hdvd
  rcases hdvd with ⟨c, hc⟩
  have hpow : 2 ^ (j + (d + 1)) = 2 ^ j * (2 * 2 ^ d) := by
    rw [Nat.pow_add, two_pow_succ_eq_two_mul d]
  rw [hpow, Nat.mul_assoc (2 ^ j) (2 * 2 ^ d) c, Nat.mul_assoc 2 (2 ^ d) c] at hc
  have hcanc : 2 * w + 1 = 2 * (2 ^ d * c) := Nat.eq_of_mul_eq_mul_left (two_pow_pos j) hc
  exact odd_not_even w (2 ^ d * c) hcanc

theorem odd_min_shell_sum_nonzero_mod (d j w : Nat) :
    (2 ^ j * (2 * w + 1)) % (2 ^ (j + (d + 1))) ≠ 0 := by
  intro hmod
  have hdvd : 2 ^ (j + (d + 1)) ∣ 2 ^ j * (2 * w + 1) := Nat.dvd_of_mod_eq_zero hmod
  exact two_pow_not_dvd_two_pow_mul_odd d j w hdvd

theorem even_min_shell_constructive_witness (d j m h : Nat) :
    ∃ k : Nat,
      ((2 * m + 1) * 2 ^ j + 2 ^ j * (2 * k + 1) + 2 ^ (j + 1) * h) % (2 ^ (j + (d + 1))) = 0 := by
  let M := 2 ^ d
  let r := (m + 1 + h) % M
  let k := (M - r) % M
  refine ⟨k, ?_⟩
  have hMpos : 0 < M := two_pow_pos d
  have hr_lt : r < M := Nat.mod_lt (m + 1 + h) hMpos
  have hsum_dvd : M ∣ (m + 1 + h + k) := by
    by_cases hr0 : r = 0
    · have hk0 : k = 0 := by
        dsimp [k]
        rw [hr0, Nat.sub_zero, Nat.mod_self]
      rw [hk0, Nat.add_zero]
      exact Nat.dvd_of_mod_eq_zero hr0
    · have hsub_lt : M - r < M := Nat.sub_lt hMpos (Nat.pos_of_ne_zero hr0)
      have hk_eq : k = M - r := by
        dsimp [k]
        exact Nat.mod_eq_of_lt hsub_lt
      have hmod_decomp : m + 1 + h = M * ((m + 1 + h) / M) + r := (Nat.div_add_mod (m + 1 + h) M).symm
      have htot : m + 1 + h + k = M * (((m + 1 + h) / M) + 1) := by
        calc
          m + 1 + h + k = (M * ((m + 1 + h) / M) + r) + (M - r) := by rw [← hmod_decomp, hk_eq]
          _ = M * ((m + 1 + h) / M) + (r + (M - r)) := Nat.add_assoc _ r (M - r)
          _ = M * ((m + 1 + h) / M) + M := by rw [Nat.add_sub_of_le (Nat.le_of_lt hr_lt)]
          _ = M * ((m + 1 + h) / M) + M * 1 := by rw [Nat.mul_one]
          _ = M * (((m + 1 + h) / M) + 1) := (Nat.mul_add M ((m + 1 + h) / M) 1).symm
      exact ⟨((m + 1 + h) / M) + 1, htot⟩
  rcases hsum_dvd with ⟨q, hq⟩
  have hcomb : (2 * m + 1) * 2 ^ j + 2 ^ j * (2 * k + 1) + 2 ^ (j + 1) * h =
      2 ^ (j + 1) * (m + 1 + h + k) := by
    calc
      (2 * m + 1) * 2 ^ j + 2 ^ j * (2 * k + 1) + 2 ^ (j + 1) * h
        = 2 ^ j * (2 * m + 1) + 2 ^ j * (2 * k + 1) + 2 ^ (j + 1) * h := by
            rw [Nat.mul_comm (2 * m + 1) (2 ^ j)]
      _ = 2 ^ j * ((2 * m + 1) + (2 * k + 1)) + 2 ^ (j + 1) * h := by
            rw [← Nat.mul_add (2 ^ j) (2 * m + 1) (2 * k + 1)]
      _ = 2 ^ j * (2 * (m + 1 + k)) + 2 ^ (j + 1) * h := by
            have h2 : (2 * m + 1) + (2 * k + 1) = 2 * (m + 1 + k) := by
              calc
                (2 * m + 1) + (2 * k + 1) = 2 * m + (1 + (2 * k + 1)) := Nat.add_assoc (2 * m) 1 _
                _ = 2 * m + ((2 * k + 1) + 1) := by rw [Nat.add_comm 1 (2 * k + 1)]
                _ = 2 * m + (2 * k + 2) := by rw [Nat.add_assoc (2 * k) 1 1]
                _ = 2 * m + 2 * (k + 1) := by rw [← Nat.mul_add 2 k 1]
                _ = 2 * (m + (k + 1)) := (Nat.mul_add 2 m (k + 1)).symm
                _ = 2 * (m + (1 + k)) := by rw [Nat.add_comm k 1]
                _ = 2 * (m + 1 + k) := by rw [Nat.add_assoc m 1 k]
            rw [h2]
      _ = 2 ^ (j + 1) * (m + 1 + k) + 2 ^ (j + 1) * h := by
            rw [← Nat.mul_assoc (2 ^ j) 2 (m + 1 + k), ← Nat.pow_succ]
      _ = 2 ^ (j + 1) * (m + 1 + k + h) := (Nat.mul_add (2 ^ (j + 1)) (m + 1 + k) h).symm
      _ = 2 ^ (j + 1) * (m + 1 + h + k) := by
            have hcomm : m + 1 + k + h = m + 1 + h + k := by
              rw [Nat.add_assoc (m + 1) k h, Nat.add_comm k h, ← Nat.add_assoc (m + 1) h k]
            rw [hcomm]
  have hmod_pow : 2 ^ (j + (d + 1)) = 2 ^ (j + 1) * M := by
    have hexp : j + (d + 1) = (j + 1) + d := by
      rw [Nat.add_comm d 1, ← Nat.add_assoc j 1 d]
    rw [hexp, Nat.pow_add]
  rw [hcomb, hq, hmod_pow, ← Nat.mul_assoc (2 ^ (j + 1)) M q, Nat.mul_mod_right]

theorem rogue_batch_s_cancellation_identity (s0 s1 z0 z1 : Int) :
    z0 * (s0 + z1) + z1 * (s1 - z0) = z0 * s0 + z1 * s1 := by
  rw [Int.mul_add, Int.mul_sub]
  have hz : z1 * z0 = z0 * z1 := Int.mul_comm z1 z0
  rw [hz]
  calc
    z0 * s0 + z0 * z1 + (z1 * s1 - z0 * z1)
      = z0 * s0 + (z0 * z1 + (z1 * s1 - z0 * z1)) := Int.add_assoc _ _ _
    _ = z0 * s0 + ((z1 * s1 - z0 * z1) + z0 * z1) := by rw [Int.add_comm (z0 * z1) _]
    _ = z0 * s0 + z1 * s1 := by rw [Int.sub_add_cancel]

theorem ed25519_weighted_shell_telescope (a b eps : Int) :
    4 * (1 + eps) + 2 * (a + eps - 2) + (b + eps - 2 * a) = b + 7 * eps := by
  have h1 : 4 * (1 + eps) = 4 + 4 * eps := by
    rw [Int.mul_add, Int.mul_one]
  have h2 : 2 * (a + eps - 2) = 2 * a + 2 * eps - 4 := by
    rw [Int.mul_sub, Int.mul_add]
    rfl
  rw [h1, h2]
  have hc1 : (4 + 4 * eps) + (2 * a + 2 * eps - 4) = 2 * a + 6 * eps := by
    calc
      (4 + 4 * eps) + (2 * a + 2 * eps - 4)
        = 4 * eps + 4 + ((2 * a + 2 * eps) - 4) := by rw [Int.add_comm 4 (4 * eps)]
      _ = 4 * eps + (4 + ((2 * a + 2 * eps) - 4)) := Int.add_assoc _ _ _
      _ = 4 * eps + (((2 * a + 2 * eps) - 4) + 4) := by rw [Int.add_comm 4 _]
      _ = 4 * eps + (2 * a + 2 * eps) := by rw [Int.sub_add_cancel]
      _ = 4 * eps + (2 * eps + 2 * a) := by rw [Int.add_comm (2 * a) (2 * eps)]
      _ = (4 * eps + 2 * eps) + 2 * a := (Int.add_assoc _ _ _).symm
      _ = (4 + 2) * eps + 2 * a := by rw [← Int.add_mul 4 2 eps]
      _ = 6 * eps + 2 * a := rfl
      _ = 2 * a + 6 * eps := Int.add_comm _ _
  rw [hc1]
  calc
    (2 * a + 6 * eps) + (b + eps - 2 * a)
      = 6 * eps + 2 * a + ((b + eps) - 2 * a) := by rw [Int.add_comm (2 * a) (6 * eps)]
    _ = 6 * eps + (2 * a + ((b + eps) - 2 * a)) := Int.add_assoc _ _ _
    _ = 6 * eps + (((b + eps) - 2 * a) + 2 * a) := by rw [Int.add_comm (2 * a) _]
    _ = 6 * eps + (b + eps) := by rw [Int.sub_add_cancel]
    _ = 6 * eps + (eps + b) := by rw [Int.add_comm b eps]
    _ = (6 * eps + eps) + b := (Int.add_assoc _ _ _).symm
    _ = (6 * eps + 1 * eps) + b := by rw [Int.one_mul]
    _ = (6 + 1) * eps + b := by rw [← Int.add_mul 6 1 eps]
    _ = 7 * eps + b := rfl
    _ = b + 7 * eps := Int.add_comm _ _

def ed25519A3Closed (n : Nat) : Nat :=
  if n % 2 = 0 then
    (7 ^ n + 2 - 3 ^ n) / 2
  else
    (7 ^ n - 3 ^ n - 4) / 2

theorem ed25519_a3_closed_first8_eval :
    [1, 2, 3, 4, 5, 6, 7, 8].map ed25519A3Closed =
      [0, 21, 156, 1161, 8280, 58461, 410676, 2879121] := rfl

#print axioms odd_mul_order2_torsion_mod
#print axioms even_count_order2_cancels
#print axioms dyadic_shell_odd_coset_decomp
#print axioms two_pow_not_dvd_two_pow_mul_odd
#print axioms odd_min_shell_sum_nonzero_mod
#print axioms even_min_shell_constructive_witness
#print axioms rogue_batch_s_cancellation_identity
#print axioms ed25519_weighted_shell_telescope
#print axioms ed25519_a3_closed_first8_eval

end Konu12DyadicTorsion
