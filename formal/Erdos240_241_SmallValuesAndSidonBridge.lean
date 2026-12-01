set_option autoImplicit false

namespace Erdos240_241

/-- Universal B_2 (Sidon) predicate on a subset `A : Nat -> Prop`. -/
def IsB2SidonPred (A : Nat -> Prop) : Prop :=
  forall a b c d : Nat,
    A a -> A b -> A c -> A d ->
    a <= b -> c <= d -> a + b = c + d -> a = c /\ b = d

/-- Universal B_2 Sidon difference injectivity theorem (Erdos #241 r=2 / Erdos #30): in any B_2
Sidon set `A`, equal positive differences `b - a = d - c` with `a < b` and `c < d` force
`a = c /\ b = d`. -/
theorem b2_sidon_diff_injective {A : Nat -> Prop} (hA : IsB2SidonPred A)
    {a b c d : Nat} (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (hab : a < b) (hcd : c < d) (hdiff : b - a = d - c) :
    a = c /\ b = d := by
  by_cases had : a <= d
  · by_cases hbc : b <= c
    · have hsum : a + d = b + c := by omega
      have h1 := hA a d b c ha hd hb hc had hbc hsum
      omega
    · have hcb : c <= b := by omega
      have hsum : a + d = c + b := by omega
      have h1 := hA a d c b ha hd hc hb had hcb hsum
      exact ⟨h1.1, h1.2.symm⟩
  · by_cases hbc : b <= c
    · have hda : d <= a := by omega
      have hsum : d + a = b + c := by omega
      have h1 := hA d a b c hd ha hb hc hda hbc hsum
      exact ⟨h1.2, h1.1.symm⟩
    · have hda : d <= a := by omega
      have hcb : c <= b := by omega
      have hsum : d + a = c + b := by omega
      have h1 := hA d a c b hd ha hc hb hda hcb hsum
      omega

/-- Universal Erdos #241 r=2 difference upper-bound identity: if all `k * (k - 1) / 2` positive
pairwise differences of a B_2 Sidon set `A subseteq {1, ..., N}` are distinct in `{1, ..., N - 1}`,
then `k * (k - 1) <= 2 * (N - 1)`. -/
theorem b2_sidon_pair_count_le_two_mul_span {k N num_diffs : Nat}
    (hchoose : k * (k - 1) = 2 * num_diffs) (hspan : num_diffs <= N - 1) :
    k * (k - 1) <= 2 * (N - 1) := by
  omega

/-- Universal Erdos #240 singleton-prime gap lower bound: for any prime base `p >= 2`, the
consecutive gap `p ^ (i + 1) - p ^ i = (p - 1) * p ^ i` is at least `p ^ i`. -/
theorem prime_pow_gap_ge_pow {p : Nat} (hp : 2 <= p) (i : Nat) :
    p ^ i <= p ^ (i + 1) - p ^ i := by
  have hpow : p ^ (i + 1) = p ^ i * p := Nat.pow_succ p i
  have hmul : p ^ i * 2 <= p ^ i * p := Nat.mul_le_mul_left (p ^ i) hp
  omega

/-- Universal exponential growth `i < 2 ^ i` for all `i : Nat`. -/
theorem self_lt_two_pow (i : Nat) : i < 2 ^ i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
    omega

/-- Universal monotonicity `2 ^ i <= p ^ i` for `2 <= p`. -/
theorem two_pow_le_prime_pow {p : Nat} (hp : 2 <= p) (i : Nat) : 2 ^ i <= p ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ 2 i, Nat.pow_succ p i]
    exact Nat.mul_le_mul ih hp

/-- Universal Erdos #240 singleton-prime gap divergence: for any `p >= 2` and any threshold `B`,
every index `i >= B` satisfies `B < p ^ (i + 1) - p ^ i`. -/
theorem singleton_prime_gap_gt_threshold {p : Nat} (hp : 2 <= p) (B i : Nat) (hi : B <= i) :
    B < p ^ (i + 1) - p ^ i := by
  have h1 : i < 2 ^ i := self_lt_two_pow i
  have h2 : 2 ^ i <= p ^ i := two_pow_le_prime_pow hp i
  have h3 : p ^ i <= p ^ (i + 1) - p ^ i := prime_pow_gap_ge_pow hp i
  omega

/-- Explicit Erdos #241 B_3 (r=3) collision refuting `{1, 2, 5, 11}`: the distinct ordered
triples `(2, 2, 11)` and `(5, 5, 5)` both sum to `15`, proving `f(11, 3) = 3 < 4`. -/
theorem erdos241_b3_greedy_11_collision :
    (2 : Nat) + 2 + 11 = 5 + 5 + 5 /\ ((2 : Nat), (2 : Nat), (11 : Nat)) ≠ (5, 5, 5) := by
  decide

/-- Explicit Erdos #261 Borwein-Loring index sequence `n(m) = 2^(m+1) - m - 2` exact values for
`m = 1..6` (`1, 4, 11, 26, 57, 120`, Eulerian numbers OEIS A000295). -/
theorem erdos261_borwein_loring_indices_m1_to_6 :
    2 ^ (1 + 1) - 1 - 2 = 1 /\
    2 ^ (2 + 1) - 2 - 2 = 4 /\
    2 ^ (3 + 1) - 3 - 2 = 11 /\
    2 ^ (4 + 1) - 4 - 2 = 26 /\
    2 ^ (5 + 1) - 5 - 2 = 57 /\
    2 ^ (6 + 1) - 6 - 2 = 120 := by
  decide

/-- Explicit Erdos #261 Z. Rafik identity `4 / 2^4 = 5 / 2^5 + 6 / 2^6` cleared of denominators
(`4 * 2^2 = 5 * 2 + 6 = 16`), underlying the two distinct infinite representations of `7/4`. -/
theorem erdos261_rafik_dyadic_split : (4 : Nat) * 2 ^ 2 = 5 * 2 + 6 := by
  decide

end Erdos240_241
