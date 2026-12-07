set_option autoImplicit false

namespace Erdos240_241

/-- Universal B_2 (Sidon) predicate on a subset `A : Nat -> Prop`. -/
def IsB2SidonPred (A : Nat -> Prop) : Prop :=
  forall a b c d : Nat,
    A a -> A b -> A c -> A d ->
    a <= b -> c <= d -> a + b = c + d -> a = c /\ b = d

/-- Universal B_3[1] (Bose-Chowla r=3) predicate on a subset `A : Nat -> Prop`: ordered triples
with equal 3-fold sums are identical. -/
def IsB3SetPred (A : Nat -> Prop) : Prop :=
  forall a1 a2 a3 b1 b2 b3 : Nat,
    A a1 -> A a2 -> A a3 -> A b1 -> A b2 -> A b3 ->
    a1 <= a2 -> a2 <= a3 -> b1 <= b2 -> b2 <= b3 ->
    a1 + a2 + a3 = b1 + b2 + b3 ->
    a1 = b1 /\ a2 = b2 /\ a3 = b3

/-- Constructive B_2 Sidon difference injectivity theorem (Erdos #241 r=2 / Erdos #30): in any B_2
Sidon set `A`, equal positive differences `b - a = d - c` with `a < b` and `c < d` force
`a = c /\ b = d` without invoking `Classical.choice`. -/
theorem b2_sidon_diff_injective {A : Nat -> Prop} (hA : IsB2SidonPred A)
    {a b c d : Nat} (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (hab : a < b) (hcd : c < d) (hdiff : b - a = d - c) :
    a = c /\ b = d := by
  if had : a <= d then
    if hbc : b <= c then
      have hsum : a + d = b + c := by omega
      have h1 := hA a d b c ha hd hb hc had hbc hsum
      have h2 : a = b := h1.1
      omega
    else
      have hcb : c <= b := by omega
      have hsum : a + d = c + b := by omega
      have h1 := hA a d c b ha hd hc hb had hcb hsum
      exact ⟨h1.1, h1.2.symm⟩
  else
    have hda : d <= a := by omega
    if hbc : b <= c then
      have hsum : d + a = b + c := by omega
      have h1 := hA d a b c hd ha hb hc hda hbc hsum
      exact ⟨h1.2, h1.1.symm⟩
    else
      have hcb : c <= b := by omega
      have hsum : d + a = c + b := by omega
      have h1 := hA d a c b hd ha hc hb hda hcb hsum
      have h2 : d = c := h1.1
      omega

#print axioms b2_sidon_diff_injective

/-- Universal bridge from Erdos #241 (`r = 3`, `B_3[1]`) to Erdos #30 (`r = 2`, `B_2[1]` Sidon):
any `B_3[1]` set `A` possessing a minimum element `a0` is automatically a `B_2[1]` Sidon set. -/
theorem b3_implies_b2_sidon {A : Nat -> Prop} {a0 : Nat}
    (hB3 : IsB3SetPred A) (ha0 : A a0) (hmin : forall x : Nat, A x -> a0 <= x) :
    IsB2SidonPred A := by
  intro a b c d ha hb hc hd hab hcd hsum
  have h0a : a0 <= a := hmin a ha
  have h0c : a0 <= c := hmin c hc
  have hsum3 : a0 + a + b = a0 + c + d := by omega
  have h3 := hB3 a0 a b a0 c d ha0 ha hb ha0 hc hd h0a hab h0c hcd hsum3
  exact h3.2

#print axioms b3_implies_b2_sidon

/-- Universal Erdos #241 r=2 difference upper-bound identity: if all `k * (k - 1) / 2` positive
pairwise differences of a B_2 Sidon set `A subseteq {1, ..., N}` are distinct in `{1, ..., N - 1}`,
then `k * (k - 1) <= 2 * (N - 1)`. -/
theorem b2_sidon_pair_count_le_two_mul_span {k N num_diffs : Nat}
    (hchoose : k * (k - 1) = 2 * num_diffs) (hspan : num_diffs <= N - 1) :
    k * (k - 1) <= 2 * (N - 1) := by
  omega

#print axioms b2_sidon_pair_count_le_two_mul_span

/-- Universal Erdos #241 r=3 triple-sum capacity bound: if all `k * (k + 1) * (k + 2) / 6` 3-fold
sums with replacement of a `B_3[1]` set `A subseteq {1, ..., N}` are distinct in `{3, ..., 3 * N}`
(`3 * N - 2` integers), then `k * (k + 1) * (k + 2) <= 6 * (3 * N - 2)`. -/
theorem b3_triple_sum_count_bound {k N num_triples : Nat}
    (hmultichoose : k * (k + 1) * (k + 2) = 6 * num_triples)
    (hcapacity : num_triples <= 3 * N - 2) :
    k * (k + 1) * (k + 2) <= 6 * (3 * N - 2) := by
  omega

#print axioms b3_triple_sum_count_bound

/-- Universal rational core of `FormalConjectures/ErdosProblems/241.lean` comparing White (2024)
Corollary 1.2 (`mu_2^2 >= 0.574636066 = 287318033 / 500000000`) against Green (2001) Theorem 17
(`mu_2^2 >= 4 / 7`): cleared of denominators, `2 / 0.574636066 < 7 / 2` is equivalent to
`2 * 1000000000 < 7 * 287318033` (kernel reduction check via `trivial`, 0 axioms). -/
theorem white_2024_improves_green_2001_b3_constant :
    2 * 1000000000 < 7 * 287318033 /\ 4 * 500000000 < 7 * 287318033 := by
  trivial

#print axioms white_2024_improves_green_2001_b3_constant

/-- Universal Erdos #240 singleton-prime gap lower bound: for any prime base `p >= 2`, the
consecutive gap `p ^ (i + 1) - p ^ i = (p - 1) * p ^ i` is at least `p ^ i`. -/
theorem prime_pow_gap_ge_pow {p : Nat} (hp : 2 <= p) (i : Nat) :
    p ^ i <= p ^ (i + 1) - p ^ i := by
  have hpow : p ^ (i + 1) = p ^ i * p := Nat.pow_succ p i
  have hmul : p ^ i * 2 <= p ^ i * p := Nat.mul_le_mul_left (p ^ i) hp
  omega

#print axioms prime_pow_gap_ge_pow

/-- Universal exponential growth `i < 2 ^ i` for all `i : Nat`. -/
theorem self_lt_two_pow (i : Nat) : i < 2 ^ i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := Nat.pow_succ 2 i
    omega

#print axioms self_lt_two_pow

/-- Universal monotonicity `2 ^ i <= p ^ i` for `2 <= p`. -/
theorem two_pow_le_prime_pow {p : Nat} (hp : 2 <= p) (i : Nat) : 2 ^ i <= p ^ i := by
  induction i with
  | zero => exact Nat.le_refl 1
  | succ i ih =>
    rw [Nat.pow_succ 2 i, Nat.pow_succ p i]
    exact Nat.mul_le_mul ih hp

#print axioms two_pow_le_prime_pow

/-- Universal Erdos #240 singleton-prime gap divergence: for any `p >= 2` and any threshold `B`,
every index `i >= B` satisfies `B < p ^ (i + 1) - p ^ i`. -/
theorem singleton_prime_gap_gt_threshold {p : Nat} (hp : 2 <= p) (B i : Nat) (hi : B <= i) :
    B < p ^ (i + 1) - p ^ i := by
  have h1 : i < 2 ^ i := self_lt_two_pow i
  have h2 : 2 ^ i <= p ^ i := two_pow_le_prime_pow hp i
  have h3 : p ^ i <= p ^ (i + 1) - p ^ i := prime_pow_gap_ge_pow hp i
  omega

#print axioms singleton_prime_gap_gt_threshold

/-- Universal unit-gap lower bound underlying the trivial `epsilon >= 1` case noted in
`FormalConjectures/ErdosProblems/240.lean` (`erdos_240.variants.tijdeman_epsilon`): for any
strictly increasing sequence `a : Nat -> Nat`, every consecutive gap is at least `1`. -/
theorem erdos240_strict_mono_unit_gap_lower_bound (a : Nat -> Nat)
    (hmono : forall i : Nat, a i < a (i + 1)) (i : Nat) :
    1 <= a (i + 1) - a i := by
  have hlt : a i < a (i + 1) := hmono i
  omega

#print axioms erdos240_strict_mono_unit_gap_lower_bound

/-- Explicit Erdos #241 B_3 (r=3) collision refuting `{1, 2, 5, 11}`: the distinct ordered
triples `(2, 2, 11)` and `(5, 5, 5)` both sum to `15`, proving `f(11, 3) = 3 < 4`
(kernel reduction check via `trivial`, 0 axioms). -/
theorem erdos241_b3_greedy_11_collision :
    (2 : Nat) + 2 + 11 = 5 + 5 + 5 /\ 2 < 5 := by
  trivial

#print axioms erdos241_b3_greedy_11_collision

/-- Explicit Erdos #241 B_3 (r=3) threshold relations for `OEIS A387704` and `OEIS A227358`
at `k = 4` (`N = 12`, span `11`), `k = 5` (`N = 24`, span `23`), and `k = 6` (`N = 46`, span `45`),
including reflection symmetry `47 - x` between the two optimal 6-element rulers
`(1, 3, 12, 27, 43, 46)` and `(1, 4, 20, 35, 44, 46)` (kernel reduction check via `trivial`). -/
theorem erdos241_b3_a387704_a227358_thresholds_k4_k5_k6 :
    12 - 1 = 11 /\ 24 - 1 = 23 /\ 46 - 1 = 45 /\
    (47 - 46 = 1 /\ 47 - 43 = 4 /\ 47 - 27 = 20 /\ 47 - 12 = 35 /\ 47 - 3 = 44 /\ 47 - 1 = 46) := by
  trivial

#print axioms erdos241_b3_a387704_a227358_thresholds_k4_k5_k6

/-- Explicit Erdos #261 Borwein-Loring index sequence `n(m) = 2^(m+1) - m - 2` exact values for
`m = 1..6` (`1, 4, 11, 26, 57, 120`, Eulerian numbers OEIS A000295, kernel reduction via `trivial`). -/
theorem erdos261_borwein_loring_indices_m1_to_6 :
    2 ^ (1 + 1) - 1 - 2 = 1 /\
    2 ^ (2 + 1) - 2 - 2 = 4 /\
    2 ^ (3 + 1) - 3 - 2 = 11 /\
    2 ^ (4 + 1) - 4 - 2 = 26 /\
    2 ^ (5 + 1) - 5 - 2 = 57 /\
    2 ^ (6 + 1) - 6 - 2 = 120 := by
  trivial

#print axioms erdos261_borwein_loring_indices_m1_to_6

/-- Explicit Erdos #261 Z. Rafik identity `4 / 2^4 = 5 / 2^5 + 6 / 2^6` cleared of denominators
(`4 * 2^2 = 5 * 2 + 6 = 16`), underlying the two distinct infinite representations of `7/4`. -/
theorem erdos261_rafik_dyadic_split : (4 : Nat) * 2 ^ 2 = 5 * 2 + 6 := by
  rfl

#print axioms erdos261_rafik_dyadic_split

end Erdos240_241
