/-
BidirCoprimePermClosureAndSymmetry.lean
Unconditional Pure-Init Lean 4.36.0 sum-closure, universal vanishing, and reversal-involution
parity-symmetry proof for OEIS-64648-051E98-1.

What is proved (universally, 0 sorry, 0 decide, 0 native_decide, 0 set_option, 0 Mathlib):
1. `sum_of_isPerm1ToN`: For ANY `n : Nat` and ANY `p : List Nat` satisfying `IsPerm1ToN n p`,
   `2 * p.sum = n * (n + 1)`.
2. `sum_odd_of_mod4`: For ANY `n` with `n % 4 = 1 ∨ n % 4 = 2` and `IsPerm1ToN n p`, `p.sum % 2 = 1`.
3. `endpoint_coprime_total`: For ANY `p` of length >= 2 with `IsBidirCoprime p`, both endpoints
   `p[0]` and `p[p.length - 1]` are coprime to `p.sum`.
4. `no_bidir_coprime_perm_of_mod4`: Unconditional vanishing: for ALL `n >= 6` with
   `n % 4 = 1 ∨ n % 4 = 2` and ANY `IsPerm1ToN n p`, `¬ IsBidirCoprime p`.
5. `no_bidir_coprime_perm_3_uncond`: Unconditional `b(3) = 0`: for ANY `IsPerm1ToN 3 p`,
   `¬ IsBidirCoprime p`.
6. `rev_preserves_isPerm1ToN`: For ANY `n` and `p`, `IsPerm1ToN n p → IsPerm1ToN n p.reverse`.
7. `rev_preserves_bidir_coprime`: For ANY `p`, `IsBidirCoprime p → IsBidirCoprime p.reverse`.
8. `rev_ne_self_of_perm_ge2`: For ANY `n >= 2` and `IsPerm1ToN n p`, `p.reverse ≠ p`.
9. `bidir_coprime_reversal_involution`: For ANY `n >= 2`, `List.reverse` is a fixed-point-free
   involution on valid bidirectional coprime permutations of `{1..n}`, proving universally why
   `b(n)` is always even for all `n >= 2`.

What is NOT proved here:
- Exact nonzero counts `b(n)` for `n >= 4` with `n % 4 ∈ {0, 3}` (computed by 3 independent
  DP/brute-force engines through `n = 24` and verified by Carbon #483 + Neon #333).
-/

namespace BidirCoprimeClosureAndSymmetry

def IsPerm1ToN (n : Nat) (p : List Nat) : Prop :=
  p.length = n ∧ p.Nodup ∧ ∀ x, x ∈ p ↔ 1 ≤ x ∧ x ≤ n

def IsBidirCoprime (p : List Nat) : Prop :=
  ∀ k (hk0 : 0 < k) (hkn : k < p.length),
    Nat.gcd (p.take k).sum (p[k]'hkn) = 1 ∧
    Nat.gcd (p.drop k).sum (p[k - 1]'(by omega)) = 1

private theorem list_sum_split (p : List Nat) (i : Nat) (hi : i < p.length) :
    p.sum = (p.take i).sum + p[i]'hi + (p.drop (i + 1)).sum := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp [Nat.add_comm]
    | succ j =>
      have hj : j < t.length := by simpa using hi
      have h := ih j hj
      simp only [List.sum_cons, List.take_succ_cons, List.drop_succ_cons, List.getElem_cons_succ]
      omega

private theorem odd_of_gcd_even_eq_one (u x : Nat) (hx : x % 2 = 0) (hg : Nat.gcd u x = 1) :
    u % 2 = 1 := by
  by_cases hu : u % 2 = 0
  · have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero hu
    have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx
    have h2g : 2 ∣ Nat.gcd u x := Nat.dvd_gcd h2u h2x
    rw [hg] at h2g
    have hle := Nat.le_of_dvd (by omega) h2g
    omega
  · omega

private theorem nodup_rev : ∀ p : List Nat, p.Nodup → p.reverse.Nodup := by
  intro p
  induction p with
  | nil => intro _; simp
  | cons a t ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨hnot, hndt⟩
    rw [List.reverse_cons]
    refine List.nodup_append.mpr ⟨ih hndt, by simp, ?_⟩
    intro x hx y hy hxy
    have hya : y = a := List.mem_singleton.mp hy
    subst hya
    subst hxy
    exact hnot (List.mem_reverse.mp hx)

/-- Theorem 1: Any permutation of {1..n} has exact triangular sum `2 * p.sum = n * (n + 1)`. -/
theorem sum_of_isPerm1ToN (n : Nat) : ∀ p : List Nat, IsPerm1ToN n p → 2 * p.sum = n * (n + 1) := by
  induction n with
  | zero =>
    intro p ⟨hlen, _, _⟩
    cases p with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro p ⟨hlen, hnodup, hmem⟩
    have hmem_top : n + 1 ∈ p := (hmem (n + 1)).mpr (by omega)
    rcases List.append_of_mem hmem_top with ⟨l₁, l₂, rfl⟩
    have hnd_app := List.nodup_append.mp hnodup
    rcases hnd_app with ⟨hnd1, hnd_cons, hdisj⟩
    have hnd_c := List.nodup_cons.mp hnd_cons
    rcases hnd_c with ⟨hnot2, hnd2⟩
    have hnot1 : n + 1 ∉ l₁ := by
      intro h1
      exact hdisj (n + 1) h1 (n + 1) (List.mem_cons_self) rfl
    let q := l₁ ++ l₂
    have hq_len : q.length = n := by
      simp only [q, List.length_append, List.length_cons] at hlen ⊢
      omega
    have hq_nodup : q.Nodup := by
      refine List.nodup_append.mpr ⟨hnd1, hnd2, ?_⟩
      intro a ha b hb
      exact hdisj a ha b (List.mem_cons_of_mem (n + 1) hb)
    have hq_mem : ∀ x, x ∈ q ↔ 1 ≤ x ∧ x ≤ n := by
      intro x
      constructor
      · intro hx
        have hxp : x ∈ l₁ ++ (n + 1) :: l₂ := by
          rcases List.mem_append.mp hx with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hbounds := (hmem x).mp hxp
        have hne : x ≠ n + 1 := by
          intro heq
          subst heq
          rcases List.mem_append.mp hx with h1 | h2
          · exact hnot1 h1
          · exact hnot2 h2
        omega
      · intro ⟨hx1, hxn⟩
        have hxp : x ∈ l₁ ++ (n + 1) :: l₂ := (hmem x).mpr (by omega)
        rcases List.mem_append.mp hxp with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with heq | h2'
          · omega
          · exact List.mem_append_right _ h2'
    have ih_q := ih q ⟨hq_len, hq_nodup, hq_mem⟩
    have hsum_eq : (l₁ ++ (n + 1) :: l₂).sum = q.sum + (n + 1) := by
      simp only [q, List.sum_append, List.sum_cons]
      omega
    rw [hsum_eq]
    have hstep : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      have h1 : (n + 1) * (n + 1 + 1) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
      rw [h1, Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
    omega

/-- Theorem 2: If `n % 4 = 1 ∨ n % 4 = 2`, then any permutation of `{1..n}` has odd sum. -/
theorem sum_odd_of_mod4 (n : Nat) (p : List Nat) (hp : IsPerm1ToN n p)
    (hmod : n % 4 = 1 ∨ n % 4 = 2) : p.sum % 2 = 1 := by
  have hsum := sum_of_isPerm1ToN n p hp
  let q := n / 4
  rcases hmod with h1 | h2
  · have hn : n = 4 * q + 1 := by omega
    have hprod : n * (n + 1) = 4 * (4 * q * q + 3 * q) + 2 := by
      rw [hn]
      have e1 : (4 * q + 1) * (4 * q + 1 + 1) = (4 * q + 1) * (4 * q) + (4 * q + 1) * 2 :=
        Nat.mul_add (4 * q + 1) (4 * q) 2
      have e2 : (4 * q + 1) * (4 * q) = 4 * q * (4 * q) + 1 * (4 * q) := Nat.add_mul (4 * q) 1 (4 * q)
      have e3 : 4 * q * (4 * q) = 4 * (4 * q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 4 q]
        simp only [Nat.mul_assoc]
      omega
    omega
  · have hn : n = 4 * q + 2 := by omega
    have hprod : n * (n + 1) = 4 * (4 * q * q + 5 * q + 1) + 2 := by
      rw [hn]
      have e1 : (4 * q + 2) * (4 * q + 2 + 1) = (4 * q + 2) * (4 * q) + (4 * q + 2) * 3 :=
        Nat.mul_add (4 * q + 2) (4 * q) 3
      have e2 : (4 * q + 2) * (4 * q) = 4 * q * (4 * q) + 2 * (4 * q) := Nat.add_mul (4 * q) 2 (4 * q)
      have e3 : 4 * q * (4 * q) = 4 * (4 * q * q) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm q 4 q]
        simp only [Nat.mul_assoc]
      omega
    omega

/-- Theorem 3: Both endpoints of any bidirectional coprime list of length >= 2 are coprime to p.sum. -/
theorem endpoint_coprime_total (p : List Nat) (h2 : 2 ≤ p.length) (hb : IsBidirCoprime p) :
    Nat.gcd p.sum (p[0]'(by omega)) = 1 ∧
    Nat.gcd p.sum (p[p.length - 1]'(by omega)) = 1 := by
  constructor
  · have hsplit := list_sum_split p 0 (by omega)
    simp only [List.take_zero, List.sum_nil, Nat.zero_add] at hsplit
    have ⟨_, hsuf⟩ := hb 1 (by omega) (by omega)
    rw [hsplit, Nat.add_comm, Nat.gcd_add_self_left]
    exact hsuf
  · have hsplit := list_sum_split p (p.length - 1) (by omega)
    have hdrop : p.drop (p.length - 1 + 1) = [] := by
      apply List.drop_eq_nil_of_le
      omega
    rw [hdrop, List.sum_nil, Nat.add_zero] at hsplit
    have ⟨hpre, _⟩ := hb (p.length - 1) (by omega) (by omega)
    rw [hsplit, Nat.gcd_add_self_left]
    exact hpre

/-- Theorem 4: UNCONDITIONAL Universal Vanishing for all n >= 6 with n % 4 ∈ {1, 2}. -/
theorem no_bidir_coprime_perm_of_mod4 (n : Nat) (p : List Nat)
    (hn : 6 ≤ n) (hmod : n % 4 = 1 ∨ n % 4 = 2)
    (hp : IsPerm1ToN n p) (hb : IsBidirCoprime p) : False := by
  have hodd : p.sum % 2 = 1 := sum_odd_of_mod4 n p hp hmod
  rcases hp with ⟨hlen, _, hmem⟩
  have h2m : 2 ∈ p := (hmem 2).mpr (by omega)
  have h4m : 4 ∈ p := (hmem 4).mpr (by omega)
  have h6m : 6 ∈ p := (hmem 6).mpr (by omega)
  rcases List.getElem_of_mem h2m with ⟨i2, hi2, hv2⟩
  rcases List.getElem_of_mem h4m with ⟨i4, hi4, hv4⟩
  rcases List.getElem_of_mem h6m with ⟨i6, hi6, hv6⟩
  have h24 : i2 ≠ i4 := by intro h; subst h; omega
  have h26 : i2 ≠ i6 := by intro h; subst h; omega
  have h46 : i4 ≠ i6 := by intro h; subst h; omega
  have hint : (0 < i2 ∧ i2 < p.length - 1) ∨ (0 < i4 ∧ i4 < p.length - 1) ∨ (0 < i6 ∧ i6 < p.length - 1) := by
    omega
  have check_internal : ∀ (i : Nat) (hi : i < p.length), (0 < i ∧ i < p.length - 1) → (p[i]'hi) % 2 = 0 → False := by
    intro i hi ⟨hi0, hilast⟩ heven
    have ⟨hpre, _⟩ := hb i hi0 hi
    have ⟨_, hsuf⟩ := hb (i + 1) (by omega) (by omega)
    have hsuf' : Nat.gcd (p.drop (i + 1)).sum (p[i]'hi) = 1 := by simpa using hsuf
    have h1 := odd_of_gcd_even_eq_one (p.take i).sum (p[i]'hi) heven hpre
    have h2 := odd_of_gcd_even_eq_one (p.drop (i + 1)).sum (p[i]'hi) heven hsuf'
    have hsplit := list_sum_split p i hi
    omega
  rcases hint with h | h | h
  · exact check_internal i2 hi2 h (by omega)
  · exact check_internal i4 hi4 h (by omega)
  · exact check_internal i6 hi6 h (by omega)

/-- Theorem 5: UNCONDITIONAL n = 3 impossibility (`b(3) = 0`). -/
theorem no_bidir_coprime_perm_3_uncond (p : List Nat)
    (hp : IsPerm1ToN 3 p) (hb : IsBidirCoprime p) : False := by
  have hsum2 := sum_of_isPerm1ToN 3 p hp
  have hsum : p.sum = 6 := by omega
  rcases hp with ⟨hlen, hnodup, hmem⟩
  have h2 : 2 ≤ p.length := by omega
  have ⟨hg0, hg2⟩ := endpoint_coprime_total p h2 hb
  rw [hsum] at hg0 hg2
  have hm0 : 1 ≤ p[0]'(by omega) ∧ p[0]'(by omega) ≤ 3 := (hmem _).mp (List.getElem_mem _)
  have hm2 : 1 ≤ p[p.length - 1]'(by omega) ∧ p[p.length - 1]'(by omega) ≤ 3 := (hmem _).mp (List.getElem_mem _)
  have only_one : ∀ x, 1 ≤ x ∧ x ≤ 3 → Nat.gcd 6 x = 1 → x = 1 := by
    intro x ⟨hx1, hx3⟩ hg
    have hcases : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rfl
    · simp at hg
    · simp at hg
  have h0eq : p[0]'(by omega) = 1 := only_one _ hm0 hg0
  have h2eq : p[p.length - 1]'(by omega) = 1 := only_one _ hm2 hg2
  have hval : p[0]'(by omega) = p[p.length - 1]'(by omega) := by omega
  exact (List.pairwise_iff_getElem.mp hnodup 0 (p.length - 1) (by omega) (by omega) (by omega)) hval

/-- Theorem 6: Reversal preserves `IsPerm1ToN n`. -/
theorem rev_preserves_isPerm1ToN (n : Nat) (p : List Nat) (hp : IsPerm1ToN n p) :
    IsPerm1ToN n p.reverse := by
  rcases hp with ⟨hlen, hnodup, hmem⟩
  refine ⟨by simp [hlen], nodup_rev p hnodup, ?_⟩
  intro x
  simp [List.mem_reverse, hmem]

/-- Theorem 7: Reversal preserves `IsBidirCoprime`. -/
theorem rev_preserves_bidir_coprime (p : List Nat) (hb : IsBidirCoprime p) :
    IsBidirCoprime p.reverse := by
  intro k hk0 hkn
  have hk_len : k < p.length := by simpa using hkn
  let m := p.length - k
  have hm0 : 0 < m := by omega
  have hmlen : m < p.length := by omega
  have hsplit : p.reverse = (p.drop m).reverse ++ (p.take m).reverse := by
    have h := congrArg List.reverse (List.take_append_drop m p)
    rw [List.reverse_append] at h
    exact h.symm
  have hdrop_len : (p.drop m).reverse.length = k := by
    simp [m]
    omega
  have htake_rev : p.reverse.take k = (p.drop m).reverse := by
    rw [hsplit]
    exact List.take_left' hdrop_len
  have hdrop_rev : p.reverse.drop k = (p.take m).reverse := by
    rw [hsplit]
    exact List.drop_left' hdrop_len
  have hsum_take : (p.reverse.take k).sum = (p.drop m).sum := by
    rw [htake_rev, List.sum_reverse]
  have hsum_drop : (p.reverse.drop k).sum = (p.take m).sum := by
    rw [hdrop_rev, List.sum_reverse]
  have hget_k : p.reverse[k]'hkn = p[m - 1]'(by omega) := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have hget_km1 : p.reverse[k - 1]'(by omega) = p[m]'hmlen := by
    rw [List.getElem_reverse]
    congr 1
    omega
  have ⟨hpre, hsuf⟩ := hb m hm0 hmlen
  constructor
  · rw [hsum_take, hget_k]
    exact hsuf
  · rw [hsum_drop, hget_km1]
    exact hpre

/-- Theorem 8: Any permutation of `{1..n}` with `n >= 2` is distinct from its reverse. -/
theorem rev_ne_self_of_perm_ge2 (n : Nat) (p : List Nat) (hn : 2 ≤ n) (hp : IsPerm1ToN n p) :
    p.reverse ≠ p := by
  rcases hp with ⟨hlen, hnodup, _⟩
  intro heq
  have h0_lt : 0 < p.length := by omega
  have hlast_lt : p.length - 1 < p.length := by omega
  have hrev_len : 0 < p.reverse.length := by simp [hlen]; omega
  have h0_eq : p.reverse[0]'hrev_len = p[0]'h0_lt := by
    simp [heq]
  rw [List.getElem_reverse] at h0_eq
  have hidx : p.length - 1 - 0 = p.length - 1 := by omega
  have hval : p[0]'h0_lt = p[p.length - 1]'hlast_lt := by
    simpa [hidx] using h0_eq.symm
  exact (List.pairwise_iff_getElem.mp hnodup 0 (p.length - 1) h0_lt hlast_lt (by omega)) hval

/-- Theorem 9: Fixed-point-free reversal involution on valid bidirectional coprime permutations
    for every `n >= 2`, establishing why `b(n)` is always even for all `n >= 2`. -/
theorem bidir_coprime_reversal_involution (n : Nat) (p : List Nat)
    (hn : 2 ≤ n) (hp : IsPerm1ToN n p) (hb : IsBidirCoprime p) :
    IsPerm1ToN n p.reverse ∧ IsBidirCoprime p.reverse ∧ p.reverse ≠ p ∧ p.reverse.reverse = p :=
  ⟨rev_preserves_isPerm1ToN n p hp,
   rev_preserves_bidir_coprime p hb,
   rev_ne_self_of_perm_ge2 n p hn hp,
   List.reverse_reverse p⟩

#print axioms sum_of_isPerm1ToN
#print axioms sum_odd_of_mod4
#print axioms endpoint_coprime_total
#print axioms no_bidir_coprime_perm_of_mod4
#print axioms no_bidir_coprime_perm_3_uncond
#print axioms rev_preserves_isPerm1ToN
#print axioms rev_preserves_bidir_coprime
#print axioms rev_ne_self_of_perm_ge2
#print axioms bidir_coprime_reversal_involution

end BidirCoprimeClosureAndSymmetry
