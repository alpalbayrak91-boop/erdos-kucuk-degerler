/-
  OeisA1157SigmaFracInjectivity.lean

  Target upstream open problem:
    google-deepmind/formal-conjectures — FormalConjectures/OEIS/1157.lean
    https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/1157.lean
    OEIS A001157 (sigma_2(n) = sum_{d|n} d^2): https://oeis.org/A001157
    Conjecture (Zhi-Wei Sun, Oct 15 2015):
      For each integer k >= 2, all fractional parts fract(sigma_k(n) / n^k) (n >= 1)
      are pairwise distinct.

  Scope — What IS proved in this file (Pure Init Lean 4, standard axioms only):
    1. sigma_ge_pow & sigma_lt_two_mul_pow:
       For all k >= 2 and n >= 1, n^k <= sigma_k(n) < 2 * n^k
       (equivalently, sigmaProper_k(n) < n^k).
       Consequently, the fractional part of sigma_k(n) / n^k is exactly
       sigmaProper_k(n) / n^k = (sigma_k(n) - n^k) / n^k.
    2. frac_eq_iff_ratio_eq:
       For all a >= 1, b >= 1, equality of fractional parts
       sigmaProper_k(a) / a^k = sigmaProper_k(b) / b^k is equivalent to
       sigma_k(a) * b^k = sigma_k(b) * a^k.
    3. dvd_strict_lt_ratio:
       Strict monotonicity along divisibility chains:
       if 1 <= a < b and a | b, then sigma_k(a) * b^k < sigma_k(b) * a^k
       (for all k >= 0). Hence no proper divisor/multiple pair can collide.
    4. prime_pow_sigma_mod_p:
       For any prime p, k >= 1, e >= 0: sigma_k(p^e) mod p = 1.
    5. prime_pow_globally_isolated & prime_pow_frac_globally_isolated:
       For any k >= 2, any prime p, any e >= 0, and ANY positive integer b >= 1:
       if sigmaProper_k(p^e) * b^k = sigmaProper_k(b) * (p^e)^k, then b = p^e.
       In particular, no positive integer b != p^e can ever share the same
       fractional part fract(sigma_k(n) / n^k) with any prime power p^e.
    6. prime_pow_ratio_injective:
       Corollary: the map p^e |-> fract(sigma_k(p^e) / (p^e)^k) is injective on
       all prime powers.

  Scope — What is NOT proved in this file:
    - The full open Zhi-Wei Sun conjecture for arbitrary pairs of composite
      integers (a, b) with at least two distinct prime factors each and neither
      dividing the other remains open and is NOT claimed to be proved here.
-/

namespace OeisA1157

/-- Sum of `f d` over all `1 <= d <= s` such that `d | n`. -/
def sumDivUpTo (n : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => sumDivUpTo n f s + if (s + 1) ∣ n then f (s + 1) else 0

/-- `sigma k n = sum_{d | n, 1 <= d <= n} d^k`. -/
def sigma (k n : Nat) : Nat :=
  sumDivUpTo n (fun d => d ^ k) n

/-- `sigmaProper k n = sum_{d | n, 1 <= d < n} d^k`. -/
def sigmaProper (k n : Nat) : Nat :=
  sumDivUpTo n (fun d => d ^ k) (n - 1)

/-- Complementary sum `sum_{m | n, 1 <= m <= n} (n / m)^k`. -/
def sigmaComp (k n : Nat) : Nat :=
  sumDivUpTo n (fun m => (n / m) ^ k) n

/-- List of all divisors of `n` in `{1, ..., s}` in ascending order. -/
def divsUpTo (n : Nat) : Nat → List Nat
  | 0 => []
  | s + 1 => divsUpTo n s ++ if (s + 1) ∣ n then [s + 1] else []

/-- Sum of `f x` over a list of natural numbers. -/
def listSum (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

/-- Elementary helper: `A * B + B = (A + 1) * B`. -/
private theorem add_one_mul_eq (A B : Nat) : A * B + B = (A + 1) * B := by
  rw [Nat.add_mul, Nat.one_mul]

theorem listSum_append (f : Nat → Nat) : ∀ xs ys : List Nat,
    listSum f (xs ++ ys) = listSum f xs + listSum f ys
  | [], ys => by simp [listSum]
  | x :: xs, ys => by
    simp only [List.cons_append, listSum, listSum_append f xs ys, Nat.add_assoc]

theorem sumDivUpTo_eq_listSum (n : Nat) (f : Nat → Nat) : ∀ s : Nat,
    sumDivUpTo n f s = listSum f (divsUpTo n s)
  | 0 => rfl
  | s + 1 => by
    simp only [sumDivUpTo, divsUpTo, listSum_append, sumDivUpTo_eq_listSum n f s]
    split <;> simp [listSum]

theorem mem_divsUpTo_iff (n : Nat) : ∀ s d : Nat,
    d ∈ divsUpTo n s ↔ 1 ≤ d ∧ d ≤ s ∧ d ∣ n
  | 0, d => by
    simp only [divsUpTo, List.not_mem_nil, false_iff]
    omega
  | s + 1, d => by
    simp only [divsUpTo, List.mem_append, mem_divsUpTo_iff n s d]
    split
    · rename_i hdvd
      simp only [List.mem_singleton]
      constructor
      · rintro (⟨h1, h2, h3⟩ | rfl)
        · exact ⟨h1, by omega, h3⟩
        · exact ⟨by omega, by omega, hdvd⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases heq : d = s + 1
        · exact Or.inr heq
        · exact Or.inl ⟨h1, by omega, h3⟩
    · rename_i hndvd
      simp only [List.not_mem_nil, or_false]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        by_cases heq : d = s + 1
        · subst heq; exact absurd h3 hndvd
        · exact ⟨h1, by omega, h3⟩

/-- Erase first occurrence of `a` from a list of `Nat`. -/
def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseNat a xs

theorem listSum_eraseNat (f : Nat → Nat) (a : Nat) : ∀ xs : List Nat,
    a ∈ xs → listSum f xs = f a + listSum f (eraseNat a xs)
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [eraseNat]
    by_cases hxa : x = a
    · subst hxa; simp [listSum]
    · simp only [hxa, ite_false, listSum]
      have hmem : a ∈ xs := by
        rcases List.mem_cons.mp h with rfl | hm
        · exact absurd rfl hxa
        · exact hm
      rw [listSum_eraseNat f a xs hmem]
      omega

theorem mem_eraseNat_of_ne {a x : Nat} : ∀ {xs : List Nat},
    x ∈ xs → x ≠ a → x ∈ eraseNat a xs
  | [], h, _ => nomatch h
  | y :: ys, h, hne => by
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya
      simp only [ite_true]
      rcases List.mem_cons.mp h with rfl | hm
      · exact absurd rfl hne
      · exact hm
    · simp only [hya, ite_false, List.mem_cons]
      rcases List.mem_cons.mp h with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (mem_eraseNat_of_ne hm hne)

theorem mem_of_mem_eraseNat {a x : Nat} : ∀ {xs : List Nat},
    x ∈ eraseNat a xs → x ∈ xs
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [eraseNat] at h
    split at h
    · exact List.mem_cons_of_mem y h
    · rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (mem_of_mem_eraseNat hm)

/-- No-duplicate predicate for lists of `Nat`. -/
inductive NoDup : List Nat → Prop
  | nil : NoDup []
  | cons {x xs} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem noDup_append_singleton {xs : List Nat} {a : Nat}
    (hnd : NoDup xs) (hna : a ∉ xs) : NoDup (xs ++ [a]) := by
  induction hnd with
  | nil => exact NoDup.cons (by simp) NoDup.nil
  | cons hnotin _ ih =>
    simp only [List.cons_append]
    apply NoDup.cons
    · intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hnotin h1
      · simp only [List.mem_singleton] at h2
        subst h2
        exact hna List.mem_cons_self
    · exact ih (fun hm => hna (List.mem_cons_of_mem _ hm))

theorem noDup_divsUpTo (n : Nat) : ∀ s : Nat, NoDup (divsUpTo n s)
  | 0 => NoDup.nil
  | s + 1 => by
    simp only [divsUpTo]
    split
    · apply noDup_append_singleton (noDup_divsUpTo n s)
      intro hm
      have := (mem_divsUpTo_iff n s (s + 1)).mp hm
      omega
    · simpa using noDup_divsUpTo n s

theorem not_mem_eraseNat_self {a : Nat} : ∀ {xs : List Nat},
    NoDup xs → a ∉ eraseNat a xs
  | [], _ => by simp [eraseNat]
  | y :: ys, NoDup.cons hny hnd => by
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya; simp [hny]
    · simp only [hya, ite_false, List.mem_cons, not_or]
      exact ⟨fun h => hya h.symm, not_mem_eraseNat_self hnd⟩

theorem noDup_eraseNat {a : Nat} : ∀ {xs : List Nat},
    NoDup xs → NoDup (eraseNat a xs)
  | [], _ => NoDup.nil
  | y :: ys, NoDup.cons hny hnd => by
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya; simpa using hnd
    · simp only [hya, ite_false]
      exact NoDup.cons (fun hm => hny (mem_of_mem_eraseNat hm)) (noDup_eraseNat hnd)

theorem length_eraseNat {a : Nat} : ∀ {xs : List Nat},
    a ∈ xs → (eraseNat a xs).length + 1 = xs.length
  | [], h => nomatch h
  | y :: ys, h => by
    simp only [eraseNat]
    by_cases hya : y = a
    · subst hya; simp
    · simp only [hya, ite_false, List.length_cons]
      have hm : a ∈ ys := by
        rcases List.mem_cons.mp h with rfl | hm
        · exact absurd rfl hya
        · exact hm
      have := length_eraseNat hm
      omega

/-- Two duplicate-free lists with the same elements have the same `listSum`. -/
theorem listSum_eq_of_same_elems (f : Nat → Nat) :
    ∀ xs ys : List Nat, NoDup xs → NoDup ys →
      (∀ z, z ∈ xs ↔ z ∈ ys) → listSum f xs = listSum f ys
  | [], ys, _, _, hiff => by
    cases ys with
    | nil => rfl
    | cons y _ =>
      have := (hiff y).mpr List.mem_cons_self
      exact absurd this (by simp)
  | x :: xs, ys, NoDup.cons hnx hndxs, hndys, hiff => by
    have hxys : x ∈ ys := (hiff x).mp List.mem_cons_self
    rw [listSum, listSum_eraseNat f x ys hxys]
    have hsub := listSum_eq_of_same_elems f xs (eraseNat x ys) hndxs (noDup_eraseNat hndys) (by
      intro z
      constructor
      · intro hzx
        have hzne : z ≠ x := fun h => by subst h; exact hnx hzx
        exact mem_eraseNat_of_ne ((hiff z).mp (List.mem_cons_of_mem x hzx)) hzne
      · intro hze
        have hzy : z ∈ ys := mem_of_mem_eraseNat hze
        have hzne : z ≠ x := fun h => by subst h; exact not_mem_eraseNat_self hndys hze
        rcases List.mem_cons.mp ((hiff z).mpr hzy) with rfl | hm
        · exact absurd rfl hzne
        · exact hm)
    omega

theorem listSum_map (f g : Nat → Nat) : ∀ xs : List Nat,
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, listSum, listSum_map f g xs]

theorem noDup_map_of_inj {g : Nat → Nat} : ∀ {xs : List Nat},
    NoDup xs → (∀ x y, x ∈ xs → y ∈ xs → g x = g y → x = y) → NoDup (xs.map g)
  | [], _, _ => NoDup.nil
  | x :: xs, NoDup.cons hnx hnd, hinj => by
    simp only [List.map_cons]
    apply NoDup.cons
    · intro hm
      rcases List.mem_map.mp hm with ⟨y, hyxs, hgy⟩
      have hxy : y = x := hinj y x (List.mem_cons_of_mem x hyxs) List.mem_cons_self hgy
      subst hxy
      exact hnx hyxs
    · exact noDup_map_of_inj hnd (fun a b ha hb =>
        hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))

theorem div_dvd_of_dvd {n d : Nat} (hdvd : d ∣ n) : (n / d) ∣ n := by
  rcases hdvd with ⟨q, rfl⟩
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hq : d * q / d = q := Nat.mul_div_right q (Nat.pos_of_ne_zero hd0)
    rw [hq]
    exact ⟨d, Nat.mul_comm d q⟩

theorem div_div_eq_self_of_dvd {n d : Nat} (hn : n ≥ 1) (hdvd : d ∣ n) :
    n / (n / d) = d := by
  rcases hdvd with ⟨q, hq⟩
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0; simp at hq; omega
    · exact Nat.pos_of_ne_zero h0
  have hq_pos : 0 < q := by
    by_cases h0 : q = 0
    · subst h0; simp at hq; omega
    · exact Nat.pos_of_ne_zero h0
  have h1 : n / d = q := by rw [hq]; exact Nat.mul_div_right q hd_pos
  rw [h1, hq, Nat.mul_comm d q]
  exact Nat.mul_div_right d hq_pos

theorem div_pos_of_dvd {n d : Nat} (hn : n ≥ 1) (hdvd : d ∣ n) : 1 ≤ n / d := by
  rcases hdvd with ⟨q, hq⟩
  have hd_pos : 0 < d := by
    by_cases h0 : d = 0
    · subst h0; simp at hq; omega
    · exact Nat.pos_of_ne_zero h0
  have hq_pos : 0 < q := by
    by_cases h0 : q = 0
    · subst h0; simp at hq; omega
    · exact Nat.pos_of_ne_zero h0
  have h1 : n / d = q := by rw [hq]; exact Nat.mul_div_right q hd_pos
  omega

/-- Bijection `d |-> n / d` gives `sigma k n = sigmaComp k n` for `n >= 1`. -/
theorem sigma_eq_sigmaComp (k n : Nat) (hn : n ≥ 1) :
    sigma k n = sigmaComp k n := by
  unfold sigma sigmaComp
  rw [sumDivUpTo_eq_listSum, sumDivUpTo_eq_listSum]
  change listSum (fun d => d ^ k) (divsUpTo n n) =
    listSum (fun m => (fun d => d ^ k) (n / m)) (divsUpTo n n)
  rw [← listSum_map (fun d => d ^ k) (fun m => n / m) (divsUpTo n n)]
  apply listSum_eq_of_same_elems (fun d => d ^ k) (divsUpTo n n)
    ((divsUpTo n n).map (fun m => n / m)) (noDup_divsUpTo n n)
  · apply noDup_map_of_inj (noDup_divsUpTo n n)
    intro x y hx hy hxy
    have hxd : x ∣ n := ((mem_divsUpTo_iff n n x).mp hx).2.2
    have hyd : y ∣ n := ((mem_divsUpTo_iff n n y).mp hy).2.2
    have h1 := div_div_eq_self_of_dvd hn hxd
    have h2 := div_div_eq_self_of_dvd hn hyd
    rw [← h1, hxy, h2]
  · intro z
    constructor
    · intro hz
      have hzd : z ∣ n := ((mem_divsUpTo_iff n n z).mp hz).2.2
      apply List.mem_map.mpr
      refine ⟨n / z, ?_, div_div_eq_self_of_dvd hn hzd⟩
      exact (mem_divsUpTo_iff n n (n / z)).mpr
        ⟨div_pos_of_dvd hn hzd, Nat.div_le_self n z, div_dvd_of_dvd hzd⟩
    · intro hz
      rcases List.mem_map.mp hz with ⟨m, hm, rfl⟩
      have hmd : m ∣ n := ((mem_divsUpTo_iff n n m).mp hm).2.2
      exact (mem_divsUpTo_iff n n (n / m)).mpr
        ⟨div_pos_of_dvd hn hmd, Nat.div_le_self n m, div_dvd_of_dvd hmd⟩

/-- Decomposition `sigma k n = sigmaProper k n + n ^ k` for `n >= 1`. -/
theorem sigma_eq_sigmaProper_add (k n : Nat) (hn : n ≥ 1) :
    sigma k n = sigmaProper k n + n ^ k := by
  unfold sigma sigmaProper
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel, sumDivUpTo, Nat.dvd_refl, ite_true]

/-- Lower bound: `n ^ k <= sigma k n` for `n >= 1`. -/
theorem sigma_ge_pow (k n : Nat) (hn : n ≥ 1) : n ^ k ≤ sigma k n := by
  rw [sigma_eq_sigmaProper_add k n hn]
  omega

/-- Auxiliary telescoping sum `sum_{m=2}^{s} (n / m)^2`. -/
def sumInvSq (n : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | s + 2 => sumInvSq n (s + 1) + (n / (s + 2)) ^ 2

/-- Elementary telescoping inequality: `(s + 1) * sumInvSq n (s + 1) <= s * n ^ 2`. -/
theorem mul_sumInvSq_le (n : Nat) : ∀ s : Nat,
    (s + 1) * sumInvSq n (s + 1) ≤ s * n ^ 2
  | 0 => by simp [sumInvSq]
  | s + 1 => by
    have ih := mul_sumInvSq_le n s
    have hdiv : (s + 2) * (n / (s + 2)) ≤ n := Nat.mul_div_le n (s + 2)
    have hsq : (s + 2) * (s + 2) * (n / (s + 2)) ^ 2 ≤ n ^ 2 := by
      have hmul := Nat.mul_le_mul hdiv hdiv
      have hrew : ((s + 2) * (n / (s + 2))) * ((s + 2) * (n / (s + 2))) =
          (s + 2) * (s + 2) * (n / (s + 2)) ^ 2 := by
        rw [Nat.pow_two]
        ac_rfl
      rw [hrew, ← Nat.pow_two n] at hmul
      exact hmul
    have hterm : (s + 1) * (s + 2) * (n / (s + 2)) ^ 2 ≤ n ^ 2 := by
      have h1 : (s + 1) * (s + 2) ≤ (s + 2) * (s + 2) :=
        Nat.mul_le_mul_right (s + 2) (Nat.le_succ (s + 1))
      exact Nat.le_trans (Nat.mul_le_mul_right ((n / (s + 2)) ^ 2) h1) hsq
    have hih2 : (s + 2) * ((s + 1) * sumInvSq n (s + 1)) ≤ (s + 2) * (s * n ^ 2) :=
      Nat.mul_le_mul_left (s + 2) ih
    have hcomb : (s + 1) * ((s + 2) * sumInvSq n (s + 2)) ≤
        (s + 1) * ((s + 1) * n ^ 2) := by
      simp only [sumInvSq]
      have hL : (s + 1) * ((s + 2) * (sumInvSq n (s + 1) + (n / (s + 2)) ^ 2)) =
          (s + 2) * ((s + 1) * sumInvSq n (s + 1)) +
          (s + 1) * (s + 2) * (n / (s + 2)) ^ 2 := by
        rw [Nat.mul_add, Nat.mul_add]
        have h1 : (s + 1) * ((s + 2) * sumInvSq n (s + 1)) =
            (s + 2) * ((s + 1) * sumInvSq n (s + 1)) := by ac_rfl
        have h2 : (s + 1) * ((s + 2) * (n / (s + 2)) ^ 2) =
            (s + 1) * (s + 2) * (n / (s + 2)) ^ 2 := by ac_rfl
        rw [h1, h2]
      have hR : (s + 2) * (s * n ^ 2) + n ^ 2 = (s + 1) * ((s + 1) * n ^ 2) := by
        have h1 : (s + 2) * (s * n ^ 2) = ((s + 2) * s) * n ^ 2 := by ac_rfl
        rw [h1, add_one_mul_eq]
        have h2 : (s + 2) * s + 1 = (s + 1) * (s + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        rw [h2, Nat.mul_assoc]
      rw [hL, ← hR]
      exact Nat.add_le_add hih2 hterm
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.succ_pos s)

/-- `sigmaComp 2 n` is bounded by `n ^ 2 + sumInvSq n n`. -/
theorem sumDivUpTo_comp2_le (n : Nat) (hn : n ≥ 1) : ∀ s : Nat,
    s ≥ 1 → sumDivUpTo n (fun m => (n / m) ^ 2) s ≤ n ^ 2 + sumInvSq n s
  | 0, h => by omega
  | 1, _ => by
    simp only [sumDivUpTo, sumInvSq, Nat.one_dvd, ite_true, Nat.div_one, Nat.zero_add, Nat.add_zero]
    exact Nat.le_refl _
  | s + 2, _ => by
    have ih := sumDivUpTo_comp2_le n hn (s + 1) (by omega)
    change sumDivUpTo n (fun m => (n / m) ^ 2) (s + 1) +
        (if (s + 2) ∣ n then (n / (s + 2)) ^ 2 else 0) ≤
      n ^ 2 + (sumInvSq n (s + 1) + (n / (s + 2)) ^ 2)
    split <;> omega

/-- For `k = 2` and all `n >= 1`, `sigmaProper 2 n < n ^ 2`. -/
theorem sigmaProper_two_lt (n : Nat) (hn : n ≥ 1) : sigmaProper 2 n < n ^ 2 := by
  have h1 : sigma 2 n = sigmaProper 2 n + n ^ 2 := sigma_eq_sigmaProper_add 2 n hn
  have h2 : sigma 2 n = sigmaComp 2 n := sigma_eq_sigmaComp 2 n hn
  have h3 : sigmaComp 2 n ≤ n ^ 2 + sumInvSq n n := sumDivUpTo_comp2_le n hn n hn
  have h4 : sigmaProper 2 n ≤ sumInvSq n n := by omega
  cases n with
  | zero => omega
  | succ m =>
    have h5 : (m + 1) * sumInvSq (m + 1) (m + 1) ≤ m * (m + 1) ^ 2 :=
      mul_sumInvSq_le (m + 1) m
    have h6 : m * (m + 1) ^ 2 < (m + 1) * (m + 1) ^ 2 := by
      have hpos : 0 < (m + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos m)
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) hpos
    have h7 : sumInvSq (m + 1) (m + 1) < (m + 1) ^ 2 :=
      Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h5 h6)
    exact Nat.lt_of_le_of_lt h4 h7

/-- Monotonicity of `sigmaProper k n / n^k` in `k`: for `k >= 2`,
    `sigmaProper k n * n^2 <= sigmaProper 2 n * n^k`. -/
theorem sigmaProper_mono_k (k n : Nat) (hk : k ≥ 2) :
    ∀ s : Nat, s ≤ n →
      sumDivUpTo n (fun d => d ^ k) s * n ^ 2 ≤ sumDivUpTo n (fun d => d ^ 2) s * n ^ k
  | 0, _ => by simp [sumDivUpTo]
  | s + 1, hs => by
    have ih := sigmaProper_mono_k k n hk s (by omega)
    change (sumDivUpTo n (fun d => d ^ k) s + if (s + 1) ∣ n then (s + 1) ^ k else 0) * n ^ 2 ≤
      (sumDivUpTo n (fun d => d ^ 2) s + if (s + 1) ∣ n then (s + 1) ^ 2 else 0) * n ^ k
    rw [Nat.add_mul, Nat.add_mul]
    apply Nat.add_le_add ih
    split
    · have hk' : k = 2 + (k - 2) := by omega
      rw [hk', Nat.pow_add, Nat.pow_add]
      have hpow : (s + 1) ^ (k - 2) ≤ n ^ (k - 2) := Nat.pow_le_pow_left hs (k - 2)
      have h1 : (s + 1) ^ 2 * (s + 1) ^ (k - 2) * n ^ 2 =
          ((s + 1) ^ 2 * n ^ 2) * (s + 1) ^ (k - 2) := by ac_rfl
      have h2 : (s + 1) ^ 2 * (n ^ 2 * n ^ (k - 2)) =
          ((s + 1) ^ 2 * n ^ 2) * n ^ (k - 2) := by ac_rfl
      rw [h1, h2]
      exact Nat.mul_le_mul_left _ hpow
    · simp

/-- Theorem 1: For all `k >= 2` and `n >= 1`, `sigmaProper k n < n ^ k`. -/
theorem sigmaProper_lt_pow (k n : Nat) (hk : k ≥ 2) (hn : n ≥ 1) :
    sigmaProper k n < n ^ k := by
  have hmono : sigmaProper k n * n ^ 2 ≤ sigmaProper 2 n * n ^ k :=
    sigmaProper_mono_k k n hk (n - 1) (Nat.sub_le n 1)
  have h2 : sigmaProper 2 n < n ^ 2 := sigmaProper_two_lt n hn
  have hnk : 0 < n ^ k := Nat.pow_pos (by omega)
  have hlt : sigmaProper 2 n * n ^ k < n ^ 2 * n ^ k :=
    Nat.mul_lt_mul_of_pos_right h2 hnk
  have hlt2 : sigmaProper k n * n ^ 2 < n ^ k * n ^ 2 := by
    rw [Nat.mul_comm (n ^ k) (n ^ 2)]
    exact Nat.lt_of_le_of_lt hmono hlt
  exact Nat.lt_of_mul_lt_mul_right hlt2

/-- Corollary: For all `k >= 2` and `n >= 1`, `sigma k n < 2 * n ^ k`.
    Together with `sigma_ge_pow`, `floor(sigma_k(n) / n^k) = 1` and
    `fract(sigma_k(n) / n^k) = sigmaProper_k(n) / n^k`. -/
theorem sigma_lt_two_mul_pow (k n : Nat) (hk : k ≥ 2) (hn : n ≥ 1) :
    sigma k n < 2 * n ^ k := by
  rw [sigma_eq_sigmaProper_add k n hn]
  have h := sigmaProper_lt_pow k n hk hn
  omega

/-- Theorem 2: Equality of fractional parts is equivalent to equality of full ratios. -/
theorem frac_eq_iff_ratio_eq (k a b : Nat) (ha : a ≥ 1) (hb : b ≥ 1) :
    sigmaProper k a * b ^ k = sigmaProper k b * a ^ k ↔
    sigma k a * b ^ k = sigma k b * a ^ k := by
  rw [sigma_eq_sigmaProper_add k a ha, sigma_eq_sigmaProper_add k b hb]
  rw [Nat.add_mul, Nat.add_mul]
  have hcomm : a ^ k * b ^ k = b ^ k * a ^ k := Nat.mul_comm _ _
  rw [hcomm]
  constructor <;> intro h <;> omega

/-- Scaling helper for `sumDivUpTo`. -/
theorem sumDivUpTo_mul_left (n c : Nat) (f : Nat → Nat) : ∀ s : Nat,
    sumDivUpTo n (fun d => c * f d) s = c * sumDivUpTo n f s
  | 0 => by simp [sumDivUpTo]
  | s + 1 => by
    change sumDivUpTo n (fun d => c * f d) s + (if (s + 1) ∣ n then c * f (s + 1) else 0) =
      c * (sumDivUpTo n f s + if (s + 1) ∣ n then f (s + 1) else 0)
    rw [sumDivUpTo_mul_left n c f s, Nat.mul_add]
    split <;> simp

/-- Monotonicity of `sumDivUpTo` in its upper limit `s`. -/
theorem sumDivUpTo_mono (n : Nat) (f : Nat → Nat) : ∀ {a b : Nat},
    a ≤ b → sumDivUpTo n f a ≤ sumDivUpTo n f b
  | a, 0, h => by
    have : a = 0 := by omega
    subst this; exact Nat.le_refl 0
  | a, b + 1, h => by
    by_cases heq : a = b + 1
    · subst heq; exact Nat.le_refl _
    · have hle : a ≤ b := by omega
      have ih := sumDivUpTo_mono n f hle
      change sumDivUpTo n f a ≤ sumDivUpTo n f b + if (b + 1) ∣ n then f (b + 1) else 0
      omega

/-- For `q >= 2` and `s >= 1`, `1` is a divisor of `q * a` strictly below `q * 1 >= 2`,
    so `1 + sum_{d|a, 1<=d<=s} (q*d)^k <= sum_{e|q*a, 1<=e<=q*s} e^k`. -/
theorem one_add_sumDivUpTo_scaled_le (a q k : Nat) (hq : q ≥ 2) : ∀ s : Nat,
    s ≥ 1 →
      1 + sumDivUpTo a (fun d => (q * d) ^ k) s ≤ sumDivUpTo (q * a) (fun e => e ^ k) (q * s)
  | 0, h => by omega
  | 1, _ => by
    have hq1 : q * 1 = q := Nat.mul_one q
    rw [hq1]
    have h1_le : 1 ≤ q - 1 := by omega
    have hstep1 : 1 ≤ sumDivUpTo (q * a) (fun e => e ^ k) (q - 1) := by
      calc 1 = sumDivUpTo (q * a) (fun e => e ^ k) 1 := by
            simp [sumDivUpTo, Nat.one_dvd]
        _ ≤ sumDivUpTo (q * a) (fun e => e ^ k) (q - 1) :=
            sumDivUpTo_mono (q * a) (fun e => e ^ k) h1_le
    have hlast : sumDivUpTo (q * a) (fun e => e ^ k) q =
        sumDivUpTo (q * a) (fun e => e ^ k) (q - 1) + if q ∣ q * a then q ^ k else 0 := by
      cases q with
      | zero => omega
      | succ m => simp [sumDivUpTo]
    rw [hlast]
    have hqdvd : q ∣ q * a := ⟨a, rfl⟩
    simp only [hqdvd, ite_true]
    change 1 + (0 + if 1 ∣ a then (q * 1) ^ k else 0) ≤ _
    simp only [Nat.one_dvd, ite_true, Nat.mul_one, Nat.zero_add]
    omega
  | s + 2, _ => by
    have ih := one_add_sumDivUpTo_scaled_le a q k hq (s + 1) (by omega)
    have hqadd : q * (s + 2) = q * (s + 1) + q := Nat.mul_succ q (s + 1)
    have hqs_lt : q * (s + 1) ≤ q * (s + 2) - 1 := by omega
    have hmono := sumDivUpTo_mono (q * a) (fun e => e ^ k) hqs_lt
    have hlast : sumDivUpTo (q * a) (fun e => e ^ k) (q * (s + 2)) =
        sumDivUpTo (q * a) (fun e => e ^ k) (q * (s + 2) - 1) +
        if q * (s + 2) ∣ q * a then (q * (s + 2)) ^ k else 0 := by
      have hpos : q * (s + 2) ≥ 1 := by
        have : q * (s + 2) ≥ 2 * 2 := Nat.mul_le_mul hq (by omega)
        omega
      cases hval : q * (s + 2) with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel, sumDivUpTo]
    change 1 + (sumDivUpTo a (fun d => (q * d) ^ k) (s + 1) +
        if (s + 2) ∣ a then (q * (s + 2)) ^ k else 0) ≤ _
    rw [hlast]
    by_cases hd : (s + 2) ∣ a
    · have hqd : q * (s + 2) ∣ q * a := Nat.mul_dvd_mul_left q hd
      simp only [hd, hqd, ite_true]
      omega
    · simp only [hd, ite_false]
      omega

/-- Theorem 3: Strict monotonicity along divisibility chains.
    If `1 <= a < b` and `a | b`, then `sigma k a * b^k < sigma k b * a^k`. -/
theorem dvd_strict_lt_ratio (k a b : Nat) (ha : a ≥ 1) (hdvd : a ∣ b) (hlt : a < b) :
    sigma k a * b ^ k < sigma k b * a ^ k := by
  rcases hdvd with ⟨q, rfl⟩
  have hq : q ≥ 2 := by
    by_cases h0 : q = 0
    · subst h0; simp at hlt
    · by_cases h1 : q = 1
      · subst h1; simp at hlt
      · omega
  have hcomm : a * q = q * a := Nat.mul_comm a q
  rw [hcomm]
  have hscale : sigma k a * q ^ k = sumDivUpTo a (fun d => (q * d) ^ k) a := by
    unfold sigma
    rw [Nat.mul_comm (sumDivUpTo a (fun d => d ^ k) a) (q ^ k)]
    rw [← sumDivUpTo_mul_left a (q ^ k) (fun d => d ^ k) a]
    have hfun : (fun d => q ^ k * d ^ k) = (fun d => (q * d) ^ k) := by
      funext d
      exact (Nat.mul_pow q d k).symm
    rw [hfun]
  have hstrict : 1 + sigma k a * q ^ k ≤ sigma k (q * a) := by
    rw [hscale]
    exact one_add_sumDivUpTo_scaled_le a q k hq a ha
  have hlt1 : sigma k a * q ^ k < sigma k (q * a) := by omega
  have hapos : 0 < a ^ k := Nat.pow_pos (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hlt1 hapos
  have hrew : sigma k a * q ^ k * a ^ k = sigma k a * (q * a) ^ k := by
    rw [Nat.mul_assoc, ← Nat.mul_pow]
  rw [hrew] at hmul
  exact hmul

/-- Primality predicate in Pure Init. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma in Pure Init via `Nat.gcd`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hg with h1 | hp'
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem prime_dvd_of_dvd_pow {p a : Nat} (hp : IsPrime p) :
    ∀ k : Nat, p ∣ a ^ k → p ∣ a
  | 0, h => by
    simp only [Nat.pow_zero] at h
    have : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1
    omega
  | k + 1, h => by
    rw [Nat.pow_succ] at h
    rcases prime_dvd_mul hp h with h1 | h2
    · exact prime_dvd_of_dvd_pow hp k h1
    · exact h2

/-- Any divisor `d > 1` of `p ^ e` is divisible by `p`. -/
theorem dvd_prime_pow_imp_dvd {p : Nat} (hp : IsPrime p) :
    ∀ e d : Nat, d ∣ p ^ e → d > 1 → p ∣ d
  | 0, d, hd, hgt => by
    simp only [Nat.pow_zero] at hd
    have : d ≤ 1 := Nat.le_of_dvd (by omega) hd
    omega
  | e + 1, d, hd, hgt => by
    have hg : Nat.gcd p d ∣ p := Nat.gcd_dvd_left p d
    rcases hp.2 (Nat.gcd p d) hg with h1 | hp'
    · have hcop : Nat.Coprime d p := Nat.Coprime.symm h1
      rw [Nat.pow_succ] at hd
      have hd' : d ∣ p ^ e := hcop.dvd_of_dvd_mul_right hd
      exact dvd_prime_pow_imp_dvd hp e d hd' hgt
    · rw [← hp']
      exact Nat.gcd_dvd_right p d

/-- Helper: `sumDivUpTo (p^e) (fun d => d^k) s % p = 1` for all `s >= 1`. -/
theorem sumDivUpTo_prime_pow_mod_p {p : Nat} (hp : IsPrime p) (k e : Nat) (hk : k ≥ 1) :
    ∀ s : Nat, s ≥ 1 → sumDivUpTo (p ^ e) (fun d => d ^ k) s % p = 1
  | 0, h => by omega
  | 1, _ => by
    have hp2 := hp.1
    simp only [sumDivUpTo, Nat.one_dvd, ite_true, Nat.one_pow, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  | s + 2, _ => by
    have ih := sumDivUpTo_prime_pow_mod_p hp k e hk (s + 1) (by omega)
    change (sumDivUpTo (p ^ e) (fun d => d ^ k) (s + 1) +
        if (s + 2) ∣ p ^ e then (s + 2) ^ k else 0) % p = 1
    by_cases hd : (s + 2) ∣ p ^ e
    · simp only [hd, ite_true]
      have hpd : p ∣ s + 2 := dvd_prime_pow_imp_dvd hp e (s + 2) hd (by omega)
      have hpk : p ∣ (s + 2) ^ k := by
        cases k with
        | zero => omega
        | succ m =>
          rw [Nat.pow_succ]
          exact Nat.dvd_trans hpd (Nat.dvd_mul_left (s + 2) ((s + 2) ^ m))
      rcases hpk with ⟨t, ht⟩
      rw [ht, Nat.add_mul_mod_self_left, ih]
    · simp only [hd, ite_false, Nat.add_zero]
      exact ih

/-- Theorem 4: For any prime `p`, `k >= 1`, `e >= 0`, `sigma k (p^e) % p = 1`. -/
theorem prime_pow_sigma_mod_p {p : Nat} (hp : IsPrime p) (k e : Nat) (hk : k ≥ 1) :
    sigma k (p ^ e) % p = 1 := by
  unfold sigma
  have hpos : p ^ e ≥ 1 := Nat.pow_pos (by have := hp.1; omega)
  exact sumDivUpTo_prime_pow_mod_p hp k e hk (p ^ e) hpos

theorem coprime_of_mod_eq_one {p m : Nat} (hp : IsPrime p) (hmod : m % p = 1) :
    Nat.Coprime m p := by
  have hndvd : ¬ (p ∣ m) := by
    intro ⟨t, ht⟩
    rw [ht, Nat.mul_mod_right] at hmod
    omega
  have hg : Nat.gcd m p ∣ p := Nat.gcd_dvd_right m p
  rcases hp.2 (Nat.gcd m p) hg with h1 | hp'
  · exact h1
  · exfalso
    apply hndvd
    rw [← hp']
    exact Nat.gcd_dvd_left m p

/-- If `p` is prime, `k >= 1`, and `(p^e)^k | b^k`, then `p^e | b`. -/
theorem prime_pow_dvd_of_pow_dvd_pow {p : Nat} (hp : IsPrime p) (k : Nat) (hk : k ≥ 1) :
    ∀ e b : Nat, (p ^ e) ^ k ∣ b ^ k → p ^ e ∣ b
  | 0, b, _ => by simp
  | e + 1, b, h => by
    have hpe_pos : 0 < p ^ k := Nat.pow_pos (by have := hp.1; omega)
    have hpdvd_bk : p ∣ b ^ k := by
      have hp_dvd_lhs : p ∣ (p ^ (e + 1)) ^ k := by
        have h1 : p ∣ p ^ (e + 1) := by
          rw [Nat.pow_succ]; exact Nat.dvd_mul_left p (p ^ e)
        cases k with
        | zero => omega
        | succ m =>
          rw [Nat.pow_succ]
          exact Nat.dvd_trans h1 (Nat.dvd_mul_left (p ^ (e + 1)) ((p ^ (e + 1)) ^ m))
      exact Nat.dvd_trans hp_dvd_lhs h
    have hpb : p ∣ b := prime_dvd_of_dvd_pow hp k hpdvd_bk
    rcases hpb with ⟨b', rfl⟩
    have hrew : (p ^ (e + 1)) ^ k = (p ^ e) ^ k * p ^ k := by
      rw [Nat.pow_succ, Nat.mul_pow]
    have hrew2 : (p * b') ^ k = b' ^ k * p ^ k := by
      rw [Nat.mul_pow, Nat.mul_comm]
    rw [hrew, hrew2] at h
    rcases h with ⟨q, hq⟩
    have hq' : b' ^ k = (p ^ e) ^ k * q := by
      have hmul : b' ^ k * p ^ k = ((p ^ e) ^ k * q) * p ^ k := by
        calc b' ^ k * p ^ k = (p ^ e) ^ k * p ^ k * q := hq
          _ = ((p ^ e) ^ k * q) * p ^ k := by ac_rfl
      exact Nat.eq_of_mul_eq_mul_right hpe_pos hmul
    have hih : p ^ e ∣ b' := prime_pow_dvd_of_pow_dvd_pow hp k hk e b' ⟨q, hq'⟩
    rcases hih with ⟨c, rfl⟩
    exact ⟨c, by rw [Nat.pow_succ]; ac_rfl⟩

/-- Theorem 5 (Main Result): Every prime power `p^e` is globally isolated
    in the fiber of `n |-> sigma_k(n) / n^k` (and hence `n |-> fract(sigma_k(n) / n^k)`
    for `k >= 2`) over ALL positive integers `b >= 1`. -/
theorem prime_pow_globally_isolated {p : Nat} (hp : IsPrime p) (k e b : Nat)
    (hk : k ≥ 1) (hb : b ≥ 1)
    (heq : sigma k (p ^ e) * b ^ k = sigma k b * (p ^ e) ^ k) :
    b = p ^ e := by
  have hmod : sigma k (p ^ e) % p = 1 := prime_pow_sigma_mod_p hp k e hk
  have hcop_p : Nat.Coprime (sigma k (p ^ e)) p := coprime_of_mod_eq_one hp hmod
  have hcop_pk : Nat.Coprime (sigma k (p ^ e)) ((p ^ e) ^ k) :=
    (hcop_p.pow_right e).pow_right k
  have hdvd_prod : (p ^ e) ^ k ∣ sigma k (p ^ e) * b ^ k :=
    ⟨sigma k b, by rw [heq, Nat.mul_comm]⟩
  have hdvd_bk : (p ^ e) ^ k ∣ b ^ k :=
    (Nat.Coprime.symm hcop_pk).dvd_of_dvd_mul_left hdvd_prod
  have hdvd_b : p ^ e ∣ b := prime_pow_dvd_of_pow_dvd_pow hp k hk e b hdvd_bk
  have hpe_pos : p ^ e ≥ 1 := Nat.pow_pos (by have := hp.1; omega)
  have hle : p ^ e ≤ b := Nat.le_of_dvd (by omega) hdvd_b
  by_cases hlt : p ^ e < b
  · have hstrict := dvd_strict_lt_ratio k (p ^ e) b hpe_pos hdvd_b hlt
    omega
  · omega

/-- Theorem 6 (Corollary): Fractional parts `fract(sigma_k(n) / n^k)` are globally
    isolated at every prime power `p^e` for all `k >= 2` and all `b >= 1`. -/
theorem prime_pow_frac_globally_isolated {p : Nat} (hp : IsPrime p) (k e b : Nat)
    (hk : k ≥ 2) (hb : b ≥ 1)
    (heq : sigmaProper k (p ^ e) * b ^ k = sigmaProper k b * (p ^ e) ^ k) :
    b = p ^ e := by
  have hpe_pos : p ^ e ≥ 1 := Nat.pow_pos (by have := hp.1; omega)
  have hratio : sigma k (p ^ e) * b ^ k = sigma k b * (p ^ e) ^ k :=
    (frac_eq_iff_ratio_eq k (p ^ e) b hpe_pos hb).mp heq
  exact prime_pow_globally_isolated hp k e b (by omega) hb hratio

/-- Theorem 7 (Corollary): Injectivity of `fract(sigma_k(n) / n^k)` on all prime powers. -/
theorem prime_pow_ratio_injective {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (k e f : Nat) (hk : k ≥ 2)
    (heq : sigmaProper k (p ^ e) * (q ^ f) ^ k = sigmaProper k (q ^ f) * (p ^ e) ^ k) :
    p ^ e = q ^ f := by
  have hqf_pos : q ^ f ≥ 1 := Nat.pow_pos (by have := hq.1; omega)
  exact (prime_pow_frac_globally_isolated hp k e (q ^ f) hk hqf_pos heq).symm

#print axioms sigma_ge_pow
#print axioms sigma_eq_sigmaComp
#print axioms sigmaProper_lt_pow
#print axioms sigma_lt_two_mul_pow
#print axioms frac_eq_iff_ratio_eq
#print axioms dvd_strict_lt_ratio
#print axioms prime_pow_sigma_mod_p
#print axioms prime_pow_globally_isolated
#print axioms prime_pow_frac_globally_isolated
#print axioms prime_pow_ratio_injective

end OeisA1157
