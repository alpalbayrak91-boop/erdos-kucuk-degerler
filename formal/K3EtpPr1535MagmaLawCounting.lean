/-!
  K3EtpPr1535MagmaLawCounting.lean
  Pure-Init Lean 4.36.0 (zero Mathlib imports, zero sorry).
  Related to teorth/equational_theories PR #1535 / Issue #184.

  PROVES (universally over all Nat):
  - burnside_z2_involution: For any involution f on {0, ..., n-1},
      2 * orbitCount n f = n + fixCount n f
    and its parity corollary (n + fixCount n f) % 2 = 0.
  - catalan_even_pos_mod_two: C_{2m+2} % 2 = 0 for all m : Nat.
  - catalan_odd_mod_two: C_{2m+1} % 2 = C_m % 2 for all m : Nat.
  - ordered_odd_order_even: C_{2m+2} * B is always even.
  - Finite consistency checks (exact unfolding via catalan_succ_eq): C_0..C_5 = [1,1,2,5,14,42].

  DOES NOT PROVE:
  - Does not construct the Mathlib Setoid/Quotient bijection on FreeMagma/MagmaLaw
    (which is already in upstream PR #1535 using Mathlib); proves the underlying
    Z_2 Burnside involution theorem and Catalan Segner parity theorems universally in pure Init.
-/

namespace K3EtpPr1535MagmaLawCounting

def sumRange : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat -> Nat) : sumRange 0 f = 0 := rfl
theorem sumRange_succ (n : Nat) (f : Nat -> Nat) : sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_const_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange_succ, ih]

theorem sumRange_const_one (n : Nat) : sumRange n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange_succ, ih]

theorem sumRange_congr {n : Nat} {f g : Nat -> Nat}
    (h : ∀ i, i < n -> f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_add (n : Nat) (f g : Nat -> Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    omega

theorem sumRange_split (a b : Nat) (f : Nat -> Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumRange_zero]
  | succ b ih => rw [← Nat.add_assoc, sumRange_succ, ih, sumRange_succ, Nat.add_assoc]

theorem sumRange_succ_left (n : Nat) (f : Nat -> Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [sumRange_succ, sumRange_zero, Nat.zero_add, Nat.add_zero]
  | succ n ih => rw [sumRange_succ, ih, sumRange_succ, Nat.add_assoc]

theorem sumRange_rev (n : Nat) (f : Nat -> Nat) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ_left, sumRange_succ]
    have h0 : (n + 1) - 1 - 0 = n := by omega
    rw [h0]
    have htail :
        sumRange n (fun i => f ((n + 1) - 1 - (i + 1))) =
        sumRange n (fun i => f (n - 1 - i)) := by
      apply sumRange_congr
      intro i _
      have hsub : (n + 1) - 1 - (i + 1) = n - 1 - i := by omega
      rw [hsub]
    rw [htail, ih, Nat.add_comm]

theorem sumRange_swap (m n : Nat) (g : Nat -> Nat -> Nat) :
    sumRange m (fun i => sumRange n (fun j => g i j)) =
    sumRange n (fun j => sumRange m (fun i => g i j)) := by
  induction m with
  | zero =>
    rw [sumRange_zero]
    induction n with
    | zero => rfl
    | succ n ihn => rw [sumRange_succ, ← ihn, sumRange_zero, Nat.add_zero]
  | succ m ihm =>
    rw [sumRange_succ, ihm, ← sumRange_add]
    apply sumRange_congr
    intro j _
    rw [sumRange_succ]

theorem sumRange_ite_eq (n a v : Nat) (ha : a < n) :
    sumRange n (fun x => if x = a then v else 0) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumRange_succ]
    by_cases h : n = a
    · subst h
      have hzero : sumRange n (fun x => if x = n then v else 0) = 0 := by
        have hcongr : sumRange n (fun x => if x = n then v else 0) = sumRange n (fun _ => 0) := by
          apply sumRange_congr
          intro x hx
          have hne : x ≠ n := by omega
          simp [hne]
        rw [hcongr, sumRange_const_zero]
      rw [hzero]; simp
    · rw [ih (by omega)]; simp [h]

def fixCount (n : Nat) (f : Nat -> Nat) : Nat :=
  sumRange n (fun i => if f i = i then 1 else 0)

def ltCount (n : Nat) (f : Nat -> Nat) : Nat :=
  sumRange n (fun i => if i < f i then 1 else 0)

def gtCount (n : Nat) (f : Nat -> Nat) : Nat :=
  sumRange n (fun i => if f i < i then 1 else 0)

def orbitCount (n : Nat) (f : Nat -> Nat) : Nat :=
  sumRange n (fun i => if i ≤ f i then 1 else 0)

private theorem nat_trichotomy_ind (a b : Nat) :
    (if b = a then 1 else 0) + (if a < b then 1 else 0) + (if b < a then 1 else 0) = 1 := by
  by_cases h1 : b = a
  · subst h1; simp
  · by_cases h2 : a < b
    · have h3 : ¬ (b < a) := by omega
      simp [h1, h2, h3]
    · have h3 : b < a := by omega
      simp [h1, h2, h3]

private theorem nat_le_ind (a b : Nat) :
    (if a ≤ b then 1 else 0) = (if b = a then 1 else 0) + (if a < b then 1 else 0) := by
  by_cases h1 : b = a
  · subst h1; simp
  · by_cases h2 : a < b
    · have hle : a ≤ b := by omega
      simp [h1, h2, hle]
    · have hnle : ¬ (a ≤ b) := by omega
      simp [h1, h2, hnle]

theorem count_trichotomy (n : Nat) (f : Nat -> Nat) :
    fixCount n f + ltCount n f + gtCount n f = n := by
  unfold fixCount ltCount gtCount
  rw [← sumRange_add, ← sumRange_add]
  rw [sumRange_congr (g := fun _ => 1) (fun i _ => nat_trichotomy_ind i (f i)), sumRange_const_one]

theorem orbitCount_eq_fix_add_lt (n : Nat) (f : Nat -> Nat) :
    orbitCount n f = fixCount n f + ltCount n f := by
  unfold orbitCount fixCount ltCount
  rw [← sumRange_add]
  exact sumRange_congr (fun i _ => nat_le_ind i (f i))

theorem ltCount_eq_gtCount_of_involution (n : Nat) (f : Nat -> Nat)
    (hbound : ∀ i, i < n -> f i < n)
    (hinv : ∀ i, i < n -> f (f i) = i) :
    ltCount n f = gtCount n f := by
  unfold ltCount gtCount
  have hL : sumRange n (fun i => if i < f i then 1 else 0) =
      sumRange n (fun i => sumRange n (fun j => if j = f i ∧ i < j then 1 else 0)) := by
    apply sumRange_congr
    intro i hi
    have hfi : f i < n := hbound i hi
    have hcongr :
        sumRange n (fun j => if j = f i ∧ i < j then 1 else 0) =
        sumRange n (fun j => if j = f i then (if i < f i then 1 else 0) else 0) := by
      apply sumRange_congr
      intro j _
      by_cases h : j = f i
      · subst h; simp
      · simp [h]
    rw [hcongr, sumRange_ite_eq n (f i) (if i < f i then 1 else 0) hfi]
  have hR : sumRange n (fun j => if f j < j then 1 else 0) =
      sumRange n (fun j => sumRange n (fun i => if i = f j ∧ i < j then 1 else 0)) := by
    apply sumRange_congr
    intro j hj
    have hfj : f j < n := hbound j hj
    have hcongr :
        sumRange n (fun i => if i = f j ∧ i < j then 1 else 0) =
        sumRange n (fun i => if i = f j then (if f j < j then 1 else 0) else 0) := by
      apply sumRange_congr
      intro i _
      by_cases h : i = f j
      · subst h; simp
      · simp [h]
    rw [hcongr, sumRange_ite_eq n (f j) (if f j < j then 1 else 0) hfj]
  rw [hL, hR, sumRange_swap]
  apply sumRange_congr
  intro j hj
  apply sumRange_congr
  intro i hi
  have hiff : (j = f i ∧ i < j) ↔ (i = f j ∧ i < j) := by
    constructor
    · rintro ⟨h, hlt⟩; exact ⟨by rw [h, hinv i hi], hlt⟩
    · rintro ⟨h, hlt⟩; exact ⟨by rw [h, hinv j hj], hlt⟩
  simp only [hiff]

theorem burnside_z2_involution (n : Nat) (f : Nat -> Nat)
    (hbound : ∀ i, i < n -> f i < n)
    (hinv : ∀ i, i < n -> f (f i) = i) :
    2 * orbitCount n f = n + fixCount n f := by
  have h1 := count_trichotomy n f
  have h2 := orbitCount_eq_fix_add_lt n f
  have h3 := ltCount_eq_gtCount_of_involution n f hbound hinv
  omega

theorem burnside_z2_parity (n : Nat) (f : Nat -> Nat)
    (hbound : ∀ i, i < n -> f i < n)
    (hinv : ∀ i, i < n -> f (f i) = i) :
    (n + fixCount n f) % 2 = 0 := by
  have h := burnside_z2_involution n f hbound hinv
  omega

def catalan : Nat -> Nat
  | 0 => 1
  | n + 1 => sumRange (n + 1) (fun k => if k ≤ n then catalan k * catalan (n - k) else 0)

theorem catalan_zero : catalan 0 = 1 := by
  simp [catalan]

theorem catalan_succ_eq (n : Nat) :
    catalan (n + 1) = sumRange (n + 1) (fun k => catalan k * catalan (n - k)) := by
  rw [catalan]
  apply sumRange_congr
  intro k hk
  have hle : k ≤ n := by omega
  simp [hle]

theorem catalan_even_pos_eq_two_mul (m : Nat) :
    catalan (2 * m + 2) = 2 * sumRange (m + 1) (fun k => catalan k * catalan (2 * m + 1 - k)) := by
  rw [catalan_succ_eq (2 * m + 1)]
  have hsplit : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by omega
  rw [hsplit, sumRange_split (m + 1) (m + 1)]
  have hrev :
      sumRange (m + 1) (fun i => catalan (m + 1 + i) * catalan (2 * m + 1 - (m + 1 + i))) =
      sumRange (m + 1) (fun k => catalan k * catalan (2 * m + 1 - k)) := by
    rw [← sumRange_rev (m + 1) (fun i => catalan (m + 1 + i) * catalan (2 * m + 1 - (m + 1 + i)))]
    apply sumRange_congr
    intro k hk
    have ha : m + 1 + (m + 1 - 1 - k) = 2 * m + 1 - k := by omega
    rw [ha]
    have hb : 2 * m + 1 - (2 * m + 1 - k) = k := by omega
    rw [hb, Nat.mul_comm]
  rw [hrev]
  omega

theorem catalan_even_pos_mod_two (m : Nat) : catalan (2 * m + 2) % 2 = 0 := by
  rw [catalan_even_pos_eq_two_mul m]
  omega

theorem catalan_odd_eq (m : Nat) :
    catalan (2 * m + 1) =
      2 * sumRange m (fun k => catalan k * catalan (2 * m - k)) + catalan m * catalan m := by
  rw [catalan_succ_eq (2 * m)]
  have h1 : 2 * m + 1 = m + (m + 1) := by omega
  rw [h1, sumRange_split m (m + 1), sumRange_succ_left]
  have hmid : catalan (m + 0) * catalan (2 * m - (m + 0)) = catalan m * catalan m := by
    have hm1 : m + 0 = m := by omega
    have hm2 : 2 * m - m = m := by omega
    rw [hm1, hm2]
  rw [hmid]
  have hrev :
      sumRange m (fun i => catalan (m + (i + 1)) * catalan (2 * m - (m + (i + 1)))) =
      sumRange m (fun k => catalan k * catalan (2 * m - k)) := by
    rw [← sumRange_rev m (fun i => catalan (m + (i + 1)) * catalan (2 * m - (m + (i + 1))))]
    apply sumRange_congr
    intro k hk
    have ha : m + (m - 1 - k + 1) = 2 * m - k := by omega
    rw [ha]
    have hb : 2 * m - (2 * m - k) = k := by omega
    rw [hb, Nat.mul_comm]
  rw [hrev]
  omega

theorem catalan_odd_mod_two (m : Nat) : catalan (2 * m + 1) % 2 = catalan m % 2 := by
  rw [catalan_odd_eq m]
  have hsq : (catalan m * catalan m) % 2 = catalan m % 2 := by
    rw [Nat.mul_mod]
    have hcases : catalan m % 2 = 0 ∨ catalan m % 2 = 1 := by omega
    cases hcases with
    | inl h0 => rw [h0]
    | inr h1 => rw [h1]
  omega

theorem ordered_odd_order_even (m B : Nat) : (catalan (2 * m + 2) * B) % 2 = 0 := by
  rw [Nat.mul_mod, catalan_even_pos_mod_two m]
  simp

theorem catalan_1 : catalan 1 = 1 := by rw [catalan_succ_eq 0]; simp [sumRange, catalan_zero]
theorem catalan_2 : catalan 2 = 2 := by rw [catalan_succ_eq 1]; simp [sumRange, catalan_zero, catalan_1]
theorem catalan_3 : catalan 3 = 5 := by rw [catalan_succ_eq 2]; simp [sumRange, catalan_zero, catalan_1, catalan_2]
theorem catalan_4 : catalan 4 = 14 := by rw [catalan_succ_eq 3]; simp [sumRange, catalan_zero, catalan_1, catalan_2, catalan_3]
theorem catalan_5 : catalan 5 = 42 := by rw [catalan_succ_eq 4]; simp [sumRange, catalan_zero, catalan_1, catalan_2, catalan_3, catalan_4]

#print axioms burnside_z2_involution
#print axioms burnside_z2_parity
#print axioms catalan_even_pos_mod_two
#print axioms catalan_odd_mod_two
#print axioms ordered_odd_order_even
#print axioms catalan_5

end K3EtpPr1535MagmaLawCounting
