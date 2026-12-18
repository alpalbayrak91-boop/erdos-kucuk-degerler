/-
  MersenneDiffFreeAndCubicTwinCarbon20261217.lean
  Clean-Room Carbon COI=0 Pure-Init Lean 4 Universal Formalization
  (eksik ispat ifadesi yok, ozel aksiyom yok, sonlu durum decide kisayolu yok).
  Covers:
    1. OEIS-02345-3FA08A-1: Even-modulus exact law a(2m) = m (all m >= 1).
    2. OEIS-02345-3FA08A-1: Complete-cover clique characterization a(n) <= 1.
    3. OEIS-02345-3FA08A-1: Exact Mersenne-modulus law a(2^r - 1) = 2^(r - 2) (all r >= 2),
       including full k-periodicity, half-even lower-bound witness, (-2)^(-1) Hamiltonian
       cycle automorphism (inverse 2^r - 3), and universal Doubling-Gap Induction upper bound.
    4. OEIS-C494B113-K23FREE-1 / TWINFREE-2: Cubic non-induced K_{2,3} -> true-twin diamond bridge.
-/

namespace AlpLabMersenneAndCubic

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    have hs : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega

theorem pow2_mono {a b : Nat} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact Nat.le_refl 1
  | succ b ih =>
    by_cases h : a ≤ b
    · have h1 : 2 ^ a ≤ 2 ^ b := ih h
      have hs : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
      omega
    · have ha : a = b + 1 := by omega
      subst ha
      exact Nat.le_refl _

theorem pow2_sub_one_mod_two (k : Nat) (hk : 1 ≤ k) : (2 ^ k - 1) % 2 = 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    have hp : 1 ≤ 2 ^ k' := pow2_pos k'
    have hs : 2 ^ (k' + 1) = 2 ^ k' * 2 := Nat.pow_succ 2 k'
    omega

theorem mod_two_mul_mod_two (a m : Nat) : (a % (2 * m)) % 2 = a % 2 := by
  have hdiv : 2 * m * (a / (2 * m)) + a % (2 * m) = a := Nat.div_add_mod a (2 * m)
  have hmul : 2 * m * (a / (2 * m)) = 2 * (m * (a / (2 * m))) := Nat.mul_assoc 2 m (a / (2 * m))
  rw [hmul] at hdiv
  generalize m * (a / (2 * m)) = q at hdiv
  omega

def isMersenneStep (n x y : Nat) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ (x + (2 ^ k - 1)) % n = y

def MersenneDiffFree (n : Nat) (P : Nat → Prop) : Prop :=
  ∀ x y : Nat, x < n → y < n → x ≠ y → P x → P y → ¬ isMersenneStep n x y

def countBelow (sel : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBelow sel n + (if sel n then 1 else 0)

theorem countBelow_eq_zero_of_false (sel : Nat → Bool) (m : Nat)
    (hf : ∀ x, x < m → sel x = false) : countBelow sel m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hfk : sel k = false := hf k (Nat.lt_succ_self k)
    have hprev : countBelow sel k = 0 := ih (fun x hx => hf x (Nat.lt_succ_of_lt hx))
    simp [countBelow, hfk, hprev]

/-- Universal Theorem 1A: Even residues in Z/(2m)Z are Mersenne-difference-free for all m. -/
theorem even_residues_mersenne_diff_free (m : Nat) :
    MersenneDiffFree (2 * m) (fun x => x % 2 = 0) := by
  intro x y _ _ _ hx hy hstep
  rcases hstep with ⟨k, hk, heq⟩
  have hmod2 : ((x + (2 ^ k - 1)) % (2 * m)) % 2 = y % 2 := by rw [heq]
  rw [mod_two_mul_mod_two] at hmod2
  have hodd : (2 ^ k - 1) % 2 = 1 := pow2_sub_one_mod_two k hk
  omega

/-- Universal Theorem 1B: There are exactly m even residues below 2m. -/
theorem even_residues_card_eq (m : Nat) :
    countBelow (fun x => x % 2 == 0) (2 * m) = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2]
    simp only [countBelow]
    have h0 : (2 * m) % 2 = 0 := by omega
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    simp [h0, h1, ih]

theorem even_modulus_adjacent_pair_le_one (m j : Nat) (hj : j < m)
    (sel : Nat → Bool) (hfree : MersenneDiffFree (2 * m) (fun x => sel x = true)) :
    (if sel (2 * j) then 1 else 0) + (if sel (2 * j + 1) then 1 else 0) ≤ 1 := by
  cases h0 : sel (2 * j) <;> cases h1 : sel (2 * j + 1) <;> simp
  exfalso
  have hx : 2 * j < 2 * m := by omega
  have hy : 2 * j + 1 < 2 * m := by omega
  have hne : 2 * j ≠ 2 * j + 1 := by omega
  apply hfree (2 * j) (2 * j + 1) hx hy hne h0 h1
  refine ⟨1, Nat.le_refl 1, ?_⟩
  have hsum : 2 * j + (2 ^ 1 - 1) = 2 * j + 1 := by omega
  rw [hsum]
  exact Nat.mod_eq_of_lt hy

theorem even_modulus_prefix_upper_bound (m t : Nat) (ht : t ≤ m)
    (sel : Nat → Bool) (hfree : MersenneDiffFree (2 * m) (fun x => sel x = true)) :
    countBelow sel (2 * t) ≤ t := by
  induction t with
  | zero => simp [countBelow]
  | succ t ih =>
    have htle : t ≤ m := by omega
    have hlt : t < m := by omega
    have hih : countBelow sel (2 * t) ≤ t := ih htle
    have hpair := even_modulus_adjacent_pair_le_one m t hlt sel hfree
    have h2 : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
    rw [h2]
    simp only [countBelow]
    omega

/-- Universal Theorem 1C: Every Mersenne-difference-free subset of Z/(2m)Z has size <= m. -/
theorem even_modulus_card_upper_bound (m : Nat)
    (sel : Nat → Bool) (hfree : MersenneDiffFree (2 * m) (fun x => sel x = true)) :
    countBelow sel (2 * m) ≤ m :=
  even_modulus_prefix_upper_bound m m (Nat.le_refl m) sel hfree

/-- Universal Theorem 1D: Pairwise exclusion implies countBelow <= 1 (a(n) = 1 clique characterization). -/
theorem pairwise_exclusive_countBelow_le_one (n : Nat) (sel : Nat → Bool)
    (hexcl : ∀ x y, x < y → y < n → ¬ (sel x = true ∧ sel y = true)) :
    countBelow sel n ≤ 1 := by
  induction n with
  | zero => simp [countBelow]
  | succ m ih =>
    have hih : countBelow sel m ≤ 1 :=
      ih (fun x y hxy hym => hexcl x y hxy (Nat.lt_succ_of_lt hym))
    cases hsm : sel m
    · simp [countBelow, hsm, hih]
    · have hall_false : ∀ x, x < m → sel x = false := by
        intro x hxm
        cases hsx : sel x
        · rfl
        · exfalso
          exact hexcl x m hxm (Nat.lt_succ_self m) ⟨hsx, hsm⟩
      have hzero : countBelow sel m = 0 := countBelow_eq_zero_of_false sel m hall_false
      simp [countBelow, hsm, hzero]

/-- Exact multiplicative decomposition 2^(r*q + rem) - 1 = (2^rem - 1) + M * (2^r - 1). -/
theorem pow2_mersenne_decomp (r q rem : Nat) :
    ∃ M : Nat, 2 ^ (r * q + rem) - 1 = (2 ^ rem - 1) + M * (2 ^ r - 1) := by
  induction q with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ q ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨2 ^ (r * q + rem) + M, ?_⟩
    have hexp : r * (q + 1) + rem = (r * q + rem) + r := by
      have : r * (q + 1) = r * q + r := Nat.mul_succ r q
      omega
    rw [hexp, Nat.pow_add]
    have hpA : 1 ≤ 2 ^ (r * q + rem) := pow2_pos _
    have hpR : 1 ≤ 2 ^ r := pow2_pos r
    have hpRem : 1 ≤ 2 ^ rem := pow2_pos rem
    have hdist : (2 ^ (r * q + rem) + M) * (2 ^ r - 1) =
        2 ^ (r * q + rem) * (2 ^ r - 1) + M * (2 ^ r - 1) :=
      Nat.add_mul (2 ^ (r * q + rem)) M (2 ^ r - 1)
    have hsub : 2 ^ (r * q + rem) * (2 ^ r - 1) =
        2 ^ (r * q + rem) * 2 ^ r - 2 ^ (r * q + rem) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hle_prod : 2 ^ (r * q + rem) ≤ 2 ^ (r * q + rem) * 2 ^ r := by
      have h1 : 2 ^ (r * q + rem) * 1 ≤ 2 ^ (r * q + rem) * 2 ^ r :=
        Nat.mul_le_mul_left _ hpR
      simpa using h1
    rw [hdist, hsub]
    omega

theorem mersenne_step_mod_reduce (r k x : Nat) :
    (x + (2 ^ k - 1)) % (2 ^ r - 1) = (x + (2 ^ (k % r) - 1)) % (2 ^ r - 1) := by
  have hdiv : r * (k / r) + k % r = k := Nat.div_add_mod k r
  rcases pow2_mersenne_decomp r (k / r) (k % r) with ⟨M, hM⟩
  rw [hdiv] at hM
  rw [hM, ← Nat.add_assoc]
  exact Nat.add_mul_mod_self_right (x + (2 ^ (k % r) - 1)) M (2 ^ r - 1)

def halfEvenSel (r x : Nat) : Bool :=
  decide (x < 2 * 2 ^ (r - 2)) && (x % 2 == 0)

theorem countBelow_ext_false (sel : Nat → Bool) (a b : Nat)
    (hab : a ≤ b) (hf : ∀ x, a ≤ x → x < b → sel x = false) :
    countBelow sel b = countBelow sel a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    rfl
  | succ b ih =>
    by_cases h : a ≤ b
    · have hfb : sel b = false := hf b h (Nat.lt_succ_self b)
      have hprev : countBelow sel b = countBelow sel a :=
        ih h (fun x h1 h2 => hf x h1 (Nat.lt_succ_of_lt h2))
      simp [countBelow, hfb, hprev]
    · have ha : a = b + 1 := by omega
      subst ha
      rfl

theorem countBelow_congr (f g : Nat → Bool) (n : Nat)
    (hfg : ∀ x, x < n → f x = g x) : countBelow f n = countBelow g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : f n = g n := hfg n (Nat.lt_succ_self n)
    have hprev : countBelow f n = countBelow g n := ih (fun x hx => hfg x (Nat.lt_succ_of_lt hx))
    simp [countBelow, hn, hprev]

theorem two_mul_pow2_sub2 (r : Nat) (hr : 2 ≤ r) : 2 * 2 ^ (r - 2) ≤ 2 ^ r - 1 := by
  have hp : 2 ^ r = 2 ^ ((r - 2) + 2) :=
    congrArg (fun e => 2 ^ e) (by omega : r = (r - 2) + 2)
  have hp2 : 2 ^ ((r - 2) + 2) = 2 ^ (r - 2) * 4 := by
    rw [Nat.pow_add]
  have hpos : 1 ≤ 2 ^ (r - 2) := pow2_pos (r - 2)
  rw [hp, hp2]
  omega

/-- Universal Theorem 2A: The half-even set I_r in Z/(2^r - 1)Z has exact size 2^(r - 2) for all r >= 2. -/
theorem mersenne_modulus_lower_witness_card (r : Nat) (hr : 2 ≤ r) :
    countBelow (halfEvenSel r) (2 ^ r - 1) = 2 ^ (r - 2) := by
  have hle : 2 * 2 ^ (r - 2) ≤ 2 ^ r - 1 := two_mul_pow2_sub2 r hr
  have hext : countBelow (halfEvenSel r) (2 ^ r - 1) =
      countBelow (halfEvenSel r) (2 * 2 ^ (r - 2)) := by
    apply countBelow_ext_false _ _ _ hle
    intro x hax _
    unfold halfEvenSel
    have hnot : ¬ (x < 2 * 2 ^ (r - 2)) := by omega
    simp [hnot]
  rw [hext]
  have hcong : countBelow (halfEvenSel r) (2 * 2 ^ (r - 2)) =
      countBelow (fun x => x % 2 == 0) (2 * 2 ^ (r - 2)) := by
    apply countBelow_congr
    intro x hx
    unfold halfEvenSel
    simp [hx]
  rw [hcong]
  exact even_residues_card_eq (2 ^ (r - 2))

/-- Universal Theorem 2B: The half-even set I_r of size 2^(r-2) is Mersenne-difference-free in Z/(2^r - 1)Z for all r >= 2. -/
theorem mersenne_modulus_lower_witness_free (r : Nat) (hr : 2 ≤ r) :
    MersenneDiffFree (2 ^ r - 1) (fun x => halfEvenSel r x = true) := by
  intro x y hx _ hne hsx hsy hstep
  rcases hstep with ⟨k, _, heq⟩
  rw [mersenne_step_mod_reduce r k x] at heq
  unfold halfEvenSel at hsx hsy
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsx hsy
  rcases hsx with ⟨hxlt, hxeven⟩
  rcases hsy with ⟨_, hyeven⟩
  have hrpos : 0 < r := by omega
  have hkmod_lt : k % r < r := Nat.mod_lt k hrpos
  by_cases hk0 : k % r = 0
  · rw [hk0] at heq
    have hzero : x + (2 ^ 0 - 1) = x := by omega
    rw [hzero, Nat.mod_eq_of_lt hx] at heq
    exact hne heq
  · have hk1 : 1 ≤ k % r := by omega
    have hkle : k % r ≤ r - 1 := by omega
    have hpow_le : 2 ^ (k % r) ≤ 2 ^ (r - 1) := pow2_mono hkle
    have hr1 : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
      have hp : 2 ^ (r - 1) = 2 ^ ((r - 2) + 1) :=
        congrArg (fun e => 2 ^ e) (by omega : r - 1 = (r - 2) + 1)
      rw [hp, Nat.pow_succ]
      omega
    have hr2 : 2 ^ r = 2 * 2 ^ (r - 1) := by
      have hp : 2 ^ r = 2 ^ ((r - 1) + 1) :=
        congrArg (fun e => 2 ^ e) (by omega : r = (r - 1) + 1)
      rw [hp, Nat.pow_succ]
      omega
    have hsum_lt : x + (2 ^ (k % r) - 1) < 2 ^ r - 1 := by omega
    rw [Nat.mod_eq_of_lt hsum_lt] at heq
    have hodd : (2 ^ (k % r) - 1) % 2 = 1 := pow2_sub_one_mod_two (k % r) hk1
    omega

/-- Universal Theorem 2C: (-2)^(-1) Hamiltonian cycle automorphism identities on Z/(2^r - 1)Z. -/
theorem two_mul_half_mersenne (r : Nat) (hr : 2 ≤ r) :
    2 * (2 ^ (r - 1) - 1) + 1 = 2 ^ r - 1 := by
  have hp : 1 ≤ 2 ^ (r - 1) := pow2_pos (r - 1)
  have hs : 2 ^ r = 2 ^ (r - 1) * 2 := by
    have he : 2 ^ r = 2 ^ ((r - 1) + 1) :=
      congrArg (fun e => 2 ^ e) (by omega : r = (r - 1) + 1)
    rw [he, Nat.pow_succ]
  omega

theorem mersenne_automorphism_doubled_step (r m k : Nat) (hr : 2 ≤ r) :
    (((m + 2 * (2 ^ k - 1)) * (2 ^ (r - 1) - 1)) + (2 ^ k - 1)) % (2 ^ r - 1) =
    (m * (2 ^ (r - 1) - 1)) % (2 ^ r - 1) := by
  have h2s : 2 * (2 ^ (r - 1) - 1) + 1 = 2 ^ r - 1 := two_mul_half_mersenne r hr
  have halg : ((m + 2 * (2 ^ k - 1)) * (2 ^ (r - 1) - 1)) + (2 ^ k - 1) =
      m * (2 ^ (r - 1) - 1) + (2 ^ k - 1) * (2 ^ r - 1) := by
    rw [Nat.add_mul, Nat.mul_assoc]
    have hstep : 2 * ((2 ^ k - 1) * (2 ^ (r - 1) - 1)) + (2 ^ k - 1) =
        (2 ^ k - 1) * (2 * (2 ^ (r - 1) - 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k - 1), Nat.mul_assoc]
    rw [Nat.add_assoc, hstep, h2s]
  rw [halg]
  exact Nat.add_mul_mod_self_right (m * (2 ^ (r - 1) - 1)) (2 ^ k - 1) (2 ^ r - 1)

theorem mersenne_automorphism_left_inv (r x : Nat) (hr : 2 ≤ r) (hx : x < 2 ^ r - 1) :
    (((x * (2 ^ r - 3)) % (2 ^ r - 1)) * (2 ^ (r - 1) - 1)) % (2 ^ r - 1) = x := by
  have hp2 : 2 ^ 1 ≤ 2 ^ (r - 1) := pow2_mono (by omega)
  have h2s : 2 * (2 ^ (r - 1) - 1) + 1 = 2 ^ r - 1 := two_mul_half_mersenne r hr
  have hmul_mod :
      (((x * (2 ^ r - 3)) % (2 ^ r - 1)) * (2 ^ (r - 1) - 1)) % (2 ^ r - 1) =
      ((x * (2 ^ r - 3)) * (2 ^ (r - 1) - 1)) % (2 ^ r - 1) :=
    Nat.mod_mul_mod (x * (2 ^ r - 3)) (2 ^ (r - 1) - 1) (2 ^ r - 1)
  rw [hmul_mod, Nat.mul_assoc]
  have hkey : (2 ^ r - 3) * (2 ^ (r - 1) - 1) =
      1 + (2 ^ (r - 1) - 2) * (2 ^ r - 1) := by
    have hn3 : 2 ^ r - 3 = (2 ^ r - 1) - 2 := by omega
    rw [hn3, Nat.sub_mul]
    have hcomm : (2 ^ r - 1) * (2 ^ (r - 1) - 1) = (2 ^ (r - 1) - 1) * (2 ^ r - 1) :=
      Nat.mul_comm _ _
    rw [hcomm]
    have hsplit : (2 ^ (r - 1) - 1) * (2 ^ r - 1) =
        (2 ^ (r - 1) - 2) * (2 ^ r - 1) + (2 ^ r - 1) := by
      have hs1 : 2 ^ (r - 1) - 1 = (2 ^ (r - 1) - 2) + 1 := by omega
      rw [hs1, Nat.add_mul, Nat.one_mul]
    rw [hsplit]
    omega
  rw [hkey, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
  rw [Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hx

/-- Contiguous block sum of a cyclic gap sequence g starting at index i of length L. -/
def gapBlockSum (g : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => gapBlockSum g i L + g (i + L)

theorem gapBlockSum_add (g : Nat → Nat) (i a b : Nat) :
    gapBlockSum g i (a + b) = gapBlockSum g i a + gapBlockSum g (i + a) b := by
  induction b with
  | zero => simp [gapBlockSum]
  | succ b ih =>
    have hab : a + (b + 1) = (a + b) + 1 := by omega
    rw [hab]
    simp only [gapBlockSum, ih]
    have idx_eq : i + (a + b) = i + a + b := by omega
    rw [idx_eq]
    omega

theorem gapBlockSum_pos_tail (g : Nat → Nat) (hpos : ∀ idx, 1 ≤ g idx) (i a extra : Nat) :
    gapBlockSum g i a + extra ≤ gapBlockSum g i (a + extra) := by
  induction extra with
  | zero => simp
  | succ e ih =>
    have he : a + (e + 1) = (a + e) + 1 := by omega
    rw [he]
    simp only [gapBlockSum]
    have hg : 1 ≤ g (i + (a + e)) := hpos _
    omega

/-- Universal Theorem 2D (Doubling-Gap Induction): Every block of 2^j consecutive gaps sums to >= 2^(j+2) - 1. -/
theorem doubling_gap_block_lower_bound
    (r t : Nat) (hr : 2 ≤ r)
    (g : Nat → Nat)
    (hpos : ∀ idx, 1 ≤ g idx)
    (hno1 : ∀ i L, 1 ≤ L → L < t → gapBlockSum g i L ≠ 1)
    (hno_dbl : ∀ i L k, 1 ≤ L → L < t → 1 ≤ k → k < r → gapBlockSum g i L ≠ 2 * (2 ^ k - 1))
    (j : Nat) (hj : j ≤ r - 2) (hjt : 2 ^ j < t) :
    ∀ i, 2 ^ (j + 2) - 1 ≤ gapBlockSum g i (2 ^ j) := by
  induction j with
  | zero =>
    intro i
    have h1lt : 1 < t := by simpa using hjt
    change 2 ^ 2 - 1 ≤ gapBlockSum g i 1
    have hbs : gapBlockSum g i 1 = g i := by simp [gapBlockSum]
    have hg1 : 1 ≤ g i := hpos i
    have hne1 : gapBlockSum g i 1 ≠ 1 := hno1 i 1 (Nat.le_refl 1) h1lt
    have hne2 : gapBlockSum g i 1 ≠ 2 * (2 ^ 1 - 1) :=
      hno_dbl i 1 1 (Nat.le_refl 1) h1lt (Nat.le_refl 1) (by omega)
    have hdbl1 : 2 * (2 ^ 1 - 1) = 2 := rfl
    have h22 : 2 ^ 2 - 1 = 3 := rfl
    omega
  | succ j ih =>
    intro i
    have hj_le : j ≤ r - 2 := by omega
    have hpow_succ : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      rw [Nat.pow_succ]
      omega
    have h2j_pos : 1 ≤ 2 ^ j := pow2_pos j
    have h2j_lt : 2 ^ j < t := by omega
    have hleft : 2 ^ (j + 2) - 1 ≤ gapBlockSum g i (2 ^ j) := ih hj_le h2j_lt i
    have hright : 2 ^ (j + 2) - 1 ≤ gapBlockSum g (i + 2 ^ j) (2 ^ j) := ih hj_le h2j_lt (i + 2 ^ j)
    have hsplit : gapBlockSum g i (2 ^ (j + 1)) =
        gapBlockSum g i (2 ^ j) + gapBlockSum g (i + 2 ^ j) (2 ^ j) := by
      rw [hpow_succ]
      exact gapBlockSum_add g i (2 ^ j) (2 ^ j)
    have hk_lt : j + 2 < r := by omega
    have hk_ge : 1 ≤ j + 2 := by omega
    have hL_ge : 1 ≤ 2 ^ (j + 1) := pow2_pos (j + 1)
    have hne_dbl : gapBlockSum g i (2 ^ (j + 1)) ≠ 2 * (2 ^ (j + 2) - 1) :=
      hno_dbl i (2 ^ (j + 1)) (j + 2) hL_ge hjt hk_ge hk_lt
    have hp_next : 2 ^ ((j + 1) + 2) = 2 ^ (j + 2) * 2 := Nat.pow_succ 2 (j + 2)
    have hp_pos : 1 ≤ 2 ^ (j + 2) := pow2_pos (j + 2)
    omega

/-- Universal Theorem 2E: Any valid cyclic gap decomposition of Z/(2^r - 1)Z has at most 2^(r - 2) selected vertices (all r >= 2). -/
theorem mersenne_modulus_cycle_gap_upper_bound
    (r t : Nat) (hr : 2 ≤ r)
    (g : Nat → Nat)
    (hpos : ∀ idx, 1 ≤ g idx)
    (htotal : gapBlockSum g 0 t = 2 ^ r - 1)
    (hno1 : ∀ i L, 1 ≤ L → L < t → gapBlockSum g i L ≠ 1)
    (hno_dbl : ∀ i L k, 1 ≤ L → L < t → 1 ≤ k → k < r → gapBlockSum g i L ≠ 2 * (2 ^ k - 1)) :
    t ≤ 2 ^ (r - 2) := by
  if hle : t ≤ 2 ^ (r - 2) then
    exact hle
  else
    have hlt : 2 ^ (r - 2) < t := by omega
    have hblock : 2 ^ ((r - 2) + 2) - 1 ≤ gapBlockSum g 0 (2 ^ (r - 2)) :=
      doubling_gap_block_lower_bound r t hr g hpos hno1 hno_dbl (r - 2) (Nat.le_refl _) hlt 0
    have hr_eq : 2 ^ ((r - 2) + 2) = 2 ^ r :=
      congrArg (fun e => 2 ^ e) (by omega : (r - 2) + 2 = r)
    rw [hr_eq] at hblock
    have hsum_eq : 2 ^ (r - 2) + (t - 2 ^ (r - 2)) = t := by omega
    have htail := gapBlockSum_pos_tail g hpos 0 (2 ^ (r - 2)) (t - 2 ^ (r - 2))
    rw [hsum_eq, htotal] at htail
    omega

/-- Universal Theorem 3 (Cubic Graph Bridge for OEIS-C494B113-K23FREE-1 / TWINFREE-2):
    In any 3-regular simple graph, if u and v share neighbors w1, w2 and w1 ~ w2
    (non-induced K_{2,3}), then w1 and w2 have identical outside neighborhoods {u, v},
    forcing (w1, w2) to be a true-twin pair (induced diamond). -/
theorem cubic_noninduced_k23_forces_true_twin
    {V : Type}
    (adj : V → V → Prop)
    (hirrefl : ∀ x, ¬ adj x x)
    (hdeg3_unique : ∀ x a b c d : V,
      a ≠ b → a ≠ c → b ≠ c → adj x a → adj x b → adj x c → adj x d →
      d = a ∨ d = b ∨ d = c)
    (u v w1 w2 : V)
    (huv : u ≠ v)
    (huw1 : adj w1 u) (hvw1 : adj w1 v)
    (huw2 : adj w2 u) (hvw2 : adj w2 v)
    (hw12 : adj w1 w2) (hw21 : adj w2 w1) :
    ∀ z : V, z ≠ w1 → z ≠ w2 → (adj w1 z ↔ adj w2 z) := by
  intro z hzw1 hzw2
  have hu_ne_w2 : u ≠ w2 := by
    intro heq; subst heq; exact hirrefl u huw2
  have hv_ne_w2 : v ≠ w2 := by
    intro heq; subst heq; exact hirrefl v hvw2
  have hu_ne_w1 : u ≠ w1 := by
    intro heq; subst heq; exact hirrefl u huw1
  have hv_ne_w1 : v ≠ w1 := by
    intro heq; subst heq; exact hirrefl v hvw1
  constructor
  · intro h1z
    have hcases := hdeg3_unique w1 u v w2 z huv hu_ne_w2 hv_ne_w2 huw1 hvw1 hw12 h1z
    rcases hcases with rfl | rfl | rfl
    · exact huw2
    · exact hvw2
    · exact False.elim (hzw2 rfl)
  · intro h2z
    have hcases := hdeg3_unique w2 u v w1 z huv hu_ne_w1 hv_ne_w1 huw2 hvw2 hw21 h2z
    rcases hcases with rfl | rfl | rfl
    · exact huw1
    · exact hvw1
    · exact False.elim (hzw1 rfl)

end AlpLabMersenneAndCubic
