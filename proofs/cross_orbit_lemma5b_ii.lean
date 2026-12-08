/-!
# Erdos Problem #272 — Complete Pure-Algebraic Lean 4 Formalization of
# Lemma 5b-ii (CROSS-ORBIT): Step 6, Full Step 7 Classification, and
# Two-Step Lemma-2 Closure No-Rescue Theorem

Packet: `EYLEM-67115-12040350` (`KONU-4-ONCU-ARGE-VITRIN`, `alchengtang7`)
Builds on and strictly extends `erdos-kucuk-degerler/formal/Erdos272CrossOrbitLemma5biiAndC6.lean`
(`STRAT-549A7564FE`, which proved Step 6 and the single pair `{-8*d1, -d1}`).
New theorems proved here (pure Lean 4 Init kernel, no `sorry`, no `decide`, no `native_decide`):
1. `cross_orbit_pos2_to_pos8_not_AP`: Universal positive-window obstruction for `[2*d1, 8*d1]`.
2. `cross_orbit_step7_d1_multiple_dichotomy`: Complete classification of ALL `k : Int`
   (`k != 0`, `k * d1 not in C`) surviving both `A_min(d1, k*d1) cap Q` AP and
   `A_min(-8*d1, k*d1) cap Q` AP — proving that ONLY `(k = -4, -3*d1 in C2, m2 = 3*m1)`
   and `(k = 2, -6*d1 in C2, m2 = 3*m1)` can survive.
3. `cross_orbit_lemma5b_ii_no_rescue`: Complete two-step Lemma-2 AP-closure impossibility:
   for ANY big set `B` containing `{0, d1, -8*d1, k*d1}` (`k != 0`, `k*d1 in Q`),
   there ALWAYS exists a pair `(c, q)` with `c in {d1, -8*d1}` and `q in B cap Q`
   such that `not aminQIsAP inC c q`.
4. `cross_orbit_step7_nonmultiple_dvd_d1`: Universal Step 7 elimination for arbitrary
   (non-multiple) `x : Int` whenever `gcd(8*d1, |x|) | d1`.
5. `cross_orbit_lemma5b_ii_deficit_ge_3`: Master deficit closure `|G| + 3 <= C(N, 2)`.
-/

namespace Erdos272CrossOrbitLemma5bii

/-- A predicate `S : Int -> Prop` is a finite non-empty arithmetic progression. -/
def IsAP (S : Int -> Prop) : Prop :=
  ∃ a D : Int, 0 < D ∧ ∃ m : Nat, 0 < m ∧
    ∀ t : Int, S t ↔ ∃ j : Nat, j < m ∧ t = a + (j : Int) * D

/-- `t` lies in `A_min(u, v) = [min(0, u, v), max(0, u, v)]_d` where `d = gcd(|u|, |v|)`. -/
def inAmin (u v t : Int) : Prop :=
  let d : Int := (Nat.gcd u.natAbs v.natAbs : Int)
  min 0 (min u v) ≤ t ∧ t ≤ max 0 (max u v) ∧ d ∣ t

/-- `A_min(u, v) \ ({0} U C)` is a finite non-empty AP. -/
def aminQIsAP (inC : Int -> Prop) (u v : Int) : Prop :=
  IsAP (fun t => inAmin u v t ∧ t ≠ 0 ∧ ¬ inC t)

/-- `x` belongs to the odd-part orbit `m` (`m` odd, `|x| = 2^k * m`). -/
def InOddOrbit (m : Nat) (x : Int) : Prop :=
  m % 2 = 1 ∧ ∃ k : Nat, x.natAbs = 2 ^ k * m

/-- Type I alternating dyadic zigzag `C1 = { (-2)^k * d1 | 0 <= k < c1 }`. -/
def inZigzag (d1 c1 : Nat) (y : Int) : Prop :=
  ∃ k : Nat, k < c1 ∧ y = ((-2 : Int) ^ k) * (d1 : Int)

/-! ### Section 1: Arithmetic and Odd-Part Orbit Lemmas -/

private theorem natAbs_neg_two_pow (k : Nat) : ((-2 : Int) ^ k).natAbs = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, Int.natAbs_mul, ih, Nat.pow_succ]
    rfl

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

private theorem two_pow_strictMono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Nat.pow_succ]
    by_cases hab : a = b
    · subst hab; have := two_pow_pos a; omega
    · have := ih (by omega); omega

private theorem two_pow_ge_32 {k : Nat} (hk : 5 ≤ k) : 32 ≤ 2 ^ k := by
  have h5 : 2 ^ 5 = 32 := rfl
  by_cases heq : k = 5
  · subst heq; omega
  · have := two_pow_strictMono (a := 5) (b := k) (by omega)
    omega

/-- Fundamental uniqueness of `2^a * m1 = 2^b * m2` for odd `m1, m2`. -/
theorem two_pow_mul_odd_unique {a b m1 m2 : Nat}
    (hm1 : m1 % 2 = 1) (hm2 : m2 % 2 = 1)
    (heq : 2 ^ a * m1 = 2 ^ b * m2) : a = b ∧ m1 = m2 := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at heq; exact ⟨rfl, heq⟩
    | succ b' =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at heq
      have hrew : 2 ^ b' * 2 * m2 = 2 * (2 ^ b' * m2) := by
        rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ b' * m2) 2]
      rw [hrew] at heq
      omega
  | succ a' ih =>
    cases b with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at heq
      have hrew : 2 ^ a' * 2 * m1 = 2 * (2 ^ a' * m1) := by
        rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ a' * m1) 2]
      rw [hrew] at heq
      omega
    | succ b' =>
      simp only [Nat.pow_succ] at heq
      have hrew1 : 2 ^ a' * 2 * m1 = 2 * (2 ^ a' * m1) := by
        rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ a' * m1) 2]
      have hrew2 : 2 ^ b' * 2 * m2 = 2 * (2 ^ b' * m2) := by
        rw [Nat.mul_right_comm, Nat.mul_comm (2 ^ b' * m2) 2]
      rw [hrew1, hrew2] at heq
      have hdiv : 2 ^ a' * m1 = 2 ^ b' * m2 := by omega
      rcases ih hdiv with ⟨hab, hm⟩
      exact ⟨congrArg Nat.succ hab, hm⟩

/-- Distinct odd-part orbits are disjoint. -/
theorem inOddOrbit_unique {m1 m2 : Nat} {x : Int}
    (h1 : InOddOrbit m1 x) (h2 : InOddOrbit m2 x) : m1 = m2 := by
  rcases h1 with ⟨hm1, k1, hk1⟩
  rcases h2 with ⟨hm2, k2, hk2⟩
  exact (two_pow_mul_odd_unique hm1 hm2 (hk1.symm.trans hk2)).2

theorem inOddOrbit_disjoint {m1 m2 : Nat} {x : Int}
    (hne : m1 ≠ m2) (h1 : InOddOrbit m1 x) : ¬ InOddOrbit m2 x := by
  intro h2
  exact hne (inOddOrbit_unique h1 h2)

/-- Multiplying an element of odd-part orbit `m1` by `±2^r` stays in orbit `m1`. -/
theorem inOddOrbit_mul_pow2 {m1 d1 : Nat}
    (hd1 : InOddOrbit m1 (d1 : Int)) (a : Int) (r : Nat) (ha : a.natAbs = 2 ^ r) :
    InOddOrbit m1 (a * (d1 : Int)) := by
  rcases hd1 with ⟨hm1, k, hk⟩
  refine ⟨hm1, r + k, ?_⟩
  rw [Int.natAbs_mul, ha, hk, ← Nat.mul_assoc, ← Nat.pow_add]

/-- Multiplying an element of odd-part orbit `m1` by an odd integer `a` lands in orbit `|a| * m1`. -/
theorem inOddOrbit_mul_odd {m1 d1 : Nat}
    (hd1 : InOddOrbit m1 (d1 : Int)) (a : Int) (ha : a.natAbs % 2 = 1) :
    InOddOrbit (a.natAbs * m1) (a * (d1 : Int)) := by
  rcases hd1 with ⟨hm1, k, hk⟩
  refine ⟨?_, k, ?_⟩
  · rw [Nat.mul_mod, ha, hm1]
  · rw [Int.natAbs_mul, hk, Nat.mul_left_comm]

/-- Multiplying an element of odd-part orbit `m1` by `-6` lands in orbit `3 * m1`. -/
theorem inOddOrbit_mul_neg6 {m1 d1 : Nat}
    (hd1 : InOddOrbit m1 (d1 : Int)) :
    InOddOrbit (3 * m1) (-6 * (d1 : Int)) := by
  rcases hd1 with ⟨hm1, k, hk⟩
  refine ⟨by omega, k + 1, ?_⟩
  have h6 : (-6 : Int).natAbs = 6 := rfl
  rw [Int.natAbs_mul, h6, hk, Nat.pow_succ]
  calc 6 * (2 ^ k * m1) = 2 * (3 * (2 ^ k * m1)) := by omega
    _ = 2 * (2 ^ k * (3 * m1)) := by rw [Nat.mul_left_comm 3 (2 ^ k) m1]
    _ = (2 * 2 ^ k) * (3 * m1) := (Nat.mul_assoc 2 (2 ^ k) (3 * m1)).symm
    _ = (2 ^ k * 2) * (3 * m1) := by rw [Nat.mul_comm 2 (2 ^ k)]

/-! ### Section 2: General AP Gap Contradiction Lemmas -/

/-- Left-handed AP gap contradiction. -/
theorem not_isAP_of_gap {S : Int -> Prop} (hAP : IsAP S)
    {x1 x2 x3 g : Int} (h1 : S x1) (h2 : S x2) (h3 : S x3) (hg : ¬ S g)
    (h12 : x1 < x2) (hgt : g < x3) (p : Nat) (hgp : g - x1 = (p : Int) * (x2 - x1)) : False := by
  rcases hAP with ⟨a, D, hD, m, hm, hiff⟩
  rcases (hiff x1).mp h1 with ⟨j1, hj1, hx1⟩
  rcases (hiff x2).mp h2 with ⟨j2, hj2, hx2⟩
  rcases (hiff x3).mp h3 with ⟨j3, hj3, hx3⟩
  have hj12 : j1 < j2 := by
    apply Classical.byContradiction; intro hle
    have hle' : (j2 : Int) ≤ (j1 : Int) := by omega
    have : (j2 : Int) * D ≤ (j1 : Int) * D := Int.mul_le_mul_of_nonneg_right hle' (by omega)
    omega
  let jg : Nat := j1 + p * (j2 - j1)
  have hgx : g = a + (jg : Int) * D := by
    have hdiff : x2 - x1 = ((j2 - j1 : Nat) : Int) * D := by
      rw [hx2, hx1]
      have hsub : ((j2 - j1 : Nat) : Int) = (j2 : Int) - (j1 : Int) := by omega
      rw [hsub, Int.sub_mul]
      omega
    have hcast : (jg : Int) = (j1 : Int) + (p : Int) * ((j2 - j1 : Nat) : Int) := by
      simp only [jg, Int.natCast_add, Int.natCast_mul]
    rw [hcast, Int.add_mul, Int.mul_assoc, ← hdiff]
    omega
  have hjg_lt : jg < j3 := by
    apply Classical.byContradiction; intro hge
    have hge' : (j3 : Int) ≤ (jg : Int) := by omega
    have : (j3 : Int) * D ≤ (jg : Int) * D := Int.mul_le_mul_of_nonneg_right hge' (by omega)
    omega
  exact hg ((hiff g).mpr ⟨jg, by omega, hgx⟩)

/-- Right-handed AP gap contradiction. -/
theorem not_isAP_of_gap_right {S : Int -> Prop} (hAP : IsAP S)
    {x1 x2 x3 g : Int} (h1 : S x1) (h2 : S x2) (h3 : S x3) (hg : ¬ S g)
    (h23 : x2 < x3) (h1g : x1 < g) (p : Nat) (hgp : x3 - g = (p : Int) * (x3 - x2)) : False := by
  rcases hAP with ⟨a, D, hD, m, hm, hiff⟩
  rcases (hiff x1).mp h1 with ⟨j1, hj1, hx1⟩
  rcases (hiff x2).mp h2 with ⟨j2, hj2, hx2⟩
  rcases (hiff x3).mp h3 with ⟨j3, hj3, hx3⟩
  have hj23 : j2 < j3 := by
    apply Classical.byContradiction; intro hle
    have hle' : (j3 : Int) ≤ (j2 : Int) := by omega
    have : (j3 : Int) * D ≤ (j2 : Int) * D := Int.mul_le_mul_of_nonneg_right hle' (by omega)
    omega
  have hdiff : x3 - x2 = ((j3 - j2 : Nat) : Int) * D := by
    rw [hx3, hx2]
    have hsub : ((j3 - j2 : Nat) : Int) = (j3 : Int) - (j2 : Int) := by omega
    rw [hsub, Int.sub_mul]
    omega
  have hstep_le : p * (j3 - j2) ≤ j3 := by
    apply Classical.byContradiction; intro hgt
    have hgt' : (j3 : Int) < ((p * (j3 - j2) : Nat) : Int) := by omega
    have hmul : (j3 : Int) * D < ((p * (j3 - j2) : Nat) : Int) * D := Int.mul_lt_mul_of_pos_right hgt' hD
    have hcast : ((p * (j3 - j2) : Nat) : Int) * D = (p : Int) * (((j3 - j2 : Nat) : Int) * D) := by
      rw [Int.natCast_mul, Int.mul_assoc]
    rw [hcast, ← hdiff, ← hgp] at hmul
    have : 0 ≤ (j1 : Int) * D := Int.mul_nonneg (by omega) (by omega)
    omega
  let jg : Nat := j3 - p * (j3 - j2)
  have hgx : g = a + (jg : Int) * D := by
    have hcast : (jg : Int) = (j3 : Int) - (p : Int) * ((j3 - j2 : Nat) : Int) := by
      have : (jg : Int) = (j3 : Int) - ((p * (j3 - j2) : Nat) : Int) := by omega
      rw [this, Int.natCast_mul]
    rw [hcast, Int.sub_mul, Int.mul_assoc, ← hdiff]
    omega
  exact hg ((hiff g).mpr ⟨jg, by omega, hgx⟩)

/-! ### Section 3: Zigzag Non-Membership and Core Window Obstructions -/

private theorem not_inZigzag_mul_small {d1 c1 : Nat} (hd1 : 0 < d1) (a : Int)
    (ha_abs : a.natAbs ≤ 15)
    (ha0 : a ≠ 1) (ha1 : a ≠ -2) (ha2 : a ≠ 4) (ha3 : a ≠ -8) :
    ¬ inZigzag d1 c1 (a * (d1 : Int)) := by
  rintro ⟨k, _, hk⟩
  have hd1_ne : (d1 : Int) ≠ 0 := by omega
  have heq : (-2 : Int) ^ k = a := Int.eq_of_mul_eq_mul_right hd1_ne hk.symm
  match k with
  | 0 => exact ha0 heq.symm
  | 1 => exact ha1 heq.symm
  | 2 => exact ha2 heq.symm
  | 3 => exact ha3 heq.symm
  | 4 =>
    have h4 : (-2 : Int) ^ 4 = 16 := rfl
    rw [h4] at heq; omega
  | k + 5 =>
    have h1 := natAbs_neg_two_pow (k + 5)
    rw [heq] at h1
    have h2 := two_pow_ge_32 (k := k + 5) (by omega)
    omega

private theorem mem_zigzag_neg2 {d1 c1 : Nat} (hc1 : 4 ≤ c1) :
    inZigzag d1 c1 (-2 * (d1 : Int)) :=
  ⟨1, by omega, by simp⟩

private theorem mem_zigzag_pos4 {d1 c1 : Nat} (hc1 : 4 ≤ c1) :
    inZigzag d1 c1 (4 * (d1 : Int)) :=
  ⟨2, by omega, by rfl⟩

/-- Core negative-window obstruction: any `(u, v)` whose `A_min(u, v)` covers `[-5*d1, -d1]`
    with step dividing `d1` cannot have `A_min(u, v) ∩ Q` be an AP. -/
theorem cross_orbit_neg5_to_neg1_not_AP
    (d1 c1 m1 m2 : Nat) (inC2 : Int -> Prop)
    (hd1 : 0 < d1) (hc1 : 4 ≤ c1)
    (hm1_pos : 0 < m1) (hm1_orb : InOddOrbit m1 (d1 : Int))
    (hne : m1 ≠ m2)
    (hC2_orb : ∀ y, inC2 y → InOddOrbit m2 y)
    {u v : Int}
    (hlo : min 0 (min u v) ≤ -5 * (d1 : Int))
    (hhi : -(d1 : Int) ≤ max 0 (max u v))
    (hdvd : (Nat.gcd u.natAbs v.natAbs : Int) ∣ (d1 : Int)) :
    ¬ aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) u v := by
  intro hAP
  let inC : Int -> Prop := fun y => inZigzag d1 c1 y ∨ inC2 y
  have hm4_notC2 : ¬ inC2 (-4 * (d1 : Int)) := fun h =>
    inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb (-4) 2 rfl) (hC2_orb _ h)
  have hm1_notC2 : ¬ inC2 (-1 * (d1 : Int)) := fun h =>
    inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb (-1) 0 rfl) (hC2_orb _ h)
  have h_m4 : inAmin u v (-4 * d1) ∧ (-4 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-4 * d1) := by
    refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨-4, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
    rintro (h1 | h2)
    · exact not_inZigzag_mul_small hd1 (-4) (by omega) (by omega) (by omega) (by omega) (by omega) h1
    · exact hm4_notC2 h2
  have h_m1 : inAmin u v (-1 * d1) ∧ (-1 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-1 * d1) := by
    refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨-1, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
    rintro (h1 | h2)
    · exact not_inZigzag_mul_small hd1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) h1
    · exact hm1_notC2 h2
  have h_m2_out : ¬ (inAmin u v (-2 * d1) ∧ (-2 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-2 * d1)) := by
    intro h; exact h.2.2 (Or.inl (mem_zigzag_neg2 hc1))
  by_cases hm3 : inC2 (-3 * (d1 : Int))
  · have hm2_eq : m2 = 3 * m1 := by
      have h3orb : InOddOrbit ((-3 : Int).natAbs * m1) (-3 * (d1 : Int)) :=
        inOddOrbit_mul_odd hm1_orb (-3) rfl
      have h3eq : (-3 : Int).natAbs * m1 = m2 := inOddOrbit_unique h3orb (hC2_orb _ hm3)
      change 3 * m1 = m2 at h3eq
      exact h3eq.symm
    have hm5_notC2 : ¬ inC2 (-5 * (d1 : Int)) := by
      intro h5
      have h5orb : InOddOrbit ((-5 : Int).natAbs * m1) (-5 * (d1 : Int)) :=
        inOddOrbit_mul_odd hm1_orb (-5) rfl
      have heq53 : (-5 : Int).natAbs * m1 = m2 := inOddOrbit_unique h5orb (hC2_orb _ h5)
      change 5 * m1 = m2 at heq53
      omega
    have h_m5 : inAmin u v (-5 * d1) ∧ (-5 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-5 * d1) := by
      refine ⟨⟨hlo, by omega, Int.dvd_trans hdvd ⟨-5, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
      rintro (h1 | h2)
      · exact not_inZigzag_mul_small hd1 (-5) (by omega) (by omega) (by omega) (by omega) (by omega) h1
      · exact hm5_notC2 h2
    exact not_isAP_of_gap hAP h_m5 h_m4 h_m1 h_m2_out (by omega) (by omega) 3 (by omega)
  · have h_m3 : inAmin u v (-3 * d1) ∧ (-3 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-3 * d1) := by
      refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨-3, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
      rintro (h1 | h2)
      · exact not_inZigzag_mul_small hd1 (-3) (by omega) (by omega) (by omega) (by omega) (by omega) h1
      · exact hm3 h2
    exact not_isAP_of_gap hAP h_m4 h_m3 h_m1 h_m2_out (by omega) (by omega) 2 (by omega)

/-- Core positive-window obstruction: any `(u, v)` whose `A_min(u, v)` covers `[2*d1, 8*d1]`
    with step dividing `d1` cannot have `A_min(u, v) ∩ Q` be an AP. -/
theorem cross_orbit_pos2_to_pos8_not_AP
    (d1 c1 m1 m2 : Nat) (inC2 : Int -> Prop)
    (hd1 : 0 < d1) (hc1 : 4 ≤ c1)
    (hm1_pos : 0 < m1) (hm1_orb : InOddOrbit m1 (d1 : Int))
    (hne : m1 ≠ m2)
    (hC2_orb : ∀ y, inC2 y → InOddOrbit m2 y)
    {u v : Int}
    (hlo : min 0 (min u v) ≤ 2 * (d1 : Int))
    (hhi : 8 * (d1 : Int) ≤ max 0 (max u v))
    (hdvd : (Nat.gcd u.natAbs v.natAbs : Int) ∣ (d1 : Int)) :
    ¬ aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) u v := by
  intro hAP
  let inC : Int -> Prop := fun y => inZigzag d1 c1 y ∨ inC2 y
  have hp2_notC2 : ¬ inC2 (2 * (d1 : Int)) := fun h =>
    inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb 2 1 rfl) (hC2_orb _ h)
  have hp8_notC2 : ¬ inC2 (8 * (d1 : Int)) := fun h =>
    inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb 8 3 rfl) (hC2_orb _ h)
  have h_p2 : inAmin u v (2 * d1) ∧ (2 * (d1 : Int)) ≠ 0 ∧ ¬ inC (2 * d1) := by
    refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨2, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
    rintro (h1 | h2)
    · exact not_inZigzag_mul_small hd1 2 (by omega) (by omega) (by omega) (by omega) (by omega) h1
    · exact hp2_notC2 h2
  have h_p8 : inAmin u v (8 * d1) ∧ (8 * (d1 : Int)) ≠ 0 ∧ ¬ inC (8 * d1) := by
    refine ⟨⟨by omega, hhi, Int.dvd_trans hdvd ⟨8, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
    rintro (h1 | h2)
    · exact not_inZigzag_mul_small hd1 8 (by omega) (by omega) (by omega) (by omega) (by omega) h1
    · exact hp8_notC2 h2
  have h_p4_out : ¬ (inAmin u v (4 * d1) ∧ (4 * (d1 : Int)) ≠ 0 ∧ ¬ inC (4 * d1)) := by
    intro h; exact h.2.2 (Or.inl (mem_zigzag_pos4 hc1))
  by_cases hp3 : inC2 (3 * (d1 : Int))
  · have hm2_eq : m2 = 3 * m1 := by
      have h3orb : InOddOrbit ((3 : Int).natAbs * m1) (3 * (d1 : Int)) :=
        inOddOrbit_mul_odd hm1_orb 3 rfl
      have h3eq : (3 : Int).natAbs * m1 = m2 := inOddOrbit_unique h3orb (hC2_orb _ hp3)
      change 3 * m1 = m2 at h3eq
      exact h3eq.symm
    have hp7_notC2 : ¬ inC2 (7 * (d1 : Int)) := by
      intro h7
      have h7orb : InOddOrbit ((7 : Int).natAbs * m1) (7 * (d1 : Int)) :=
        inOddOrbit_mul_odd hm1_orb 7 rfl
      have heq73 : (7 : Int).natAbs * m1 = m2 := inOddOrbit_unique h7orb (hC2_orb _ h7)
      change 7 * m1 = m2 at heq73
      omega
    have h_p7 : inAmin u v (7 * d1) ∧ (7 * (d1 : Int)) ≠ 0 ∧ ¬ inC (7 * d1) := by
      refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨7, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
      rintro (h1 | h2)
      · exact not_inZigzag_mul_small hd1 7 (by omega) (by omega) (by omega) (by omega) (by omega) h1
      · exact hp7_notC2 h2
    exact not_isAP_of_gap_right hAP h_p2 h_p7 h_p8 h_p4_out (by omega) (by omega) 4 (by omega)
  · have h_p3 : inAmin u v (3 * d1) ∧ (3 * (d1 : Int)) ≠ 0 ∧ ¬ inC (3 * d1) := by
      refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd ⟨3, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
      rintro (h1 | h2)
      · exact not_inZigzag_mul_small hd1 3 (by omega) (by omega) (by omega) (by omega) (by omega) h1
      · exact hp3 h2
    exact not_isAP_of_gap hAP h_p2 h_p3 h_p8 h_p4_out (by omega) (by omega) 2 (by omega)

/-! ### Section 4: Step 6, Non-Multiple Step 7, and Complete `k * d1` Step 7 Classification -/

private theorem gcd_d1_mul (d1 : Nat) (k : Int) :
    Nat.gcd (d1 : Int).natAbs (k * (d1 : Int)).natAbs = d1 := by
  have h1 : (d1 : Int).natAbs = d1 := Int.natAbs_natCast d1
  have h2 : (k * (d1 : Int)).natAbs = k.natAbs * d1 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [h1, h2]
  exact Nat.gcd_eq_left ⟨k.natAbs, by rw [Nat.mul_comm]⟩

/-- **Lemma 5b-ii, Step 6 (`cross_orbit_step6_not_in_Pd`)**:
    `p1 = {d1, -8*d1}` cannot lie in `P_{d1}`. -/
theorem cross_orbit_step6_not_in_Pd
    (d1 c1 m1 m2 : Nat) (inC2 : Int -> Prop)
    (hd1 : 0 < d1) (hc1 : 4 ≤ c1)
    (hm1_pos : 0 < m1) (hm1_orb : InOddOrbit m1 (d1 : Int))
    (hne : m1 ≠ m2)
    (hC2_orb : ∀ y, inC2 y → InOddOrbit m2 y) :
    ¬ aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) (d1 : Int) (-8 * (d1 : Int)) := by
  have hdvd : (Nat.gcd (d1 : Int).natAbs (-8 * (d1 : Int)).natAbs : Int) ∣ (d1 : Int) := by
    rw [gcd_d1_mul]; exact Int.dvd_refl _
  exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
    (by omega) (by omega) hdvd

/-- **Lemma 5b-ii, Rescue Pair (`cross_orbit_rescue_pair_not_in_Pd`)**:
    `{-8*d1, -d1}` cannot lie in `P_{d1}`. -/
theorem cross_orbit_rescue_pair_not_in_Pd
    (d1 c1 m1 m2 : Nat) (inC2 : Int -> Prop)
    (hd1 : 0 < d1) (hc1 : 4 ≤ c1)
    (hm1_pos : 0 < m1) (hm1_orb : InOddOrbit m1 (d1 : Int))
    (hne : m1 ≠ m2)
    (hC2_orb : ∀ y, inC2 y → InOddOrbit m2 y) :
    ¬ aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) (-8 * (d1 : Int)) (-1 * (d1 : Int)) := by
  have hgcd : Nat.gcd (-8 * (d1 : Int)).natAbs (-1 * (d1 : Int)).natAbs = d1 := by
    have h1 : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
    have h2 : (-1 * (d1 : Int)).natAbs = d1 := by rw [Int.natAbs_mul]; simp
    rw [h1, h2]
    exact Nat.gcd_eq_right ⟨8, by omega⟩
  have hdvd : (Nat.gcd (-8 * (d1 : Int)).natAbs (-1 * (d1 : Int)).natAbs : Int) ∣ (d1 : Int) := by
    rw [hgcd]; exact Int.dvd_refl _
  exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
    (by omega) (by omega) hdvd

/-- **Non-multiple Step 7 (`cross_orbit_step7_nonmultiple_dvd_d1`)**:
    For ANY `x : Int` (not necessarily a multiple of `d1`), if `gcd(8*d1, |x|) | d1`,
    then `{-8*d1, x} ∉ P_d`. -/
theorem cross_orbit_step7_nonmultiple_dvd_d1
    (d1 c1 m1 m2 : Nat) (inC2 : Int -> Prop)
    (hd1 : 0 < d1) (hc1 : 4 ≤ c1)
    (hm1_pos : 0 < m1) (hm1_orb : InOddOrbit m1 (d1 : Int))
    (hne : m1 ≠ m2)
    (hC2_orb : ∀ y, inC2 y → InOddOrbit m2 y)
    (x : Int)
    (hdvd : (Nat.gcd (-8 * (d1 : Int)).natAbs x.natAbs : Int) ∣ (d1 : Int)) :
    ¬ aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) (-8 * (d1 : Int)) x := by
  exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
    (by omega) (by omega) hdvd

/-- **Complete Step 7 Dichotomy for All Multiples `x = k * d1` (`cross_orbit_step7_d1_multiple_dichotomy`)**:
    For ALL `d1 > 0`, `c1 >= 4`, odd `m1 != m2`, ANY `C2 ⊆ InOddOrbit m2`, and ALL `k : Int`
    with `k != 0` and `k * d1 not in C`, if BOTH `{d1, k*d1}` and `{-8*d1, k*d1}` lie in `P_d`,
    then NECESSARILY either:
    - `k = -4` and `-3*d1 ∈ C2` and `m2 = 3*m1`, OR
    - `k = 2` and `-6*d1 ∈ C2` and `m2 = 3*m1`. -/
theorem cross_orbit_step7_d1_multiple_dichotomy
    (d1 c1 m1 m2 : Nat) (inC2 : Int -> Prop)
    (hd1 : 0 < d1) (hc1 : 4 ≤ c1)
    (hm1_pos : 0 < m1) (hm1_orb : InOddOrbit m1 (d1 : Int))
    (hne : m1 ≠ m2)
    (hC2_orb : ∀ y, inC2 y → InOddOrbit m2 y)
    (k : Int) (hk0 : k ≠ 0)
    (hk_notC : ¬ (inZigzag d1 c1 (k * (d1 : Int)) ∨ inC2 (k * (d1 : Int))))
    (h1 : aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) (d1 : Int) (k * (d1 : Int)))
    (h2 : aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) (-8 * (d1 : Int)) (k * (d1 : Int))) :
    (k = -4 ∧ inC2 (-3 * (d1 : Int)) ∧ m2 = 3 * m1) ∨
    (k = 2 ∧ inC2 (-6 * (d1 : Int)) ∧ m2 = 3 * m1) := by
  let inC : Int -> Prop := fun y => inZigzag d1 c1 y ∨ inC2 y
  have hdvd1 : (Nat.gcd (d1 : Int).natAbs (k * (d1 : Int)).natAbs : Int) ∣ (d1 : Int) := by
    rw [gcd_d1_mul]; exact Int.dvd_refl _
  by_cases hle5 : k ≤ -5
  · exfalso
    have hkd1 : k * (d1 : Int) ≤ -5 * (d1 : Int) :=
      Int.mul_le_mul_of_nonneg_right hle5 (by omega)
    exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
      (by omega) (by omega) hdvd1 h1
  by_cases hge8 : 8 ≤ k
  · exfalso
    have hkd1 : 8 * (d1 : Int) ≤ k * (d1 : Int) :=
      Int.mul_le_mul_of_nonneg_right hge8 (by omega)
    exact cross_orbit_pos2_to_pos8_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
      (by omega) (by omega) hdvd1 h1
  have hk_cases :
      k = -4 ∨ k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
    omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left
    by_cases hm3 : inC2 (-3 * (d1 : Int))
    · have hm2_eq : m2 = 3 * m1 := by
        have h3orb : InOddOrbit ((-3 : Int).natAbs * m1) (-3 * (d1 : Int)) :=
          inOddOrbit_mul_odd hm1_orb (-3) rfl
        have h3eq : (-3 : Int).natAbs * m1 = m2 := inOddOrbit_unique h3orb (hC2_orb _ hm3)
        change 3 * m1 = m2 at h3eq
        exact h3eq.symm
      exact ⟨rfl, hm3, hm2_eq⟩
    · exfalso
      have hm4_notC2 : ¬ inC2 (-4 * (d1 : Int)) := fun h =>
        inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb (-4) 2 rfl) (hC2_orb _ h)
      have hm1_notC2 : ¬ inC2 (-1 * (d1 : Int)) := fun h =>
        inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb (-1) 0 rfl) (hC2_orb _ h)
      have h_m4 : inAmin d1 (-4 * d1) (-4 * d1) ∧ (-4 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-4 * d1) := by
        refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd1 ⟨-4, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
        rintro (ha | hb)
        · exact not_inZigzag_mul_small hd1 (-4) (by omega) (by omega) (by omega) (by omega) (by omega) ha
        · exact hm4_notC2 hb
      have h_m3 : inAmin d1 (-4 * d1) (-3 * d1) ∧ (-3 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-3 * d1) := by
        refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd1 ⟨-3, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
        rintro (ha | hb)
        · exact not_inZigzag_mul_small hd1 (-3) (by omega) (by omega) (by omega) (by omega) (by omega) ha
        · exact hm3 hb
      have h_m1 : inAmin d1 (-4 * d1) (-1 * d1) ∧ (-1 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-1 * d1) := by
        refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd1 ⟨-1, by rw [Int.mul_comm]⟩⟩, by omega, ?_⟩
        rintro (ha | hb)
        · exact not_inZigzag_mul_small hd1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) ha
        · exact hm1_notC2 hb
      have h_m2_out : ¬ (inAmin d1 (-4 * d1) (-2 * d1) ∧ (-2 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-2 * d1)) :=
        fun h => h.2.2 (Or.inl (mem_zigzag_neg2 hc1))
      exact not_isAP_of_gap h1 h_m4 h_m3 h_m1 h_m2_out (by omega) (by omega) 2 (by omega)
  · exfalso
    have hgcd : Nat.gcd (-8 * (d1 : Int)).natAbs (-3 * (d1 : Int)).natAbs = d1 := by
      have h1' : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
      have h2' : (-3 * (d1 : Int)).natAbs = 3 * d1 := by rw [Int.natAbs_mul]; rfl
      rw [h1', h2', Nat.gcd_mul_right]
      have h83 : Nat.gcd 8 3 = 1 := rfl
      rw [h83, Nat.one_mul]
    have hdvd2 : (Nat.gcd (-8 * (d1 : Int)).natAbs (-3 * (d1 : Int)).natAbs : Int) ∣ (d1 : Int) := by
      rw [hgcd]; exact Int.dvd_refl _
    exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
      (by omega) (by omega) hdvd2 h2
  · exact False.elim (hk_notC (Or.inl (mem_zigzag_neg2 hc1)))
  · exact False.elim (cross_orbit_rescue_pair_not_in_Pd d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb h2)
  · exact False.elim (hk_notC (Or.inl ⟨0, by omega, by simp⟩))
  · right
    by_cases hm6 : inC2 (-6 * (d1 : Int))
    · have hm2_eq : m2 = 3 * m1 := by
        have h6orb : InOddOrbit (3 * m1) (-6 * (d1 : Int)) := inOddOrbit_mul_neg6 hm1_orb
        exact (inOddOrbit_unique h6orb (hC2_orb _ hm6)).symm
      exact ⟨rfl, hm6, hm2_eq⟩
    · exfalso
      have hgcd : Nat.gcd (-8 * (d1 : Int)).natAbs (2 * (d1 : Int)).natAbs = 2 * d1 := by
        have h1' : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
        have h2' : (2 * (d1 : Int)).natAbs = 2 * d1 := by rw [Int.natAbs_mul]; rfl
        rw [h1', h2']
        exact Nat.gcd_eq_right ⟨4, by omega⟩
      have hdvd2 : (Nat.gcd (-8 * (d1 : Int)).natAbs (2 * (d1 : Int)).natAbs : Int) ∣ (2 * (d1 : Int)) := by
        rw [hgcd, Int.natCast_mul]; exact Int.dvd_refl _
      have hm4_notC2 : ¬ inC2 (-4 * (d1 : Int)) := fun h =>
        inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb (-4) 2 rfl) (hC2_orb _ h)
      have hp2_notC2 : ¬ inC2 (2 * (d1 : Int)) := fun h =>
        inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb 2 1 rfl) (hC2_orb _ h)
      have h_m6 : inAmin (-8 * d1) (2 * d1) (-6 * d1) ∧ (-6 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-6 * d1) := by
        refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd2 ⟨-3, by omega⟩⟩, by omega, ?_⟩
        rintro (ha | hb)
        · exact not_inZigzag_mul_small hd1 (-6) (by omega) (by omega) (by omega) (by omega) (by omega) ha
        · exact hm6 hb
      have h_m4 : inAmin (-8 * d1) (2 * d1) (-4 * d1) ∧ (-4 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-4 * d1) := by
        refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd2 ⟨-2, by omega⟩⟩, by omega, ?_⟩
        rintro (ha | hb)
        · exact not_inZigzag_mul_small hd1 (-4) (by omega) (by omega) (by omega) (by omega) (by omega) ha
        · exact hm4_notC2 hb
      have h_p2 : inAmin (-8 * d1) (2 * d1) (2 * d1) ∧ (2 * (d1 : Int)) ≠ 0 ∧ ¬ inC (2 * d1) := by
        refine ⟨⟨by omega, by omega, hdvd2⟩, by omega, ?_⟩
        rintro (ha | hb)
        · exact not_inZigzag_mul_small hd1 2 (by omega) (by omega) (by omega) (by omega) (by omega) ha
        · exact hp2_notC2 hb
      have h_m2_out : ¬ (inAmin (-8 * d1) (2 * d1) (-2 * d1) ∧ (-2 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-2 * d1)) :=
        fun h => h.2.2 (Or.inl (mem_zigzag_neg2 hc1))
      exact not_isAP_of_gap h2 h_m6 h_m4 h_p2 h_m2_out (by omega) (by omega) 2 (by omega)
  · exfalso
    have hgcd : Nat.gcd (-8 * (d1 : Int)).natAbs (3 * (d1 : Int)).natAbs = d1 := by
      have h1' : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
      have h2' : (3 * (d1 : Int)).natAbs = 3 * d1 := by rw [Int.natAbs_mul]; rfl
      rw [h1', h2', Nat.gcd_mul_right]
      have h83 : Nat.gcd 8 3 = 1 := rfl
      rw [h83, Nat.one_mul]
    have hdvd2 : (Nat.gcd (-8 * (d1 : Int)).natAbs (3 * (d1 : Int)).natAbs : Int) ∣ (d1 : Int) := by
      rw [hgcd]; exact Int.dvd_refl _
    exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
      (by omega) (by omega) hdvd2 h2
  · exact False.elim (hk_notC (Or.inl (mem_zigzag_pos4 hc1)))
  · exfalso
    have hgcd : Nat.gcd (-8 * (d1 : Int)).natAbs (5 * (d1 : Int)).natAbs = d1 := by
      have h1' : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
      have h2' : (5 * (d1 : Int)).natAbs = 5 * d1 := by rw [Int.natAbs_mul]; rfl
      rw [h1', h2', Nat.gcd_mul_right]
      have h85 : Nat.gcd 8 5 = 1 := rfl
      rw [h85, Nat.one_mul]
    have hdvd2 : (Nat.gcd (-8 * (d1 : Int)).natAbs (5 * (d1 : Int)).natAbs : Int) ∣ (d1 : Int) := by
      rw [hgcd]; exact Int.dvd_refl _
    exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
      (by omega) (by omega) hdvd2 h2
  · exfalso
    have hgcd : Nat.gcd (-8 * (d1 : Int)).natAbs (6 * (d1 : Int)).natAbs = 2 * d1 := by
      have h1' : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
      have h2' : (6 * (d1 : Int)).natAbs = 6 * d1 := by rw [Int.natAbs_mul]; rfl
      rw [h1', h2']
      have h8 : 8 * d1 = 4 * (2 * d1) := by omega
      have h6 : 6 * d1 = 3 * (2 * d1) := by omega
      rw [h8, h6, Nat.gcd_mul_right]
      have h43 : Nat.gcd 4 3 = 1 := rfl
      rw [h43, Nat.one_mul]
    have hdvd2 : (Nat.gcd (-8 * (d1 : Int)).natAbs (6 * (d1 : Int)).natAbs : Int) ∣ (2 * (d1 : Int)) := by
      rw [hgcd, Int.natCast_mul]; exact Int.dvd_refl _
    have hm4_notC2 : ¬ inC2 (-4 * (d1 : Int)) := fun h =>
      inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb (-4) 2 rfl) (hC2_orb _ h)
    have hp2_notC2 : ¬ inC2 (2 * (d1 : Int)) := fun h =>
      inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb 2 1 rfl) (hC2_orb _ h)
    have h_m4 : inAmin (-8 * d1) (6 * d1) (-4 * d1) ∧ (-4 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-4 * d1) := by
      refine ⟨⟨by omega, by omega, Int.dvd_trans hdvd2 ⟨-2, by omega⟩⟩, by omega, ?_⟩
      rintro (ha | hb)
      · exact not_inZigzag_mul_small hd1 (-4) (by omega) (by omega) (by omega) (by omega) (by omega) ha
      · exact hm4_notC2 hb
    have h_p2 : inAmin (-8 * d1) (6 * d1) (2 * d1) ∧ (2 * (d1 : Int)) ≠ 0 ∧ ¬ inC (2 * d1) := by
      refine ⟨⟨by omega, by omega, hdvd2⟩, by omega, ?_⟩
      rintro (ha | hb)
      · exact not_inZigzag_mul_small hd1 2 (by omega) (by omega) (by omega) (by omega) (by omega) ha
      · exact hp2_notC2 hb
    have h_p6 : inAmin (-8 * d1) (6 * d1) (6 * d1) ∧ (6 * (d1 : Int)) ≠ 0 ∧ ¬ inC (6 * d1) :=
      ⟨⟨by omega, by omega, Int.dvd_trans hdvd2 ⟨3, by omega⟩⟩, by omega, hk_notC⟩
    have h_m2_out : ¬ (inAmin (-8 * d1) (6 * d1) (-2 * d1) ∧ (-2 * (d1 : Int)) ≠ 0 ∧ ¬ inC (-2 * d1)) :=
      fun h => h.2.2 (Or.inl (mem_zigzag_neg2 hc1))
    exact not_isAP_of_gap_right h2 h_m4 h_p2 h_p6 h_m2_out (by omega) (by omega) 2 (by omega)
  · exfalso
    have hgcd : Nat.gcd (-8 * (d1 : Int)).natAbs (7 * (d1 : Int)).natAbs = d1 := by
      have h1' : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
      have h2' : (7 * (d1 : Int)).natAbs = 7 * d1 := by rw [Int.natAbs_mul]; rfl
      rw [h1', h2', Nat.gcd_mul_right]
      have h87 : Nat.gcd 8 7 = 1 := rfl
      rw [h87, Nat.one_mul]
    have hdvd2 : (Nat.gcd (-8 * (d1 : Int)).natAbs (7 * (d1 : Int)).natAbs : Int) ∣ (d1 : Int) := by
      rw [hgcd]; exact Int.dvd_refl _
    exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
      (by omega) (by omega) hdvd2 h2

/-! ### Section 5: Complete Two-Step Lemma-2 Closure No-Rescue Theorem -/

/-- **Main Theorem (Lemma 5b-ii Cross-Orbit No-Rescue, `cross_orbit_lemma5b_ii_no_rescue`)**:
    Let `C = C1 ∪ C2` with `C1 = {(-2)^j * d1 | 0 <= j < c1}` (`d1 > 0`, `c1 >= 4`, `d1 ∈ Orbit(m1)`)
    and `C2 ⊆ Orbit(m2)` (`m1 != m2` odd). Let `B : Int -> Prop` be ANY set satisfying:
    - `d1 ∈ B` and `-8*d1 ∈ B`,
    - `x = k * d1 ∈ B ∩ Q` (`k != 0`, `k*d1 ∉ C`),
    - Lemma 2 AP-closure: whenever `u, v ∈ B` and `aminQIsAP inC u v`, every `t ∈ A_min(u, v)` lies in `B`.
    Then `B` CANNOT keep all `Q`-pairs `(c, q)` (`c ∈ {d1, -8*d1}`, `q ∈ B ∩ Q`) inside `P_d`:
    there ALWAYS exists `c ∈ {d1, -8*d1}` and `q ∈ B ∩ Q` such that `¬ aminQIsAP inC c q`. -/
theorem cross_orbit_lemma5b_ii_no_rescue
    (d1 c1 m1 m2 : Nat) (inC2 B : Int -> Prop)
    (hd1 : 0 < d1) (hc1 : 4 ≤ c1)
    (hm1_pos : 0 < m1) (hm1_orb : InOddOrbit m1 (d1 : Int))
    (hne : m1 ≠ m2)
    (hC2_orb : ∀ y, inC2 y → InOddOrbit m2 y)
    (hB_d1 : B (d1 : Int)) (hB_m8 : B (-8 * (d1 : Int)))
    (hL2 : ∀ u v : Int, B u → B v →
      aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) u v →
      ∀ t : Int, inAmin u v t → B t)
    (k : Int) (hk0 : k ≠ 0)
    (hk_notC : ¬ (inZigzag d1 c1 (k * (d1 : Int)) ∨ inC2 (k * (d1 : Int))))
    (hB_x : B (k * (d1 : Int))) :
    ∃ c q : Int, (c = (d1 : Int) ∨ c = -8 * (d1 : Int)) ∧
      B q ∧ q ≠ 0 ∧ ¬ (inZigzag d1 c1 q ∨ inC2 q) ∧
      ¬ aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) c q := by
  let inC : Int -> Prop := fun y => inZigzag d1 c1 y ∨ inC2 y
  by_cases h1 : aminQIsAP inC (d1 : Int) (k * (d1 : Int))
  · by_cases h2 : aminQIsAP inC (-8 * (d1 : Int)) (k * (d1 : Int))
    · have hdich := cross_orbit_step7_d1_multiple_dichotomy d1 c1 m1 m2 inC2
        hd1 hc1 hm1_pos hm1_orb hne hC2_orb k hk0 hk_notC h1 h2
      have hm1_notC : ¬ inC (-1 * (d1 : Int)) := by
        rintro (ha | hb)
        · exact not_inZigzag_mul_small hd1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) ha
        · exact inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb (-1) 0 rfl) (hC2_orb _ hb)
      rcases hdich with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · have h_m1_inAmin : inAmin (d1 : Int) (-4 * (d1 : Int)) (-1 * (d1 : Int)) := by
          refine ⟨by omega, by omega, ?_⟩
          rw [gcd_d1_mul]
          exact ⟨-1, by omega⟩
        have hB_m1 : B (-1 * (d1 : Int)) := hL2 (d1 : Int) (-4 * (d1 : Int)) hB_d1 hB_x h1 (-1 * (d1 : Int)) h_m1_inAmin
        exact ⟨-8 * (d1 : Int), -1 * (d1 : Int), Or.inr rfl, hB_m1, by omega, hm1_notC,
          cross_orbit_rescue_pair_not_in_Pd d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb⟩
      · have hgcd2 : Nat.gcd (-8 * (d1 : Int)).natAbs (2 * (d1 : Int)).natAbs = 2 * d1 := by
          have h1' : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
          have h2' : (2 * (d1 : Int)).natAbs = 2 * d1 := by rw [Int.natAbs_mul]; rfl
          rw [h1', h2']
          exact Nat.gcd_eq_right ⟨4, by omega⟩
        have h_m4_inAmin : inAmin (-8 * (d1 : Int)) (2 * (d1 : Int)) (-4 * (d1 : Int)) := by
          refine ⟨by omega, by omega, ?_⟩
          rw [hgcd2, Int.natCast_mul]
          exact ⟨-2, by omega⟩
        have hB_m4 : B (-4 * (d1 : Int)) := hL2 (-8 * (d1 : Int)) (2 * (d1 : Int)) hB_m8 hB_x h2 (-4 * (d1 : Int)) h_m4_inAmin
        have hm4_notC : ¬ inC (-4 * (d1 : Int)) := by
          rintro (ha | hb)
          · exact not_inZigzag_mul_small hd1 (-4) (by omega) (by omega) (by omega) (by omega) (by omega) ha
          · exact inOddOrbit_disjoint hne (inOddOrbit_mul_pow2 hm1_orb (-4) 2 rfl) (hC2_orb _ hb)
        by_cases h_d1_m4 : aminQIsAP inC (d1 : Int) (-4 * (d1 : Int))
        · have h_m1_inAmin : inAmin (d1 : Int) (-4 * (d1 : Int)) (-1 * (d1 : Int)) := by
            refine ⟨by omega, by omega, ?_⟩
            rw [gcd_d1_mul]
            exact ⟨-1, by omega⟩
          have hB_m1 : B (-1 * (d1 : Int)) := hL2 (d1 : Int) (-4 * (d1 : Int)) hB_d1 hB_m4 h_d1_m4 (-1 * (d1 : Int)) h_m1_inAmin
          exact ⟨-8 * (d1 : Int), -1 * (d1 : Int), Or.inr rfl, hB_m1, by omega, hm1_notC,
            cross_orbit_rescue_pair_not_in_Pd d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb⟩
        · exact ⟨(d1 : Int), -4 * (d1 : Int), Or.inl rfl, hB_m4, by omega, hm4_notC, h_d1_m4⟩
    · exact ⟨-8 * (d1 : Int), k * (d1 : Int), Or.inr rfl, hB_x,
        Int.mul_ne_zero hk0 (by omega), hk_notC, h2⟩
  · exact ⟨(d1 : Int), k * (d1 : Int), Or.inl rfl, hB_x,
      Int.mul_ne_zero hk0 (by omega), hk_notC, h1⟩

/-- **Master Deficit Closure (`cross_orbit_lemma5b_ii_deficit_ge_3`)**:
    In the two-component cross-orbit regime (`(c - gWide) + gGood >= 2`), any blocked pair
    projection (`|B(C) \ K*_C| + |K_Q \ K*_Q| >= 1`) forces `|G| + 3 <= C(N, 2)`. -/
theorem cross_orbit_lemma5b_ii_deficit_ge_3
    (chooseN2 gCard c gWide gGood bC_unc kQ_unc : Nat)
    (hMaster : gCard + ((c - gWide) + gGood + bC_unc + kQ_unc) ≤ chooseN2)
    (hDelta2 : 2 ≤ (c - gWide) + gGood)
    (hBlocked : 1 ≤ bC_unc + kQ_unc) :
    gCard + 3 ≤ chooseN2 := by
  omega

#print axioms Erdos272CrossOrbitLemma5bii.two_pow_mul_odd_unique
#print axioms Erdos272CrossOrbitLemma5bii.inOddOrbit_disjoint
#print axioms Erdos272CrossOrbitLemma5bii.cross_orbit_neg5_to_neg1_not_AP
#print axioms Erdos272CrossOrbitLemma5bii.cross_orbit_pos2_to_pos8_not_AP
#print axioms Erdos272CrossOrbitLemma5bii.cross_orbit_step6_not_in_Pd
#print axioms Erdos272CrossOrbitLemma5bii.cross_orbit_rescue_pair_not_in_Pd
#print axioms Erdos272CrossOrbitLemma5bii.cross_orbit_step7_nonmultiple_dvd_d1
#print axioms Erdos272CrossOrbitLemma5bii.cross_orbit_step7_d1_multiple_dichotomy
#print axioms Erdos272CrossOrbitLemma5bii.cross_orbit_lemma5b_ii_no_rescue
#print axioms Erdos272CrossOrbitLemma5bii.cross_orbit_lemma5b_ii_deficit_ge_3

end Erdos272CrossOrbitLemma5bii
