/-!
# Erdos Problem #272 — Pure Algebraic Lean 4.36.0 Formalization of
# CROSS-ORBIT (Lemma 5b-ii) and Symmetric c = 6 (3+3) (Lemma 7)

Packet: `STRAT-549A7564FE` (`KONU-4-ONCU-ARGE-VITRIN`, `veira8897`)
Zero `sorry`, zero `decide`, zero `native_decide`, zero custom axioms.
Pure Lean 4.36.0 Init kernel.
-/

namespace Erdos272CrossOrbit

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

/-! ### Section 1: Odd-part orbit uniqueness and disjointness -/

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
theorem inOddOrbit_mul_small_pow2 {m1 : Nat} {d1 : Nat}
    (hd1 : InOddOrbit m1 (d1 : Int)) (a : Int) (r : Nat) (ha : a.natAbs = 2 ^ r) :
    InOddOrbit m1 (a * (d1 : Int)) := by
  rcases hd1 with ⟨hm1, k, hk⟩
  refine ⟨hm1, r + k, ?_⟩
  rw [Int.natAbs_mul, ha, hk, ← Nat.mul_assoc, ← Nat.pow_add]

/-- Multiplying an element of odd-part orbit `m1` by an odd integer `a` lands in orbit `|a| * m1`. -/
theorem inOddOrbit_mul_odd {m1 : Nat} {d1 : Nat}
    (hd1 : InOddOrbit m1 (d1 : Int)) (a : Int) (ha : a.natAbs % 2 = 1) :
    InOddOrbit (a.natAbs * m1) (a * (d1 : Int)) := by
  rcases hd1 with ⟨hm1, k, hk⟩
  refine ⟨?_, k, ?_⟩
  · rw [Nat.mul_mod, ha, hm1]
  · rw [Int.natAbs_mul, hk]
    rw [Nat.mul_left_comm]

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

/-! ### Section 3: CROSS-ORBIT (Lemma 5b-ii) Pure Algebraic Proofs -/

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

/-- **Lemma 5b-ii Core Obstruction (`cross_orbit_neg5_to_neg1_not_AP`)**:
    For ANY `d1 > 0` in odd-part orbit `m1`, `c1 >= 4`, ANY `m2 != m1` (odd),
    and ANY cross-orbit component `C2 ⊆ InOddOrbit m2`, no pair `(u, v)` whose `A_min(u, v)`
    covers `[-5*d1, -d1]` with step dividing `d1` can have `A_min(u, v) ∩ Q` be an AP. -/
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
    inOddOrbit_disjoint hne (inOddOrbit_mul_small_pow2 hm1_orb (-4) 2 rfl) (hC2_orb _ h)
  have hm1_notC2 : ¬ inC2 (-1 * (d1 : Int)) := fun h =>
    inOddOrbit_disjoint hne (inOddOrbit_mul_small_pow2 hm1_orb (-1) 0 rfl) (hC2_orb _ h)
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
    intro h
    exact h.2.2 (Or.inl (mem_zigzag_neg2 hc1))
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

/-- **Theorem (Lemma 5b-ii, Part 1 — `cross_orbit_step6_not_in_Pd`)**:
    Universally for ALL `d1 > 0`, `c1 >= 4`, odd `m1 != m2`, and ANY `C2 ⊆ InOddOrbit m2`,
    the far pair `p1 = {d1, -8*d1}` CANNOT lie in `P_{d1}`. -/
theorem cross_orbit_step6_not_in_Pd
    (d1 c1 m1 m2 : Nat) (inC2 : Int -> Prop)
    (hd1 : 0 < d1) (hc1 : 4 ≤ c1)
    (hm1_pos : 0 < m1) (hm1_orb : InOddOrbit m1 (d1 : Int))
    (hne : m1 ≠ m2)
    (hC2_orb : ∀ y, inC2 y → InOddOrbit m2 y) :
    ¬ aminQIsAP (fun y => inZigzag d1 c1 y ∨ inC2 y) (d1 : Int) (-8 * (d1 : Int)) := by
  have hgcd : Nat.gcd (d1 : Int).natAbs (-8 * (d1 : Int)).natAbs = d1 := by
    have h1 : (d1 : Int).natAbs = d1 := Int.natAbs_natCast d1
    have h2 : (-8 * (d1 : Int)).natAbs = 8 * d1 := by rw [Int.natAbs_mul]; rfl
    rw [h1, h2]
    exact Nat.gcd_eq_left ⟨8, by omega⟩
  have hdvd : (Nat.gcd (d1 : Int).natAbs (-8 * (d1 : Int)).natAbs : Int) ∣ (d1 : Int) := by
    rw [hgcd]; exact Int.dvd_refl _
  exact cross_orbit_neg5_to_neg1_not_AP d1 c1 m1 m2 inC2 hd1 hc1 hm1_pos hm1_orb hne hC2_orb
    (by omega) (by omega) hdvd

/-- **Theorem (Lemma 5b-ii, Part 2 — `cross_orbit_rescue_pair_not_in_Pd`)**:
    Under Lemma 2 closure (`A_min(u, x) ⊆ B`), the cross-orbit hole-rescue attempts
    (such as `-3*d1 ∈ C2, x = -4*d1` or `-6*d1 ∈ C2, x = 2*d1`) force `-d1 ∈ B ∩ Q`,
    creating the bad `Q`-pair `{-8*d1, -d1} ⊆ B`. Universally, `{-8*d1, -d1} ∉ P_{d1}`. -/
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

/-! ### Section 4: Symmetric `c = 6 (3+3)` Analytical Closure (Lemma 7) -/

/-- The `c = 6 (3+3)` two-component set `C = {d1, -2*d1, 4*d1, s2*d2, -2*s2*d2, 4*s2*d2}`. -/
def inC33 (d1 d2 : Nat) (s2 : Int) (y : Int) : Prop :=
  y = (d1 : Int) ∨ y = -2 * (d1 : Int) ∨ y = 4 * (d1 : Int) ∨
  y = s2 * (d2 : Int) ∨ y = -2 * s2 * (d2 : Int) ∨ y = 4 * s2 * (d2 : Int)

private theorem gcd_odd_mul4_eq_one {d1 d2 : Nat}
    (hcop : Nat.gcd d1 d2 = 1) (hodd : d1 % 2 = 1) : Nat.gcd d1 (4 * d2) = 1 := by
  have h2 : Nat.gcd d1 2 = 1 := by
    have hdvd : Nat.gcd d1 2 ∣ 2 := Nat.gcd_dvd_right d1 2
    have hdvd1 : Nat.gcd d1 2 ∣ d1 := Nat.gcd_dvd_left d1 2
    have hle : Nat.gcd d1 2 ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < Nat.gcd d1 2 := Nat.gcd_pos_of_pos_right d1 (by omega)
    by_cases h2eq : Nat.gcd d1 2 = 2
    · rw [h2eq] at hdvd1; rcases hdvd1 with ⟨q, hq⟩; omega
    · omega
  have h4 : Nat.gcd d1 4 = 1 := by
    have h := Nat.Coprime.mul_right h2 h2
    exact h
  exact Nat.Coprime.mul_right h4 hcop

/-- **Lemma 7a (`c6_33_odd_d1_not_in_Pd`)**:
    For ALL `1 <= d1 < d2`, `gcd(d1, d2) = 1`, `d2 >= 3`, `d1` odd, and `s2 ∈ {+1, -1}`,
    the cross pair `p = {d1, 4*s2*d2}` satisfies `¬ aminQIsAP (inC33 d1 d2 s2) d1 (4*s2*d2)`. -/
theorem c6_33_odd_d1_not_in_Pd (d1 d2 : Nat) (s2 : Int)
    (hd1 : 1 ≤ d1) (hd12 : d1 < d2) (hd2 : 3 ≤ d2)
    (hcop : Nat.gcd d1 d2 = 1) (hodd : d1 % 2 = 1)
    (hs2 : s2 = 1 ∨ s2 = -1) :
    ¬ aminQIsAP (inC33 d1 d2 s2) (d1 : Int) (4 * s2 * (d2 : Int)) := by
  intro hAP
  have hgcd : Nat.gcd (d1 : Int).natAbs (4 * s2 * (d2 : Int)).natAbs = 1 := by
    have h1 : (d1 : Int).natAbs = d1 := Int.natAbs_natCast d1
    have h2 : (4 * s2 * (d2 : Int)).natAbs = 4 * d2 := by
      rcases hs2 with rfl | rfl
      · simp only [Int.mul_one]; rw [Int.natAbs_mul]; rfl
      · have : (4 * (-1 : Int) * (d2 : Int)) = (-4 : Int) * (d2 : Int) := by omega
        rw [this, Int.natAbs_mul]; rfl
    rw [h1, h2]
    exact gcd_odd_mul4_eq_one hcop hodd
  have hdvd1 : ∀ t : Int, (Nat.gcd (d1 : Int).natAbs (4 * s2 * (d2 : Int)).natAbs : Int) ∣ t := by
    intro t; rw [hgcd]; exact Int.one_dvd t
  rcases hs2 with rfl | rfl
  · have h_x2 : inAmin d1 (4 * 1 * d2) (4 * (d2 : Int) - 2) ∧ (4 * (d2 : Int) - 2) ≠ 0 ∧
        ¬ inC33 d1 d2 1 (4 * (d2 : Int) - 2) := by
      refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
      unfold inC33; omega
    have h_x3 : inAmin d1 (4 * 1 * d2) (4 * (d2 : Int) - 1) ∧ (4 * (d2 : Int) - 1) ≠ 0 ∧
        ¬ inC33 d1 d2 1 (4 * (d2 : Int) - 1) := by
      refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
      unfold inC33; omega
    have h_g : ¬ (inAmin d1 (4 * 1 * d2) (4 * (d1 : Int)) ∧ (4 * (d1 : Int)) ≠ 0 ∧
        ¬ inC33 d1 d2 1 (4 * (d1 : Int))) := by
      intro h; exact h.2.2 (Or.inr (Or.inr (Or.inl rfl)))
    by_cases hd1_eq1 : d1 = 1
    · have h_x1 : inAmin d1 (4 * 1 * d2) 2 ∧ (2 : Int) ≠ 0 ∧ ¬ inC33 d1 d2 1 2 := by
        refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
        unfold inC33; omega
      exact not_isAP_of_gap_right hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
        (4 * d2 - 1 - 4 * d1) (by omega)
    · have h_x1 : inAmin d1 (4 * 1 * d2) 1 ∧ (1 : Int) ≠ 0 ∧ ¬ inC33 d1 d2 1 1 := by
        refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
        unfold inC33; omega
      exact not_isAP_of_gap_right hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
        (4 * d2 - 1 - 4 * d1) (by omega)
  · have h_x1 : inAmin d1 (4 * (-1) * d2) (-4 * (d2 : Int) + 1) ∧ (-4 * (d2 : Int) + 1) ≠ 0 ∧
        ¬ inC33 d1 d2 (-1) (-4 * (d2 : Int) + 1) := by
      refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
      unfold inC33; omega
    have h_x2 : inAmin d1 (4 * (-1) * d2) (-4 * (d2 : Int) + 2) ∧ (-4 * (d2 : Int) + 2) ≠ 0 ∧
        ¬ inC33 d1 d2 (-1) (-4 * (d2 : Int) + 2) := by
      refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
      unfold inC33; omega
    have h_x3 : inAmin d1 (4 * (-1) * d2) (-1) ∧ (-1 : Int) ≠ 0 ∧
        ¬ inC33 d1 d2 (-1) (-1) := by
      refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
      unfold inC33; omega
    have h_g : ¬ (inAmin d1 (4 * (-1) * d2) (-2 * (d1 : Int)) ∧ (-2 * (d1 : Int)) ≠ 0 ∧
        ¬ inC33 d1 d2 (-1) (-2 * (d1 : Int))) := by
      intro h; exact h.2.2 (Or.inr (Or.inl rfl))
    exact not_isAP_of_gap hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
      (4 * d2 - 1 - 2 * d1) (by omega)

/-- **Lemma 7b (`c6_33_even_d1_not_in_Pd`)**:
    For ALL `2 <= d1 < d2`, `gcd(d1, d2) = 1`, `d1` even, `d2` odd, and `s2 ∈ {+1, -1}`,
    the cross pair `p = {4*d1, s2*d2}` satisfies `¬ aminQIsAP (inC33 d1 d2 s2) (4*d1) (s2*d2)`. -/
theorem c6_33_even_d1_not_in_Pd (d1 d2 : Nat) (s2 : Int)
    (hd1 : 2 ≤ d1) (hd12 : d1 < d2)
    (hcop : Nat.gcd d1 d2 = 1) (hodd2 : d2 % 2 = 1)
    (hs2 : s2 = 1 ∨ s2 = -1) :
    ¬ aminQIsAP (inC33 d1 d2 s2) (4 * (d1 : Int)) (s2 * (d2 : Int)) := by
  intro hAP
  have hgcd : Nat.gcd (4 * (d1 : Int)).natAbs (s2 * (d2 : Int)).natAbs = 1 := by
    have h1 : (4 * (d1 : Int)).natAbs = 4 * d1 := by rw [Int.natAbs_mul]; rfl
    have h2 : (s2 * (d2 : Int)).natAbs = d2 := by
      rcases hs2 with rfl | rfl
      · simp
      · rw [Int.natAbs_mul]; simp
    rw [h1, h2, Nat.gcd_comm]
    exact gcd_odd_mul4_eq_one (by rw [Nat.gcd_comm]; exact hcop) hodd2
  have hdvd1 : ∀ t : Int, (Nat.gcd (4 * (d1 : Int)).natAbs (s2 * (d2 : Int)).natAbs : Int) ∣ t := by
    intro t; rw [hgcd]; exact Int.one_dvd t
  rcases hs2 with rfl | rfl
  · have h_x1 : inAmin (4 * d1) (1 * d2) 1 ∧ (1 : Int) ≠ 0 ∧ ¬ inC33 d1 d2 1 1 := by
      refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
      unfold inC33; omega
    have h_g : ¬ (inAmin (4 * d1) (1 * d2) (d1 : Int) ∧ (d1 : Int) ≠ 0 ∧
        ¬ inC33 d1 d2 1 (d1 : Int)) := by
      intro h; exact h.2.2 (Or.inl rfl)
    by_cases hbig : 4 * d1 < d2
    · by_cases heq1 : d2 = 4 * d1 + 1
      · have h_x2 : inAmin (4 * d1) (1 * d2) (4 * (d1 : Int) - 2) ∧ (4 * (d1 : Int) - 2) ≠ 0 ∧
            ¬ inC33 d1 d2 1 (4 * (d1 : Int) - 2) := by
          refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
          unfold inC33; omega
        have h_x3 : inAmin (4 * d1) (1 * d2) (4 * (d1 : Int) - 1) ∧ (4 * (d1 : Int) - 1) ≠ 0 ∧
            ¬ inC33 d1 d2 1 (4 * (d1 : Int) - 1) := by
          refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
          unfold inC33; omega
        exact not_isAP_of_gap_right hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
          (3 * d1 - 1) (by omega)
      · have h_x2 : inAmin (4 * d1) (1 * d2) ((d2 : Int) - 2) ∧ ((d2 : Int) - 2) ≠ 0 ∧
            ¬ inC33 d1 d2 1 ((d2 : Int) - 2) := by
          refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
          unfold inC33; omega
        have h_x3 : inAmin (4 * d1) (1 * d2) ((d2 : Int) - 1) ∧ ((d2 : Int) - 1) ≠ 0 ∧
            ¬ inC33 d1 d2 1 ((d2 : Int) - 1) := by
          refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
          unfold inC33; omega
        exact not_isAP_of_gap_right hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
          (d2 - 1 - d1) (by omega)
    · by_cases hd2_top : d2 = 4 * d1 - 1
      · have h_x2 : inAmin (4 * d1) (1 * d2) (4 * (d1 : Int) - 3) ∧ (4 * (d1 : Int) - 3) ≠ 0 ∧
            ¬ inC33 d1 d2 1 (4 * (d1 : Int) - 3) := by
          refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
          unfold inC33; omega
        have h_x3 : inAmin (4 * d1) (1 * d2) (4 * (d1 : Int) - 2) ∧ (4 * (d1 : Int) - 2) ≠ 0 ∧
            ¬ inC33 d1 d2 1 (4 * (d1 : Int) - 2) := by
          refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
          unfold inC33; omega
        exact not_isAP_of_gap_right hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
          (3 * d1 - 2) (by omega)
      · have h_x2 : inAmin (4 * d1) (1 * d2) (4 * (d1 : Int) - 2) ∧ (4 * (d1 : Int) - 2) ≠ 0 ∧
            ¬ inC33 d1 d2 1 (4 * (d1 : Int) - 2) := by
          refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
          unfold inC33; omega
        have h_x3 : inAmin (4 * d1) (1 * d2) (4 * (d1 : Int) - 1) ∧ (4 * (d1 : Int) - 1) ≠ 0 ∧
            ¬ inC33 d1 d2 1 (4 * (d1 : Int) - 1) := by
          refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
          unfold inC33; omega
        exact not_isAP_of_gap_right hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
          (3 * d1 - 1) (by omega)
  · have h_x1 : inAmin (4 * d1) ((-1) * d2) (-1) ∧ (-1 : Int) ≠ 0 ∧ ¬ inC33 d1 d2 (-1) (-1) := by
      refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
      unfold inC33; omega
    have h_g : ¬ (inAmin (4 * d1) ((-1) * d2) 0 ∧ (0 : Int) ≠ 0 ∧ ¬ inC33 d1 d2 (-1) 0) := by
      intro h; exact h.2.1 rfl
    by_cases hhit : 2 * d2 = 4 * d1 - 2
    · have h_x2 : inAmin (4 * d1) ((-1) * d2) (4 * (d1 : Int) - 4) ∧ (4 * (d1 : Int) - 4) ≠ 0 ∧
          ¬ inC33 d1 d2 (-1) (4 * (d1 : Int) - 4) := by
        refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
        unfold inC33; omega
      have h_x3 : inAmin (4 * d1) ((-1) * d2) (4 * (d1 : Int) - 3) ∧ (4 * (d1 : Int) - 3) ≠ 0 ∧
          ¬ inC33 d1 d2 (-1) (4 * (d1 : Int) - 3) := by
        refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
        unfold inC33; omega
      exact not_isAP_of_gap_right hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
        (4 * d1 - 3) (by omega)
    · have h_x2 : inAmin (4 * d1) ((-1) * d2) (4 * (d1 : Int) - 2) ∧ (4 * (d1 : Int) - 2) ≠ 0 ∧
          ¬ inC33 d1 d2 (-1) (4 * (d1 : Int) - 2) := by
        refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
        unfold inC33; omega
      have h_x3 : inAmin (4 * d1) ((-1) * d2) (4 * (d1 : Int) - 1) ∧ (4 * (d1 : Int) - 1) ≠ 0 ∧
          ¬ inC33 d1 d2 (-1) (4 * (d1 : Int) - 1) := by
        refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩
        unfold inC33; omega
      exact not_isAP_of_gap_right hAP h_x1 h_x2 h_x3 h_g (by omega) (by omega)
        (4 * d1 - 1) (by omega)

/-- **Lemma 7c (`c6_33_sporadic_2_3_blocked_pair`)**:
    In the unique sporadic `(d1, d2, s2) = (2, 3, +1)` configuration `C = {-6, -4, 2, 3, 8, 12}`,
    the pair `{-4, 3}` satisfies `¬ aminQIsAP (inC33 2 3 1) (-4) 3` (since `-3, -2, 1 ∈ Q` and `0 ∉ Q`). -/
theorem c6_33_sporadic_2_3_blocked_pair :
    ¬ aminQIsAP (inC33 2 3 1) (-4 : Int) (3 : Int) := by
  intro hAP
  have hgcd : Nat.gcd (-4 : Int).natAbs (3 : Int).natAbs = 1 := rfl
  have hdvd1 : ∀ t : Int, (Nat.gcd (-4 : Int).natAbs (3 : Int).natAbs : Int) ∣ t := by
    intro t; rw [hgcd]; exact Int.one_dvd t
  have h_m3 : inAmin (-4) 3 (-3) ∧ (-3 : Int) ≠ 0 ∧ ¬ inC33 2 3 1 (-3) := by
    refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩; unfold inC33; omega
  have h_m2 : inAmin (-4) 3 (-2) ∧ (-2 : Int) ≠ 0 ∧ ¬ inC33 2 3 1 (-2) := by
    refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩; unfold inC33; omega
  have h_p1 : inAmin (-4) 3 1 ∧ (1 : Int) ≠ 0 ∧ ¬ inC33 2 3 1 1 := by
    refine ⟨⟨by omega, by omega, hdvd1 _⟩, by omega, ?_⟩; unfold inC33; omega
  have h_0 : ¬ (inAmin (-4) 3 0 ∧ (0 : Int) ≠ 0 ∧ ¬ inC33 2 3 1 0) := fun h => h.2.1 rfl
  exact not_isAP_of_gap hAP h_m3 h_m2 h_p1 h_0 (by omega) (by omega) 3 (by omega)

/-! ### Section 5: Master Deficit Bridge Theorem -/

/-- **Theorem (`cross_orbit_deficit_ge_3`)**:
    Whenever `(c - gWide) + gGood >= 2` (two cost-1 components `Delta = 2`) and at least one
    blocked pair forces `|B(C) \ K*_C| + |K_Q \ K*_Q| >= 1`, the master deficit inequality
    yields `|G| + 3 <= C(N, 2)`. -/
theorem cross_orbit_deficit_ge_3
    (chooseN2 gCard c gWide gGood bC_unc kQ_unc : Nat)
    (hMaster : gCard + ((c - gWide) + gGood + bC_unc + kQ_unc) ≤ chooseN2)
    (hDelta2 : 2 ≤ (c - gWide) + gGood)
    (hBlocked : 1 ≤ bC_unc + kQ_unc) :
    gCard + 3 ≤ chooseN2 := by
  omega

#print axioms Erdos272CrossOrbit.two_pow_mul_odd_unique
#print axioms Erdos272CrossOrbit.inOddOrbit_disjoint
#print axioms Erdos272CrossOrbit.cross_orbit_step6_not_in_Pd
#print axioms Erdos272CrossOrbit.cross_orbit_rescue_pair_not_in_Pd
#print axioms Erdos272CrossOrbit.c6_33_odd_d1_not_in_Pd
#print axioms Erdos272CrossOrbit.c6_33_even_d1_not_in_Pd
#print axioms Erdos272CrossOrbit.c6_33_sporadic_2_3_blocked_pair
#print axioms Erdos272CrossOrbit.cross_orbit_deficit_ge_3

end Erdos272CrossOrbit
