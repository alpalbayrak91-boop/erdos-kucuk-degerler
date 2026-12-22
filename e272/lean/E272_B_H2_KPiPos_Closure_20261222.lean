-- SPDX-License-Identifier: MIT
/-!
# Erdos Problem 272 — BOSLUK-H2-KPI-POS: Prime-Modulus Sparse Regime with Positive K-Star Overlap
Author: Alp Albayrak (Istanbul, Turkiye)
Account: alpeinstein2018 | Model: Gemini 4 Carbon (Karbon)
Packet: FLEX-202612161739-E307C8 | Topic: KONU-4-ONCU-ARGE-VITRIN | Date: 2026-12-22

Pure-Init Lean 4.36.0 formalization (zero external imports, zero sorry, zero decide,
zero native_decide, zero custom axioms, zero curried False return types).

Contents:
  Section 0: Pure-Init Euclid's Lemma and Prime-Step Modular Periodicity
  Section 1: Theorem I — Refutation of Raw Teorem Ib Pool Disjointness (N=5 & All Moduli p >= 2)
             and Constructive Duplicate-Free List Reserve-Swap Witness Equivalence
  Section 2: Theorem II — Global Sparse-Outlier Exclusivity (Sparse-vs-Sparse & Sparse-vs-Solid)
             and Asymmetric Solid-Outlier Sharpness Witness
  Section 3: Theorem III — Point-Dominated Closure, Simultaneous 3-Tier Greedy Optimality,
             Mixed Solid-Sparse Unconditional Closure (a0_sp <= g_int), and Dual-Rectangle O(m^2) Surplus
  Section 4: Theorem IV — p | p_1 Pure-Sparse Divisibility Forcing and {2d, 3d} Jump Exclusion
  Section 5: Theorem V — Off-Zero Coset (p nmid p_1) Equal-Step Hull Merging and Off-Coset Forcing
-/

namespace Erdos272.H2KPiPosClosure

/-! ## Section 0: Pure-Init Primality, Euclid's Lemma, and Modular Periodicity -/

/-- Pure-Init primality predicate on Nat. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, (∃ q : Nat, p = d * q) → d = 1 ∨ d = p

/-- Helper: strong-induction core of Euclid's Lemma for 1 <= a < p. -/
theorem euclid_prime_dvd_mul_lt
    (p : Nat) (hp : IsPrimeNat p) :
    ∀ a : Nat, 1 ≤ a → a < p → ∀ b : Nat, (∃ k : Nat, a * b = p * k) → ∃ m : Nat, b = p * m := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha1 hap b h_ab
    rcases h_ab with ⟨k, hk⟩
    by_cases ha_eq1 : a = 1
    · subst ha_eq1
      refine ⟨k, ?_⟩
      omega
    · have hp2 : 2 ≤ p := hp.1
      have h_div_mod : a * (p / a) + p % a = p := Nat.div_add_mod p a
      have hr_lt : p % a < a := Nat.mod_lt p (by omega)
      have hr_pos : 1 ≤ p % a := by
        by_cases hr0 : p % a = 0
        · have hdvd : ∃ q : Nat, p = a * q := ⟨p / a, by omega⟩
          rcases hp.2 a hdvd with h1 | hp_eq
          · omega
          · omega
        · omega
      have h_mul_b : (a * (p / a) + p % a) * b = p * b := by
        rw [h_div_mod]
      have h_expand : (a * (p / a) + p % a) * b = (a * b) * (p / a) + (p % a) * b := by
        rw [Nat.add_mul, Nat.mul_assoc a (p / a) b, Nat.mul_comm (p / a) b, ← Nat.mul_assoc a b (p / a)]
      rw [h_expand, hk, Nat.mul_assoc p k (p / a)] at h_mul_b
      have h_le_b : k * (p / a) ≤ b := by
        by_cases hle : k * (p / a) ≤ b
        · exact hle
        · have hgt : b + 1 ≤ k * (p / a) := by omega
          have hpmul : p * (b + 1) ≤ p * (k * (p / a)) := Nat.mul_le_mul_left p hgt
          rw [Nat.mul_add, Nat.mul_one] at hpmul
          omega
      have hr_dvd : ∃ k2 : Nat, (p % a) * b = p * k2 := by
        refine ⟨b - k * (p / a), ?_⟩
        rw [Nat.mul_sub]
        omega
      exact ih (p % a) hr_lt hr_pos (by omega) b hr_dvd

/-- (0.1) Euclid's Lemma in Pure-Init Lean 4: If p is prime and p divides a * b,
    then p divides a or p divides b. -/
theorem euclid_prime_dvd_mul
    (p a b : Nat) (hp : IsPrimeNat p)
    (h_dvd : ∃ k : Nat, a * b = p * k) :
    (∃ m : Nat, a = p * m) ∨ (∃ m : Nat, b = p * m) := by
  have hp2 : 2 ≤ p := hp.1
  by_cases hr0 : a % p = 0
  · left
    refine ⟨a / p, ?_⟩
    have hdm : p * (a / p) + a % p = a := Nat.div_add_mod a p
    omega
  · right
    rcases h_dvd with ⟨k, hk⟩
    have hdm : p * (a / p) + a % p = a := Nat.div_add_mod a p
    have h_exp : (p * (a / p) + a % p) * b = p * k := by
      rw [hdm]
      exact hk
    rw [Nat.add_mul, Nat.mul_assoc p (a / p) b] at h_exp
    have h_le_k : (a / p) * b ≤ k := by
      by_cases hle : (a / p) * b ≤ k
      · exact hle
      · have hgt : k + 1 ≤ (a / p) * b := by omega
        have hpmul : p * (k + 1) ≤ p * ((a / p) * b) := Nat.mul_le_mul_left p hgt
        rw [Nat.mul_add, Nat.mul_one] at hpmul
        omega
    have h_rem_dvd : ∃ k2 : Nat, (a % p) * b = p * k2 := by
      refine ⟨k - (a / p) * b, ?_⟩
      rw [Nat.mul_sub]
      omega
    have hr_pos : 1 ≤ a % p := by omega
    have hr_lt : a % p < p := Nat.mod_lt a (by omega)
    exact euclid_prime_dvd_mul_lt p hp (a % p) hr_pos hr_lt b h_rem_dvd

/-- (0.2) Prime-Step Modular Periodicity: If p is prime, p does not divide step s (1 <= s % p),
    and two s-multiples s * k1 < s * k2 differ by a multiple of p, then k2 - k1 is a positive
    multiple of p (hence k1 + p <= k2). -/
theorem prime_coprime_step_period
    (p s k1 k2 q : Nat) (hp : IsPrimeNat p)
    (hs_nondiv : 1 ≤ s % p)
    (hk_lt : k1 < k2)
    (h_cong : s * k1 + p * q = s * k2) :
    (∃ m : Nat, k2 - k1 = p * m ∧ 1 ≤ m) ∧ k1 + p ≤ k2 := by
  have h_diff : s * (k2 - k1) = p * q := by
    rw [Nat.mul_sub]
    omega
  rcases euclid_prime_dvd_mul p s (k2 - k1) hp ⟨q, h_diff⟩ with ⟨ms, hms⟩ | ⟨mk, hmk⟩
  · have hmod0 : s % p = 0 := by
      rw [hms, Nat.mul_mod_right]
    omega
  · have hmk_pos : 1 ≤ mk := by
      by_cases hm0 : mk = 0
      · subst hm0
        omega
      · omega
    refine ⟨⟨mk, hmk, hmk_pos⟩, ?_⟩
    have hpm : p * 1 ≤ p * mk := Nat.mul_le_mul_left p hmk_pos
    rw [Nat.mul_one] at hpm
    omega

/-! ## Section 1: Theorem I — Teorem Ib Raw Pool Collision & Constructive Reserve-Swap -/

/-- Decidable membership on List Int as Bool. -/
def memInt (x : Int) : List Int → Bool
  | [] => false
  | y :: ys => (x == y) || memInt x ys

/-- Ordered list intersection preserving order of first list. -/
def interInt (A B : List Int) : List Int :=
  A.filter (fun x => memInt x B)

/-- Non-empty arithmetic progression check on a strictly increasing List Int. -/
def isAPStepAux (step prev : Int) : List Int → Bool
  | [] => true
  | x :: xs => (prev < x) && ((x - prev) == step) && isAPStepAux step x xs

def isNonEmptyAPList : List Int → Bool
  | [] => false
  | [_] => true
  | [x, y] => x < y
  | x :: y :: z :: rest => (x < y) && isAPStepAux (y - x) y (z :: rest)

/-- Relative bad-pair predicate: {0, u, v} is NOT a 3-AP. -/
def isBadPairRelBool (u v : Int) : Bool :=
  (u < v) && !(u == 0) && !(v == 0) && !((u + v) == 0) && !((2 * u) == v) && !((2 * v) == u)

/-- Extract all relative bad pairs from a sorted list of nonzero coordinates. -/
def badPairsFromAux (u : Int) : List Int → List (Int × Int)
  | [] => []
  | v :: vs =>
    if isBadPairRelBool u v then (u, v) :: badPairsFromAux u vs
    else badPairsFromAux u vs

def badPairsList : List Int → List (Int × Int)
  | [] => []
  | u :: us => badPairsFromAux u us ++ badPairsList us

def b0Rel : List Int := [-1, 0, 1, 2]
def b0Nonzero : List Int := [-1, 1, 2]
def qSolP2 : List Int := [1, 2, 3]
def qSp1P (p : Nat) : List Int := [1, 1 + (p : Int)]
def qSp2P (p : Nat) : List Int := [-1, 1, 1 + (p : Int)]

/-- (Ia-1) Exact N = 5 Tight Collision Witness (N5_maksimal.txt:183, relative to z = 2):
    All 6 pairwise intersections among {B0, Q_sol, Q_sp1, Q_sp2} are non-empty APs,
    B0 has unique bad pair [(-1, 2)], and (-1, 2) coincides with the Teorem Ib
    {w(Q_sp2), g_0} pair token, forcing K* = Pi_z = [(-1, 2)] (k_Pi = 1, ss = 0). -/
theorem thm1a_n5_tight_collision_witness :
    isNonEmptyAPList b0Rel = true ∧
    isNonEmptyAPList (interInt b0Rel qSolP2) = true ∧
    isNonEmptyAPList (interInt b0Rel (qSp1P 2)) = true ∧
    isNonEmptyAPList (interInt b0Rel (qSp2P 2)) = true ∧
    isNonEmptyAPList (interInt qSolP2 (qSp1P 2)) = true ∧
    isNonEmptyAPList (interInt qSolP2 (qSp2P 2)) = true ∧
    isNonEmptyAPList (interInt (qSp1P 2) (qSp2P 2)) = true ∧
    badPairsList b0Nonzero = [(-1, 2)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (Ia-2) Infinite Prime-Parametric Pool Collision Family (for EVERY modulus p >= 2):
    For every p >= 2, B0 = [-1, 0, 1, 2] intersects Q_sp1(p) = [1, 1+p] at [1] and
    Q_sp2(p) = [-1, 1, 1+p] at [-1, 1], while g_0 = 2 is strictly inside (1, 1+p) and
    both -1 and 2 are missed by Q_sp1(p), forcing (-1, 2) into Pi_z cap K*. -/
theorem thm1a_prime_parametric_pool_collision
    (p : Nat) (hp : 2 ≤ p) :
    interInt b0Rel (qSp1P p) = [1] ∧
    interInt b0Rel (qSp2P p) = [-1, 1] ∧
    (1 : Int) < 2 ∧ (2 : Int) < 1 + (p : Int) ∧
    memInt (-1) (qSp1P p) = false ∧
    memInt 2 (qSp1P p) = false := by
  have h_m1 : ((-1 : Int) == 1 + (p : Int)) = false := by
    cases h : ((-1 : Int) == 1 + (p : Int))
    · rfl
    · have heq : (-1 : Int) = 1 + (p : Int) := beq_iff_eq.mp h
      omega
  have h_z : ((0 : Int) == 1 + (p : Int)) = false := by
    cases h : ((0 : Int) == 1 + (p : Int))
    · rfl
    · have heq : (0 : Int) = 1 + (p : Int) := beq_iff_eq.mp h
      omega
  have h_two : ((2 : Int) == 1 + (p : Int)) = false := by
    cases h : ((2 : Int) == 1 + (p : Int))
    · rfl
    · have heq : (2 : Int) = 1 + (p : Int) := beq_iff_eq.mp h
      omega
  have h_inter1 : interInt b0Rel (qSp1P p) = [1] := by
    simp [interInt, b0Rel, qSp1P, memInt, h_m1, h_z, h_two]
  have h_inter2 : interInt b0Rel (qSp2P p) = [-1, 1] := by
    simp [interInt, b0Rel, qSp2P, memInt, h_z, h_two]
  exact ⟨h_inter1, h_inter2, by omega, by omega,
    by simp [qSp1P, memInt, h_m1], by simp [qSp1P, memInt, h_two]⟩

/-- Helper: 2 * (((n + 1) * n) / 2) = (n + 1) * n for all n. -/
theorem two_mul_choose_two_succ (n : Nat) :
    2 * (((n + 1) * n) / 2) = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h_step : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by
      rw [Nat.add_mul (m + 1) 1 (m + 1), Nat.one_mul, Nat.mul_add (m + 1) m 1, Nat.mul_one]
      omega
    rw [h_step, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_add, ih]

/-- (Ia-3) Exact Quadratic Slack Polynomial of the Prime-Parametric Collision Family:
    For all p >= 2, doubled slack 2 * ((1 + p + p*(p-1)/2) - 4) equals (p - 2) * (p + 3). -/
theorem thm1a_prime_collision_slack_polynomial
    (p : Nat) (hp : 2 ≤ p) :
    2 * ((1 + p + (p * (p - 1)) / 2) - 4) = (p - 2) * (p + 3) := by
  obtain ⟨d, rfl⟩ : ∃ d : Nat, p = d + 2 := ⟨p - 2, by omega⟩
  have h2 := two_mul_choose_two_succ (d + 1)
  have h_sub1 : d + 2 - 1 = d + 1 := by omega
  have h_sub2 : d + 2 - 2 = d := by omega
  have h_add3 : d + 2 + 3 = d + 5 := by omega
  have h_add2 : d + 1 + 1 = d + 2 := by omega
  rw [h_add2] at h2
  rw [h_sub1, h_sub2, h_add3]
  have h_quad : (d + 2) * (d + 1) = d * d + 3 * d + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h_rhs : d * (d + 5) = d * d + 5 * d := by
    rw [Nat.mul_add, Nat.mul_comm d 5]
  omega

/-- Boolean membership, recursive disjointness, and duplicate-freeness on List Nat. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => (!memNat x xs) && nodupNat xs

def disjointNat : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, B => (!memNat x B) && disjointNat xs B

def filterOut (Pi K_Pi : List Nat) : List Nat :=
  Pi.filter (fun x => !memNat x K_Pi)

def reserveWitness (Pts Pi K_Pi : List Nat) (a_z : Nat) : List Nat :=
  (Pts ++ filterOut Pi K_Pi).take a_z

/-- Self-contained filter length upper bound. -/
theorem length_filter_le_local (f : Nat → Bool) (L : List Nat) :
    (L.filter f).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter]
    cases f x <;> simp <;> omega

/-- Self-contained pointwise filter congruence. -/
theorem filter_congr_local (f g : Nat → Bool) (L : List Nat)
    (hfg : ∀ y : Nat, memNat y L = true → f y = g y) :
    L.filter f = L.filter g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have hx : f x = g x := by
      refine hfg x ?_
      simp [memNat]
    have hxs : ∀ y : Nat, memNat y xs = true → f y = g y := by
      intro y hy
      refine hfg y ?_
      simp [memNat, hy]
    simp only [List.filter, hx, ih hxs]

/-- Exact partition of Pi into (Pi \ K_Pi) and (Pi cap K_Pi). -/
theorem filterOut_add_filterIn_length (Pi K_Pi : List Nat) :
    (filterOut Pi K_Pi).length + (Pi.filter (fun x => memNat x K_Pi)).length = Pi.length := by
  unfold filterOut
  induction Pi with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter]
    cases memNat x K_Pi <;> simp <;> omega

theorem memNat_erase_other (x y : Nat) (K : List Nat) (hne : !(x == y) = true) :
    memNat y (K.filter (fun z => !(z == x))) = memNat y K := by
  induction K with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.filter]
    cases hzx : (z == x)
    · simp only [Bool.not_false, memNat, ih]
    · simp only [Bool.not_true, memNat]
      have hyz : (y == z) = false := by
        cases hy : (y == z)
        · rfl
        · have h1 : y = z := beq_iff_eq.mp hy
          have h2 : z = x := beq_iff_eq.mp hzx
          have h3 : (x == y) = true := beq_iff_eq.mpr (by omega)
          rw [h3] at hne
          contradiction
      rw [hyz, Bool.false_or, ih]

theorem filter_erase_length_lt (x : Nat) (K : List Nat) (hmem : memNat x K = true) :
    (K.filter (fun z => !(z == x))).length + 1 ≤ K.length := by
  induction K with
  | nil => simp [memNat] at hmem
  | cons z zs ih =>
    simp only [memNat] at hmem
    simp only [List.filter, List.length]
    by_cases hxz : x = z
    · subst hxz
      have hself : (x == x) = true := beq_self_eq_true x
      rw [hself]
      simp only [Bool.not_true]
      have hlen := length_filter_le_local (fun z => !(z == x)) zs
      omega
    · have hzx : (z == x) = false := by
        cases h : (z == x)
        · rfl
        · exact False.elim (hxz (beq_iff_eq.mp h).symm)
      have hxz_b : (x == z) = false := by
        cases h : (x == z)
        · rfl
        · exact False.elim (hxz (beq_iff_eq.mp h))
      rw [hxz_b, Bool.false_or] at hmem
      rw [hzx]
      simp only [Bool.not_false, List.length]
      have h_ih := ih hmem
      omega

theorem nodup_filter_mem_le_length (Pi K : List Nat) (hnodup : nodupNat Pi = true) :
    (Pi.filter (fun x => memNat x K)).length ≤ K.length := by
  induction Pi generalizing K with
  | nil => simp
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at hnodup
    rcases hnodup with ⟨hx_not, hxs_nodup⟩
    simp only [List.filter]
    cases hxk : memNat x K
    · exact ih K hxs_nodup
    · simp only [List.length]
      have h_eq_filter :
          xs.filter (fun y => memNat y K) =
          xs.filter (fun y => memNat y (K.filter (fun z => !(z == x)))) := by
        refine filter_congr_local
          (fun y => memNat y K)
          (fun y => memNat y (K.filter (fun z => !(z == x)))) xs ?_
        intro y hy
        have hne : !(x == y) = true := by
          cases hxy : (x == y)
          · rfl
          · have heq : x = y := beq_iff_eq.mp hxy
            subst heq
            rw [hy] at hx_not
            contradiction
        exact (memNat_erase_other x y K hne).symm
      rw [h_eq_filter]
      have h_sub := ih (K.filter (fun z => !(z == x))) hxs_nodup
      have h_k := filter_erase_length_lt x K hxk
      omega

theorem length_take_eq_of_le (L : List Nat) (n : Nat) (h : n ≤ L.length) :
    (L.take n).length = n := by
  induction L generalizing n with
  | nil =>
    simp at h
    subst h
    rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ m =>
      simp only [List.length_cons] at h
      simp only [List.take, List.length_cons]
      have hm := ih m (by omega)
      omega

theorem disjoint_take (L K : List Nat) (n : Nat) (hd : disjointNat L K = true) :
    disjointNat (L.take n) K = true := by
  induction L generalizing n with
  | nil => simp [disjointNat]
  | cons x xs ih =>
    cases n with
    | zero => simp [disjointNat]
    | succ m =>
      simp only [disjointNat, Bool.and_eq_true] at hd
      simp only [List.take, disjointNat, Bool.and_eq_true]
      exact ⟨hd.1, ih m hd.2⟩

theorem disjoint_filterOut (Pi K_Pi : List Nat) :
    disjointNat (filterOut Pi K_Pi) K_Pi = true := by
  unfold filterOut
  induction Pi with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter]
    cases h : memNat x K_Pi
    · simp only [Bool.not_false, disjointNat, h, Bool.true_and]
      exact ih
    · simp only [Bool.not_true]
      exact ih

theorem disjoint_append_local (A B K : List Nat)
    (hA : disjointNat A K = true) (hB : disjointNat B K = true) :
    disjointNat (A ++ B) K = true := by
  induction A with
  | nil => exact hB
  | cons x xs ih =>
    simp only [disjointNat, Bool.and_eq_true] at hA
    simp only [List.cons_append, disjointNat, Bool.and_eq_true]
    exact ⟨hA.1, ih hA.2⟩

/-- (Ib) Constructive List Reserve-Swap Witness Theorem:
    Whenever Pi is duplicate-free, Pts is disjoint from K_Pi, and a_z + K_Pi.length <= Pts.length + Pi.length,
    reserveWitness Pts Pi K_Pi a_z has exact length a_z and is completely disjoint from K_Pi. -/
theorem thm1b_constructive_list_reserve_swap
    (Pts Pi K_Pi : List Nat) (a_z : Nat)
    (hPi_nodup : nodupNat Pi = true)
    (hPts_disj : disjointNat Pts K_Pi = true)
    (h_star : a_z + K_Pi.length ≤ Pts.length + Pi.length) :
    (reserveWitness Pts Pi K_Pi a_z).length = a_z ∧
    disjointNat (reserveWitness Pts Pi K_Pi a_z) K_Pi = true := by
  have h_part := filterOut_add_filterIn_length Pi K_Pi
  have h_le_k := nodup_filter_mem_le_length Pi K_Pi hPi_nodup
  have h_pool_ge : a_z ≤ (Pts ++ filterOut Pi K_Pi).length := by
    rw [List.length_append]
    omega
  refine ⟨?_, ?_⟩
  · exact length_take_eq_of_le (Pts ++ filterOut Pi K_Pi) a_z h_pool_ge
  · exact disjoint_take (Pts ++ filterOut Pi K_Pi) K_Pi a_z
      (disjoint_append_local Pts (filterOut Pi K_Pi) K_Pi hPts_disj (disjoint_filterOut Pi K_Pi))

/-! ## Section 2: Theorem II — Global Sparse-Outlier Exclusivity & Solid-Outlier Asymmetry -/

/-- Cast of Nat multiplication to Int. -/
theorem nat_cast_mul_local (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero => simp
  | succ k ih =>
    have h1 : (k + 1) * b = k * b + b := by rw [Nat.add_mul, Nat.one_mul]
    have h2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    have h3 : ((k * b + b : Nat) : Int) = ((k * b : Nat) : Int) + (b : Int) := by omega
    rw [h1, h3, ih, h2, Int.add_mul, Int.one_mul]

/-- Monotonicity of p * t on Int for Nat arguments. -/
theorem int_nat_mul_le (p a b : Nat) (hab : a ≤ b) :
    (p : Int) * (a : Int) ≤ (p : Int) * (b : Int) := by
  have hnat : p * a ≤ p * b := Nat.mul_le_mul_left p hab
  rw [← nat_cast_mul_local p a, ← nat_cast_mul_local p b]
  omega

/-- Membership in a contiguous d-step AP [a_min, a_max]_d on Int. -/
def InContigAPInt (a_min a_max : Int) (d : Nat) (x : Int) : Prop :=
  a_min ≤ x ∧ x ≤ a_max ∧ ∃ t : Nat, x = a_min + (d : Int) * (t : Int)

/-- (IIa) Global Sparse-Outlier Exclusivity (Unified Sparse-vs-Any-Avoider Form):
    Let Q_sp : Int -> Bool be a sparse avoider containing p1 and p1 + p (p >= 2, r >= 2),
    missing the internal gap point p1 + 1 (Q_sp (p1 + 1) = false, which is strictly inside
    (p1, p1 + p) since p >= 2) and missing the two boundary p-grid points
    m_L = p1 - (kL + 1) * p and m_R = p1 + (r + kR) * p.
    Let Q_other : Int -> Bool be ANY avoider (either a solid avoider or another sparse avoider)
    such that Q_sp cap Q_other is a contiguous d-step AP [a_min, a_max]_d with d in {1, p}.
    Then d = p AND every x in Q_sp cap Q_other satisfies m_L + p <= x <= m_R - p! -/
theorem thm2a_global_sparse_outlier_exclusivity
    (Q_sp Q_other : Int → Bool)
    (a_min a_max p1 m_L m_R x : Int) (p d kL r kR : Nat)
    (hp : 2 ≤ p) (hr : 2 ≤ r)
    (hd_dich : d = 1 ∨ d = p)
    (h_inter : ∀ z : Int, (Q_sp z = true ∧ Q_other z = true) ↔ InContigAPInt a_min a_max d z)
    (hp1_both : Q_sp p1 = true ∧ Q_other p1 = true)
    (hp2_both : Q_sp (p1 + (p : Int)) = true ∧ Q_other (p1 + (p : Int)) = true)
    (hgw_miss : Q_sp (p1 + 1) = false)
    (hmL_def : m_L + (p : Int) * ((kL + 1 : Nat) : Int) = p1)
    (hmR_def : m_R = p1 + (p : Int) * ((r + kR : Nat) : Int))
    (hmL_miss : Q_sp m_L = false)
    (hmR_miss : Q_sp m_R = false)
    (hx_in : Q_sp x = true ∧ Q_other x = true) :
    d = p ∧ m_L + (p : Int) ≤ x ∧ x ≤ m_R - (p : Int) := by
  have hp_int : (2 : Int) ≤ (p : Int) := by omega
  have hr_ge : 2 ≤ r + kR := by omega
  have hp1_ap : InContigAPInt a_min a_max d p1 := (h_inter p1).mp hp1_both
  have hp2_ap : InContigAPInt a_min a_max d (p1 + (p : Int)) := (h_inter (p1 + (p : Int))).mp hp2_both
  rcases hp1_ap with ⟨hmin_p1, hmax_p1, ⟨t1, ht1⟩⟩
  rcases hp2_ap with ⟨_, hmax_p2, _⟩
  have hd_eq_p : d = p := by
    rcases hd_dich with hd1 | hdp
    · subst hd1
      have hgw_ap : InContigAPInt a_min a_max 1 (p1 + 1) := by
        refine ⟨by omega, by omega, ⟨(p1 + 1 - a_min).toNat, ?_⟩⟩
        omega
      have hgw_in : Q_sp (p1 + 1) = true ∧ Q_other (p1 + 1) = true := (h_inter (p1 + 1)).mpr hgw_ap
      rw [hgw_in.1] at hgw_miss
      contradiction
    · exact hdp
  have hx_ap : InContigAPInt a_min a_max d x := (h_inter x).mp hx_in
  rcases hx_ap with ⟨hmin_x, hmax_x, ⟨tx, htx⟩⟩
  rw [hd_eq_p] at ht1 htx
  refine ⟨hd_eq_p, ?_, ?_⟩
  · by_cases h_lo : m_L + (p : Int) ≤ x
    · exact h_lo
    · have htx_le : tx + (kL + 1) ≤ t1 := by
        by_cases hle : tx + (kL + 1) ≤ t1
        · exact hle
        · have hgt : t1 + 1 ≤ tx + (kL + 1) := by omega
          have hmul := int_nat_mul_le p (t1 + 1) (tx + (kL + 1)) hgt
          have hexp1 : (p : Int) * ((t1 + 1 : Nat) : Int) = (p : Int) * (t1 : Int) + (p : Int) := by
            have hc : ((t1 + 1 : Nat) : Int) = (t1 : Int) + 1 := by omega
            rw [hc, Int.mul_add, Int.mul_one]
          have hexp2 : (p : Int) * ((tx + (kL + 1) : Nat) : Int) =
              (p : Int) * (tx : Int) + (p : Int) * ((kL + 1 : Nat) : Int) := by
            have hc : ((tx + (kL + 1) : Nat) : Int) = (tx : Int) + ((kL + 1 : Nat) : Int) := by omega
            rw [hc, Int.mul_add]
          omega
      have hmL_le_p1 : m_L ≤ p1 := by
        have h0 := int_nat_mul_le p 0 (kL + 1) (by omega)
        have hz0 : (p : Int) * ((0 : Nat) : Int) = 0 := by simp
        rw [hz0] at h0
        omega
      have hmL_ap : InContigAPInt a_min a_max d m_L := by
        rw [hd_eq_p]
        have hsplit : (p : Int) * ((t1 - (kL + 1) : Nat) : Int) + (p : Int) * ((kL + 1 : Nat) : Int) =
            (p : Int) * (t1 : Int) := by
          have hci : ((t1 - (kL + 1) : Nat) : Int) + ((kL + 1 : Nat) : Int) = (t1 : Int) := by omega
          rw [← Int.mul_add, hci]
        refine ⟨?_, by omega, ⟨t1 - (kL + 1), by omega⟩⟩
        have hm0 := int_nat_mul_le p tx (t1 - (kL + 1)) (by omega)
        omega
      have hmL_both : Q_sp m_L = true ∧ Q_other m_L = true := (h_inter m_L).mpr hmL_ap
      rw [hmL_both.1] at hmL_miss
      contradiction
  · by_cases h_hi : x ≤ m_R - (p : Int)
    · exact h_hi
    · have htx_ge : t1 + (r + kR) ≤ tx := by
        by_cases hge : t1 + (r + kR) ≤ tx
        · exact hge
        · have hlt : tx + 1 ≤ t1 + (r + kR) := by omega
          have hmul := int_nat_mul_le p (tx + 1) (t1 + (r + kR)) hlt
          have hexp1 : (p : Int) * ((tx + 1 : Nat) : Int) = (p : Int) * (tx : Int) + (p : Int) := by
            have hc : ((tx + 1 : Nat) : Int) = (tx : Int) + 1 := by omega
            rw [hc, Int.mul_add, Int.mul_one]
          have hexp2 : (p : Int) * ((t1 + (r + kR) : Nat) : Int) =
              (p : Int) * (t1 : Int) + (p : Int) * ((r + kR : Nat) : Int) := by
            have hc : ((t1 + (r + kR) : Nat) : Int) = (t1 : Int) + ((r + kR : Nat) : Int) := by omega
            rw [hc, Int.mul_add]
          omega
      have hmR_ap : InContigAPInt a_min a_max d m_R := by
        rw [hd_eq_p]
        have hexp2 : (p : Int) * ((t1 + (r + kR) : Nat) : Int) =
            (p : Int) * (t1 : Int) + (p : Int) * ((r + kR : Nat) : Int) := by
          have hc : ((t1 + (r + kR) : Nat) : Int) = (t1 : Int) + ((r + kR : Nat) : Int) := by omega
          rw [hc, Int.mul_add]
        have hm_pos : (p : Int) * 2 ≤ (p : Int) * ((r + kR : Nat) : Int) :=
          int_nat_mul_le p 2 (r + kR) hr_ge
        refine ⟨by omega, ?_, ⟨t1 + (r + kR), by omega⟩⟩
        have hm0 := int_nat_mul_le p (t1 + (r + kR)) tx htx_ge
        omega
      have hmR_both : Q_sp m_R = true ∧ Q_other m_R = true := (h_inter m_R).mpr hmR_ap
      rw [hmR_both.1] at hmR_miss
      contradiction

/-- (IIb) Asymmetric Solid-Outlier Sharpness Witness:
    On I = {1, 2, 3, 4, 5} with P_z = [3, 5], Q_sol1 = [3, 4, 5], Q_sol2 = [1, 3, 4, 5],
    and Q_sp = [1, 3, 5], all pairwise intersections are non-empty APs, 1 is an outlier of
    Q_sol2 (missing 2), yet 1 lies on the pure sparse 2-run Q_sp = [1, 3, 5]. -/
theorem thm2b_solid_outlier_asymmetry_witness :
    let qSol1 : List Int := [3, 4, 5]
    let qSol2 : List Int := [1, 3, 4, 5]
    let qSp : List Int := [1, 3, 5]
    isNonEmptyAPList (interInt qSol1 qSol2) = true ∧
    isNonEmptyAPList (interInt qSol1 qSp) = true ∧
    isNonEmptyAPList (interInt qSol2 qSp) = true ∧
    memInt 2 qSol2 = false ∧
    memInt 1 qSol2 = true ∧
    memInt 1 qSp = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 3: Theorem III — Point-Dominated Closure & Simultaneous 3-Tier Mixed Closure -/

/-- (IIIa-1) Point-Dominated Universal Closure: whenever a_z <= 1 + c_U and k_Pi <= Pi_card,
    (**) a_z + k_Pi <= 1 + c_U + Pi_card holds unconditionally with slack >= (1 + c_U - a_z). -/
theorem thm3a_point_dominated_universal_closure
    (a_z c_U k_Pi Pi_card : Nat)
    (ha : a_z ≤ 1 + c_U)
    (hk : k_Pi ≤ Pi_card) :
    a_z + k_Pi + ((1 + c_U) - a_z) ≤ 1 + c_U + Pi_card := by
  omega

/-- (IIIa-2) Pure-Sparse One-Wing Point-Dominated Corollary:
    When a0_sol = 0 and min(KL0_sp, KR0_sp) = 0, D0_sp is empty so
    a_z = 1 + KL0_sp + KR0_sp + a_plus_sp <= 1 + c_U, closing (**) for ALL Z_z. -/
theorem thm3a_pure_sparse_one_wing_closure
    (KL0_sp KR0_sp a_plus_sp extra_cU c_U k_Pi Pi_card : Nat)
    (h_wing : KL0_sp = 0 ∨ KR0_sp = 0)
    (h_cU : c_U = KL0_sp + KR0_sp + a_plus_sp + extra_cU)
    (hk : k_Pi ≤ Pi_card) :
    (1 + KL0_sp + KR0_sp + a_plus_sp + KL0_sp * KR0_sp) + k_Pi ≤ 1 + c_U + Pi_card := by
  rcases h_wing with hL | hR
  · subst hL; simp; omega
  · subst hR; simp; omega

/-- Explicit minimum on Nat via if-then-else so omega reasons transparently. -/
def minNat (a b : Nat) : Nat := if a ≤ b then a else b

/-- (IIIb-1) Simultaneous 3-Tier Greedy Optimality on Nested Pair Pools (Phi_sol subseteq Pi_z):
    Given disjoint candidate pools Tier0 (outside Pi_z, size t0), Tier1 (Pi_z \ Phi_sol, size t1),
    and Tier2 (Phi_sol, size t2) and ANY valid choice (c0, c1, c2) with c0 <= t0, c1 <= t1,
    c2 <= t2 and c0 + c1 + c2 = needed:
    Picking greedily in order Tier0 > Tier1 > Tier2 yields g0, g1, g2 which simultaneously
    minimize |K cap Pi_z| = g1 + g2 and |K cap Phi_sol| = g2 over ALL valid choices! -/
theorem thm3b_three_tier_greedy_simultaneous_optimality
    (t0 t1 t2 needed c0 c1 c2 : Nat)
    (hc0 : c0 ≤ t0) (hc1 : c1 ≤ t1) (hc2 : c2 ≤ t2)
    (h_sum : c0 + c1 + c2 = needed) :
    let g0 := minNat needed t0
    let g1 := minNat (needed - g0) t1
    let g2 := needed - g0 - g1
    g0 + g1 + g2 = needed ∧
    g0 ≤ t0 ∧ g1 ≤ t1 ∧ g2 ≤ t2 ∧
    g1 + g2 ≤ c1 + c2 ∧
    g2 ≤ c2 := by
  dsimp only [minNat]
  split
  · split <;> omega
  · split <;> omega

/-- (IIIb-2) Unconditional Mixed Solid-Sparse 3-Tier Closure (a_sol >= 2, a0_sp <= g_int + tier1_unused):
    Combining Theorem IIa (a_plus_sol + a_plus_sp <= w0_sol), H1 solid pair bound
    (k3_sol <= sigma_bd_sol + d_plus_sol), and disjointness of Tier1 = Pi_z \ Phi_sol from Phi_sol,
    (**) holds with explicit 3-part nonnegative slack whenever a0_sp <= g_int + tier1_unused. -/
theorem thm3b_mixed_solid_sparse_unconditional_closure
    (KL0_sol KR0_sol d0_sol a_plus_sol a0_sp a_plus_sp
     w0_sol g_int c_U
     d_plus_sol sigma_bd_sol tier1_card Pi_card
     k1_tier1 k3_sol k_Pi : Nat)
    (h_cU : KL0_sol + KR0_sol + w0_sol + g_int ≤ c_U)
    (h_Pi : (d0_sol + d_plus_sol + sigma_bd_sol) + tier1_card ≤ Pi_card)
    (h_out_excl : a_plus_sol + a_plus_sp ≤ w0_sol)
    (h_h1_sol : k3_sol ≤ sigma_bd_sol + d_plus_sol)
    (h_k1 : k1_tier1 ≤ tier1_card)
    (h_kPi : k_Pi = k1_tier1 + k3_sol)
    (h_sp_budget : a0_sp ≤ g_int + (tier1_card - k1_tier1)) :
    let a_z := (1 + KL0_sol + KR0_sol + d0_sol + a_plus_sol) + (a0_sp + a_plus_sp)
    let s_out := w0_sol - (a_plus_sol + a_plus_sp)
    let s_sol := (sigma_bd_sol + d_plus_sol) - k3_sol
    let s_sp := (g_int + (tier1_card - k1_tier1)) - a0_sp
    a_z + k_Pi + s_out + s_sol + s_sp ≤ 1 + c_U + Pi_card := by
  dsimp only
  omega

/-- (IIIb-3) Asymptotic Dual-Rectangle Quadratic Surplus Identity (p = 2, r = 2, symmetric m x m):
    For symmetric solid + sparse m x m rectangles (a_z = 2*(m+1)^2, c_U = 4*m + 1,
    C(4*m + 1, 2) = 2*m*(4*m + 1)), the total reserve equals a_z + 3*(m*m) + (3*(m*m) + 2*m). -/
theorem thm3b_asymptotic_dual_rectangle_surplus (m : Nat) :
    2 * ((m + 1) * (m + 1)) + 3 * (m * m) + (3 * (m * m) + 2 * m) =
    1 + (4 * m + 1) + 2 * m * (4 * m + 1) := by
  have h1 : 2 * ((m + 1) * (m + 1)) = 2 * (m * m) + 4 * m + 2 := by
    have ha : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [ha, Nat.mul_add, Nat.mul_add]
    omega
  have h2 : 2 * m * (4 * m + 1) = 8 * (m * m) + 2 * m := by
    rw [Nat.mul_add, Nat.mul_one]
    have hb : 2 * m * (4 * m) = 8 * (m * m) := by
      rw [← Nat.mul_assoc (2 * m) 4 m, Nat.mul_assoc 2 m 4, Nat.mul_comm m 4,
          ← Nat.mul_assoc 2 4 m, Nat.mul_assoc 8 m m]
    rw [hb]
  rw [h1, h2]
  omega

/-! ## Section 4: Theorem IV — p | p_1 Pure-Sparse Divisibility Forcing & {2d, 3d} Jump Exclusion -/

/-- (IVa) Minimum Positive Element Divides Every Non-Private Hull Partner:
    If b_min >= 1, forall z in B, b_min <= z, and {0, b_min, y} has its g-step AP hull [g, max]_g
    inside B (with b_min = g * q1, y = g * q2, and g in B),
    then g = b_min and b_min divides y. -/
theorem thm4a_min_elem_divides_nonpriv_hull
    (B : Nat → Prop) (b_min y g q1 q2 : Nat)
    (hb_pos : 1 ≤ b_min)
    (h_min : ∀ z : Nat, B z → b_min ≤ z)
    (hq1 : b_min = g * q1)
    (hq2 : y = g * q2)
    (hg_in_hull : B g) :
    g = b_min ∧ ∃ q : Nat, y = b_min * q := by
  have h_bmin_le_g : b_min ≤ g := h_min g hg_in_hull
  have hq1_pos : 1 ≤ q1 := by
    by_cases h0 : q1 = 0
    · subst h0
      rw [Nat.mul_zero] at hq1
      omega
    · omega
  have hg_le_bmin : g ≤ b_min := by
    have hm : g * 1 ≤ g * q1 := Nat.mul_le_mul_left g hq1_pos
    rw [Nat.mul_one] at hm
    omega
  have hg_eq : g = b_min := by omega
  refine ⟨hg_eq, ⟨q2, ?_⟩⟩
  rw [← hg_eq]
  exact hq2

/-- (IVb) p | p_1 Pure-Sparse Crooked Divisibility Forcing:
    When yang_priv(B) subseteq (p * Nat)^(2), b_min is a positive multiple of p
    (b_min = p * k0 with p >= 2, k0 >= 1), and every y in B either pairs privately with b_min
    (forcing p | y) or has its 0-hull in B (forcing b_min | y by IVa),
    EVERY element y of B is divisible by p. -/
theorem thm4b_p_divides_all_crooked_elements
    (B : Nat → Prop) (p b_min k0 y : Nat)
    (hp : 2 ≤ p) (hk0 : 1 ≤ k0)
    (hb_p : b_min = p * k0)
    (h_min : ∀ z : Nat, B z → b_min ≤ z)
    (h_dich : (∃ m : Nat, y = p * m) ∨
              (∃ g q1 q2 : Nat, b_min = g * q1 ∧ y = g * q2 ∧ B g)) :
    ∃ m : Nat, y = p * m := by
  rcases h_dich with hp_y | ⟨g, q1, q2, hq1, hq2, hg_in⟩
  · exact hp_y
  · have hb_pos : 1 ≤ b_min := by
      have hm : p * 1 ≤ p * k0 := Nat.mul_le_mul_left p hk0
      rw [Nat.mul_one] at hm
      omega
    rcases thm4a_min_elem_divides_nonpriv_hull B b_min y g q1 q2 hb_pos h_min hq1 hq2 hg_in with
      ⟨_, ⟨q, hy⟩⟩
    refine ⟨k0 * q, ?_⟩
    rw [hy, hb_p, Nat.mul_assoc]

/-- Helper: integer multiplication monotonicity on right by nonneg Nat cast. -/
theorem int_mul_nat_le_left (a b : Int) (d : Nat) (hab : a ≤ b) :
    a * (d : Int) ≤ b * (d : Int) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hc, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one]
    omega

/-- (IVc) All-Positive p-Run Excludes {2d, 3d} Jump Exception:
    If (2*d, 3*d) lies in (p * Nat)^(2) (so p divides 2*d and 3*d, hence p divides d)
    and misses a positive p-run Q_* = [a_star, b_star]_p containing P_z = [p1, pr]_p
    with 2*d < a_star <= b_star < 3*d, then p divides d AND EVERY integer multiple m * d
    lies strictly outside [a_star, b_star] (m * d < a_star or b_star < m * d). -/
theorem thm4c_positive_p_run_excludes_2d_3d_jump
    (p d q2 q3 : Nat) (a_star b_star m : Int)
    (h2d : 2 * d = p * q2)
    (h3d : 3 * d = p * q3)
    (h_left : (2 * (d : Int)) < a_star)
    (h_right : b_star < (3 * (d : Int))) :
    (∃ q : Nat, d = p * q) ∧ (m * (d : Int) < a_star ∨ b_star < m * (d : Int)) := by
  have h_dvd : ∃ q : Nat, d = p * q := by
    refine ⟨q3 - q2, ?_⟩
    rw [Nat.mul_sub]
    omega
  refine ⟨h_dvd, ?_⟩
  by_cases hm2 : m ≤ 2
  · left
    have hmul := int_mul_nat_le_left m 2 d hm2
    omega
  · right
    have hm3 : (3 : Int) ≤ m := by omega
    have hmul := int_mul_nat_le_left 3 m d hm3
    omega

/-! ## Section 5: Theorem V — Off-Zero Coset (p nmid p_1) Hull Merging & Off-Coset Forcing -/

/-- Membership in a g-step integer lattice hull [lo, hi]_g anchored at 0 (every point is g * k). -/
def InZeroAnchoredHull (lo hi : Int) (g : Nat) (x : Int) : Prop :=
  lo ≤ x ∧ x ≤ hi ∧ ∃ k : Int, x = (g : Int) * k

/-- (Va) Equal-Step 0-Anchored Hulls Merge Across Intermediate Point w:
    If B_full contains [min(0, u0), max(0, w)]_g and [min(0, w), max(0, v0)]_g,
    and g0 = g * q, then B_full contains the entire g0-hull [min(0, u0), max(0, v0)]_{g0}. -/
theorem thm5a_equal_step_hulls_merge
    (B_full : Int → Prop) (u0 w v0 x : Int) (g g0 q : Nat)
    (hg0 : g0 = g * q)
    (hS1 : ∀ z : Int, InZeroAnchoredHull (min 0 u0) (max 0 w) g z → B_full z)
    (hS2 : ∀ z : Int, InZeroAnchoredHull (min 0 w) (max 0 v0) g z → B_full z)
    (hx : InZeroAnchoredHull (min 0 u0) (max 0 v0) g0 x) :
    B_full x := by
  rcases hx with ⟨hlo, hhi, ⟨k, hxk⟩⟩
  have hxk_g : ∃ k' : Int, x = (g : Int) * k' := by
    refine ⟨(q : Int) * k, ?_⟩
    rw [hxk, hg0, nat_cast_mul_local g q, Int.mul_assoc]
  by_cases h_split : x ≤ max 0 w
  · exact hS1 x ⟨hlo, h_split, hxk_g⟩
  · have h_ge_min2 : min 0 w ≤ x := by omega
    exact hS2 x ⟨h_ge_min2, hhi, hxk_g⟩

/-- (Vb) Off-Zero Coset Intermediate Multiple Theorem (via Pure-Init Euclid's Lemma):
    Suppose p is prime, u0 and w lie in the same non-zero coset mod p
    (1 <= u0 % p, u0 < w, u0 + p * d_p = w), and both u0 = g1 * k1 and w = g1 * k2
    lie on a g1-step 0-anchored AP (g1 >= 1). Then p does NOT divide g1 (1 <= g1 % p),
    u0 + g1 lies strictly between u0 and w, and ((u0 + g1) % p == u0 % p) = false. -/
theorem thm5b_off_zero_coset_forces_off_coset_neighbor
    (p g1 u0 w k1 k2 d_p : Nat)
    (hp : IsPrimeNat p)
    (hg1 : 1 ≤ g1)
    (hu0_nondiv : 1 ≤ u0 % p)
    (hu0_g : u0 = g1 * k1)
    (hw_g : w = g1 * k2)
    (huw : u0 < w)
    (h_same_coset : u0 + p * d_p = w) :
    1 ≤ g1 % p ∧
    u0 < u0 + g1 ∧ u0 + g1 < w ∧
    ((u0 + g1) % p == u0 % p) = false := by
  have hk_lt : k1 < k2 := by
    by_cases hlt : k1 < k2
    · exact hlt
    · have hle : k2 ≤ k1 := by omega
      have hm : g1 * k2 ≤ g1 * k1 := Nat.mul_le_mul_left g1 hle
      omega
  have hg1_nondiv : 1 ≤ g1 % p := by
    by_cases h0 : g1 % p = 0
    · have hdm : p * (g1 / p) + g1 % p = g1 := Nat.div_add_mod g1 p
      have hg1_mul : g1 = p * (g1 / p) := by omega
      have hu0_mod : u0 % p = 0 := by
        rw [hu0_g, hg1_mul, Nat.mul_assoc, Nat.mul_mod_right]
      omega
    · omega
  have h_cong : g1 * k1 + p * d_p = g1 * k2 := by
    rw [← hu0_g, ← hw_g]
    exact h_same_coset
  have h_per := (prime_coprime_step_period p g1 k1 k2 d_p hp hg1_nondiv hk_lt h_cong).2
  have hw_ge : u0 + g1 * p ≤ w := by
    have hm : g1 * (k1 + p) ≤ g1 * k2 := Nat.mul_le_mul_left g1 h_per
    rw [Nat.mul_add] at hm
    omega
  have hg1_lt_g1p : g1 < g1 * p := by
    have hp2 : 2 ≤ p := hp.1
    have hm : g1 * 2 ≤ g1 * p := Nat.mul_le_mul_left g1 hp2
    omega
  have h_off_mod : ((u0 + g1) % p == u0 % p) = false := by
    cases hbeq : ((u0 + g1) % p == u0 % p)
    · rfl
    · have heq_mod : (u0 + g1) % p = u0 % p := beq_iff_eq.mp hbeq
      have hdm1 : p * ((u0 + g1) / p) + (u0 + g1) % p = u0 + g1 := Nat.div_add_mod (u0 + g1) p
      have hdm2 : p * (u0 / p) + u0 % p = u0 := Nat.div_add_mod u0 p
      have h_le_div : u0 / p ≤ (u0 + g1) / p := Nat.div_le_div_right (by omega)
      have h_g1_dvd : g1 = p * ((u0 + g1) / p - u0 / p) := by
        rw [Nat.mul_sub]
        omega
      have hg1_mod0 : g1 % p = 0 := by
        rw [h_g1_dvd, Nat.mul_mod_right]
      omega
  exact ⟨hg1_nondiv, by omega, by omega, h_off_mod⟩

/-- (Vc) Straddling-Zero Sign-Safe Off-Coset Witness Theorem:
    When u0 + 2 * g1 <= w and w + 2 * g2 <= v0 (g1 >= 1, g2 >= 1),
    either u0 + g1 is nonzero in (u0, w), or u0 + 2 * g1 is strictly positive in (u0, w),
    or u0 = -g1 and w = g1 so w + g2 is strictly positive in (w, v0). -/
theorem thm5c_straddling_sign_safe_nonzero_witness
    (g1 g2 : Nat) (u0 w v0 : Int)
    (hg1 : 1 ≤ g1) (hg2 : 1 ≤ g2)
    (hu0_step : u0 + 2 * (g1 : Int) ≤ w)
    (hv0_step : w + 2 * (g2 : Int) ≤ v0) :
    (u0 + (g1 : Int) ≠ 0 ∧ u0 < u0 + (g1 : Int) ∧ u0 + (g1 : Int) < w) ∨
    (u0 + (g1 : Int) = 0 ∧ u0 + 2 * (g1 : Int) < w ∧ 0 < u0 + 2 * (g1 : Int)) ∨
    (u0 = -(g1 : Int) ∧ w = (g1 : Int) ∧ 0 < w + (g2 : Int) ∧ w < w + (g2 : Int) ∧ w + (g2 : Int) < v0) := by
  by_cases h0 : u0 + (g1 : Int) = 0
  · by_cases h2 : u0 + 2 * (g1 : Int) < w
    · right; left
      exact ⟨h0, h2, by omega⟩
    · right; right
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · left
    exact ⟨h0, by omega, by omega⟩

end Erdos272.H2KPiPosClosure
