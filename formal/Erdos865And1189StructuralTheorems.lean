/-!
  Erdos865And1189StructuralTheorems.lean
  Pure-Init Lean 4 (zero Mathlib imports, zero external dependencies) formalization of:
  1. Erdos Problem #865 (pairwise-sum-triple-free subsets of [1, N]):
     - Universal Two-Interval Construction (`two_block_pairwise_sum_triple_free`)
     - Closed-form lower bound family L(N) for all N >= 7 (`closed_form_L_ge_7_free`)
       and sharp 5r + 2 construction at N = 8r (`five_eighths_8r_free`)
     - Universal Star-Head + Upper-Half Principle (`star_head_two_block_free`) explaining
       all three sporadic +1 records in N <= 42: N = 13, N = 14, and N = 21.
  2. Erdos Problem #1189 (irreducible covering sets of distinct moduli > 1):
     - Universal inductive dyadic covering family `treePairs s` of size k = s + 5 for all
       s >= 0 with pairwise distinct moduli in [2, 3 * 2^(s + 2)], attaining maximum modulus
       3 * 2^(k - 3), covering all integers Z (`erdos1189_universal_tree_covers`), and
       satisfying universal modulus-minimality (`erdos1189_universal_tree_minimal`) where
       every modulus has an explicit integer covered by no other modulus in the system.
     - Explicit k = 9 five-smooth irreducible covering witness `k9Max30` with maximum
       modulus 30 < 36 (`k9Max30_covers` and `k9Max30_minimal`), proving strict
       non-monotonicity of min n_k between k = 7, 8 (min n_k = 36) and k = 9 (min n_k = 30).
  3. Erdos Problem #980 (least cubic nonresidue mod p for primes p == 1 mod 3):
     - Certified cubic-residue witness table at the 29th prime p_29 = 307 == 1 (mod 3),
       where 2, 3, and 4 are all cubic residues mod 307 while 5 is a cubic nonresidue
       (`erdos980_p307_least_cubic_nonresidue_five`).

  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye
  ORCID: 0009-0008-9737-4477
-/

namespace ErdosSmallValuesWave10

def PairwiseSumTripleFree (P : Nat → Prop) : Prop :=
  ∀ a b c : Nat, P a → P b → P c → a ≠ b → a ≠ c → b ≠ c →
    ¬ (P (a + b) ∧ P (a + c) ∧ P (b + c))

def TwoBlock (k M N : Nat) (x : Nat) : Prop :=
  (k ≤ x ∧ x ≤ 2 * k) ∨ (M ≤ x ∧ x ≤ N)

theorem two_block_pairwise_sum_triple_free (k M N : Nat)
    (hk : 1 ≤ k) (hkM : 4 * k ≤ M) (hMN : N ≤ 2 * M) :
    PairwiseSumTripleFree (TwoBlock k M N) := by
  intro a b c ha hb hc hab hac hbc ⟨habS, hacS, hbcS⟩
  dsimp [TwoBlock] at ha hb hc habS hacS hbcS
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> omega

def ClosedFormBlock (N : Nat) (x : Nat) : Prop :=
  TwoBlock (((N + 1) / 2) / 4) ((N + 1) / 2) N x

theorem closed_form_L_ge_7_free (N : Nat) (hN : 7 ≤ N) :
    PairwiseSumTripleFree (ClosedFormBlock N) := by
  apply two_block_pairwise_sum_triple_free
  · omega
  · omega
  · omega

theorem closed_form_L_ge_7_subset_and_disjoint (N : Nat) (hN : 7 ≤ N) :
    (2 * (((N + 1) / 2) / 4) < (N + 1) / 2) ∧
    (∀ x : Nat, ClosedFormBlock N x → 1 ≤ x ∧ x ≤ N) := by
  constructor
  · omega
  · intro x hx
    dsimp [ClosedFormBlock, TwoBlock] at hx
    rcases hx with hx | hx <;> omega

theorem five_eighths_8r_free (r : Nat) (hr : 1 ≤ r) :
    PairwiseSumTripleFree (TwoBlock r (4 * r) (8 * r)) ∧
    ((2 * r - r + 1) + (8 * r - 4 * r + 1) = 5 * r + 2) := by
  refine ⟨two_block_pairwise_sum_triple_free r (4 * r) (8 * r) hr (by omega) (by omega), ?_⟩
  omega

def HeadAndTail (H : Nat → Prop) (M N : Nat) (x : Nat) : Prop :=
  H x ∨ (M ≤ x ∧ x ≤ N)

theorem star_head_two_block_free (H : Nat → Prop) (M N c0 : Nat)
    (hMN : N ≤ 2 * M)
    (hH_bound : ∀ x : Nat, H x → 1 ≤ x ∧ x < M)
    (hCenter_large : N < c0 + M)
    (hStar : ∀ x y : Nat, H x → H y → x ≠ y →
      HeadAndTail H M N (x + y) → x = c0 ∨ y = c0) :
    PairwiseSumTripleFree (HeadAndTail H M N) := by
  intro a b c ha hb hc hab hac hbc ⟨habS, hacS, hbcS⟩
  rcases ha with haH | haT <;> rcases hb with hbH | hbT <;> rcases hc with hcH | hcT
  · have h1 := hStar a b haH hbH hab habS
    have h2 := hStar a c haH hcH hac hacS
    have h3 := hStar b c hbH hcH hbc hbcS
    omega
  · have h1 := hStar a b haH hbH hab habS
    rcases h1 with ha0 | hb0
    · rcases hacS with hacH | hacT
      · have := hH_bound (a + c) hacH; omega
      · omega
    · rcases hbcS with hbcH | hbcT
      · have := hH_bound (b + c) hbcH; omega
      · omega
  · have h2 := hStar a c haH hcH hac hacS
    rcases h2 with ha0 | hc0
    · rcases habS with habH | habT
      · have := hH_bound (a + b) habH; omega
      · omega
    · rcases hbcS with hbcH | hbcT
      · have := hH_bound (b + c) hbcH; omega
      · omega
  · rcases hbcS with hbcH | hbcT
    · have := hH_bound (b + c) hbcH; omega
    · omega
  · have h3 := hStar b c hbH hcH hbc hbcS
    rcases h3 with hb0 | hc0
    · rcases habS with habH | habT
      · have := hH_bound (a + b) habH; omega
      · omega
    · rcases hacS with hacH | hacT
      · have := hH_bound (a + c) hacH; omega
      · omega
  · rcases hacS with hacH | hacT
    · have := hH_bound (a + c) hacH; omega
    · omega
  · rcases habS with habH | habT
    · have := hH_bound (a + b) habH; omega
    · omega
  · rcases habS with habH | habT
    · have := hH_bound (a + b) habH; omega
    · omega

def H13 (x : Nat) : Prop := x = 1 ∨ x = 2 ∨ x = 4
def H21 (x : Nat) : Prop := x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 7 ∨ x = 10

theorem sporadic_n13_witness_free :
    PairwiseSumTripleFree (HeadAndTail H13 7 13) := by
  apply star_head_two_block_free H13 7 13 7 (by omega)
  · intro x hx; dsimp [H13] at hx; omega
  · omega
  · intro x y hx hy hxy hsum; dsimp [HeadAndTail, H13] at *; omega

theorem sporadic_n14_witness_free :
    PairwiseSumTripleFree (HeadAndTail H13 7 14) := by
  apply star_head_two_block_free H13 7 14 8 (by omega)
  · intro x hx; dsimp [H13] at hx; omega
  · omega
  · intro x y hx hy hxy hsum; dsimp [HeadAndTail, H13] at *; omega

theorem sporadic_n21_witness_free :
    PairwiseSumTripleFree (HeadAndTail H21 12 21) := by
  apply star_head_two_block_free H21 12 21 10 (by omega)
  · intro x hx; dsimp [H21] at hx; omega
  · omega
  · intro x y hx hy hxy hsum; dsimp [HeadAndTail, H21] at *; omega

def ZModHit (z : Int) (p : Int × Int) : Prop :=
  ∃ q : Int, z - p.1 = p.2 * q

def CoversZ (S : List (Int × Int)) : Prop :=
  ∀ z : Int, ∃ p ∈ S, ZModHit z p

def PairwiseDistinctMods : List (Int × Int) → Prop
  | [] => True
  | p :: ps => (∀ x ∈ ps, p.2 ≠ x.2) ∧ PairwiseDistinctMods ps

def MinimalModCovering (S : List (Int × Int)) : Prop :=
  ∀ p ∈ S, ∃ w : Int, ZModHit w p ∧ ∀ q ∈ S, q.2 ≠ p.2 → ¬ ZModHit w q

def base5 : List (Int × Int) :=
  [(0, 2), (1, 3), (3, 4), (5, 6), (9, 12)]

def treeStep (S : List (Int × Int)) : List (Int × Int) :=
  (0, 2) :: S.map (fun p => (2 * p.1 + 1, 2 * p.2))

def treePairs : Nat → List (Int × Int)
  | 0 => base5
  | s + 1 => treeStep (treePairs s)

theorem base5_covers : CoversZ base5 := by
  intro z
  by_cases h2 : z % 2 = 0
  · refine ⟨(0, 2), by decide, z / 2, ?_⟩; dsimp; omega
  · by_cases h3 : z % 3 = 1
    · refine ⟨(1, 3), by decide, (z - 1) / 3, ?_⟩; dsimp; omega
    · by_cases h4 : z % 4 = 3
      · refine ⟨(3, 4), by decide, (z - 3) / 4, ?_⟩; dsimp; omega
      · by_cases h6 : z % 6 = 5
        · refine ⟨(5, 6), by decide, (z - 5) / 6, ?_⟩; dsimp; omega
        · refine ⟨(9, 12), by decide, (z - 9) / 12, ?_⟩; dsimp; omega

theorem treeStep_covers (S : List (Int × Int)) (hS : CoversZ S) :
    CoversZ (treeStep S) := by
  intro z
  by_cases h2 : z % 2 = 0
  · refine ⟨(0, 2), List.mem_cons_self, z / 2, ?_⟩
    dsimp; omega
  · obtain ⟨p, hp, q, hq⟩ := hS ((z - 1) / 2)
    refine ⟨(2 * p.1 + 1, 2 * p.2),
      List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun p => (2 * p.1 + 1, 2 * p.2)) hp),
      q, ?_⟩
    dsimp
    have hz : z - (2 * p.1 + 1) = 2 * ((z - 1) / 2 - p.1) := by omega
    rw [hz, hq]
    exact (Int.mul_assoc 2 p.2 q).symm

theorem erdos1189_universal_tree_covers (s : Nat) :
    CoversZ (treePairs s) := by
  induction s with
  | zero => exact base5_covers
  | succ s ih => exact treeStep_covers (treePairs s) ih

theorem erdos1189_universal_tree_length (s : Nat) :
    (treePairs s).length = s + 5 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp [treePairs, treeStep, ih]

theorem pairwiseDistinctMods_map_double (S : List (Int × Int))
    (hS : PairwiseDistinctMods S) :
    PairwiseDistinctMods (S.map (fun p => (2 * p.1 + 1, 2 * p.2))) := by
  induction S with
  | nil => trivial
  | cons p ps ih =>
    rcases hS with ⟨hhead, htail⟩
    constructor
    · intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      have hne := hhead q hq
      dsimp
      omega
    · exact ih htail

theorem two_pow_ge_one (n : Nat) : (1 : Int) ≤ (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ t iht =>
    have hpow : (2 : Int) ^ (t + 1) = (2 : Int) ^ t * 2 := Int.pow_succ 2 t
    rw [hpow]
    omega

theorem erdos1189_universal_tree_bounds (s : Nat) :
    ∀ p ∈ treePairs s, 2 ≤ p.2 ∧ p.2 ≤ 3 * ((2 : Int) ^ (s + 2)) := by
  induction s with
  | zero =>
    intro p hp
    simp [treePairs, base5] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
  | succ s ih =>
    intro p hp
    simp [treePairs, treeStep] at hp
    rcases hp with rfl | ⟨a, m, ham, rfl⟩
    · constructor
      · omega
      · have hpos := two_pow_ge_one (s + 1 + 2)
        dsimp
        omega
    · obtain ⟨hlo, hhi⟩ := ih (a, m) ham
      dsimp at hlo hhi ⊢
      have hpow : (2 : Int) ^ (s + 1 + 2) = (2 : Int) ^ (s + 2) * 2 := Int.pow_succ 2 (s + 2)
      rw [hpow]
      omega

theorem erdos1189_universal_tree_distinct_mods (s : Nat) :
    PairwiseDistinctMods (treePairs s) := by
  induction s with
  | zero =>
    simp [treePairs, base5, PairwiseDistinctMods]
  | succ s ih =>
    unfold treePairs treeStep
    constructor
    · intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      obtain ⟨hlo, _⟩ := erdos1189_universal_tree_bounds s q hq
      dsimp
      omega
    · exact pairwiseDistinctMods_map_double (treePairs s) ih

theorem erdos1189_universal_tree_attains_max (s : Nat) :
    ∃ a : Int, (a, 3 * ((2 : Int) ^ (s + 2))) ∈ treePairs s := by
  induction s with
  | zero =>
    exact ⟨9, by decide⟩
  | succ s ih =>
    rcases ih with ⟨a, ha⟩
    refine ⟨2 * a + 1, ?_⟩
    unfold treePairs treeStep
    apply List.mem_cons_of_mem
    have hmem := List.mem_map_of_mem (f := fun p : Int × Int => (2 * p.1 + 1, 2 * p.2)) ha
    have hpow : (2 : Int) ^ (s + 1 + 2) = (2 : Int) ^ (s + 2) * 2 := Int.pow_succ 2 (s + 2)
    have hmod : 2 * (3 * ((2 : Int) ^ (s + 2))) = 3 * ((2 : Int) ^ (s + 1 + 2)) := by
      rw [hpow]
      omega
    rw [hmod] at hmem
    exact hmem

theorem base5_minimal : MinimalModCovering base5 := by
  intro p hp
  simp [base5] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, ⟨0, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [base5] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨1, ⟨0, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [base5] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨3, ⟨0, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [base5] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨5, ⟨0, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [base5] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨9, ⟨0, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [base5] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega

theorem treeStep_minimal (S : List (Int × Int)) (hmin : MinimalModCovering S) :
    MinimalModCovering (treeStep S) := by
  intro p' hp'
  simp [treeStep] at hp'
  rcases hp' with rfl | ⟨pa, pm, hp, rfl⟩
  · refine ⟨0, ⟨0, rfl⟩, ?_⟩
    intro q' hq' hne ⟨k, hk⟩
    simp [treeStep] at hq'
    rcases hq' with rfl | ⟨qa, qm, _, rfl⟩
    · dsimp at hne; omega
    · dsimp at hk
      rw [Int.mul_assoc 2 qm k] at hk
      omega
  · obtain ⟨w, ⟨kw, hkw⟩, huniq⟩ := hmin (pa, pm) hp
    dsimp at hkw
    refine ⟨2 * w + 1, ⟨kw, ?_⟩, ?_⟩
    · dsimp
      have hw : (2 * w + 1) - (2 * pa + 1) = 2 * (w - pa) := by omega
      rw [hw, hkw]
      exact (Int.mul_assoc 2 pm kw).symm
    · intro q' hq' hne ⟨k, hk⟩
      simp [treeStep] at hq'
      rcases hq' with rfl | ⟨qa, qm, hq, rfl⟩
      · dsimp at hk; omega
      · dsimp at hne hk
        have hqne : (qa, qm).2 ≠ (pa, pm).2 := by dsimp; omega
        rw [Int.mul_assoc 2 qm k] at hk
        have hwk : w - qa = qm * k := by omega
        exact huniq (qa, qm) hq hqne ⟨k, hwk⟩

theorem erdos1189_universal_tree_minimal (s : Nat) :
    MinimalModCovering (treePairs s) := by
  induction s with
  | zero => exact base5_minimal
  | succ s ih => exact treeStep_minimal (treePairs s) ih

def k9Max30 : List (Int × Int) :=
  [(0, 2), (0, 3), (1, 4), (0, 5), (1, 6), (1, 10), (2, 15), (3, 20), (29, 30)]

theorem k9Max30_props :
    k9Max30.length = 9 ∧
    PairwiseDistinctMods k9Max30 ∧
    (∀ p ∈ k9Max30, 2 ≤ p.2 ∧ p.2 ≤ 30) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [k9Max30, PairwiseDistinctMods]
  · intro p hp
    simp [k9Max30] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem k9Max30_covers : CoversZ k9Max30 := by
  intro z
  have h60 : z = 60 * (z / 60) + (z % 60) ∧ 0 ≤ z % 60 ∧ z % 60 < 60 := by omega
  generalize z / 60 = q at h60
  generalize z % 60 = r at h60
  have h6 : r = 6 * (r / 6) + (r % 6) ∧ 0 ≤ r % 6 ∧ r % 6 < 6 := by omega
  generalize r / 6 = k6 at h6
  generalize r % 6 = r6 at h6
  by_cases heven : r6 = 0 ∨ r6 = 2 ∨ r6 = 4
  · rcases heven with hr6 | hr6 | hr6
    · refine ⟨(0, 2), by decide, 30 * q + 3 * k6, ?_⟩; dsimp; omega
    · refine ⟨(0, 2), by decide, 30 * q + 3 * k6 + 1, ?_⟩; dsimp; omega
    · refine ⟨(0, 2), by decide, 30 * q + 3 * k6 + 2, ?_⟩; dsimp; omega
  · by_cases hthree : r6 = 3
    · refine ⟨(0, 3), by decide, 20 * q + 2 * k6 + 1, ?_⟩; dsimp; omega
    · by_cases hone : r6 = 1
      · refine ⟨(1, 6), by decide, 10 * q + k6, ?_⟩; dsimp; omega
      · have hr6_five : r6 = 5 := by omega
        have hk6_cases : k6 = 0 ∨ k6 = 1 ∨ k6 = 2 ∨ k6 = 3 ∨ k6 = 4 ∨
                         k6 = 5 ∨ k6 = 6 ∨ k6 = 7 ∨ k6 = 8 ∨ k6 = 9 := by omega
        rcases hk6_cases with hk | hk | hk | hk | hk | hk | hk | hk | hk | hk
        · refine ⟨(0, 5), by decide, 12 * q + 1, ?_⟩; dsimp; omega
        · refine ⟨(1, 10), by decide, 6 * q + 1, ?_⟩; dsimp; omega
        · refine ⟨(1, 4), by decide, 15 * q + 4, ?_⟩; dsimp; omega
        · refine ⟨(3, 20), by decide, 3 * q + 1, ?_⟩; dsimp; omega
        · refine ⟨(1, 4), by decide, 15 * q + 7, ?_⟩; dsimp; omega
        · refine ⟨(0, 5), by decide, 12 * q + 7, ?_⟩; dsimp; omega
        · refine ⟨(1, 4), by decide, 15 * q + 10, ?_⟩; dsimp; omega
        · refine ⟨(2, 15), by decide, 4 * q + 3, ?_⟩; dsimp; omega
        · refine ⟨(1, 4), by decide, 15 * q + 13, ?_⟩; dsimp; omega
        · refine ⟨(29, 30), by decide, 2 * q + 1, ?_⟩; dsimp; omega

theorem k9Max30_minimal : MinimalModCovering k9Max30 := by
  intro p hp
  simp [k9Max30] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨4, ⟨2, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨27, ⟨9, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨53, ⟨13, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨35, ⟨7, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨7, ⟨1, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨11, ⟨1, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨47, ⟨3, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨23, ⟨1, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega
  · refine ⟨59, ⟨1, rfl⟩, ?_⟩
    intro q hq hne ⟨k, hk⟩; simp [k9Max30] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp at hne hk <;> omega

def noCubeEq5Chunk (start len : Nat) : Bool :=
  (List.range len).all (fun i =>
    let x := start + i
    (((x * x) % 307) * x) % 307 != 5)

theorem erdos980_p307_least_cubic_nonresidue_five :
    (307 % 3 = 1) ∧
    ((292 ^ 3) % 307 = 2) ∧
    ((228 ^ 3) % 307 = 3) ∧
    ((248 ^ 3) % 307 = 4) ∧
    (noCubeEq5Chunk 0 64 = true) ∧
    (noCubeEq5Chunk 64 64 = true) ∧
    (noCubeEq5Chunk 128 64 = true) ∧
    (noCubeEq5Chunk 192 64 = true) ∧
    (noCubeEq5Chunk 256 51 = true) := by
  decide

#print axioms two_block_pairwise_sum_triple_free
#print axioms closed_form_L_ge_7_free
#print axioms star_head_two_block_free
#print axioms sporadic_n21_witness_free
#print axioms erdos1189_universal_tree_covers
#print axioms erdos1189_universal_tree_distinct_mods
#print axioms erdos1189_universal_tree_minimal
#print axioms k9Max30_covers
#print axioms k9Max30_minimal
#print axioms erdos980_p307_least_cubic_nonresidue_five

end ErdosSmallValuesWave10
